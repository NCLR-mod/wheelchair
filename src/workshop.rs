//! 游标的"手上活"：原木→木板→木棍、自己造工作台/熔炉并摆到地上、
//! 用它们合成工具、按材料等级换更高级的工具、把矿石/生肉塞进熔炉烧，
//! 以及按材料合成盔甲直接给玩家穿上。
//!
//! 0.5.0：每根游标有一格自己的物品栏（`lanes`），合成/烧制的原料优先从
//! 游标自己身上拿，产出也放回游标那一格，不再什么都堆在玩家背包里。

use mod_api::{
    BlockUpdateFlags, Direction, HostBlockStates, HostTransaction, ITEMS, Identifier, ItemResource,
    ItemStack, LevelRef, PlayerRef, RecipeInput, RecipeMatch, ServerHost,
};

/// 和主程序里的游标上限一致。
pub const MAX_LANES: usize = 32;

#[derive(Clone, Default)]
pub struct Workshop {
    pub table: Option<[i32; 3]>,
    pub furnace: Option<[i32; 3]>,
    /// 2×4 的熔炉阵列，一次烧 8 份。
    pub furnaces: Vec<[i32; 3]>,
    pub expected: Option<ItemResource>,
    pub smelted: u32,
    pub crafted: u32,
    pub want_table: bool,
    pub want_furnace: bool,
    pub table_ready: bool,
    /// 台子/熔炉是不是模组自己摆的（自己摆的用完就收）。
    pub table_owned: bool,
    pub furnace_owned: bool,
    pub upgraded: u32,
    pub armor: u32,
    /// 最近产出的物品（id, 数量），只留前 6 种给 HUD 用。
    pub made: Vec<(String, u32)>,
    pub last_out: Option<String>,
    pub last_smelt: Option<String>,
    /// 最近这段时间有没有真的在做东西（只在做的时候才画方块上方的面板）。
    pub crafting: bool,
    pub smelting: bool,
    last_craft_tick: u64,
    last_smelt_tick: u64,
    /// 每根游标自己那一格背包。
    pub lanes: Vec<Option<ItemStack>>,
    /// 每根指针手里那把工具（从仓库取一次，自己磨损）。
    pub tools: Vec<Option<ItemStack>>,
    /// 给 HUD 看的（物品名，数量）。
    pub lane_names: Vec<(Option<String>, u32)>,
    /// 自己搭过的地狱门（避免重复搭）。
    pub portal: Option<[i32; 3]>,
    /// 落地水：水方块坐标 + 放下的 tick，过一会儿收回。
    pub water: Option<([i32; 3], u64)>,
    /// 虚拟熔炉：剩余燃料点数、下一次可烧的 tick、累计烧出数量。
    pub fuel_left: u32,
    pub smelt_cd: u64,
    pub smelted_out: u32,
    /// 累计发给玩家的铁锭数量（HUD 用来核对"铁有没有真的进包"）。
    pub iron_out: u32,
    /// 累计铁砧/工具/护甲消耗的铁锭。
    pub iron_used: u32,
    /// 熔炉面板显示用：正在烧的原料/产物/燃料，以及这一件的进度。
    pub cur_input: Option<String>,
    pub cur_output: Option<String>,
    pub cur_fuel: Option<String>,
    pub smelt_progress: f32,
    pub smelt_len: u64,
    /// 速通导演：当前 /locate 的结构 id。
    pub travel_key: String,
    /// /locate 拿到的结构坐标。
    pub travel_pos: Option<[i32; 3]>,
    /// 是否已把玩家传送到该结构。
    pub travel_tped: bool,
    /// 下一次允许 /locate 的 tick（失败重试节流）。
    pub travel_cd: u64,
    /// 地狱里搭好的回程门位置（与主世界的门分开记）。
    pub nether_portal: Option<[i32; 3]>,
}

impl Workshop {
    /// 往共用仓库塞东西（猎杀掉肉等）。
    pub fn put(&mut self, stack: ItemStack) -> Option<ItemStack> {
        self.ensure_lanes();
        stash(&mut self.lanes, None, stack)
    }

    fn note(&mut self, id: &str) {
        self.last_out = Some(id.to_owned());
        if let Some(entry) = self.made.iter_mut().find(|(name, _)| name == id) {
            entry.1 = entry.1.saturating_add(1);
        } else {
            self.made.insert(0, (id.to_owned(), 1));
            self.made.truncate(6);
        }
    }

    pub fn ensure_tools(&mut self) {
        self.ensure_lanes();
    }

    fn ensure_lanes(&mut self) {
        if self.lanes.len() < MAX_LANES {
            self.lanes.resize(MAX_LANES, None);
        }
        if self.tools.len() < MAX_LANES {
            self.tools.resize(MAX_LANES, None);
        }
        if self.lane_names.len() < MAX_LANES {
            self.lane_names.resize(MAX_LANES, (None, 0));
        }
    }
}

/// 一件东西从哪儿拿：游标自己那一格，还是玩家背包的某一格。
#[derive(Clone, Copy, PartialEq, Eq)]
enum Src {
    Lane(usize),
    Slot(u32),
}

struct Entry {
    src: Src,
    stack: ItemStack,
    name: String,
}

struct Craft {
    recipe: RecipeMatch,
    debits: Vec<(Src, u32)>,
}

fn entries(host: &dyn ServerHost, lanes: &[Option<ItemStack>], inv: &[(u32, ItemStack, String)]) -> Vec<Entry> {
    let mut out: Vec<Entry> = Vec::new();
    for (lane, slot) in lanes.iter().enumerate() {
        if let Some(stack) = slot {
            out.push(Entry {
                src: Src::Lane(lane),
                stack: stack.clone(),
                name: stack.item().id(host),
            });
        }
    }
    for (slot, stack, name) in inv {
        out.push(Entry {
            src: Src::Slot(*slot),
            stack: stack.clone(),
            name: name.clone(),
        });
    }
    out
}

/// 从某处拿掉 `n` 个。
fn take(
    host: &mut dyn ServerHost,
    player: PlayerRef,
    lanes: &mut [Option<ItemStack>],
    src: Src,
    n: u32,
) -> bool {
    match src {
        Src::Lane(lane) => {
            let Some(stack) = lanes.get(lane).cloned().flatten() else {
                return false;
            };
            let left = stack.clone().shrink(n);
            lanes[lane] = left;
            true
        }
        Src::Slot(slot) => {
            let Some(stack) = player
                .inventory_slots(host)
                .and_then(|slots| slots.into_iter().find(|(index, _)| *index == slot))
                .map(|(_, stack)| stack)
            else {
                return false;
            };
            player.set_inventory_slot(host, slot, stack.shrink(n)).is_ok()
        }
    }
}

fn count_of(list: &[Entry], id: &str) -> u32 {
    list.iter()
        .filter(|entry| entry.name == id)
        .map(|entry| entry.stack.count())
        .sum()
}

fn has(list: &[Entry], id: &str) -> bool {
    list.iter().any(|entry| entry.name == id)
}

fn match_craft(
    host: &dyn ServerHost,
    level: LevelRef,
    list: &[Entry],
    shape: &[&str],
    width: u32,
    output: &str,
) -> Option<Craft> {
    let mut debits: Vec<(Src, u32)> = Vec::new();
    let mut slots = Vec::new();
    for &id in shape {
        if id.is_empty() {
            slots.push(None);
            continue;
        }
        let entry = list.iter().find(|entry| {
            entry.name == id
                && entry.stack.count()
                    > debits
                        .iter()
                        .filter(|(src, _)| *src == entry.src)
                        .map(|(_, n)| *n)
                        .sum::<u32>()
        })?;
        let mut single = entry.stack.clone();
        single.set_count(1).ok()?;
        slots.push(Some(single));
        if let Some(debit) = debits.iter_mut().find(|(src, _)| *src == entry.src) {
            debit.1 += 1;
        } else {
            debits.push((entry.src, 1));
        }
    }
    let recipe = level
        .recipe_for(
            host,
            &Identifier::parse("minecraft:crafting").ok()?,
            &RecipeInput::Crafting {
                width,
                height: shape.len() as u32 / width,
                slots,
            },
        )
        .ok()??;
    if recipe.output.item().id(host) != output {
        return None;
    }
    Some(Craft { recipe, debits })
}

/// 产出一律先塞进这根游标自己的那一格，塞不下才给玩家。
fn stash(lanes: &mut [Option<ItemStack>], _lane: Option<usize>, stack: ItemStack) -> Option<ItemStack> {
    // 所有指针共用同一个仓库：先塞能堆叠的格子，再找空格。
    if let Some(index) = lanes.iter().position(|slot| {
        slot.as_ref()
            .is_some_and(|held| held.same_item(&stack) && 64u32.saturating_sub(held.count()) > 0)
    }) {
        let held = lanes[index].as_mut().unwrap();
        let room = 64u32.saturating_sub(held.count());
        let moved = stack.count().min(room);
        let mut merged = held.clone();
        let _ = merged.set_count(held.count() + moved);
        lanes[index] = Some(merged);
        return stack.shrink(moved);
    }
    if let Some(index) = lanes.iter().position(|slot| slot.is_none()) {
        lanes[index] = Some(stack);
        return None;
    }
    Some(stack)
}

fn execute(
    host: &mut dyn ServerHost,
    player: PlayerRef,
    state: &mut Workshop,
    craft: Craft,
    out_lane: Option<usize>,
) -> bool {
    let Craft { recipe, mut debits } = craft;
    let out = recipe.output.item().id(host);
    let output = recipe.output;
    let remainders: Vec<ItemStack> = recipe.remainders.into_iter().flatten().collect();
    let result = {
        let lanes = &mut state.lanes;
        host.transaction(|host, _| {
            for (src, n) in debits.drain(..) {
                if !take(host, player, lanes, src, n) {
                    return Err(());
                }
            }
            if tool_kind(&out).is_some() {
                // 指针不再用工具：镐/斧直接进玩家背包；背包满了就先放仓库，
                // 玩家腾出空位后再取，工具不会凭空消失。
                if player.give_stack(host, output.clone()).is_err() {
                    let _ = stash(lanes, out_lane, output);
                }
            } else if let Some(rest) = stash(lanes, out_lane, output)
                && rest.count() > 0
            {
                player.give_stack(host, rest).map_err(|_| ())?;
            }
            for rest in remainders {
                player.give_stack(host, rest).map_err(|_| ())?;
            }
            Ok::<_, ()>(())
        })
    };
    if result.is_ok() {
        state.crafted += 1;
        state.note(&out);
        true
    } else {
        false
    }
}

/// 在玩家附近找一块"下面有支撑的空地"，把 `item` 对应的方块摆上去。
fn is_log(name: &str) -> bool {
    name.ends_with("_log")
        || matches!(
            name,
            "warped_stem" | "crimson_stem" | "stripped_warped_stem" | "stripped_crimson_stem"
        )
}

/// 从仓库拿一台熔炉出来（数量减一）。
fn take_furnace(host: &dyn ServerHost, lanes: &mut [Option<ItemStack>]) -> bool {
    for slot in lanes.iter_mut() {
        let Some(stack) = slot.as_ref() else { continue };
        if stack.item().id(host) != "minecraft:furnace" {
            continue;
        }
        let owned = stack.clone();
        *slot = owned.shrink(1);
        return true;
    }
    false
}

/// 在玩家脚边摆 2x4 熔炉阵列。
fn place_furnace_grid(
    host: &mut dyn ServerHost,
    player: PlayerRef,
    level: LevelRef,
    lanes: &mut [Option<ItemStack>],
    want: usize,
) -> Vec<[i32; 3]> {
    let mut placed = Vec::new();
    let Some(anchor) = player.entity().position(host) else {
        return placed;
    };
    let base = [
        anchor[0].floor() as i32,
        anchor[1].floor() as i32,
        anchor[2].floor() as i32,
    ];
    let Some(state) = host.block_state_id("minecraft:furnace") else {
        return placed;
    };
    'rows: for dz in 1..=2 {
        for dx in 1..=4 {
            if placed.len() >= want {
                break 'rows;
            }
            let pos = [base[0] + dx, base[1] - 1, base[2] + dz];
            let below = [pos[0], pos[1] - 1, pos[2]];
            let free = level
                .block(host, pos)
                .is_some_and(|b| b.id(host) == "minecraft:air");
            let solid = level.block(host, below).is_some_and(|b| {
                let id = b.id(host);
                id != "minecraft:air" && !id.contains("water") && !id.contains("lava")
            });
            if !free || !solid {
                continue;
            }
            if !take_furnace(host, lanes) {
                break 'rows;
            }
            let placed_ok = level.set_block(
                host,
                pos,
                state,
                BlockUpdateFlags::NEIGHBORS | BlockUpdateFlags::CLIENTS,
            );
            if !matches!(placed_ok, Ok(true)) {
                continue;
            }
            if let Some(sound) = host.block_states().sound(state) {
                level.play_sound(
                    host,
                    sound.place.as_ref(),
                    [
                        pos[0] as f64 + 0.5,
                        pos[1] as f64 + 0.5,
                        pos[2] as f64 + 0.5,
                    ],
                    mod_api::SoundSource::Blocks,
                    0.9,
                    0.95,
                );
            }
            placed.push(pos);
        }
    }
    placed
}

fn place_station(
    host: &mut dyn ServerHost,
    player: PlayerRef,
    level: LevelRef,
    list: &[Entry],
    lanes: &mut [Option<ItemStack>],
    item: &str,
) -> Option<[i32; 3]> {
    let anchor = player.entity().position(host)?;
    let entry = list.iter().find(|entry| entry.name == item)?;
    let (src, stack) = (entry.src, entry.stack.clone());
    let state = host.block_state_id(item)?;
    let base = [anchor[0].floor() as i32, anchor[1].floor() as i32, anchor[2].floor() as i32];
    // 固定绕玩家脚下四个贴边位置：不扫街区，避免随地把台子撒一路。
    for (dx, dz) in [(1, 0), (-1, 0), (0, 1), (0, -1)] {
        let pos = [base[0] + dx, base[1] - 1, base[2] + dz];
        let below = [pos[0], pos[1] - 1, pos[2]];
        let free = level
            .block(host, pos)
            .is_some_and(|b| b.id(host) == "minecraft:air");
        let solid = level.block(host, below).is_some_and(|b| {
            let id = b.id(host);
            id != "minecraft:air" && !id.contains("water") && !id.contains("lava")
        });
        if !free || !solid {
            continue;
        }
        let placed = level.set_block(
            host,
            pos,
            state,
            BlockUpdateFlags::NEIGHBORS | BlockUpdateFlags::CLIENTS,
        );
        if !matches!(placed, Ok(true)) {
            continue;
        }
        take(host, player, lanes, src, 1);
        if let Some(sound) = host.block_states().sound(state) {
            level.play_sound(
                host,
                sound.place.as_ref(),
                [
                    pos[0] as f64 + 0.5,
                    pos[1] as f64 + 0.5,
                    pos[2] as f64 + 0.5,
                ],
                mod_api::SoundSource::Blocks,
                0.9,
                0.95,
            );
        }
        let _ = stack;
        return Some(pos);
    }
    None
}

/// 工具等级：木 0、石 1、铁 2、钻石 3。不是镐/斧返回 None。
pub(crate) fn tool_kind(name: &str) -> Option<(&'static str, u8)> {
    let tier = material_tier(name)?;
    if name.ends_with("_pickaxe") {
        Some(("pickaxe", tier))
    } else if name.ends_with("_axe") {
        Some(("axe", tier))
    } else if name.ends_with("_shovel") {
        Some(("shovel", tier))
    } else if name.ends_with("_sword") {
        Some(("sword", tier))
    } else if name.ends_with("_hoe") {
        Some(("hoe", tier))
    } else {
        None
    }
}

pub(crate) fn material_tier(name: &str) -> Option<u8> {
    if name.contains("netherite") || name.contains("diamond") {
        Some(3)
    } else if name.contains("iron") {
        Some(2)
    } else if name.contains("stone") {
        Some(1)
    } else if name.contains("golden") || name.contains("wooden") || name.contains("leather") {
        Some(0)
    } else {
        None
    }
}


/// 深暗之域专用：只补钻石锄（已有下界合金锄也不重复做）。
/// 不添加木/石/铁锄配方，避免浪费前期材料。
pub fn ensure_diamond_hoe(
    host: &mut dyn ServerHost,
    player: PlayerRef,
    state: &mut Workshop,
    clock: u64,
) {
    state.ensure_lanes();

    let is_good_hoe = |id: &str| {
        id.ends_with("diamond_hoe") || id.ends_with("netherite_hoe")
    };

    let slots = player.inventory_slots(host).unwrap_or_default();
    let mut diamonds = 0u32;
    let mut sticks = 0u32;
    let mut has_hoe = false;
    for (slot, stack) in slots.iter().filter(|(slot, _)| *slot < 36) {
        let id = stack.item().id(host);
        let count = stack.count();
        if id == "minecraft:diamond" {
            diamonds = diamonds.saturating_add(count);
        } else if id == "minecraft:stick" {
            sticks = sticks.saturating_add(count);
        } else if is_good_hoe(&id) {
            has_hoe = true;
        }
    }
    for stack in state.lanes.iter().flatten() {
        let id = stack.item().id(host);
        let count = stack.count();
        if id == "minecraft:diamond" {
            diamonds = diamonds.saturating_add(count);
        } else if id == "minecraft:stick" {
            sticks = sticks.saturating_add(count);
        } else if is_good_hoe(&id) {
            has_hoe = true;
        }
    }
    for stack in state.tools.iter().flatten() {
        if is_good_hoe(&stack.item().id(host)) {
            has_hoe = true;
        }
    }

    if has_hoe || diamonds < 2 || sticks < 2 {
        return;
    }

    let lanes = &mut state.lanes;
    let done = host.transaction(|host, _| {
        if !spend_id(host, player, lanes, "minecraft:diamond", 2) {
            return Err(());
        }
        if !spend_id(host, player, lanes, "minecraft:stick", 2) {
            return Err(());
        }
        let Some(hoe) = crate::make_item(host, "minecraft:diamond_hoe", 1) else {
            return Err(());
        };
        hand_over(host, player, lanes, None, hoe);
        Ok::<_, ()>(())
    });
    if done.is_ok() {
        state.last_craft_tick = clock;
    }
}


const TOOL_RECIPES:[(&str,u32,u32);4]=[("pickaxe",3,2),("axe",3,2),("sword",2,1),("shovel",1,2)];
const STONE_INGREDIENTS:[&str;3]=["minecraft:cobblestone","minecraft:cobbled_deepslate","minecraft:blackstone"];

#[derive(Clone,Copy,Debug,PartialEq,Eq)]
enum CraftMaterial { Plank, Stone, Iron, Diamond, Stick, Log }

impl CraftMaterial {
    fn matches(self,id:&str)->bool {
        match self {
            Self::Plank=>id.strip_prefix("minecraft:").is_some_and(|n|n.ends_with("_planks")),
            Self::Stone=>STONE_INGREDIENTS.contains(&id),
            Self::Iron=>id=="minecraft:iron_ingot",
            Self::Diamond=>id=="minecraft:diamond",
            Self::Stick=>id=="minecraft:stick",
            Self::Log=>planks_from_log(id).is_some(),
        }
    }
}

fn planks_from_log(id:&str)->Option<String> {
    let id=id.strip_prefix("minecraft:")?;
    let id=id.strip_prefix("stripped_").unwrap_or(id);
    let wood=id.strip_suffix("_log").or_else(||id.strip_suffix("_stem"))?;
    Some(format!("minecraft:{wood}_planks"))
}

#[derive(Debug,PartialEq,Eq)]
enum ToolPlan {
    Tool{kind:&'static str,tier:u8,material:CraftMaterial,parts:u32,sticks:u32},
    Planks,
    Sticks,
}

#[derive(Default)]
struct ToolStock {
    tiers:[Option<u8>;4],
    planks:u32,
    logs:bool,
    sticks:u32,
    stone:u32,
    iron:u32,
    diamond:u32,
}

fn plan_tool(stock:&ToolStock, allow_wood_processing:bool)->Option<ToolPlan> {
    for (index,(kind,parts,sticks)) in TOOL_RECIPES.into_iter().enumerate() {
        let owned=stock.tiers[index];
        // A wood pick is the only compulsory starter tool: once it exists,
        // don't spend wood on side grades while waiting for stone.
        let wood_allowed=index==0 && owned.is_none();
        let choices=[
            (3,CraftMaterial::Diamond,stock.diamond),
            (2,CraftMaterial::Iron,stock.iron),
            (1,CraftMaterial::Stone,stock.stone),
            (0,CraftMaterial::Plank,stock.planks),
        ];
        for (tier,material,available) in choices {
            if (index!=0 && stock.tiers[0].is_none()) || owned.is_some_and(|t|t>=tier)
                || (tier==0 && !wood_allowed) {continue;}
            let plank_parts=if tier==0 {parts} else {0};
            if tier>0 && available<parts {continue;}
            let need_sticks=stock.sticks<sticks;

            if (tier>0||stock.planks>=parts) && !need_sticks {
                return Some(ToolPlan::Tool{kind,tier,material,parts,sticks});
            }
            if !allow_wood_processing {continue;}
            let planks_needed=plank_parts+if need_sticks {2} else {0};
            if stock.planks<planks_needed && stock.logs {
                return Some(ToolPlan::Planks);
            }
            if need_sticks && stock.planks>=2 {
                return Some(ToolPlan::Sticks);
            }
        }
        if index==0 && owned.is_none() {break;}
    }
    None
}

fn starter_stock(list:&[Entry],tools:&[Option<ItemStack>],host:&dyn ServerHost)->ToolStock {
    let mut stock=ToolStock::default();
    let mut record=|id:&str|{
        if let Some((kind,tier))=tool_kind(id)
            && let Some(i)=TOOL_RECIPES.iter().position(|(k,_,_)|*k==kind) {
            stock.tiers[i]=Some(stock.tiers[i].map_or(tier,|t|t.max(tier)));
        }
    };
    for entry in list {record(&entry.name);}
    for item in tools.iter().flatten() {record(&item.item().id(host));}
    for entry in list {
        let id=&entry.name;
        let n=entry.stack.count();
        if CraftMaterial::Plank.matches(id) {stock.planks+=n;}
        else if CraftMaterial::Stone.matches(id) {stock.stone+=n;}
        else if CraftMaterial::Iron.matches(id) {stock.iron+=n;}
        else if CraftMaterial::Diamond.matches(id) {stock.diamond+=n;}
        else if CraftMaterial::Stick.matches(id) {stock.sticks+=n;}
        else if CraftMaterial::Log.matches(id) {stock.logs=true;}
    }
    stock
}

fn tool_output_fits(host:&dyn ServerHost,player:PlayerRef,item:&ItemStack)->bool {
    let Some(slots)=player.inventory_slots(host) else {return false;};
    let occupied=slots.iter().filter(|(slot,_)|*slot<36);
    let max=host.max_stack_size(item.item()).unwrap_or(1);
    let empty=36u32.saturating_sub(occupied.clone().count() as u32);
    let compatible:u32=occupied.filter(|(_,stack)|stack.is_stackable_with(item))
        .map(|(_,stack)|max.saturating_sub(stack.count())).sum();
    compatible.saturating_add(empty.saturating_mul(max))>=item.count()
}

fn craft_workshop_batch(
    host:&mut dyn ServerHost, player:PlayerRef, state:&mut Workshop, list:&[Entry],
    recipe:&[(CraftMaterial,u32)], out:&str, count:u32, clock:u64,
)->bool {
    let Some(item)=crate::make_item(host,out,count) else {return false;};
    let mut amounts=vec![0u32;list.len()];
    for &(material,mut needed) in recipe {
        for (i,entry) in list.iter().enumerate().filter(|(_,e)|material.matches(&e.name)) {
            let n=needed.min(entry.stack.count().saturating_sub(amounts[i]));
            amounts[i]+=n;needed-=n;
            if needed==0 {break;}
        }
        if needed!=0 {return false;}
    }
    let mut staged=state.lanes.clone();
    let done=host.transaction(|host,_| {
        for (entry,n) in list.iter().zip(amounts).filter(|(_,n)|*n!=0) {
            if !take(host,player,&mut staged,entry.src,n) {return Err(());}
        }
        if tool_output_fits(host,player,&item) {
            if player.give_stack(host,item.clone()).is_err() && stash(&mut staged,None,item).is_some() {
                return Err(());
            }
        } else if stash(&mut staged,None,item).is_some() {
            return Err(());
        }
        Ok::<_,()>(())
    });
    if done.is_err() {return false;}
    state.lanes=staged;
    state.last_craft_tick=clock;
    state.note(out);
    state.crafted+=1;
    true
}

fn execute_tool_plan(
    host:&mut dyn ServerHost,player:PlayerRef,state:&mut Workshop,list:&[Entry],plan:ToolPlan,clock:u64,
)->bool {
    match plan {
        ToolPlan::Tool{kind,tier,material,parts,sticks}=>{
            let prefix=["wooden","stone","iron","diamond"][tier as usize];
            let out=format!("minecraft:{prefix}_{kind}");
            if !craft_workshop_batch(host,player,state,list,&[(material,parts),(CraftMaterial::Stick,sticks)],&out,1,clock) {
                return false;
            }
            state.upgraded+=1;
            if tier==2 {state.iron_used=state.iron_used.saturating_add(parts);}
            true
        }
        ToolPlan::Planks=>{
            let Some(out)=list.iter().find_map(|e|planks_from_log(&e.name)) else {return false;};
            craft_workshop_batch(host,player,state,list,&[(CraftMaterial::Log,1)],&out,4,clock)
        }
        ToolPlan::Sticks=>craft_workshop_batch(host,player,state,list,&[(CraftMaterial::Plank,2)],"minecraft:stick",4,clock),
    }
}

/// 直接从背包/仓库里扣掉 n 个某物品，扣不齐就返回 false（不扣）。
fn spend_id(
    host: &mut dyn ServerHost,
    player: PlayerRef,
    lanes: &mut [Option<ItemStack>],
    id: &str,
    n: u32,
) -> bool {
    let slots = player.inventory_slots(host).unwrap_or_default();
    let mut need = n;
    for (slot, stack) in slots.iter().filter(|(slot, _)| *slot < 36) {
        if need == 0 {
            break;
        }
        if stack.item().id(host) != id || stack.count() == 0 {
            continue;
        }
        let used = stack.count().min(need);
        if player
            .set_inventory_slot(host, *slot, stack.clone().shrink(used))
            .is_err()
        {
            return false;
        }
        need -= used;
    }
    for index in 0..lanes.len() {
        if need == 0 {
            break;
        }
        let Some(stack) = lanes[index].clone() else {
            continue;
        };
        if stack.item().id(host) != id || stack.count() == 0 {
            continue;
        }
        let used = stack.count().min(need);
        lanes[index] = stack.clone().shrink(used);
        need -= used;
    }
    need == 0
}

/// 做出来的东西先塞给玩家；背包塞不下就丢在脚下，别塞进看不见的内部格子。
fn hand_over(
    host: &mut dyn ServerHost,
    player: PlayerRef,
    lanes: &mut [Option<ItemStack>],
    out_lane: Option<usize>,
    stack: ItemStack,
) -> bool {
    if crate::give_stack_compat(host, player, stack.clone()).is_ok() {
        return true;
    }
    // 背包满了就丢在脚下：玩家弯个腰就能捡，比塞进看不见的格子强。
    if player.drop_stack(host, stack.clone(), false).is_ok() {
        return true;
    }
    stash(lanes, out_lane, stack);
    false
}

/// 把挂在仓库里没送出去的东西再试着交给玩家（背包腾出空位后自动到账）。
pub fn flush_pending(
    host: &mut dyn ServerHost,
    player: PlayerRef,
    lanes: &mut [Option<ItemStack>],
) -> u32 {
    let mut sent = 0;
    for index in 0..lanes.len() {
        let Some(stack) = lanes[index].clone() else { continue };
        let id=stack.item().id(host);
        if (CraftMaterial::Plank.matches(&id) || CraftMaterial::Stick.matches(&id) || tool_kind(&id).is_some())
            && !tool_output_fits(host,player,&stack) {continue;}
        if crate::give_stack_compat(host, player, stack.clone()).is_ok() {
            lanes[index] = None;
            sent += 1;
        }
    }
    sent
}

/// 把比目标等级低的镐/斧丢在玩家脚下，并清空格子。
#[allow(dead_code)]
fn drop_weaker(
    host: &mut dyn ServerHost,
    player: PlayerRef,
    kind: &str,
    tier: u8,
    list: &[Entry],
) {
    for entry in list {
        let Src::Slot(slot) = entry.src else { continue };
        let Some((found_kind, found_tier)) = tool_kind(&entry.name) else {
            continue;
        };
        if found_kind == kind && found_tier < tier {
            let _ = player.drop_stack(host, entry.stack.clone(), false);
            let _ = player.set_inventory_slot(host, slot, None);
        }
    }
}

fn best_material(count_of: impl Fn(&str) -> u32, plank: &str, planks_or_logs: bool) -> Option<(u8, String)> {
    for (tier, id) in [
        (3u8, "minecraft:diamond"),
        (2u8, "minecraft:iron_ingot"),
        (1u8, "minecraft:cobblestone"),
    ] {
        if count_of(id) >= 3 {
            return Some((tier, id.to_owned()));
        }
        if tier == 1 && count_of("minecraft:stone") >= 3 {
            return Some((1, "minecraft:cobblestone".to_owned()));
        }
    }
    if planks_or_logs && !plank.is_empty() {
        return Some((0, plank.to_owned()));
    }
    None
}

fn armor_kind(name: &str) -> Option<(&'static str, u8)> {
    let piece = ["helmet", "chestplate", "leggings", "boots"]
        .into_iter()
        .find(|piece| name.ends_with(&format!("_{piece}")))?;
    Some((piece, material_tier(name)?))
}

fn armor_slot(piece: &str) -> u32 {
    match piece {
        "boots" => 36,
        "leggings" => 37,
        "chestplate" => 38,
        _ => 39,
    }
}

fn armor_shape<'a>(piece: &str, material: &'a str, air: &'a str) -> (Vec<&'a str>, u32) {
    match piece {
        "helmet" => (
            vec![material, material, material, material, air, material, air, air, air],
            3,
        ),
        "chestplate" => (
            vec![
                material, air, material, material, material, material, material, material,
                material,
            ],
            3,
        ),
        "leggings" => (
            vec![
                material, material, material, material, air, material, material, air, material,
            ],
            3,
        ),
        _ => (vec![material, air, material, material, air, material], 2),
    }
}

pub fn tick(
    host: &mut dyn ServerHost,
    player: PlayerRef,
    level: LevelRef,
    state: &mut Workshop,
    table_hint: Option<[i32; 3]>,
    furnace_hint: Option<[i32; 3]>,
    build: bool,
    cook: bool,
    armor_on: bool,
    craft_lane: Option<usize>,
    smelt_lane: Option<usize>,
    clock: u64,
    craft: [bool; 4],
) {
    let (craft_tools, craft_torch, craft_station, craft_planks) =
        (craft[0], craft[1], craft[2], craft[3]);
    state.ensure_lanes();
    state.want_table = false;
    state.want_furnace = false;
    state.crafting = clock.saturating_sub(state.last_craft_tick) < 120;
    state.smelting = clock.saturating_sub(state.last_smelt_tick) < 120;
    if let Some(pos) = table_hint {
        state.table = Some(pos);
    }
    if let Some(pos) = furnace_hint {
        state.furnace = Some(pos);
    }
    let Some(slots) = player.inventory_slots(host) else {
        return;
    };
    let offhand_shield = slots
        .iter()
        .any(|(slot, stack)| *slot == 40 && stack.item().id(host) == "minecraft:shield");
    let inv: Vec<(u32, ItemStack, String)> = slots
        .into_iter()
        .filter(|(slot, _)| *slot < 36)
        .map(|(slot, item)| {
            let name = item.item().id(host);
            (slot, item, name)
        })
        .collect();
    let list = entries(host, &state.lanes, &inv);

    let _ = smelt_lane;
    if !build {
        if cook {furnace_pass(host,player,state,clock);}
        return;
    }

    let stock=starter_stock(&list,&state.tools,host);
    let table_ready=table_hint.is_some() || state.table.is_some() || has(&list,"minecraft:crafting_table");
    state.table_ready=table_ready;
    state.want_table=!table_ready;
    if craft_tools {
        if let Some(plan)=plan_tool(&stock,craft_planks) {
            // No station, armor, torch or furnace can spend these ingredients
            // first, and a failed write does not trigger extra plank batches.
            let _=execute_tool_plan(host,player,state,&list,plan,clock);
            return;
        }
        if stock.tiers[0].is_none() {
            // Wait for the missing starter materials instead of diverting them.
            return;
        }
    }

    // Optional table can use existing planks, never create a permanent reserve.
    if craft_station && state.table.is_none() && table_hint.is_none() {
        if has(&list,"minecraft:crafting_table") {
            if let Some(pos)=place_station(host,player,level,&list,&mut state.lanes,"minecraft:crafting_table") {
                state.table=Some(pos);state.table_owned=true;state.table_ready=true;state.want_table=false;
                return;
            }
        } else if stock.planks>=4 {
            if craft_workshop_batch(host,player,state,&list,&[(CraftMaterial::Plank,4)],"minecraft:crafting_table",1,clock) {
                state.table_ready=true;state.want_table=false;
                return;
            }
        } else if !craft_tools && craft_planks && stock.logs
            && execute_tool_plan(host,player,state,&list,ToolPlan::Planks,clock) {
            return;
        }
    }

    let plank=list.iter().find(|e|CraftMaterial::Plank.matches(&e.name))
        .map(|e|e.name.clone()).unwrap_or_default();
    let sticks=stock.sticks>0;
    let plank_count=if plank.is_empty(){0}else{count_of(&list,&plank)};
    let starter_pick=stock.tiers[0].is_some_and(|tier|tier>=1);
    if craft_torch && (!craft_tools || starter_pick) && !has(&list,"minecraft:torch") && sticks {
        let coal=list.iter().find(|entry|matches!(entry.name.as_str(),"minecraft:coal"|"minecraft:charcoal"))
            .map(|entry|entry.name.as_str());
        if let Some(coal)=coal
            && let Some(craft)=match_craft(host,level,&list,&[coal,"minecraft:stick"],1,"minecraft:torch")
            && execute(host,player,state,craft,craft_lane) {
            state.last_craft_tick=clock;
            return;
        }
    }
    if armor_on {
        let before=state.crafted;
        armor_pass(host,player,level,state,&list,craft_lane,clock);
        if state.crafted!=before {return;}
    }
    if plank.is_empty() && !sticks {
        if cook {furnace_pass(host,player,state,clock);}
        return;
    }

    // 6) 盾牌：6 木板 + 1 铁锭；水桶：3 铁锭。已有同类就不再做。
    let has_item = |ids: &[&str]| list.iter().any(|e| ids.contains(&e.name.as_str()));
    if !offhand_shield
        && !has_item(&["minecraft:shield"])
        && !plank.is_empty()
        && plank_count >= 6
        && count_of(&list, "minecraft:iron_ingot") >= 1
    {
        let plank_item = plank.clone();
        let lanes = &mut state.lanes;
        let ok = host.transaction(|host, _| {
            if !spend_id(host, player, lanes, &plank_item, 6) {
                return Err(());
            }
            if !spend_id(host, player, lanes, "minecraft:iron_ingot", 1) {
                return Err(());
            }
            let Some(shield) = crate::make_item(host, "minecraft:shield", 1) else {
                return Err(());
            };
            hand_over(host, player, lanes, craft_lane, shield);
            Ok::<_, ()>(())
        });
        if ok.is_ok() {
            state.last_craft_tick = clock;
            return;
        }
    }
    if !has_item(&[
        "minecraft:bucket",
        "minecraft:water_bucket",
        "minecraft:lava_bucket",
    ]) && count_of(&list, "minecraft:iron_ingot") >= 3
    {
        let lanes = &mut state.lanes;
        let ok = host.transaction(|host, _| {
            if !spend_id(host, player, lanes, "minecraft:iron_ingot", 3) {
                return Err(());
            }
            let Some(bucket) = crate::make_item(host, "minecraft:bucket", 1) else {
                return Err(());
            };
            hand_over(host, player, lanes, craft_lane, bucket);
            Ok::<_, ()>(())
        });
        if ok.is_ok() {
            state.last_craft_tick = clock;
            return;
        }
    }
    if cook {furnace_pass(host,player,state,clock);}
}

/// 把背包里更好的护甲穿到对应护甲槽；换下来的放回原格子。
pub(crate) fn equip_pass(host: &mut dyn ServerHost, player: PlayerRef) {
    let Some(slots) = player.inventory_slots(host) else {
        return;
    };
    for (piece, armor_slot) in [
        ("boots", 36u32),
        ("leggings", 37),
        ("chestplate", 38),
        ("helmet", 39),
    ] {
        let worn_tier = slots
            .iter()
            .find(|(slot, _)| *slot == armor_slot)
            .and_then(|(_, stack)| armor_kind(&stack.item().id(host)))
            .map(|(_, tier)| tier);
        let best = slots
            .iter()
            .filter(|(slot, _)| *slot < 36)
            .filter_map(|(slot, stack)| {
                let (found, tier) = armor_kind(&stack.item().id(host))?;
                (found == piece).then_some((*slot, tier, stack.clone()))
            })
            .max_by_key(|(_, tier, _)| *tier);
        let Some((src, tier, stack)) = best else {
            continue;
        };
        if worn_tier.is_some_and(|worn| worn >= tier) {
            continue;
        }
        let old = slots
            .iter()
            .find(|(slot, _)| *slot == armor_slot)
            .map(|(_, held)| held.clone());
        if player
            .set_inventory_slot(host, armor_slot, Some(stack))
            .is_ok()
        {
            // 原护甲槽的东西（可能是 None）放回新护甲腾出来的格子。
            let _ = player.set_inventory_slot(host, src, old);
        }
    }
}

/// 给玩家补盔甲：从靴子到大头盔，缺哪件做哪件，材料按钻石→铁→皮革。
fn armor_pass(
    host: &mut dyn ServerHost,
    player: PlayerRef,
    level: LevelRef,
    state: &mut Workshop,
    list: &[Entry],
    craft_lane: Option<usize>,
    clock: u64,
) {
    // 之前只看护甲槽，而护甲现在是交给背包的，槽位里永远空着，
    // 于是每 tick 都判定"没穿"、一遍遍做同一双鞋。这里改成整包统计。
    let owned: Vec<String> = player
        .inventory_slots(host)
        .unwrap_or_default()
        .into_iter()
        .map(|(_, stack)| stack.item().id(host))
        .collect();
    equip_pass(host, player);
    // 做护甲前，先把同等级还缺的工具材料预留出来（镐/剑/斧/锹）。
    let tier_of = |kind: &str| {
        list.iter()
            .filter_map(|entry| {
                let (found, tier) = tool_kind(&entry.name)?;
                (found == kind).then_some(tier)
            })
            .max()
    };
    for piece in ["boots", "leggings", "chestplate", "helmet"] {
        let slot = armor_slot(piece);
        let _ = slot;
        let now = owned
            .iter()
            .filter_map(|name| armor_kind(name))
            .filter(|(found, _)| *found == piece)
            .map(|(_, tier)| tier)
            .max();
        let need = match piece {
            "chestplate" => 8,
            "leggings" => 7,
            "helmet" => 5,
            _ => 4,
        };
        let wait_tool = |tier: u8| -> u32 {
            [("pickaxe", 3u32), ("sword", 2), ("axe", 3), ("shovel", 1)]
                .into_iter()
                .map(|(kind, need)| {
                    if tier_of(kind).is_some_and(|now| now >= tier) {
                        0
                    } else {
                        need
                    }
                })
                .sum()
        };
        let mut choice: Option<(u8, &str)> = None;
        for (tier, id) in [
            (3u8, "minecraft:diamond"),
            (2u8, "minecraft:iron_ingot"),
        ] {
            // 镐子还没到位就先把 3 个材料留出来，避免 24 个钻石全被护甲吃掉。
            if count_of(list, id) >= need + wait_tool(tier) {
                choice = Some((tier, id));
                break;
            }
        }
        let Some((tier, material)) = choice else { continue };
        if now.is_some_and(|worn_tier| worn_tier >= tier) {
            continue;
        }
        // tier 3 = 钻石，tier 2 = 铁；之前这里把钻石也拼成了 iron_，
        // 结果扣钻石出铁靴，重复做的铁靴又被去重销毁，看起来就是"钻石被吞"。
        let prefix = match tier {
            3 => "diamond_",
            2 => "iron_",
            _ => "leather_",
        };
        let output = format!("minecraft:{prefix}{piece}");
        let Some(item) = crate::make_item(host, &output, 1) else { continue };
        let lanes = &mut state.lanes;
        let result = host.transaction(|host, _| {
            if !spend_id(host, player, lanes, material, need) {
                return Err(());
            }
            // 一律交给背包/脚下，不写护甲槽：写槽位可能落到玩家看不见的格子，
            // 材料扣了却"什么也没出现"（钻石凭空消失的元凶）。
            hand_over(host, player, lanes, craft_lane, item.clone());
            Ok::<_, ()>(())
        });
        if result.is_ok() {
            if material.contains("iron") {
                state.iron_used = state.iron_used.saturating_add(need);
            }
            state.crafted += 1;
            state.armor += 1;
            state.last_craft_tick = clock;
            state.note(&output);
        }
        return;
    }
}

/// 可烧的东西：原料 → 产物。铁矿/粗铁、铜/金矿石、生肉、沙子。
const SMELT_MAP: &[(&str, &str)] = &[
    ("minecraft:raw_iron", "minecraft:iron_ingot"),
    ("minecraft:iron_ore", "minecraft:iron_ingot"),
    ("minecraft:raw_copper", "minecraft:copper_ingot"),
    ("minecraft:copper_ore", "minecraft:copper_ingot"),
    ("minecraft:raw_gold", "minecraft:gold_ingot"),
    ("minecraft:gold_ore", "minecraft:gold_ingot"),
    ("minecraft:beef", "minecraft:cooked_beef"),
    ("minecraft:porkchop", "minecraft:cooked_porkchop"),
    ("minecraft:chicken", "minecraft:cooked_chicken"),
    ("minecraft:mutton", "minecraft:cooked_mutton"),
    ("minecraft:rabbit", "minecraft:cooked_rabbit"),
    ("minecraft:potato", "minecraft:baked_potato"),
    ("minecraft:sand", "minecraft:glass"),
];

/// 燃料能烧几件：煤/木炭 8，原木 4，木板/木棍 2。
fn fuel_units(name: &str) -> u32 {
    match name {
        "minecraft:coal" | "minecraft:charcoal" => 8,
        "minecraft:coal_block" => 64,
        "minecraft:lava_bucket" => 64,
        _ => {
            if name.ends_with("_log") || name.ends_with("_stem") || name.ends_with("_wood") {
                4
            } else {
                2
            }
        }
    }
}

/// 从玩家背包（0..36）或指针仓库里扣掉 1 个指定物品。
fn take_one(host: &mut dyn ServerHost, player: PlayerRef, state: &mut Workshop, id: &str) -> bool {
    let Some(slots) = player.inventory_slots(host) else {
        return false;
    };
    for (slot, stack) in slots {
        if slot >= 36 {
            continue;
        }
        if stack.item().id(host) != id {
            continue;
        }
        let count = stack.count();
        if count <= 1 {
            let _ = player.set_inventory_slot(host, slot, None);
        } else {
            let mut rest = stack.clone();
            if rest.set_count(count - 1).is_err() {
                continue;
            }
            let _ = player.set_inventory_slot(host, slot, Some(rest));
        }
        return true;
    }
    for lane in state.lanes.iter_mut() {
        let Some(stack) = lane.as_ref() else { continue };
        if stack.item().id(host) != id {
            continue;
        }
        let count = stack.count();
        if count <= 1 {
            *lane = None;
            return true;
        }
        let mut rest = stack.clone();
        if rest.set_count(count - 1).is_ok() {
            *lane = Some(rest);
            return true;
        }
    }
    false
}

/// 虚拟熔炉：每 8 tick 烧一件，燃料从背包/指针仓库里扣，产物直接进玩家背包。
pub fn furnace_pass(host: &mut dyn ServerHost, player: PlayerRef, state: &mut Workshop, clock: u64) {
    state.smelt_len = 4;
    state.smelt_progress = if clock < state.smelt_cd && state.smelt_cd - clock < 4 {
        1.0 - ((state.smelt_cd - clock) as f32) / 4.0
    } else {
        1.0
    };
    if clock < state.smelt_cd {
        return;
    }
    state.smelt_cd = clock + 4;

    // 1) 收集手头所有物品名，找一件能烧的原料。
    let mut sources: Vec<String> = Vec::new();
    if let Some(slots) = player.inventory_slots(host) {
        for (slot, stack) in slots {
            if slot >= 36 {
                continue;
            }
            sources.push(stack.item().id(host));
        }
    }
    for lane in state.lanes.iter().flatten() {
        sources.push(lane.item().id(host));
    }
    let mut pick: Option<(String, String)> = None;
    for id in &sources {
        if let Some((input, output)) = SMELT_MAP.iter().find(|(input, _)| *input == id.as_str()) {
            pick = Some(((*input).to_owned(), (*output).to_owned()));
            break;
        }
    }
    let Some((input, output)) = pick else {
        return;
    };

    let Some(product)=crate::make_item(host,&output,1) else {return;};

    // 2) 燃料不足先补燃料：煤/木炭优先，其次原木、木板、木棍。
    if state.fuel_left == 0 {
        let mut fuel: Option<String> = None;
        for id in &sources {
            let solid = matches!(id.as_str(), "minecraft:coal" | "minecraft:charcoal")
                || id.ends_with("_log")
                || id.ends_with("_stem")
                || id.ends_with("_wood")
                || id.ends_with("_planks")
                || id == "minecraft:stick";
            if solid {
                fuel = Some(id.clone());
                break;
            }
        }
        let Some(fuel) = fuel else {
            return;
        };
        if !take_one(host, player, state, &fuel) {
            return;
        }
        state.fuel_left += fuel_units(&fuel);
        state.cur_fuel = Some(fuel.clone());
    }
    if state.fuel_left == 0 {
        return;
    }

    // 3) 扣原料、出产物、进玩家背包。
    if !take_one(host, player, state, &input) {
        return;
    }
    state.fuel_left -= 1;
    let delivered = match crate::give_stack_compat(host, player, product.clone()) {
        Ok(()) => true,
        Err(_) => {
            // 背包满了：产物先放指针仓库，合成/穿盔甲照样能读到。
            let _ = state.put(product);
            true
        }
    };
    if delivered {
        state.cur_input = Some(input.clone());
        state.cur_output = Some(output.clone());
        state.smelted += 1;
        state.smelted_out += 1;
        state.last_smelt = Some(output.clone());
        state.last_smelt_tick = clock;
        state.note(&output);
    }
}

fn furnace(
    host: &mut dyn ServerHost,
    player: PlayerRef,
    level: LevelRef,
    pos: [i32; 3],
    state: &mut Workshop,
    list: &[Entry],
    out_lane: Option<usize>,
    clock: u64,
) -> bool {
    let Some(output) = level.capability(host, &ITEMS, pos, Some(Direction::Down)) else {
        return false;
    };
    if let Some(expected) = &state.expected {
        if let Some(resource) = output.resource(host, 0)
            && let Some(stack) = resource.to_stack(1)
            && expected.matches(&stack)
        {
            let id = stack.item().id(host);
            let stack = stack;
            let result = host.transaction(|host, tx| {
                if output.extract(host, tx, 0, &resource, 1) != 1 {
                    return Err(());
                }
                if id.starts_with("minecraft:cooked_") || id == "minecraft:baked_potato" {
                    // 熟食直接送进玩家背包。
                    player.give_stack(host, stack).map_err(|_| ())?;
                } else if let Some(rest) = stash(&mut state.lanes, out_lane, stack) {
                    player.give_stack(host, rest).map_err(|_| ())?;
                }
                Ok::<_, ()>(())
            });
            if result.is_ok() {
                state.expected = None;
                state.smelted += 1;
                state.last_smelt = Some(id.clone());
                state.last_smelt_tick = clock;
                state.note(&id);
            }
        }
        return true;
    }
    let Some(input) = level.capability(host, &ITEMS, pos, Some(Direction::Up)) else {
        return false;
    };
    let Some(fuel) = level.capability(host, &ITEMS, pos, Some(Direction::North)) else {
        return false;
    };
    if input.amount(host, 0) != 0 || output.amount(host, 0) != 0 {
        return true;
    }
    let Some(entry) = list.iter().find(|entry| {
        matches!(
            entry.name.as_str(),
            "minecraft:raw_iron"
                | "minecraft:raw_gold"
                | "minecraft:raw_copper"
                | "minecraft:beef"
                | "minecraft:porkchop"
                | "minecraft:chicken"
                | "minecraft:mutton"
                | "minecraft:rabbit"
                | "minecraft:potato"
        )
            || is_log(&entry.name)
    }) else {
        return true;
    };
    let Ok(kind) = Identifier::parse("minecraft:smelting") else {
        return true;
    };
    let Some(single) = ItemResource::of(&entry.stack).to_stack(1) else {
        return true;
    };
    let Some(recipe) = level
        .recipe_for(host, &kind, &RecipeInput::Single(single))
        .ok()
        .flatten()
    else {
        return true;
    };
    if recipe.output.count() != 1 {
        return true;
    }
    let lit = level
        .block_state(host, pos)
        .and_then(|block| host.block_state_string(block))
        .is_some_and(|state| state.contains("lit=true"));
    let fuel_entry = if fuel.amount(host, 0) == 0 && !lit {
        list.iter()
            .find(|entry| entry.name == "minecraft:coal" || entry.name == "minecraft:charcoal")
            .or_else(|| {
                list.iter().find(|entry| {
                    entry.name == "minecraft:stick"
                        || entry.name.contains("_planks")
                        || is_log(&entry.name)
                })
            })
    } else {
        None
    };
    let (src, stack) = (entry.src, entry.stack.clone());
    let inserted = host.transaction(|host, tx| {
        if let Some(fuel_entry) = fuel_entry {
            if fuel.insert(host, tx, 0, &ItemResource::of(&fuel_entry.stack), 1) != 1 {
                return Err(());
            }
            if !take(host, player, &mut state.lanes, fuel_entry.src, 1) {
                return Err(());
            }
        }
        if input.insert(host, tx, 0, &ItemResource::of(&stack), 1) != 1 {
            return Err(());
        }
        if !take(host, player, &mut state.lanes, src, 1) {
            return Err(());
        }
        Ok::<_, ()>(())
    });
    let _ = single;
    if inserted.is_ok() {
        state.expected = Some(ItemResource::of(&recipe.output));
        state.last_smelt_tick = clock;
    }
    true
}
