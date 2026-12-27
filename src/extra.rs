//! 原版（Java 版 wheelchair）里的四个"生活类"自动化，移植到 wasm 侧：
//! 自动拾取掉落物、清理多余圆石、饥饿自动进食、暗处自动插火把。
//!
//! 每个函数都尽量做"少量、低频率"的操作，避免每 tick 全图扫描把服务端拖死。

use mod_api::{
    BlockUpdateFlags, HostBlockStates, ItemStack, LevelRef, LightLayer, PlayerRef, ServerHost,
};

fn can_magnet_pick(delay: Option<i32>, target: Option<u128>, thrower: Option<u128>, player: u128) -> bool {
    delay.is_some_and(|ticks| ticks == 0)
        && target.is_none_or(|id| id == player) && thrower != Some(player)
}

/// 拾取玩家附近 `radius` 格内的掉落物，返回拾到几堆。
pub fn pickup(
    host: &mut dyn ServerHost,
    player: PlayerRef,
    level: LevelRef,
    player_id: u128,
    radius: f64,
    blocked_entities: &[(u128, u128, u64)],
    clock: u64,
    cursor_logs: u32,
    cursor_minerals: &[u32;crate::MINERAL_TYPES],
    cursor_blocks: &[u32;crate::MINERAL_TYPES],
) -> u32 {
    let Some(anchor) = player.entity().position(host) else {
        return 0;
    };
    let limit = radius * radius;
    let mut got = 0;
    let min = anchor.map(|v| v - radius);
    let max = anchor.map(|v| v + radius);
    for entity in level.entities_in(host, min, max).unwrap_or_default().into_iter().take(72) {
        let Some(item) = host.item_entity(entity) else {
            continue;
        };
        let Some(pos) = entity.position(host) else {
            continue;
        };
        let dx = pos[0] - anchor[0];
        let dy = pos[1] - anchor[1];
        let dz = pos[2] - anchor[2];
        if dx * dx + dy * dy + dz * dz > limit {
            continue;
        }
        // 自动拾取不能绕过原版的拾取冷却、拾取归属或玩家手动扔出的物品。
        if !can_magnet_pick(item.pickup_delay(host), item.target(host),
            item.owner(host).and_then(|owner| owner.uuid(host)), player_id) {
            continue;
        }
        let entity_uuid = entity.uuid(host);
        if let Some(item_uuid) = entity_uuid
            && blocked_entities.iter().any(|(item, owner, until)| {
                *until > clock && *item == item_uuid && *owner == player_id
            })
        {
            continue;
        }
        let Some(stack) = item.stack(host) else {
            continue;
        };
        let id = stack.item().id(host);
        if stack.count() == 0 {
            entity.discard(host);
            continue;
        }
        // 工具自带熔炼：捡起来的生肉/粗矿直接按熟肉、锭的样子进包。
        let count = stack.count();
        let stack = match crate::auto_smelt(&id) {
            Some(out) => match crate::make_item(host, out, count) {
                Some(product) => product,
                None => stack,
            },
            None => stack,
        };
        // give_stack can report success even when /give spills back to the ground.
        // Only pull a stack we can fit; this also stops a full-inventory suction loop.
        let Some(slots) = player.inventory_slots(host) else { continue };
        if crate::is_log(&id) {
            let inv_logs:u32=slots.iter().filter(|(slot,held)| *slot<36&&crate::is_log(&held.item().id(host)))
                .map(|(_,held)|held.count()).sum();
            if stack.count()>crate::wood_room(inv_logs.saturating_add(cursor_logs)) {continue;}
        }
        let max = host.max_stack_size(stack.item()).unwrap_or(1);
        let occupied = slots.iter().filter(|(slot, _)| *slot < 36);
        let empty = 36u32.saturating_sub(occupied.clone().count() as u32);
        let room: u32 = occupied.clone().filter(|(_, held)| held.is_stackable_with(&stack))
            .map(|(_, held)| max.saturating_sub(held.count())).sum();
        if room.saturating_add(empty.saturating_mul(max)) < stack.count() {
            continue;
        }
        if let Some((index,weight))=crate::quota_drop(&id) {
            let mut mineral=cursor_minerals[index];
            let mut blocks=cursor_blocks[index];
            for (_,held) in occupied {
                let key=held.item().id(host);
                if let Some((i,w))=crate::quota_drop(&key) && i==index {
                    mineral=mineral.saturating_add(held.count().saturating_mul(w));
                    if w==9&&!key.starts_with("minecraft:raw_") {
                        blocks=blocks.saturating_add(held.count());
                    }
                }
            }
            if stack.count().saturating_mul(weight)>crate::material_capacity(index,mineral,blocks)
                || (weight==9&&!id.starts_with("minecraft:raw_") && crate::mineral_block_room(blocks)<stack.count()) {
                continue;
            }
        }
        if crate::give_stack_compat(host, player, stack).is_ok() {
            entity.discard(host);
            got += 1;
            if got >= 4 {
                break;
            }
        }
    }
    got
}

/// 圆石只留 `keep` 个，多出来的直接丢掉（原版 `autoDiscardJunk`）。
pub fn trim_cobble(host: &mut dyn ServerHost, player: PlayerRef, keep: u32) -> u32 {
    let Some(slots) = player.inventory_slots(host) else {
        return 0;
    };
    let mut total: u32 = 0;
    for (_, stack) in &slots {
        if stack.item().id(host) == "minecraft:cobblestone" {
            total = total.saturating_add(stack.count());
        }
    }
    if total <= keep {
        return 0;
    }
    let mut left = keep;
    let mut dropped = 0;
    for (slot, stack) in slots {
        if stack.item().id(host) != "minecraft:cobblestone" {
            continue;
        }
        let count = stack.count();
        let allowed = left.min(count);
        left -= allowed;
        if allowed == count {
            continue;
        }
        dropped += count - allowed;
        let write = if allowed == 0 {
            None
        } else {
            let mut trimmed = stack.clone();
            if trimmed.set_count(allowed).is_err() {
                None
            } else {
                Some(trimmed)
            }
        };
        let _ = player.set_inventory_slot(host, slot, write);
    }
    dropped
}

/// 饥饿值低就吃一口：只认熟食/面包/苹果这类基础食物。
pub fn eat(host: &mut dyn ServerHost, player: PlayerRef) -> bool {
    let Some(food) = player.food(host) else {
        return false;
    };
    // 饱和度快耗尽就补；饥饿值本身偏低当然也吃。
    if food.saturation > 0.5 && food.level >= 14 {
        return false;
    }
    let Some(slots) = player.inventory_slots(host) else {
        return false;
    };
    let mut target: Option<(u32, ItemStack, i32, f32)> = None;
    for (slot, stack) in slots {
        let id = stack.item().id(host);
        if let Some((nutrition, saturation)) = food_value(&id) {
            target = Some((slot, stack, nutrition, saturation));
            break;
        }
    }
    let Some((slot, stack, nutrition, saturation)) = target else {
        return false;
    };
    if !player.feed(host, nutrition, saturation) {
        return false;
    }
    let count = stack.count();
    let write = if count > 1 {
        let mut rest = stack;
        rest.set_count(count - 1).ok().map(|_| rest)
    } else {
        None
    };
    let _ = player.set_inventory_slot(host, slot, write);
    true
}

/// 熟食的营养值 / 饱和度修正（原版 `FoodProperties` 的常用档）。
fn food_value(id: &str) -> Option<(i32, f32)> {
    let value = match id {
        "minecraft:cooked_beef" | "minecraft:cooked_porkchop" => (8, 0.8),
        "minecraft:cooked_mutton" => (6, 0.8),
        "minecraft:cooked_chicken" => (6, 0.6),
        "minecraft:cooked_salmon" | "minecraft:cooked_cod" => (6, 0.6),
        "minecraft:cooked_rabbit" => (5, 0.6),
        "minecraft:bread" => (5, 0.6),
        "minecraft:baked_potato" => (5, 0.6),
        "minecraft:golden_carrot" => (6, 1.2),
        "minecraft:apple" => (4, 0.3),
        "minecraft:carrot" => (3, 0.6),
        "minecraft:melon_slice" => (2, 0.3),
        "minecraft:sweet_berries" => (2, 0.1),
        _ => return None,
    };
    Some(value)
}

/// 玩家附近太黑就插一支火把（原版 `autoTorches`）。返回是否插了一支。
pub fn place_torch(host: &mut dyn ServerHost, player: PlayerRef, level: LevelRef) -> bool {
    let Some(slots) = player.inventory_slots(host) else {
        return false;
    };
    let Some((slot, stack)) = slots
        .into_iter()
        .find(|(_, stack)| stack.item().id(host) == "minecraft:torch")
    else {
        return false;
    };
    let Some(anchor) = player.entity().block_position(host) else {
        return false;
    };
    let Some(torch) = host.block_state_id("minecraft:torch") else {
        return false;
    };
    // 只扫玩家周围 5×5、脚上一格到头顶，避免大范围写块。
    for dx in -2..=2i32 {
        for dz in -2..=2i32 {
            for dy in 0..=1i32 {
                let pos = [anchor[0] + dx, anchor[1] + dy, anchor[2] + dz];
                let Some(block) = level.block(host, pos) else {
                    continue;
                };
                if block.id(host) != "minecraft:air" {
                    continue;
                }
                let Some(below) = level.block(host, [pos[0], pos[1] - 1, pos[2]]) else {
                    continue;
                };
                let below_id = below.id(host);
                if below_id == "minecraft:air" || below_id.contains("water") || below_id.contains("lava") {
                    continue;
                }
                let bright = level
                    .brightness(host, LightLayer::Block, pos)
                    .unwrap_or(15);
                if bright > 3 {
                    continue;
                }
                if !matches!(
                    level.set_block(
                        host,
                        pos,
                        torch,
                        BlockUpdateFlags::NEIGHBORS | BlockUpdateFlags::CLIENTS
                    ),
                    Ok(true)
                ) {
                    continue;
                }
                let count = stack.count();
                let write = if count > 1 {
                    let mut rest = stack.clone();
                    rest.set_count(count - 1).ok().map(|_| rest)
                } else {
                    None
                };
                let _ = player.set_inventory_slot(host, slot, write);
                if let Some(sound) = host.block_states().sound(torch) {
                    level.play_sound(
                        host,
                        sound.place.as_ref(),
                        [pos[0] as f64 + 0.5, pos[1] as f64 + 0.5, pos[2] as f64 + 0.5],
                        mod_api::SoundSource::Blocks,
                        0.8,
                        1.0,
                    );
                }
                return true;
            }
        }
    }
    false
}

/// 自动搭路（原版 `autoBridge`）：脚底两格都是空的就补一格垫脚。
pub fn bridge(host: &mut dyn ServerHost, player: PlayerRef, level: LevelRef) -> bool {
    let Some(anchor) = player.entity().block_position(host) else {
        return false;
    };
    let Some(velocity) = player.entity().velocity(host) else {
        return false;
    };
    if velocity[0] * velocity[0] + velocity[2] * velocity[2] < 0.02 {
        return false;
    }
    let feet = [anchor[0], anchor[1] - 1, anchor[2]];
    let below = [feet[0], feet[1] - 1, feet[2]];
    for pos in [feet, below] {
        let Some(block) = level.block(host, pos) else {
            return false;
        };
        if block.id(host) != "minecraft:air" {
            return false;
        }
    }
    // 只在"底下还有实地"的两格坑里补，避免在悬崖/虚空里越搭越往下掉。
    let Some(floor) = level.block(host, [feet[0], feet[1] - 2, feet[2]]) else {
        return false;
    };
    let floor_id = floor.id(host);
    if floor_id == "minecraft:air" || floor_id.contains("water") || floor_id.contains("lava") {
        return false;
    }
    let Some(slots) = player.inventory_slots(host) else {
        return false;
    };
    let Some((slot, stack, id)) = slots.into_iter().find_map(|(slot, stack)| {
        let id = stack.item().id(host);
        bridge_material(&id).then_some((slot, stack, id))
    }) else {
        return false;
    };
    let Some(state) = host.block_state_id(&id) else {
        return false;
    };
    if !matches!(
        level.set_block(
            host,
            feet,
            state,
            BlockUpdateFlags::NEIGHBORS | BlockUpdateFlags::CLIENTS
        ),
        Ok(true)
    ) {
        return false;
    }
    let count = stack.count();
    let write = if count > 1 {
        let mut rest = stack;
        rest.set_count(count - 1).ok().map(|_| rest)
    } else {
        None
    };
    let _ = player.set_inventory_slot(host, slot, write);
    if let Some(sound) = host.block_states().sound(state) {
        level.play_sound(
            host,
            sound.place.as_ref(),
            [feet[0] as f64 + 0.5, feet[1] as f64 + 0.5, feet[2] as f64 + 0.5],
            mod_api::SoundSource::Blocks,
            0.6,
            0.95,
        );
    }
    true
}

fn bridge_material(id: &str) -> bool {
    matches!(
        id,
        "minecraft:cobblestone"
            | "minecraft:dirt"
            | "minecraft:stone"
            | "minecraft:andesite"
            | "minecraft:diorite"
            | "minecraft:granite"
            | "minecraft:deepslate"
            | "minecraft:netherrack"
            | "minecraft:blackstone"
    ) || id.ends_with("_planks")
        || id.ends_with("_slab")
}

/// 落地水（MLG）：掉得急、手上有水桶、下方 5 格内有地面时，在落点垫一格水。
pub fn mlg(host: &mut dyn ServerHost, player: PlayerRef, level: LevelRef, st: &mut crate::workshop::Workshop, clock: u64) {
    // 先把上次放的水收回来。
    if let Some((pos, at)) = st.water {
        if clock.saturating_sub(at) >= 25 {
            if let Some(air) = host.block_state_id("minecraft:air") {
                let _ = level.set_block(host, pos, air, BlockUpdateFlags::NEIGHBORS | BlockUpdateFlags::CLIENTS);
            }
            st.water = None;
        }
        return;
    }
    let Some(velocity) = player.entity().velocity(host) else {
        return;
    };
    if velocity[1] > -0.7 {
        return;
    }
    let Some(anchor) = player.entity().block_position(host) else {
        return;
    };
    let Some(slots) = player.inventory_slots(host) else {
        return;
    };
    let Some((slot, stack)) = slots
        .into_iter()
        .find(|(_, stack)| stack.item().id(host) == "minecraft:water_bucket")
    else {
        return;
    };
    let (slot, stack) = (slot, stack);
    // 往下找第一块实地，水就放在它上面那一格。
    let mut landing = None;
    for dy in 1..=6 {
        let pos = [anchor[0], anchor[1] - dy, anchor[2]];
        let Some(block) = level.block(host, pos) else { break };
        let id = block.id(host);
        if id != "minecraft:air" {
            landing = Some([pos[0], pos[1] + 1, pos[2]]);
            break;
        }
    }
    let Some(pos) = landing else { return };
    let Some(water) = host.block_state_id("minecraft:water[level=0]") else {
        return;
    };
    let Some(above) = level.block(host, pos) else { return };
    if above.id(host) != "minecraft:air" {
        return;
    }
    if !matches!(
        level.set_block(host, pos, water, BlockUpdateFlags::NEIGHBORS | BlockUpdateFlags::CLIENTS),
        Ok(true)
    ) {
        return;
    }
    // 水桶保留在背包里，收水后可以继续用（避免桶/水桶来回换导致错格）。
    let _ = (slot, stack);
    st.water = Some((pos, clock));
}

/// 往附近空着的末影门框里塞末影之眼。
fn phased_nearby(anchor: [i32;3], phase: u64, low: i32, high: i32) -> impl Iterator<Item=[i32;3]> {
    // Complete the same search area over multiple calls, keeping each callback bounded.
    const WIDTH: usize = 17;
    const PROBES: usize = 60;
    let total=WIDTH*WIDTH*(high-low+1) as usize;
    let begin=(phase as usize).wrapping_mul(PROBES)%total;
    (0..PROBES).map(move |v| {
        let index=(begin+v)%total;
        [anchor[0]+(index%WIDTH) as i32-8,anchor[1]+low+(index/(WIDTH*WIDTH)) as i32,
            anchor[2]+((index/WIDTH)%WIDTH) as i32-8]
    })
}

pub fn fill_eyes(host: &mut dyn ServerHost, player: PlayerRef, level: LevelRef, phase: u64) -> u32 {
    let Some(anchor) = player.entity().block_position(host) else {
        return 0;
    };
    let Some(slots) = player.inventory_slots(host) else {
        return 0;
    };
    let mut eyes = slots
        .iter()
        .filter(|(_, stack)| stack.item().id(host) == "minecraft:ender_eye")
        .map(|(_, stack)| stack.count())
        .sum::<u32>();
    if eyes == 0 {
        return 0;
    }
    let mut filled = 0;
    for pos in phased_nearby(anchor,phase,-4,4) {
        if eyes==0 || filled>=3 {break;}
        let Some(block)=level.block(host,pos) else {continue};
        if block.id(host)!="minecraft:end_portal_frame" {continue;}
        if level.block_property(host,pos,"eye").as_deref()==Some("true") {continue;}
        if !host.set_block_property(pos,"eye","true") {continue;}
        eyes-=1;
        filled+=1;
        consume_item(host,player,"minecraft:ender_eye",1);
    }
    filled
}

/// 从玩家背包扣掉 `count` 个 `id`。
fn consume_item(host: &mut dyn ServerHost, player: PlayerRef, id: &str, mut count: u32) -> bool {
    let Some(slots) = player.inventory_slots(host) else {
        return false;
    };
    let mut done = false;
    for (slot, stack) in slots {
        if count == 0 {
            break;
        }
        if stack.item().id(host) != id {
            continue;
        }
        let have = stack.count();
        let take = have.min(count);
        count -= take;
        let left = have - take;
        done = true;
        let write = if left == 0 {
            None
        } else {
            let mut rest = stack;
            rest.set_count(left).ok().map(|_| rest)
        };
        let _ = player.set_inventory_slot(host, slot, write);
    }
    done
}

/// 自动搭地狱门：黑曜石够 14 块、身边有一块平地就搭一个 4×5 门框并点亮。
/// 地狱门准备链：黑曜石够 10 个后，缺打火石就先挖沙砾凑燧石、
/// 用 1 铁锭 + 1 燧石做打火石，最后才搭门框并激活。
pub fn portal_prep(
    host: &mut dyn ServerHost,
    player: PlayerRef,
    level: LevelRef,
    built: &mut Option<[i32; 3]>,
    phase: u64,
) -> bool {
    if built.is_some() {
        return false;
    }
    let Some(slots) = player.inventory_slots(host) else {
        return false;
    };
    let obsidian: u32 = slots
        .iter()
        .filter(|(_, stack)| stack.item().id(host) == "minecraft:obsidian")
        .map(|(_, stack)| stack.count())
        .sum();
    if obsidian < 10 {
        return false;
    }
    let has_flint_steel = slots
        .iter()
        .any(|(_, stack)| stack.item().id(host) == "minecraft:flint_and_steel");
    if !has_flint_steel {
        let count_id = |id: &str| -> u32 {
            slots
                .iter()
                .filter(|(_, stack)| stack.item().id(host) == id)
                .map(|(_, stack)| stack.count())
                .sum()
        };
        let flint = count_id("minecraft:flint");
        let iron = count_id("minecraft:iron_ingot");
        if flint >= 1 && iron >= 1 {
            consume_item(host, player, "minecraft:flint", 1);
            consume_item(host, player, "minecraft:iron_ingot", 1);
            if let Some(tool) = crate::make_item(host, "minecraft:flint_and_steel", 1) {
                if player.give_stack(host, tool.clone()).is_err() {
                    // 消耗后通常空出了格子；兜底找一个空槽写入。
                    if let Some(empty) = (0..36u32).find(|slot| {
                        player
                            .inventory_slots(host)
                            .map(|ss| !ss.iter().any(|(s, _)| *s == *slot))
                            .unwrap_or(true)
                    }) {
                        let _ = player.set_inventory_slot(host, empty, Some(tool));
                    }
                }
            }
            return true;
        }
        mine_gravel_for_flint(host, player, level, phase);
        return false;
    }
    build_portal_at(host, player, level, built)
}

/// 在玩家身边挖沙砾，直到掉落燧石；沙砾本身不要（直接丢弃），
/// 避免一组组沙砾塞满背包。每次最多挖 8 块，分帧执行。
fn mine_gravel_for_flint(host: &mut dyn ServerHost, player: PlayerRef, level: LevelRef, phase:u64) {
    let Some(anchor) = player.entity().block_position(host) else {
        return;
    };
    // 背包连一个空位都没有时先不挖，防止燧石无处可放。
    let occupied = player
        .inventory_slots(host)
        .map(|ss| ss.iter().filter(|(slot, _)| *slot < 36).count())
        .unwrap_or(36);
    if occupied >= 36 {
        return;
    }
    let mut broken = 0u32;
    for pos in phased_nearby(anchor,phase,-4,2) {
        let dx=pos[0]-anchor[0];
        let dz=pos[2]-anchor[2];
        if dx*dx+dz*dz>64 {continue;}
        if !level.block(host,pos).is_some_and(|b|b.id(host)=="minecraft:gravel") {continue;}
        let Ok(Some(drops))=level.destroy_block(host,pos,true,None::<&ItemStack>,true)
            else {continue};
        for stack in drops {
            if stack.item().id(host)=="minecraft:flint" {let _=player.give_stack(host,stack);}
        }
        broken+=1;
        if broken>=3 {break;}
    }
}

pub fn build_portal_at(
    host: &mut dyn ServerHost,
    player: PlayerRef,
    level: LevelRef,
    built: &mut Option<[i32; 3]>,
) -> bool {
    if built.is_some() {
        return false;
    }
    let Some(anchor) = player.entity().block_position(host) else {
        return false;
    };
    let Some(slots) = player.inventory_slots(host) else {
        return false;
    };
    let obsidian = slots
        .iter()
        .filter(|(_, stack)| stack.item().id(host) == "minecraft:obsidian")
        .map(|(_, stack)| stack.count())
        .sum::<u32>();
    // 最小地狱门只要 10 块黑曜石（四个角可以空着）。
    if obsidian < 10 {
        return false;
    }
    let has_flint_steel = slots
        .iter()
        .any(|(_, stack)| stack.item().id(host) == "minecraft:flint_and_steel");
    if !has_flint_steel {
        return false;
    }
    let Some(obs) = host.block_state_id("minecraft:obsidian") else {
        return false;
    };
    // 在玩家正前方 3 格找一块能站门框的平地：脚下那层是实心、上面 5 层是空气。
    let facing = player.entity().direction(host).unwrap_or("north");
    let step = match facing {
        "north" => [0, -1],
        "south" => [0, 1],
        "west" => [-1, 0],
        _ => [1, 0],
    };
    // 朝南北移动时门平面沿 x 轴（axis=x）；朝东西时门平面沿 z 轴（axis=z）。
    let horizontal = if step[0] != 0 { 2usize } else { 0usize };
    let portal_state = if horizontal == 2 {
        "minecraft:nether_portal[axis=z]"
    } else {
        "minecraft:nether_portal[axis=x]"
    };
    let Some(portal) = host.block_state_id(portal_state) else {
        return false;
    };
    for dist in 2..=4i32 {
        let cx = anchor[0] + step[0] * dist;
        let cz = anchor[2] + step[1] * dist;
        let floor_y = anchor[1] - 1;
        let ground = level
            .block(host, [cx, floor_y, cz])
            .is_some_and(|b| b.id(host) != "minecraft:air");
        if !ground {
            continue;
        }
        let base = [cx, floor_y + 1, cz];
        let mut clear = true;
        for oh in -1..=2 {
            for oy in 0..=4 {
                let mut p = base;
                p[horizontal] += oh;
                p[1] += oy;
                if !level
                    .block(host, p)
                    .is_some_and(|b| b.id(host) == "minecraft:air")
                {
                    clear = false;
                }
            }
        }
        if !clear {
            continue;
        }
        // 10 块黑曜石的最小门框：上下各 2、左右各 3（不含四角）。
        let mut frame = Vec::new();
        for oh in 0..=1 {
            for dy in [-1, 3] {
                let mut p = base;
                p[horizontal] += oh;
                p[1] += dy;
                frame.push(p);
            }
        }
        for oy in 0..=2 {
            for oh in [-1, 2] {
                let mut p = base;
                p[horizontal] += oh;
                p[1] += oy;
                frame.push(p);
            }
        }
        let mut placed = 0;
        for pos in &frame {
            if matches!(
                level.set_block(host, *pos, obs, BlockUpdateFlags::NEIGHBORS | BlockUpdateFlags::CLIENTS),
                Ok(true)
            ) {
                placed += 1;
            }
        }
        if placed < 10 {
            continue;
        }
        let dimension = level.dimension_type(host).map(|d| d.id).unwrap_or_default();
        crate::remember_portal_frame(dimension, frame.clone());
        consume_item(host, player, "minecraft:obsidian", 10);
        for oh in 0..=1 {
            for oy in 0..=2 {
                let mut p = base;
                p[horizontal] += oh;
                p[1] += oy;
                let _ = level.set_block(
                    host,
                    p,
                    portal,
                    BlockUpdateFlags::NEIGHBORS | BlockUpdateFlags::CLIENTS,
                );
            }
        }
        *built = Some(base);
        return true;
    }
    false
}
