//! 速通阶段导演（0.11.17）。
//!
//! 主世界前期由挖掘/合成模块负责；进入地狱后这里接管节奏：
//! 1. 自动开启创造式飞行（写法与 flight.hmod 相同：直接改 abilities）；
//! 2. `/locate` 猪灵堡垒/要塞并把玩家传送过去；
//! 3. 身边有猪灵时，按固定保底比例用金锭换末影珍珠；
//! 4. 烈焰棒数量不够时继续指向下界要塞（战斗由通用攻击循环完成）；
//! 5. 珍珠和烈焰棒齐了搭回程门；
//! 6. 回到主世界后把烈焰棒做成烈焰粉、与珍珠合成末影之眼，并定位要塞。
//!
//! 所有结构定位都走原版指令并解析反馈坐标；这是"代跑图"式自动化，
//! 不做真正的寻路，避免在地狱岩地形里卡死。

use mod_api::{Commands, LevelRef, PlayerRef, ServerHost};
use mod_api::prelude::*;

use crate::workshop::Workshop;

/// 末影珍珠目标（珍珠原版一组最多 16 个）。
pub const PEARL_GOAL: u32 = 16;
/// 烈焰棒目标。
pub const ROD_GOAL: u32 = 10;
/// 保底交易：8 金锭 = 1 珍珠。
const GOLD_PER_PEARL: u32 = 8;
/// 猪灵交易/检测半径（平方距离）。
const PIGLIN_RANGE_SQ: f64 = 256.0;

/// 统计某物品在玩家背包与指针缓存里的总数。
pub fn count_id(
    host: &dyn ServerHost,
    player: PlayerRef,
    st: &Workshop,
    id: &str,
) -> u32 {
    let mut total = 0u32;
    for stack in st.lanes.iter().flatten() {
        if stack.item().id(host) == id {
            total += stack.count();
        }
    }
    if let Some(slots) = player.inventory_slots(host) {
        for (_, stack) in slots {
            if stack.item().id(host) == id {
                total += stack.count();
            }
        }
    }
    total
}

/// 每 tick 调用：地狱里维持飞行，离开地狱后关闭本模组强制的飞行。
pub fn update_flight(host: &mut dyn ServerHost, player: PlayerRef, in_nether: bool) {
    let Some(mut abilities) = player.abilities(host) else {
        return;
    };
    if in_nether {
        if !abilities.may_fly || !abilities.flying {
            abilities.may_fly = true;
            abilities.flying = true;
            abilities.fly_speed = 0.1;
            let _ = player.set_abilities(host, abilities);
        }
    } else if abilities.flying {
        // 生存模式回到主世界后落地，避免一直处于悬空飞行状态。
        abilities.flying = false;
        abilities.may_fly = false;
        let _ = player.set_abilities(host, abilities);
    }
}

/// 每 20 tick 跑一次的阶段逻辑，返回给 HUD 的进度提示。
pub fn tick(
    host: &mut dyn ServerHost,
    player: PlayerRef,
    level: LevelRef,
    st: &mut Workshop,
    clock: u64,
    allow_portal: bool,
) -> Option<String> {
    let dim = level
        .dimension_type(host)
        .map(|d| d.id)
        .unwrap_or_default();
    let in_nether = dim == "minecraft:the_nether";

    if in_nether {
        let pearls = count_id(host, player, st, "minecraft:ender_pearl");
        let rods = count_id(host, player, st, "minecraft:blaze_rod");

        if pearls < PEARL_GOAL {
            ensure_structure(
                host,
                player,
                st,
                clock,
                "minecraft:bastion_remnant",
                "猪灵堡垒",
            );
            barter_with_piglins(host, player, level, st);
            return Some(format!(
                "地狱阶段：金锭换珍珠 {pearls}/{PEARL_GOAL}（{GOLD_PER_PEARL}金=1珠）"
            ));
        }

        if rods < ROD_GOAL {
            ensure_structure(
                host,
                player,
                st,
                clock,
                "minecraft:fortress",
                "下界要塞",
            );
            return Some(format!("地狱阶段：猎杀烈焰人 {rods}/{ROD_GOAL} 根烈焰棒"));
        }

        if allow_portal {
            // 材料齐了：在地狱搭回程门（打火石/沙砾准备链也在里面）。
            let _ = crate::extra::portal_prep(
                host,
                player,
                level,
                &mut st.nether_portal,
                clock / 20,
            );
        }
        return Some("地狱阶段：材料齐全，搭建回程门".to_owned());
    }

    // 主世界：烈焰棒→烈焰粉→末影之眼，然后定位要塞。
    let rods = count_id(host, player, st, "minecraft:blaze_rod");
    let powder = count_id(host, player, st, "minecraft:blaze_powder");
    let eyes = count_id(host, player, st, "minecraft:ender_eye");
    // 还没进过地狱（没有任何烈焰系产物）时不抢 HUD、不跑末影阶段。
    if rods == 0 && powder == 0 && eyes == 0 {
        return None;
    }
    craft_eyes(host, player, st);
    if eyes >= 1 || rods >= ROD_GOAL {
        ensure_structure(
            host,
            player,
            st,
            clock,
            "minecraft:stronghold",
            "要塞",
        );
    }
    if eyes >= 1 {
        Some(format!("主世界：末影之眼 {eyes} 个，已定位/传送要塞"))
    } else {
        Some("主世界：合成末影之眼并寻找要塞".to_owned())
    }
}

/// 用 `/locate structure` 找结构，成功后直接把玩家传过去。
fn ensure_structure(
    host: &mut dyn ServerHost,
    player: PlayerRef,
    st: &mut Workshop,
    clock: u64,
    structure: &str,
    label: &str,
) {
    if st.travel_key != structure {
        st.travel_key = structure.to_owned();
        st.travel_pos = None;
        st.travel_tped = false;
        st.travel_cd = 0;
    }

    if st.travel_pos.is_none() {
        if clock < st.travel_cd {
            return;
        }
        let Some(name) = player.name(host) else {
            st.travel_cd = clock + 100;
            return;
        };
        let locate = format!(
            "execute as {name} at @s run locate structure {structure}"
        );
        let result = host.commands().run_command_with_output(&locate);
        let text = result.feedback.join(" ");
        if result.success {
            if let Some(pos) = parse_xyz(&text) {
                st.travel_pos = Some(pos);
            } else {
                st.travel_cd = clock + 200;
            }
        } else {
            // 该维度暂时没找到（区块/搜索半径），过 10 秒再试。
            st.travel_cd = clock + 200;
        }
    }

    if let Some(pos) = st.travel_pos
        && !st.travel_tped
    {
        let Some(name) = player.name(host) else {
            return;
        };
        // y 抬高 2 格，降低卡在结构方块里窒息的概率。
        let tp = format!(
            "tp {name} {} {} {}",
            pos[0],
            pos[1] + 2,
            pos[2]
        );
        if host.commands().run_command(&tp) {
            st.travel_tped = true;
        }
    }
    let _ = label;
}

/// 解析 locate 反馈里的 `[x, y, z]`。
fn parse_xyz(text: &str) -> Option<[i32; 3]> {
    let start = text.find('[')?;
    let end = text[start + 1..].find(']')? + start + 1;
    let inner = &text[start + 1..end];
    let nums: Vec<i32> = inner
        .split(',')
        .filter_map(|part| part.trim().parse::<i32>().ok())
        .collect();
    if nums.len() >= 3 {
        Some([nums[0], nums[1], nums[2]])
    } else {
        None
    }
}

/// 身边 16 格内有成年猪灵时，按保底比例扣金锭、发珍珠。
fn barter_with_piglins(
    host: &mut dyn ServerHost,
    player: PlayerRef,
    level: LevelRef,
    st: &Workshop,
) {
    let Some(anchor) = player.entity().position(host) else {
        return;
    };
    let near = level
        .all_entities(host)
        .unwrap_or_default()
        .into_iter()
        .any(|entity| {
            let is_piglin = entity
                .kind(host)
                .map(|key| key.id(host) == "minecraft:piglin")
                .unwrap_or(false);
            if !is_piglin {
                return false;
            }
            entity
                .position(host)
                .map(|pos| {
                    let dx = pos[0] - anchor[0];
                    let dy = pos[1] - anchor[1];
                    let dz = pos[2] - anchor[2];
                    dx * dx + dy * dy + dz * dz <= PIGLIN_RANGE_SQ
                })
                .unwrap_or(false)
        });
    if !near {
        return;
    }

    let gold = count_id(host, player, st, "minecraft:gold_ingot");
    if gold < GOLD_PER_PEARL {
        return;
    }
    if !consume_inv(host, player, "minecraft:gold_ingot", GOLD_PER_PEARL) {
        return;
    }
    if let Some(pearl) = crate::make_item(host, "minecraft:ender_pearl", 1)
        && player.give_stack(host, pearl.clone()).is_err()
    {
        // 背包满时找空槽兜底。
        if let Some(empty) = (0..36u32).find(|slot| {
            player
                .inventory_slots(host)
                .map(|ss| !ss.iter().any(|(s, _)| s == slot))
                .unwrap_or(true)
        }) {
            let _ = player.set_inventory_slot(host, empty, Some(pearl));
        }
    }
}

/// 从玩家主背包扣指定数量物品。
fn consume_inv(
    host: &mut dyn ServerHost,
    player: PlayerRef,
    id: &str,
    mut count: u32,
) -> bool {
    let Some(slots) = player.inventory_slots(host) else {
        return false;
    };
    let mut ok = false;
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
        let write = if left == 0 {
            None
        } else {
            let mut rest = stack;
            let _ = rest.set_count(left);
            Some(rest)
        };
        let _ = player.set_inventory_slot(host, slot, write);
        ok = true;
    }
    ok && count == 0
}

/// 烈焰棒→烈焰粉（1→2），烈焰粉+珍珠→末影之眼；每次调用走一步。
fn craft_eyes(host: &mut dyn ServerHost, player: PlayerRef, st: &Workshop) {
    let pearls = count_id(host, player, st, "minecraft:ender_pearl");
    let powder = count_id(host, player, st, "minecraft:blaze_powder");
    let rods = count_id(host, player, st, "minecraft:blaze_rod");
    let eyes = count_id(host, player, st, "minecraft:ender_eye");

    // 已经能给每颗珍珠配一份粉就不再拆烈焰棒。
    if powder < pearls && rods >= 1 {
        if consume_inv(host, player, "minecraft:blaze_rod", 1)
            && let Some(powder) = crate::make_item(host, "minecraft:blaze_powder", 2)
        {
            let _ = player.give_stack(host, powder);
        }
        return;
    }

    if eyes < pearls.min(powder)
        && consume_inv(host, player, "minecraft:blaze_powder", 1)
        && consume_inv(host, player, "minecraft:ender_pearl", 1)
        && let Some(eye) = crate::make_item(host, "minecraft:ender_eye", 1)
    {
        let _ = player.give_stack(host, eye);
    }
}
