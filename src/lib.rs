// 虚拟鼠标群 v0.5.0：多任务指针 + 每根指针一格背包 + 自动攻击/护甲 + 急迫挖掘
// + 游戏内参数菜单（原版按钮）。
mod extra;
mod speedrun;
mod workshop;

use mod_api::{
    BlockKey, BlockState, ClientDisconnectingEvent, ClientHost, ClientTickPostEvent, ClientTickPreEvent,
    DrawContext, EntityUuid, Flow, GameMode, GuiRenderPostEvent, Hand, Heightmap, Hooks,
    HostBlockStates, ItemStack, ItemTossEvent, KeyRegistration, LevelRandomHost,
    LevelRef, LivingShieldBlockEvent,
    MobCategory, MouseButtonPreEvent, PlayerAbilities, PlayerRef,
    Registrar, RegistrationContext, RenderLevelStage, RenderLevelStageEvent,
    ScreenMouseButtonPressedPreEvent, ScreenMouseButtonReleasedPreEvent, ScreenMouseDraggedPreEvent,
    CrosshairTarget, Deflection, ScreenRenderPostEvent, ServerHost, ServerTickEvent, ServerTickPhase,
    SettingSpec,
    SoundPlay, SoundSource, Text, TouchInputEvent, WorldDepth, WorldLine, WorldQuad,
};
use std::collections::{HashMap, VecDeque};
use std::sync::Mutex;
use mod_api::prelude::*;
use workshop::Workshop;

const MOD_ID: &str = "wheelchair";

/// 玩家身上（含副手/背包）是否有盾牌，由 server tick 刷新，供受伤 hook 读取。
static SHIELD_READY: std::sync::atomic::AtomicBool =
    std::sync::atomic::AtomicBool::new(false);
/// 已由模组搭出的地狱门框坐标（按维度隔离）。即使门没点燃、
/// 或玩家切过维度导致 Workshop 重置，也不能被自动挖掘拆掉。
static PROTECTED_FRAMES: Mutex<Vec<(String, Vec<[i32; 3]>)>> = Mutex::new(Vec::new());

pub fn remember_portal_frame(dimension: String, frame: Vec<[i32; 3]>) {
    let mut guard = PROTECTED_FRAMES.lock().unwrap();
    guard.push((dimension, frame));
    if guard.len() > 12 {
        guard.remove(0);
    }
}

/// 指针接近目标的统一速度（格/tick，约等于创造飞行速度）。
/// 飞行时长只由起点到方块的距离决定，不按矿石/木头任务加速。
const FLIGHT_BLOCKS_PER_TICK: f64 = 0.5;
const MIN_FLIGHT_TICKS: u16 = 3;
const MAX_FLIGHT_TICKS: u16 = 420;

fn flight_ticks(from: [f64; 3], to: [i32; 3]) -> u16 {
    let distance = distance_sq(from, center(to)).sqrt();
    let ticks = (distance / FLIGHT_BLOCKS_PER_TICK).ceil() as u16;
    ticks.clamp(MIN_FLIGHT_TICKS, MAX_FLIGHT_TICKS)
}
/// 指针的本地工作半径（10 格）。
const WORK_RANGE: f64 = 100.0;
/// Horizontally capped; vertical reach follows the survey bands.
const ORE_RADIUS: i32 = 96;
fn ore_in_range(eye: [f64;3], pos: [i32;3]) -> bool {
    let [x,y,z]=center(pos);
    (x-eye[0]).hypot(z-eye[2]) <= f64::from(ORE_RADIUS) && (y-eye[1]).abs() <= 144.0
}
/// 已锁定的怪离开 18 格就放弃，避免跟太远。
const COMBAT_DISENGAGE_RANGE_SQ: f64 = 324.0;
/// 怪贴近到 16 格内时，允许战斗指针抢占挖矿指针。
const COMBAT_ENGAGE_RANGE_SQ: f64 = 256.0;
/// 指针自身与目标的接触距离平方（1.5 格）。
const CONTACT_RANGE_SQ: f64 = 2.25;
const COMBAT_STEP: f64 = 0.68;
/// 火焰弹拦截索敌半径平方（16 格）。
const FIREBALL_SCAN_RANGE_SQ: f64 = 256.0;
/// 火焰弹反弹距离平方（10 格）。
const FIREBALL_REACH_SQ: f64 = 100.0;
/// 远程缓存里的一条目标。
#[derive(Clone)]
struct Remote {
    pos: [i32; 3],
    job: Job,
    /// 距离玩家的平方距离，HUD 里按它排序。
    dist: f64,
    /// 方块短名（用来显示中文名）。
    name: String,
}
const CLIENT_ORE_PROBES: usize = 96;
const ORE_HIT_LIMIT: usize = 192;
const NEIGHBORS: [[i32;3];6]=[[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1],[0,0,-1]];

#[derive(Default)]
struct OreScout {
    dimension: Option<mod_api::DimensionKey>,
    base: Option<[i32;3]>,
    cursors: [usize;4],
    refresh: usize,
    hits: Vec<Remote>,
    lookup: HashMap<BlockKey,Option<(&'static str,Job)>>,
    vein: VecDeque<[i32;3]>,
}
#[derive(Clone,Copy)]
struct OreBand { radius:i32, min:i32, max:i32 }

fn survey_bands(base_y:i32, min:i32, max:i32) -> [OreBand;4] {
    // Four overlapping sweeps ensure deep ore, nearby iron and farther chunks all
    // get a slice of time. Even sampling, rather than finishing each flat layer.
    let (deep_min,deep_max) = if min <= -48 {(-61,-43)} else {(base_y-22,base_y+4)};
    [OreBand{radius:16,min:base_y-16,max:base_y+8},
     OreBand{radius:23,min:deep_min,max:deep_max},
     OreBand{radius:48,min:base_y-49,max:base_y+12},
     OreBand{radius:ORE_RADIUS,min:base_y.saturating_sub(142).max(min),max:base_y+17}]
        .map(|b|OreBand{radius:b.radius,min:b.min.max(min),max:b.max.min(max)})
}

fn survey_point(base:[i32;3], band:OreBand, cursor:&mut usize, salt:usize)->Option<[i32;3]> {
    if band.min>band.max { return None; }
    let width=(band.radius*2+1) as usize;
    let total=width*width*(band.max-band.min+1) as usize;
    let mask=total.next_power_of_two()-1;
    // Reversible mixing in a power-of-two domain gives distributed samples without
    // a giant offset table, grid aliasing or duplicate probes within one cycle.
    let index=loop {
        let mut n=(*cursor).wrapping_add(salt)&mask;
        *cursor=cursor.wrapping_add(1)&mask;
        n^=n>>9;
        n=n.wrapping_mul(0x9e3779b1)&mask;
        n^=n>>7;
        n=n.wrapping_mul(0x85ebca77)&mask;
        n^=n>>5;
        if n<total {break n;}
    };
    Some([base[0]+(index%width) as i32-band.radius,band.min+(index/(width*width)) as i32,
        base[2]+((index/width)%width) as i32-band.radius])
}

fn scan_client_ore(
    host:&dyn ClientHost, level:LevelRef, pos:[f64;3], scout:&mut OreScout, ores:bool, portal:bool,
) {
    let now=pos.map(|v|v.floor() as i32);
    if scout.dimension!=Some(level.dimension()) {
        *scout=OreScout{dimension:Some(level.dimension()),..OreScout::default()};
    }
    if scout.base.is_none_or(|base| (base[0]-now[0]).abs()>20 ||
        (base[2]-now[2]).abs()>20 || (base[1]-now[1]).abs()>12)
    {
        scout.base=Some(now);
        scout.cursors=[0;4];
        scout.vein.clear();
        scout.hits.retain(|h|ore_in_range(pos,h.pos));
    }
    let Some((bottom,height))=level.height(host) else { scout.hits.clear();return };
    if height<=0 { return; }
    let base=scout.base.unwrap_or(now);
    let bands=survey_bands(base[1],bottom,bottom.saturating_add(height-1));
    // One hook does at most 96 reads, including stale entries and vein neighbors.
    for probe in 0..CLIENT_ORE_PROBES {
        let refresh=probe<4 && !scout.hits.is_empty();
        let p=if refresh {
            scout.refresh%=scout.hits.len();
            let p=scout.hits[scout.refresh].pos;
            scout.refresh+=1;
            p
        } else if probe<12 && !scout.vein.is_empty() {
            scout.vein.pop_front().unwrap()
        } else {
            let band=match probe%12 {0..=2=>0,3..=6=>1,7..=9=>2,_=>3};
            let Some(p)=survey_point(base,bands[band],&mut scout.cursors[band],band*719) else {continue};
            p
        };
        if !ore_in_range(pos,p) {continue;}
        let found=level.block(host,p).and_then(|block| {
            if scout.lookup.len()>=512 && !scout.lookup.contains_key(&block) {scout.lookup.clear();}
            *scout.lookup.entry(block).or_insert_with(|| {
                let id=block.id(host);
                let short=id.strip_prefix("minecraft:")?;
                if is_disabled_ore(short) { return None; }
                if let Some(&canonical)=ORE_IDS.iter().find(|&&n|n==short) {
                    return Some((canonical,Job::Ore));
                }
                match short {
                    "obsidian"=>Some(("obsidian",Job::Stone)),
                    _=>None,
                }
            })
        }).filter(|(_,j)|match j {Job::Ore=>ores,Job::Stone=>portal,_=>true});
        let existing=scout.hits.iter().position(|h| h.pos==p);
        let Some((name,job))=found else {
            if let Some(i)=existing {
                scout.hits.swap_remove(i);
                if refresh {scout.refresh=i;}
            }
            continue;
        };
        let dist=distance_sq(center(p),pos);
        if let Some(i)=existing {
            let hit=&mut scout.hits[i];
            hit.dist=dist;
            if hit.name!=name { hit.name=name.into();hit.job=job; }
            continue;
        }
        let hit=Remote{pos:p,job,dist,name:name.into()};
        let group=quota_index(name);
        let same=|h:&Remote|quota_index(&h.name)==group;
        let group_full=scout.hits.iter().filter(|h|same(h)).count()>=24;
        if group_full || scout.hits.len()>=ORE_HIT_LIMIT {
            let rank=|h:&Remote| distance_sq(center(h.pos),pos);
            let Some((i,worst))=scout.hits.iter().enumerate().filter(|(_,h)| !group_full || same(h))
                .max_by(|(_,a),(_,b)|rank(a).total_cmp(&rank(b))) else {continue};
            if rank(worst)<=rank(&hit) {continue;}
            scout.hits.swap_remove(i);
        }
        scout.hits.push(hit);
        if job==Job::Ore && scout.vein.len()<48 {
            for [dx,dy,dz] in NEIGHBORS {
                let neighbor=[p[0]+dx,p[1]+dy,p[2]+dz];
                if !scout.vein.contains(&neighbor) { scout.vein.push_back(neighbor); }
            }
        }
    }
}

#[derive(Clone, Default)]
struct WoodScout {
    cursors: [usize;3],
    refresh: usize,
    center: Option<[i32;3]>,
    found: Vec<Remote>,
}

const WOOD_SCOUT_RADIUS:i32=96;
const WOOD_COLUMNS_PER_SCAN:usize=48;
fn wood_in_range(eye:[f64;3],pos:[i32;3])->bool {
    let [x,y,z]=center(pos);
    (x-eye[0]).hypot(z-eye[2])<=f64::from(WOOD_SCOUT_RADIUS) && (y-eye[1]).abs()<=112.0
}

pub(crate) const MINERAL_TYPES:usize=7;
const ORE_TURN_COST:f64=2400.0;
fn ore_schedule_cost(active_or_rank:usize,last:[u64;MINERAL_TYPES],index:usize)->f64 {
    // Recent successful assignments are politely moved behind older ore kinds,
    // independent of whether the player uses one pointer or multiple pointers.
    let older=last.iter().filter(|&&tick|tick<last[index]).count();
    (active_or_rank*MINERAL_TYPES+older) as f64*ORE_TURN_COST
}
const MAX_MINERAL_BLOCKS:u32=64;
const ORE_LOOSE_LIMIT:u32=64;
const MINERAL_BLOCK_VALUE:u32=9;
const MINERAL_MAP:[(usize,&str,&str,u32);6]=[
    (0,"minecraft:iron_ingot","minecraft:iron_block",ORE_LOOSE_LIMIT),
    (1,"minecraft:gold_ingot","minecraft:gold_block",ORE_LOOSE_LIMIT),
    (2,"minecraft:diamond","minecraft:diamond_block",ORE_LOOSE_LIMIT),
    (3,"minecraft:coal","minecraft:coal_block",32),
    (5,"minecraft:redstone","minecraft:redstone_block",ORE_LOOSE_LIMIT),
    (6,"minecraft:lapis_lazuli","minecraft:lapis_block",ORE_LOOSE_LIMIT),
];

const MAX_CURSORS: usize = 32;
const WOOD_LIMIT: u32 = 64;
const LOCAL_PROBES: usize = 64;
const ASSIGN_PROBES: usize = 24;
const MINING_LANES_PER_TICK: usize = 6;

fn wood_room(count: u32) -> u32 { WOOD_LIMIT.saturating_sub(count) }

#[derive(Clone)]
struct LocalHit {
    pos: [i32; 3],
    id: String,
}

#[derive(Default)]
struct LocalScout {
    anchor: Option<[i32; 3]>,
    next: usize,
    hits: Vec<LocalHit>,
}

fn local_offsets() -> &'static [[i32; 3]] {
    static OFFSETS: std::sync::OnceLock<Vec<[i32; 3]>> = std::sync::OnceLock::new();
    OFFSETS.get_or_init(|| {
        let mut offsets: Vec<[i32;3]> = Vec::new();
        for y in -11..=8 {
            for x in -7..=7 {
                for z in -7..=7 {
                    if x*x+z*z <= 56 { offsets.push([x,y,z]); }
                }
            }
        }
        offsets.sort_unstable_by_key(|[x,y,z]| (x*x+z*z+(y+1)*(y+1), y.abs(), *x, *z, *y));
        offsets
    })
}

fn scan_local(host: &dyn ServerHost, level: LevelRef, eye: [f64; 3], scout: &mut LocalScout) {
    let base = eye.map(|v| v.floor() as i32);
    if scout.anchor.is_none_or(|a| distance_sq(a.map(f64::from), base.map(f64::from)) > 9.0) {
        scout.anchor = Some(base);
        scout.next = 0;
        scout.hits.clear();
    }
    let origin = scout.anchor.unwrap_or(base);
    let offsets = local_offsets();
    for _ in 0..LOCAL_PROBES {
        let [x,y,z] = offsets[scout.next];
        scout.next = (scout.next + 1) % offsets.len();
        let pos = [origin[0]+x,origin[1]+y,origin[2]+z];
        if let Some(index) = scout.hits.iter().position(|hit| hit.pos == pos) {
            scout.hits.swap_remove(index);
        }
        let Some(block) = level.block(host, pos) else { continue };
        let id = block.id(host);
        let short=id.strip_prefix("minecraft:").unwrap_or(&id);
        if is_log(short) || starter_stone_source(short) || is_sculk_block(short) {
            scout.hits.push(LocalHit { pos, id });
        }
    }
    if scout.hits.len() > 512 {
        scout.hits.select_nth_unstable_by(512, |a,b|
            local_cache_score(a,eye).total_cmp(&local_cache_score(b,eye)));
        scout.hits.truncate(512);
    }
}

fn local_cache_score(hit: &LocalHit, eye: [f64;3]) -> f64 {
    let short = hit.id.strip_prefix("minecraft:").unwrap_or(&hit.id);
    distance_sq(center(hit.pos),eye) - if is_log(short) { 100.0 } else { 0.0 }
}

fn is_air_or_liquid(id: &str) -> bool {
    matches!(id,"air"|"cave_air"|"void_air"|"water"|"lava"|"bubble_column"|
        "bedrock"|"barrier"|"end_portal_frame"|"end_portal"|"end_gateway"|"nether_portal")
}

fn starter_stone_source(id: &str) -> bool {
    matches!(id.strip_prefix("minecraft:").unwrap_or(id),
        "stone" | "cobblestone" | "deepslate" | "cobbled_deepslate" | "blackstone")
}

fn stone_tool_material(id: &str) -> bool {
    matches!(id, "minecraft:cobblestone" | "minecraft:cobbled_deepslate" | "minecraft:blackstone")
}

const TRAIL_LENGTH: usize = 13;
/// 工作台 / 熔炉的认领半径（平方，4.5 格 = 20.25）。
const STATION_RANGE: f64 = 20.25;
/// 指针图标的基础尺寸（可在游戏里的参数菜单直接调）。
const POINTER_SCALE: f64 = 0.18;
/// 实际模型相对旧版本再缩小一半；保留设置项的调节比例。
const POINTER_RENDER_SCALE: f64 = 0.5;
/// 头顶工具图标只在玩家附近绘制，避免几十个指针同时提交物品渲染。
const TOOL_ICON_RANGE_SQ: f64 = 16.0 * 16.0;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Job {
    Wood,
    Stone,
    StarterStone,
    Ore,
    Sculk,
    Craft,
    Smelt,
    Hunt,
    Idle,
}

/// 多任务：每根指针轮流担任一种活儿，互不重复（超过 6 根再循环）。
impl Job {
    #[allow(dead_code)]
    fn label(self) -> &'static str {
        match self {
            Job::Wood => "挖木",
            Job::Stone | Job::StarterStone => "挖石",
            Job::Ore => "找矿",
            Job::Sculk => "幽匿",
            Job::Craft => "合成",
            Job::Smelt => "烧制",
            Job::Hunt => "猎杀",
            Job::Idle => "环绕",
        }
    }

    #[allow(dead_code)]
    fn mining(self) -> bool {
        matches!(self, Job::Wood | Job::Stone | Job::StarterStone | Job::Ore | Job::Sculk)
    }

    fn color(self) -> u32 {
        match self {
            Job::Wood => 0xff6fd4a0,
            Job::Stone | Job::StarterStone => 0xffb9c4d2,
            Job::Ore => 0xffffd479,
            Job::Sculk => 0xff54e6c8,
            Job::Craft => 0xff9eeaff,
            Job::Smelt => 0xffffa07a,
            Job::Hunt => 0xffff8f8f,
            Job::Idle => 0xff8fa8c0,
        }
    }
}

#[derive(Clone, Copy)]
struct Controls {
    player: u128,
    active: bool,
    count: usize,
    logs: bool,
    stone: bool,
    ores: bool,
    build: bool,
    cook: bool,
    attack: bool,
    hunt_animals: bool,
    armor: bool,
    soil: bool,
    leaves: bool,
    other: bool,
    deny_container: bool,
    deny_station: bool,
    deny_redstone: bool,
    deny_decor: bool,
    craft_tools: bool,
    craft_torch: bool,
    craft_station: bool,
    craft_planks: bool,
    pickup: bool,
    junk: bool,
    eat: bool,
    torch: bool,
    bridge: bool,
    portal: bool,
    eye: bool,
    mlg: bool,
    nether_auto: bool,
    playing: bool,
}

#[derive(Clone, Copy)]
struct Target {
    pos: [i32; 3],
    block: BlockKey,
    material: Option<usize>,
    job: Job,
    step: u16,
    flight_ticks: u16,
    from: [f64; 3],
    hit: [f64; 3],
    progress: f32,
    beat: u8,
}

#[derive(Clone, Copy)]
struct Hunt {
    uuid: u128,
    pos: [f64; 3],
    projectile: bool,
    next_strike: u64,
}

#[derive(Clone, Copy)]
struct BlockedPickup {
    item: u128,
    player: u128,
    until: u64,
}

#[derive(Clone)]
struct Cursor {
    trail: VecDeque<[f64; 3]>,
    target: bool,
    job: Job,
}

/// 渲染线程使用的定长轨迹快照，避免每帧为每个指针分配 Vec/VecDeque。
#[derive(Clone, Copy)]
struct CursorFrame {
    points: [[f64; 3]; TRAIL_LENGTH],
    len: usize,
    target: bool,
    job: Job,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Action {
    CountDown,
    CountUp,
    SizeDown,
    SizeUp,
    Logs,
    Stone,
    Ores,
    RemoteMine,
    RemoteGather,
    ToggleWork,
    Soil,
    Leaves,
    Other,
    Build,
    Cook,
    Attack,
    HuntAnimals,
    Armor,
    DenyContainer,
    DenyStation,
    DenyRedstone,
    DenyDecor,
    Tab(u8),
    CraftTools,
    CraftTorch,
    CraftStation,
    CraftPlanks,
    Pickup,
    Junk,
    Bridge,
    Portal,
    Eye,
    Mlg,
    Eat,
    Torch,
    Place,
    Reset,
    /// 把准星指向的方块加入/移出挖掘白名单、黑名单。
    AddAllow,
    AddDeny,
    DelAllow(usize),
    DelDeny(usize),
    Close,
}




struct State {
    owns_server: bool,
    remote_target: Option<([i32;3],Job)>,
    visual_clock: u64,
    work_enabled: bool,
    work_key: bool,
    menu_touch: Option<u64>,
    menu_mouse: bool,
    menu_button: Option<[f32;4]>,
    flight_before: Option<(u128,PlayerAbilities)>,
    remote_attack: bool,
    remote_ticks: u16,
    controls: Option<Controls>,
    keyboard: bool,
    key_down: bool,
    menu_key: bool,
    close_request: bool,
    /// 上一帧画出来的控件矩形（按下时按 GUI 坐标直接命中）。
    hits: Vec<([f32; 4], Action)>,
    /// Read-only ore positions from the local client world.
    ore_scout: OreScout,
    ore_served: [u64;MINERAL_TYPES],
    /// 开局原木的地表分帧搜索缓存。
    wood_scout: WoodScout,
    local_scout: LocalScout,
    /// 侦察到的战略目标提示（文本, 时钟）。
    scout_note: Option<(String, u64)>,
    /// 玩家自己维护的挖掘白名单/黑名单（短名，不含 minecraft:）。
    allow_list: Vec<String>,
    deny_list: Vec<String>,
    /// 在背包/聊天等界面上叠一层参数面板（这些界面能拿到鼠标坐标）。
    panel_open: bool,
    tab: u8,
    panel_pos: Option<[f32; 2]>,
    /// 拖动：按下时的光标、按下时的面板位置。
    drag: Option<[f32; 4]>,
    tap_clock: u64,
    panel: [f32; 4],
    ui_size: [f32; 2],
    pending_open: bool,
    level: Option<LevelRef>,
    targets: [Option<Target>; MAX_CURSORS],
    hunts: [Option<Hunt>; MAX_CURSORS],
    visuals: Vec<Cursor>,
    work: Workshop,
    mined: u32,
    kills: u32,
    clock: u64,
    appearance: u8,
    pointer: f64,
    slot_shown: [(Option<String>, u32); MAX_CURSORS],
    blocked_pickups: Vec<BlockedPickup>,
}

impl Default for State {
    fn default() -> Self {
        Self {
            owns_server: false,
            remote_target: None,
            visual_clock: 0,
            work_enabled: true,
            work_key: false,
            menu_touch: None,
            menu_mouse: false,
            menu_button: None,
            flight_before: None,
            remote_attack: false,
            remote_ticks: 0,
            controls: None,
            keyboard: true,
            key_down: false,
            menu_key: false,
            close_request: false,
            hits: Vec::new(),
            ore_scout: OreScout::default(),
            ore_served: [0;MINERAL_TYPES],
            wood_scout: WoodScout::default(),
            local_scout: LocalScout::default(),
            scout_note: None,
            allow_list: Vec::new(),
            deny_list: Vec::new(),
            panel_open: false,
            tab: 0,
            panel_pos: None,
            drag: None,
            tap_clock: 0,
            panel: [0.0; 4],
            ui_size: [320.0, 240.0],
            pending_open: false,
            level: None,
            targets: [None; MAX_CURSORS],
            hunts: [None; MAX_CURSORS],
            visuals: Vec::new(),
            work: Workshop::default(),
            mined: 0,
            kills: 0,
            clock: 0,
            appearance: 0,
            pointer: POINTER_SCALE,
            slot_shown: std::array::from_fn(|_| (None, 0)),
            blocked_pickups: Vec::new(),
        }
    }
}

#[derive(Default)]
struct Wheelchair {
    state: Mutex<State>,
}

fn center(pos: [i32; 3]) -> [f64; 3] {
    pos.map(|c| f64::from(c) + 0.5)
}

fn distance_sq(a: [f64; 3], b: [f64; 3]) -> f64 {
    a.into_iter().zip(b).map(|(a, b)| (a - b).powi(2)).sum()
}

pub fn in_range(pos: [i32; 3], player: [f64; 3]) -> bool {
    distance_sq(center(pos), player) <= 25.0
}

fn tool_kind(name: &str) -> Option<(&'static str, u8)> {
    let tier = if name.contains("netherite") || name.contains("diamond") {
        3
    } else if name.contains("iron") {
        2
    } else if name.contains("stone") {
        1
    } else if name.contains("golden") || name.contains("wooden") {
        0
    } else {
        return None;
    };
    if name.ends_with("_pickaxe") {
        Some(("pickaxe", tier))
    } else if name.ends_with("_axe") {
        Some(("axe", tier))
    } else if name.ends_with("_shovel") {
        Some(("shovel", tier))
    } else if name.ends_with("_hoe") {
        Some(("hoe", tier))
    } else if name.ends_with("_sword") {
        Some(("sword", tier))
    } else {
        None
    }
}

/// 挖掘掉落的分流：原石最多留 128（两组）在背包，其余产物不进背包、全部销毁；
/// 矿/原木/食物这类要继续用的，只进指针共用仓库（不占玩家背包）。
/// 值得保留的圆石（合成工具用），最多两组。
fn is_cobble_keep(id: &str) -> bool {
    matches!(
        id,
        "minecraft:cobblestone" | "minecraft:cobbled_deepslate" | "minecraft:blackstone"
    )
}

/// 挖下来没用的普通石材：不进背包，直接销毁。
fn is_junk_stone(id: &str) -> bool {
    matches!(
        id,
        "minecraft:stone"
            | "minecraft:deepslate"
            | "minecraft:andesite"
            | "minecraft:diorite"
            | "minecraft:granite"
            | "minecraft:tuff"
            | "minecraft:calcite"
            | "minecraft:smooth_basalt"
            | "minecraft:basalt"
            | "minecraft:dripstone_block"
    )
}

#[allow(dead_code)]
fn is_cobble_like(id: &str) -> bool {
    is_cobble_keep(id) || is_junk_stone(id)
}

/// 虚拟工具自带熔炼：挖到的粗矿/生肉直接按成品结算。
pub(crate) fn auto_smelt(id: &str) -> Option<&'static str> {
    let short = id.strip_prefix("minecraft:").unwrap_or(id);
    Some(match short {
        "raw_iron" | "iron_ore" | "deepslate_iron_ore" => "minecraft:iron_ingot",
        "raw_gold" | "gold_ore" | "deepslate_gold_ore" => "minecraft:gold_ingot",
        "beef" => "minecraft:cooked_beef",
        "porkchop" => "minecraft:cooked_porkchop",
        "chicken" => "minecraft:cooked_chicken",
        "mutton" => "minecraft:cooked_mutton",
        "rabbit" => "minecraft:cooked_rabbit",
        "potato" => "minecraft:baked_potato",
        "sand" => "minecraft:glass",
        _ => return None,
    })
}

/// 必须先烧制的东西：粗矿/原矿（要变成锭再给玩家）和生肉。
fn needs_smelting(id: &str) -> bool {
    let short = id.strip_prefix("minecraft:").unwrap_or(id);
    matches!(
        short,
        "raw_iron"
            | "raw_copper"
            | "raw_gold"
            | "iron_ore"
            | "copper_ore"
            | "gold_ore"
            | "beef"
            | "porkchop"
            | "chicken"
            | "mutton"
            | "rabbit"
            | "potato"
            | "sand"
    )
}

/// 进指针仓库（不进玩家背包）的：待烧制的东西 + 原木（要做木板/木棍/燃料）。
fn keeps_for_work(id: &str) -> bool {
    // 只有原木/木棍必须留在指针仓库（做木板、当燃料）。
    let short = id.strip_prefix("minecraft:").unwrap_or(id);
    is_log(short) || short == "stick"
}

/// 按物品 id 造一叠物品。
///
/// 注意：`host.item_from_snbt` 只接受**一个完整的 SNBT 物品复合体**
/// （`{id:"minecraft:iron_ingot",count:3}`），直接传 `minecraft:iron_ingot`
/// 这种裸 id 会返回 None——之前铁锭"凭空消失"、钻石永远不做装备，
/// 就是因为它返回 None 后整段逻辑被静默跳过。
pub(crate) fn make_item(host: &dyn ServerHost, id: &str, count: u32) -> Option<ItemStack> {
    let ident = mod_api::Identifier::parse(id).ok()?;
    let key = host.item_key(&ident)?;
    ItemStack::new(key, count)
}

/// 剑/镐/斧/锹/锄的"种类 + 材料等级"。
pub(crate) fn gear_kind(name: &str) -> Option<(&'static str, u8)> {
    let short = name.strip_prefix("minecraft:").unwrap_or(name);
    let (kind, tier) = if let Some(v) = workshop::tool_kind(short) {
        v
    } else if short.ends_with("_shovel") {
        ("shovel", workshop::material_tier(short)?)
    } else if short.ends_with("_hoe") {
        ("hoe", workshop::material_tier(short)?)
    } else if short.ends_with("_sword") {
        ("sword", workshop::material_tier(short)?)
    } else {
        return None;
    };
    Some((kind, tier))
}

/// 背包 + 指针仓库里现成的某类工具，取等级最高的那一把。
fn best_gear(
    host: &dyn ServerHost,
    inv: &[(u32, ItemStack)],
    lanes: &[Option<ItemStack>],
    kind: &str,
) -> Option<(ItemStack, u8)> {
    let mut best: Option<(ItemStack, u8)> = None;
    let mut consider = |stack: &ItemStack| {
        if let Some((found, tier)) = gear_kind(&stack.item().id(host)) {
            if found == kind && best.as_ref().is_none_or(|(_, top)| tier > *top) {
                best = Some((stack.clone(), tier));
            }
        }
    };
    for (slot, stack) in inv {
        if *slot < 36 {
            consider(stack);
        }
    }
    for stack in lanes.iter().flatten() {
        consider(stack);
    }
    best
}

/// 同类工具只留一件（等级最高的那件），低等级/重复的直接销毁。
/// 护甲同理：每个部位只留等级最高的一件。
fn dedupe_gear(host: &mut dyn ServerHost, player: mod_api::PlayerRef) {
    let Some(slots) = player.inventory_slots(host) else {
        return;
    };
    let mut keep: Vec<(u32, String)> = Vec::new();
    for kind in ["pickaxe", "axe", "shovel", "hoe", "sword"] {
        let mut best: Option<(u32, u8)> = None;
        for (slot, stack) in slots.iter().filter(|(slot, _)| *slot < 36) {
            if let Some((found, tier)) = gear_kind(&stack.item().id(host))
                && found == kind
                && best.is_none_or(|(_, top)| tier > top)
            {
                best = Some((*slot, tier));
            }
        }
        if let Some((slot, _)) = best {
            keep.push((slot, kind.to_owned()));
        }
    }
    for piece in ["helmet", "chestplate", "leggings", "boots"] {
        let mut best: Option<(u32, u8)> = None;
        // 护甲槽 36..=39 里穿着的也算，否则背包里的旧铁甲会被当成"最好"保留。
        for (slot, stack) in slots.iter().filter(|(slot, _)| *slot <= 39) {
            let id = stack.item().id(host);
            let short = id.strip_prefix("minecraft:").unwrap_or(&id).to_owned();
            if short.ends_with(&format!("_{piece}"))
                && let Some(tier) = workshop::material_tier(&short)
                && best.is_none_or(|(_, top)| tier > top)
            {
                best = Some((*slot, tier));
            }
        }
        if let Some((slot, _)) = best {
            keep.push((slot, piece.to_owned()));
        }
    }
    let shield_slots: Vec<u32> = slots
        .iter()
        .filter(|(slot, stack)| {
            *slot <= 40 && stack.item().id(host).ends_with("minecraft:shield")
        })
        .map(|(slot, _)| *slot)
        .collect();
    if shield_slots.len() > 1 {
        let keep_shield = if shield_slots.contains(&40) { 40 } else { shield_slots[0] };
        for slot in shield_slots {
            if slot != keep_shield && slot < 40 {
                let _ = player.set_inventory_slot(host, slot, None);
            }
        }
    }

    for (slot, stack) in slots.iter().filter(|(slot, _)| *slot < 36) {
        let id = stack.item().id(host);
        let short = id.strip_prefix("minecraft:").unwrap_or(&id).to_owned();
        if short == "shield" {
            continue;
        }
        let (kind, piece) = match gear_kind(&short) {
            Some((kind, _)) => (Some(kind), None),
            None => {
                let piece = ["helmet", "chestplate", "leggings", "boots"]
                    .into_iter()
                    .find(|piece| short.ends_with(&format!("_{piece}")));
                (None, piece)
            }
        };
        let tag = kind.or(piece);
        let Some(tag) = tag else { continue };
        if keep.iter().any(|(kept, name)| kept == slot && name == tag) {
            continue;
        }
        // 不是留用的那一件：低等级或重复的，直接销毁。
        let _ = player.set_inventory_slot(host, *slot, None);
    }
}

/// 把常用工具按固定顺序放到快捷栏前几格：镐、剑、斧、锹、盾、水桶。
fn arrange_hotbar(host: &mut dyn ServerHost, player: mod_api::PlayerRef) {
    // 钻石锄只在深暗之域流程中出现；没有锄时不要把水桶往后挤一格。
    let has_hoe = player
        .inventory_slots(host)
        .unwrap_or_default()
        .iter()
        .filter(|(slot, _)| *slot < 36)
        .any(|(_, stack)| {
            gear_kind(&stack.item().id(host)).is_some_and(|(kind, tier)| {
                kind == "hoe"
                    && tier >= 3
                    && (stack.item().id(host).ends_with("diamond_hoe")
                        || stack.item().id(host).ends_with("netherite_hoe"))
            })
        });
    let mut order: Vec<&str> = vec!["pickaxe", "sword", "axe", "shovel"];
    if has_hoe {
        order.push("hoe");
    }
    order.push("water_bucket");
    let matches = |id: &str, tag: &str| -> bool {
        let short = id.strip_prefix("minecraft:").unwrap_or(id);
        match tag {
            "shield" => short == "shield",
            "water_bucket" => matches!(short, "water_bucket" | "bucket"),
            kind => gear_kind(short).is_some_and(|(found, _)| found == kind),
        }
    };
    for (index, tag) in order.iter().enumerate() {
        let target = index as u32;
        // 每一步都重新读背包，避免用旧槽位快照覆盖刚换好的格子。
        let Some(slots) = player.inventory_slots(host) else {
            return;
        };
        let current_ok = slots
            .iter()
            .find(|(slot, _)| *slot == target)
            .map(|(_, stack)| matches(&stack.item().id(host), tag))
            .unwrap_or(false);
        if current_ok {
            continue;
        }
        let best = slots
            .iter()
            .filter(|(slot, _)| *slot < 36 && *slot != target)
            .filter(|(_, stack)| matches(&stack.item().id(host), tag))
            .max_by_key(|(_, stack)| {
                let id = stack.item().id(host);
                if id.contains("water_bucket") {
                    10
                } else {
                    gear_kind(&id).map(|(_, tier)| tier).unwrap_or(0)
                }
            })
            .map(|(slot, _)| *slot);
        let Some(src) = best else { continue };
        let src_stack = slots
            .iter()
            .find(|(slot, _)| *slot == src)
            .map(|(_, stack)| stack.clone());
        let dst_stack = slots
            .iter()
            .find(|(slot, _)| *slot == target)
            .map(|(_, stack)| stack.clone());
        if let Some(item) = src_stack {
            let _ = player.set_inventory_slot(host, target, Some(item));
            let _ = player.set_inventory_slot(host, src, dst_stack);
        }
    }
}

/// 背包里有空桶且身边 3 格内有水时，直接装满成水桶（指针代劳取水）。
fn fill_water_bucket(
    host: &mut dyn ServerHost,
    player: mod_api::PlayerRef,
    level: LevelRef,
    eye: [f64; 3],
) {
    let Some(slots) = player.inventory_slots(host) else {
        return;
    };
    let bucket_slot = slots
        .iter()
        .filter(|(slot, _)| *slot < 36)
        .find(|(_, stack)| stack.item().id(host) == "minecraft:bucket")
        .map(|(slot, _)| *slot);
    let Some(slot) = bucket_slot else { return };
    let base = eye.map(|v| v.floor() as i32);
    let mut near_water = false;
    'scan: for dx in -3..=3 {
        for dy in -2..=2 {
            for dz in -3..=3 {
                let pos = [base[0] + dx, base[1] + dy, base[2] + dz];
                if level
                    .block(host, pos)
                    .is_some_and(|b| b.id(host) == "minecraft:water")
                {
                    near_water = true;
                    break 'scan;
                }
            }
        }
    }
    if !near_water {
        return;
    }
    let _ = player.set_inventory_slot(host, slot, None);
    if let Some(water) = make_item(host, "minecraft:water_bucket", 1) {
        if player.give_stack(host, water.clone()).is_err() {
            let _ = player.set_inventory_slot(host, slot, Some(water));
        }
    }
}


/// 盾牌自动放到副手（40 槽）；副手原有物品换回到盾牌原来的格子。
fn equip_offhand(host: &mut dyn ServerHost, player: mod_api::PlayerRef) {
    let Some(slots) = player.inventory_slots(host) else {
        return;
    };
    let off_is_shield = slots
        .iter()
        .any(|(slot, stack)| *slot == 40 && stack.item().id(host) == "minecraft:shield");
    if off_is_shield {
        return;
    }
    let Some(src) = slots
        .iter()
        .filter(|(slot, _)| *slot < 36)
        .find(|(_, stack)| stack.item().id(host) == "minecraft:shield")
        .map(|(slot, _)| *slot)
    else {
        return;
    };
    let src_stack = slots
        .iter()
        .find(|(slot, _)| *slot == src)
        .map(|(_, stack)| stack.clone());
    let dst_stack = slots
        .iter()
        .find(|(slot, _)| *slot == 40)
        .map(|(_, stack)| stack.clone());
    if let Some(item) = src_stack {
        let _ = player.set_inventory_slot(host, 40, Some(item));
        let _ = player.set_inventory_slot(host, src, dst_stack);
    }
}

fn count_item_inv(host: &dyn ServerHost, player: mod_api::PlayerRef, id: &str) -> u32 {
    player
        .inventory_slots(host)
        .map(|ss| {
            ss.iter()
                .filter(|(slot, st)| *slot < 36 && st.item().id(host) == id)
                .map(|(_, st)| st.count())
                .sum()
        })
        .unwrap_or(0)
}

fn remove_item_inv(
    host: &mut dyn ServerHost,
    player: mod_api::PlayerRef,
    id: &str,
    mut n: u32,
) {
    let Some(slots) = player.inventory_slots(host) else {
        return;
    };
    for (slot, stack) in slots {
        if n == 0 {
            break;
        }
        if slot >= 36 || stack.item().id(host) != id {
            continue;
        }
        let have = stack.count();
        let take = have.min(n);
        n -= take;
        let left = have - take;
        let write = if left == 0 {
            None
        } else {
            let mut rest = stack;
            let _ = rest.set_count(left);
            Some(rest)
        };
        let _ = player.set_inventory_slot(host, slot, write);
    }
}

/// 给玩家物品；模组接口拒收时退回原版 `/give`。
///
/// NCLR V2.0.1 的堆叠上限补丁把物品上限提到 10,000,000，却漏了模组接口
/// 自身的 99 校验：物品上限超过 99 时，连数量 1 的 `give_stack` 也会被
/// 拒绝。`/give` 走原版背包写入，尊重新上限，因此普通物品用它兜底，
/// 避免自动挖矿/自动熔炼的产物被丢进容量有限的内部格子后消失。
pub(crate) fn give_stack_compat(
    host: &mut dyn ServerHost,
    player: PlayerRef,
    stack: ItemStack,
) -> Result<(), ()> {
    if player.give_stack(host, stack.clone()).is_ok() {
        return Ok(());
    }
    if stack.components().is_some() || stack.damage() != 0 {
        return Err(());
    }
    let id = stack.item().id(host);
    if !id.starts_with("minecraft:") {
        return Err(());
    }
    let Some(name) = player.name(host) else {
        return Err(());
    };
    let line = format!("give {} {} {}", name, id, stack.count());
    if host.commands().run_command(&line) {
        Ok(())
    } else {
        Err(())
    }
}

fn give_or_empty_slot(
    host: &mut dyn ServerHost,
    player: mod_api::PlayerRef,
    id: &str,
    n: u32,
) {
    let Some(item) = make_item(host, id, n) else {
        return;
    };
    if give_stack_compat(host, player, item.clone()).is_err()
        && let Some(empty) = (0..36u32).find(|slot| {
            player
                .inventory_slots(host)
                .map(|ss| !ss.iter().any(|(s, _)| s == slot))
                .unwrap_or(true)
        })
    {
        let _ = player.set_inventory_slot(host, empty, Some(item));
    }
}

/// 矿物块与散锭双向平衡：散锭超过预留量就压块省格子；
/// 散锭不足（合成工具/护甲、金锭交易要用）时把块拆回锭。
fn mineral_block_room(blocks: u32) -> u32 {
    MAX_MINERAL_BLOCKS.saturating_sub(blocks)
}

fn compression_count(loose: u32, reserve: u32, blocks: u32) -> u32 {
    (loose.saturating_sub(reserve) / 9).min(32).min(mineral_block_room(blocks))
}

fn compact_minerals(host: &mut dyn ServerHost, player: mod_api::PlayerRef, work: &Workshop) {
    let Some(inv)=player.inventory_slots(host) else {return};
    let mut loose=[0u32;MINERAL_TYPES];
    let mut in_inv_blocks=[0u32;MINERAL_TYPES];
    let mut blocks=[0u32;MINERAL_TYPES];
    for (slot,stack) in &inv {
        if *slot>=36 { continue; }
        let id=stack.item().id(host);
        if let Some(&(i,raw,block,_))=MINERAL_MAP.iter().find(|&&(_,raw,block,_)|id==raw||id==block) {
            if id==raw {loose[i]+=stack.count();}
            else {in_inv_blocks[i]+=stack.count();blocks[i]+=stack.count();}
        }
    }
    for stack in work.lanes.iter().flatten() {
        let id=stack.item().id(host);
        if let Some((i,9))=quota_drop(&id) && !id.starts_with("minecraft:raw_") {blocks[i]+=stack.count();}
    }
    for (i,raw,block,reserve) in MINERAL_MAP {
        let n=compression_count(loose[i],reserve,blocks[i]).min(4);
        if n>0 {
            remove_item_inv(host,player,raw,n*9);
            give_or_empty_slot(host,player,block,n);
        } else if i<=3 && loose[i]<8 && in_inv_blocks[i]>0 {
            let n=((8-loose[i]+8)/9).min(in_inv_blocks[i]);
            remove_item_inv(host,player,block,n);
            give_or_empty_slot(host,player,raw,n*9);
        }
    }
}

pub(crate) fn material_capacity(i:usize,stock:u32,blocks:u32)->u32 {
    if i==4 {return 10u32.saturating_sub(stock);}
    let reserve=if i==3 {32} else {ORE_LOOSE_LIMIT};
    let loose=stock.saturating_sub(blocks.saturating_mul(MINERAL_BLOCK_VALUE));
    mineral_block_room(blocks).saturating_mul(MINERAL_BLOCK_VALUE)
        .saturating_add(reserve).saturating_sub(loose)
}

fn allowed_ore_drop(stock_room:u32,weight:u32,stack:u32)->u32 {
    (stock_room / weight.max(1)).min(stack)
}

fn route_drop(
    host: &mut dyn ServerHost,
    player: mod_api::PlayerRef,
    work: &mut Workshop,
    cobble: &mut u32,
    stack: ItemStack,
) {
    let id = stack.item().id(host);
    let count = stack.count();
    // 指针工具自带熔炼：粗铁/粗金/生肉直接变锭、变熟肉。
    if let Some(out) = auto_smelt(&id) {
        // 一次最多给 64，多了分堆给，避免整堆被写边界拒绝。
        let mut left = count;
        while left > 0 {
            let batch = left.min(64);
            let Some(product) = make_item(host, out, batch) else {
                break;
            };
            if out == "minecraft:iron_ingot" {
                work.iron_out = work.iron_out.saturating_add(batch);
            }
            if give_stack_compat(host, player, product.clone()).is_err() {
                let _ = work.put(product);
            }
            left -= batch;
        }
        return;
    }
    if is_junk_stone(&id) {
        // 普通石材速通用不上，直接销毁，不占背包。
        return;
    }
    if id == "minecraft:obsidian" {
        let in_lanes: u32 = work
            .lanes
            .iter()
            .flatten()
            .filter(|s| s.item().id(host) == id)
            .map(|s| s.count())
            .sum();
        let in_inv: u32 = player
            .inventory_slots(host)
            .map(|ss| {
                ss.iter()
                    .filter(|(slot, st)| *slot < 36 && st.item().id(host) == id)
                    .map(|(_, st)| st.count())
                    .sum()
            })
            .unwrap_or(0);
        let room = 64u32.saturating_sub(in_inv + in_lanes);
        if room == 0 {
            return;
        }
        let keep = count.min(room);
        if keep == count {
            let _ = give_stack_compat(host, player, stack);
        } else if let Some(part) = make_item(host, &id, keep) {
            let _ = give_stack_compat(host, player, part);
        }
        return;
    }
    if is_cobble_keep(&id) {
        let room = 128u32.saturating_sub(*cobble);
        if room == 0 {
            return; // 两组已满，多出来的原石也销毁
        }
        let keep = count.min(room);
        if keep == count {
            let _ = give_stack_compat(host, player, stack);
        } else if let Some(part) = make_item(host, &id, keep) {
            let _ = give_stack_compat(host, player, part);
        }
        *cobble += keep;
        return;
    }
    if keeps_for_work(&id) {
        // 原木/木棍这种要留在仓库做木板；其余（粗矿、生肉）先试着进背包，
        // 玩家能直接看到，熔炉也从背包里取料。
        if give_stack_compat(host, player, stack.clone()).is_err() {
            let _ = work.put(stack);
        }
        return;
    }
    // 矿石产物（煤、钻石、绿宝石、青金石、红石、石英……）直接进玩家背包。
    if give_stack_compat(host, player, stack.clone()).is_err() {
        let _ = work.put(stack);
    }
}

fn is_tool(name: &str) -> bool {
    tool_kind(name).is_some()
}

#[derive(Default)]
struct MiningStock {
    logs: u32,
    stone: u32,
    blocks: [u32;MINERAL_TYPES],
    mineral: [u32;MINERAL_TYPES],
}
fn starter_stone_room(enabled: bool, tiers: [Option<u8>;4], stock: u32) -> u32 {
    // The four recipes need at most nine stone ingredients in total. Do not mine
    // maintenance stone once the player has reached iron.
    if !enabled || !matches!(tiers[0], Some(0 | 1)) { return 0; }
    [3u32, 2, 3, 1].into_iter().zip(tiers).filter_map(|(cost,tier)|
        tier.is_none_or(|t| t < 1).then_some(cost)).sum::<u32>().saturating_sub(stock)
}

fn best_work_tools(host:&dyn ServerHost,inv:&[(u32,ItemStack)],lanes:&[Option<ItemStack>])
    -> [Option<(ItemStack,u8)>;5]
{
    let mut out:[Option<(ItemStack,u8)>;5]=[None,None,None,None,None];
    for stack in inv.iter().filter(|(slot,_)|*slot<36).map(|(_,s)|s).chain(lanes.iter().flatten()) {
        let Some((kind,tier))=gear_kind(&stack.item().id(host)) else {continue};
        let i=match kind {"pickaxe"=>0,"axe"=>1,"hoe"=>2,"sword"=>3,"shovel"=>4,_=>continue};
        if out[i].as_ref().is_none_or(|(_,prev)|tier>*prev) {out[i]=Some((stack.clone(),tier));}
    }
    out
}

fn stock_of(host:&dyn ServerHost, work:&Workshop, inv:&[(u32,ItemStack)]) -> MiningStock {
    let mut stock=MiningStock::default();
    for stack in inv.iter().filter(|(slot,_)|*slot<36).map(|(_,s)|s).chain(work.lanes.iter().flatten()) {
        let id=stack.item().id(host);
        let count=stack.count();
        if is_log(&id) { stock.logs=stock.logs.saturating_add(count); }
        if stone_tool_material(&id) { stock.stone=stock.stone.saturating_add(count); }
        if let Some((i,w))=quota_drop(&id) {
            stock.mineral[i]=stock.mineral[i].saturating_add(count.saturating_mul(w));
            if w==9 && !id.starts_with("minecraft:raw_") {stock.blocks[i]=stock.blocks[i].saturating_add(count);}
        }
    }
    stock
}

/// 煤/木炭总数（背包 + 指针仓库）；煤块按 9 折算。
fn coal_total(host: &dyn ServerHost, work: &Workshop, inv: &[(u32, ItemStack)]) -> u32 {
    let one = |id: &str, n: u32| -> u32 {
        if id == "minecraft:coal" || id == "minecraft:charcoal" {
            n
        } else if id == "minecraft:coal_block" {
            n * 9
        } else {
            0
        }
    };
    let mut total = 0u32;
    for stack in work.lanes.iter().flatten() {
        total += one(&stack.item().id(host), stack.count());
    }
    for (_, stack) in inv {
        total += one(&stack.item().id(host), stack.count());
    }
    total
}

/// 原木总数（背包 + 指针仓库）。
fn log_total(host: &dyn ServerHost, work: &Workshop, inv: &[(u32, ItemStack)]) -> u32 {
    let mut total = 0u32;
    for stack in work.lanes.iter().flatten() {
        let id = stack.item().id(host);
        let short = id.strip_prefix("minecraft:").unwrap_or(&id).to_owned();
        if is_log(&short) {
            total += stack.count();
        }
    }
    for (_, stack) in inv {
        let id = stack.item().id(host);
        let short = id.strip_prefix("minecraft:").unwrap_or(&id).to_owned();
        if is_log(&short) {
            total += stack.count();
        }
    }
    total
}

/// 铁/煤够不够：铁锭+粗铁+铁矿石不到 need 就继续掘进。
fn iron_short(host: &dyn ServerHost, work: &Workshop, inv: &[(u32, ItemStack)], need: u32) -> bool {
    let mut total = 0u32;
    for stack in work.lanes.iter().flatten() {
        let id = stack.item().id(host);
        if id == "minecraft:iron_ingot" || id == "minecraft:raw_iron" || id == "minecraft:iron_ore"
        {
            total += stack.count();
        }
    }
    for (_, stack) in inv {
        let id = stack.item().id(host);
        if id == "minecraft:iron_ingot" || id == "minecraft:raw_iron" || id == "minecraft:iron_ore"
        {
            total += stack.count();
        }
    }
    total < need
}

/// 某种材料当前总共有多少（指针仓库 + 玩家背包）。
fn ore_total(host: &dyn ServerHost, work: &Workshop, inv: &[(u32, ItemStack)], ids: &[&str]) -> u32 {
    // 矿物块一个抵 9 个锭/钻石，配额按原料当量算。
    let weight = |id: &str| -> u32 {
        if matches!(
            id,
            "minecraft:iron_block"
                | "minecraft:gold_block"
                | "minecraft:diamond_block"
                | "minecraft:coal_block"
        ) {
            9
        } else {
            1
        }
    };
    let mut total = 0u32;
    for stack in work.lanes.iter().flatten() {
        let id = stack.item().id(host);
        if ids.contains(&id.as_str()) {
            total += stack.count() * weight(&id);
        }
    }
    for (_, stack) in inv {
        let id = stack.item().id(host);
        if ids.contains(&id.as_str()) {
            total += stack.count() * weight(&id);
        }
    }
    total
}

/// 速通价值排序：缺铁时铁矿最高，其次钻石，再次金/远古残骸，煤最低。
fn ore_bias_of(id: &str, iron_short: bool) -> f64 {
    let short = id.strip_prefix("minecraft:").unwrap_or(id);
    match quota_index(short) {
        Some(0) if iron_short => -420.0,
        Some(2) => -180.0,
        Some(3) => 220.0,
        _ => 0.0,
    }
}

/// 方块需要的镐等级：0 木、1 石、2 铁、3 钻石。空手/木镐挖石头不掉，必须先有对应工具。
fn tool_tier_needed(id: &str) -> u8 {
    let base = id.strip_prefix("minecraft:").unwrap_or(id);
    if base.contains("obsidian") || base.contains("ancient_debris") {
        return 3;
    }
    if base.contains("diamond") || base.contains("emerald") || base.contains("gold")
        || base.contains("redstone")
    {
        return 2;
    }
    if matches!(base, "coal_ore" | "deepslate_coal_ore") { return 0; }
    if base.contains("_ore") || base.contains("raw_") {
        return 1;
    }
    if base.contains("iron") || base.contains("copper") || base.contains("lapis") {
        return 1;
    }
    if base.contains("stone") || base.contains("deepslate") || base.contains("andesite")
        || base.contains("diorite") || base.contains("granite") || base.contains("tuff")
        || base.contains("cobble") || base.contains("blackstone") || base.contains("basalt")
    {
        return 0;
    }
    0
}

/// 判断该方块是否属于已激活地狱门：门方块本身，或紧邻地狱门的门框黑曜石。
/// 自动搭好的门不能再被挖矿循环当成普通黑曜石挖掉。
fn is_portal_frame_block(host: &dyn ServerHost, level: LevelRef, pos: [i32; 3]) -> bool {
    let Some(block) = level.block(host, pos) else {
        return false;
    };
    let id = block.id(host);
    if id.contains("nether_portal") {
        return true;
    }
    if !id.contains("obsidian") {
        return false;
    }
    let dimension = level.dimension_type(host).map(|d| d.id).unwrap_or_default();
    let remembered = PROTECTED_FRAMES
        .lock()
        .unwrap()
        .iter()
        .any(|(dim, frame)| dim == &dimension && frame.contains(&pos));
    if remembered {
        return true;
    }
    const DIRS: [[i32; 3]; 6] = [
        [1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1],
    ];
    DIRS.iter().any(|d| {
        let p = [pos[0] + d[0], pos[1] + d[1], pos[2] + d[2]];
        level
            .block(host, p)
            .is_some_and(|b| b.id(host).contains("nether_portal"))
    })
}

/// 指针从共用仓库里领一把自己的工具，领过就一直自己用。
fn take_lane_tool(
    host: &mut dyn ServerHost,
    player: mod_api::PlayerRef,
    work: &mut Workshop,
    lane: usize,
    kind: &str,
) -> Option<(ItemStack, u8)> {
    work.ensure_tools();
    let own = work
        .tools
        .get(lane)
        .and_then(|slot| slot.as_ref())
        .and_then(|stack| {
            let (found, tier) = tool_kind(&stack.item().id(host))?;
            (found == kind).then_some(tier)
        });
    let best = work
        .lanes
        .iter()
        .enumerate()
        .filter_map(|(index, slot)| {
            let stack = slot.as_ref()?;
            let (found, tier) = tool_kind(&stack.item().id(host))?;
            (found == kind).then_some((index, tier))
        })
        .max_by_key(|(_, tier)| *tier);
    // 仓库里有更好的就换下来，旧的塞回仓库，避免一直用木镐。
    if let Some((index, tier)) = best
        && own.is_none_or(|own| tier > own)
        && let Some(stack) = work.lanes[index].take()
    {
        let old = work.tools[lane].replace(stack.clone());
        work.lanes[index] = old;
        return Some((stack, tier));
    }
    if let Some(stack) = work.tools.get(lane).and_then(|slot| slot.clone())
        && let Some((found, tier)) = tool_kind(&stack.item().id(host))
        && found == kind
    {
        return Some((stack, tier));
    }
    // 仓库和游标身上都没有？看看玩家背包里有没有现成的工具，拿来用。
    work.ensure_tools();
    let slots = player.inventory_slots(host)?;
    let best = slots
        .iter()
        .filter_map(|(slot, stack)| {
            let (found, tier) = tool_kind(&stack.item().id(host))?;
            (found == kind).then_some((*slot, stack.clone(), tier))
        })
        .max_by_key(|(_, _, tier)| *tier);
    let (slot, stack, tier) = best?;
    let _ = player.set_inventory_slot(host, slot, None);
    work.tools[lane] = Some(stack.clone());
    Some((stack, tier))
}

fn wear_lane_tool(
    host: &mut dyn ServerHost,
    level: LevelRef,
    work: &mut Workshop,
    lane: usize,
    pos: [i32; 3],
) {
    let Some(stack) = work.tools.get(lane).and_then(|slot| slot.as_ref()) else {
        return;
    };
    let name = stack.item().id(host);
    let max = tool_max(&name);
    let damage = stack.damage() + 1;
    if damage >= max {
        work.tools[lane] = None;
        level.play_sound(
            host,
            "entity.item.break",
            [
                pos[0] as f64 + 0.5,
                pos[1] as f64 + 0.5,
                pos[2] as f64 + 0.5,
            ],
            mod_api::SoundSource::Players,
            0.9,
            1.0,
        );
    } else if let Some(slot) = work.tools[lane].as_mut() {
        slot.set_damage(damage);
    }
}

fn tool_max(name: &str) -> u32 {
    if name.contains("netherite") {
        2031
    } else if name.contains("diamond") {
        1561
    } else if name.contains("iron") {
        250
    } else if name.contains("stone") {
        131
    } else if name.contains("golden") {
        32
    } else if name.contains("wooden") {
        59
    } else {
        100
    }
}

/// 指针用工具会像原版一样掉耐久，掉光就崩掉。
fn is_log(name: &str) -> bool {
    let name = name.strip_prefix("minecraft:").unwrap_or(name);
    name.ends_with("_log")
        || matches!(
            name,
            "warped_stem" | "crimson_stem" | "stripped_warped_stem" | "stripped_crimson_stem"
        )
}

/// 指针只认这几种矿石（主世界 + 下界），其它方块一律不算矿。
const ORE_IDS: &[&str] = &[
    "coal_ore",
    "deepslate_coal_ore",
    "iron_ore",
    "deepslate_iron_ore",
    "gold_ore",
    "deepslate_gold_ore",
    "diamond_ore",
    "deepslate_diamond_ore",
    "redstone_ore",
    "deepslate_redstone_ore",
    "lapis_ore",
    "deepslate_lapis_ore",
    "nether_gold_ore",
    "ancient_debris",
];

fn is_ore(name: &str) -> bool {
    // 传进来的可能是 "minecraft:iron_ore"，也可能是短名。
    let short = name.strip_prefix("minecraft:").unwrap_or(name);
    ORE_IDS.contains(&short)
}

/// 速通不需要、且明确不挖的矿石。地狱金矿石会掉金粒/经验，
/// 但用户要求不要让指针主动挖它；金锭交易仍可用已有金锭/主世界金。
fn quota_index(name: &str) -> Option<usize> {
    match name {
        "iron_ore" | "deepslate_iron_ore" => Some(0),
        "gold_ore" | "deepslate_gold_ore" => Some(1),
        "diamond_ore" | "deepslate_diamond_ore" => Some(2),
        "coal_ore" | "deepslate_coal_ore" => Some(3),
        "obsidian" => Some(4),
        "redstone_ore" | "deepslate_redstone_ore" => Some(5),
        "lapis_ore" | "deepslate_lapis_ore" => Some(6),
        _ => None,
    }
}

fn quota_drop(id: &str) -> Option<(usize, u32)> {
    let id = id.strip_prefix("minecraft:").unwrap_or(id);
    if let Some(i) = quota_index(id) {
        return Some((i, 1));
    }
    Some(match id {
        "iron_ingot" | "raw_iron" => (0, 1),
        "gold_ingot" | "raw_gold" => (1, 1),
        "diamond" => (2, 1),
        "coal" => (3, 1),
        "iron_block" => (0, 9),
        "gold_block" => (1, 9),
        "diamond_block" => (2, 9),
        "coal_block" => (3, 9),
        "redstone" => (5, 1),
        "lapis_lazuli" => (6, 1),
        "redstone_block" => (5, 9),
        "lapis_block" => (6, 9),
        "raw_iron_block" => (0, 9),
        "raw_gold_block" => (1, 9),
        _ => return None,
    })
}

fn is_disabled_ore(name: &str) -> bool {
    let short = name.strip_prefix("minecraft:").unwrap_or(name);
    matches!(short, "nether_gold_ore")
}

fn is_sculk_block(name: &str) -> bool {
    let short = name.strip_prefix("minecraft:").unwrap_or(name);
    short == "sculk"
}

fn is_stone(name: &str) -> bool {
    matches!(
        name,
        "stone"
            | "cobblestone"
            | "andesite"
            | "diorite"
            | "granite"
            | "blackstone"
            | "deepslate"
            | "cobbled_deepslate"
    )
}

fn job_of(name: &str) -> Option<Job> {
    let name = name.strip_prefix("minecraft:")?;
    if is_log(name) {
        return Some(Job::Wood);
    }
    if is_stone(name) {
        return Some(Job::Stone);
    }
    if is_ore(name) {
        return Some(Job::Ore);
    }
    if is_sculk_block(name) {
        return Some(Job::Sculk);
    }
    None
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Group {
    Log,
    Stone,
    Ore,
    Soil,
    Leaves,
    Other,
    Container,
    Station,
    Redstone,
    Decor,
}

fn group_of(name: &str) -> Option<Group> {
    let short = name.strip_prefix("minecraft:").unwrap_or(name);
    if matches!(
        short,
        "chest" | "trapped_chest" | "barrel" | "hopper" | "dispenser" | "dropper"
            | "ender_chest" | "brewing_stand"
    ) || short.ends_with("shulker_box")
    {
        return Some(Group::Container);
    }
    if matches!(
        short,
        "crafting_table" | "furnace" | "blast_furnace" | "smoker" | "anvil" | "chipped_anvil"
            | "damaged_anvil" | "enchanting_table" | "stonecutter" | "smithing_table"
            | "cartography_table" | "fletching_table" | "loom" | "grindstone" | "lectern"
            | "beacon" | "composter" | "cauldron" | "respawn_anchor"
    ) {
        return Some(Group::Station);
    }
    if matches!(
        short,
        "redstone_wire" | "repeater" | "comparator" | "piston" | "sticky_piston" | "observer"
            | "redstone_torch" | "redstone_wall_torch" | "redstone_lamp" | "redstone_block"
            | "lever" | "target" | "tripwire" | "tripwire_hook" | "daylight_detector"
            | "note_block" | "tnt"
    ) || short.ends_with("_button")
        || short.ends_with("_pressure_plate")
    {
        return Some(Group::Redstone);
    }
    if short == "glass"
        || short == "glass_pane"
        || short.ends_with("_stained_glass")
        || short.ends_with("_stained_glass_pane")
        || matches!(
            short,
            "torch" | "wall_torch" | "lantern" | "soul_lantern" | "flower_pot" | "painting"
                | "item_frame" | "glow_item_frame" | "ladder" | "scaffolding"
        )
        || short.ends_with("_sign")
        || short.ends_with("_wall_sign")
        || short.ends_with("_banner")
        || short.ends_with("_wall_banner")
        || short.ends_with("_bed")
        || short.ends_with("_carpet")
    {
        return Some(Group::Decor);
    }
    if is_log(short) {
        return Some(Group::Log);
    }
    if short.ends_with("_leaves") || short == "vine" {
        return Some(Group::Leaves);
    }
    if is_stone(short) {
        return Some(Group::Stone);
    }
    if is_ore(short) {
        return Some(Group::Ore);
    }
    if matches!(
        short,
        "dirt" | "grass_block" | "coarse_dirt" | "rooted_dirt" | "podzol" | "mycelium"
            | "farmland" | "dirt_path" | "sand" | "red_sand" | "gravel" | "clay" | "snow"
            | "snow_block" | "mud" | "soul_soil"
    ) {
        return Some(Group::Soil);
    }
    Some(Group::Other)
}

fn accepts(name: &str, controls: Controls, tier: u8, allow: &[String], deny: &[String]) -> bool {
    let Some(group) = group_of(name) else { return false };
    let short = name.strip_prefix("minecraft:").unwrap_or(name);
    let bare = short.strip_prefix("deepslate_").unwrap_or(short);
    let _ = (tier, bare);
    // 黑名单永远禁止；白名单不为空时只挖名单里的方块。
    if deny.iter().any(|id| id == short) {
        return false;
    }
    if !allow.is_empty() {
        return allow.iter().any(|id| id == short);
    }
    match group {
        Group::Container => !controls.deny_container && controls.other,
        Group::Station => !controls.deny_station && controls.other,
        Group::Redstone => !controls.deny_redstone && controls.other,
        Group::Decor => !controls.deny_decor && controls.other,
        Group::Log => controls.logs,
        Group::Leaves => controls.leaves,
        Group::Stone => controls.stone,
        Group::Soil => controls.soil,
        Group::Other => controls.other,
        Group::Ore => controls.ores,
    }
}



fn is_deflectable_fireball(id: &str) -> bool {
    let short = id.strip_prefix("minecraft:").unwrap_or(id);
    matches!(short, "fireball" | "small_fireball")
}

fn approach(from: [f64; 3], goal: [f64; 3], step: f64) -> [f64; 3] {
    let distance = distance_sq(from, goal).sqrt();
    if distance <= step || !distance.is_finite() {
        return goal;
    }
    std::array::from_fn(|i| from[i] + (goal[i] - from[i]) * step / distance)
}

fn is_farm_animal(kind: &str) -> bool {
    matches!(kind.strip_prefix("minecraft:").unwrap_or(kind),
        "cow" | "mooshroom" | "pig" | "sheep" | "chicken" | "rabbit" | "cod" | "salmon")
}

fn is_huntable_food(host:&dyn ServerHost, entity:mod_api::EntityRef, kind:&str)->bool {
    is_farm_animal(kind) && host.living(entity).is_some_and(|living|
        living.baby(host)!=Some(true) && living.is_tamed(host)!=Some(true))
}

fn choose_hunt_lane(
    count: usize,
    hunting: impl Fn(usize) -> bool,
    mining: impl Fn(usize) -> Option<f32>,
) -> Option<usize> {
    (0..count).find(|&i| !hunting(i) && mining(i).is_none()).or_else(|| {
        (0..count).filter(|&i| !hunting(i)).min_by(|&a, &b| {
            mining(a).unwrap_or(0.0).total_cmp(&mining(b).unwrap_or(0.0))
        })
    })
}

fn update_hunts(
    host: &mut dyn ServerHost,
    level: LevelRef,
    eye: [f64; 3],
    controls: &Controls,
    targets: &mut [Option<Target>],
    hunts: &mut [Option<Hunt>],
    cursor_positions: &[[f64; 3]; MAX_CURSORS],
    clock: u64,
) {
    let count = controls.count.min(MAX_CURSORS);
    hunts[count..].fill(None);
    let cap = (count / 2).clamp(1, 6);
    let mut retained = 0usize;
    for hunt in &mut hunts[..count] {
        if hunt.is_some() {
            retained += 1;
            if retained > cap { *hunt = None; }
        }
    }
    // 现有猎手保留目标；只有重新分配时才抢占一条挖矿线路。
    for lane in 0..count {
        if hunts[lane].is_some() && let Some(target) = targets[lane].take() {
            clear_crack(host, level, lane, target.pos);
        }
    }
    if clock % 5 != 0 {
        return;
    }
    let Some(entities) = level.entities_in(
        host,
        [eye[0] - 16.0, eye[1] - 16.0, eye[2] - 16.0],
        [eye[0] + 16.0, eye[1] + 16.0, eye[2] + 16.0],
    ) else {
        return;
    };
    let mut candidates: Vec<(u8, f64, u128, bool)> = Vec::new();
    for entity in entities.into_iter().take(96) {
        let (Some(pos), Some(uuid)) = (entity.position(host), entity.uuid(host)) else { continue };
        if uuid == controls.player { continue; }
        let id = entity.kind(host).map(|key| key.id(host)).unwrap_or_default();
        let dist = distance_sq(pos, eye);
        if is_deflectable_fireball(&id) {
            let velocity = entity.velocity(host).unwrap_or([0.0; 3]);
            let approach = (0..3).map(|i| velocity[i] * (eye[i] - pos[i])).sum::<f64>();
            if dist <= FIREBALL_SCAN_RANGE_SQ && approach > 0.0 {
                candidates.push((0, dist, uuid, true));
            }
            continue;
        }
        if dist > COMBAT_ENGAGE_RANGE_SQ { continue; }
        let hostile = id == "minecraft:blaze" || entity.classification(host) == Some(MobCategory::Monster);
        if !hostile && !(controls.hunt_animals && is_huntable_food(host,entity,&id)) { continue; }
        if !host.living(entity).and_then(|living| living.health(host)).is_some_and(|hp| hp > 0.0) {
            continue;
        }
        candidates.push((if hostile { 1 } else { 2 }, dist, uuid, false));
    }
    candidates.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.total_cmp(&b.1)).then(a.2.cmp(&b.2)));
    let mut assigned = hunts[..count].iter().flatten().count();
    for (_, _, uuid, projectile) in candidates {
        if assigned >= cap { break; }
        if hunts[..count].iter().flatten().any(|hunt| hunt.uuid == uuid) { continue; }
        let lane = choose_hunt_lane(count, |i| hunts[i].is_some(),
            |i| targets[i].map(|target| target.progress));
        let Some(lane) = lane else { break };
        if let Some(target) = targets[lane].take() {
            clear_crack(host, level, lane, target.pos);
        }
        hunts[lane] = Some(Hunt {
            uuid, pos: cursor_positions[lane], projectile, next_strike: clock,
        });
        assigned += 1;
    }
}

fn run_hunts(
    host: &mut dyn ServerHost,
    player: mod_api::PlayerRef,
    eye: [f64; 3],
    hunts: &mut [Option<Hunt>],
    controls: &Controls,
    clock: u64,
    kills: &mut u32,
) {
    for entry in &mut hunts[..controls.count.min(MAX_CURSORS)] {
        let Some(mut hunt) = *entry else { continue };
        let Some(entity) = host.entity_by_uuid(EntityUuid(hunt.uuid)) else {
            *entry = None;
            continue;
        };
        let Some(feet) = entity.position(host) else {
            *entry = None;
            continue;
        };
        let dist = distance_sq(feet, eye);
        if dist > COMBAT_DISENGAGE_RANGE_SQ {
            *entry = None;
            continue;
        }
        if hunt.projectile {
            let velocity = entity.velocity(host).unwrap_or([0.0; 3]);
            let incoming = (0..3).map(|i| velocity[i] * (eye[i] - feet[i])).sum::<f64>();
            if dist > FIREBALL_SCAN_RANGE_SQ || incoming <= 0.0 {
                *entry = None;
                continue;
            }
            // 略微提前，避免追着已经飞过指针的火球跑。
            let intercept = std::array::from_fn(|i| feet[i] + velocity[i] * 1.5);
            hunt.pos = approach(hunt.pos, intercept, COMBAT_STEP + 0.4);
            if clock >= hunt.next_strike && dist <= FIREBALL_REACH_SQ
                && distance_sq(hunt.pos, feet) <= 4.0
            {
                let Some(projectile) = host.projectile(entity) else {
                    *entry = None;
                    continue;
                };
                if projectile.deflect(host, Deflection::Reverse, Some(player.entity()),
                    Some(player.entity()), true, [2.0, 2.0, 2.0]) {
                    *entry = None;
                    continue;
                }
                hunt.next_strike = clock.saturating_add(3);
            }
            *entry = Some(hunt);
            continue;
        }
        let kind = entity.kind(host).map(|key| key.id(host)).unwrap_or_default();
        let hostile = kind == "minecraft:blaze" || entity.classification(host) == Some(MobCategory::Monster);
        if (!hostile && !(controls.hunt_animals && is_huntable_food(host,entity,&kind)))
            || !host.living(entity).and_then(|living| living.health(host)).is_some_and(|hp| hp > 0.0)
        {
            *entry = None;
            continue;
        }
        let aim = entity.eye_position(host).unwrap_or([feet[0], feet[1] + 0.45, feet[2]]);
        hunt.pos = approach(hunt.pos, aim, COMBAT_STEP);
        if clock >= hunt.next_strike && distance_sq(hunt.pos, aim) <= CONTACT_RANGE_SQ {
            hunt.next_strike = clock.saturating_add(10);
            // Use vanilla's burning-animal loot condition. Restore the previous
            // fire state immediately if the target survives or the hit is refused.
            let prior_fire=is_farm_animal(&kind).then(||entity.fire_ticks(host)).flatten();
            if prior_fire.is_some_and(|f|f<=0) {
                let _=entity.set_remaining_fire_ticks(host,1);
            }
            let dealt=entity.hurt(host,"minecraft:player_attack",7.0,Some(player.entity()),Some(player.entity()));
            if let Some(old)=prior_fire && (dealt!=Some(true) || host.living(entity)
                .and_then(|living|living.health(host)).is_some_and(|hp|hp>0.0))
            {
                let _=entity.set_remaining_fire_ticks(host,old);
            }
            if dealt == Some(true) && host.living(entity).and_then(|living| living.health(host))
                .is_some_and(|hp| hp <= 0.0) {
                *kills += 1;
                *entry = None;
                continue;
            }
        }
        *entry = Some(hunt);
    }
}

/// 开局专用：大范围、分帧扫描玩家周围的原木。
/// 旧侦察器是深层矿洞优先，从基岩层往上扫，不适合找地表树；
/// 这里只扫玩家附近的地表高度带，避免出生点旁边没树时指针空等。
fn update_wood_scout(
    host:&dyn ServerHost, level:LevelRef, eye:[f64;3],
    controls:&Controls, allow:&[String],deny:&[String],scout:&mut WoodScout,
) {
    let base=eye.map(|v|v.floor() as i32);
    if scout.center.is_none_or(|[x,_,z]|(x-base[0]).abs()>16||(z-base[2]).abs()>16) {
        scout.center=Some(base);
        scout.cursors=[0;3];
        scout.found.retain(|r|wood_in_range(eye,r.pos));
    }
    // Re-check a few cached logs; remove previously harvested targets.
    for _ in 0..4 {
        if scout.found.is_empty() {break;}
        scout.refresh%=scout.found.len();
        let h=&scout.found[scout.refresh];
        if !wood_in_range(eye,h.pos) || level.block(host,h.pos)
            .is_none_or(|b|!is_log(&b.id(host))) {
            scout.found.swap_remove(scout.refresh);
        } else {scout.refresh+=1;}
    }
    let Some(dim)=level.dimension().id(host) else {return};
    let base=scout.center.unwrap_or(base);
    let mut columns=Vec::with_capacity(WOOD_COLUMNS_PER_SCAN);
    for probe in 0..WOOD_COLUMNS_PER_SCAN {
        let ring=match probe%6 {0..=1=>0,2..=3=>1,_=>2};
        let band=OreBand{radius:[22,54,WOOD_SCOUT_RADIUS][ring],min:0,max:0};
        let Some([x,_,z])=survey_point(base,band,&mut scout.cursors[ring],ring*557) else {continue};
        if (f64::from(x)-eye[0]).hypot(f64::from(z)-eye[2])<=f64::from(WOOD_SCOUT_RADIUS) {
            columns.push((x,z));
        }
    }
    // Canopies and hills no longer tie search height to the spawn platform.
    let Ok(heights)=host.surface_heights(&dim,&columns,Heightmap::MotionBlockingNoLeaves) else {return};
    for ((x,z),height) in columns.into_iter().zip(heights) {
        let Some(y)=height.and_then(|h|h.checked_sub(1)) else {continue};
        let pos=[x,y,z];
        if !wood_in_range(eye,pos)||scout.found.iter().any(|h|h.pos==pos) {continue;}
        let Some(block)=level.block(host,pos) else {continue};
        let id=block.id(host);
        let short=id.strip_prefix("minecraft:").unwrap_or(&id);
        if !is_log(short)||!accepts(&id,*controls,0,allow,deny) {continue;}
        let dist=distance_sq(center(pos),eye);
        if scout.found.len()>=48 {
            let Some((i,worst))=scout.found.iter().enumerate().max_by(|(_,a),(_,b)|
                distance_sq(center(a.pos),eye).total_cmp(&distance_sq(center(b.pos),eye))) else {continue};
            if distance_sq(center(worst.pos),eye)<=dist {continue;}
            scout.found.swap_remove(i);
        }
        scout.found.push(Remote{pos,job:Job::Wood,dist,name:short.into()});
    }
}

fn mining_job(short: &str, from_client: bool, controls: &Controls, pick: Option<u8>,
    wood_left: u32, stone_left: u32, diamond_hoe: bool, deep_dark: bool) -> Option<Job>
{
    if is_log(short) {
        return (controls.logs && wood_left > 0).then_some(Job::Wood);
    }
    if is_sculk_block(short) {
        return (diamond_hoe && deep_dark).then_some(Job::Sculk);
    }
    if pick.is_none_or(|tier| tool_tier_needed(short) > tier) { return None; }
    if from_client && is_ore(short) && !is_disabled_ore(short) {
        return controls.ores.then_some(Job::Ore);
    }
    if starter_stone_source(short) {
        return (controls.stone && stone_left > 0).then_some(Job::Stone);
    }
    if from_client && short=="obsidian" {
        return (controls.stone && controls.portal).then_some(Job::Stone);
    }
    None
}

fn attack_is_down(host:&dyn ClientHost)->bool {
    host.mapping("key.attack").ok().flatten().is_some_and(|m|m.down)
}

fn release_pointer_attack(host:&mut dyn ClientHost) {
    let _=host.set_mapping_down("key.attack",false);
    if attack_is_down(host) {
        // Toggle-attack on desktops ignores setDown(false). A second rising
        // edge clears a latch we own. On iOS the first release suffices.
        let _=host.set_mapping_down("key.attack",true);
    }
}

fn remote_gather_job(short:&str,kind:&str,tier:u8,ore:bool,logs:bool,stone:bool)->Option<Job> {
    if ore && is_ore(short) && !is_disabled_ore(short)
        && kind=="pickaxe" && tier>=tool_tier_needed(short) {return Some(Job::Ore);}
    if logs && is_log(short) && kind=="axe" {return Some(Job::Wood);}
    if stone && starter_stone_source(short) && kind=="pickaxe" {return Some(Job::StarterStone);}
    None
}

fn remote_block_under_crosshair(
    host:&dyn ClientHost,allow:&[String],deny:&[String],ore:bool,logs:bool,stone:bool,
)->Option<([i32;3],Job)> {
    let player=host.local_player()?;
    if player.game_mode(host)!=Some(GameMode::Survival) || host.local_item_use().is_some() {return None;}
    let CrosshairTarget::Block{pos,state,..}=host.crosshair_target()? else {return None;};
    let id=state.block().id(host);
    let short=id.strip_prefix("minecraft:")?;
    if deny.iter().any(|d|d==short) || (!allow.is_empty() && !allow.iter().any(|a|a==short)) {
        return None;
    }
    let held=host.living(player.entity())?.hand_item(host,Hand::Main)?;
    let (kind,tier)=gear_kind(&held.item().id(host))?;
    let job=remote_gather_job(short,kind,tier,ore,logs,stone)?;
    Some(([pos.x,pos.y,pos.z],job))
}

fn set_work_enabled(state:&mut State,enabled:bool) {
    if state.work_enabled!=enabled {
        state.work_enabled=enabled;
        state.visuals.clear();
    }
    if !enabled { SHIELD_READY.store(false,std::sync::atomic::Ordering::Relaxed); }
}

fn toggle_work(host:&dyn ClientHost,state:&mut State) {
    let enabled=!state.work_enabled;
    set_work_enabled(state,enabled);
    host.set_setting(MOD_ID,"work_enabled",if enabled {"true"}else{"false"});
}

fn menu_button_rect(size:[f32;2])->Option<[f32;4]> {
    (size[0]>=100.0 && size[1]>=55.0).then_some([size[0]-74.0,6.0,66.0,20.0])
}
fn point_in_rect(rect:Option<[f32;4]>,p:[f32;2])->bool {
    rect.is_some_and(|[x,y,w,h]| p[0]>=x&&p[0]<x+w&&p[1]>=y&&p[1]<y+h)
}

fn restore_pointer_flight(
    host:&mut dyn ServerHost, saved:&mut Option<(u128,PlayerAbilities)>,
) {
    let Some((uuid,baseline))=*saved else {return;};
    let Some(player)=host.player(uuid) else { *saved=None; return; };
    if player.game_mode(host)!=Some(GameMode::Survival) { *saved=None;return; }
    let Some(mut current)=player.abilities(host) else {return;};
    current.flying=baseline.flying;
    current.may_fly=baseline.may_fly;
    if (current.fly_speed-0.1).abs()<0.0001 {current.fly_speed=baseline.fly_speed;}
    if player.abilities(host)==Some(current) || player.set_abilities(host,current) { *saved=None; }
}

fn maintain_pointer_flight(host:&mut dyn ServerHost,player:PlayerRef,
    enabled:bool,saved:&mut Option<(u128,PlayerAbilities)>)
{
    if !enabled {
        restore_pointer_flight(host,saved);
        return;
    }
    let Some(abilities)=player.abilities(host) else {return;};
    if abilities.may_fly && abilities.flying {return;}
    if saved.is_none() { *saved=Some((player.uuid(),abilities)); }
    speedrun::update_flight(host,player,true);
}

fn orb_ids_at(host:&dyn ServerHost, dim:&str, at:[f64;3])->Vec<u32> {
    // The query includes orb boxes; only the precise spawn point belongs to
    // this block. Existing orbs, even if vanilla merges into one, stay put.
    host.experience_orbs(dim,at.map(|v|v-0.05),at.map(|v|v+0.05)).into_iter()
        .filter(|orb|orb.value>0 && distance_sq(orb.position,at)<0.003)
        .map(|orb|orb.id).collect()
}

fn move_new_orbs(
    host:&mut dyn ServerHost, dim:&str, origin:[f64;3], delivery:[f64;3], already:&[u32],
) {
    for id in orb_ids_at(host,dim,origin).into_iter().filter(|id|!already.contains(id)) {
        if let Some(orb)=host.entity(id) {
            let _=orb.teleport_to(host,delivery,None);
        }
    }
}

fn standing_column(eye: [f64;3], p: [i32;3]) -> bool {
    p[0] == eye[0].floor() as i32 && p[2] == eye[2].floor() as i32
       && p[1] < (eye[1]-1.6).floor() as i32
}

fn assign(
    host: &mut dyn ServerHost,
    level: LevelRef,
    eye: [f64;3],
    controls: &Controls,
    local: &[LocalHit],
    remote: &[Remote],
    allow: &[String],
    deny: &[String],
    targets: &mut [Option<Target>; MAX_CURSORS],
    hunts: &[Option<Hunt>; MAX_CURSORS],
    origins: &[[f64;3]; MAX_CURSORS],
    pick: Option<u8>,
    wood_left: u32,
    stone_left: u32,
    early_wood: bool,
    iron_short: bool,
    diamond_hoe: bool,
    deep_dark: bool,
    remaining: &[u32;MINERAL_TYPES],
    served: &mut [u64;MINERAL_TYPES],
    clock: u64,
) {
    let count = controls.count.min(MAX_CURSORS);
    let mut options = Vec::with_capacity(local.len()+remote.len());
    for (pos,id,from_client) in local.iter().map(|h|(h.pos,h.id.as_str(),false))
        .chain(remote.iter().map(|h|(h.pos,h.name.as_str(),h.job!=Job::Wood)))
    {
        let short = id.strip_prefix("minecraft:").unwrap_or(id);
        if deny.iter().any(|n| n==short) || (!allow.is_empty() && !allow.iter().any(|n| n==short))
            || quota_index(short).is_some_and(|i| remaining[i]==0) { continue; }
        let Some(job)=mining_job(short,from_client,controls,pick,wood_left,stone_left,diamond_hoe,deep_dark)
            else { continue };
        let distance = distance_sq(center(pos),eye);
        let score = match job {
            Job::Wood if wood_in_range(eye,pos) => distance.sqrt()*12.0
                + if early_wood && (pick.is_none() || pick==Some(0)) { -2900.0 } else { 30.0 },
            Job::Stone if starter_stone_source(short) && distance<=WORK_RANGE && !standing_column(eye,pos)
                => -2800.0 + distance.sqrt()*12.0,
            Job::Ore if ore_in_range(eye,pos) => distance.sqrt()*10.0 + ore_bias_of(short,iron_short)
                - quota_index(short).map(|i|remaining[i].min(640) as f64*0.45).unwrap_or(0.0),
            Job::Sculk if distance<=WORK_RANGE => distance.sqrt()*12.0 - 900.0,
            Job::Stone if from_client && ore_in_range(eye,pos) => distance.sqrt()*12.0-350.0,
            _=>continue,
        };
        options.push((score,pos,job,short,from_client));
    }
    // First order within each material by value/distance. Then schedule one
    // pass across all available ores before handing out a second of any kind.
    options.retain(|(_,pos,_,_,_)|!targets.iter().flatten().any(|t|t.pos==*pos));
    options.sort_unstable_by(|a,b| a.0.total_cmp(&b.0));
    let mut rounds=[0usize;MINERAL_TYPES];
    for target in targets.iter().flatten().filter(|t|t.job==Job::Ore) {
        if let Some(i)=target.material {rounds[i]+=1;}
    }
    for (score,_,job,wanted,_) in &mut options {
        if *job==Job::Ore && let Some(i)=quota_index(wanted) {
            *score+=ore_schedule_cost(rounds[i],*served,i);
            rounds[i]+=1;
        }
    }
    options.sort_unstable_by(|a,b| a.0.total_cmp(&b.0));
    let mut claimed: Vec<[i32;3]> = targets.iter().flatten().map(|t|t.pos).collect();
    let mut wood_claimed=targets.iter().flatten().filter(|t|t.job==Job::Wood).count() as u32;
    // A separate job records whether a stone slot is reserved for tools.
    let mut stone_claimed=targets.iter().flatten().filter(|t|t.job==Job::StarterStone).count() as u32;
    let mut probes=0usize;
    let mut at=0;
    for lane in 0..count {
        if hunts[lane].is_some() || targets[lane].is_some() { continue; }
        while let Some(&(_,pos,job,wanted,from_client))=options.get(at) {
            at+=1;
            if claimed.contains(&pos) {continue;}
            let starter=job==Job::Stone && starter_stone_source(wanted);
            if (job==Job::Wood && wood_claimed>=wood_left) || (starter && stone_claimed>=stone_left) {
                continue;
            }
            if probes>=ASSIGN_PROBES { return; }
            probes+=1;
            let Some(block)=level.block(host,pos) else {continue};
            // A client sample is only a hint. Recheck the exact block before dispatch.
            let id=block.id(host);
            let short=id.strip_prefix("minecraft:").unwrap_or(&id);
            if short!=wanted || mining_job(short,from_client,controls,pick,wood_left,stone_left,diamond_hoe,deep_dark)!=Some(job) {continue;}
            if matches!(short,"obsidian"|"crying_obsidian") && is_portal_frame_block(host,level,pos) {
                continue;
            }
            claimed.push(pos);
            if job==Job::Wood { wood_claimed+=1; }
            if starter { stone_claimed+=1; }
            if job==Job::Ore && let Some(i)=quota_index(short) { served[i]=clock; }
            targets[lane]=Some(Target {pos,block,material:quota_index(short),job:if starter {Job::StarterStone}else{job},
                step:0,flight_ticks:flight_ticks(origins[lane],pos),from:origins[lane],
                hit:center(pos),progress:0.0,beat:0});
            break;
        }
    }
}

fn nearby_station(
    host: &dyn ServerHost,
    level: LevelRef,
    eye: [f64; 3],
    id: &str,
) -> Option<[i32; 3]> {
    let anchor = eye.map(|v| v.floor() as i32);
    let mut best: Option<(f64, [i32; 3])> = None;
    for dx in -2..=2 {
        for dy in -2..=1 {
            for dz in -2..=2 {
                let pos = [anchor[0] + dx, anchor[1] + dy, anchor[2] + dz];
                let d = distance_sq(center(pos), eye);
                if d > STATION_RANGE || best.is_some_and(|(best, _)| best <= d) {
                    continue;
                }
                if level.block(host, pos).is_some_and(|b| b.id(host) == id) {
                    best = Some((d, pos));
                }
            }
        }
    }
    best.map(|(_, pos)| pos)
}

fn clear_crack(host: &mut dyn ServerHost, level: LevelRef, lane: usize, pos: [i32; 3]) {
    level.set_break_progress(host, -(lane as i32) - 1, pos, -1);
}

fn play_hit(
    host: &mut dyn ServerHost,
    level: LevelRef,
    pos: [i32; 3],
    lane: usize,
    breaking: bool,
    block_state: BlockState,
) {
    let Some(sound) = host.block_states().sound(block_state) else {
        return;
    };
    let (name, volume, pitch) = if breaking {
        (sound.break_sound.clone(), 0.85, 0.85)
    } else {
        (sound.hit.clone(), 0.5, 0.72)
    };
    let jitter = 0.03 * ((lane as f64 * 1.7).sin() as f32);
    level.play_sound(
        host,
        name.as_ref(),
        [
            pos[0] as f64 + 0.5,
            pos[1] as f64 + 0.5,
            pos[2] as f64 + 0.5,
        ],
        SoundSource::Blocks,
        volume,
        pitch + jitter,
    );
}

fn lane_hash(lane: usize, salt: u32) -> f64 {
    let x = (lane as f64 + 1.0) * 127.1 + salt as f64 * 311.7;
    let v = (x.sin() * 43758.5453123).fract();
    if v < 0.0 {
        -v
    } else {
        v
    }
}

fn orbit(anchor: [f64; 3], lane: usize, time: f64, scale: f64) -> [f64; 3] {
    let seed = lane_hash(lane, 1);
    let period = 65.0 + 40.0 * lane_hash(lane, 2);
    let frame = time / period + seed;
    let segment = frame.floor() as u32;
    let f = frame.fract();
    let blend = f * f * (3.0 - 2.0 * f);
    let drift = |salt: u32| {
        let a = lane_hash(lane, segment.wrapping_mul(19).wrapping_add(salt));
        let b = lane_hash(lane, segment.wrapping_add(1).wrapping_mul(19).wrapping_add(salt));
        (a + (b - a) * blend) * 2.0 - 1.0
    };
    let angle = lane as f64 * 2.399963229728653 + time * (0.034 + 0.023 * lane_hash(lane, 3));
    let tilt = 0.5 + 0.35 * drift(5);
    let node = seed * std::f64::consts::TAU;
    let r = (1.12 + 0.83 * lane_hash(lane, 4) + 0.22 * drift(7)) * (0.8 + 0.2 * scale);
    let x = angle.cos() * r;
    let z = angle.sin() * r * tilt.cos();
    [
        anchor[0] + x * node.cos() - z * node.sin() + 0.15 * drift(9),
        anchor[1] + 0.90 + 0.26 * drift(11) + angle.sin() * r * tilt.sin(),
        anchor[2] + x * node.sin() + z * node.cos() + 0.15 * drift(13),
    ]
}

fn advance_visuals(state: &mut State, anchor: [f64; 3], count: usize) {
    state.visuals.resize_with(count, || Cursor {
        trail: VecDeque::new(),
        target: false,
        job: Job::Idle,
    });
    let scale = f64::from(state.appearance) / 10.0;
    for (lane, cursor) in state.visuals.iter_mut().enumerate() {
        let idle = orbit(anchor, lane, state.visual_clock as f64, scale);
        let target = if state.work_enabled {state.targets[lane]} else {None};
        let hunt = if state.work_enabled {state.hunts[lane].map(|hunt|hunt.pos)} else {None};
        let desired = if let Some(target) = target {
            let goal = target.hit;
            let duration = f64::from(target.flight_ticks.max(1));
            let t = (f64::from(target.step) / duration).clamp(0.0, 1.0);
            // 匀速直线接近；不再使用 smoothstep 起步/冲刺曲线，矿石也不例外。
            std::array::from_fn(|i| {
                target.from[i] + (goal[i] - target.from[i]) * t
            })
        } else if let Some(pos) = hunt {
            pos
        } else {
            // 没有真实挖掘/战斗任务时，不按虚拟合成职业飞向工作台/熔炉，
            // 所有空闲指针只围绕玩家旋转。
            idle
        };
        cursor.target = target.is_some() || hunt.is_some();
        cursor.job = target
            .map(|target| target.job)
            .or_else(|| hunt.map(|_| Job::Hunt))
            .unwrap_or(Job::Idle);
        let next = match cursor.trail.back().copied() {
            // 跨维度/传送不把旧位置拖成一条长线；普通任务切换则限速。
            Some(last) if distance_sq(last, anchor) > 82.0 * 82.0 => {
                cursor.trail.clear();
                desired
            }
            Some(last) => approach(last, desired, 0.85),
            None => desired,
        };
        cursor.trail.push_back(next);
        if cursor.trail.len() > TRAIL_LENGTH {
            cursor.trail.pop_front();
        }
    }
}

/// 每根指针收拾自己的战利品：挖到的东西按任务归类，挪进它自己那一格。
fn collect_lanes(
    host: &mut dyn ServerHost,
    player: mod_api::PlayerRef,
    lanes: &mut Vec<Option<ItemStack>>,
    controls: &Controls,
) {
    let count = controls.count;
    if lanes.len() < workshop::MAX_LANES {
        lanes.resize(workshop::MAX_LANES, None);
    }
    let Some(slots) = player.inventory_slots(host) else {
        return;
    };
    for lane in 0..count.min(MAX_CURSORS).min(lanes.len()) {
        // 指针不再持有工具，玩家背包里的工具不会被它们顺走。
        let Some(held) = lanes[lane].clone() else {
            continue;
        };
        let room = 64u32.saturating_sub(held.count());
        if room == 0 {
            continue;
        }
        let target = held.item().id(host);
        let found = slots.iter().find_map(|(slot, stack)| {
            (stack.item().id(host) == target).then_some((*slot, stack.clone()))
        });
        let Some((slot, stack)) = found else { continue };
        let moved = stack.count().min(room);
        let mut merged = held.clone();
        let _ = merged.set_count(held.count() + moved);
        lanes[lane] = Some(merged);
        let _ = player.set_inventory_slot(host, slot, stack.shrink(moved));
    }
}


// ---------------- 游戏内参数菜单 ----------------

fn menu_panel(size: [f32; 2], pos: Option<[f32; 2]>) -> [f32; 4] {
    let w = 380.0;
    let h = 246.0;
    let (x, y) = match pos {
        Some([x, y]) => (x, y),
        None => ((size[0] - w) * 0.5, (size[1] - h) * 0.5),
    };
    [
        x.clamp(0.0, (size[0] - w).max(0.0)),
        y.clamp(0.0, (size[1] - h).max(0.0)),
        w,
        h,
    ]
}

fn place_index(host: &dyn ClientHost) -> usize {
    host.setting_choice("place").unwrap_or(0) as usize % 4
}

fn place_label(index: usize) -> &'static str {
    ["左上", "左下", "右上", "右下"][index % 4]
}

/// 参数按钮贴在窗口某一角（左上/左下/右上/右下），位置可在设置或菜单里改。
/// 把世界坐标投到 GUI 像素，供指针头上的工具图标定位。
fn project_to_screen(
    camera: &mod_api::Camera,
    size: [f32; 2],
    world: [f64; 3],
) -> Option<[f32; 2]> {
    let d = [
        world[0] - camera.position[0],
        world[1] - camera.position[1],
        world[2] - camera.position[2],
    ];
    let yaw = (camera.yaw as f64).to_radians();
    let pitch = (camera.pitch as f64).to_radians();
    let forward = [
        -yaw.sin() * pitch.cos(),
        -pitch.sin(),
        yaw.cos() * pitch.cos(),
    ];
    let right = [-forward[2], 0.0, forward[0]];
    let up = [
        -forward[0] * forward[1],
        forward[0] * forward[0] + forward[2] * forward[2],
        -forward[2] * forward[1],
    ];
    let depth = d[0] * forward[0] + d[1] * forward[1] + d[2] * forward[2];
    if depth <= 0.05 {
        return None;
    }
    let x = d[0] * right[0] + d[1] * right[1] + d[2] * right[2];
    let y = d[0] * up[0] + d[1] * up[1] + d[2] * up[2];
    let half = size[1] as f64 * 0.5 / 35.0f64.to_radians().tan();
    Some([
        (size[0] as f64 * 0.5 + x / depth * half) as f32,
        (size[1] as f64 * 0.5 - y / depth * half) as f32,
    ])
}

/// 原版按钮点击音，和 easy_pve 的手感一致。
fn click(host: &dyn ClientHost) {
    let _ = host.play_local_sound(&SoundPlay::ui("minecraft:ui.button.click"), 0);
}

/// 正方形参数按钮（26×26），位置可由玩家拖动。
const BUTTON_SIZE: f32 = 26.0;

fn params_button_rect(size: [f32; 2], place: usize) -> [f32; 4] {
    let w = BUTTON_SIZE;
    let h = BUTTON_SIZE;
    let margin = 6.0;
    let right = (size[0] - w - margin).max(margin);
    let bottom = (size[1] - h - margin).max(margin);
    let x = if place % 2 == 0 { margin } else { right };
    let y = if place < 2 { margin } else { bottom };
    [x, y, w, h]
}

fn toggle_label(host: &dyn ClientHost, key: &str, text: &str) -> Text {
    let on = host.setting_bool(key).unwrap_or(!matches!(key,"remote_mine"|"remote_gather"));
    Text::literal(format!("{text}：{}", if on { "开" } else { "关" }))
}

/// 名单条目显示成中文名；认不出就原样显示短 id。
fn short_label(host: &dyn ClientHost, short: &str) -> String {
    let id = format!("minecraft:{short}");
    mod_api::Identifier::parse(&id)
        .ok()
        .and_then(|ident| host.item_key(&ident))
        .and_then(|key| ItemStack::new(key, 1))
        .map(|stack| host.hover_name(&stack))
        .unwrap_or_else(|| short.to_owned())
}

fn play_click(host: &dyn ClientHost) {
    let _ = host.play_local_sound(&SoundPlay::ui("minecraft:ui.button.click"), 0);
}

/// 在上一帧记录的控件矩形里找命中。
fn hit_action(hits: &[([f32; 4], Action)], mouse: [f32; 2]) -> Option<Action> {
    hits.iter()
        .find(|(rect, _)| {
            mouse[0] >= rect[0]
                && mouse[0] <= rect[0] + rect[2]
                && mouse[1] >= rect[1]
                && mouse[1] <= rect[1] + rect[3]
        })
        .map(|(_, action)| *action)
}

/// 执行面板里的动作（切页 / 关闭 / 改设置）。
fn run_action(host: &dyn ClientHost, state: &mut State, action: Action) -> bool {
    match action {
        Action::ToggleWork => {
            toggle_work(host,state);
            true
        }
        Action::Tab(tab) => {
            state.tab = tab.min(3);
            true
        }
        Action::Close => {
            state.panel_open = false;
            state.close_request = true;
            true
        }
        Action::AddAllow | Action::AddDeny => {
            let Ok(Some(CrosshairTarget::Block { state: looked, .. })) =
                Result::<_, ()>::Ok(host.crosshair_target())
            else {
                return true;
            };
            let Some(text) = host.block_state_string(looked) else {
                return true;
            };
            let id = text.split('[').next().unwrap_or(&text);
            let short = id.strip_prefix("minecraft:").unwrap_or(id).to_owned();
            let list = if matches!(action, Action::AddAllow) {
                &mut state.allow_list
            } else {
                &mut state.deny_list
            };
            if !list.contains(&short) && list.len() < 32 {
                list.push(short);
            }
            true
        }
        Action::DelAllow(index) => {
            if index < state.allow_list.len() {
                state.allow_list.remove(index);
            }
            true
        }
        Action::DelDeny(index) => {
            if index < state.deny_list.len() {
                state.deny_list.remove(index);
            }
            true
        }
        other => {
            apply_action(host, other);
            true
        }
    }
}

/// 画一页参数面板，返回这一帧所有控件的矩形与动作（按下时按 GUI 坐标直接命中）。
fn draw_menu(
    host: &dyn ClientHost,
    draw: &mut dyn DrawContext,
    panel: [f32; 4],
    tab: u8,
    mouse: [f32; 2],
    allow: &[String],
    deny: &[String],
) -> Vec<([f32; 4], Action)> {
    let (ox, oy) = (panel[0], panel[1]);
    let mut hits: Vec<([f32; 4], Action)> = Vec::new();
    macro_rules! button {
        ($rect:expr, $label:expr, $action:expr) => {{
            let rect: [f32; 4] = $rect;
            let over = mouse[0] >= rect[0]
                && mouse[0] <= rect[0] + rect[2]
                && mouse[1] >= rect[1]
                && mouse[1] <= rect[1] + rect[3];
            let _ = draw.widget_button(rect, &$label, true, over);
            hits.push((rect, $action));
        }};
    }
    for (index, label) in [(0u8, "基础"), (1u8, "合成"), (2u8, "挖掘"), (3u8, "设置")] {
        button!(
            [ox + 6.0 + f32::from(index) * 78.0, oy + 6.0, 74.0, 18.0],
            Text::literal(label),
            Action::Tab(index)
        );
    }
    button!(
        [ox + panel[2] - 68.0, oy + 6.0, 60.0, 18.0],
        Text::literal("关闭"),
        Action::Close
    );
    match tab {
        0 => {
            let list = [
                (Action::Build, "build", "自动合成与放置"),
                (Action::Cook, "cook", "自动熔炉 / 烧矿"),
                (Action::Attack, "attack", "自动攻击敌对怪物"),
                (Action::HuntAnimals, "hunt_animals", "自动狩猎动物（熟肉）"),
                (Action::Armor, "armor", "自动做并穿盔甲"),
                (Action::Pickup, "pickup", "自动拾取掉落物"),
                (Action::Junk, "junk", "清杂石（圆石留64）"),
                (Action::Eat, "eat", "饥饿自动进食"),
                (Action::Portal, "portal", "自动搭地狱门"),
                (Action::Eye, "eye", "塞末影之眼"),
                (Action::Mlg, "mlg", "落地水"),
                (Action::RemoteMine, "remote_mine", "联机准星采矿"),
                (Action::RemoteGather, "remote_gather", "联机准星砍木/采石"),
                (Action::ToggleWork, "work_enabled", "指针工作"),
            ];
            for (index, (action, key, label)) in list.into_iter().enumerate() {
                let column = f32::from(u8::from(index >= 6));
                let row = if index >= 6 { index - 6 } else { index };
                button!(
                    [
                        ox + 8.0 + column * 180.0,
                        oy + 30.0 + row as f32 * 22.0,
                        172.0,
                        18.0,
                    ],
                    toggle_label(host, key, label),
                    action
                );
            }
        }
        2 => {
            let groups = [
                (Action::Logs, "allow_logs", "原木"),
                (Action::Stone, "allow_stone", "石头"),
                (Action::Ores, "allow_ore", "矿石"),
                (Action::Soil, "allow_soil", "泥土"),
                (Action::Leaves, "allow_leaves", "树叶"),
                (Action::Other, "allow_other", "其他"),
            ];
            for (index, (action, key, label)) in groups.into_iter().enumerate() {
                let column = (index % 3) as f32;
                let row = (index / 3) as f32;
                button!(
                    [
                        ox + 8.0 + column * 122.0,
                        oy + 28.0 + row * 19.0,
                        118.0,
                        17.0,
                    ],
                    toggle_label(host, key, label),
                    action
                );
            }
            for (index, (action, key, label)) in [
                (Action::DenyContainer, "deny_container", "禁容器"),
                (Action::DenyStation, "deny_station", "禁工作站"),
                (Action::DenyRedstone, "deny_redstone", "禁红石"),
                (Action::DenyDecor, "deny_decor", "禁装饰"),
            ]
            .into_iter()
            .enumerate()
            {
                let column = (index % 2) as f32;
                let row = (index / 2) as f32;
                button!(
                    [
                        ox + 8.0 + column * 183.0,
                        oy + 68.0 + row * 19.0,
                        178.0,
                        17.0,
                    ],
                    toggle_label(host, key, label),
                    action
                );
            }
            let title_allow = "白名单：只挖这些";
            draw.text(title_allow, [ox + 8.0, oy + 110.0], 0xff404040, false);
            let title_deny = "黑名单：禁止挖";
            draw.text(title_deny, [ox + 190.0, oy + 110.0], 0xff404040, false);
            for (column, (list, del)) in [
                (0.0f32, (allow, Action::DelAllow as fn(usize) -> Action)),
                (1.0, (deny, Action::DelDeny as fn(usize) -> Action)),
            ] {
                for row in 0..3usize {
                    let Some(id) = list.get(row) else { break };
                    let label = short_label(host, id);
                    button!(
                        [
                            ox + 8.0 + column * 182.0,
                            oy + 121.0 + row as f32 * 20.0,
                            178.0,
                            18.0,
                        ],
                        Text::literal(format!("{label}  ×")),
                        del(row)
                    );
                }
                let extra = list.len().saturating_sub(3);
                let add_label = if extra > 0 {
                    format!("＋ 准星方块（还有{extra}个）")
                } else {
                    "＋ 准星方块".to_owned()
                };
                let add = if column == 0.0 {
                    Action::AddAllow
                } else {
                    Action::AddDeny
                };
                button!(
                    [
                        ox + 8.0 + column * 182.0,
                        oy + 183.0,
                        178.0,
                        18.0,
                    ],
                    Text::literal(add_label),
                    add
                );
            }
        }
        1 => {
            let list = [
                (Action::CraftTools, "craft_tools", "自动合成：镐/斧"),
                (Action::CraftTorch, "craft_torch", "自动合成：火把"),
                (Action::CraftStation, "craft_station", "自动合成：工作台"),
                (Action::CraftPlanks, "craft_planks", "自动合成：木板/木棍"),
            ];
            for (row, (action, key, label)) in list.into_iter().enumerate() {
                button!(
                    [ox + 8.0, oy + 30.0 + row as f32 * 22.0, 178.0, 18.0],
                    toggle_label(host, key, label),
                    action
                );
            }
        }
        _ => {
            for (index, action, label) in [
                (0.0, Action::CountDown, "数量 -"),
                (1.0, Action::CountUp, "数量 +"),
            ] {
                button!(
                    [ox + 8.0 + index * 88.0, oy + 30.0, 84.0, 18.0],
                    Text::literal(label),
                    action
                );
            }
            for (index, action, label) in [
                (0.0, Action::SizeDown, "尺寸 -"),
                (1.0, Action::SizeUp, "尺寸 +"),
            ] {
                button!(
                    [ox + 8.0 + index * 88.0, oy + 54.0, 84.0, 18.0],
                    Text::literal(label),
                    action
                );
            }
            button!(
                [ox + 8.0, oy + 78.0, 178.0, 18.0],
                Text::literal("恢复默认"),
                Action::Reset
            );
        }
    }
    hits
}

fn bumped(host: &dyn ClientHost, key: &str, delta: f64, min: f64, max: f64, step: f64) -> String {
    let now = host.setting_f64(key).unwrap_or(min);
    let value = (now + delta).clamp(min, max);
    let value = (value / step).round() * step;
    if key == "count" {
        format!("{}", value.round() as i64)
    } else {
        format!("{:.2}", value)
    }
}

fn apply_action(host: &dyn ClientHost, action: Action) {
    match action {
        Action::AddAllow
        | Action::AddDeny
        | Action::DelAllow(_)
        | Action::DelDeny(_) => {
            // 名单的增删要改状态，统一在 run_action 里处理。
        }
        Action::CountDown => {
            host.set_setting(MOD_ID, "count", &bumped(host, "count", -1.0, 1.0, 32.0, 1.0));
        }
        Action::CountUp => {
            host.set_setting(MOD_ID, "count", &bumped(host, "count", 1.0, 1.0, 32.0, 1.0));
        }
        Action::SizeDown => {
            host.set_setting(
                MOD_ID,
                "pointer",
                &bumped(host, "pointer", -0.02, 0.10, 0.50, 0.01),
            );
        }
        Action::SizeUp => {
            host.set_setting(
                MOD_ID,
                "pointer",
                &bumped(host, "pointer", 0.02, 0.10, 0.50, 0.01),
            );
        }
        Action::Close => {}
        Action::ToggleWork => {}, // stateful, handled by run_action
        Action::RemoteMine | Action::RemoteGather => {
            let key=if action==Action::RemoteMine {"remote_mine"}else{"remote_gather"};
            let enabled=host.setting_bool(key).unwrap_or(false);
            host.set_setting(MOD_ID,key,if enabled {"false"} else {"true"});
        }
        Action::CraftTools | Action::CraftTorch | Action::CraftStation | Action::CraftPlanks => {
            let key = match action {
                Action::CraftTools => "craft_tools",
                Action::CraftTorch => "craft_torch",
                Action::CraftStation => "craft_station",
                _ => "craft_planks",
            };
            let now = host.setting_bool(key).unwrap_or(true);
            host.set_setting(MOD_ID, key, if now { "false" } else { "true" });
        }
        Action::Tab(_) => {}
        Action::Place => {
            let next = (place_index(host) + 1) % 4;
            host.set_setting(MOD_ID, "place", &format!("{next}"));
        }
        Action::Logs | Action::Stone | Action::Ores | Action::Soil | Action::Leaves
        | Action::Other | Action::Build | Action::Cook | Action::Attack | Action::HuntAnimals | Action::Armor
        | Action::DenyContainer | Action::DenyStation | Action::DenyRedstone
        | Action::DenyDecor | Action::Pickup | Action::Junk | Action::Eat | Action::Torch
        | Action::Bridge | Action::Portal | Action::Eye | Action::Mlg => {
            let key = match action {
                Action::Logs => "allow_logs",
                Action::Soil => "allow_soil",
                Action::Leaves => "allow_leaves",
                Action::Other => "allow_other",
                Action::DenyContainer => "deny_container",
                Action::DenyStation => "deny_station",
                Action::DenyRedstone => "deny_redstone",
                Action::DenyDecor => "deny_decor",
                Action::Pickup => "pickup",
                Action::Junk => "junk",
                Action::Eat => "eat",
                Action::Torch => "torch",
                Action::Bridge => "bridge",
                Action::Portal => "portal",
                Action::Eye => "eye",
                Action::Mlg => "mlg",
                Action::Stone => "allow_stone",
                Action::Ores => "allow_ore",
                Action::Build => "build",
                Action::Cook => "cook",
                Action::Attack => "attack",
                Action::HuntAnimals => "hunt_animals",
                Action::Armor => "armor",
                _ => "haste",
            };
            let now = host.setting_bool(key).unwrap_or(true);
            host.set_setting(MOD_ID, key, if now { "false" } else { "true" });
        }
        Action::Reset => {
            host.set_setting(MOD_ID, "count", "16");
            host.set_setting(MOD_ID, "pointer", "0.18");
            host.set_setting(MOD_ID, "place", "0");
            for key in [
                "allow_logs",
                "allow_stone",
                "allow_ore",
                "allow_soil",
                "allow_leaves",
                "allow_other",
                "build",
                "cook",
                "attack",
                "armor",
                "deny_container",
                "deny_station",
                "deny_redstone",
                "deny_decor",
            ] {
                host.set_setting(
                    MOD_ID,
                    key,
                    if key.starts_with("allow_") { "true" } else { "true" },
                );
            }
            host.set_setting(MOD_ID, "allow_soil", "false");
            host.set_setting(MOD_ID, "allow_leaves", "false");
            host.set_setting(MOD_ID, "allow_other", "false");
            host.set_setting(MOD_ID, "hunt_animals", "true");
            host.set_setting(MOD_ID, "remote_mine", "false");
            host.set_setting(MOD_ID, "remote_gather", "false");
        }

    }
}

fn draw_vanilla_panel(draw: &mut dyn DrawContext, panel: [f32; 4]) {
    draw.fill(panel, 0xffc6c6c6);
    draw.fill([panel[0], panel[1], panel[2], 2.0], 0xffffffff);
    draw.fill([panel[0], panel[1], 2.0, panel[3]], 0xffffffff);
    draw.fill(
        [panel[0], panel[1] + panel[3] - 2.0, panel[2], 2.0],
        0xff555555,
    );
    draw.fill(
        [panel[0] + panel[2] - 2.0, panel[1], 2.0, panel[3]],
        0xff555555,
    );
    draw.fill(
        [
            panel[0] + 3.0,
            panel[1] + 3.0,
            panel[2] - 6.0,
            panel[3] - 6.0,
        ],
        0xff8b8b8b,
    );
    draw.fill(
        [
            panel[0] + 4.0,
            panel[1] + 4.0,
            panel[2] - 8.0,
            panel[3] - 8.0,
        ],
        0xff373737,
    );
    draw.fill(
        [
            panel[0] + 5.0,
            panel[1] + 5.0,
            panel[2] - 10.0,
            panel[3] - 10.0,
        ],
        0xff8b8b8b,
    );
}

#[mod_api::horizon_mod]
impl Hooks for Wheelchair {
    fn register(&self, registrar: &mut dyn Registrar, _: &RegistrationContext) {
        registrar.register_key_mapping(
            KeyRegistration::new("toggle", "key.keyboard.g").label("召唤／收回鼠标群"),
        );
        registrar.register_key_mapping(
            KeyRegistration::new("menu", "key.keyboard.k").label("鼠标群参数菜单"),
        );
        registrar.register_key_mapping(
            KeyRegistration::new("work", "key.keyboard.j").label("指针工作／只环绕"),
        );
        let _ = registrar.register_setting(SettingSpec::toggle("touch", "触屏召唤鼠标群", false));
        let _ = registrar.register_setting(SettingSpec::toggle("work_enabled", "指针工作", true));
        let _ =
            registrar.register_setting(SettingSpec::range("count", "游标数量", 1.0, 32.0, 1.0, 16.0));
        let _ = registrar.register_setting(SettingSpec::range(
            "pointer",
            "指针尺寸",
            0.10,
            0.50,
            0.01,
            0.18,
        ));
        let _ = registrar.register_setting(SettingSpec::toggle("allow_logs", "挖掘名单：原木", true));
        let _ = registrar.register_setting(SettingSpec::toggle("allow_stone", "挖掘名单：石头", true));
        let _ = registrar.register_setting(SettingSpec::toggle("allow_ore", "挖掘名单：矿石", true));
        let _ = registrar.register_setting(SettingSpec::toggle("remote_mine", "联机准星采矿", false));
        let _ = registrar.register_setting(SettingSpec::toggle("remote_gather", "联机准星砍木/采石", false));
        let _ = registrar.register_setting(SettingSpec::toggle("allow_soil", "挖掘名单：泥土沙砾", false));
        let _ = registrar.register_setting(SettingSpec::toggle("allow_leaves", "挖掘名单：树叶", false));
        let _ = registrar.register_setting(SettingSpec::toggle("allow_other", "挖掘名单：其他方块", false));
        let _ = registrar.register_setting(SettingSpec::toggle("deny_container", "禁止：容器方块", true));
        let _ = registrar.register_setting(SettingSpec::toggle("deny_station", "禁止：工作站", true));
        let _ = registrar.register_setting(SettingSpec::toggle("deny_redstone", "禁止：红石元件", true));
        let _ = registrar.register_setting(SettingSpec::toggle("deny_decor", "禁止：玻璃等装饰", true));
        let _ =
            registrar.register_setting(SettingSpec::toggle("build", "自动合成与放置功能方块", true));
        let _ = registrar.register_setting(SettingSpec::toggle("cook", "自动使用熔炉", true));
        let _ = registrar.register_setting(SettingSpec::toggle("attack", "自动攻击附近敌对怪物", true));
        let _ = registrar.register_setting(SettingSpec::toggle("hunt_animals", "狩猎动物（掉熟肉）", true));
        let _ = registrar.register_setting(SettingSpec::toggle("armor", "自动制作并穿盔甲", true));
        let _ = registrar.register_setting(SettingSpec::toggle(
            "nether_auto",
            "地狱速通：自动起飞/传送找堡垒/金锭换珍珠/回程门",
            true,
        ));
        let _ = registrar.register_setting(SettingSpec::choice(
            "place",
            "参数按钮位置",
            ["左上", "左下", "右上", "右下"],
            0,
        ));
    }

    fn client_tick_pre(&self, host: &mut dyn ClientHost, _: &mut ClientTickPreEvent) {
        let (owns_server,working,controls,mut prev,mut held,mut ticks,allow,deny)={
            let s=self.state.lock().unwrap();
            (s.owns_server,s.work_enabled,s.controls,s.remote_target,s.remote_attack,
                s.remote_ticks,s.allow_list.clone(),s.deny_list.clone())
        };
        let aimed=if !owns_server && working
            && let Some(c)=controls.filter(|c|c.active)
            && host.playing() && host.window_focused() && !host.is_paused()
        {
            let mine=c.ores&&host.setting_bool("remote_mine").unwrap_or(false);
            let gather=(c.logs||c.stone)&&host.setting_bool("remote_gather").unwrap_or(false);
            if mine||gather {remote_block_under_crosshair(host,&allow,&deny,mine,gather&&c.logs,gather&&c.stone)}
            else {None}
        } else {None};
        if prev.is_none() && aimed.is_none() && !held {return;}

        if prev!=aimed || aimed.is_none() {
            if held { release_pointer_attack(host); }
            held=false;
            prev=aimed;
            ticks=0;
        } else if ticks>=120 && held {
            // Don't keep retrying a protected or otherwise stalled block.
            release_pointer_attack(host);
            held=false;
        } else if !held && ticks<120 && !attack_is_down(host) {
            if host.set_mapping_down("key.attack",true).is_ok() && attack_is_down(host) {
                held=true;
                let _=host.click_mapping("key.attack");
            }
        }
        if held {ticks=ticks.saturating_add(1);}
        let mut s=self.state.lock().unwrap();
        s.remote_target=prev;
        s.remote_attack=held;
        s.remote_ticks=ticks;
    }

    fn client_tick_post(&self, host: &mut dyn ClientHost, _: &mut ClientTickPostEvent) {
        let Some(player) = host.local_player() else {
            *self.state.lock().unwrap() = State::default();
            return;
        };
        // 自动化不能因为云手机/云电脑窗口暂时失焦就整个暂停；
        // 窗口焦点只影响按键边沿采样。
        let in_world = host.playing();
        let key_focused = in_world && host.window_focused();
        let playing = in_world;
        let down = key_focused && host.is_down(MOD_ID, "toggle");
        let menu_down = host.is_down(MOD_ID, "menu");
        let touch = host.setting_bool("touch").unwrap_or(false);
        let work_key=key_focused&&host.is_down(MOD_ID,"work");
        let saved_work=host.setting_bool("work_enabled");
        let count = host.setting_f64("count").unwrap_or(16.0).clamp(1.0, 32.0) as usize;
        let pointer = host
            .setting_f64("pointer")
            .unwrap_or(POINTER_SCALE)
            .clamp(0.10, 0.50);
        let anchor = player.entity().position(host);
        let mut controls = Controls {
            player: player.uuid(),
            active: false,
            count,
            playing,
            logs: host.setting_bool("allow_logs").unwrap_or(true),
            stone: host.setting_bool("allow_stone").unwrap_or(true),
            ores: host.setting_bool("allow_ore").unwrap_or(true),
            build: host.setting_bool("build").unwrap_or(true),
            cook: host.setting_bool("cook").unwrap_or(true),
            attack: host.setting_bool("attack").unwrap_or(true),
            hunt_animals: host.setting_bool("hunt_animals").unwrap_or(true),
            armor: host.setting_bool("armor").unwrap_or(true),
            soil: host.setting_bool("allow_soil").unwrap_or(false),
            leaves: host.setting_bool("allow_leaves").unwrap_or(false),
            other: host.setting_bool("allow_other").unwrap_or(false),
            deny_container: host.setting_bool("deny_container").unwrap_or(true),
            deny_station: host.setting_bool("deny_station").unwrap_or(true),
            deny_redstone: host.setting_bool("deny_redstone").unwrap_or(true),
            deny_decor: host.setting_bool("deny_decor").unwrap_or(true),
            craft_tools: host.setting_bool("craft_tools").unwrap_or(true),
            craft_torch: host.setting_bool("craft_torch").unwrap_or(true),
            craft_station: host.setting_bool("craft_station").unwrap_or(true),
            craft_planks: host.setting_bool("craft_planks").unwrap_or(true),
            bridge: host.setting_bool("bridge").unwrap_or(true),
            portal: host.setting_bool("portal").unwrap_or(true),
            eye: host.setting_bool("eye").unwrap_or(true),
            mlg: host.setting_bool("mlg").unwrap_or(true),
            nether_auto: host.setting_bool("nether_auto").unwrap_or(true),
            pickup: host.setting_bool("pickup").unwrap_or(true),
            junk: host.setting_bool("junk").unwrap_or(true),
            eat: host.setting_bool("eat").unwrap_or(true),
            torch: host.setting_bool("torch").unwrap_or(true),
        };
        let cursor = host.cursor();
        // 指针越多，客户端预扫描越要让出帧时间；扫描结果会缓存并由服务端继续校验。
        let ore_scan_interval = if count >= 24 {
            6
        } else if count >= 12 {
            4
        } else {
            2
        };
        {
            let mut state = self.state.lock().unwrap();
            let size = state.ui_size;
            let base = state.panel_pos;
            if let Some(enabled)=saved_work {set_work_enabled(&mut state,enabled);}
            if work_key && !state.work_key {toggle_work(host,&mut state);}
            state.work_key=work_key;
            state.visual_clock=state.visual_clock.wrapping_add(1);
            if let Some(track) = state.drag {
                let dx = cursor[0] - track[0];
                let dy = cursor[1] - track[1];
                if dx.abs() > 0.01 || dy.abs() > 0.01 {
                    let base = base.unwrap_or([track[2], track[3]]);
                    state.panel_pos = Some([
                        (base[0] + dx).clamp(0.0, (size[0] - 380.0).max(0.0)),
                        (base[1] + dy).clamp(0.0, (size[1] - 246.0).max(0.0)),
                    ]);
                    if let Some(track) = state.drag.as_mut() {
                        track[0] = cursor[0];
                        track[1] = cursor[1];
                    }
                }
            }
            if down && !state.key_down {
                state.keyboard = !state.keyboard;
            }
            state.key_down = down;
            if menu_down && !state.menu_key {
                // 0.11.40：面板键与右上角「参数」按钮走同一入口，统一打开参数面板。
                state.pending_open = true;
                state.panel_open = false;
            }
            state.menu_key = menu_down;
            if host.mod_screen().is_none() && host.screen_title().is_none() {
                state.panel_open = false;
                state.drag = None;
            }
            controls.active = touch || state.keyboard;
            state.controls = Some(controls);
            if state.owns_server && state.work_enabled && controls.active && playing && (controls.ores || controls.portal || controls.stone)
                && state.visual_clock % ore_scan_interval == 0
                && let Some(pos)=anchor
                && let Some(level)=player.entity().level(host)
            {
                scan_client_ore(host,level,pos,&mut state.ore_scout,controls.ores,controls.portal);
            }
            state.pointer = pointer;
            state.appearance = if controls.active {
                (state.appearance + 1).min(10)
            } else {
                state.appearance.saturating_sub(1)
            };
            if let Some(anchor) = anchor
                && state.appearance > 0
            {
                advance_visuals(&mut state, anchor, count);
                if state.work_enabled && state.remote_attack && let Some((pos,job))=state.remote_target
                    && let Some(visual)=state.visuals.first_mut()
                {
                    if let Some(last)=visual.trail.back_mut() { *last=center(pos); }
                    visual.job=job;
                }
            } else {
                state.visuals.clear();
            }
        }
        let (close, pending) = {
            let mut state = self.state.lock().unwrap();
            (
                std::mem::take(&mut state.close_request),
                state.pending_open,
            )
        };
        if close {
            host.mod_screen_close(MOD_ID);
            self.state.lock().unwrap().pending_open = false;
        }
        if pending {
            if host.mod_screen() == Some(MOD_ID) {
                self.state.lock().unwrap().pending_open = false;
            } else if host.mod_screen().is_none() && !host.mod_screen_open(MOD_ID) {
                // 别的界面（背包/箱子）开着时先关掉，下一 tick 再开
                host.close_screen();
            }
        }
    }

    fn client_disconnecting(&self, _: &dyn ClientHost, _: &mut ClientDisconnectingEvent) {
        *self.state.lock().unwrap() = State::default();
    }

    fn server_tick(&self, host: &mut dyn ServerHost, event: &mut ServerTickEvent) {
        self.state.lock().unwrap().owns_server=true;
        if !matches!(
            event.phase,
            ServerTickPhase::ServerTickEnd {
                world_running: true
            }
        ) {
            return;
        }
        let paused={
            let mut state=self.state.lock().unwrap();
            if state.work_enabled && state.controls.is_some_and(|c|c.active) {
                None
            } else {
                state.hunts.fill(None);
                Some((state.level,std::mem::replace(&mut state.targets,[None;MAX_CURSORS]),state.flight_before.take()))
            }
        };
        if let Some((level,targets,mut flight))=paused {
            SHIELD_READY.store(false,std::sync::atomic::Ordering::Relaxed);
            if let Some(level)=level {
                for (lane,target) in targets.into_iter().enumerate() {
                    if let Some(target)=target && target.progress>0.0 {
                        clear_crack(host,level,lane,target.pos);
                    }
                }
            }
            restore_pointer_flight(host,&mut flight);
            if flight.is_some() {self.state.lock().unwrap().flight_before=flight;}
            return;
        }
        let (
            controls,
            clock,
            mut targets,
            mut hunts,
            mut work,
            previous_level,
            cursor_positions,
        ) = {
            let mut state = self.state.lock().unwrap();
            state.clock = state.clock.wrapping_add(1);
            (
                state.controls,
                state.clock,
                state.targets,
                state.hunts,
                state.work.clone(),
                state.level,
                std::array::from_fn::<_, MAX_CURSORS, _>(|lane| state.visuals.get(lane).and_then(|c| c.trail.back()).copied()),
            )
        };
        let Some(controls) = controls.filter(|c| c.active) else {
            return;
        };
        let Some(player) = host.player(controls.player).filter(|p| {
            p.game_mode(host) == Some(GameMode::Survival) && p.may_build(host) == Some(true)
        }) else {
            return;
        };
        let Some(level) = player.level(host) else {
            return;
        };
        let Some(eye) = player.entity().eye_position(host) else {
            return;
        };
        let cursor_positions = cursor_positions.map(|p| p.filter(|p| distance_sq(*p, eye) < 6400.0).unwrap_or(eye));
        let in_nether = level
            .dimension_type(host)
            .map(|d| d.id == "minecraft:the_nether")
            .unwrap_or(false);
        let deep_dark = level
            .biome_at(host, eye.map(|v| v.floor() as i32))
            .map(|biome| biome.contains("deep_dark"))
            .unwrap_or(false);
        // 地狱阶段每 tick 维持飞行（与 flight.hmod 相同的 abilities 写法）。
        let mut flight=self.state.lock().unwrap().flight_before.take();
        maintain_pointer_flight(host,player,controls.nether_auto&&in_nether,&mut flight);
        self.state.lock().unwrap().flight_before=flight;
        if previous_level != Some(level) {
            targets.fill(None);
            hunts.fill(None);
            work = Workshop::default();
        }
        targets[controls.count..].fill(None);
        hunts[controls.count..].fill(None);
        let mut mined = 0;
        let mut kills = 0;
        let mut speed_note: Option<String> = None;
        if controls.playing {
            work.ensure_tools();

            let inv = player.inventory_slots(host).unwrap_or_default();
            let inv: Vec<(u32, ItemStack)> = inv;
            let stock=stock_of(host,&work,&inv);
            let logs_now=stock.logs;
            let mut wood_left=wood_room(logs_now);
            let [held_pick,held_axe,held_hoe,held_sword,held_shovel]=best_work_tools(host,&inv,&work.lanes);
            let have_stone_storage=inv.iter().filter(|(slot,_)|*slot<36).count()<36
                || work.lanes.iter().any(Option::is_none) || stock.stone>0;
            let mut stone_left=starter_stone_room(controls.stone&&controls.build&&controls.craft_tools&&have_stone_storage,
                [&held_pick,&held_sword,&held_axe,&held_shovel].map(|t|t.as_ref().map(|(_,tier)|*tier)),stock.stone);
            let pick_tier=held_pick.as_ref().map(|(_,tier)|*tier);
            let diamond_hoe=held_hoe.as_ref().is_some_and(|(stack,tier)| {
                *tier>=3 && (stack.item().id(host).ends_with("diamond_hoe")
                    || stack.item().id(host).ends_with("netherite_hoe"))
            });
            let iron_low=stock.mineral[0].saturating_sub(stock.blocks[0].saturating_mul(9))<16;
            let early_wood=logs_now<10;
            let mut remaining:[u32;MINERAL_TYPES]=std::array::from_fn(|i|
                material_capacity(i,stock.mineral[i],stock.blocks[i]));
            let (allow, deny) = {
                let state = self.state.lock().unwrap();
                (state.allow_list.clone(), state.deny_list.clone())
            };
            {
                let mut state = self.state.lock().unwrap();
                if previous_level != Some(level) {
                    state.local_scout = LocalScout::default();
                    state.wood_scout = WoodScout::default();
                }
                if clock % 2 == 0 && clock % 6 != 4 {
                    scan_local(host, level, eye, &mut state.local_scout);
                } else if clock % 4 == 1 && controls.logs && wood_left > 0 {
                    update_wood_scout(host, level, eye, &controls,
                        &allow, &deny, &mut state.wood_scout);
                }
            }
            if !controls.attack {
                hunts.fill(None);
            }
            // 战斗先认领；派矿时不得把同一条线路重新分给挖矿。
            if controls.attack {
                update_hunts(host, level, eye, &controls, &mut targets, &mut hunts,
                    &cursor_positions, clock);
            }
            if clock % 6 == 2 && targets[..controls.count].iter().any(Option::is_none) {
                let mut state = self.state.lock().unwrap();
                let mut served=state.ore_served;
                let remote: Vec<Remote> = state.ore_scout.hits.iter()
                    .filter(|_|state.ore_scout.dimension==Some(level.dimension()))
                    .chain(state.wood_scout.found.iter()).cloned().collect();
                assign(host, level, eye, &controls, &state.local_scout.hits,
                    &remote, &allow, &deny, &mut targets, &hunts, &cursor_positions, pick_tier,
                    wood_left, stone_left, early_wood, iron_low, diamond_hoe, deep_dark, &remaining,&mut served,clock);
                state.ore_served=served;
            }
            let mut cobble = inv.iter().filter(|(slot,_)| *slot<36)
                .filter(|(_,stack)| is_cobble_keep(&stack.item().id(host)))
                .map(|(_,stack)|stack.count()).sum::<u32>();
            let start_lane=(clock as usize).wrapping_mul(MINING_LANES_PER_TICK)%controls.count;
            let mut active_processed=0usize;
            let mut completed_ore = Vec::new();
            let mut completed_wood = Vec::new();
            for offset in 0..controls.count {
                let lane=(start_lane+offset)%controls.count;
                let assignment=&mut targets[lane];
                let Some(target) = assignment else { continue };
                if hunts[lane].is_some() {
                    clear_crack(host, level, lane, target.pos);
                    *assignment = None;
                    continue;
                }
                if (target.job == Job::Wood && wood_left == 0)
                    || (target.job == Job::StarterStone && (stone_left == 0 || standing_column(eye,target.pos))) {
                    clear_crack(host, level, lane, target.pos);
                    *assignment = None;
                    continue;
                }
                if target.step < target.flight_ticks {
                    target.step = target.step.saturating_add(1);
                    continue;
                }
                if active_processed>=MINING_LANES_PER_TICK { continue; }
                active_processed+=1;
                let target_id = target.block.id(host);
                let short = target_id.strip_prefix("minecraft:").unwrap_or(&target_id).to_owned();
                // 工具必须真的存在：空手只能砍树，挖石头/矿都要有对应等级的镐。
                let held = if target.job == Job::Wood {
                    held_axe.clone()
                } else if target.job == Job::Sculk {
                    held_hoe.clone()
                } else {
                    held_pick.clone()
                };
                let (tool_stack, tool_tier) = match held {
                    Some((stack, tier)) => (Some(stack), tier),
                    None => (None, 0u8),
                };
                if tool_stack.is_none()
                    && !matches!(target.job, Job::Wood | Job::Sculk)
                {
                    clear_crack(host, level, lane, target.pos);
                    *assignment = None;
                    continue;
                }
                if target.job == Job::Sculk {
                    let enough_hoe = tool_stack.as_ref().is_some_and(|stack| {
                        tool_tier >= 3
                            && (stack.item().id(host).ends_with("diamond_hoe")
                                || stack.item().id(host).ends_with("netherite_hoe"))
                    });
                    if !enough_hoe {
                        clear_crack(host, level, lane, target.pos);
                        *assignment = None;
                        continue;
                    }
                } else if tool_tier_needed(&short) > tool_tier {
                    clear_crack(host, level, lane, target.pos);
                    *assignment = None;
                    continue;
                }
                let quota = quota_index(&short);
                if quota.is_some_and(|i| remaining[i] == 0) || (is_ore(&short) && !controls.ores) {
                    clear_crack(host, level, lane, target.pos);
                    *assignment = None;
                    continue;
                }
                if (short == "obsidian" || short == "crying_obsidian" || short == "nether_portal")
                    && is_portal_frame_block(host, level, target.pos)
                {
                    clear_crack(host, level, lane, target.pos);
                    *assignment = None;
                    continue;
                }
                if is_disabled_ore(&short) {
                    clear_crack(host, level, lane, target.pos);
                    *assignment = None;
                    continue;
                }
                let tool_stack = tool_stack.as_ref();
                let remote_kind = matches!(target.job,Job::Ore|Job::Stone);
                let range_ok = if target.job == Job::Wood {
                    wood_in_range(eye,target.pos)
                } else if remote_kind {
                    ore_in_range(eye,target.pos)
                } else {
                    distance_sq(eye,center(target.pos)) <= WORK_RANGE
                };
                let want = if target.job == Job::StarterStone {Job::Stone} else {target.job};
                let valid = range_ok && level.block(host,target.pos)==Some(target.block)
                    && !deny.iter().any(|id|id==&short)
                    && (allow.is_empty() || allow.iter().any(|id|id==&short))
                    && mining_job(&short,remote_kind,&controls,pick_tier,wood_left,stone_left,diamond_hoe,deep_dark)==Some(want);
                if !valid {
                    clear_crack(host, level, lane, target.pos);
                    *assignment = None;
                    continue;
                }

                let Some(block_state) = level.block_state(host, target.pos) else {
                    *assignment = None;
                    continue;
                };
                let hardness = host
                    .block_states()
                    .destroy_speed(block_state)
                    .unwrap_or(1.5);
                if !(hardness > 0.0) {
                    clear_crack(host, level, lane, target.pos);
                    *assignment = None;
                    continue;
                }
                // 指针按钻石工具模板结算：API 给不出速度时按钻石倍率兜底，
                // 再叠一个整体加速，避免每块石头要挖十几 tick。
                let api_speed = level
                    .block_break_speed(host, target.pos, tool_stack)
                    .unwrap_or(0.0);
                // 按手里这把工具的真实倍率算：木镐慢、钻石镐快。
                let speed = (if api_speed > 0.0 { api_speed } else { 1.0 }) * 2.0;
                target.progress += speed / hardness / 10.0;
                target.beat = target.beat.wrapping_add(1);
                if target.beat % 5 == 0 {
                    play_hit(host, level, target.pos, lane, false, block_state);
                }
                let stage = ((target.progress * 10.0) as i32).min(9);
                level.set_break_progress(host, -(lane as i32) - 1, target.pos, stage);
                if target.progress >= 1.0 {
                    level.set_break_progress(host, -(lane as i32) - 1, target.pos, -1);
                    play_hit(host, level, target.pos, lane, true, block_state);
                    let ore_origin=center(target.pos);
                    let xp_source=matches!(target.job,Job::Ore|Job::Sculk);
                    let dimension=if xp_source {level.dimension().id(host)} else {None};
                    let already=dimension.as_deref().map(|dim|orb_ids_at(host,dim,ore_origin)).unwrap_or_default();
                    let drops = level
                        .destroy_block(host, target.pos, true, tool_stack, true)
                        .ok()
                        .flatten();
                    let broken = level.block(host, target.pos).is_some_and(|b| b.id(host) == "minecraft:air");
                    if broken {
                        if let Some(dim)=dimension.as_deref() {
                            let delivery=[eye[0],eye[1]-1.2,eye[2]];
                            move_new_orbs(host,dim,ore_origin,delivery,&already);
                        }
                        mined += 1;
                        if target.job == Job::StarterStone {
                            // Reserve when the block breaks, even if inventory is full.
                            stone_left=stone_left.saturating_sub(1);
                        }
                        if remote_kind { completed_ore.push(target.pos); }
                        if target.job==Job::Wood {completed_wood.push(target.pos);}
                        for mut stack in drops.into_iter().flatten() {
                            let id = stack.item().id(host);
                            if let Some((i,weight))=quota_drop(&id) {
                                let allowed=allowed_ore_drop(remaining[i],weight,stack.count());
                                if allowed<stack.count() {
                                    let mut excess=stack.clone();
                                    if excess.set_count(stack.count()-allowed).is_ok() {
                                        let _=level.pop_resource(host,target.pos,excess);
                                    }
                                }
                                if allowed==0 || stack.set_count(allowed).is_err() {continue;}
                                remaining[i]=remaining[i].saturating_sub(allowed.saturating_mul(weight));
                            }
                            if is_log(id.strip_prefix("minecraft:").unwrap_or(&id)) {
                                let keep = wood_left.min(stack.count());
                                let excess = stack.count().saturating_sub(keep);
                                if excess > 0 {
                                    let mut rest = stack.clone();
                                    if rest.set_count(excess).is_ok() {
                                        let _ = level.pop_resource(host, target.pos, rest);
                                    }
                                }
                                if keep > 0 {
                                    let mut kept = stack;
                                    if kept.set_count(keep).is_ok() {
                                        wood_left -= keep;
                                        route_drop(host, player, &mut work, &mut cobble, kept);
                                    }
                                }
                            } else if target.job==Job::StarterStone && stone_tool_material(&id) {
                                // Keep crafting materials in the workshop even with a full backpack.
                                if let Some(rest)=work.put(stack) {
                                    route_drop(host, player, &mut work, &mut cobble, rest);
                                }
                            } else {
                                route_drop(host, player, &mut work, &mut cobble, stack);
                            }
                        }
                    }
                    *assignment = None;
                }
            }
            if !completed_ore.is_empty() || !completed_wood.is_empty() {
                let mut state=self.state.lock().unwrap();
                state.ore_scout.hits.retain(|h|!completed_ore.contains(&h.pos));
                let cache=&mut state.wood_scout.found;
                cache.retain(|h|!completed_wood.contains(&h.pos));
                for [x,y,z] in completed_wood.into_iter().take(MINING_LANES_PER_TICK) {
                    for pos in [[x,y-1,z],[x,y+1,z]] {
                        if cache.len()>=48 || cache.iter().any(|h|h.pos==pos) || !wood_in_range(eye,pos) {continue;}
                        let Some(block)=level.block(host,pos) else {continue;};
                        let id=block.id(host);
                        let short=id.strip_prefix("minecraft:").unwrap_or(&id);
                        if is_log(short) && accepts(&id,controls,0,&allow,&deny) {
                            cache.push(Remote{pos,job:Job::Wood,dist:distance_sq(center(pos),eye),name:short.into()});
                        }
                    }
                }
            }
            if controls.attack {
                run_hunts(
                    host,
                    player,
                    eye,
                    &mut hunts,
                    &controls,
                    clock,
                    &mut kills,
                );
            }
        } else {
            targets.fill(None);
            hunts.fill(None);
        }
        if deep_dark && clock % 20 == 0 {
            workshop::ensure_diamond_hoe(host, player, &mut work, clock);
        }
        if clock % 6 == 4 && (controls.build || controls.cook || controls.armor) {
            let table = if clock % 12 == 4 && work.table.is_none() {
                nearby_station(host, level, eye, "minecraft:crafting_table")
            } else { None };
            let furnace = if clock % 12 == 10 && work.furnace.is_none() && controls.cook {
                nearby_station(host, level, eye, "minecraft:furnace")
            } else { None };
            let mut found = [table.or(work.table), furnace.or(work.furnace)];
            for (index, id) in [(0usize, "minecraft:crafting_table"), (1, "minecraft:furnace")] {
                if let Some(pos) = found[index]
                    && !level.block(host, pos).is_some_and(|b| b.id(host) == id)
                {
                    found[index] = None;
                }
            }
            work.table = found[0];
            work.furnace = found[1];
            let craft_lane = (controls.count >= 2).then_some(0usize);
            let smelt_lane = (controls.count >= 3).then_some(1usize);
            // 每轮只跑一次工坊，避免和扫描、战斗挤在同一帧。
            for _ in 0..1 {
                workshop::tick(
                    host,
                    player,
                    level,
                    &mut work,
                    found[0],
                    found[1],
                    controls.build || controls.armor,
                    controls.cook,
                    controls.armor,
                    craft_lane,
                    smelt_lane,
                    clock,
                    [
                        controls.craft_tools,
                        controls.craft_torch,
                        controls.craft_station,
                        controls.craft_planks,
                    ],
                );
            }
        }
        if clock % 20 == 8 {
            // 同类工具/同部位护甲只留最好的一件，多出来的直接销毁。
            dedupe_gear(host, player);
            compact_minerals(host, player, &work);
            arrange_hotbar(host, player);
            equip_offhand(host, player);
            let shield_ready = player
                .inventory_slots(host)
                .map(|ss| {
                    ss.iter()
                        .any(|(_, st)| st.item().id(host) == "minecraft:shield")
                })
                .unwrap_or(false);
            SHIELD_READY.store(
                shield_ready,
                std::sync::atomic::Ordering::Relaxed,
            );
            fill_water_bucket(host, player, level, eye);
            let mut lanes = std::mem::take(&mut work.lanes);
            collect_lanes(host, player, &mut lanes, &controls);
            // 之前没送出去的东西，趁背包有空位补交。
            let _ = workshop::flush_pending(host, player, &mut lanes);
            work.lanes = lanes;
        }
        if controls.pickup && clock % 10 == 7 {
            let blocked = {
                let mut state = self.state.lock().unwrap();
                state.blocked_pickups.retain(|entry| entry.until > clock);
                state.blocked_pickups.iter().map(|b| (b.item, b.player, b.until)).collect::<Vec<_>>()
            };
            let lanes_stock=stock_of(host,&work,&[]);
            let _ = extra::pickup(host, player, level, player.uuid(), 8.0, &blocked, clock,
                lanes_stock.logs,&lanes_stock.mineral,&lanes_stock.blocks);
        }
        if controls.mlg {
            extra::mlg(host, player, level, &mut work, clock);
        }
        if controls.eye && clock % 20 == 11 {
            let _ = extra::fill_eyes(host, player, level, clock / 20);
        }
        if controls.nether_auto && clock % 20 == 13 {
            speed_note = speedrun::tick(
                host,
                player,
                level,
                &mut work,
                clock,
                controls.portal,
            );
        }
        // 主世界的地狱门准备（地狱回程门由 speedrun 用独立记忆槽处理）。
        if !in_nether && controls.portal && clock % 20 == 19 {
            let _ = extra::portal_prep(host, player, level, &mut work.portal, clock / 20);
        }

        if controls.junk && clock % 60 == 21 {
            let _ = extra::trim_cobble(host, player, 128);
        }
        if controls.eat && clock % 20 == 5 {
            let _ = extra::eat(host, player);
        }
        let mut shown: [(Option<String>, u32); MAX_CURSORS] = std::array::from_fn(|_| (None, 0));
        for (lane, slot) in shown.iter_mut().enumerate() {
            if let Some(stack) = work.lanes.get(lane).cloned().flatten() {
                *slot = (Some(stack.item().id(host)), stack.count());
            }
        }
        let mut state = self.state.lock().unwrap();
        if let Some(note) = speed_note {
            state.scout_note = Some((note, clock));
        }
        state.targets = targets;
        state.hunts = hunts;
        state.work = work.clone();
        if previous_level != Some(level) { state.visuals.clear(); }
        state.level = Some(level);
        state.mined = state.mined.saturating_add(mined);
        state.kills = state.kills.saturating_add(kills);
        state.slot_shown = shown;
    }

    fn item_toss(
        &self,
        host: &mut dyn ServerHost,
        event: &mut ItemTossEvent,
    ) -> Flow {
        let Some(item_uuid) = event.item.entity().uuid(host) else {
            return Flow::Continue;
        };
        let mut state = self.state.lock().unwrap();
        let now = state.clock;
        state.blocked_pickups.retain(|blocked| blocked.until > now);
        if !state.blocked_pickups.iter().any(|blocked| {
            blocked.item == item_uuid && blocked.player == event.player
        }) {
            state.blocked_pickups.push(BlockedPickup {
                item: item_uuid,
                player: event.player,
                until: now.saturating_add(36000),
            });
        }
        Flow::Continue
    }

    /// 身上有盾牌时，来自生物/弹射物的攻击一律按格挡结算（盾牌掉耐久），
    /// 不需要玩家真的按住右键——指针替你举盾。
    fn living_shield_block(
        &self,
        _level: &mut dyn LevelRandomHost,
        event: &mut LivingShieldBlockEvent<'_>,
    ) {
        if !SHIELD_READY.load(std::sync::atomic::Ordering::Relaxed)
            || !self.state.lock().unwrap().work_enabled {
            return;
        }
        if event.kind != "minecraft:player" || event.damage <= 0.0 {
            return;
        }
        let src = event.source;
        // 只挡有攻击者的伤害（近战/箭矢），不篡改跌落、溺水等环境伤害。
        if src.causing == 0 && src.direct == 0 {
            return;
        }
        event.block.blocked = true;
        event.block.blocked_damage = event.damage;
    }

    fn screen_render_post(&self, host: &dyn ClientHost, event: &mut ScreenRenderPostEvent<'_>) {
        if host.mod_screen() == Some(MOD_ID) {
            let size = event.draw.size();
            let panel = menu_panel(size, self.state.lock().unwrap().panel_pos);
            draw_vanilla_panel(event.draw, panel);
            let mouse = event.screen.mouse;
            let hits = {
                let mut state = self.state.lock().unwrap();
                state.panel = panel;
                let tab = state.tab;
                let (allow, deny) = (state.allow_list.clone(), state.deny_list.clone());
                draw_menu(host, event.draw, panel, tab, mouse, &allow, &deny)
            };
            self.state.lock().unwrap().hits = hits;
            return;
        }
        {
            let size = event.draw.size();
            let panel = menu_panel(size, self.state.lock().unwrap().panel_pos);
            let open = {
                let mut state = self.state.lock().unwrap();
                state.ui_size = size;
                state.panel = panel;
                state.panel_open
            };
            if open {
                draw_vanilla_panel(event.draw, panel);
                let mouse = event.screen.mouse;
                let hits = {
                    let state = self.state.lock().unwrap();
                    let tab = state.tab;
                    let (allow, deny) = (state.allow_list.clone(), state.deny_list.clone());
                    draw_menu(host, event.draw, panel, tab, mouse, &allow, &deny)
                };
                self.state.lock().unwrap().hits = hits;
            }
        }
    }

    fn touch_input(&self,host:&mut dyn ClientHost,event:&mut TouchInputEvent)->Flow {
        let playing=host.playing();
        let mut state=self.state.lock().unwrap();
        let point=[event.point[0]*state.ui_size[0],event.point[1]*state.ui_size[1]];
        let inside=playing&&point_in_rect(state.menu_button,point);
        if event.phase==0 && inside && state.menu_touch.is_none() {
            state.menu_touch=Some(event.id);
        } else if state.menu_touch==Some(event.id) {
            if event.phase==2||event.phase==3 {state.menu_touch=None;}
            if event.phase==2&&inside {
                // 0.11.40：右上角这颗按钮只负责打开参数面板（真正的 mod 屏幕，
                // 里面基础/合成/挖掘/设置四页，数量、尺寸、工作开关、名单都在里面）。
                state.pending_open=true;
                state.panel_open=false;
                state.drag=None;
            }
        } else {return Flow::Continue;}
        event.cancelled=true;
        Flow::Cancel
    }

    fn screen_mouse_dragged_pre(
        &self,
        _host: &dyn ClientHost,
        event: &mut ScreenMouseDraggedPreEvent<'_>,
    ) -> Flow {
        let mut state = self.state.lock().unwrap();
        if state.drag.is_none() {
            return Flow::Continue;
        }
        if state.drag.is_some() {
            let size = state.ui_size;
            if let Some(pos) = state.panel_pos.as_mut() {
                pos[0] = (pos[0] + event.delta[0]).clamp(0.0, (size[0] - 380.0).max(0.0));
                pos[1] = (pos[1] + event.delta[1]).clamp(0.0, (size[1] - 246.0).max(0.0));
            }
        }
        drop(state);
        event.cancelled = true;
        Flow::Cancel
    }

    fn screen_mouse_button_released_pre(
        &self,
        _host: &dyn ClientHost,
        _event: &mut ScreenMouseButtonReleasedPreEvent<'_>,
    ) -> Flow {
        self.state.lock().unwrap().drag = None;
        Flow::Continue
    }

    fn mouse_button_pre(&self,host:&mut dyn ClientHost,event:&mut MouseButtonPreEvent)->Flow {
        if event.button!=0 {return Flow::Continue;}
        let cursor=host.cursor();
        let playing=host.playing();
        let mut state=self.state.lock().unwrap();
        let inside=playing&&point_in_rect(state.menu_button,cursor);
        if event.pressed&&inside {
            state.menu_mouse=true;
        } else if !event.pressed&&state.menu_mouse {
            state.menu_mouse=false;
            if inside {
                state.pending_open=true;
                state.panel_open=false;
                state.drag=None;
            }
        } else {return Flow::Continue;}
        event.cancelled=true;
        Flow::Cancel
    }

    fn screen_mouse_button_pressed_pre(
        &self,
        host: &dyn ClientHost,
        event: &mut ScreenMouseButtonPressedPreEvent<'_>,
    ) -> Flow {
        if host.mod_screen() == Some(MOD_ID) {
            let mouse = event.screen.mouse;
            let mut state = self.state.lock().unwrap();
            let panel = state.panel;
            // 面板底边 18px 拖动条，可把面板拖到任意位置。
            if mouse[0] >= panel[0]
                && mouse[0] <= panel[0] + panel[2]
                && mouse[1] >= panel[1] + panel[3] - 18.0
                && mouse[1] <= panel[1] + panel[3]
            {
                state.drag = Some([mouse[0], mouse[1], panel[0], panel[1]]);
                state.panel_pos = Some([panel[0], panel[1]]);
                event.cancelled = true;
                return Flow::Cancel;
            }
            if let Some(action) = hit_action(&state.hits, mouse) {
                play_click(host);
                run_action(host, &mut state, action);
            }
            event.cancelled = true;
            return Flow::Cancel;
        }
        let (open, panel) = {
            let state = self.state.lock().unwrap();
            (state.panel_open, state.panel)
        };
        if open {
            let mouse = event.screen.mouse;
            // 面板底边 18px 是拖动条。
            if mouse[0] >= panel[0]
                && mouse[0] <= panel[0] + panel[2]
                && mouse[1] >= panel[1] + panel[3] - 18.0
                && mouse[1] <= panel[1] + panel[3]
            {
                let mut state = self.state.lock().unwrap();
                let mouse = event.screen.mouse;
                state.drag = Some([mouse[0], mouse[1], panel[0], panel[1]]);
                state.panel_pos = Some([panel[0], panel[1]]);
                event.cancelled = true;
                return Flow::Cancel;
            }
            let mouse = event.screen.mouse;
            let (panel, hit) = {
                let state = self.state.lock().unwrap();
                (state.panel, hit_action(&state.hits, mouse))
            };
            let inside = mouse[0] >= panel[0]
                && mouse[0] <= panel[0] + panel[2]
                && mouse[1] >= panel[1]
                && mouse[1] <= panel[1] + panel[3];
            if let Some(action) = hit {
                play_click(host);
                let mut state = self.state.lock().unwrap();
                run_action(host, &mut state, action);
                event.cancelled = true;
                return Flow::Cancel;
            }
            if inside {
                event.cancelled = true;
                return Flow::Cancel;
            }
            return Flow::Continue;
        }
        let _ = host;
        Flow::Continue
    }

    fn render_level_stage(&self, host: &dyn ClientHost, event: &mut RenderLevelStageEvent) {
        if event.stage != RenderLevelStage::AfterLevel || !host.playing() {
            return;
        }
        let (appearance, frames, frame_count, pointer) = {
            let state = self.state.lock().unwrap();
            let mut frames: [CursorFrame; MAX_CURSORS] = std::array::from_fn(|_| CursorFrame {
                points: [[0.0; 3]; TRAIL_LENGTH],
                len: 0,
                target: false,
                job: Job::Idle,
            });
            let frame_count = state.visuals.len().min(MAX_CURSORS);
            for (frame, cursor) in frames.iter_mut().zip(state.visuals.iter()) {
                frame.len = cursor.trail.len().min(TRAIL_LENGTH);
                for (index, point) in cursor.trail.iter().take(frame.len).enumerate() {
                    frame.points[index] = *point;
                }
                frame.target = cursor.target;
                frame.job = cursor.job;
            }
            (
                state.appearance,
                frames,
                frame_count,
                if state.pointer > 0.0 {
                    state.pointer
                } else {
                    POINTER_SCALE
                },
            )
        };
        if appearance == 0 {
            return;
        }
        let Some(camera) = host.camera() else { return };
        // 第三人称相机在玩家身后/身前，指针容易被玩家模型或近景深度挡住；
        // 此时关闭地形深度遮挡，保证分配到的指针仍然可见。服务端挖掘不依赖相机。
        let pointer_depth = if host.camera_type().is_first_person() {
            WorldDepth::Tested
        } else {
            WorldDepth::ThroughWalls
        };
        let yaw = f64::from(camera.yaw).to_radians();
        let pitch = f64::from(camera.pitch).to_radians();
        let right = [yaw.cos(), 0.0, yaw.sin()];
        let up = [
            (-yaw.sin()) * pitch.sin(),
            pitch.cos(),
            yaw.cos() * pitch.sin(),
        ];
        let fraction = f64::from(event.view.partial_tick.clamp(0.0, 1.0));
        let scale = f64::from(appearance) / 10.0;
        let camera_at = camera.position;
        let mut lines = Vec::new();
        let mut quads = Vec::new();
        let outline = [
            [-0.45, 0.78],
            [-0.53, -0.58],
            [-0.14, -0.32],
            [0.08, -0.73],
            [0.33, -0.59],
            [0.11, -0.18],
            [0.59, -0.13],
        ];
        for lane in 0..frame_count {
            let cursor = &frames[lane];
            let history = &cursor.points[..cursor.len];
            if history.is_empty() {
                continue;
            }
            let mut last = history[cursor.len - 1];
            if cursor.len >= 2 {
                let previous = history[cursor.len - 2];
                last = std::array::from_fn(|i| {
                    previous[i] + (last[i] - previous[i]) * fraction
                });
            }
            let at = last;
            let mut previous_point: Option<[f64; 3]> = None;
            for index in 0..cursor.len {
                let point = if index + 1 == cursor.len {
                    last
                } else {
                    history[index]
                };
                if let Some(start) = previous_point {
                    let t = index as f64 / cursor.len as f64;
                    if distance_sq(start, point) > 0.00001 {
                        let alpha = (210.0 * t.powi(2) * scale) as u32;
                        lines.push(WorldLine::new(
                            start,
                            point,
                            (alpha << 24) | 0xffffff,
                            0.55 + 1.5 * t as f32,
                            pointer_depth,
                        ));
                    }
                }
                previous_point = Some(point);
            }
            let t = event.view.game_time as f64 + fraction;
            let roll = 0.22 * (t * 0.11 + lane as f64 * 1.7).sin();
            let p = outline.map(|[x, y]| {
                std::array::from_fn(|i| {
                    at[i]
                        + pointer
                            * scale
                            * POINTER_RENDER_SCALE
                            * (right[i] * (x * roll.cos() - y * roll.sin())
                                + up[i] * (x * roll.sin() + y * roll.cos()))
                })
            });
            let near = distance_sq(at, camera_at).sqrt() < 2.2;
            let mut crowd = 0u32;
            for other_lane in 0..frame_count {
                if other_lane == lane {
                    continue;
                }
                let other = &frames[other_lane];
                if other.len > 0 {
                    let point = other.points[other.len - 1];
                    if distance_sq(point, at) < 0.35 {
                        crowd += 1;
                    }
                }
            }
            let alpha = if near {
                90
            } else {
                (215u32).saturating_sub(crowd * 55).max(90)
            };
            let tint = (alpha << 24) | (cursor.job.color() & 0x00ff_ffff);
            let edge = if cursor.target { 0xff9eeaff } else { 0xff162639 };
            for face in [
                [p[0], p[1], p[2], p[6]],
                [p[2], p[3], p[4], p[5]],
                [p[0], p[2], p[5], p[6]],
            ] {
                quads.push(WorldQuad::new(face, tint, WorldDepth::Tested));
            }
            for i in 0..p.len() {
                lines.push(WorldLine::new(
                    p[i],
                    p[(i + 1) % p.len()],
                    edge,
                    1.75,
                    pointer_depth,
                ));
            }
        }
        let _ = event.draw.quads(&quads);
        let _ = event.draw.lines(&lines);
    }

    fn gui_render_post(&self, host: &dyn ClientHost, event: &mut GuiRenderPostEvent) {
        if event.gui_hidden || !host.playing() {
            self.state.lock().unwrap().menu_button=None;
            return;
        }
        let size=event.batch.size();
        let rect=menu_button_rect(size);
        let (open,working)={
            let mut state=self.state.lock().unwrap();
            state.panel=menu_panel(size,state.panel_pos);
            state.ui_size=size;
            state.menu_button=rect;
            (state.panel_open,state.work_enabled)
        };
        // 0.11.40：右上角只留一枚「参数」按钮（原版 widget_button），点它开关参数面板；
        // 指针工作、数量、尺寸、挖掘名单全部收进面板里，HUD 上不再单独占一个工作按钮。
        if let Some(rect)=rect {
            let _=event.batch.widget_button(rect,&Text::literal("参数"),true,open);
        }
        if !working {return;}
        // 指针头顶挂一枚小工具图标 + 耐久数字（不画任何自绘条）。
        if let Some(camera) = host.camera() {
            let (positions, tools) = {
                let state = self.state.lock().unwrap();
                let mut positions = [None; MAX_CURSORS];
                for (index, visual) in state.visuals.iter().take(MAX_CURSORS).enumerate() {
                    positions[index] = visual.trail.back().copied();
                }
                (positions, state.work.tools.clone())
            };
            for lane in 0..MAX_CURSORS {
                let Some(stack) = tools.get(lane).and_then(|slot| slot.clone()) else {
                    continue;
                };
                let Some(pos) = positions[lane] else {
                    continue;
                };
                if distance_sq(pos, camera.position) > TOOL_ICON_RANGE_SQ {
                    continue;
                }
                let at = [pos[0], pos[1] + 0.42, pos[2]];
                let Some([x, y]) = project_to_screen(&camera, size, at) else {
                    continue;
                };
                let _ = event.batch.item_stack(&stack, [x - 8.0, y - 18.0], 16.0);
                let name = stack.item().id(host);
                let max = tool_max(&name);
                let text = format!("{}/{}", max.saturating_sub(stack.damage()), max);
                let _ = event.batch.text(&text, [x - 12.0, y + 1.0], 0xffd7e7ff, true);
            }
        }
    }
}
