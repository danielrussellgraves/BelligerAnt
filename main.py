import array
import heapq
import json
import math
import os
import random
import sys

import pygame

# ===========================================================================
# BelligerAnt -- main.py
# A real-time strategy game. Build an ant colony, gather food, fight enemies.
# Recruit foragers to collect food and guards to fight. Ants advance into
# specialised roles via two advancement trees (forager line / guard line).
# (see ADVANCEMENT TREE below for the full tree).
# You win by holding TERRITORY_WIN_FRAC of the map for TERRITORY_HOLD_FRAMES.
# You lose when your last anthill is destroyed or all of your ants are dead.
#
# File layout: configuration -> sound and music -> terrain and highways ->
# food, leaves and aphid farms -> creatures -> rallies, records and events ->
# ants -> anthills, queens and enemy ants -> pheromone and toolbar drawing ->
# game state and reset_game() -> settings -> beginner tips -> main loop.
# Units: distances are pixels, times are frames (60 per second) unless noted.
# ===========================================================================
# ===========================================================================
# CONFIGURATION
# ===========================================================================
GAME_VERSION      = "2.0.1"              # shown on the launch screen and in the crash log;
GAME_VERSION_DATE = "22 December 2026"   # update README.txt / the About text to match

SCREEN_WIDTH, SCREEN_HEIGHT = 1420, 890
PLAY_H = SCREEN_HEIGHT - 150

# Logical map dimensions — larger than the viewport.
# The camera pans over the map; MAP_SCALE controls how much larger it is.
MAP_SCALE = 2
MAP_W     = SCREEN_WIDTH * MAP_SCALE   # 2840 px
MAP_H     = PLAY_H       * MAP_SCALE   # 1480 px

# Camera position (top-left of the visible viewport in map coordinates).
# Updated each frame by edge scrolling and clamped to map bounds.
cam_x = 0.0
cam_y = 0.0
CAM_SPEED    = 5    # pixels per frame when scrolling at the screen edge
CAM_KEY_SPEED = CAM_SPEED * 2.4 * 1.10   # pixels per frame with the arrow keys (13.2; 12 +10%)
CAM_MARGIN   = 40   # pixels from screen edge that triggers scroll
_mm_dragging = False  # True while the player is dragging the minimap viewport
edge_scroll_enabled    = False  # toggle for mouse-edge-of-screen camera scrolling (off by default)
enemy_anthill_enabled  = True   # on by default
SHOW_HOME_ENEMY_ANTHILL_TOGGLE = False   # True brings back the Enemy Anthill On/Off button on the home screen
_enemy_anthill_next_threshold = 4.0  # next difficulty_mult to spawn an anthill at
ENEMY_ANTHILL_STEP_LOW  = round(1.15 / 1.05 / 1.10 / 1.07 / 1.05 / 1.05, 4)    # threat levels between enemy anthills below threat 10 (~0.844)
ENEMY_ANTHILL_STEP_HIGH = round(0.575 / 1.05 / 1.10 / 1.07 / 1.05 / 1.05, 4)   # ... and at/above threat 10 (~0.422)
FIRST_ENEMY_ANTHILL_DELAY = int(50 * 60 * 1.15)   # extra frames (57.5 s) the FIRST enemy anthill waits after its threshold
THREAT_WARN_FRAMES = 10 * 60   # warn this long before a new enemy anthill or lizard arrives
LATER_ENEMY_ANTHILL_DELAY = int(50 * 60 * 1.15 / 1.05 / 1.10 / 1.07 / 1.05 / 1.05)   # extra frames (~42.2 s) each LATER enemy anthill waits after its threshold
_first_eh_delay = FIRST_ENEMY_ANTHILL_DELAY   # countdown for the next enemy anthill (name kept for history)
# --- Rallies: up to MAX_RALLIES at once. Each is a Rally (see below); guard-type
# ants that follow one hold a reference to it in ant._rally.
MAX_RALLIES            = 3
rallies                = []     # active Rally objects, oldest first
DEFEND_SAFE_FRAMES     = 10 * 60  # a defence ends once its anthill has been safe this long
DEFEND_DANGER_RADIUS   = 250    # enemies this close to a defended anthill count as danger
DEFEND_RECRUIT_RADIUS  = 700    # guard-type ants this close to a defended home anthill join its defence
DEFEND_RING_RADIUS     = 60     # defenders patrol a ring this far from the anthill
HILL_CLICK_RADIUS      = 30     # click this close to your own anthill to name it (double-click) or defend it
ATTACKED_CLICK_RADIUS  = 45     # ...and this close to defend one that is under attack (single click)
NAME_DOUBLE_CLICK_MS   = 450    # longest gap between the two clicks of a double-click
HUNT_CLICK_RADIUS      = 30 * 1.35   # click this close to a creature to hunt it (40.5 px; 30 +35%)
SIEGE_CLICK_RADIUS     = 70     # click this close to an enemy anthill to siege it
ANTHILL_MIN_SPACING    = 170    # no two anthills (yours, enemy or defeated) closer than this, centre to centre
SIEGE_REACH_BONUS      = 35     # extra reach sieging ants get against the anthill
SIEGE_SELF_DEFENSE_R   = 45     # sieging ants only break off for enemies this close
DEFEND_RADIUS          = 450    # combat ants this close to a home anthill under attack go defend it
SWARM_RADIUS           = 400    # a guard fighting an enemy ant calls free guards this close to join in
SWARM_FOLLOW_MAX       = 600    # called guards give up if the enemy gets this far away
SWARM_CALL_INTERVAL    = 30     # frames between calls for the same enemy ant
SWARM_CALL_FRAMES      = 300    # how long a called guard stays committed (refreshed by new calls)
RETURN_NO_FLEE_DIST    = 150    # ants carrying food home stop fleeing enemies within this distance of an anthill
SIEGE_RECRUIT_RADIUS   = 1000   # during a siege, guard-type ants this close to the sieged anthill join it
SIEGE_RECRUIT_INTERVAL = 120    # frames between siege recruitment sweeps (2s)
RALLY_RECRUIT_RADIUS   = 400   # plain rallies and hunts keep recruiting free guards within this range
RALLY_RECRUIT_INTERVAL = 180   # ...every 3 s (sieges use a wider radius)
FORAGE_RECRUIT_INTERVAL = 270   # forage markers recruit every 4.5 s
DEFEND_ALERT_FRAMES    = 240    # how long (frames) an anthill stays 'under attack' after a hit
build_mode_rally       = False  # True while waiting for player to click a rally location
build_mode_queen       = False  # True while waiting for player to click a defeated anthill for a queen
QUEEN_TARGET_CLICK_R   = 70     # click this close to a defeated anthill to send the queen there
_food_hotspot          = None   # (col,row) of the richest 1/16th of the map; shown on minimap until first anthill
auto_buy_forager       = False  # shift+click Forager: keep buying foragers as food allows
auto_buy_guard         = False  # shift+click Guard: keep buying guards as food allows
AUTO_BUY_INTERVAL      = 180    # frames between auto-buy batches (3s; same batch size as a click)
_auto_buy_timer        = 0
_auto_buy_sound_timer  = 0
rally_cooldown         = 0      # frames until the next rally charge comes back
RALLY_MAX_CHARGES      = 3      # rally charges stack up to this many while unused
rally_charges          = RALLY_MAX_CHARGES   # placements available right now
RALLY_COOLDOWN         = 30 * 60   # 30 s to refill one rally charge (20 s +50%)
RALLY_DURATION         = 30 * 60   # plain rallies last 30 s (hunts last until the target dies)
FORAGE_COOLDOWN        = 15 * 60  # 15-second cooldown between forage uses
forage_point           = None     # (wx, wy) — forage destination; ants travel here then forget it
forage_used_once       = False    # True after the player has used forage at least once
forage_cooldown        = 0        # frames remaining on forage cooldown
FORAGE_DURATION        = RALLY_DURATION   # forage signal lasts as long as a plain rally (30 s)
forage_timer           = 0        # frames left on the active forage signal
build_mode_forage      = False    # True while waiting for player to click forage location
_confirm_reset         = False    # True while the "are you sure?" modal is showing
colony_names           = {}       # dict: id(anthill) -> name string
colony_naming_mode     = False    # True while player is typing a colony name
_naming_anthill        = None     # the Anthill object being named
_hill_click            = (None, -99999)   # (anthill, ms) of the last plain click on an anthill
_order_click_ms        = -99999   # when a map click last gave an order (rally, leaf, ...)
queen_ants             = []       # QueenAnt instances currently walking to a new anthill
defeated_anthills_available = 0   # number of defeated enemy anthills awaiting a queen
UNDERTAKER_DROP_RADIUS   = 150  # undertakers drop bodies this far from the anthill
UNDERTAKER_MIN_CARRY     = 120  # min pixels an undertaker must carry before dropping

# --- Game timer thresholds (in game_timer units at difficulty_speed=1.0) ---
DIFF_MULT_DIVISOR        = 3783  # controls threat escalation speed (lower = faster)
THREAT_PACE              = 1 / 1.15  # game_timer advance per frame (x difficulty); 1/1.15 = all threat 15% slower
BEGINNER_GRACE_FRAMES    = 10800  # 3-minute grace period for Beginner mode (was 2 min)
GRACE_FRAMES             = 2700   # 45-second grace period before threats (was 30 s; Hard/Extreme get 75%)
BEGINNER_BEETLE_DELAY    = 900   # game_timer before the first beetle/caterpillar in Beginner
BEGINNER_CAP_THRESHOLD   = 3960  # game_timer before enemy caps lift in Beginner
BIRD_SPAWN_THRESHOLD     = 16000 # game_timer before birds can visit
BIRD_HELPFUL_THRESHOLD   = 12000 # game_timer before bird_helpful tip fires
ANTHILL_MIN_SPAWN_DIST   = 1200  # min px distance between enemy anthill and player anthill
QUEEN_COST               = 2000  # food cost to send a queen to a defeated anthill
QUEEN_SPEED              = 1.0   # queen walks slowly — she is precious
QUEEN_MAX_HEALTH         = 100.0  # same as forager — queen is vulnerable while walking
# --- Ant highways: worn paths linking the player's anthills (food carriers, rallied
# ants, foragers answering a Forage call and queens all use them) ---
ROADS_ENABLED     = True   # set False to turn the highway mechanic off (dev command "road" toggles it)
ROAD_SPEED_MULT   = 2.8    # player ants move this much faster while on a highway (3.5 -20%)
ROAD_HALF_WIDTH   = 20     # px from the centre line that counts as "on" the road (speed bonus)
ROAD_DRAW_HALF_WIDTH = 12  # visual half-width of the painted road (narrower than the effect)
ROAD_ATTRACT_DIST = 70     # ants heading the same way within this distance steer onto the road
ROAD_MIN_TRIP     = 110    # only ants with a target at least this far away use roads
TERRITORY_WIN_FRAC   = 0.35       # share of the map your territory must cover (see _update_territory) ...
TERRITORY_HOLD_FRAMES = 60 * 60    # ... continuously for this long (60 s of game time) to win
ROAD_ROUTE_GAIN   = 0.85   # ants detour via a road only if it's at least 15% quicker
ROAD_REPLAN_FRAMES = 45    # frames between an ant's checks of its road route
PLAYER_ANTHILL_MAX_HEALTH = 219.88  # HP of each player anthill (226.68 -3%); see ENEMY_ANT_HILL_DAMAGE
MIN_ANTLION_INTERVAL     = 12000 # minimum frames between antlion spawns
MIN_LIZARD_INTERVAL      = 16000 # minimum frames between lizard spawns
# How quickly wandering guard-class ants swing toward a new heading each frame
# (1.0 = instant). Lower = smoother turning; the largest ants turn the slowest.
COMBAT_TURN_SMOOTH = {"guard": 0.45, "poison_ant": 0.45, "fire_ant": 0.4, "soldier": 0.35,
                      "major_soldier": 0.25, "super_major": 0.18}
ANT_SPEED = 1.5         # base movement speed for all ants (pixels/frame)

# --- Health & death ---
# DEATH_CHANCE: random per-frame chance an ant takes stochastic damage
# STOCHASTIC_DAMAGE: HP lost when the random roll triggers
# TOXIC_RADIUS/TOXIC_DAMAGE: dead ant bodies emit a toxic aura after DEATH_GRACE frames
ANT_MAX_HEALTH    = 100.0
DEATH_CHANCE      = 0.00525  # ~0.5% per frame x 2.5 HP = about 0.8 HP lost per second on average
STOCHASTIC_DAMAGE = 2.5      # HP lost per triggered death chance roll
TOXIC_RADIUS      = 35
TOXIC_DAMAGE      = 0.40  # HP/frame dealt to living ants inside a corpse's aura
TOXIC_HILL_SAFE_R = 40    # corpses this close to any anthill (player or enemy) are harmless
_TOXIC_AVOID_RADIUS_SQ = (TOXIC_RADIUS * 2.5) ** 2  # precomputed avoidance zone
NEST_EXIT_DIST    = 170   # ants hemmed in at the nest by corpses walk out to this distance (_nest_exit)
DEATH_GRACE       = 240   # frames after death before body emits toxic aura (~4 seconds)

# --- Pheromone grid ---
# Play area divided into GRID_SIZE px cells. Each stores 0-MAX_PHEROMONE.
# Ants deposit pheromone as they move; returning ants deposit 10x stronger.
# Grid evaporates each frame by sqrt(evap_rate).
# Slider range: 0.970 (fast) to ~0.9997 (slow), logarithmic in trail half-life. Default 0.997 sits near the middle.
GRID_SIZE = 10
COLS = MAP_W // GRID_SIZE
ROWS = MAP_H // GRID_SIZE
MAX_PHEROMONE = 100.0
PHEROMONE_FOLLOW_OUTWARD = True   # searching ants only follow trail cells leading away from home
                                  # (trails are laid by food carriers, so outward = toward food)

MAX_FOOD_COUNT = 296    # max simultaneous food items on the map
FOOD_CLUSTER_SHARE = 0.7905  # share of food placed in clusters (rest is scattered):
                             # 296 x 0.7905 = 234 clustered over 13 clusters (~18 each),
                             # 62 scattered
FOOD_CLUSTER_COUNT   = 13   # food source clusters per map
# Fair starts: the map is split into 8 regions (4 columns x 2 rows). At the start of
# each game every region must hold between these fractions of the average share of
# food (MAX_FOOD_COUNT / 8), and every region gets at least one cluster (at most two).
FOOD_REGION_MIN_FRAC = 0.55
FOOD_REGION_MAX_FRAC = 1.60

# --- Spawn costs (food deducted when player creates an ant) ---
FORAGER_COST        = 4
GUARD_COST        = 6

# ===========================================================================
# ADVANCEMENT TREE -- evolution tiers
#
# Guard line:    Guard -> Fire Ant -> Soldier -> Major Soldier -> Super Major
#                     |-> Undertaker -> Gravekeeper -> Necrophorist
#                     |-> Poison Ant
# Forager line:  Forager -> Scout -> Carrier -> Porter -> Hauler
#                               |-> Scavenger -> Harvester
#                               |-> Leaf-Cutter -> Aphid Farmer
#
# Combat roles advance after enough kills; forager roles after food deliveries.
# ===========================================================================

# --- Level 2 ---
# GUARD_ADVANCE_KILLS: kills a Guard needs before it can advance
GUARD_ADVANCE_KILLS   = 1
ADVANCE_COST_GUARD = 14  # -2% (was 15)
FIRE_ANT_MAX_HEALTH    = 200.0
FIRE_ANT_DAMAGE_BEETLE = 54.3375

ADVANCE_COST_UNDERTAKER = 14  # -2% (was 15)
UNDERTAKER_MAX_HEALTH  = 180.0
UNDERTAKER_SPEED       = 2.03

FORAGER_ADVANCE_FOOD      = 2   # food deliveries before a Forager can advance to Scout
ADVANCE_COST_SCOUT = 11  # -2% (was 12)
SCOUT_MAX_HEALTH = 150.0
SCOUT_SPEED      = 2.2
SCOUT_CARRY      = 2

# --- Level 3 ---
FIRE_ANT_ADVANCE_KILLS  = 1
ADVANCE_COST_SOLDIER = 24  # -2% (was 25)
SOLDIER_MAX_HEALTH       = 1000.0
SOLDIER_DAMAGE           = 150.94

SCOUT_ADVANCE_FOOD      = 4    # food deliveries before a Scout can advance
ADVANCE_COST_CARRIER = 18  # -2% (was 19)
CARRIER_MAX_HEALTH       = 250.0
CARRIER_SPEED            = 2.4
CARRIER_CARRY            = 5

ADVANCE_COST_SCAVENGER = 18  # -2% (was 19)
SCAVENGER_MAX_HEALTH   = 200.0
SCAVENGER_SPEED        = 2.4

ADVANCE_COST_POISON_ANT = 14  # -2% (was 15)
POISON_ANT_MAX_HEALTH       = ANT_MAX_HEALTH   # same health as a Guard
POISON_ANT_DEATH_BURST      = 1968.75          # 1575 +25%
POISON_ANT_DEATH_BURST_RANGE = 88              # pixel radius of the Poison Ant death burst (80 +10%)
POISON_ANT_ATTACK_COOLDOWN  = 30               # frames between Poison Ant attacks (twice as often as other fighters' 60)

UNDERTAKER_ADVANCE_FOOD  = 3
ADVANCE_COST_GRAVEKEEPER = 24  # -2% (was 25)
GRAVEKEEPER_MAX_HEALTH  = 300.0
GRAVEKEEPER_SPEED       = 2.26

# --- Level 4 ---
SOLDIER_ADVANCE_KILLS      = 1
ADVANCE_COST_MAJOR_SOLDIER = 35  # -2% (was 36)
MAJOR_SOLDIER_MAX_HEALTH  = 2000.0
MAJOR_SOLDIER_DAMAGE      = 301.875

CARRIER_ADVANCE_FOOD       = 6
ADVANCE_COST_PORTER = 35  # -2% (was 36)
PORTER_MAX_HEALTH         = 400.0
PORTER_SPEED              = 2.8
PORTER_CARRY              = 8   # food units carried per trip

SCAVENGER_ADVANCE_FOOD   = 4   # deliveries before a Scavenger can advance to Harvester
ADVANCE_COST_HARVESTER = 35  # -2% (was 36)
HARVESTER_MAX_HEALTH    = 350.0
HARVESTER_SPEED         = 2.8

GRAVEKEEPER_ADVANCE_FOOD = 5
ADVANCE_COST_NECROPHORIST = 35  # -2% (was 36)
NECROPHORIST_MAX_HEALTH  = 500.0
NECROPHORIST_SPEED       = 2.49

# --- Level 5 ---
MAJOR_SOLDIER_ADVANCE_KILLS = 1
ADVANCE_COST_SUPER_MAJOR = 73  # -2% (was 74)
SUPER_MAJOR_MAX_HEALTH    = 3000.0  # HP of Super Major
SUPER_MAJOR_DAMAGE        = 525.0

PORTER_ADVANCE_FOOD         = 8
ADVANCE_COST_HAULER = 73  # -2% (was 74)
HAULER_MAX_HEALTH         = 600.0
HAULER_SPEED              = 3.2
HAULER_CARRY              = 12  # food units carried per trip

# Health regeneration per frame for combat ants when their attack timer is idle
HEALTH_REGEN_RATE       = 0.105
FIRE_ANT_REGEN_RATE     = 0.105
SUPER_MAJOR_REGEN_RATE  = 0.084  # HP/frame regen for Super Major (lower than other combat ants)


# ===========================================================================
# ENEMY ANT COLONY CONSTANTS
# When and how often enemy anthills appear is set near the top of the file
# (FIRST_/LATER_ENEMY_ANTHILL_DELAY and ENEMY_ANTHILL_STEP_LOW/HIGH).
# ---------------------------------------------------------------------------
ENEMY_ANT_MAX_HEALTH    = 607.8  # HP of each enemy ant (633.13 -4%)
ENEMY_ANT_SPEED         = 1.6    # slightly faster than base player ants
ENEMY_ANT_DAMAGE        = 87.328  # damage per hit to player ants and enemies (84.784 +3%)
ENEMY_ANT_ATTACK_RANGE  = 14     # pixel radius for melee contact
ENEMY_ANT_ATTACK_COOL   = 50     # frames between attacks
ENEMY_ANT_REGEN_RATE    = 0.08   # HP regenerated per frame when not attacking
ENEMY_ANT_HUNT_RANGE    = 350    # px radius enemy ants use to detect and hunt player entities
ENEMY_ANT_HILL_DAMAGE   = 3.152  # damage per hit to player anthill (3.060 +3%)

ENEMY_ANTHILL_MAX_HEALTH   = 87051.4  # HP of each enemy anthill (85344.5 +2%)
ENEMY_ANTHILL_SURGE_ENABLED = False  # True = enemy anthills spawn faster while under attack
ENEMY_ANTHILL_SURGE_MULT   = 4.8    # spawn-rate multiplier while under attack (when enabled)
ENEMY_ANTHILL_SPAWN_INTERVAL = 258   # frames between normal enemy ant spawns (263 / 1.02: 2% more often)
ENEMY_ANTHILL_MAX_ANTS      = 8      # max live enemy ants per colony at once (when cap enabled)
ENEMY_ANT_CAP_DEFAULT       = False  # set True to re-enable the per-difficulty enemy ant cap
enemy_ant_cap_enabled       = ENEMY_ANT_CAP_DEFAULT  # runtime state; dev command "horde" toggles it
ENEMY_ANTHILL_INITIAL_ANTS  = 3      # ants spawned immediately on placement
# ===========================================================================
# ENEMY SETTINGS
# ===========================================================================
# Beetle: most common early enemy. Hunts ants. Scales with difficulty.
BEETLE_MAX_HEALTH      = 70.7  # base HP of a Beetle (scales with difficulty_mult) [net +10% from original]
BEETLE_BASE_SPEED      = 1.8
BEETLE_MAX_SPEED       = 3.0
BEETLE_ATTACK_RANGE    = 12
BEETLE_DAMAGE_TO_ANT   = 38.7  # [net +10% from original]
GUARD_DAMAGE_BEETLE  = 21.735
BEETLE_ATTACK_COOLDOWN = 60
BEETLE_SPAWN_INTERVAL  = 2000  # frames between beetle spawns at difficulty 1.0
MAX_BEETLES            = 14   # base max beetles; scales with difficulty up to hard cap [x2]
MAX_BEETLES_HARD_CAP   = 40   # absolute ceiling on beetles regardless of difficulty [x2]
BEETLE_WANDER_RANGE    = 100
BEETLE_ANT_HUNT_RANGE  = 100

# Caterpillar: eats food but does not attack ants directly.
CATERPILLAR_MAX_HEALTH     = 60.0
CATERPILLAR_SPEED          = 1.1
CATERPILLAR_SPAWN_INTERVAL = 2100  # frames between caterpillar spawns at difficulty 1.0
MAX_CATERPILLARS           = 5   # base max caterpillars; scales with difficulty up to hard cap
MAX_CATERPILLARS_HARD_CAP  = 12  # absolute ceiling on caterpillars regardless of difficulty

# Antlion: very late threat. Sits still in a pit and pulls in passing ants. The
# first one comes ANTLION_SPAWN_INTERVAL frames (~13 min) after threat 3.0.
ANTLIONS_ENABLED       = True    # False = no antlions
ANTLION_MAX_HEALTH     = 250.0
ANTLION_DAMAGE         = 40.0
ANTLION_PIT_RADIUS     = 40
ANTLION_SPAWN_INTERVAL = 48000  # frames; shortens with threat, down to MIN_ANTLION_INTERVAL
MAX_ANTLIONS           = 2

# Lizard: late-game boss. Appears from threat 5.0. Scales with difficulty.
LIZARD_MAX_HEALTH      = 1532.0   # base HP of a Lizard (scales with difficulty_mult)
LIZARD_SPEED           = 1.00  # base movement speed of a Lizard
LIZARD_DAMAGE          = 300.0
LIZARD_ATTACK_RANGE    = 50
LIZARD_ATTACK_COOLDOWN = 40  # frames between Lizard attacks
LIZARD_SPAWN_INTERVAL  = 700
MAX_LIZARDS            = 2

ENEMY_FOOD_VALUE       = 32   # base food value of a dead enemy; scales with size and type

# NOTE: Stream/water obstacles with stick bridges are implemented but currently
# disabled. Set STREAMS_ENABLED = True to re-enable them. The Stream class
# and all collision logic are preserved for future use.
# Re-enable with caution — not balanced for current gameplay.
STREAMS_ENABLED = False

# ---------------------------------------------------------------------------
# LEAF constants
# Leaves fall from above at random intervals and act as impassable obstacles.
# ---------------------------------------------------------------------------
LEAF_RADIUS          = 30    # collision/push radius in pixels
ADVANCE_COST_LEAF_CUTTER = 18  # -2% (was 19)
LEAF_CUTTER_MAX_HEALTH   = 175.0 # slightly more than scout (150)
LEAF_CUTTER_SPEED        = round(2.2 * 0.85, 4)  # 15% slower than scout (1.87)
LEAF_CUTTER_ADVANCE_FOOD  = 2     # leaf deliveries before a Leaf-Cutter can advance
ADVANCE_COST_APHID_FARMER = 35  # -2% (was 36)
APHID_FARMER_MAX_HEALTH  = 250.0 # level 3 unit — similar to carrier
APHID_FARMER_SPEED       = 2.4   # same as carrier
APHID_FARM_FOOD_COST     = 500   # food cost to place an aphid farm
APHID_FARM_LEAF_COST     = 4     # leaves required to place an Aphid Farm
APHID_FARM_RADIUS        = 35    # visual/interaction radius of the aphid farm
APHID_FARM_MIN_SPACING   = 2 * APHID_FARM_RADIUS + 10   # farm centres at least this far apart (no overlap)
APHID_FARM_SPAWN_INTERVAL= 171   # frames between aphid food items spawning (180 / 1.05: 5% more food)
APHID_FARM_WANDER_RADIUS = 80    # aphid farmers stay within this radius of the farm
LEAF_FALL_SPEED      = 1.2   # pixels per frame while falling
LEAF_SPAWN_INTERVAL  = 1200  # frames between leaf spawns (~20s at 60fps); there is no cap on leaves

# ---------------------------------------------------------------------------
# BIRD constants — a junco that visits occasionally to clear corpses
# ---------------------------------------------------------------------------
BIRD_SPAWN_INTERVAL  = 4050   # frames between bird visits (±600 random jitter)
BIRD_SPEED           = 2.8    # large bird, slightly slower
BIRD_FLEE_RADIUS     = 200    # large bird, wider flee radius
BIRD_EAT_RADIUS      = 45     # large eating radius

UI_COLOR           = (50,  50,  50)
BEETLE_COLOR       = (80,  30,  10)
BEETLE_SHELL_COLOR = (120, 60,  20)
BEETLE_LEGS_COLOR  = (50,  20,   5)

# ===========================================================================
# PYGAME SETUP & PROCEDURAL SOUND ENGINE
# Sounds are synthesised from sine waves at startup. Each sound is a list of
# (frequency_hz, duration_ms) notes. Failures are silently ignored.
# the sounds are all in the key of D major.
# ===========================================================================
# ---------------------------------------------------------------------------
# macOS: let the click that brings the window to the front also count as a
# click (otherwise the first click after switching windows is swallowed).
os.environ.setdefault("SDL_MOUSE_FOCUS_CLICKTHROUGH", "1")
pygame.mixer.pre_init(44100, -16, 2, 512)
pygame.init()
# SCALED keeps the game's logical 1420x890 resolution and lets SDL scale it to the
# window or the whole screen (letterboxed, mouse coordinates mapped automatically).
# RESIZABLE enables the macOS green full-screen button and window resizing.
try:
    screen = pygame.display.set_mode((SCREEN_WIDTH, SCREEN_HEIGHT), pygame.SCALED | pygame.RESIZABLE)
except Exception:
    screen = pygame.display.set_mode((SCREEN_WIDTH, SCREEN_HEIGHT))
is_fullscreen = False

def _toggle_fullscreen():
    """Switch between a window and full screen (Cmd+Ctrl+F, F11, Option+Enter,
    or the Full Screen button on the start screen; Esc leaves full screen)."""
    global screen, is_fullscreen
    try:
        pygame.display.toggle_fullscreen()
    except Exception:
        try:
            _flags = pygame.SCALED | (pygame.RESIZABLE if is_fullscreen else pygame.FULLSCREEN)
            screen = pygame.display.set_mode((SCREEN_WIDTH, SCREEN_HEIGHT), _flags)
        except Exception:
            return
    is_fullscreen = not is_fullscreen

def _sync_fullscreen_flag():
    """Keep is_fullscreen in step when the window changes size by other means
    (the macOS green button, window zoom or dragging the window edge)."""
    global is_fullscreen
    try:
        ww, wh = pygame.display.get_window_size()
        dw, dh = pygame.display.get_desktop_sizes()[0]
        is_fullscreen = ww >= dw and wh >= dh
    except Exception:
        pass
pygame.display.set_caption("BelligerAnt")
# Show loading screen immediately so there is no black-screen pause
screen.fill((58, 118, 40))
_load_font = pygame.font.SysFont("Arial", 28, bold=True)
_load_surf = _load_font.render("Loading...", True, (220, 255, 200))
screen.blit(_load_surf, (SCREEN_WIDTH//2 - _load_surf.get_width()//2,
                         SCREEN_HEIGHT//2 - _load_surf.get_height()//2))
pygame.display.flip()
font       = pygame.font.SysFont("Arial", 14, bold=True)
font_small = pygame.font.SysFont("Arial", 13, bold=False)
font_medium = pygame.font.SysFont("Arial", 12, bold=True)
font_huge  = pygame.font.SysFont("Arial", 80, bold=True)
font_notice = pygame.font.SysFont("Arial", 17, bold=True)  # notifications & countdowns (top-left stack)
UI_STACK_X, UI_STACK_TOP, UI_STACK_W, UI_STACK_GAP = 20, 36, 380, 6  # top-left notification column
font_btn   = pygame.font.SysFont("Arial", 11, bold=True)   # compact button labels
clock      = pygame.time.Clock()

def make_sound(notes, volume=0.055):
    """Build a pygame Sound from a list of (freq_hz, duration_ms) note tuples.
    Returns a Sound object, or None if audio is unavailable."""
    try:
        sample_rate = 44100
        buf = array.array('h')
        for freq, dur in notes:
            samples = int(sample_rate * dur / 1000.0)
            for i in range(samples):
                t = float(i) / sample_rate
                env = 1.0
                if i < 500: env = i / 500.0
                elif i > samples - 500: env = (samples - i) / 500.0

                val = int(env * volume * 32767.0 * math.sin(2.0 * math.pi * freq * t))
                buf.append(val)
                buf.append(val)
        try:
            return pygame.mixer.Sound(buffer=buf)
        except TypeError:
            return pygame.mixer.Sound(buffer=buf.tobytes())
    except Exception:
        return None

D4, F_sharp_4, A4, D5, F_sharp_5 = 293.66, 369.99, 440.00, 587.33, 739.99
E4, B4, E5, B5 = 329.63, 493.88, 659.25, 987.77  # extra notes for queen sfx

sfx_food       = make_sound([(D5, 100)])
sfx_dead_enemy = make_sound([(A4, 100), (F_sharp_5, 150)])
sfx_create     = make_sound([(D4, 80), (F_sharp_4, 80), (A4, 100)])
sfx_advance     = make_sound([(D4, 80), (F_sharp_4, 80), (A4, 80), (D5, 200)])
sfx_ally_die   = make_sound([(F_sharp_4, 100), (D4, 150)])
sfx_enemy_die  = make_sound([(A4, 50), (D5, 80)])
sfx_lizard       = make_sound([(110.0, 180), (82.4, 120), (55.0, 300)], volume=0.12)  # deep ominous growl
# Bird chord: bright major triad (C5 + E5 + G5) played as a chirp
sfx_bird         = make_sound([(523.25, 120), (659.25, 120), (783.99, 180)], volume=0.09)  # C major chord
sfx_triumph      = make_sound([(D4,60),(F_sharp_4,60),(A4,60),(D5,60),(F_sharp_5,200)], volume=0.09)  # triumphant fanfare
sfx_lizard_kill  = make_sound([(D5,80),(A4,60),(F_sharp_4,60),(D4,60),(A4,80),(D5,200)], volume=0.10)  # victory over lizard
sfx_drop_ant     = make_sound([(D4, 80), (A4, 60)], volume=0.055)   # undertaker drops body (Necrophorist line)
sfx_alarm        = make_sound([(880.0, 90), (660.0, 90), (880.0, 90), (660.0, 160)], volume=0.09)  # anthill under attack
sfx_queen        = make_sound([(E4,80),(A4,80),(B4,80),(E5,80),(B5,250)], volume=0.10)  # regal ascending arpeggio
sfx_leaf_pick    = make_sound([(F_sharp_5, 60), (A4, 60)], volume=0.055)  # leaf picked up
sfx_leaf_place   = make_sound([(A4, 60), (F_sharp_4, 80)], volume=0.055)  # leaf placed/delivered
sfx_aphid_farm   = make_sound([(D5, 80), (F_sharp_5, 80), (A4, 120)], volume=0.07)  # aphid farm placed
sfx_game_over    = make_sound([(D5,100),(A4,100),(F_sharp_4,100),(D4,300)], volume=0.10)  # game over

def make_crash_sound(notes, volume=0.09, crash_ms=260, crash_vol=0.10, seed=1):
    """A short crumbling 'crash' (low-passed noise that dies away, like a mound
    collapsing) layered under a sequence of (freq_hz, duration_ms) notes."""
    try:
        rate = 44100
        rng_ = random.Random(seed)
        tone = []
        for freq, dur in notes:
            n = int(rate * dur / 1000.0)
            for i in range(n):
                env = min(1.0, i / 400.0, (n - i) / 600.0)
                # a touch of the octave below for body
                tone.append(env * (math.sin(2 * math.pi * freq * i / rate) * 0.8
                                   + math.sin(math.pi * freq * i / rate) * 0.35))
        nc = int(rate * crash_ms / 1000.0)
        total = max(len(tone), nc)
        buf = array.array('h')
        lp = 0.0
        for i in range(total):
            v = tone[i] * volume if i < len(tone) else 0.0
            if i < nc:
                lp += (rng_.uniform(-1, 1) - lp) * 0.08          # low-passed noise = rumble
                decay = (1.0 - i / nc) ** 2
                v += lp * crash_vol * 3.0 * decay
            val = int(max(-1.0, min(1.0, v)) * 32767.0)
            buf.append(val); buf.append(val)
        try:
            return pygame.mixer.Sound(buffer=buf)
        except TypeError:
            return pygame.mixer.Sound(buffer=buf.tobytes())
    except Exception:
        return None

A3, C4, F4, A5 = 220.00, 261.63, 349.23, 880.00
# Your anthill falls to the enemy: a collapse, then a sinking minor line
sfx_hill_lost      = make_crash_sound([(A4, 110), (F4, 110), (D4, 130), (C4, 130), (A3, 420)],
                                      volume=0.08, crash_ms=420, crash_vol=0.05, seed=7)
# You destroy an enemy anthill: a crunch, then a bright rising fanfare
sfx_hill_destroyed = make_crash_sound([(D4, 70), (A4, 70), (D5, 70), (F_sharp_5, 70), (A5, 320)],
                                      volume=0.075, crash_ms=300, crash_vol=0.045, seed=3)

sound_enabled = True
music_enabled  = True

def play_sound(sfx):
    """Play a sound effect if SFX is enabled and the sound is not None."""
    if sound_enabled and sfx is not None:
        try: sfx.play()
        except Exception: pass  # audio device may be unavailable

# --- Background music system ---
# Tracks:
#   TRACK_BASE    "main_ant_theme.mp3"           — default calm queue (loops with VAR1/VAR2)
#   TRACK_VAR1    "variation_main_theme_1.mp3"   — calm variation 1
#   TRACK_VAR2    "variation_main_theme_2.mp3"   — calm variation 2
#   TRACK_PANIC   "Ant_Hill_Panic.mp3"           — enemies present, alternates in queue
#   TRACK_PANIC2  "Ant_Hill_Panic_2.mp3"         — enemies present, second panic track
#   TRACK_LIZARD  "Lizard_Theme.mp3"             — plays when lizard is alive/incoming
#   TRACK_BIRD    "Junco_theme.mp3"              — plays while bird is on the field
_font_anthill_lbl = None  # lazy-init: cached anthill label surfaces
_DIR = os.path.dirname(os.path.abspath(__file__))

# Crash log: if the game ever crashes, the error is written to
# belligerant_crash.log next to the game (newest crash at the bottom)
# so it is easy to send to the developer. The crash still shows in the terminal.
CRASH_LOG_PATH = os.path.join(_DIR, "belligerant_crash.log")
def _crash_hook(exc_type, exc, tb):
    """Uncaught-exception handler: append the error to the crash log, then show
    it in the terminal as usual. Ctrl+C is a normal way to quit, not a crash."""
    if issubclass(exc_type, KeyboardInterrupt):
        sys.__excepthook__(exc_type, exc, tb)
        return
    import traceback as _tb, datetime as _dt, platform as _pf
    try:
        with open(CRASH_LOG_PATH, "a") as _fh:
            _fh.write("=" * 70 + "\n")
            _fh.write(f"BelligerAnt crash  {_dt.datetime.now():%Y-%m-%d %H:%M:%S}\n")
            _fh.write(f"BelligerAnt {GAME_VERSION} ({GAME_VERSION_DATE})\n")
            _fh.write(f"Python {_pf.python_version()}  pygame {pygame.version.ver}  "
                      f"SDL {'.'.join(map(str, pygame.get_sdl_version()))}  {_pf.platform()}\n")
            _fh.write("".join(_tb.format_exception(exc_type, exc, tb)))
        print(f"\n*** BelligerAnt crashed - details saved to {CRASH_LOG_PATH}\n")
    except Exception:
        pass
    sys.__excepthook__(exc_type, exc, tb)
sys.excepthook = _crash_hook

# Base / variation tracks (rotate through all for variety)
TRACK_BASE    = os.path.join(_DIR, "main_ant_theme.mp3")
TRACK_VAR1    = os.path.join(_DIR, "variation_main_theme_1.mp3")
TRACK_VAR2    = os.path.join(_DIR, "variation_main_theme_2.mp3")
TRACK_PANIC   = os.path.join(_DIR, "Ant_Hill_Panic.mp3")
TRACK_PANIC2  = os.path.join(_DIR, "Ant_Hill_Panic_2.mp3")
TRACK_LIZARD  = os.path.join(_DIR, "Lizard_Theme.mp3")
TRACK_BIRD    = os.path.join(_DIR, "Junco_theme.mp3")

# Music state
_current_track  = None   # path of currently loaded track
_music_queue    = []     # tracks to play in sequence (one play each, queue loops)
_music_q_idx    = 0      # index into _music_queue
_bird_override  = False  # True while bird track is playing

def _load_track(path, start_pos=0.0):
    """Load and play a track once from start_pos seconds. Queue advances on end."""
    global _current_track
    if path == _current_track and pygame.mixer.music.get_busy():
        return
    try:
        pygame.mixer.music.load(path)
        pygame.mixer.music.set_volume(0.342)
        pygame.mixer.music.play(0, start=start_pos)  # play once; get_busy() → False on end
        _current_track = path
    except Exception:
        # File missing — fall back to base track silently
        if path != TRACK_BASE:
            try:
                pygame.mixer.music.load(TRACK_BASE)
                pygame.mixer.music.set_volume(0.342)
                pygame.mixer.music.play(0)
                _current_track = TRACK_BASE
            except Exception:
                _current_track = None

def _start_bird_music():
    """Begin bird track from a random position, suppressing normal queue."""
    global _bird_override, _current_track
    _bird_override = True
    try:
        import mutagen.mp3 as _mp3
        _dur = _mp3.MP3(TRACK_BIRD).info.length
    except Exception:
        _dur = 120.0   # fallback: assume 2 min
    _start = random.uniform(0, max(0, _dur - 10))
    try:
        pygame.mixer.music.load(TRACK_BIRD)
        pygame.mixer.music.set_volume(0.342)
        pygame.mixer.music.play(-1, start=_start)   # loop bird track
        _current_track = TRACK_BIRD
    except Exception:
        pass

def _stop_bird_music():
    """End bird track override and immediately resume the correct gameplay track."""
    global _bird_override, _current_track
    _bird_override = False
    _current_track = None   # force reload so _music_tick picks up immediately
    # Stop the looping bird track and restart the gameplay queue now
    try:
        pygame.mixer.music.stop()
    except Exception:
        pass

def _music_tick(difficulty_mult, alive_lizards, lizard_spawn_timer, current_lizard_interval, alive_beetles=0, alive_caterpillars=0,
                alive_enemy_ants=0):
    """Advance the background music queue. Called once per frame.

    Track priority (highest wins):
      1. Bird override  — TRACK_BIRD, while a bird is on the field
      2. Lizard / imminent — TRACK_LIZARD, when lizard alive or <3s from spawn
      3. Panic mix      — panic tracks alternating with the calm ones, while any
                          beetle, caterpillar or enemy ant is alive
      4. Calm           — TRACK_BASE, TRACK_VAR1 and TRACK_VAR2 in turn

    When the desired queue changes, a track that is also in the new queue plays
    on to its end; otherwise the new queue starts at once.
    Within a queue, the next track starts when the current one ends.
    """
    global _music_q_idx, _music_queue
    if not music_enabled:
        return
    if _bird_override:
        return   # bird track manages itself; don't interfere

    # Determine desired queue
    lizard_imminent = (difficulty_mult >= 5.0 and
                       current_lizard_interval > 0 and
                       lizard_spawn_timer <= 180)

    if alive_lizards > 0 or lizard_imminent:
        desired_queue = [TRACK_LIZARD]
    elif alive_beetles > 0 or alive_caterpillars > 0 or alive_enemy_ants > 0:
        desired_queue = [TRACK_BASE, TRACK_PANIC, TRACK_VAR1, TRACK_PANIC2, TRACK_VAR2, TRACK_PANIC]
    else:
        desired_queue = [TRACK_BASE, TRACK_VAR1, TRACK_VAR2]

    if desired_queue != _music_queue:
        _music_queue = desired_queue
        # If the currently playing track exists in the new queue, stay on it
        # and let it finish — don't yank the listener back to track 0.
        if _current_track in desired_queue and pygame.mixer.music.get_busy():
            _music_q_idx = desired_queue.index(_current_track)
            # Track is already playing — no need to reload
        else:
            # No overlap, or current track already finished — switch immediately
            _music_q_idx = 0
            _load_track(_music_queue[0])
    elif not pygame.mixer.music.get_busy():
        # Current track ended — advance to next in queue
        _music_q_idx = (_music_q_idx + 1) % len(_music_queue)
        _load_track(_music_queue[_music_q_idx])

# Start with base track (unless the saved settings say Music: Off)
_music_queue = [TRACK_BASE]
_music_q_idx = 0
def _saved_music_on():
    """True unless the saved settings say Music: Off (read here because the
    music starts before _load_settings runs)."""
    try:
        with open(os.path.join(os.path.expanduser("~"), ".belligerant_settings.json")) as fh:
            return json.load(fh).get("music", True) is not False
    except Exception:
        return True
try:
    if _saved_music_on():
        _load_track(TRACK_BASE)
except Exception:
    pass

# ===========================================================================
# TERRAIN -- pre-rendered grass surface (built once per game)
# Layers: tiled colour variation -> pixel grain -> grass blade tufts -> sandy
# patches -> darkened bottom edge (highways are painted on by _rebuild_roads)
# ===========================================================================
SAND_PATCHES = (7, 12)   # how many irregular sandy patches each map gets (cosmetic only)

def _add_sand_patches(surf, rng, W, H):
    """Paint a few irregular sandy patches over the grass. Each patch is one to
    three overlapping lobes with wobbly outlines (a radius that varies around the
    edge), feathered into the grass through a dry, yellowed fringe, with grass
    nibbling at the edge, sand grain, damp spots, pebbles and the odd tuft.
    Purely cosmetic: different every game, no effect on play."""
    for _ in range(rng.randint(*SAND_PATCHES)):
        cx, cy = rng.uniform(140, W - 140), rng.uniform(140, H - 140)
        size = rng.choice((0.6, 0.8, 1.0, 1.0, 1.3, 1.7))
        lobes = []
        for _l in range(rng.choice((1, 2, 2, 3))):
            R = rng.uniform(38, 70) * size
            lx = cx + rng.uniform(-1, 1) * R * 0.9; ly = cy + rng.uniform(-1, 1) * R * 0.7
            harm = [(k, R * rng.uniform(0.04, 0.17) / (1 + 0.15 * k), rng.uniform(0, math.tau)) for k in range(2, 7)]
            harm += [(k, R * rng.uniform(0.01, 0.035), rng.uniform(0, math.tau)) for k in range(7, 14)]
            stretch = rng.uniform(1.0, 1.7); rot = rng.uniform(0, math.pi)
            lobes.append((lx, ly, R, harm, stretch, rot))
        def outline(lobe, grow):
            """Outline points of one lobe, grown outward by grow pixels."""
            lx, ly, R, harm, stretch, rot = lobe
            pts = []
            for i in range(48):
                th = i * math.tau / 48
                r = R + grow + sum(a * math.sin(k * th + ph) for k, a, ph in harm)
                ex, ey = math.cos(th) * r * stretch, math.sin(th) * r
                pts.append((lx + ex * math.cos(rot) - ey * math.sin(rot), ly + ex * math.sin(rot) + ey * math.cos(rot)))
            return pts
        t = rng.randint(-10, 8)                              # each patch a slightly different tone
        sand = (196 + t, 172 + t, 122 + t)
        allpts = [q for lb in lobes for q in outline(lb, 12)]
        x0 = int(min(q[0] for q in allpts)) - 4; y0 = int(min(q[1] for q in allpts)) - 4
        x1 = int(max(q[0] for q in allpts)) + 4; y1 = int(max(q[1] for q in allpts)) + 4
        x0, y0 = max(0, x0), max(0, y0); x1, y1 = min(W, x1), min(H, y1)
        if x1 - x0 < 8 or y1 - y0 < 8: continue
        layer = pygame.Surface((x1 - x0, y1 - y0), pygame.SRCALPHA)
        # feathered fringe first (outer, faint), then the solid sand on top
        for grow, col, alpha in ((10, (150 + t, 150 + t, 88), 40), (6, (166 + t, 157 + t, 98), 100),
                                 (3, (182 + t, 164 + t, 110), 180), (0, sand, 255)):
            for lb in lobes:
                pygame.draw.polygon(layer, col + (alpha,), [(qx - x0, qy - y0) for qx, qy in outline(lb, grow)])
        surf.blit(layer, (x0, y0))
        core = pygame.mask.from_surface(layer, 254)          # the solid sand only
        area = core.count()
        if area == 0: continue
        lw, lh = layer.get_size()
        def _pt():
            """Random point on the solid sand (map coords), or None if none was found."""
            for _try in range(30):
                px, py = rng.randrange(lw), rng.randrange(lh)
                if core.get_at((px, py)): return x0 + px, y0 + py
            return None
        for _k in range(int(area / 30)):                     # grain and gentle mottling
            q = _pt()
            if q is None: break
            j = rng.randint(-18, 14)
            pygame.draw.rect(surf, (max(0, min(255, sand[0] + j)), max(0, min(255, sand[1] + j)),
                                    max(0, min(255, sand[2] + j))), (q[0], q[1], 2, 2))
        for _k in range(int(area / 2500)):                   # darker damp spots
            q = _pt()
            if q: pygame.draw.circle(surf, (sand[0] - 13, sand[1] - 13, sand[2] - 11), q, rng.randint(3, 8))
        for _k in range(int(area / 700)):                    # pebbles
            q = _pt()
            if q:
                g = rng.randint(118, 160)
                pygame.draw.circle(surf, (g, g - 8, g - 22), q, rng.choice((1, 1, 2)))
        for lb in lobes:                                     # ragged edge: grass bites, stray grains
            for qx, qy in outline(lb, 0)[::2]:
                if not (0 <= qx < W and 0 <= qy < H): continue
                lx_, ly_ = lb[0], lb[1]
                d = math.hypot(qx - lx_, qy - ly_) or 1
                ox, oy = (qx - lx_) / d, (qy - ly_) / d       # outward
                gx, gy = int(qx + ox * 16), int(qy + oy * 16)
                if not (0 <= gx < W and 0 <= gy < H): continue
                if 0 <= gx - x0 < lw and 0 <= gy - y0 < lh and core.get_at((gx - x0, gy - y0)): continue
                r_ = rng.random()
                if r_ < 0.45:
                    pygame.draw.circle(surf, surf.get_at((gx, gy)),
                                       (int(qx + ox * rng.uniform(1, 4)), int(qy + oy * rng.uniform(1, 4))), rng.randint(2, 5))
                elif r_ < 0.75:
                    pygame.draw.rect(surf, sand, (int(qx + ox * rng.uniform(9, 18)), int(qy + oy * rng.uniform(9, 18)), 2, 2))
        for _k in range(int(area / 3500)):                   # the odd tuft poking through
            q = _pt()
            if q is None: break
            for _b in range(rng.randint(2, 3)):
                g = rng.randint(-10, 15)
                pygame.draw.line(surf, (60 + g, 140 + g, 40 + g), (q[0] + rng.randint(-2, 2), q[1]),
                                 (q[0] + rng.randint(-4, 4), q[1] - rng.randint(3, 6)), 1)

def build_terrain(width, height, seed=42):
    """Generate a static terrain surface (grass with subtle noise variation).
    Returns a pygame.Surface sized width×height."""
    rng  = random.Random(seed)
    surf = pygame.Surface((width, height))
    BASE = [(58,118,40),(62,124,43),(55,112,37),(65,128,45),(60,121,41),(63,125,43)]
    DARK, LIGHT = (48,105,32), (72,138,52)
    T = 8
    TB = 150
    for tx in range(0, width, T):
        for ty in range(0, height - TB, T):
            r = rng.random()
            col = DARK if r < 0.05 else LIGHT if r < 0.09 else rng.choice(BASE)
            pygame.draw.rect(surf, col, (tx, ty, T, T))
    # Grain: use 2×2 rects instead of single pixels — 4× fewer draw calls
    for _ in range(width * (height - TB) // 40):
        px, py = rng.randint(0, width-2), rng.randint(0, height-TB-2)
        base   = surf.get_at((px, py))
        j      = rng.randint(-6, 6)
        pygame.draw.rect(surf, (
            max(50, min(255, base[0]+j)),
            max(50, min(255, base[1]+j)),
            max(50, min(255, base[2]+j))), (px, py, 2, 2))
    for _ in range((width * height) // 1400):
        bx, by = rng.randint(6, width-6), rng.randint(6, height-TB-6)
        for _ in range(rng.randint(2, 4)):
            bh   = rng.randint(4, 9)
            lean = rng.randint(-3, 3)
            s    = rng.randint(-10, 18)
            pygame.draw.line(surf,
                (max(10,min(255,55+s)), max(10,min(255,160+s)), max(10,min(255,35+s))),
                (bx + rng.randint(-3,3), by),
                (bx + rng.randint(-3,3) + lean, by - bh), 1)
    _add_sand_patches(surf, rng, width, height - TB)
    for y in range(height-TB-20, height-TB):
        d = int(((y-(height-TB-20))/20.0)*40)
        for x in range(width):
            c = surf.get_at((x, y))
            surf.set_at((x, y), (max(0,c[0]-d), max(0,c[1]-d), max(0,c[2]-d)))
    pygame.draw.rect(surf, UI_COLOR, (0, height-TB, width, TB))
    return surf

TERRAIN_SURF = build_terrain(MAP_W, MAP_H + 150, seed=random.randrange(1 << 30)).convert()  # +150 for toolbar strip; convert() = display pixel format for fast blits
_terrain_fresh = True   # the current terrain hasn't been played on yet (New Game makes a fresh one)

# Highways: worn dirt paths linking the player's anthills.
# They form one branching network (see "Highway NETWORK" below for the layout).
# Each road gently curves; it's stored as its straight chord (used to decide
# which way leads to a target) plus a polyline of short segments (used for
# drawing, the speed bonus and steering). Roads are baked into a copy of the
# terrain, so drawing them costs nothing per frame.
#   road = (ax, ay, bx, by, ux, uy, length, (max_curve_offset, length), segments, points)
#   segment = (sx, sy, ux, uy, length)
_roads          = []
_road_cells     = {}   # (cell_x, cell_y) -> segments within ROAD_ATTRACT_DIST of that cell
_ROAD_CELL      = 40
_roads_key      = None
_terrain_draw   = TERRAIN_SURF   # terrain with roads painted on (or plain terrain)

def _road_points(a, b):
    """Gently curving polyline from a to b (deterministic for a given pair)."""
    d = math.hypot(b[0]-a[0], b[1]-a[1])
    ux, uy = (b[0]-a[0])/d, (b[1]-a[1])/d
    px, py = -uy, ux
    rng = random.Random(int(a[0]*7 + a[1]*13 + b[0]*17 + b[1]*19))
    bow    = rng.choice((-1, 1)) * min(45.0, d * 0.06) * rng.uniform(0.6, 1.0)  # main bend
    wiggle = min(14.0, d * 0.02) * rng.uniform(0.5, 1.0)                        # small S-wiggle
    ph     = rng.uniform(0, math.tau)
    n = max(8, int(d / 22))
    pts = []
    for i in range(n + 1):
        t = i / n
        off = bow * math.sin(math.pi * t) + wiggle * math.sin(3 * math.pi * t + ph) * math.sin(math.pi * t)
        pts.append((a[0] + ux*d*t + px*off, a[1] + uy*d*t + py*off))
    return pts

def _rebuild_roads(hills):
    """Rebuild everything that depends on where the player's anthills are: the
    highway network, its lookup grid, the territory and the painted terrain."""
    global _roads, _roads_key, _terrain_draw, _road_cells
    pts = [(float(h.pos.x), float(h.pos.y)) for h in hills]
    _road_cells = {}
    _roads_key = (ROADS_ENABLED, tuple(sorted(pts)))
    _roads = []
    _prev_hill_n = len(_road_hill_node)
    _road_nodes.clear(); _road_edges.clear(); _road_hill_node.clear()
    if ROADS_ENABLED and len(pts) >= 2:
        _build_road_network(pts)
    # Spatial index: each grid cell lists the road segments close enough to matter,
    # so most ants (nowhere near a road) skip the road check with one dict lookup.
    _pad = ROAD_ATTRACT_DIST + _ROAD_CELL
    for ax, ay, bx, by, cux, cuy, cln, bb, segs, _poly in _roads:
        _chord = (ax, ay, cux, cuy, cln)
        for sg in segs:
            sx, sy, ux, uy, ln = sg
            ex, ey = sx + ux * ln, sy + uy * ln
            for gx in range(int((min(sx, ex) - _pad) // _ROAD_CELL), int((max(sx, ex) + _pad) // _ROAD_CELL) + 1):
                for gy in range(int((min(sy, ey) - _pad) // _ROAD_CELL), int((max(sy, ey) + _pad) // _ROAD_CELL) + 1):
                    _road_cells.setdefault((gx, gy), []).append((sg, _chord))
    _update_territory(hills)
    if len(_road_hill_node) > max(1, _prev_hill_n):
        _push_event("Highway network extended", (215, 180, 120))
    if not _roads:
        _terrain_draw = TERRAIN_SURF
        return
    # Paint the roads straight onto a copy of the terrain: opaque soil with a
    # ragged darker rim, so it reads as grass worn away down to the dirt.
    surf = TERRAIN_SURF.copy()
    rng = random.Random(4321)
    hw = ROAD_DRAW_HALF_WIDTH
    for road in _roads:
        poly = road[9]
        stamps = []                       # (x, y, nx, ny) every ~3px along the curve
        for (sx, sy), (ex, ey) in zip(poly, poly[1:]):
            sl = math.hypot(ex-sx, ey-sy)
            if sl == 0: continue
            nx, ny = -(ey-sy)/sl, (ex-sx)/sl
            for k in range(max(1, int(sl / 3))):
                t = k / max(1, int(sl / 3))
                stamps.append((sx + (ex-sx)*t, sy + (ey-sy)*t, nx, ny))
        edge_n = 0.0
        for x, y, nx, ny in stamps:       # dark, trampled rim (ragged width)
            edge_n = max(-2.5, min(2.5, edge_n + rng.uniform(-0.8, 0.8)))
            pygame.draw.circle(surf, rng.choice([(92, 70, 40), (100, 76, 44), (86, 66, 38)]),
                               (int(x), int(y)), int(hw + 2 + edge_n))
        fill_n = 0.0
        for x, y, nx, ny in stamps:       # bare packed soil
            fill_n = max(-2.0, min(2.0, fill_n + rng.uniform(-0.7, 0.7)))
            pygame.draw.circle(surf, rng.choice([(140, 106, 64), (146, 112, 68), (134, 101, 60)]),
                               (int(x), int(y)), int(hw - 1 + fill_n))
        for x, y, nx, ny in stamps[::2]:  # lighter, well-trodden centre
            o = rng.uniform(-hw * 0.35, hw * 0.35)
            pygame.draw.circle(surf, rng.choice([(160, 126, 80), (154, 120, 76)]),
                               (int(x + nx*o), int(y + ny*o)), rng.randint(2, 4))
        for x, y, nx, ny in stamps:       # grit, pebbles and grass creeping in at the edges
            r = rng.random()
            if r < 0.35:
                o = rng.uniform(-hw + 2, hw - 2)
                pygame.draw.circle(surf, rng.choice([(110, 84, 50), (178, 150, 108), (124, 96, 58)]),
                                   (int(x + nx*o), int(y + ny*o)), 1)
            elif r < 0.55:
                side = rng.choice((-1, 1)); o = side * (hw + rng.uniform(-1, 3))
                bx_, by_ = x + nx*o, y + ny*o
                g = rng.randint(-12, 18)
                pygame.draw.line(surf, (max(10, 55+g), max(10, 150+g), max(10, 35+g)),
                                 (int(bx_), int(by_)),
                                 (int(bx_ - nx*side*rng.uniform(2, 5) + rng.uniform(-2, 2)),
                                  int(by_ - ny*side*rng.uniform(2, 5) + rng.uniform(-2, 2))), 1)
    _terrain_draw = surf.convert()

TERRITORY_HILL_FRAC  = 0.05   # each anthill claims a circle of this share of the map
TERRITORY_ROAD_WIDTH = 40     # each highway claims a band this wide (px) along its curve
_TERR_SCALE = 10              # territory is rasterised at 1/10 scale for the area count
_territory_mm = None          # translucent minimap overlay of the territory
_territory_mask = None        # pygame.Mask of the territory at 1/_TERR_SCALE (for point tests)
_territory_contested = False  # an enemy anthill stands inside the territory (and cuts it down)
TERRITORY_ENEMY_FRAC = 0.10   # a living enemy anthill inside your territory removes a circle of this share of the map
_territory_eh_key = None      # living enemy anthill positions the territory was last computed for
_grace_total = 0              # length of this game's grace period (for its progress bar)

def _enemy_hill_key():
    """Positions of the living enemy anthills; a change means the territory
    has to be recomputed."""
    return tuple(sorted((int(e.pos.x), int(e.pos.y)) for e in enemy_anthills if e.alive))

def _update_territory(hills):
    """Share of the map the colony controls: the union of
       - the area enclosed by the highway network (convex hull of the anthills,
         which the perimeter road runs around; needs 3+ anthills),
       - a circle around each anthill covering TERRITORY_HILL_FRAC of the map,
       - a TERRITORY_ROAD_WIDTH band along each highway.
    A living enemy anthill standing inside it then cuts out a circle covering
    TERRITORY_ENEMY_FRAC of the map. Overlaps count once. Computed by drawing the shapes onto a small mask."""
    global _territory_frac, _territory_poly, _territory_mm, _territory_mask
    global _territory_contested, _territory_eh_key
    pts = sorted({(float(h.pos.x), float(h.pos.y)) for h in hills})
    _territory_poly = []
    _territory_eh_key = _enemy_hill_key()
    if not pts:
        _territory_frac = 0.0; _territory_mm = None; _territory_mask = None
        _territory_contested = False
        return
    k = _TERR_SCALE
    W, H = MAP_W // k, MAP_H // k
    m = pygame.Surface((W, H), pygame.SRCALPHA)
    on = (255, 255, 255, 255)
    if ROADS_ENABLED and len(pts) >= 3:
        def cross(o, a, b):
            """Cross product of oa and ob (> 0 = left turn)."""
            return (a[0]-o[0]) * (b[1]-o[1]) - (a[1]-o[1]) * (b[0]-o[0])
        lower, upper = [], []
        for p in pts:
            while len(lower) >= 2 and cross(lower[-2], lower[-1], p) <= 0: lower.pop()
            lower.append(p)
        for p in reversed(pts):
            while len(upper) >= 2 and cross(upper[-2], upper[-1], p) <= 0: upper.pop()
            upper.append(p)
        hull = lower[:-1] + upper[:-1]
        if len(hull) >= 3:
            pygame.draw.polygon(m, on, [(x / k, y / k) for x, y in hull])
            _territory_poly = hull
    r = math.sqrt(TERRITORY_HILL_FRAC * MAP_W * MAP_H / math.pi) / k
    for x, y in pts:
        pygame.draw.circle(m, on, (int(x / k), int(y / k)), int(r))
    for road in _roads:
        poly = [(q[0] / k, q[1] / k) for q in road[9]]
        if len(poly) >= 2:
            pygame.draw.lines(m, on, False, poly, max(1, int(TERRITORY_ROAD_WIDTH / k)))
    # Contested ground: each living enemy anthill that stands inside your
    # territory carves out a circle covering TERRITORY_ENEMY_FRAC of the map
    _base = pygame.mask.from_surface(m)
    _er = math.sqrt(TERRITORY_ENEMY_FRAC * MAP_W * MAP_H / math.pi) / k
    _territory_contested = False
    for ex, ey in _territory_eh_key:
        mx_, my_ = int(ex / k), int(ey / k)
        if 0 <= mx_ < W and 0 <= my_ < H and _base.get_at((mx_, my_)):
            pygame.draw.circle(m, (0, 0, 0, 0), (mx_, my_), int(_er))
            _territory_contested = True
    _territory_mask = pygame.mask.from_surface(m) if _territory_contested else _base
    _territory_frac = _territory_mask.count() / float(W * H)
    if _territory_frac > game_stats.get('peak_territory', 0.0):
        game_stats['peak_territory'] = _territory_frac
    # minimap overlay (faint green wash)
    tint = m.copy()
    tint.fill((110, 230, 140, 55), special_flags=pygame.BLEND_RGBA_MULT)
    _territory_mm = pygame.transform.smoothscale(tint, (140, 74))


# ---------------------------------------------------------------------------
# Highway NETWORK. Instead of a separate road between every pair of anthills,
# roads form a branching network: anthills join one at a time (nearest first),
# each by a road to the closest point of the network so far. Joining part-way
# along a road splits it at a junction, so nearby highways share one trunk and
# fork. Where the network would make two anthills travel much further than the
# straight line (ROAD_SHORTCUT_RATIO), a direct shortcut road is added.
#   _road_nodes     [(x, y)]            anthills and junctions
#   _road_edges     [(u, v, length)]    one per entry in _roads (u at the road's
#                                       first point, v at its last), arc length
#   _road_dist[i][j] / _road_next[i][j] shortest network distance / next node
#   _road_hill_node {(x, y): node}      anthill position -> node index
# ---------------------------------------------------------------------------
ROAD_JUNCTION_MIN   = 45     # a branch joins a road at least this far from its ends
ROAD_SHORTCUT_RATIO = 1.6    # add a direct road if the network route is this much longer
ROAD_PERIMETER_SKIP = 1.15   # perimeter: skip a side the network already follows this closely
ROAD_EMPTY_DIST     = 230    # inside the colony, ground this far from every road counts as "open"
ROAD_EMPTY_MIN_AREA = 30000  # an open patch at least this big (px^2) gets a diagonal road across it
ROAD_MAX_DIAGONALS  = 6
_road_nodes     = []
_road_edges     = []
_road_dist      = []
_road_next      = []
_road_hill_node = {}

def _road_make(poly):
    """Build a road tuple from a polyline (layout: see "road =" above)."""
    a, b = poly[0], poly[-1]
    d = max(1e-6, math.hypot(b[0]-a[0], b[1]-a[1]))
    ux, uy = (b[0]-a[0])/d, (b[1]-a[1])/d
    segs = []
    for (sx, sy), (ex, ey) in zip(poly, poly[1:]):
        sl = math.hypot(ex-sx, ey-sy)
        if sl > 0: segs.append((sx, sy, (ex-sx)/sl, (ey-sy)/sl, sl))
    _maxoff = max(abs((q[0]-a[0])*uy - (q[1]-a[1])*ux) for q in poly)
    return (a[0], a[1], b[0], b[1], ux, uy, d, (_maxoff, d), segs, poly)

def _road_arclen(road):
    """Length of a road along its curve, in pixels."""
    return sum(sg[4] for sg in road[8])

def _road_add(u, v, poly):
    """Add a road from node u to node v following the points in poly."""
    r = _road_make(poly)
    _roads.append(r); _road_edges.append((u, v, _road_arclen(r)))

def _road_split(ei, k, cx, cy):
    """Split road ei at point (cx, cy) on its segment k; returns the junction node."""
    u, v, _ = _road_edges[ei]
    poly = _roads[ei][9]
    j = len(_road_nodes); _road_nodes.append((cx, cy))
    p1 = poly[:k + 1] + [(cx, cy)]
    p2 = [(cx, cy)] + poly[k + 1:]
    r1 = _road_make(p1); _roads[ei] = r1; _road_edges[ei] = (u, j, _road_arclen(r1))
    _road_add(j, v, p2)
    return j

def _road_graph():
    """All-pairs shortest network distances (Floyd-Warshall; only a few dozen nodes)."""
    global _road_dist, _road_next
    n = len(_road_nodes); INF = 1e18
    D = [[INF] * n for _ in range(n)]; N = [[-1] * n for _ in range(n)]
    for i in range(n): D[i][i] = 0.0; N[i][i] = i
    for u, v, L in _road_edges:
        if L < D[u][v]:
            D[u][v] = D[v][u] = L; N[u][v] = v; N[v][u] = u
    for k in range(n):
        Dk = D[k]
        for i in range(n):
            Di = D[i]; dik = Di[k]
            if dik >= INF: continue
            Ni = N[i]
            for j in range(n):
                nd = dik + Dk[j]
                if nd < Di[j]:
                    Di[j] = nd; Ni[j] = Ni[k]
    _road_dist, _road_next = D, N

def _road_path(i, j):
    """Node indices from i to j along the network (inclusive)."""
    if i == j: return [i]
    if _road_next[i][j] < 0: return None
    out = [i]
    while i != j:
        i = _road_next[i][j]; out.append(i)
    return out

def _road_closest_seg(road, x, y):
    """(distance, arc_length, cx, cy, segment_index) of the point on road nearest (x, y)."""
    best = None; s0 = 0.0
    for k, (sx, sy, ux, uy, ln) in enumerate(road[8]):
        t = (x - sx) * ux + (y - sy) * uy
        t = 0.0 if t < 0 else (ln if t > ln else t)
        cx, cy = sx + ux * t, sy + uy * t
        d = math.hypot(x - cx, y - cy)
        if best is None or d < best[0]:
            best = (d, s0 + t, cx, cy, k)
        s0 += ln
    return best

def _build_road_network(pts):
    """Fill _roads, _road_nodes, _road_edges and _road_hill_node for anthills at
    pts: a branching tree first, then the perimeter road, diagonals across open
    ground, and direct shortcuts (see the notes above)."""
    pts = sorted(set(pts))
    cx_ = sum(p[0] for p in pts) / len(pts); cy_ = sum(p[1] for p in pts) / len(pts)
    start = min(pts, key=lambda p: (p[0]-cx_)**2 + (p[1]-cy_)**2)
    _road_nodes.append(start); _road_hill_node[start] = 0
    left = [p for p in pts if p != start]
    while left:
        # the unconnected anthill closest to the network (to a node or anywhere on a road)
        best = None
        for p in left:
            for ni, q in enumerate(_road_nodes):
                if q in _road_hill_node:
                    d = math.hypot(p[0]-q[0], p[1]-q[1])
                    if best is None or d < best[0]: best = (d, p, ("node", ni))
            for ei, r in enumerate(_roads):
                c = _road_closest_seg(r, p[0], p[1])
                L = _road_edges[ei][2]
                if ROAD_JUNCTION_MIN < c[1] < L - ROAD_JUNCTION_MIN and (best is None or c[0] < best[0]):
                    best = (c[0], p, ("edge", ei, c[4], c[2], c[3]))
        d, p, how = best
        left.remove(p)
        pn = len(_road_nodes); _road_nodes.append(p); _road_hill_node[p] = pn
        if how[0] == "node":
            q = _road_nodes[how[1]]; tn = how[1]
        else:
            tn = _road_split(how[1], how[2], how[3], how[4]); q = _road_nodes[tn]
        if math.hypot(p[0]-q[0], p[1]-q[1]) >= 1:
            _road_add(pn, tn, _road_points(p, q))
    # Perimeter road: join neighbouring anthills around the outside of the colony
    # (its convex hull), unless the network already runs nearly straight between them
    _road_graph()
    if len(pts) >= 3:
        def _cross(o, a, b):
            """Cross product of oa and ob (> 0 = left turn)."""
            return (a[0]-o[0]) * (b[1]-o[1]) - (a[1]-o[1]) * (b[0]-o[0])
        lower, upper = [], []
        for p in pts:                       # pts is sorted; keep collinear hills as corners
            while len(lower) >= 2 and _cross(lower[-2], lower[-1], p) < 0: lower.pop()
            lower.append(p)
        for p in reversed(pts):
            while len(upper) >= 2 and _cross(upper[-2], upper[-1], p) < 0: upper.pop()
            upper.append(p)
        hull = lower[:-1] + upper[:-1]
        if len(set(hull)) >= 3:
            for i in range(len(hull)):
                pa, pb = hull[i], hull[(i + 1) % len(hull)]
                if pa == pb: continue
                na, nb = _road_hill_node[pa], _road_hill_node[pb]
                d = math.hypot(pa[0]-pb[0], pa[1]-pb[1])
                if _road_dist[na][nb] <= d * ROAD_PERIMETER_SKIP:
                    continue
                a_, b_ = sorted((pa, pb))
                _road_add(_road_hill_node[a_], _road_hill_node[b_], _road_points(a_, b_))
                _road_graph()
            for _ in range(ROAD_MAX_DIAGONALS):
                if not _road_add_diagonal(hull):
                    break
    # Shortcuts where the network detour is much longer than going straight
    hills = list(_road_hill_node.items())
    pairs = []
    for i in range(len(hills)):
        for j in range(i + 1, len(hills)):
            (pa, na), (pb, nb) = hills[i], hills[j]
            pairs.append((math.hypot(pa[0]-pb[0], pa[1]-pb[1]), pa, na, pb, nb))
    pairs.sort()
    for d, pa, na, pb, nb in pairs:
        if d < 1 or _road_dist[na][nb] <= d * ROAD_SHORTCUT_RATIO:
            continue
        ux, uy = (pb[0]-pa[0])/d, (pb[1]-pa[1])/d
        if any(c not in (pa, pb) and 0 < (c[0]-pa[0])*ux + (c[1]-pa[1])*uy < d
               and abs((c[0]-pa[0])*uy - (c[1]-pa[1])*ux) < 60 for c in _road_hill_node):
            continue          # would run through another anthill
        a_, b_ = sorted((pa, pb))
        _road_add(_road_hill_node[a_], _road_hill_node[b_], _road_points(a_, b_))
        _road_graph()

def _seg_cross(p1, p2, p3, p4):
    """True if segment p1-p2 properly crosses segment p3-p4."""
    def o(a, b, c):
        """Which side of the line a-b the point c is on (sign)."""
        return (b[0]-a[0]) * (c[1]-a[1]) - (b[1]-a[1]) * (c[0]-a[0])
    d1, d2 = o(p3, p4, p1), o(p3, p4, p2)
    d3, d4 = o(p1, p2, p3), o(p1, p2, p4)
    return ((d1 > 0) != (d2 > 0)) and ((d3 > 0) != (d4 > 0)) and d1 and d2 and d3 and d4

def _road_add_diagonal(hull):
    """Find the biggest open patch inside the colony (ground more than
    ROAD_EMPTY_DIST from every road) and, if it's big enough, cut a road across
    it between two network nodes on its edge. Returns True if a road was added."""
    k = 10
    W, H = MAP_W // k, MAP_H // k
    inside = pygame.Surface((W, H), pygame.SRCALPHA)
    pygame.draw.polygon(inside, (255, 255, 255, 255), [(x / k, y / k) for x, y in hull])
    band = pygame.Surface((W, H), pygame.SRCALPHA)
    rr = max(1, int(ROAD_EMPTY_DIST / k))
    for r in _roads:
        pl = [(q[0] / k, q[1] / k) for q in r[9]]
        for q in pl[::2] + [pl[-1]]:
            pygame.draw.circle(band, (255, 255, 255, 255), (int(q[0]), int(q[1])), rr)
    m = pygame.mask.from_surface(inside)
    m.erase(pygame.mask.from_surface(band), (0, 0))
    comps = m.connected_components()
    if not comps:
        return False
    big = max(comps, key=lambda c: c.count())
    if big.count() * k * k < ROAD_EMPTY_MIN_AREA:
        return False
    cx, cy = big.centroid(); cx *= k; cy *= k
    # candidate: the straight line between two nodes passing closest to the patch's
    # centre, not crossing any existing road and not running through an anthill
    hills = list(_road_hill_node.keys())
    # directions of the roads already leaving each node (to avoid near-parallel starts)
    _dirs = {}
    for (u, v, _L), r in zip(_road_edges, _roads):
        pl = r[9]
        for node, q0, q1 in ((u, pl[0], pl[min(3, len(pl)-1)]), (v, pl[-1], pl[max(-4, -len(pl))])):
            _dirs.setdefault(node, []).append(math.atan2(q1[1]-q0[1], q1[0]-q0[0]))
    def _clear_of(node, ang):
        """True if no road already leaves node within 30 degrees of ang."""
        for a2 in _dirs.get(node, ()):
            d = abs((ang - a2 + math.pi) % math.tau - math.pi)
            if d < math.radians(30):
                return False
        return True
    best = None
    n = len(_road_nodes)
    for i in range(n):
        a = _road_nodes[i]
        for j in range(i + 1, n):
            b = _road_nodes[j]
            L = math.hypot(b[0]-a[0], b[1]-a[1])
            if L < 150: continue
            ux, uy = (b[0]-a[0]) / L, (b[1]-a[1]) / L
            t = (cx-a[0]) * ux + (cy-a[1]) * uy
            if not (0.2 * L < t < 0.8 * L): continue
            off = abs((cx-a[0]) * uy - (cy-a[1]) * ux)
            if off > 120 or (best is not None and off >= best[0]): continue
            if _road_dist[i][j] < L * 1.25: continue          # the network already goes that way
            _ang = math.atan2(uy, ux)
            if not (_clear_of(i, _ang) and _clear_of(j, _ang + math.pi)): continue
            if any(c not in (a, b) and 0 < (c[0]-a[0])*ux + (c[1]-a[1])*uy < L
                   and abs((c[0]-a[0])*uy - (c[1]-a[1])*ux) < 60 for c in hills):
                continue
            crosses = False
            for r in _roads:
                pl = r[9]
                for q1, q2 in zip(pl[::2], pl[2::2] + [pl[-1]]):
                    if _seg_cross(a, b, q1, q2):
                        crosses = True; break
                if crosses: break
            if crosses: continue
            best = (off, i, j)
    if best is None:
        return False
    _, i, j = best
    a_, b_ = sorted((_road_nodes[i], _road_nodes[j]))
    ia, ib = (i, j) if _road_nodes[i] == a_ else (j, i)
    _road_add(ia, ib, _road_points(a_, b_))
    _road_graph()
    return True

def _road_net_dist(ei, s, ej, t):
    """Network distance from arc position s on road ei to arc position t on road ej,
    and the node path between them ([] if they're on the same road)."""
    if ei == ej:
        return abs(t - s), []
    ui, vi, Li = _road_edges[ei]; uj, vj, Lj = _road_edges[ej]
    best = (1e18, None, None)
    for a, da in ((ui, s), (vi, Li - s)):
        for b, db in ((uj, t), (vj, Lj - t)):
            c = da + _road_dist[a][b] + db
            if c < best[0]: best = (c, a, b)
    if best[1] is None:
        return 1e18, []
    return best[0], (_road_path(best[1], best[2]) or [])

def _road_candidates(x, y, k=3):
    """The k roads nearest (x, y): [(distance, arc, cx, cy, road_index)]."""
    c = []
    for ei, r in enumerate(_roads):
        d, arc, cx, cy, _k = _road_closest_seg(r, x, y)
        c.append((d, arc, cx, cy, ei))
    c.sort()
    return c[:k]

def _choose_home(px, py, current=None):
    """Anthill a food carrier at (px, py) should head for: the nearest one, unless
    walking onto the highway network and riding it to another anthill is quicker
    by at least ROAD_ROUTE_GAIN (costs in walking-distance units). The carrier's
    current choice is kept unless another is clearly (15%) better, so it doesn't
    flip back and forth between two nearly equal homes."""
    nearest = min(anthills, key=lambda h: (h.pos.x - px) ** 2 + (h.pos.y - py) ** 2)
    ramps = _road_candidates(px, py) if _roads else []
    costs = {}
    for h in anthills:
        walk = math.hypot(h.pos.x - px, h.pos.y - py)
        c = walk * ROAD_ROUTE_GAIN if h is nearest else walk
        hn = _road_hill_node.get((float(h.pos.x), float(h.pos.y))) if _roads else None
        if hn is not None:
            for d, arc, cx, cy, ei in ramps:
                u, v, L = _road_edges[ei]
                ride = min(arc + _road_dist[u][hn], (L - arc) + _road_dist[v][hn])
                c = min(c, d + ride / ROAD_SPEED_MULT)
        costs[h] = c
    best = min(costs, key=costs.get)
    if current is not None and current in costs and costs[current] <= costs[best] * 1.15 + 20:
        return current
    return best

def _plan_road_route(px, py, dx, dy):
    """Best highway route from (px,py) to (dx,dy) through the network:
    [waypoints, stage] where waypoints = [on-ramp, junctions..., off-ramp] and
    stage is the index of the waypoint being headed for (0 = walking to the
    on-ramp). None if walking straight is about as quick (ROAD_ROUTE_GAIN)."""
    direct = math.hypot(dx - px, dy - py)
    best, best_cost = None, direct * ROAD_ROUTE_GAIN
    ins = _road_candidates(px, py); outs = _road_candidates(dx, dy)
    for ed, earc, ex, ey, ei in ins:
        for xd, xarc, xx, xy, xi in outs:
            ride, path = _road_net_dist(ei, earc, xi, xarc)
            if ride < ROAD_MIN_TRIP: continue
            cost = ed + ride / ROAD_SPEED_MULT + xd
            if cost < best_cost:
                wps = [(ex, ey)] + [_road_nodes[n] for n in path] + [(xx, xy)]
                best, best_cost = [wps, 0], cost
    return best

def _poly_slice(road, s0, s1):
    """Points along a road from arc position s0 to s1 (reversed if s1 < s0)."""
    rev = s1 < s0
    a, b = (s1, s0) if rev else (s0, s1)
    out = []; acc = 0.0
    for sx, sy, ux, uy, ln in road[8]:
        e0, e1 = acc, acc + ln
        if e1 >= a and e0 <= b:
            t0 = max(a, e0) - e0; t1 = min(b, e1) - e0
            p0 = (sx + ux * t0, sy + uy * t0); p1 = (sx + ux * t1, sy + uy * t1)
            if not out or math.hypot(out[-1][0]-p0[0], out[-1][1]-p0[1]) > 0.5: out.append(p0)
            out.append(p1)
        acc = e1
    return out[::-1] if rev else out

def _road_route_polyline(px, py, dx, dy):
    """Like _plan_road_route but returns the exact path along the highways:
    [on-ramp, ..., off-ramp] following each road's curve, or None."""
    direct = math.hypot(dx - px, dy - py)
    best, best_cost = None, direct * ROAD_ROUTE_GAIN
    for ed, earc, ex, ey, ei in _road_candidates(px, py):
        for xd, xarc, xx, xy, xi in _road_candidates(dx, dy):
            ride, path = _road_net_dist(ei, earc, xi, xarc)
            if ride < ROAD_MIN_TRIP: continue
            cost = ed + ride / ROAD_SPEED_MULT + xd
            if cost < best_cost:
                best, best_cost = (ei, earc, xi, xarc, path), cost
    if best is None:
        return None
    ei, earc, xi, xarc, path = best
    if ei == xi or not path:
        return _poly_slice(_roads[ei], earc, xarc)
    pts = []
    u, v, L = _road_edges[ei]
    pts += _poly_slice(_roads[ei], earc, 0.0 if path[0] == u else L)
    for n1, n2 in zip(path, path[1:]):
        k = min((k for k, (a, b, _l) in enumerate(_road_edges) if {a, b} == {n1, n2}),
                key=lambda k: _road_edges[k][2])
        a, b, Lk = _road_edges[k]
        pts += _poly_slice(_roads[k], 0.0, Lk) if a == n1 else _poly_slice(_roads[k], Lk, 0.0)
    u2, v2, L2 = _road_edges[xi]
    pts += _poly_slice(_roads[xi], 0.0 if path[-1] == u2 else L2, xarc)
    return pts

def _road_near(x, y):
    """Nearest highway point to (x, y): (distance, seg_ux, seg_uy, closest_x,
    closest_y, (chord_ax, chord_ay, chord_ux, chord_uy, chord_len)) or None."""
    cand = _road_cells.get((int(x) // _ROAD_CELL, int(y) // _ROAD_CELL))
    if not cand:
        return None
    best = None; bd = 1e18
    for (sx, sy, ux, uy, ln), chord in cand:
        t = (x - sx) * ux + (y - sy) * uy
        t = 0.0 if t < 0 else (ln if t > ln else t)
        cx, cy = sx + ux * t, sy + uy * t
        d2 = (x - cx) * (x - cx) + (y - cy) * (y - cy)
        if d2 < bd:
            bd = d2; best = (cx, cy, ux, uy, chord)
    cx, cy, ux, uy, chord = best
    return (math.sqrt(bd), ux, uy, cx, cy, chord)

# ===========================================================================
# PHEROMONE GRID initialisation and slider defaults
# ===========================================================================
pheromone_grid = [[0.0]*ROWS for _ in range(COLS)]

# Defaults tuned by simulated foraging runs (see PHEROMONE_DEFAULTS)
PHEROMONE_DEFAULTS  = (0.90, 2.00, 0.997)   # (scent influence, deposit strength, evaporation)
pheromone_influence, deposit_strength, evap_rate = PHEROMONE_DEFAULTS

# Slider ranges — wider than the defaults so players can push trails further either way.
SCENT_MAX   = 1.25     # influence; 1.25 means ants steer fully by scent (0.8 x 1.25 = 1.0)
DEPOSIT_MAX = 4.0      # deposit strength
# Evaporation slider is logarithmic in trail half-life (in evaporation steps of 2 frames):
# left = trails fade in under a second, right = trails linger about a minute.
_EVAP_HL_MIN = math.log(0.5) / math.log(0.970)    # ~23 steps  (evap 0.970)
_EVAP_HL_MAX = 2000.0                             # ~67 s      (evap ~0.99965)

def _evap_from_slider(t):
    """Evaporation factor for a slider position t (0..1)."""
    t = max(0.0, min(1.0, t))
    hl = _EVAP_HL_MIN * (_EVAP_HL_MAX / _EVAP_HL_MIN) ** t
    return 0.5 ** (1.0 / hl)

def _slider_from_evap(ev):
    """Slider position (0..1) for an evaporation factor; undoes _evap_from_slider."""
    ev = max(0.5, min(0.999999, ev))
    hl = math.log(0.5) / math.log(ev)
    return max(0.0, min(1.0, math.log(hl / _EVAP_HL_MIN) / math.log(_EVAP_HL_MAX / _EVAP_HL_MIN)))

toolbar_y      = SCREEN_HEIGHT - 150
scent_slider   = pygame.Rect(1100, toolbar_y + 61, 80, 10)
deposit_slider = pygame.Rect(1100, toolbar_y + 96, 80, 10)
evap_slider    = pygame.Rect(1100, toolbar_y + 131, 80, 10)

tech_tree_rects = {}

# ===========================================================================
# FOOD -- berry/seed clusters scattered across the map
# Pre-renders an 18x18 surface per item for efficient drawing.
# ===========================================================================
class Food:
    """A food source on the map. Ants gather from it until depleted."""
    _taken = False  # class default — aphid farms build Food via __new__ (skips __init__)
    _STYLES = [
        ((60,200,60),  (160,255,140), (40,120,30)),
        ((240,200,40), (255,240,160), (120,90,20)),
        ((200,100,40), (240,180,120), (110,55,15)),
        ((80,190,80),  (180,255,160), (35,110,25)),
    ]

    def __init__(self, source_pos):
        offset = pygame.Vector2(random.uniform(-30,30), random.uniform(-30,30))
        self.pos = source_pos + offset
        self._taken = False  # set when eaten/picked up (spatial grid may lag a frame)
        rng = random.Random(int(self.pos.x*73 + self.pos.y*37))
        self._style     = rng.choice(Food._STYLES)
        self._rng_seed  = rng.randint(0, 99999)
        self._surf      = self._build_surface().convert_alpha()

    def _build_surface(self):
        """Draw this item once, in a style and shape picked from its position."""
        S  = 18
        cx = cy = S // 2
        surf = pygame.Surface((S, S), pygame.SRCALPHA)
        rng  = random.Random(self._rng_seed)
        col, hi, stem_col = self._style
        positions = []
        for _ in range(rng.randint(2, 3)):
            a = rng.uniform(0, math.pi*2)
            d = rng.uniform(0, 3)
            positions.append((int(cx+math.cos(a)*d), int(cy+math.sin(a)*d+1), rng.randint(2,3)))
        for bx, by, r in positions:
            pygame.draw.circle(surf, (0,0,0,40), (bx+1, by+2), r)
        for bx, by, r in positions:
            pygame.draw.circle(surf, col, (bx, by), r)
            pygame.draw.circle(surf, hi,  (bx-1, by-1), max(1,r-1))
        if positions:
            tx, ty, _ = positions[0]
            pygame.draw.line(surf, stem_col, (tx, ty-2), (tx+1, ty-4), 1)
        return surf

    def draw(self, surface):
        S = self._surf.get_width()
        surface.blit(self._surf, (int(self.pos.x - cam_x)-S//2, int(self.pos.y - cam_y)-S//2))

# ===========================================================================
# LEAF -- impassable falling obstacle; future leaf-cutter ants can carry them
# ===========================================================================
class Leaf:
    """A falling leaf obstacle. Blocks ant paths; Leaf-Cutters can remove them."""
    """A leaf that falls from the top of the screen to a random resting position.
    While falling it pushes any overlapping ants or enemies aside.
    Once landed it is a permanent impassable obstacle until picked up."""

    # Precomputed leaf shapes: list of (angle, dist, radius) for each petal circle
    _SHAPES = None

    @classmethod
    def _make_shapes(cls):
        """Generate a few distinct leaf silhouettes."""
        if cls._SHAPES is not None:
            return
        cls._SHAPES = []
        rng = random.Random(999)
        for _ in range(6):
            circles = []
            # Main body: elongated oval
            n = rng.randint(6, 9)
            for i in range(n):
                t = i / (n - 1)
                cx = (t - 0.5) * LEAF_RADIUS * 1.6
                cy = math.sin(t * math.pi) * LEAF_RADIUS * 0.5 * rng.uniform(0.7, 1.0)
                r  = LEAF_RADIUS * 0.38 * math.sin(t * math.pi + 0.1) + LEAF_RADIUS * 0.15
                circles.append((cx, cy, r))
            cls._SHAPES.append(circles)

    def __init__(self, anthills):
        Leaf._make_shapes()
        # Spawn just above the screen (x chosen in the loop below)
        self.x = random.uniform(LEAF_RADIUS + 80, MAP_W - LEAF_RADIUS - 80)
        self.y = -LEAF_RADIUS
        # Random resting position — keep well clear of all anthill areas
        _all_hills = list(anthills) + [eh for eh in enemy_anthills if eh.alive]
        _attempts = 0
        while True:
            self.x = random.uniform(LEAF_RADIUS + 80, MAP_W - LEAF_RADIUS - 80)
            self.rest_y = random.uniform(LEAF_RADIUS + 80, MAP_H - LEAF_RADIUS - 80)
            _attempts += 1
            if _attempts > 50 or not _all_hills or all(
                math.hypot(self.x - h.pos.x, self.rest_y - h.pos.y) > 200
                for h in _all_hills
            ):
                break
        self.falling  = True
        self.angle    = random.uniform(0, 360)       # current rotation (visual only)
        self.wobble   = random.uniform(-0.4, 0.4)    # gentle side drift per frame
        self.shape_idx = random.randrange(len(Leaf._SHAPES))
        # Fall colours — warm oranges, reds and golds for high contrast on green grass
        fall_cols = [
            (190,  80, 20),   # burnt orange
            (160,  50, 15),   # deep rust
            (210, 130, 20),   # amber gold
            (180,  60, 10),   # dark orange-red
            (220, 160, 30),   # bright gold
            (150,  40, 20),   # dark red
        ]
        self.col      = random.choice(fall_cols)
        self.col_hi   = tuple(min(255, c + 50) for c in self.col)
        self.col_vein = tuple(max(0, c - 40) for c in self.col)

    def _build_surface(self):
        """Draw the leaf once."""
        S = (LEAF_RADIUS + 4) * 2
        surf = pygame.Surface((S, S), pygame.SRCALPHA)
        cx = cy = S // 2
        circles = Leaf._SHAPES[self.shape_idx]
        # Shadow
        for lcx, lcy, r in circles:
            pygame.draw.circle(surf, (0, 0, 0, 35),
                               (int(cx + lcx + 2), int(cy + lcy + 2)), int(r))
        # Body
        for lcx, lcy, r in circles:
            pygame.draw.circle(surf, self.col, (int(cx + lcx), int(cy + lcy)), int(r))
        # Highlight
        for lcx, lcy, r in circles:
            pygame.draw.circle(surf, self.col_hi,
                               (int(cx + lcx - 1), int(cy + lcy - 1)), max(1, int(r * 0.55)))
        # Central vein
        if circles:
            p0 = circles[0];  p1 = circles[-1]
            pygame.draw.line(surf, self.col_vein,
                             (int(cx + p0[0]), int(cy + p0[1])),
                             (int(cx + p1[0]), int(cy + p1[1])), 1)
        return surf

    def update(self):
        """Drift down until the leaf lands at rest_y."""
        if self.falling:
            self.y       += LEAF_FALL_SPEED
            self.x       += self.wobble
            self.x        = max(LEAF_RADIUS + 80, min(MAP_W - LEAF_RADIUS - 80, self.x))
            self.angle   += 0.6
            if self.y >= self.rest_y:
                self.y      = self.rest_y
                self.falling = False

    def push_away(self, entity_list):
        """Push any entity overlapping this leaf out of it.
        For wanderers: redirect their target away from the leaf.
        For goal-directed ants: set a temporary detour target beside the leaf
        so the ant routes around it rather than oscillating through it."""
        BUFFER = LEAF_RADIUS + 8   # larger buffer prevents fast ants entering leaf interior
        STEER  = LEAF_RADIUS * 3.0  # how far to redirect wandering targets away from leaf
        # Goal-directed states: ant has a fixed destination and must reach it.
        # These get a perpendicular detour waypoint rather than a target redirect,
        # preserving their objective while routing around the leaf.
        GOAL_STATES = {"returning", "carrying_enemy", "lc_delivering", "lc_fetching",
                       "carrying_body", "lc_placing", "gathering", "lc_carrying"}
        for e in entity_list:
            pos = getattr(e, 'pos', None)
            if pos is None: continue
            if getattr(e, '_lc_target_leaf', None) is self:
                continue
            if getattr(e, '_carried_leaf', None) is self:
                continue
            dx = pos.x - self.x
            dy = pos.y - self.y
            dist = math.hypot(dx, dy)
            if dist < BUFFER and dist > 0:
                # Hard push out
                scale = BUFFER / dist
                pos.x = self.x + dx * scale
                pos.y = self.y + dy * scale
                pos.x = max(5, min(MAP_W - 5, pos.x))
                pos.y = max(5, min(MAP_H - 5, pos.y))

                state = getattr(e, 'state', None)
                # Also treat entities that have _detour but no state (e.g. caterpillar)
                has_detour = hasattr(e, '_detour')
                if state in GOAL_STATES or (has_detour and state is None):
                    # All goal states now keep self.target updated to their actual goal.
                    real_tgt = getattr(e, 'target', None)
                    perp = pygame.Vector2(-dy, dx)
                    if perp.length() > 0:
                        perp = perp.normalize()
                    if real_tgt is not None:
                        td = real_tgt - pos
                        if td.dot(perp) < 0:
                            perp = -perp
                    # Flip away from nearby walls
                    MARGIN = LEAF_RADIUS + 20
                    near_left   = pos.x < MARGIN
                    near_right  = pos.x > MAP_W - MARGIN
                    near_top    = pos.y < MARGIN
                    near_bottom = pos.y > MAP_H - MARGIN
                    if (near_left and perp.x < 0) or (near_right and perp.x > 0):
                        perp = pygame.Vector2(-perp.x, -perp.y)
                    if (near_top and perp.y < 0) or (near_bottom and perp.y > 0):
                        perp = pygame.Vector2(-perp.x, -perp.y)
                    e._detour = pygame.Vector2(
                        max(40, min(MAP_W-40, pos.x + perp.x * (LEAF_RADIUS + 28))),
                        max(40, min(MAP_H-40,       pos.y + perp.y * (LEAF_RADIUS + 28)))
                    )
                else:
                    # Wanderers: always redirect target away from the leaf
                    tgt = getattr(e, 'target', None)
                    if tgt is not None:
                        away = pygame.Vector2(dx, dy)
                        if away.length() > 0:
                            away = away.normalize()
                        e.target = pygame.Vector2(
                            max(15, min(MAP_W-15, self.x + away.x * STEER)),
                            max(15, min(MAP_H-15,       self.y + away.y * STEER))
                        )

    def draw(self, surface):
        cx, cy = int(self.x - cam_x), int(self.y - cam_y)
        ar = math.radians(self.angle)
        ca, sa = math.cos(ar), math.sin(ar)
        R = LEAF_RADIUS
        # Oak leaf: central body + alternating lobes along both sides
        # Central spine circles
        for i in range(7):
            t = (i / 6) - 0.5
            along = t * R * 1.5
            r = max(3, int(R * 0.38 * math.sin((i / 6) * math.pi + 0.15) + R * 0.18))
            pygame.draw.circle(surface, self.col,
                               (int(cx + ca*along), int(cy + sa*along)), r)
        # Oak lobes — two center pairs only for a more oval silhouette
        for i, (t, side, lobe_r) in enumerate([
            (-0.10,  1, R*0.24), (-0.10, -1, R*0.22),
            ( 0.15,  1, R*0.23), ( 0.15, -1, R*0.20),
        ]):
            along  = t * R * 1.5
            across = side * R * 0.40
            lx = int(cx + ca*along - sa*across)
            ly = int(cy + sa*along + ca*across)
            pygame.draw.circle(surface, self.col, (lx, ly), max(2, int(lobe_r)))
        # Highlight on lobes
        for i, (t, side, lobe_r) in enumerate([
            (-0.10,  1, R*0.18), (-0.10, -1, R*0.16),
            ( 0.15,  1, R*0.17), ( 0.15, -1, R*0.15),
        ]):
            along  = t * R * 1.5
            across = side * R * 0.42
            lx = int(cx + ca*along - sa*across)
            ly = int(cy + sa*along + ca*across)
            pygame.draw.circle(surface, self.col_hi, (lx, ly), max(1, int(lobe_r)))
        # Central vein
        tip1 = (int(cx - ca*R*0.75), int(cy - sa*R*0.75))
        tip2 = (int(cx + ca*R*0.75), int(cy + sa*R*0.75))
        pygame.draw.line(surface, self.col_vein, tip1, tip2, 2)
        # Side vein stubs
        for t in [-0.3, -0.05, 0.2]:
            vx = int(cx + ca*t*R*1.5)
            vy = int(cy + sa*t*R*1.5)
            for sv in (-1, 1):
                pygame.draw.line(surface, self.col_vein,
                                 (vx, vy),
                                 (int(vx - sa*sv*R*0.3), int(vy + ca*sv*R*0.3)), 1)


# ===========================================================================
# APHID FARM -- placed by the player; produces a unique purple food item
# while at least one aphid farmer is alive. Aphid farmers patrol nearby.
# ===========================================================================
class AphidFarm:
    """Permanent structure placed by the player. Produces food while an aphid
    farmer is alive. Maintains its own stock of honeydew food items displayed
    above the mound; ants collect them like normal food."""

    HONEYDEW_STYLE = ((180, 100, 220), (220, 170, 255), (90, 40, 130))
    MAX_STOCK = 8    # maximum food items on the farm at once

    def __init__(self, x, y):
        self.pos        = pygame.Vector2(x, y)
        self.timer      = APHID_FARM_SPAWN_INTERVAL // 2
        self.farm_foods = []   # Food items sitting on this farm
        self._surf      = self._build_surface().convert_alpha()
        # Pre-compute fixed display positions for up to MAX_STOCK items (arc above mound)
        self._food_slots = []
        for i in range(self.MAX_STOCK):
            angle = math.pi + (i / (self.MAX_STOCK - 1)) * math.pi  # arc from left to right above
            r = APHID_FARM_RADIUS * 0.7
            fx = self.pos.x + math.cos(angle) * r
            fy = self.pos.y + math.sin(angle) * r - APHID_FARM_RADIUS * 0.4
            self._food_slots.append(pygame.Vector2(fx, fy))

    # Library of farm artwork: APHID_FARM_VARIANTS host plants, each drawn once and
    # shared. A farm's variant comes from its position, like the anthill mounds.
    APHID_FARM_VARIANTS = 6
    _lib = {}

    def _build_surface(self):
        """Artwork for this farm's variant (also sets its greyed-out version)."""
        v = ((int(round(self.pos.x)) * 83492791) ^ (int(round(self.pos.y)) * 2971215073)) % self.APHID_FARM_VARIANTS
        if v not in AphidFarm._lib:
            surf = AphidFarm._draw_variant(v).convert_alpha()
            grey = surf.copy()
            _g = pygame.Surface(grey.get_size(), pygame.SRCALPHA); _g.fill((80, 80, 80, 140))
            grey.blit(_g, (0, 0), special_flags=pygame.BLEND_RGBA_MULT)
            AphidFarm._lib[v] = (surf, grey)
        self._grey_surf = AphidFarm._lib[v][1]
        return AphidFarm._lib[v][0]

    @staticmethod
    def _draw_variant(v):
        """A small host plant seen from above: trampled soil patch, 3-6 leaves with
        veins, colonies of aphids along the midribs and glossy honeydew specks.
        Drawn at 2x and smooth-scaled down."""
        rng = random.Random(5101 + v * 7349)
        k  = 2
        R  = APHID_FARM_RADIUS * k
        S  = int(R * 2.5)
        cx = cy = S // 2
        surf = pygame.Surface((S, S), pygame.SRCALPHA)
        # soft shadow + irregular soil / moss patch
        for i in range(5):
            sh = pygame.Surface((S, S), pygame.SRCALPHA)
            pygame.draw.ellipse(sh, (0, 0, 0, 14), (cx - R*1.05 - i*2 + 6, cy - R*0.9 - i*2 + 9, R*2.1 + i*4, R*1.8 + i*4))
            surf.blit(sh, (0, 0))
        soil_h = rng.choice([(96, 74, 46), (88, 70, 44), (104, 80, 50)])
        pts = []
        harm = [(h, rng.uniform(0.03, 0.08), rng.uniform(0, math.tau)) for h in (2, 3, 5)]
        for i in range(48):
            t = i / 48 * math.tau
            r = R * 0.95 * (1 + sum(a * math.sin(h*t + p) for h, a, p in harm))
            pts.append((cx + math.cos(t) * r, cy + math.sin(t) * r * 0.9))
        pygame.draw.polygon(surf, soil_h, pts)
        for _ in range(260):                                      # soil grains + moss tufts
            a = rng.uniform(0, math.tau); d = math.sqrt(rng.random()) * R * 0.92
            x, y = cx + math.cos(a)*d, cy + math.sin(a)*d*0.9
            if rng.random() < 0.22:
                pygame.draw.circle(surf, rng.choice([(70, 120, 50), (84, 136, 58), (62, 108, 44)]), (int(x), int(y)), rng.randint(2, 4))
            else:
                pygame.draw.circle(surf, rng.choice([(120, 94, 60), (76, 58, 36), (110, 86, 54)]), (int(x), int(y)), 1)
        # host plant leaves
        hue = rng.choice([((58, 128, 48), (86, 164, 66), (128, 196, 92)),
                          ((66, 122, 40), (98, 160, 58), (142, 194, 84)),
                          ((50, 118, 64), (74, 152, 88), (120, 190, 120))])
        n_leaves = rng.randint(3, 6)
        base_ang = rng.uniform(0, math.tau)
        leaves = []
        for i in range(n_leaves):
            ang = base_ang + i * math.tau / n_leaves + rng.uniform(-0.35, 0.35)
            ln  = R * rng.uniform(0.74, 1.0)
            wd  = ln * rng.uniform(0.30, 0.42)
            leaves.append((ang, ln, wd))
        def leaf_poly(ang, ln, wd, shrink=1.0):
            """Outline of a plant leaf pointing along ang; shrink < 1 gives the inner part."""
            ux, uy = math.cos(ang), math.sin(ang); px, py = -uy, ux
            poly = []
            for j in range(13):
                t = j / 12
                w = math.sin(math.pi * t) ** 0.8 * wd * 0.5 * shrink
                poly.append((cx + ux*ln*t*shrink + px*w, cy + uy*ln*t*shrink + py*w))
            for j in range(12, -1, -1):
                t = j / 12
                w = math.sin(math.pi * t) ** 0.8 * wd * 0.5 * shrink
                poly.append((cx + ux*ln*t*shrink - px*w, cy + uy*ln*t*shrink - py*w))
            return poly
        for ang, ln, wd in leaves:                                # leaf shadow
            sh = pygame.Surface((S, S), pygame.SRCALPHA)
            pygame.draw.polygon(sh, (0, 0, 0, 50), [(x + 3*k, y + 3*k) for x, y in leaf_poly(ang, ln, wd)])
            surf.blit(sh, (0, 0))
        for ang, ln, wd in leaves:
            pygame.draw.polygon(surf, hue[0], leaf_poly(ang, ln, wd))
            pygame.draw.polygon(surf, hue[1], leaf_poly(ang, ln, wd, 0.86))
            ux, uy = math.cos(ang), math.sin(ang); px, py = -uy, ux
            # midrib and side veins
            pygame.draw.line(surf, hue[2], (cx, cy), (cx + ux*ln*0.92, cy + uy*ln*0.92), k)
            for j in range(1, 5):
                t = j / 5
                bx, by = cx + ux*ln*t, cy + uy*ln*t
                for sgn in (-1, 1):
                    ex = bx + (ux*0.35 + px*sgn*0.6) * wd * 0.55 * math.sin(math.pi*t)
                    ey = by + (uy*0.35 + py*sgn*0.6) * wd * 0.55 * math.sin(math.pi*t)
                    pygame.draw.line(surf, hue[2], (bx, by), (ex, ey), 1)
            # a little leaf damage on some leaves
            if rng.random() < 0.4:
                t = rng.uniform(0.4, 0.8); sgn = rng.choice((-1, 1))
                hx_ = cx + ux*ln*t + px*sgn*wd*0.25; hy_ = cy + uy*ln*t + py*sgn*wd*0.25
                pygame.draw.circle(surf, soil_h, (int(hx_), int(hy_)), int(wd * 0.12))
        # central stem
        pygame.draw.circle(surf, (78, 112, 46), (cx, cy), int(4.5 * k))
        pygame.draw.circle(surf, (108, 150, 66), (cx - k, cy - k), int(2.5 * k))
        # aphid colonies along midribs
        aphid_cols = rng.choice([[(176, 214, 96), (196, 228, 120), (152, 196, 80)],
                                 [(206, 214, 110), (222, 230, 140), (180, 196, 92)],
                                 [(150, 206, 120), (178, 224, 146), (128, 186, 100)]])
        for ang, ln, wd in leaves:
            ux, uy = math.cos(ang), math.sin(ang); px, py = -uy, ux
            for _ in range(rng.randint(4, 9)):
                t = rng.uniform(0.15, 0.8); off = rng.uniform(-0.22, 0.22) * wd
                ax, ay = cx + ux*ln*t + px*off, cy + uy*ln*t + py*off
                a_ang = ang + rng.uniform(-0.6, 0.6) + (math.pi if rng.random() < 0.5 else 0)
                al, aw = rng.uniform(3.0, 4.0) * k, rng.uniform(2.0, 2.7) * k
                body = pygame.Surface((int(al*2)+2, int(al*2)+2), pygame.SRCALPHA)
                bc = body.get_width() // 2
                col = rng.choice(aphid_cols)
                pygame.draw.ellipse(body, (40, 70, 30, 120), (bc - al/2 + 1, bc - aw/2 + 1, al, aw))
                pygame.draw.ellipse(body, col, (bc - al/2, bc - aw/2, al, aw))
                pygame.draw.circle(body, tuple(min(255, c + 30) for c in col), (int(bc - al*0.12), int(bc - aw*0.15)), max(1, int(aw*0.22)))
                pygame.draw.circle(body, (40, 50, 30), (int(bc + al*0.42), bc), max(1, k // 2 + 0))  # head
                body = pygame.transform.rotate(body, -math.degrees(a_ang))
                surf.blit(body, (int(ax - body.get_width()/2), int(ay - body.get_height()/2)))
        # glossy honeydew specks
        for _ in range(rng.randint(8, 14)):
            a = rng.uniform(0, math.tau); d = rng.uniform(0.2, 0.85) * R
            x, y = cx + math.cos(a)*d, cy + math.sin(a)*d*0.9
            pygame.draw.circle(surf, (200, 150, 230), (int(x), int(y)), k + 1)
            pygame.draw.circle(surf, (245, 225, 255), (int(x - k*0.5), int(y - k*0.5)), max(1, k // 2))
        return pygame.transform.smoothscale(surf, (S // k, S // k))

    def _make_food(self, slot_pos):
        """Create a honeydew Food item at a given slot position."""
        f = Food.__new__(Food)
        f.pos       = pygame.Vector2(slot_pos)
        f._style    = AphidFarm.HONEYDEW_STYLE
        f._rng_seed = random.randint(0, 99999)
        f._surf     = f._build_surface()
        return f

    def update(self, foods, has_aphid_farmer):
        """Restock honeydew food only while at least one aphid farmer is alive.
        Farm foods that have been collected (removed from foods list) are cleared
        from farm_foods too."""
        # Sync: remove any farm food that was already eaten (removed from global foods)
        self.farm_foods = [f for f in self.farm_foods if f in foods]

        if not has_aphid_farmer:
            return

        self.timer -= 1
        if self.timer <= 0 and len(self.farm_foods) < self.MAX_STOCK:
            self.timer = APHID_FARM_SPAWN_INTERVAL + random.randint(-30, 30)
            # Use the first unoccupied slot (any item may have been collected)
            occupied = {(f.pos.x, f.pos.y) for f in self.farm_foods}
            slot = next(p for p in self._food_slots if (p.x, p.y) not in occupied)
            new_food = self._make_food(slot)
            self.farm_foods.append(new_food)
            foods.append(new_food)

    def push_away_entities(self, entity_list):
        """Push entities outside the farm radius on placement."""
        for e in entity_list:
            if hasattr(e, 'pos'):
                dx = e.pos.x - self.pos.x
                dy = e.pos.y - self.pos.y
                dist = math.hypot(dx, dy)
                if dist < APHID_FARM_RADIUS and dist > 0:
                    scale = (APHID_FARM_RADIUS + 2) / dist
                    e.pos.x = self.pos.x + dx * scale
                    e.pos.y = self.pos.y + dy * scale
                    e.pos.x = max(5, min(MAP_W - 5, e.pos.x))
                    e.pos.y = max(5, min(MAP_H - 5, e.pos.y))
            elif hasattr(e, 'x') and hasattr(e, 'y'):
                dx = e.x - self.pos.x
                dy = e.y - self.pos.y
                dist = math.hypot(dx, dy)
                if dist < APHID_FARM_RADIUS and dist > 0:
                    scale = (APHID_FARM_RADIUS + 2) / dist
                    e.x = self.pos.x + dx * scale
                    e.y = self.pos.y + dy * scale
                    e.x = max(5, min(MAP_W - 5, e.x))
                    e.y = max(5, min(MAP_H - 5, e.y))

    def draw(self, surface, has_farmer=True):
        """Draw the farm and its honeydew (greyed out and empty with no Aphid Farmer)."""
        # Draw the mound — grey tint when no aphid farmer is tending it
        if has_farmer:
            surface.blit(self._surf, (int(self.pos.x - cam_x) - self._surf.get_width()//2,
                                       int(self.pos.y - cam_y) - self._surf.get_height()//2))
        else:
            # Greyed-out version (cached alongside the colour artwork)
            _gs = getattr(self, "_grey_surf", None) or self._surf
            surface.blit(_gs, (int(self.pos.x - cam_x) - _gs.get_width()//2,
                                int(self.pos.y - cam_y) - _gs.get_height()//2))
        # Only draw food when farmer is alive
        if has_farmer:
            for f in self.farm_foods:
                f.draw(surface)


# ===========================================================================
# BIRD — a large junco that flies in occasionally to eat corpses.
# Hops from corpse to corpse, eating every dead ant, beetle and caterpillar
# within BIRD_EAT_RADIUS at each stop.
# Has unlimited health; all ants and enemies flee from it.
# Enters from a random screen edge, wanders eating, then exits.
# ===========================================================================
class Bird:
    """A visiting junco: enters from a map edge, hops between corpses eating
    them, then leaves. It can't be hurt, and ants and enemies flee from it."""
    # (body_dark, body_light, belly, beak)
    STYLES = [
        ((50, 50, 65),   (90, 90, 110),  (220, 210, 200), (80, 60, 40)),   # dark-eyed junco
        ((100, 60, 30),  (160, 110, 60), (220, 200, 170), (70, 50, 25)),   # house finch brown
        ((55, 55, 70),   (100, 95, 115), (200, 195, 185), (75, 55, 35)),   # slate junco
    ]

    def __init__(self):
        self.alive      = True
        self._style     = random.choice(Bird.STYLES)
        edge = random.choice(('top','bottom','left','right'))
        self._entry_edge = edge
        if   edge == 'top':    self.pos = pygame.Vector2(random.randint(100,MAP_W-100), -60)
        elif edge == 'bottom': self.pos = pygame.Vector2(random.randint(100,MAP_W-100), MAP_H+60)
        elif edge == 'left':   self.pos = pygame.Vector2(-60, random.randint(100,MAP_H-100))
        else:                  self.pos = pygame.Vector2(MAP_W+60, random.randint(100,MAP_H-100))
        self.target      = pygame.Vector2(random.randint(150,MAP_W-150),
                                          random.randint(150,MAP_H-150))
        self.angle       = 0.0
        self.hop_phase   = 0.0
        self.peck_timer  = 0
        self.visit_timer = random.randint(468, 702)  # +30% longer visit (was 360-540)
        self.state       = "entering"

    def _pick_target(self, dead_ants, dead_enemies):
        """Nearest corpse it can eat, or a random spot if there are none."""
        targets = []
        for da in dead_ants:
            targets.append((self.pos.distance_to(da.pos), pygame.Vector2(da.pos)))
        for de in dead_enemies:
            if de.type in ("beetle","caterpillar"):
                targets.append((self.pos.distance_to(de.pos), pygame.Vector2(de.pos)))
        if targets:
            targets.sort(key=lambda x: x[0])
            return targets[0][1]
        return pygame.Vector2(random.randint(100,MAP_W-100),
                              random.randint(100,MAP_H-100))

    def _start_exit(self):
        """Head for the map edge opposite the one it came in by."""
        opp = {'top':'bottom','bottom':'top','left':'right','right':'left'}
        edge = opp.get(self._entry_edge, random.choice(('top','bottom','left','right')))
        if   edge == 'top':    self.target = pygame.Vector2(self.pos.x, -80)
        elif edge == 'bottom': self.target = pygame.Vector2(self.pos.x, MAP_H+80)
        elif edge == 'left':   self.target = pygame.Vector2(-80, self.pos.y)
        else:                  self.target = pygame.Vector2(MAP_W+80, self.pos.y)
        self.state = "exiting"

    def update(self, dead_ants, dead_enemies):
        """Move toward the target, peck at corpses, and leave when the visit is over."""
        if not self.alive: return
        self.hop_phase += 0.18

        # While pecking: count down, eat what's in reach on the last frame, then move on
        if self.peck_timer > 0:
            self.peck_timer -= 1
            if self.peck_timer == 0:   # eat on the last frame of the peck
                # Eat ALL corpses within radius — birds are voracious
                _EAT_LIMIT = 30  # max corpses per peck (prevent O(n) lag on huge piles)
                _eaten = 0
                for de in dead_enemies[:]:
                    if _eaten >= _EAT_LIMIT: break
                    if de.type in ("beetle","caterpillar") and self.pos.distance_to(de.pos) < BIRD_EAT_RADIUS:
                        dead_enemies.remove(de); _eaten += 1
                for da in dead_ants[:]:
                    if _eaten >= _EAT_LIMIT: break
                    if self.pos.distance_to(da.pos) < BIRD_EAT_RADIUS:
                        dead_ants.remove(da); _eaten += 1
                # Now pick the next target and hop to it
                self.target = self._pick_target(dead_ants, dead_enemies)
            return

        if self.state == "entering":
            diff = self.target - self.pos
            if diff.length() > 5:
                move = diff.normalize() * BIRD_SPEED * 2
                self.pos += move
                self.angle = math.degrees(math.atan2(move.y, move.x))
            else:
                self.state = "foraging"
                self.target = self._pick_target(dead_ants, dead_enemies)

        elif self.state == "foraging":
            self.visit_timer -= 1
            if self.visit_timer <= 0:
                self._start_exit()
                return
            diff = self.target - self.pos
            if diff.length() < 20:
                # Arrived — peck, then pick next target AFTER eating
                self.peck_timer = random.randint(5, 9)
                # Next target is picked when peck_timer reaches 0 (after eating)
            else:
                move = diff.normalize() * BIRD_SPEED
                self.pos += move
                self.angle = math.degrees(math.atan2(move.y, move.x))

        elif self.state == "exiting":
            diff = self.target - self.pos
            if diff.length() > 2:
                move = diff.normalize() * BIRD_SPEED * 2.5
                self.pos += move
                self.angle = math.degrees(math.atan2(move.y, move.x))
            if (self.pos.x < -50 or self.pos.x > MAP_W+50 or
                    self.pos.y < -50 or self.pos.y > MAP_H+50):
                self.alive = False

    def draw(self, surface):
        if not self.alive: return
        cx, cy = int(self.pos.x - cam_x), int(self.pos.y - cam_y)
        S = 4

        HOOD  = (22, 22, 28)
        BACK  = (140, 75, 35)
        BELLY = (230, 195, 155)
        BEAK  = (210, 200, 185)
        LEG   = (200, 110, 60)

        ar = math.radians(self.angle)
        ca, sa = math.cos(ar), math.sin(ar)
        is_hopping = (self.state == "foraging")
        bob = int(abs(math.sin(self.hop_phase * 2)) * 3 * S) if is_hopping else 0

        if fast_graphics:
            # Minimal: body oval, hood circle, beak, legs
            pygame.draw.ellipse(surface, BACK,  (cx - 8*S, cy - 5*S + bob, 16*S, 11*S))
            pygame.draw.ellipse(surface, BELLY, (cx - 6*S, cy + bob, 13*S, 7*S))
            hx = int(cx + ca*8*S); hy = int(cy + sa*8*S + bob)
            pygame.draw.circle(surface, HOOD, (hx, hy), 5*S)
            # Beak
            bk_r = (hx+int(ca*4*S), hy+int(sa*4*S))
            bk_t = (hx+int(ca*8*S), hy+int(sa*8*S))
            bk_d = (hx+int(ca*5*S)-int(sa*S), hy+int(sa*5*S)+int(ca*S))
            pygame.draw.polygon(surface, BEAK, [bk_r, bk_t, bk_d])
            # Legs
            for lside in (-1, 1):
                lx = cx + lside*3*S; ly = cy + 5*S + bob
                pygame.draw.line(surface, LEG, (lx,ly), (lx, ly+3*S), max(1,S))
                pygame.draw.line(surface, LEG, (lx,ly+3*S), (lx+lside*2*S, ly+4*S), max(1,S))
            return

        # Dark-eyed junco colours from reference photo:
        HOOD    = (22, 22, 28)       # jet black hood (head + upper breast)
        BACK    = (140, 75, 35)      # warm rusty-orange/cinnamon back
        WING    = (115, 60, 28)      # slightly darker wing panel
        WING_HI = (170, 100, 50)     # lighter feather edge highlights
        BELLY   = (230, 195, 155)    # warm creamy-white belly/flanks
        BEAK    = (210, 200, 185)    # pale horn-coloured conical beak
        BEAK_LO = (180, 165, 150)    # slightly darker lower mandible
        LEG     = (200, 110, 60)     # orange-pink legs

        ar = math.radians(self.angle)
        ca, sa = math.cos(ar), math.sin(ar)

        is_hopping = (self.state == "foraging")
        is_pecking = (self.peck_timer > 0)

        # ── Animations ────────────────────────────────────────────────────────
        # Body bob: sharp bounce when hopping (lands hard, lifts smoothly)
        hop_t = abs(math.sin(self.hop_phase * 2))
        bob = int(hop_t * 4 * S) if is_hopping else 0

        # Head bob: slightly out of phase with body — nods as it hops
        head_nod = int(math.sin(self.hop_phase * 2 + 0.5) * 1.5 * S) if is_hopping else 0

        # Beak open/close: oscillates while foraging or pecking
        # Opens quickly then snaps shut
        if is_pecking:
            beak_open = max(0.0, math.sin(self.hop_phase * 8))  # rapid chatter while pecking
        elif is_hopping:
            beak_open = max(0.0, math.sin(self.hop_phase * 1.5) * 0.4)  # gentle chirp while hopping
        else:
            beak_open = 0.0
        beak_gap = int(beak_open * 2.5 * S)  # pixels the lower mandible drops

        # Wing flick: small shrug on every other hop peak
        wing_flick = int(abs(math.sin(self.hop_phase)) * 1.5 * S) if is_hopping else 0

        # Tail wag: horizontal fan wag — alternates left/right
        tail_wag = math.sin(self.hop_phase * 1.8) * 0.6 * S if is_hopping else 0

        # Peck drop: whole body tips forward when pecking
        peck_drop = int(3*S * abs(math.sin(self.hop_phase*4))) if is_pecking else 0

        # ── Tail — dark, before body so it sits behind ────────────────────────
        for t_off in (-2, -1, 0, 1, 2):
            tx2 = int(cx - ca*11*S - sa*(t_off*2*S + tail_wag))
            ty2 = int(cy - sa*11*S + ca*(t_off*2*S + tail_wag) + bob)
            col = (80, 80, 90) if abs(t_off) == 2 else HOOD
            pygame.draw.line(surface, col, (cx, cy+bob), (tx2, ty2), max(1, S))

        # ── Body — large plump oval ───────────────────────────────────────────
        pygame.draw.ellipse(surface, BACK,  (cx - 8*S, cy - 5*S + bob,           16*S, 11*S))
        pygame.draw.ellipse(surface, BELLY, (cx - 6*S, cy + bob,                  13*S,  7*S))
        pygame.draw.ellipse(surface, HOOD,  (cx + 2*S, cy - 4*S + bob,             8*S,  7*S))

        # ── Wing panel — lifts slightly on wing flick ────────────────────────
        pygame.draw.ellipse(surface, WING,    (cx - 7*S, cy - 4*S + bob - wing_flick, 11*S, 6*S))
        for i in range(5):
            fx = cx - 6*S + i*2*S
            fy = cy - 2*S + bob - wing_flick
            pygame.draw.ellipse(surface, WING_HI, (fx, fy, 3*S, 2*S))

        # ── Head — nods independently of body ────────────────────────────────
        hx = int(cx + ca*8*S)
        hy = int(cy + sa*8*S + bob + head_nod + peck_drop)
        pygame.draw.circle(surface, HOOD, (hx, hy), 5*S)

        # ── Eye ───────────────────────────────────────────────────────────────
        ex = int(hx + ca*2*S - sa*2*S)
        ey = int(hy + sa*2*S + ca*2*S)
        pygame.draw.circle(surface, (55, 35, 20),  (ex, ey), max(1, int(1.8*S)))
        pygame.draw.circle(surface, (15, 10, 10),  (ex, ey), max(1, S))
        pygame.draw.circle(surface, (255,255,255), (ex - max(1,S//2), ey - max(1,S//2)), max(1, S//2))

        # ── Beak — upper + lower mandibles open/close ────────────────────────
        # Upper mandible (fixed relative to head)
        bk_root  = (hx + int(ca*4*S),              hy + int(sa*4*S))
        bk_tip   = (hx + int(ca*8*S),              hy + int(sa*8*S))
        bk_ridge = (hx + int(ca*5*S) - int(sa*S),  hy + int(sa*5*S) + int(ca*S))
        pygame.draw.polygon(surface, BEAK, [bk_root, bk_tip, bk_ridge])
        # Lower mandible — drops by beak_gap
        if beak_gap > 0:
            bk_lo_root  = (hx + int(ca*4*S),             hy + int(sa*4*S) + beak_gap)
            bk_lo_tip   = (hx + int(ca*7*S),             hy + int(sa*7*S) + beak_gap)
            bk_lo_ridge = (hx + int(ca*5*S) + int(sa*S), hy + int(sa*5*S) - int(ca*S) + beak_gap)
            pygame.draw.polygon(surface, BEAK_LO, [bk_lo_root, bk_lo_tip, bk_lo_ridge])

        # ── Legs — alternate lift when hopping ────────────────────────────────
        for lside in (-1, 1):
            lx = cx + lside*3*S
            ly = cy + 5*S + bob
            # Alternate each leg out of phase
            phase_offset = 0 if lside == 1 else math.pi
            foot_lift = int(S * max(0, math.sin(self.hop_phase*2 + phase_offset))) if is_hopping else 0
            pygame.draw.line(surface, LEG, (lx, ly - foot_lift), (lx, ly + 3*S - foot_lift), max(1, S))
            for toe in (1, -1):
                pygame.draw.line(surface, LEG,
                                 (lx, ly + 3*S - foot_lift),
                                 (lx + lside*S + toe*S, ly + 3*S - foot_lift + S),
                                 max(1, S))


# ===========================================================================
# DEAD ENEMY -- corpse left when a beetle, caterpillar, or lizard is killed.
# Scavenger-line ants retrieve these for a food bonus.
# Lizard corpses give a much larger food reward.
# ===========================================================================
class DeadEnemy:
    """Corpse left when a beetle, caterpillar, lizard or enemy ant is killed.
    Scavengers collect these for bonus food."""
    def __init__(self, x, y, enemy_type, size_mult=1.0):
        self.pos = pygame.Vector2(x, y)
        self.type = enemy_type
        self.being_carried = False
        self.death_timer = 0
        self.angle = random.uniform(0, 360)
        self.size_mult = size_mult

        # Food value scales with enemy type and size (larger/harder enemies = more food)
        if self.type == "lizard":
            # Lizard: base 600, scales strongly with size (health-scaled at spawn)
            self.food_value = int(ENEMY_FOOD_VALUE * 15 * (size_mult ** 1.5))
        elif self.type == "caterpillar":
            # Caterpillar: base ~40, scales with size
            self.food_value = int(ENEMY_FOOD_VALUE * 1.5 * (size_mult ** 1.2))
        elif self.type == "enemy_ant":
            self.food_value = 6  # small flat reward for killing an enemy ant
        else:
            # Beetle: base ~40, scales with size
            self.food_value = int(ENEMY_FOOD_VALUE * (size_mult ** 1.2))

    def draw(self, surface):
        cx, cy = int(self.pos.x - cam_x), int(self.pos.y - cam_y)
        ar = math.radians(self.angle)
        ca, sa = math.cos(ar), math.sin(ar)
        perp_x, perp_y = -sa, ca

        if self.type == "beetle":
            pygame.draw.circle(surface, (60, 40, 40), (cx, cy), max(1, int(8 * self.size_mult)))
            pygame.draw.circle(surface, (40, 20, 20), (int(cx+ca*4*self.size_mult), int(cy+sa*4*self.size_mult)), max(1, int(5 * self.size_mult)))
        elif self.type == "caterpillar":
            for i in range(5):
                offset = 5 * (i - 2) * self.size_mult
                seg_x = int(cx - ca * offset)
                seg_y = int(cy - sa * offset)
                pygame.draw.circle(surface, (50, 60, 40), (seg_x, seg_y), max(1, int(4 * self.size_mult)))
        elif self.type == "enemy_ant":
            # Dead ant corpse — same scale as a living enemy ant
            _esz = 1.8
            _ecol = (55, 18, 18)   # dark reddish-brown
            pygame.draw.circle(surface, _ecol,
                               (int(cx - ca * 5 * _esz), int(cy - sa * 5 * _esz)),
                               max(1, int(4 * _esz)))  # abdomen
            pygame.draw.circle(surface, _ecol, (cx, cy), max(1, int(2.5 * _esz)))  # thorax
            pygame.draw.circle(surface, _ecol,
                               (int(cx + ca * 5 * _esz), int(cy + sa * 5 * _esz)),
                               max(1, int(3 * _esz)))  # head
            for _ls in (-1, 1):
                pygame.draw.line(surface, _ecol,
                                 (cx, cy),
                                 (int(cx + perp_x * 5 * _ls), int(cy + perp_y * 5 * _ls)), 1)
        elif self.type == "lizard":
            size = self.size_mult * 0.5
            tail_end_x = cx - ca * 30 * size
            tail_end_y = cy - sa * 30 * size
            pygame.draw.polygon(surface, (40, 50, 30), [
                (cx + perp_x * 8 * size, cy + perp_y * 8 * size),
                (cx - perp_x * 8 * size, cy - perp_y * 8 * size),
                (tail_end_x, tail_end_y)
            ])
            pygame.draw.circle(surface, (50, 60, 40), (cx, cy), int(16 * size))
            pygame.draw.circle(surface, (50, 60, 40), (int(cx + ca*10*size), int(cy + sa*10*size)), int(14 * size))
            pygame.draw.circle(surface, (50, 60, 40), (int(cx - ca*10*size), int(cy - sa*10*size)), int(12 * size))
            hx, hy = cx + ca * 22 * size, cy + sa * 22 * size
            pygame.draw.circle(surface, (40, 50, 30), (int(hx), int(hy)), int(10 * size))

# ===========================================================================
# LIZARD -- late-game boss enemy
# Hunts ants, uses smooth rotation, flicks its tongue on attack.
# ===========================================================================
class Lizard:
    """Late-game boss. Eats ants, beetles and enemy ants but keeps away from the
    player's anthills. Health, damage and speed scale with the threat level."""
    def __init__(self, diff_mult=1.0):
        edge = random.choice(('top','bottom','left','right'))
        if   edge == 'top':    x,y = random.randint(20,MAP_W-20), -20
        elif edge == 'bottom': x,y = random.randint(20,MAP_W-20), MAP_H+20
        elif edge == 'left':   x,y = -20, random.randint(20,MAP_H-20)
        else:                  x,y = MAP_W+20, random.randint(20,MAP_H-20)
        self.pos            = pygame.Vector2(x, y)
        self.target         = pygame.Vector2(MAP_W//2, MAP_H//2)
        self.max_health     = LIZARD_MAX_HEALTH * diff_mult
        self.health         = self.max_health
        self.damage         = LIZARD_DAMAGE * diff_mult
        self.speed          = LIZARD_SPEED + (diff_mult - 1.0) * 0.1
        self.alive          = True
        self.attack_timer   = 0
        self.wander_timer   = 0
        self.angle          = random.uniform(0, 360)
        self.leg_phase      = 0.0
        self.tongue_timer   = 0
        self.tail_phase     = random.uniform(0, math.pi * 2)

    def update(self, ants, game_stats):
        """Chase the nearest prey within 250 px (or wander), turning gradually, and bite."""
        if not self.alive: return
        if not fast_graphics:
            self.leg_phase  += 0.08
            self.tail_phase += 0.04
        self.tongue_timer  = max(0, self.tongue_timer - 1)
        self.attack_timer  = max(0, self.attack_timer-1)

        # Prey: player ants, beetles and enemy ants — the lizard eats whatever is nearest
        _prey = [p for p in ants if p.alive]
        _prey += [p for p in beetles if p.alive]
        _prey += [p for p in enemy_ants if p.alive]
        nearest_ant, nearest_ant_dist = None, 999999
        for a in _prey:
            d = self.pos.distance_to(a.pos)
            if d < nearest_ant_dist: nearest_ant_dist, nearest_ant = d, a

        if nearest_ant and nearest_ant_dist <= 250:
            # Don't chase ants that are very close to an anthill — avoids camping the nest
            _prey_near_hill = anthills and any(
                nearest_ant.pos.distance_to(_ah.pos) < 120 for _ah in anthills
            )
            if not _prey_near_hill:
                self.target = nearest_ant.pos
            else:
                # Pick a different target — next nearest prey not near an anthill
                for a in sorted(_prey, key=lambda a: self.pos.distance_to(a.pos)):
                    if not a.alive: continue
                    _a_near_hill = anthills and any(
                        a.pos.distance_to(_ah.pos) < 120 for _ah in anthills
                    )
                    if not _a_near_hill and self.pos.distance_to(a.pos) <= 250:
                        self.target = a.pos
                        break
        else:
            if self.pos.distance_to(self.target) < 20 or self.wander_timer <= 0:
                # Pick wander target away from anthills
                for _ in range(10):
                    tx = self.pos.x + random.uniform(-150, 150)
                    ty = self.pos.y + random.uniform(-150, 150)
                    tx = max(20, min(MAP_W-20, tx))
                    ty = max(20, min(MAP_H-20, ty))
                    _wander_near_hill = anthills and any(
                        math.hypot(tx - _ah.pos.x, ty - _ah.pos.y) < 150 for _ah in anthills
                    )
                    if not _wander_near_hill:
                        break
                self.target = pygame.Vector2(tx, ty)
                self.wander_timer = random.randint(120, 300)
            self.wander_timer -= 1

        # Track cumulative rotation budget — lizards commit to directions, not spinners
        if not hasattr(self, "_rot_budget"):
            self._rot_budget = 60.0   # degrees available per 60-frame window
            self._rot_frame  = 0
        self._rot_frame += 1
        if self._rot_frame >= 60:
            self._rot_budget = 60.0   # replenish each second
            self._rot_frame  = 0

        move_dir = pygame.Vector2(0, 0)
        if self.pos.distance_to(self.target) > 2:
            move_dir = (self.target - self.pos).normalize()
            target_angle = math.degrees(math.atan2(move_dir.y, move_dir.x))
            angle_diff = (target_angle - self.angle + 180) % 360 - 180
            # Per-frame cap: max 1.5° per frame regardless of distance
            _frame_turn = max(-1.5, min(1.5, angle_diff))
            # Cumulative cap: cannot spend more rotation than budget allows
            _frame_turn = max(-self._rot_budget, min(self._rot_budget, _frame_turn))
            self._rot_budget -= abs(_frame_turn)
            self.angle += _frame_turn

        # Stuck detection: if lizard hasn't moved far in 90 frames, pick a new target
        if not hasattr(self, '_pos_90_ago'):
            self._pos_90_ago = pygame.Vector2(self.pos)
            self._pos_check_timer = 0
            self._circle_break_timer = 0
        self._pos_check_timer += 1
        self._circle_break_timer = max(0, self._circle_break_timer - 1)
        if self._pos_check_timer >= 90:
            _dist_moved = self.pos.distance_to(self._pos_90_ago)
            if _dist_moved < 40 and self._circle_break_timer == 0:
                # Barely moved — break out by picking a target well away
                _break_angle = math.radians(random.uniform(0, 360))
                self.target = pygame.Vector2(
                    max(20, min(MAP_W-20, self.pos.x + math.cos(_break_angle) * 250)),
                    max(20, min(MAP_H-20, self.pos.y + math.sin(_break_angle) * 250))
                )
                self.wander_timer = random.randint(60, 120)
                self._circle_break_timer = 120
            self._pos_90_ago = pygame.Vector2(self.pos)
            self._pos_check_timer = 0

        # Repulse away from anthills — prevents lizard from camping the nest entrance
        for _ah in anthills:
            _ah_dist = self.pos.distance_to(_ah.pos)
            if _ah_dist < 150 and _ah_dist > 0:
                _repulse = (self.pos - _ah.pos).normalize() * (150 - _ah_dist) * 0.15
                move_dir += _repulse
                if move_dir.length() > 0:
                    move_dir = move_dir.normalize()

        ar = math.radians(self.angle)
        actual_move_dir = pygame.Vector2(math.cos(ar), math.sin(ar))
        self.pos += actual_move_dir * self.speed

        self.pos.x = max(10, min(MAP_W-10, self.pos.x))
        self.pos.y = max(10, min(MAP_H-10,       self.pos.y))

        if self.attack_timer == 0:
            for a in _prey:
                if a.alive and self.pos.distance_to(a.pos) < LIZARD_ATTACK_RANGE:
                    if isinstance(a, Beetle):
                        # eaten by the lizard — not counted as a player kill
                        a.health -= self.damage
                        if a.health <= 0:
                            a.alive = False
                            play_sound(sfx_enemy_die)
                    elif isinstance(a, EnemyAnt):
                        a.take_damage(self.damage)   # no game_stats → no player score
                    else:
                        a.health -= self.damage
                    self.attack_timer = LIZARD_ATTACK_COOLDOWN
                    self.tongue_timer = 25
                    break

    def take_damage(self, dmg, game_stats):
        """Lose health; dies at 0. The main loop leaves the corpse."""
        self.health -= dmg
        if self.health <= 0:
            self.alive = False
            play_sound(sfx_lizard_kill)

    def draw(self, surface):
        if not self.alive: return
        cx, cy = int(self.pos.x - cam_x), int(self.pos.y - cam_y)
        ar     = math.radians(self.angle)
        ca, sa = math.cos(ar), math.sin(ar)
        px, py = -sa, ca

        size = math.sqrt(self.max_health / LIZARD_MAX_HEALTH) * 1.4

        # Clean anole green — uniform, no busy patterning
        SKIN      = ( 30, 155,  25)   # vivid anole green
        SKIN_DARK = ( 18,  95,  15)   # darker underside/limbs
        BELLY     = (120, 200,  70)   # pale-yellow belly
        EYE_PUP   = (  5,   5,   5)
        TONGUE    = (220,  50,  80)

        # Fast mode: body + head + static legs + static tail + eyes + tongue stub
        if fast_graphics:
            # Static tail — 5 segments tapering back
            for i in range(1, 6):
                t = i / 5
                sx = int(cx - ca * 12 * size - ca * 30 * size * t)
                sy = int(cy - sa * 12 * size - sa * 30 * size * t)
                seg_r = max(1, int((4.5 - 3.5 * t) * size))
                pygame.draw.circle(surface, (20, int(155 - 80*t), 15), (sx, sy), seg_r)
            # Static legs at neutral splay position
            for l_along, l_side, l_fwd in [(5,1,3.0),(5,-1,-3.0),(-7,1,3.0),(-7,-1,-3.0)]:
                sh_x = int(cx + ca*l_along*size + px*6*l_side*size)
                sh_y = int(cy + sa*l_along*size + py*6*l_side*size)
                el_x = int(sh_x + px*8*l_side*size + ca*l_fwd*size)
                el_y = int(sh_y + py*8*l_side*size + sa*l_fwd*size)
                wr_x = int(el_x - ca*4*size + px*3*l_side*size)
                wr_y = int(el_y - sa*4*size + py*3*l_side*size)
                pygame.draw.line(surface, SKIN_DARK, (sh_x,sh_y), (el_x,el_y), max(1, int(2.0*size)))
                pygame.draw.line(surface, SKIN_DARK, (el_x,el_y), (wr_x,wr_y), max(1, int(1.6*size)))
            # Body
            for b_off, b_r in [(-10,5.0),(-6,6.5),(-1,7.5),(5,6.8),(10,5.5),(15,4.0)]:
                pygame.draw.circle(surface, SKIN, (int(cx+ca*b_off*size), int(cy+sa*b_off*size)), int(b_r*size))
            # Head
            head_base_x = int(cx + ca*17*size)
            head_base_y = int(cy + sa*17*size)
            for h_off, h_r in [(0,7.0),(5,5.5),(9,4.0),(13,2.5),(16,1.5)]:
                hx2=int(head_base_x+ca*h_off*size); hy2=int(head_base_y+sa*h_off*size)
                pygame.draw.circle(surface, SKIN, (hx2,hy2), int(h_r*size))
            # Eyes — small black dots on widest part of head
            for s in (-1, 1):
                ex2 = int(head_base_x + ca*1*size + px*6.5*s*size)
                ey2 = int(head_base_y + sa*1*size + py*6.5*s*size)
                pygame.draw.circle(surface, (10, 10, 10), (ex2, ey2), max(1, int(2.5*size)))
            # Static tongue stub
            snout_x = int(head_base_x + ca*18*size)
            snout_y = int(head_base_y + sa*18*size)
            tx2 = int(snout_x + ca*8*size)
            ty2 = int(snout_y + sa*8*size)
            pygame.draw.line(surface, TONGUE, (snout_x,snout_y), (tx2,ty2), max(1, int(1.5*size)))
            for fs in (-1, 1):
                fx = int(tx2 + ca*3*size + px*3*size*fs)
                fy = int(ty2 + sa*3*size + py*3*size*fs)
                pygame.draw.line(surface, TONGUE, (tx2,ty2), (fx,fy), max(1, int(1.2*size)))
            # Health bar
            bw=int(60*size); bx2=cx-bw//2; by2=cy-int(38*size)
            pygame.draw.rect(surface,(80,0,0),(bx2,by2,bw,6))
            pygame.draw.rect(surface,(80,220,80),(bx2,by2,int((self.health/self.max_health)*bw),6))
            return

        # ── LONG TAPERED TAIL ─────────────────────────────────────────────────
        # Anoles have a tail ~1.5× body length, very thin at the tip
        tail_origin_x = cx - ca * 12 * size
        tail_origin_y = cy - sa * 12 * size
        n_seg    = 18
        tail_len = 45 * size
        for i in range(1, n_seg + 1):
            t     = i / n_seg
            # Gentle lazy S-curve driven by tail_phase
            curl  = math.sin(self.tail_phase + t * math.pi * 1.2) * 8 * size * t
            sx    = int(tail_origin_x - ca * tail_len * t + px * curl)
            sy    = int(tail_origin_y - sa * tail_len * t + py * curl)
            seg_r = max(1, int((4.5 - 3.8 * t) * size))
            # Tail is same green, slightly darker at tip
            gv    = int(155 - 80 * t)
            pygame.draw.circle(surface, (20, gv, 15), (sx, sy), seg_r)

        # ── ELONGATED BODY ────────────────────────────────────────────────────
        # Anole body: slim, long — wider at shoulders, tapers toward tail
        # Profile: (offset along body axis, radius)
        body_segs = [
            (-10, 5.0),   # rear haunches
            ( -6, 6.5),
            ( -1, 7.5),   # widest — shoulder region
            (  5, 6.8),
            ( 10, 5.5),
            ( 15, 4.0),   # neck narrows
        ]
        for b_off, b_r in body_segs:
            bx = int(cx + ca * b_off * size)
            by = int(cy + sa * b_off * size)
            pygame.draw.circle(surface, SKIN, (bx, by), int(b_r * size))
        # Belly highlight — only along ventral midline
        for b_off, b_r in body_segs:
            bx = int(cx + ca * b_off * size)
            by = int(cy + sa * b_off * size)
            pygame.draw.circle(surface, BELLY, (bx, by), max(1, int(b_r * size * 0.38)))

        # ── FOUR THIN SPLAYED LEGS ────────────────────────────────────────────
        # Anole legs: long, thin, horizontal splay, bent at elbow/knee
        # Front legs attach near shoulder (b_off ~0), rear near haunches (b_off ~-8)
        # (attach_along, side, elbow_fwd, phase_offset)
        leg_defs = [
            ( 5,  1,  3.0, 0.0),      # front-right
            ( 5, -1, -3.0, math.pi),  # front-left
            (-7,  1,  3.0, math.pi),  # rear-right
            (-7, -1, -3.0, 0.0),      # rear-left
        ]
        for l_along, l_side, l_fwd, l_phase in leg_defs:
            wave = math.sin(self.leg_phase + l_phase) * 4 * size
            # Attach point at body edge
            sh_x = int(cx + ca * l_along * size + px * 6 * l_side * size)
            sh_y = int(cy + sa * l_along * size + py * 6 * l_side * size)
            # Elbow/knee: shorter splay (8 instead of 13)
            el_x = int(sh_x + px * 8 * l_side * size + ca * l_fwd * size + ca * wave * 0.3)
            el_y = int(sh_y + py * 8 * l_side * size + sa * l_fwd * size + sa * wave * 0.3)
            # Wrist/ankle
            wr_x = int(el_x - ca * 4 * size + px * 3 * l_side * size)
            wr_y = int(el_y - sa * 4 * size + py * 3 * l_side * size)
            pygame.draw.line(surface, SKIN_DARK, (sh_x, sh_y), (el_x, el_y), max(1, int(2.0 * size)))
            pygame.draw.line(surface, SKIN_DARK, (el_x, el_y), (wr_x, wr_y), max(1, int(1.6 * size)))
            # Four thin toes
            for ti, t_ang in enumerate([-0.5, -0.15, 0.2, 0.55]):
                toe_ca = math.cos(ar + t_ang * l_side + math.pi * 0.5 * l_side)
                toe_sa = math.sin(ar + t_ang * l_side + math.pi * 0.5 * l_side)
                toe_len = (3.5 + ti * 0.6) * size
                toe_ex = int(wr_x + toe_ca * toe_len)
                toe_ey = int(wr_y + toe_sa * toe_len)
                pygame.draw.line(surface, SKIN_DARK, (wr_x, wr_y), (toe_ex, toe_ey), max(1, int(1.0 * size)))

        # ── POINTED TRIANGULAR HEAD ───────────────────────────────────────────
        # Anole head: elongated triangle — wide at temples, sharp pointed snout
        head_base = int(cx + ca * 17 * size)
        head_base_y = int(cy + sa * 17 * size)
        # Head cross-section gets narrower toward snout
        head_segs = [(0, 7.0), (5, 5.5), (9, 4.0), (13, 2.5), (16, 1.5)]
        for h_off, h_r in head_segs:
            hx2 = int(head_base + ca * h_off * size)
            hy2 = int(head_base_y + sa * h_off * size)
            pygame.draw.circle(surface, SKIN, (hx2, hy2), int(h_r * size))
            pygame.draw.circle(surface, BELLY, (hx2, hy2), max(1, int(h_r * size * 0.35)))

        snout_x = int(head_base + ca * 18 * size)
        snout_y = int(head_base_y + sa * 18 * size)

        # ── SMALL PLAIN BLACK EYES ────────────────────────────────────────────
        for s in (-1, 1):
            ex2 = int(head_base + ca * 1 * size + px * 6.5 * s * size)
            ey2 = int(head_base_y + sa * 1 * size + py * 6.5 * s * size)
            # Tiny dark eye — just a small black dot with a minimal dark surround
            pygame.draw.circle(surface, (15, 40, 10), (ex2, ey2), max(2, int(2.8 * size)))
            pygame.draw.circle(surface, EYE_PUP,      (ex2, ey2), max(1, int(2.0 * size)))

        # ── FORKED TONGUE ─────────────────────────────────────────────────────
        if self.tongue_timer > 0:
            tongue_ext = min(1.0, self.tongue_timer / 12.0)
            tongue_len = 22 * size * tongue_ext
            tx1 = int(snout_x + ca * 1 * size)
            ty1 = int(snout_y + sa * 1 * size)
            tx2 = int(tx1 + ca * tongue_len)
            ty2 = int(ty1 + sa * tongue_len)
            pygame.draw.line(surface, TONGUE, (tx1, ty1), (tx2, ty2), max(1, int(1.5 * size)))
            fork = 6 * size * tongue_ext
            for fs in (-1, 1):
                fx = int(tx2 + ca * fork * 0.5 + px * fork * 0.5 * fs)
                fy = int(ty2 + sa * fork * 0.5 + py * fork * 0.5 * fs)
                pygame.draw.line(surface, TONGUE, (tx2, ty2), (fx, fy), max(1, int(1.2 * size)))

        # ── HEALTH BAR ────────────────────────────────────────────────────────
        bw  = int(60 * size)
        bx2 = cx - bw // 2
        by2 = cy - int(38 * size)
        pygame.draw.rect(surface, (80, 0, 0),   (bx2, by2, bw, 6))
        pygame.draw.rect(surface, (80, 220, 80), (bx2, by2, int((self.health / self.max_health) * bw), 6))


# ===========================================================================
# ANTLION -- very late game threat (see ANTLIONS_ENABLED and ANTLION_* above)
# Digs a pit at a random spot; stays there until it is killed. Leaves no corpse.
# ===========================================================================
class Antlion:
    """Pit trap that pulls in and bites passing ants. Its health, damage and pit
    size grow with the threat level."""
    def __init__(self, diff_mult):
        x = random.randint(100, MAP_W - 100)
        y = random.randint(100, MAP_H - 100)
        self.pos = pygame.Vector2(x, y)
        self.max_health = ANTLION_MAX_HEALTH * diff_mult
        self.health = self.max_health
        self.damage = ANTLION_DAMAGE * diff_mult

        self.pit_radius = ANTLION_PIT_RADIUS + int(max(0, diff_mult - 3.0) * 5)
        self.alive = True
        self.attack_timer = 0

    def update(self, ants, game_stats):
        """Pull ants inside the pit toward the centre and bite the ones that reach it."""
        if not self.alive: return
        self.attack_timer = max(0, self.attack_timer - 1)

        for a in ants:
            if a.alive:
                dist = self.pos.distance_to(a.pos)
                if dist < self.pit_radius:
                    if dist > 0:
                        pull_dir = (self.pos - a.pos).normalize()
                        pull_strength = 2.5 * (1.0 - (dist / self.pit_radius)) + 0.5
                        a.pos += pull_dir * pull_strength

                    if dist < 18 and self.attack_timer == 0:
                        a.health -= self.damage
                        self.attack_timer = 30

    def take_damage(self, dmg, game_stats):
        """Lose health; dies at 0."""
        self.health -= dmg
        if self.health <= 0:
            self.alive = False
            play_sound(sfx_enemy_die)

    def draw(self, surface):
        if not self.alive: return
        cx, cy = int(self.pos.x - cam_x), int(self.pos.y - cam_y)

        for r in range(self.pit_radius, 0, -12):
            color_val = max(90, 210 - int((self.pit_radius - r) * 1.5))
            pygame.draw.circle(surface, (color_val, color_val - 20, color_val - 70), (cx, cy), r, 2)

        pygame.draw.circle(surface, (40, 30, 20), (cx, cy), 8)
        pygame.draw.line(surface, (30, 20, 15), (cx-5, cy-4), (cx-12, cy-16), 3)
        pygame.draw.line(surface, (30, 20, 15), (cx+5, cy-4), (cx+12, cy-16), 3)
        pygame.draw.line(surface, (30, 20, 15), (cx-12, cy-16), (cx-2, cy-24), 2)
        pygame.draw.line(surface, (30, 20, 15), (cx+12, cy-16), (cx+2, cy-24), 2)

        bw=24; bx2=cx-bw//2; by2=cy-self.pit_radius-12
        pygame.draw.rect(surface,(80,0,0),(bx2,by2,bw,4))
        pygame.draw.rect(surface,(220,50,50),(bx2,by2,int((self.health/self.max_health)*bw),4))

# ===========================================================================
# CATERPILLAR -- eats food, does not attack ants
# ===========================================================================
class Caterpillar:
    """A caterpillar enemy that eats food sources. Guards can kill it."""
    def __init__(self, diff_mult=1.0):
        edge = random.choice(('top','bottom','left','right'))
        if   edge == 'top':    x,y = random.randint(20,MAP_W-20), 5
        elif edge == 'bottom': x,y = random.randint(20,MAP_W-20), MAP_H-5
        elif edge == 'left':   x,y = 5, random.randint(20,MAP_H-5)
        else:                  x,y = MAP_W-5, random.randint(20,MAP_H-5)
        self.pos = pygame.Vector2(x, y)
        self.target = pygame.Vector2(x, y)
        self._detour = None
        self.max_health = CATERPILLAR_MAX_HEALTH * diff_mult
        self.health = self.max_health
        self.alive = True
        self.inch_phase = random.uniform(0, math.pi * 2)
        self.angle = random.uniform(0, 360)

    def update(self, food_list):
        """Inch toward the nearest food and eat it; steer around leaves, flee birds."""
        if not self.alive: return
        self.inch_phase += 0.08
        # Leaf detour — steer around leaf, set by push_away
        if self._detour is not None:
            d_dist = self.pos.distance_to(self._detour)
            if d_dist > 4:
                move_dir = (self._detour - self.pos).normalize()
                speed_mult = max(0.3, abs(math.sin(self.inch_phase))) * 2.0
                self.pos += move_dir * CATERPILLAR_SPEED * speed_mult
                self.angle = math.degrees(math.atan2(move_dir.y, move_dir.x))
                self.pos.x = max(5, min(MAP_W-5, self.pos.x))
                self.pos.y = max(5, min(MAP_H-5, self.pos.y))
            self._detour = None
            return
        # Flee from bird
        for _bird in birds:
            if _bird.alive and self.pos.distance_to(_bird.pos) < BIRD_FLEE_RADIUS:
                fd = (self.pos - _bird.pos)
                if fd.length() > 0:
                    self.pos += fd.normalize() * CATERPILLAR_SPEED * 2.0
                    self.pos.x = max(5, min(MAP_W-5, self.pos.x))
                    self.pos.y = max(5, min(MAP_H-5,       self.pos.y))
                return
        nearest_food, nearest_food_dist = None, 999999
        for f in food_list:
            d = self.pos.distance_to(f.pos)
            if d < nearest_food_dist:
                nearest_food_dist, nearest_food = d, f
        if nearest_food:
            self.target = nearest_food.pos
            if nearest_food_dist < 15:
                if nearest_food in food_list:
                    food_list.remove(nearest_food)
                    nearest_food._taken = True
        move_dir = pygame.Vector2(0, 0)
        if self.pos.distance_to(self.target) > 2:
            move_dir = (self.target - self.pos).normalize()
            self.angle = math.degrees(math.atan2(move_dir.y, move_dir.x))
        speed_mult = max(0, math.sin(self.inch_phase)) * 2.0
        current_speed = CATERPILLAR_SPEED * speed_mult
        self.pos += move_dir * current_speed
        self.pos.x = max(5, min(MAP_W-5, self.pos.x))
        self.pos.y = max(5, min(MAP_H-5,       self.pos.y))

    def take_damage(self, dmg):
        """Lose health; dies at 0. The main loop leaves the corpse."""
        self.health -= dmg
        if self.health <= 0:
            self.alive = False
            play_sound(sfx_enemy_die)

    def draw(self, surface):
        if not self.alive: return
        cx, cy = int(self.pos.x - cam_x), int(self.pos.y - cam_y)
        ar = math.radians(self.angle)
        ca, sa = math.cos(ar), math.sin(ar)
        size_mult = math.sqrt(self.max_health / CATERPILLAR_MAX_HEALTH)
        if fast_graphics:
            for i in range(5):
                offset = 5 * (i-2) * size_mult
                pygame.draw.circle(surface, (80,180,40), (int(cx-ca*offset), int(cy-sa*offset)), int((4-abs(i-2)*0.4)*size_mult))
            # Eyes on head segment — plain black dots
            hx_f = int(cx + ca*10*size_mult); hy_f = int(cy + sa*10*size_mult)
            for s in (-1, 1):
                pygame.draw.circle(surface, (10, 10, 10),
                                   (int(hx_f - sa*2*size_mult*s), int(hy_f + ca*2*size_mult*s)),
                                   max(1, int(1.5*size_mult)))
            return
        extension = (5 + math.cos(self.inch_phase) * 2.5) * size_mult
        for i in range(5):
            offset = extension * (i - 2)
            seg_x = int(cx - ca * offset)
            seg_y = int(cy - sa * offset)
            arch_offset_x, arch_offset_y = 0, 0
            if i in (1, 2, 3):
                arch = max(0, -math.cos(self.inch_phase)) * 4 * size_mult
                arch_offset_x = int(-sa * arch)
                arch_offset_y = int(ca * arch)
            pygame.draw.circle(surface, (80, 180, 40), (seg_x + arch_offset_x, seg_y + arch_offset_y), int((5 - abs(i-2)*0.5)*size_mult))
            pygame.draw.circle(surface, (120, 220, 60), (seg_x + arch_offset_x, seg_y + arch_offset_y), int((3 - abs(i-2)*0.5)*size_mult))
        hx, hy = int(cx + ca * (extension * 2.5)), int(cy + sa * (extension * 2.5))
        pygame.draw.circle(surface, (60, 140, 30), (hx, hy), int(4 * size_mult))
        # Eyes on head — plain black dots
        for s in (-1, 1):
            ex = int(hx - sa * 2.5 * size_mult * s)
            ey = int(hy + ca * 2.5 * size_mult * s)
            pygame.draw.circle(surface, (10, 10, 10), (ex, ey), max(1, int(1.8 * size_mult)))
        bw=int(16 * size_mult); bx2=cx-bw//2; by2=cy-int(12 * size_mult)
        pygame.draw.rect(surface,(80,0,0),(bx2,by2,bw,3))
        pygame.draw.rect(surface,(50,220,50),(bx2,by2,int((self.health/self.max_health)*bw),3))


# ===========================================================================
# BEETLE -- primary enemy
# Hunts ants within BEETLE_ANT_HUNT_RANGE, otherwise wanders.
# Speed and health scale with difficulty. Has stream repulsion when enabled.
# ===========================================================================
class Beetle:
    """A beetle enemy that attacks ants on contact. Guards are its primary counter."""
    def __init__(self, diff_mult=1.0):
        edge = random.choice(('top','bottom','left','right'))
        if   edge == 'top':    x,y = random.randint(20,MAP_W-20), 5
        elif edge == 'bottom': x,y = random.randint(20,MAP_W-20), MAP_H-5
        elif edge == 'left':   x,y = 5, random.randint(20,MAP_H-5)
        else:                  x,y = MAP_W-5, random.randint(20,MAP_H-5)
        self.pos            = pygame.Vector2(x, y)
        self.target         = pygame.Vector2(x, y)
        self.max_health     = BEETLE_MAX_HEALTH * diff_mult
        self.health         = self.max_health
        self.damage         = BEETLE_DAMAGE_TO_ANT * diff_mult
        self.speed          = min(BEETLE_MAX_SPEED, BEETLE_BASE_SPEED + (diff_mult - 1.0) * 0.5)
        self.alive          = True
        self.attack_timer   = 0
        self.wander_timer   = 0
        self.angle          = random.uniform(0, 360)
        self.leg_phase      = 0.0
        self.repulsion_timer = 0
        self.repulsion_dir  = pygame.Vector2(1, 0)

    def update(self, ants, game_stats, streams):
        """Flee birds, chase the nearest ant in range (or wander), and bite."""
        if not self.alive: return
        if not fast_graphics: self.leg_phase += 0.18
        self.attack_timer  = max(0, self.attack_timer-1)

        if self.repulsion_timer > 0:
            self.repulsion_timer -= 1
            self.pos += self.repulsion_dir * self.speed * 1.4
            self.pos.x = max(5, min(MAP_W-5, self.pos.x))
            self.pos.y = max(5, min(MAP_H-5,       self.pos.y))
            self.angle = math.degrees(math.atan2(self.repulsion_dir.y, self.repulsion_dir.x))
            if self.attack_timer == 0:
                for a in ants:
                    if a.alive and self.pos.distance_to(a.pos) < BEETLE_ATTACK_RANGE:
                        a.health -= self.damage
                        self.attack_timer = BEETLE_ATTACK_COOLDOWN; break
            return

        # Flee from bird
        for _bird in birds:
            if _bird.alive and self.pos.distance_to(_bird.pos) < BIRD_FLEE_RADIUS:
                fd = (self.pos - _bird.pos)
                if fd.length() > 0:
                    self.pos += fd.normalize() * self.speed * 2.0
                    self.pos.x = max(5, min(MAP_W-5, self.pos.x))
                    self.pos.y = max(5, min(MAP_H-5, self.pos.y))
                return

        # Find nearest ant using spatial grid (radius=2 covers up to 160px)
        nearest_ant, nearest_ant_dist = None, 999999
        for a in _ant_grid.nearby(self.pos.x, self.pos.y, radius=2):
            if a.alive:
                d = self.pos.distance_to(a.pos)
                if d < nearest_ant_dist: nearest_ant_dist, nearest_ant = d, a

        if nearest_ant and nearest_ant_dist <= BEETLE_ANT_HUNT_RANGE:
            self.target = nearest_ant.pos
        else:
            if self.pos.distance_to(self.target) < 15 or self.wander_timer <= 0:
                tx = self.pos.x + random.uniform(-BEETLE_WANDER_RANGE, BEETLE_WANDER_RANGE)
                ty = self.pos.y + random.uniform(-BEETLE_WANDER_RANGE, BEETLE_WANDER_RANGE)
                tx = max(10, min(MAP_W-10, tx))
                ty = max(10, min(MAP_H-10, ty))
                self.target = pygame.Vector2(tx, ty)
                self.wander_timer = random.randint(60, 150)
            self.wander_timer -= 1

        move_dir = pygame.Vector2(0, 0)
        if self.pos.distance_to(self.target) > 2:
            move_dir = (self.target - self.pos).normalize()
            self.angle = math.degrees(math.atan2(move_dir.y, move_dir.x))
        self.pos += move_dir * self.speed
        self.pos.x = max(5, min(MAP_W-5, self.pos.x))
        self.pos.y = max(5, min(MAP_H-5,       self.pos.y))

        if self.attack_timer == 0:
            for a in _ant_grid.nearby(self.pos.x, self.pos.y):
                if a.alive and self.pos.distance_to(a.pos) < BEETLE_ATTACK_RANGE:
                    a.health -= self.damage
                    self.attack_timer = BEETLE_ATTACK_COOLDOWN; break

    def take_damage(self, dmg, game_stats):
        """Lose health; dies at 0 (the first beetle killed gets a fanfare)."""
        self.health -= dmg
        if self.health <= 0:
            self.alive = False
            prev = game_stats.get('beetles_killed',0)
            game_stats['beetles_killed'] = prev + 1
            play_sound(sfx_triumph if prev == 0 else sfx_enemy_die)

    def draw(self, surface):
        if not self.alive: return
        cx, cy   = int(self.pos.x - cam_x), int(self.pos.y - cam_y)
        ar       = math.radians(self.angle)
        ca, sa   = math.cos(ar), math.sin(ar)
        perp     = pygame.Vector2(-sa, ca)
        size_mult = math.sqrt(self.max_health / BEETLE_MAX_HEALTH)
        if fast_graphics:
            # Static legs (no wave animation)
            for i in range(3):
                for side in (-1, 1):
                    bx = int(cx + ca*(i-1)*5*size_mult - sa*5*size_mult*side)
                    by = int(cy + sa*(i-1)*5*size_mult + ca*5*size_mult*side)
                    tx = int(bx - sa*7*size_mult*side)
                    ty = int(by + ca*7*size_mult*side)
                    pygame.draw.line(surface, BEETLE_LEGS_COLOR, (bx,by), (tx,ty), max(1, int(size_mult)))
            pygame.draw.circle(surface, BEETLE_COLOR, (cx, cy), int(8*size_mult))
            hx = int(cx+ca*9*size_mult); hy = int(cy+sa*9*size_mult)
            pygame.draw.circle(surface, BEETLE_SHELL_COLOR, (int(cx+ca*3*size_mult),int(cy+sa*3*size_mult)), int(4*size_mult))
            pygame.draw.circle(surface, BEETLE_COLOR, (hx, hy), int(4*size_mult))
            # Eyes — two red dots on the head
            for s in (-1, 1):
                pygame.draw.circle(surface, (255, 50, 0),
                                   (int(hx + perp.x*2*size_mult*s), int(hy + perp.y*2*size_mult*s)),
                                   max(1, int(size_mult)))
            bw=int(16*size_mult); bx2=cx-bw//2; by2=cy-int(14*size_mult)
            pygame.draw.rect(surface,(80,0,0),(bx2,by2,bw,3))
            pygame.draw.rect(surface,(220,50,50),(bx2,by2,int((self.health/self.max_health)*bw),3))
            return

        for i in range(3):
            for side in (-1,1):
                bx = int(cx + ca*(i-1)*5*size_mult - sa*5*size_mult*side)
                by = int(cy + sa*(i-1)*5*size_mult + ca*5*size_mult*side)
                wave = math.sin(self.leg_phase + i*1.2)*4*size_mult*side
                tx = int(bx + ca*wave - sa*7*size_mult*side)
                ty = int(by + sa*wave + ca*7*size_mult*side)
                pygame.draw.line(surface, BEETLE_LEGS_COLOR,(bx,by),(tx,ty), max(1, int(size_mult)))

        pygame.draw.circle(surface, BEETLE_COLOR,       (cx, cy), int(8 * size_mult))
        pygame.draw.circle(surface, BEETLE_SHELL_COLOR, (int(cx+ca*2*size_mult), int(cy+sa*2*size_mult)), int(5 * size_mult))
        hx = int(cx+ca*9*size_mult); hy = int(cy+sa*9*size_mult)
        pygame.draw.circle(surface, BEETLE_COLOR, (hx,hy), int(4 * size_mult))

        for s in (-1,1):
            pygame.draw.circle(surface,(255,50,0),(int(hx+perp.x*2*size_mult*s), int(hy+perp.y*2*size_mult*s)), max(1, int(size_mult)))
            ax1=int(hx+perp.x*2*size_mult*s); ay1=int(hy+perp.y*2*size_mult*s)
            pygame.draw.line(surface, BEETLE_LEGS_COLOR,(ax1,ay1),(int(ax1+ca*6*size_mult+perp.x*3*size_mult*s), int(ay1+sa*6*size_mult+perp.y*3*size_mult*s)), max(1, int(size_mult)))

        bw=int(20 * size_mult); bx2=cx-bw//2; by2=cy-int(16 * size_mult)
        pygame.draw.rect(surface,(80,0,0),(bx2,by2,bw,4))
        pygame.draw.rect(surface,(220,50,50),(bx2,by2,int((self.health/self.max_health)*bw),4))

# ===========================================================================
# ANT -- all player units share this class; behaviour is driven by self.role
#
# Role strings mapped to display names:
#   "forager"      Forager     base food collector
#   "scout"        Scout       faster forager
#   "carrier"      Carrier     carries more food
#   "porter"       Porter      faster, carries more
#   "hauler"       Hauler      elite food carrier
#   "scavenger"    Scavenger   retrieves dead enemies for bonus food
#   "harvester"    Harvester   faster scavenger
#   "leaf_cutter"  Leaf-Cutter picks up leaves; enables Aphid Farm
#   "aphid_farmer" Aphid Farmer tends the aphid farm for passive food income
#   "guard"        Guard       base fighter
#   "fire_ant"     Fire Ant    stronger fighter
#   "soldier"        Soldier        heavy fighter
#   "major_soldier"  Major Soldier  advanced fighter
#   "super_major"    Super Major    the colony's mightiest warrior
#   "undertaker"   Undertaker  retrieves dead ants
#   "gravekeeper"  Gravekeeper faster undertaker
#   "necrophorist" Necrophorist  elite corpse removal specialist
#   "poison_ant"    Poison Ant  damages nearby enemies on death
#
# State machine: "wandering" -> "gathering" -> "returning" -> "wandering"
#                            -> "carrying_body"/"carrying_enemy" -> "wandering"
#                            -> "lc_fetching" -> "lc_carrying" -> "lc_delivering"/"lc_placing"
# ===========================================================================
def _nearest_anthill_pos(pos):
    """Return the pos of the player anthill nearest to `pos` (a Vector2).
    Falls back to map centre if no anthills exist."""
    if not anthills:
        return pygame.Vector2(MAP_W // 2, MAP_H // 2)
    if len(anthills) == 1:
        return anthills[0].pos
    return min((h.pos for h in anthills), key=lambda p: pos.distance_to(p))


def _nest_exit(pos, hill):
    """Point NEST_EXIT_DIST from the anthill at `hill` that an ant at `pos` should
    walk to when dead ants surround the nest: the direction whose straight path
    stays clearest of them. Simply turning away from each corpse in turn would
    keep the ant bouncing around on the anthill."""
    near = [da.pos for da in _dead_ant_grid.nearby(hill.x, hill.y, radius=2)]
    a0 = random.uniform(0, math.tau)
    best, best_clear = None, -1.0
    for i in range(16):
        ang = a0 + i * math.tau / 16
        ex = max(15, min(MAP_W-15, hill.x + math.cos(ang) * NEST_EXIT_DIST))
        ey = max(15, min(MAP_H-15, hill.y + math.sin(ang) * NEST_EXIT_DIST))
        dx, dy = ex - pos.x, ey - pos.y
        l2 = dx * dx + dy * dy
        if l2 < 3600: continue          # already there (or the map edge is in the way)
        clear = TOXIC_RADIUS + 10.0     # this much room is as good as any
        for p in near:                  # distance from each corpse to the path
            t = max(0.0, min(1.0, ((p.x - pos.x) * dx + (p.y - pos.y) * dy) / l2))
            clear = min(clear, math.hypot(pos.x + dx * t - p.x, pos.y + dy * t - p.y))
        if clear > best_clear:
            best, best_clear = pygame.Vector2(ex, ey), clear
    return best


# --- On-screen event messages (top-left, under the HUD) ---
EVENT_MSG_FRAMES = 270     # how long each message stays up (frames; 4.5 s at 60 FPS)
EVENT_MSG_MAX  = 5         # most messages shown at once
_events        = []        # [shown_text, colour, expire_frame, rendered_surface, base_text, count]
_alert_arrow_rects = []    # [(rect, anthill)] for clickable off-screen attack arrows
_tab_hill_idx  = -1        # last anthill the Tab key jumped to
_territory_frac   = 0.0    # share of the map the colony controls (0..1)
_territory_poly   = []     # corners (world coords) of the area enclosed by the highways
_territory_hold   = 0      # consecutive game frames at or above TERRITORY_WIN_FRAC
_victory_prompt   = False  # "accept victory / keep playing" prompt is open
_victory_preview  = None   # stats shown on the victory screen (not yet recorded)
_victory_declined = False  # player chose to keep playing
game_won          = False
_victory_at_frames = None  # play time when victory was earned (kept if the player plays on)
_victory_btns     = None
_siege_panel_rects = []    # [(rect, rally)] clickable siege progress panels
_rally_click_spots = []    # [(screen_x, screen_y, radius, rally or "forage")] x badges
_attack_banner = None      # (rect, anthill) of the clickable under-attack banner
_vignette = None

_summary        = None     # end-of-game summary (built once when the game ends)
_lowfps_frames  = 0        # milliseconds of (mostly) low FPS so far in Best Graphics
_lowfps_showing = False  # True while the low-FPS offer is on screen
_lowfps_btns    = None     # (switch_rect, dismiss_rect) while the offer is shown
LOWFPS_THRESHOLD = 30      # FPS below this ...
LOWFPS_SECONDS   = 20      # ... for this many REAL seconds (with LOWFPS_MIN_ANTS+ ants) triggers the offer
LOWFPS_MIN_ANTS  = 150
LOWFPS_MAX_OFFERS = 2      # the offer appears at most this many times per game
_lowfps_offers    = 0      # offers shown so far this game
PLAY_AGAIN_RECT  = None    # set with the other toolbar rects
RECORDS_PATH     = None    # set with the other toolbar rects

class Rally:
    """One rally order. kind: 'point' (patrol a spot), 'hunt' (follow an enemy),
    'siege' (attack an enemy anthill until it falls) or 'defend' (guard one of
    the player's anthills until it is out of danger)."""
    def __init__(self, kind, point, target=None):
        self.kind   = kind
        self.point  = point                 # (x, y) world position of the marker
        self.target = target
        self.timer  = RALLY_DURATION if kind == "point" else None   # hunt/siege/defend have no time limit
        self.safe   = 0                     # defend: frames the anthill has been safe
        self.hist   = []                    # siege: [(game_frame, hp)] samples
        self.eta    = ["", 0]               # siege: [status note, next refresh frame]

def _end_rally(r, msg=None, colour=(200, 200, 255)):
    """Remove a rally and release the ants that were following it."""
    if r in rallies:
        rallies.remove(r)
    for _a in ants:
        if getattr(_a, "_rally", None) is r:
            _a._rally = None
            _a._road_plan = None
    if msg:
        _push_event(msg, colour)

def _rally_name(r):
    """Name of a rally's kind for messages."""
    return {"siege": "Siege", "defend": "Defence", "hunt": "Hunt"}.get(r.kind, "Rally")

def _swarm_call(e):
    """Pull free guard-class ants near enemy ant e onto it, so guards gang up on
    it together instead of arriving one at a time. Ants on a siege, plain rally
    or hunt keep their orders; defenders and unassigned guards answer."""
    _fc = pygame._frame_counter
    if _fc - getattr(e, "_swarm_fr", -9999) < SWARM_CALL_INTERVAL:
        return
    e._swarm_fr = _fc
    ex, ey = e.pos.x, e.pos.y
    r2 = SWARM_RADIUS * SWARM_RADIUS
    for _a in ants:
        if not (_a.alive and _a._is_combat):
            continue
        if _a._rally is not None and _a._rally.kind != "defend":
            continue
        dx = _a.pos.x - ex; dy = _a.pos.y - ey
        if dx * dx + dy * dy < r2:
            _a._swarm_t = e
            _a._swarm_timer = SWARM_CALL_FRAMES

def _recruit_for(r, radius):
    """Free guard-type ants within radius of the rally's target (or marker) join it."""
    p = r.target.pos if r.target is not None else pygame.Vector2(r.point)
    for _a in ants:
        if _a._rally is None and _a.alive and _a._is_combat and _a.pos.distance_to(p) < radius:
            _a._rally = r

def _cancel_orders(include_rallies=True):
    """Right-click: cancel a placement mode first, otherwise call off the newest
    rally, hunt, siege or defence. Esc passes include_rallies=False so it only
    cancels placement modes. Returns True if something was cancelled."""
    global build_mode, build_mode_rally, build_mode_forage, build_mode_queen, build_mode_aphid_farm
    if build_mode or build_mode_rally or build_mode_forage or build_mode_queen or build_mode_aphid_farm:
        build_mode = build_mode_rally = build_mode_forage = build_mode_queen = build_mode_aphid_farm = False
        return True
    if include_rallies and rallies:                                  # call off the newest rally
        r = rallies[-1]
        _end_rally(r, f"{_rally_name(r)} called off")
        return True
    return False

_FORAGE_ROLES_ALL = ("forager","scout","carrier","porter","hauler","harvester","scavenger")

def _recruit_foragers():
    """While a forage signal is up, free wandering forager-class ants within
    RALLY_RECRUIT_RADIUS of it are pulled in too (they forget it on arrival)."""
    if forage_point is None:
        return
    _fp = pygame.Vector2(forage_point)
    for _a in ants:
        if (_a.alive and _a._forage_target is None and _a.state == "wandering"
                and _a.role in _FORAGE_ROLES_ALL
                and 30 < _a.pos.distance_to(_fp) < RALLY_RECRUIT_RADIUS):
            _a._forage_target = forage_point

def _cancel_forage(msg="Forage called off"):
    """End the forage signal and release every ant heading to it."""
    global forage_point, forage_timer
    forage_point = None
    forage_timer = 0
    for _a in ants:
        if _a._forage_target is not None:
            _a._forage_target = None
            _a._road_plan = None
    if msg:
        _push_event(msg, (120, 230, 140))

def _load_records():
    """Best run per difficulty: {"Normal": {"score": n, "time": secs}, ...}.
    A missing or damaged file (or entry) just counts as no record."""
    try:
        with open(RECORDS_PATH) as fh:
            rec = json.load(fh)
    except Exception:
        return {}
    if not isinstance(rec, dict):
        return {}
    return {k: v for k, v in rec.items()
            if isinstance(v, dict) and all(isinstance(v.get(f), int) for f in ("score", "time"))}

def _save_records(rec):
    """Write the best runs to RECORDS_PATH."""
    try:
        with open(RECORDS_PATH, "w") as fh:
            json.dump(rec, fh)
    except Exception:
        pass   # records are optional — never let saving break the game

def _build_summary(save=True):
    """Collect end-of-game stats and update the best-run record for this difficulty
    (save=False: just the stats, nothing recorded yet)."""
    _diff = ("Beginner" if difficulty_speed == 0.8 else "Hard" if difficulty_speed == 1.8
             else "Extreme" if difficulty_speed == 2.7 else "Normal")
    secs = int(game_stats.get('play_frames', 0) / 60)
    run = {"score": game_stats.get('score', 0), "time": secs}
    rec = _load_records()
    best = rec.get(_diff)
    new_best = dev_mode_active is False and (best is None or run["score"] > best.get("score", 0))
    if new_best and save:
        rec[_diff] = run
        _save_records(rec)
    return {"diff": _diff, "secs": secs,
            "peak": game_stats.get('peak_ants', 0),
            "food": game_stats.get('food_gathered', 0),
            "enemies": game_stats.get('enemies_killed', 0),
            "hills_destroyed": game_stats.get('enemy_hills_destroyed', 0),
            "captured": game_stats.get('anthills_captured', 0),
            "lost": game_stats.get('ants_killed', 0),
            "best": (run if new_best else best), "new_best": new_best,
            "dev": dev_mode_active}


def _marker_bar(surf, cx, top, frac, col, w=44, h=5):
    """Small progress bar centred under a map marker (frac 0..1 = time left)."""
    x = int(cx - w // 2)
    pygame.draw.rect(surf, (20, 20, 20), (x - 1, top - 1, w + 2, h + 2))
    pygame.draw.rect(surf, (60, 60, 60), (x, top, w, h))
    pygame.draw.rect(surf, col, (x, top, int(w * max(0.0, min(1.0, frac))), h))

def _push_event(text, colour=(255, 230, 150)):
    """Show a short message under the HUD for EVENT_MSG_FRAMES frames."""
    _now = getattr(pygame, "_frame_counter", 0)
    for _e in _events:                     # repeat of a visible message: bump its count
        if _e[4] == text and _e[2] > _now:
            _e[5] += 1
            _e[0] = f"{text} (x{_e[5]})"; _e[2] = _now + EVENT_MSG_FRAMES; _e[3] = None
            return
    _events.append([text, colour, _now + EVENT_MSG_FRAMES, None, text, 1])
    del _events[:-EVENT_MSG_MAX]


def _aphid_spot_ok(x, y):
    """An aphid farm can go at (x, y): over 100 px from every anthill (yours,
    enemy anthills and defeated mounds) and not overlapping another aphid farm."""
    if any(math.hypot(x - h.pos.x, y - h.pos.y) <= 100 for h in anthills):
        return False
    if any(math.hypot(x - h.pos.x, y - h.pos.y) <= 100 for h in enemy_anthills):
        return False
    return all(math.hypot(x - f.pos.x, y - f.pos.y) >= APHID_FARM_MIN_SPACING for f in aphid_farms)

def _anthill_spot_free(x, y):
    """True if a new anthill centred at (x, y) wouldn't overlap any existing one —
    player anthills, living enemy anthills or defeated mounds."""
    lim = ANTHILL_MIN_SPACING * ANTHILL_MIN_SPACING
    for h in anthills:
        if (h.pos.x - x) ** 2 + (h.pos.y - y) ** 2 < lim: return False
    for h in enemy_anthills:
        if (h.pos.x - x) ** 2 + (h.pos.y - y) ** 2 < lim: return False
    return True


def _queen_targets():
    """Defeated enemy anthills a queen can be sent to: not alive, not already
    targeted by a walking queen, and not already converted to a player anthill."""
    _targeted = {id(q.target_anthill) for q in queen_ants}
    _converted = {(int(ah.pos.x), int(ah.pos.y)) for ah in anthills}
    return [eh for eh in enemy_anthills
            if not eh.alive and id(eh) not in _targeted
            and (int(eh.pos.x), int(eh.pos.y)) not in _converted]


def _food_region(x, y):
    """Which of the 8 map regions (4 columns x 2 rows) a point falls in."""
    return (min(3, max(0, int(x / (MAP_W / 4)))), min(1, max(0, int(y / (MAP_H / 2)))))

def _generate_fair_food():
    """Starting food sources and food items with a fair spread: every eighth of
    the map gets 1-2 clusters, and its starting food count must fall within
    FOOD_REGION_MIN_FRAC..FOOD_REGION_MAX_FRAC of the average share."""
    rw, rh = MAP_W / 4, MAP_H / 2
    regions = [(c, r) for c in range(4) for r in range(2)]
    avg = MAX_FOOD_COUNT / 8
    lo, hi = avg * FOOD_REGION_MIN_FRAC, avg * FOOD_REGION_MAX_FRAC
    best = None
    for _attempt in range(60):
        # One cluster per region, then the extras in distinct random regions
        picks = list(regions) + random.sample(regions, max(0, min(8, FOOD_CLUSTER_COUNT - 8)))
        sources = []
        for (c, r) in picks[:FOOD_CLUSTER_COUNT]:
            sources.append(pygame.Vector2(random.uniform(c * rw + 60, (c + 1) * rw - 60),
                                          random.uniform(r * rh + 60, (r + 1) * rh - 60)))
        items = []
        for _ in range(MAX_FOOD_COUNT):
            if random.random() < FOOD_CLUSTER_SHARE: items.append(Food(random.choice(sources)))
            else: items.append(Food(pygame.Vector2(random.randint(20, MAP_W-20), random.randint(20, MAP_H-20))))
        counts = {k: 0 for k in regions}
        for f in items:
            counts[_food_region(f.pos.x, f.pos.y)] += 1
        spread = max(counts.values()) - min(counts.values())
        if best is None or spread < best[0]:
            best = (spread, sources, items)
        if min(counts.values()) >= lo and max(counts.values()) <= hi:
            return sources, items
    return best[1], best[2]   # extremely unlikely: keep the most even attempt


def _advance_anthill_threshold(current_mult):
    """Advance the enemy anthill spawn threshold to the next interval.
    Below threat 10: every ENEMY_ANTHILL_STEP_LOW levels; at/above threat 10:
    every ENEMY_ANTHILL_STEP_HIGH levels."""
    global _enemy_anthill_next_threshold
    _step = ENEMY_ANTHILL_STEP_HIGH if current_mult >= 10.0 else ENEMY_ANTHILL_STEP_LOW
    _enemy_anthill_next_threshold = round(_enemy_anthill_next_threshold + _step, 3)


# ---------------------------------------------------------------------------
# Ant sprite cache (best graphics). Each entry is one ant drawn with the same
# shapes Ant.draw used to draw every frame; drawing now just blits a sprite.
# _ANT_LOOK: role -> (body colour, leg colour, eye colour, size, soldier-type)
# ---------------------------------------------------------------------------
_ANT_LOOK = {
    "hauler": (( 18, 18, 18), (  8,  8,  8), (140,140,140), 2.1, False),
    "porter": (( 30, 30, 30), ( 16, 16, 16), (130,130,130), 1.8, False),
    "carrier": (( 48, 48, 48), ( 28, 28, 28), (125,125,125), 1.5, False),
    "scout": (( 65, 65, 65), ( 42, 42, 42), (120,120,120), 1.2, False),
    "leaf_cutter": (( 40, 160, 40), ( 20, 110, 20), (200,255,200), 1.4, False),
    "aphid_farmer": (( 20, 180, 140), ( 10, 120,  90), (180,255,230), 1.7, False),
    "harvester": ((140, 85, 30), ( 95, 55, 15), (255,210,140), 1.6, False),
    "scavenger": ((115, 68, 22), ( 78, 44, 12), (240,195,120), 1.3, False),
    "super_major": ((255,160, 20), (195,105,  8), (255,255,220), 2.7, True),
    "major_soldier": ((240,100, 10), (180, 60,  5), (255,240,180), 2.2, True),
    "soldier": ((220, 50, 20), (160, 25,  8), (255,220,140), 1.8, True),
    "fire_ant": ((195, 30, 15), (140, 12,  6), (255,200,100), 1.4, True),
    "guard": ((160, 20, 10), (110, 10,  5), (255,180, 80), 1.0, True),
    "necrophorist": (( 18, 30, 18), (  8, 15,  8), ( 50,255, 80), 1.8, False),
    "gravekeeper": (( 25, 42, 25), ( 12, 22, 12), ( 60,220, 70), 1.5, False),
    "undertaker": (( 35, 55, 35), ( 18, 30, 18), ( 70,190, 60), 1.2, False),
    "poison_ant": ((185, 20,160), (130,  8,110), (255,180,255), 1.0, True),
}
_ANT_LOOK_DEFAULT = (( 85, 85, 85), ( 55, 55, 55), (115,115,115), 1.0, False)
_ANT_PHASE_PERIOD = 4 * math.pi     # legs repeat every 2*pi and the bob every 4*pi/3 -> both every 4*pi
_ANT_PHASE_STEPS  = 16              # leg poses per cycle (leg tips move < 1 px between poses)
_ANT_SPRITES      = {}
_ANT_SPRITE_BYTES = [0]             # rough memory use of the cache
_ANT_SPRITE_KEY   = (255, 0, 255)   # colour key (never used by any ant colour)
def _finish_look(look):
    """Add heading steps and sprite radius to a look tuple."""
    sm = look[3]
    n_ang = 72 if sm < 2.0 else 120          # 5 degree steps, 3 degrees for the biggest ants
    R = int(math.ceil(10.5 * sm)) + 2
    return look + (n_ang, R)
_ANT_LOOK = {k: _finish_look(v) for k, v in _ANT_LOOK.items()}
_ANT_LOOK_DEFAULT = _finish_look(_ANT_LOOK_DEFAULT)

def _build_ant_sprite(look, angle, leg_phase):
    """Draw one player ant (look = a finished _ANT_LOOK entry) at the given
    heading and leg pose. Returns a small colour-keyed sprite."""
    body_col, leg_col, eye_col, size_mult, sol, _n, R = look
    # 8-bit sprite: an ant only uses three colours, so a 4-colour palette keeps
    # the cache a quarter of the size of 32-bit sprites
    surface = pygame.Surface((2 * R + 1, 2 * R + 1), 0, 8)
    surface.set_palette([_ANT_SPRITE_KEY, body_col, leg_col, eye_col] + [(0, 0, 0)] * 252)
    surface.fill(_ANT_SPRITE_KEY)
    cx = cy = R
    ar = math.radians(angle)
    ca, sa = math.cos(ar), math.sin(ar)
    px, py = -sa, ca
    bob = math.sin(leg_phase*1.5)*0.6
    for j, along in enumerate((-2,1,4)):
        for side in (-1,1):
            wave = math.sin(leg_phase+j*1.1*side)*1.5
            bx=int(cx+ca*along*size_mult+px*2*size_mult*side); by=int(cy+sa*along*size_mult+py*2*size_mult*side+bob)
            pygame.draw.line(surface,leg_col,(bx,by),(int(bx+px*3*size_mult*side+ca*wave), int(by+py*3*size_mult*side+sa*wave)), max(1, int(size_mult*0.8)))
    abx=int(cx-ca*5*size_mult); aby=int(cy-sa*5*size_mult+bob)
    pygame.draw.circle(surface,body_col,(abx,aby), int((4 if sol else 3) * size_mult))
    pygame.draw.circle(surface,body_col,(int(cx+bob*px*0.3), int(cy+bob*py*0.3+bob)), int(2 * size_mult))
    hx=int(cx+ca*5*size_mult); hy=int(cy+sa*5*size_mult+bob)
    pygame.draw.circle(surface,body_col,(hx,hy), int((4 if sol else 3) * size_mult))
    for s in (-1,1):
        pygame.draw.circle(surface,eye_col,(int(hx+px*1.8*size_mult*s+ca*size_mult), int(hy+py*1.8*size_mult*s+sa*size_mult)), max(1, int(1*size_mult)))
        ax1=int(hx+px*1.5*size_mult*s); ay1=int(hy+py*1.5*size_mult*s+bob)
        pygame.draw.line(surface,leg_col,(ax1,ay1),(int(ax1+ca*3*size_mult+px*1.5*size_mult*s), int(ay1+sa*3*size_mult+py*1.5*size_mult*s)), max(1, int(size_mult*0.8)))
        pygame.draw.circle(surface,body_col,(int(ax1+ca*3*size_mult+px*1.5*size_mult*s), int(ay1+sa*3*size_mult+py*1.5*size_mult*s)), max(1, int(size_mult*0.8)))
    if sol:
        for s in (-1,1):
            mx1=int(hx+px*2*size_mult*s+ca*size_mult); my1=int(hy+py*2*size_mult*s+sa*size_mult+bob)
            pygame.draw.line(surface,body_col,(mx1,my1),(int(mx1+ca*3*size_mult+px*size_mult*s), int(my1+sa*3*size_mult+py*size_mult*s)), max(1, int(1*size_mult)))
    surface.set_colorkey(_ANT_SPRITE_KEY, pygame.RLEACCEL)
    if _ANT_SPRITE_BYTES[0] > 96 * 1024 * 1024:     # safety valve on memory
        _ANT_SPRITES.clear(); _ANT_SPRITE_BYTES[0] = 0
    _ANT_SPRITE_BYTES[0] += 2 * (2 * R + 1) ** 2
    return surface

# Ant.check_evolution: role -> (progress counter, amount needed to advance).
# Roles not listed have no further advancement.
_EVO_GATE = {
    "guard":         ("kill_count",     GUARD_ADVANCE_KILLS),
    "undertaker":    ("food_delivered", UNDERTAKER_ADVANCE_FOOD),
    "gravekeeper":   ("food_delivered", GRAVEKEEPER_ADVANCE_FOOD),
    "fire_ant":      ("kill_count",     FIRE_ANT_ADVANCE_KILLS),
    "soldier":       ("kill_count",     SOLDIER_ADVANCE_KILLS),
    "major_soldier": ("kill_count",     MAJOR_SOLDIER_ADVANCE_KILLS),
    "forager":       ("food_delivered", FORAGER_ADVANCE_FOOD),
    "scout":         ("food_delivered", SCOUT_ADVANCE_FOOD),
    "scavenger":     ("food_delivered", SCAVENGER_ADVANCE_FOOD),
    "carrier":       ("food_delivered", CARRIER_ADVANCE_FOOD),
    "leaf_cutter":   ("food_delivered", LEAF_CUTTER_ADVANCE_FOOD),
    "aphid_farmer":  ("food_delivered", LEAF_CUTTER_ADVANCE_FOOD),
    "porter":        ("food_delivered", PORTER_ADVANCE_FOOD),
}

# Fast graphics: role -> (body colour, size) for the simple dot-style ants
_ANT_FAST_PROPS = {
    "hauler":       (( 18, 18, 18), 2.1), "porter":       (( 30, 30, 30), 1.8),
    "carrier":      (( 48, 48, 48), 1.5), "scout":        (( 65, 65, 65), 1.2),
    "leaf_cutter":  (( 40,160, 40), 1.4), "aphid_farmer": (( 20,180,140), 1.7),
    "harvester":    ((140, 85, 30), 1.6), "scavenger":    ((115, 68, 22), 1.3),
    "super_major":  ((255,160, 20), 2.7), "major_soldier": ((240,100, 10), 2.2),
    "soldier":      ((220, 50, 20), 1.8), "fire_ant":     ((195, 30, 15), 1.4),
    "guard":        ((160, 20, 10), 1.0), "necrophorist": (( 18, 30, 18), 1.8),
    "gravekeeper":  (( 25, 42, 25), 1.5), "undertaker":   (( 35, 55, 35), 1.2),
    "poison_ant":   ((185, 20,160), 1.0),
}

class Ant:
    """One of the player's ants, in any role.

    role is the job (forager, guard, ...) and changes in check_evolution; state is
    what it is doing now: wandering, gathering, returning, carrying_body,
    carrying_enemy, or one of the leaf states lc_fetching / lc_carrying /
    lc_placing / lc_delivering. A dead ant stays in dead_ants as a corpse."""
    def __init__(self, x, y, role="forager"):
        self.pos          = pygame.Vector2(x, y)
        self.target       = pygame.Vector2(x, y)
        self.role         = role
        self.state        = "wandering"
        self.wander_timer = 0
        self.max_health   = ANT_MAX_HEALTH
        self.health       = self.max_health
        self.speed        = ANT_SPEED
        self.carry_amount = 1
        self.alive        = True
        self.dead_body    = None
        self.being_carried= False
        self.death_timer  = 0
        self.attack_timer = 0
        self.angle        = random.uniform(0, 360)
        self.leg_phase    = random.uniform(0, math.pi*2)
        self.repulsion_timer = 0
        self.repulsion_dir   = pygame.Vector2(1, 0)
        self._head           = pygame.Vector2(1, 0)   # smoothed heading (wandering combat ants)
        self._swarm_t        = None   # enemy ant this guard was called in to swarm
        self._swarm_timer    = 0

        self.last_grid_pos = (int(x // GRID_SIZE), int(y // GRID_SIZE))
        self.stuck_timer   = 0

        self.kill_count    = 0.0
        self.food_delivered= 0
        self.branch_val    = random.random()
        self._evo_offset   = random.randint(0, 1)  # stagger evolution checks across frames
        self._carried_leaf  = None   # Leaf object this ant is carrying (leaf_cutter only)
        self._lc_target_leaf = None  # Leaf this ant is assigned to fetch
        self._detour        = None   # temporary waypoint set by leaf push_away
        self._rally         = None   # Rally this ant is following (guard-type ants only)
        self._siege_angle   = random.uniform(0, math.tau)  # spot around a sieged anthill
        self._road_plan     = None   # route via the highways: [waypoints, stage, destination]
        self._road_plan_t   = random.randint(0, ROAD_REPLAN_FRAMES)
        self._rn_cache      = None   # last highway proximity result (refreshed every other frame)
        self._home_pick     = None   # anthill a food carrier is heading to (may be via a highway)
        self._home_t        = 0
        self._rn_parity     = random.randint(0, 1)
        self._exit_t        = 0     # frames left of a committed walk out past corpses (_nest_exit)
        self._forage_target  = None   # set once per forage call; forager heads here then forgets
        self._carry_angle     = None  # outward angle (radians) set at body pickup
        self._carry_drop      = None  # drop target (Vector2) fixed at pickup; never recomputed
        # Cached role-category flags — updated in check_evolution to avoid
        # repeated tuple membership tests in the hot update() path.
        self._is_combat    = role in ("guard","poison_ant","fire_ant","soldier","major_soldier","super_major")
        self._is_regen     = role in ("guard","poison_ant","fire_ant","soldier","major_soldier","super_major","undertaker","gravekeeper","necrophorist")
        self._is_noncombat = role in ("forager","scout","carrier","porter","hauler","undertaker","gravekeeper","necrophorist","scavenger","harvester","leaf_cutter","aphid_farmer")
        self._is_retrieval = role in ("undertaker","gravekeeper","necrophorist")
        # Cached combat stats — set once here and refreshed on evolution
        self.atk_dmg   = self._calc_atk_dmg(role)
        self.atk_range = self._calc_atk_range(role)

    @staticmethod
    def _calc_atk_dmg(role):
        """Return the attack damage value for a given role."""
        if   role == "super_major":  return SUPER_MAJOR_DAMAGE
        elif role == "major_soldier": return MAJOR_SOLDIER_DAMAGE
        elif role == "soldier":       return SOLDIER_DAMAGE
        elif role == "fire_ant":    return FIRE_ANT_DAMAGE_BEETLE
        else:                       return GUARD_DAMAGE_BEETLE

    @staticmethod
    def _calc_atk_range(role):
        """Return the attack range bonus for a given role."""
        if   role == "super_major":  return BEETLE_ATTACK_RANGE + 20
        elif role == "major_soldier": return BEETLE_ATTACK_RANGE + 16
        elif role == "soldier":       return BEETLE_ATTACK_RANGE + 12
        elif role == "fire_ant":    return BEETLE_ATTACK_RANGE + 8
        else:                       return BEETLE_ATTACK_RANGE + 4

    def check_evolution(self, game_stats):
        """Advance this ant to its next role if it has enough kills or deliveries,
        the role is switched on in advancement_toggles and the colony can pay for
        it. When several branches are on, branch_val (rolled at birth) picks one."""
        # Quick exit: each role has one progress counter and threshold (the same
        # tests as the chain below); most calls end here without walking the chain.
        _gate = _EVO_GATE.get(self.role)
        if _gate is None or getattr(self, _gate[0]) < _gate[1]:
            return
        initial_role = self.role

        if self.role == "guard" and self.kill_count >= GUARD_ADVANCE_KILLS:
            want_fire  = advancement_toggles.get("fire_ant",   False)
            want_under = advancement_toggles.get("undertaker", False)
            want_poison = advancement_toggles.get("poison_ant", False)
            chosen = None
            # Guard branch shares (undertaker share raised ~10% from 40/43/85%):
            #   all three: fire 46.7% / undertaker 44% / poison 9.3%
            #   fire+undertaker: 52.7% / 47.3%    undertaker+poison: 93.5% / 6.5%
            if want_fire and want_under and want_poison:
                r = self.branch_val
                chosen = "fire_ant" if r < 0.4667 else ("undertaker" if r < 0.9067 else "poison_ant")
            elif want_fire and want_under:   chosen = "fire_ant" if self.branch_val < 0.527 else "undertaker"
            elif want_fire and want_poison: chosen = "fire_ant" if self.branch_val < 0.86 else "poison_ant"
            elif want_under and want_poison:chosen = "undertaker" if self.branch_val < 0.935 else "poison_ant"
            elif want_fire:   chosen = "fire_ant"
            elif want_under:  chosen = "undertaker"
            elif want_poison:chosen = "poison_ant"

            if chosen == "fire_ant" and game_stats['food'] >= ADVANCE_COST_GUARD:
                game_stats['food'] -= ADVANCE_COST_GUARD; self.role = "fire_ant"
                self.kill_count = 0.0; self.max_health = FIRE_ANT_MAX_HEALTH; self.health = self.max_health
                seen_roles.add("fire_ant")
            elif chosen == "undertaker" and game_stats['food'] >= ADVANCE_COST_UNDERTAKER:
                game_stats['food'] -= ADVANCE_COST_UNDERTAKER; self.role = "undertaker"
                self.kill_count = 0.0; self.max_health = UNDERTAKER_MAX_HEALTH; self.health = self.max_health
                self.speed = UNDERTAKER_SPEED; seen_roles.add("undertaker")
            elif chosen == "poison_ant" and game_stats['food'] >= ADVANCE_COST_POISON_ANT:
                game_stats['food'] -= ADVANCE_COST_POISON_ANT; self.role = "poison_ant"
                self.kill_count = 0.0; self.max_health = POISON_ANT_MAX_HEALTH; self.health = self.max_health
                seen_roles.add("poison_ant")

        elif self.role == "undertaker" and self.food_delivered >= UNDERTAKER_ADVANCE_FOOD:
            if advancement_toggles.get("gravekeeper", False) and game_stats['food'] >= ADVANCE_COST_GRAVEKEEPER:
                game_stats['food'] -= ADVANCE_COST_GRAVEKEEPER; self.role = "gravekeeper"
                self.food_delivered = 0; self.max_health = GRAVEKEEPER_MAX_HEALTH; self.health = self.max_health
                self.speed = GRAVEKEEPER_SPEED; seen_roles.add("gravekeeper")

        elif self.role == "gravekeeper" and self.food_delivered >= GRAVEKEEPER_ADVANCE_FOOD:
            if advancement_toggles.get("necrophorist", False) and game_stats['food'] >= ADVANCE_COST_NECROPHORIST:
                game_stats['food'] -= ADVANCE_COST_NECROPHORIST; self.role = "necrophorist"
                self.food_delivered = 0; self.max_health = NECROPHORIST_MAX_HEALTH; self.health = self.max_health
                self.speed = NECROPHORIST_SPEED; seen_roles.add("necrophorist")

        elif self.role == "fire_ant" and self.kill_count >= FIRE_ANT_ADVANCE_KILLS:
            if advancement_toggles.get("soldier", False) and game_stats['food'] >= ADVANCE_COST_SOLDIER:
                game_stats['food'] -= ADVANCE_COST_SOLDIER; self.role = "soldier"
                self.kill_count = 0.0; self.max_health = SOLDIER_MAX_HEALTH; self.health = self.max_health
                seen_roles.add("soldier")

        elif self.role == "soldier" and self.kill_count >= SOLDIER_ADVANCE_KILLS:
            if advancement_toggles.get("major_soldier", False) and game_stats['food'] >= ADVANCE_COST_MAJOR_SOLDIER:
                game_stats['food'] -= ADVANCE_COST_MAJOR_SOLDIER; self.role = "major_soldier"
                self.kill_count = 0.0; self.max_health = MAJOR_SOLDIER_MAX_HEALTH; self.health = self.max_health
                seen_roles.add("major_soldier")

        elif self.role == "major_soldier" and self.kill_count >= MAJOR_SOLDIER_ADVANCE_KILLS:
            if advancement_toggles.get("super_major", False) and game_stats['food'] >= ADVANCE_COST_SUPER_MAJOR:
                game_stats['food'] -= ADVANCE_COST_SUPER_MAJOR; self.role = "super_major"
                self.kill_count = 0.0; self.max_health = SUPER_MAJOR_MAX_HEALTH; self.health = self.max_health
                seen_roles.add("super_major")

        elif self.role == "forager" and self.food_delivered >= FORAGER_ADVANCE_FOOD:
            if advancement_toggles.get("scout", False) and game_stats['food'] >= ADVANCE_COST_SCOUT:
                game_stats['food'] -= ADVANCE_COST_SCOUT; self.role = "scout"
                self.food_delivered = 0; self.max_health = SCOUT_MAX_HEALTH; self.health = self.max_health
                self.speed = SCOUT_SPEED; self.carry_amount = SCOUT_CARRY; seen_roles.add("scout")

        elif self.role == "scout" and self.food_delivered >= SCOUT_ADVANCE_FOOD:
            want_carrier = advancement_toggles.get("carrier", False)
            want_scav  = advancement_toggles.get("scavenger", False)
            want_lc    = advancement_toggles.get("leaf_cutter", False)
            # Weighted branch selection: carrier 60%, scavenger 20%, leaf_cutter 20%
            chosen = None
            opts = []
            if want_carrier: opts.append(("carrier",     0.60))
            if want_scav:    opts.append(("scavenger",   0.20))
            if want_lc:      opts.append(("leaf_cutter", 0.20))
            if opts:
                cumulative, chosen = 0, opts[0][0]
                for name, weight in opts:
                    cumulative += weight
                    if self.branch_val < cumulative / sum(w for _,w in opts):
                        chosen = name; break

            if chosen == "carrier" and game_stats['food'] >= ADVANCE_COST_CARRIER:
                game_stats['food'] -= ADVANCE_COST_CARRIER; self.role = "carrier"
                self.food_delivered = 0; self.max_health = CARRIER_MAX_HEALTH; self.health = self.max_health
                self.speed = CARRIER_SPEED; self.carry_amount = CARRIER_CARRY; seen_roles.add("carrier")
            elif chosen == "scavenger" and game_stats['food'] >= ADVANCE_COST_SCAVENGER:
                game_stats['food'] -= ADVANCE_COST_SCAVENGER; self.role = "scavenger"
                self.food_delivered = 0; self.max_health = SCAVENGER_MAX_HEALTH; self.health = self.max_health
                self.speed = SCAVENGER_SPEED; self.carry_amount = 1; seen_roles.add("scavenger")
            elif chosen == "leaf_cutter" and game_stats['food'] >= ADVANCE_COST_LEAF_CUTTER:
                game_stats['food'] -= ADVANCE_COST_LEAF_CUTTER; self.role = "leaf_cutter"
                self.food_delivered = 0; self.max_health = LEAF_CUTTER_MAX_HEALTH; self.health = self.max_health
                self.speed = LEAF_CUTTER_SPEED; self.carry_amount = 0
                self._carried_leaf = None; seen_roles.add("leaf_cutter")

        elif self.role == "scavenger" and self.food_delivered >= SCAVENGER_ADVANCE_FOOD:
            if advancement_toggles.get("harvester", False) and game_stats['food'] >= ADVANCE_COST_HARVESTER:
                game_stats['food'] -= ADVANCE_COST_HARVESTER; self.role = "harvester"
                self.food_delivered = 0; self.max_health = HARVESTER_MAX_HEALTH; self.health = self.max_health
                self.speed = HARVESTER_SPEED; seen_roles.add("harvester")

        elif self.role == "carrier" and self.food_delivered >= CARRIER_ADVANCE_FOOD:
            if advancement_toggles.get("porter", False) and game_stats['food'] >= ADVANCE_COST_PORTER:
                game_stats['food'] -= ADVANCE_COST_PORTER; self.role = "porter"
                self.food_delivered = 0; self.max_health = PORTER_MAX_HEALTH; self.health = self.max_health
                self.speed = PORTER_SPEED; self.carry_amount = PORTER_CARRY; seen_roles.add("porter")

        elif self.role == "leaf_cutter" and self.food_delivered >= LEAF_CUTTER_ADVANCE_FOOD:
            if advancement_toggles.get("aphid_farmer", False) and game_stats['food'] >= ADVANCE_COST_APHID_FARMER:
                game_stats['food'] -= ADVANCE_COST_APHID_FARMER
                self.role = "aphid_farmer"
                self.food_delivered = 0
                self.max_health = APHID_FARMER_MAX_HEALTH
                self.health     = self.max_health
                self.speed      = APHID_FARMER_SPEED
                seen_roles.add("aphid_farmer")

        elif self.role == "aphid_farmer" and self.food_delivered >= LEAF_CUTTER_ADVANCE_FOOD:
            pass  # aphid_farmer is the end of its branch

        elif self.role == "porter" and self.food_delivered >= PORTER_ADVANCE_FOOD:
            if advancement_toggles.get("hauler", False) and game_stats['food'] >= ADVANCE_COST_HAULER:
                game_stats['food'] -= ADVANCE_COST_HAULER; self.role = "hauler"
                self.food_delivered = 0; self.max_health = HAULER_MAX_HEALTH; self.health = self.max_health
                self.speed = HAULER_SPEED; self.carry_amount = HAULER_CARRY; seen_roles.add("hauler")

        if self.role != initial_role:
            play_sound(sfx_advance)
            # Refresh cached role flags after evolution
            r = self.role
            self._is_combat    = r in ("guard","poison_ant","fire_ant","soldier","major_soldier","super_major")
            self._is_regen     = r in ("guard","poison_ant","fire_ant","soldier","major_soldier","super_major","undertaker","gravekeeper","necrophorist")
            self._is_noncombat = r in ("forager","scout","carrier","porter","hauler","undertaker","gravekeeper","necrophorist","scavenger","harvester","leaf_cutter","aphid_farmer")
            self._is_retrieval = r in ("undertaker","gravekeeper","necrophorist")
            self.atk_dmg   = Ant._calc_atk_dmg(r)
            self.atk_range = Ant._calc_atk_range(r)


    def update(self, food_list, anthills, game_stats, dead_ants, dead_enemies,
               beetles, caterpillars, antlions, lizards, streams, speed_mult=1.0):
        """Per-frame ant logic. Priority order:
        1. Check evolution  2. Stream repulsion  3. Random/toxic damage
        4. Health regen (combat roles)  5. Attack enemies  6. Deposit pheromone
        7. Flee threats (non-combat)  8. Chase enemies (combat)
        9. State machine (wander/gather/return/carry)  10. Anti-stuck nudge
        11. Move and clamp to play area
        """
        if not self.alive: return
        # _tick = real frames this update stands for. In fast graphics most ants
        # update every other frame (speed_mult 2), so timers, chances and
        # movement are scaled by it to keep gameplay identical to best graphics.
        _tick = 2 if speed_mult >= 2.0 else 1

        if _tick == 2 or pygame._frame_counter % 2 == self._evo_offset:
            self.check_evolution(game_stats)

        if self.repulsion_timer > 0:
            self.repulsion_timer -= _tick
            self.pos += self.repulsion_dir * self.speed * 1.3 * speed_mult
            self.pos.x = max(5, min(MAP_W-5, self.pos.x))
            self.pos.y = max(5, min(MAP_H-5, self.pos.y))
            self.angle = math.degrees(math.atan2(self.repulsion_dir.y, self.repulsion_dir.x))
            self.leg_phase += 0.22
            return

        if random.random() < DEATH_CHANCE * _tick: self.health -= STOCHASTIC_DAMAGE
        # Toxic check runs on ~1/3 of updates in fast graphics; damage is scaled to match
        _tox_mult = 3 * _tick if fast_graphics else 1
        if not self._is_retrieval and dead_ants and (not fast_graphics or pygame._frame_counter % 3 == int(self.pos.x) % 3):
            _AVOID_RADIUS_SQ = _TOXIC_AVOID_RADIUS_SQ  # precomputed module constant
            for da in _dead_ant_grid.nearby(self.pos.x, self.pos.y):
                _da_vec = self.pos - da.pos
                _da_dist_sq = _da_vec.length_squared()
                if _da_dist_sq < 1225:  # TOXIC_RADIUS^2 — take damage
                    self.health -= TOXIC_DAMAGE * _tox_mult
                elif _da_dist_sq < _AVOID_RADIUS_SQ and self.state == "wandering" and self._exit_t <= 0:
                    _hp = _nearest_anthill_pos(self.pos)
                    _exit = (_nest_exit(self.pos, _hp)
                             if self.pos.distance_to(_hp) < NEST_EXIT_DIST * 0.6 else None)
                    if _exit is not None:
                        # At the nest: pick the clearest way out and stick to it
                        self.target = _exit
                        self._exit_t = self.wander_timer = int(self.pos.distance_to(_exit) / self.speed)
                    # Steer away from dead ant pile during wandering
                    elif _da_dist_sq > 0:
                        away = _da_vec.normalize() * TOXIC_RADIUS * 1.5
                        self.target = pygame.Vector2(
                            max(15, min(MAP_W-15, self.pos.x + away.x)),
                            max(15, min(MAP_H-15, self.pos.y + away.y))
                        )
                    break
        if self.health <= 0:
            self._die(dead_ants, game_stats); return

        self.attack_timer = max(0, self.attack_timer - _tick)
        if self._exit_t > 0: self._exit_t -= _tick

        if self._is_regen and self.attack_timer == 0:
            if self.role == "fire_ant":
                regen = FIRE_ANT_REGEN_RATE
            elif self.role == "super_major":
                regen = SUPER_MAJOR_REGEN_RATE
            else:
                regen = HEALTH_REGEN_RATE
            self.health = min(self.max_health, self.health + regen * _tick)

        if self._is_combat and self.attack_timer == 0:
            dmg = self.atk_dmg
            atk_range = self.atk_range

            # Use spatial grid — only check enemies in nearby cells
            for _e in _enemy_grid.nearby(self.pos.x, self.pos.y):
                if not _e.alive: continue
                _dist = self.pos.distance_to(_e.pos)
                _is_lz  = isinstance(_e, Lizard)
                _is_cat = isinstance(_e, Caterpillar)
                _is_al  = isinstance(_e, Antlion)
                _thresh = atk_range + (25 if _is_lz else (10 if _is_al else (4 if _is_cat else 0)))
                if _dist < _thresh:
                    if _is_lz:
                        _e.take_damage(dmg, game_stats)
                        if not _e.alive:
                            self.kill_count += math.sqrt(_e.max_health / LIZARD_MAX_HEALTH) * 10
                    elif _is_cat:
                        _e.take_damage(dmg)
                        if not _e.alive:
                            self.kill_count += math.sqrt(_e.max_health / CATERPILLAR_MAX_HEALTH)
                    elif _is_al:
                        _e.take_damage(dmg, game_stats)
                        if not _e.alive:
                            self.kill_count += math.sqrt(_e.max_health / ANTLION_MAX_HEALTH)
                    elif isinstance(_e, EnemyAnt):
                        _e.take_damage(dmg, game_stats)
                        if not _e.alive:
                            self.kill_count += 1.0
                    else:  # Beetle
                        _e.take_damage(dmg, game_stats)
                        if not _e.alive:
                            self.kill_count += math.sqrt(_e.max_health / BEETLE_MAX_HEALTH)
                    self.attack_timer = (POISON_ANT_ATTACK_COOLDOWN if self.role == "poison_ant" else BEETLE_ATTACK_COOLDOWN)
                    break

        # Attack enemy ants and enemy anthill if in range (combat roles only)
        _my_rally = self._rally
        _sieging = (_my_rally is not None and _my_rally.kind == "siege"
                    and _my_rally.target.alive and self._is_combat)
        if _sieging and self.attack_timer == 0:
            # Sieging ants hit the anthill first, with extra reach
            if self.pos.distance_to(_my_rally.target.pos) < self.atk_range + 20 + SIEGE_REACH_BONUS:
                _my_rally.target.take_damage(self.atk_dmg)
                self.attack_timer = (POISON_ANT_ATTACK_COOLDOWN if self.role == "poison_ant" else BEETLE_ATTACK_COOLDOWN)
        if self._is_combat and self.attack_timer == 0:
            for _e in _enemy_grid.nearby(self.pos.x, self.pos.y):
                if not _e.alive: continue
                if isinstance(_e, EnemyAnt):
                    if self.pos.distance_to(_e.pos) < self.atk_range + BEETLE_ATTACK_RANGE:
                        _e.take_damage(self.atk_dmg, game_stats)
                        self.attack_timer = (POISON_ANT_ATTACK_COOLDOWN if self.role == "poison_ant" else BEETLE_ATTACK_COOLDOWN)
                        if not _e.alive:
                            self.kill_count += 1
                        break
            if self.attack_timer == 0:  # no enemy ant hit — try anthill
                for _eh in enemy_anthills:
                    if _eh.alive and self.pos.distance_to(_eh.pos) < self.atk_range + 20:
                        _eh.take_damage(self.atk_dmg)
                        self.attack_timer = (POISON_ANT_ATTACK_COOLDOWN if self.role == "poison_ant" else BEETLE_ATTACK_COOLDOWN)
                        break

        gx, gy = int(self.pos.x//GRID_SIZE), int(self.pos.y//GRID_SIZE)
        if 0<=gx<COLS and 0<=gy<ROWS and (_tick == 2 or pygame._frame_counter % 2 == 0):
            mult = 10.0 if self.state == "returning" else 0.5
            pheromone_grid[gx][gy] = min(pheromone_grid[gx][gy] + deposit_strength*mult, MAX_PHEROMONE)
            active_pheromone_cells.add((gx, gy))

        move_dir = pygame.Vector2(0.0, 0.0)

        # Leaf detour — steer around a leaf set by push_away this frame.
        _detour_moved = False
        if self._detour is not None:
            d_dist = self.pos.distance_to(self._detour)
            if d_dist > 4:
                _det_dir = (self._detour - self.pos).normalize()
                self.pos += _det_dir * self.speed * 2.0  # 2× speed to clear leaf fast
                self.angle = math.degrees(math.atan2(_det_dir.y, _det_dir.x))
                if not fast_graphics: self.leg_phase += 0.22
                self.pos.x = max(5, min(MAP_W-5, self.pos.x))
                self.pos.y = max(5, min(MAP_H-5, self.pos.y))
                _detour_moved = True
            self._detour = None  # always clear — re-set next frame if still overlapping
            if self.state != "carrying_body":
                return  # only skip state machine for non-carrying states

        # Ants bringing food home ignore all enemy avoidance once close to an anthill,
        # so deliveries aren't turned back at the door.
        _home_run = False
        if self.state in ("returning", "carrying_enemy") and anthills:
            _hr = _nearest_anthill_pos(self.pos)
            _home_run = (self.pos.x - _hr.x) ** 2 + (self.pos.y - _hr.y) ** 2 < RETURN_NO_FLEE_DIST ** 2

        # Bird flee — ALL ants (combat and noncombat) run from the bird
        for _bird in (() if _home_run else birds):
            if _bird.alive and self.pos.distance_to(_bird.pos) < BIRD_FLEE_RADIUS:
                fd = (self.pos - _bird.pos)
                if fd.length() > 0:
                    self.pos += fd.normalize() * self.speed * 2.0 * speed_mult
                    self.pos.x = max(5, min(MAP_W-5, self.pos.x))
                    self.pos.y = max(5, min(MAP_H-5, self.pos.y))
                if self.state != "carrying_body":
                    return  # skip state machine while fleeing (not if carrying)

        # Fleeing logic — use spatial grid to avoid scanning all enemies
        # Ants committed to delivering push through enemy ants (so food always gets home)
        # but still flee from deadly threats like beetles and lizards.
        _delivering = self.state in ("returning", "carrying_enemy", "carrying_body")
        if self._is_noncombat and not _home_run:
            fled = False
            for _e in _enemy_grid.nearby(self.pos.x, self.pos.y):
                if not _e.alive: continue
                _is_lz = isinstance(_e, Lizard)
                _is_al = isinstance(_e, Antlion)
                _is_beetle = isinstance(_e, Beetle)
                # Delivering ants ignore enemy ants but still flee beetles/lizards/antlions
                if _delivering and not (_is_lz or _is_al or _is_beetle):
                    continue
                _flee_r = 120 if _is_lz else (getattr(_e, 'pit_radius', 0) + 20 if _is_al else 60)
                if self.pos.distance_to(_e.pos) < _flee_r:
                    fd = (self.pos - _e.pos)
                    if fd.length() > 0:
                        # Leaf-cutters flee at full carrier speed despite their normal slowdown
                        _flee_spd = CARRIER_SPEED * 1.5 if self.role in ("leaf_cutter","aphid_farmer") else self.speed * 1.5
                        self.pos += fd.normalize() * _flee_spd * speed_mult
                        self.pos.x = max(5, min(MAP_W-5, self.pos.x))
                        self.pos.y = max(5, min(MAP_H-5, self.pos.y))
                    fled = True
                    break
            if fled and not _delivering: return
            if fled and _delivering and self.state != "carrying_body": return

        if self._is_combat:
            # Find nearest enemy using spatial grid
            _best_e, _best_d = None, 999999
            for _e in _enemy_grid.nearby(self.pos.x, self.pos.y, radius=2):
                if not _e.alive: continue
                if _sieging:
                    _thresh = SIEGE_SELF_DEFENSE_R  # stay on the anthill; fight only what's adjacent
                else:
                    _thresh = 300 if isinstance(_e, Lizard) else 150
                d = self.pos.distance_to(_e.pos)
                if d < _best_d and d < _thresh:
                    _best_d, _best_e = d, _e
            target_enemy = _best_e
            # Swarm: a guard called in by another guard goes after that enemy ant
            if self._swarm_t is not None:
                self._swarm_timer -= _tick
                _st = self._swarm_t
                if (not _st.alive or self._swarm_timer <= 0 or _sieging
                        or self.pos.distance_to(_st.pos) > SWARM_FOLLOW_MAX):
                    self._swarm_t = None
                elif target_enemy is None:
                    target_enemy = _st
            # Whoever engages an enemy ant calls nearby free guards to swarm it
            if target_enemy is not None and not _sieging and isinstance(target_enemy, EnemyAnt):
                _swarm_call(target_enemy)
            # Home defense — if a nearby home anthill is under attack, go after its attacker
            # (with several anthills, each ant defends the nearest one under attack)
            if target_enemy is None and not _sieging:
                _def_d = DEFEND_RADIUS
                for _hh in anthills:
                    if _hh.under_attack_timer > 0 and _hh.threat is not None and _hh.threat.alive:
                        _hd = self.pos.distance_to(_hh.pos)
                        if _hd < _def_d:
                            _def_d, target_enemy = _hd, _hh.threat

            if target_enemy:
                self.target = target_enemy.pos
                _cd = self.pos.distance_to(self.target)
                # Close to just inside attack range, never past the enemy: the step is
                # clamped so ants don't overshoot and jitter back and forth (most visible
                # in fast graphics, where ants move in 2x steps every other frame).
                _stop = max(2.0, self.atk_range * 0.6)
                if _cd > _stop:
                    move_dir = (self.target - self.pos) / _cd
                    self.pos += move_dir * min(self.speed * speed_mult, _cd - _stop)
                elif _cd > 0:
                    move_dir = (self.target - self.pos) / _cd  # in range: just face the enemy
                if move_dir.length() > 0:
                    self.angle = math.degrees(math.atan2(move_dir.y, move_dir.x))
                    self.leg_phase += 0.22
                self.pos.x = max(5,min(MAP_W-5,self.pos.x))
                self.pos.y = max(5,min(MAP_H-5,self.pos.y))
                return

        if self.state == "wandering":
            if self.role in ("undertaker", "gravekeeper", "necrophorist"):
                for da in dead_ants:
                    if not da.being_carried and self.pos.distance_to(da.pos) < 50:
                        da.being_carried = True; self.dead_body = da
                        # Compute outward angle at pickup — away from nearest anthill.
                        # Try several angles and pick the first that doesn't point into a leaf.
                        _p_ah = _nearest_anthill_pos(self.pos)
                        _p_dx = self.pos.x - _p_ah.x
                        _p_dy = self.pos.y - _p_ah.y
                        _base_ang = (math.atan2(_p_dy, _p_dx)
                            if (_p_dx or _p_dy) else random.uniform(0, math.tau))
                        _carry_ang = _base_ang
                        for _try_off in [0, 45, -45, 90, -90, 135, -135, 180]:
                            _test_ang = _base_ang + math.radians(_try_off)
                            _test_x = self.pos.x + math.cos(_test_ang) * 60
                            _test_y = self.pos.y + math.sin(_test_ang) * 60
                            if not any(math.hypot(_test_x-_lx, _test_y-_ly) < LEAF_RADIUS + 15
                                       for _lx, _ly in _settled_leaves):
                                _carry_ang = _test_ang
                                break
                        self._carry_angle = _carry_ang
                        # Compute and STORE the drop target once — stable for the whole journey.
                        # The drop must be at least UNDERTAKER_MIN_CARRY ahead of the PICKUP
                        # position (not just UNDERTAKER_DROP_RADIUS from the anthill), so the
                        # ant always has to walk before it can drop.
                        _p_cur_dist = math.hypot(_p_dx, _p_dy)
                        _p_drop_dist = max(_p_cur_dist, UNDERTAKER_DROP_RADIUS)
                        _raw_drop = pygame.Vector2(
                            _p_ah.x + math.cos(_carry_ang) * _p_drop_dist,
                            _p_ah.y + math.sin(_carry_ang) * _p_drop_dist
                        )
                        # Ensure the drop is at least UNDERTAKER_MIN_CARRY px from pickup
                        _pickup_v = pygame.Vector2(self.pos)
                        _raw_to_drop = _raw_drop - _pickup_v
                        if _raw_to_drop.length() < UNDERTAKER_MIN_CARRY:
                            # Push the drop further out along carry direction
                            _raw_drop = _pickup_v + pygame.Vector2(
                                math.cos(_carry_ang), math.sin(_carry_ang)
                            ) * (UNDERTAKER_MIN_CARRY + 20)
                        self._carry_drop = pygame.Vector2(
                            max(20, min(MAP_W-20, _raw_drop.x)),
                            max(20, min(MAP_H-20, _raw_drop.y))
                        )
                        # Pre-nudge the ant away from its current position to avoid
                        # being immediately detoured back into the leaf it just picked from
                        self.pos.x += math.cos(_carry_ang) * 8
                        self.pos.y += math.sin(_carry_ang) * 8
                        self.pos.x = max(5, min(MAP_W-5, self.pos.x))
                        self.pos.y = max(5, min(MAP_H-5, self.pos.y))
                        self.state = "carrying_body"; break

            if self.state == "wandering" and self.role in ("scavenger", "harvester"):
                for de in dead_enemies:
                    if not de.being_carried and self.pos.distance_to(de.pos) < 50:
                        de.being_carried = True; self.dead_body = de
                        self.state = "carrying_enemy"; break

            if self.state == "wandering":
                if self.role in ("undertaker", "gravekeeper", "necrophorist"):
                    nd, n_da = 999999, None
                    for da in dead_ants:
                        if not da.being_carried:
                            d = self.pos.distance_to(da.pos)
                            if d < nd: nd, n_da = d, da
                    if n_da:
                        # Only head to target if not inside a leaf
                        if not any(math.hypot(n_da.pos.x-_lx, n_da.pos.y-_ly) < LEAF_RADIUS
                                   for _lx, _ly in _settled_leaves):
                            self.target = n_da.pos
                elif self.role in ("scavenger", "harvester"):
                    nd, n_de = 999999, None
                    for de in dead_enemies:
                        if not de.being_carried:
                            d = self.pos.distance_to(de.pos)
                            if d < nd: nd, n_de = d, de
                    if n_de:
                        self.target = n_de.pos
                elif self.role in ("forager", "scout", "carrier", "porter", "hauler"):
                    for f in _food_grid.nearby(self.pos.x, self.pos.y):
                        if f._taken: continue
                        if self.pos.distance_to(f.pos) < 80:
                            # Skip food items that are inside a settled leaf
                            _f_in_leaf = any(
                                math.hypot(f.pos.x - _lx, f.pos.y - _ly) < LEAF_RADIUS
                                for _lx, _ly in _settled_leaves
                            )
                            if not _f_in_leaf:
                                self.target = f.pos; self.state = "gathering"; break

            # Forage call: ants sent to forage_point head there, then forget it.
            # Also cleared if ant is no longer wandering (found food, carrying, etc.)
            _FORAGE_ROLES = ("forager","scout","carrier","porter","hauler","harvester","scavenger")
            if self._forage_target is not None and self.role in _FORAGE_ROLES:
                if self.state != "wandering":
                    self._forage_target = None  # ant is busy — forget forage point
                else:
                    _ft = pygame.Vector2(self._forage_target)
                    _fd = self.pos.distance_to(_ft)
                    if _fd > 30:
                        # Still travelling — override wander target
                        self.target = _ft
                        self.wander_timer = max(self.wander_timer, 30)
                    else:
                        # Arrived — forget the forage point
                        self._forage_target = None
            # Rally point: guard-class ants (not undertakers) steer toward it.
            # Within RALLY_WANDER_RADIUS they pick random local targets (loose patrol).
            _RALLY_ROLES = ("guard","fire_ant","soldier","major_soldier","super_major","poison_ant")
            _rally_active_for_ant = False
            _my_rally = self._rally
            if (_my_rally is not None and _my_rally.kind == "defend" and self._is_combat
                    and not _sieging):
                # Home defence — patrol a ring around the anthill; each ant drifts
                # around its own arc so the ring stays covered
                _hp = _my_rally.target.pos
                if self.wander_timer <= 0 or self.pos.distance_to(self.target) < 8:
                    self._siege_angle += random.uniform(-0.6, 0.6)
                    self.wander_timer = random.randint(60, 140)
                _rr = DEFEND_RING_RADIUS + random.uniform(-10, 10)
                self.target = pygame.Vector2(
                    max(15, min(MAP_W-15, _hp.x + math.cos(self._siege_angle) * _rr)),
                    max(15, min(MAP_H-15, _hp.y + math.sin(self._siege_angle) * _rr * 0.8)))
                _rally_active_for_ant = True
            elif _sieging:
                # Siege — close in on the anthill itself, each ant at its own spot around it
                _hp = _my_rally.target.pos
                _spot = pygame.Vector2(
                    max(15, min(MAP_W-15, _hp.x + math.cos(self._siege_angle) * 18)),
                    max(15, min(MAP_H-15, _hp.y + math.sin(self._siege_angle) * 18)))
                self.target = _spot
                self.wander_timer = max(self.wander_timer, 30)
                _rally_active_for_ant = True
            elif _my_rally is not None and self.role in _RALLY_ROLES:
                _rp = pygame.Vector2(_my_rally.point)
                _rd = self.pos.distance_to(_rp)
                _RALLY_WANDER_RADIUS = 120
                if _rd > _RALLY_WANDER_RADIUS:
                    # Outside radius — head toward rally
                    self.target = _rp
                    self.wander_timer = max(self.wander_timer, 60)
                    _rally_active_for_ant = True
                else:
                    # Inside radius — patrol locally; set new target only when timer expires
                    _rally_active_for_ant = True
                    if self.wander_timer <= 0:
                        _angle = random.uniform(0, math.tau)
                        _dist  = random.uniform(30, _RALLY_WANDER_RADIUS * 0.7)
                        self.target = pygame.Vector2(
                            max(15, min(MAP_W-15, _rp.x + math.cos(_angle)*_dist)),
                            max(15, min(MAP_H-15, _rp.y + math.sin(_angle)*_dist)))
                        self.wander_timer = random.randint(90, 180)
            _has_forage = self._forage_target is not None
            _tending = (min(aphid_farms, key=lambda af: self.pos.distance_to(af.pos))
                        if self.role == "aphid_farmer" and aphid_farms else None)
            # Skip generic wander target if rally or forage is directing this ant
            if not _has_forage and not _rally_active_for_ant and (self.pos.distance_to(self.target) < 10 or self.wander_timer <= 0):
                if _tending is not None:   # aphid farmers patrol around their farm
                    _ang = random.uniform(0, math.tau)
                    _r   = random.uniform(10, APHID_FARM_WANDER_RADIUS)
                    tx = _tending.pos.x + math.cos(_ang) * _r
                    ty = _tending.pos.y + math.sin(_ang) * _r
                else:
                    tx = self.pos.x + random.randint(-120,120)
                    ty = self.pos.y + random.randint(-120,120)
                tx = max(15, min(MAP_W-15, tx))
                ty = max(15, min(MAP_H-15, ty))
                # Avoid picking a wander target inside a settled leaf
                if not any(math.hypot(tx-_lx, ty-_ly) < LEAF_RADIUS+10
                           for _lx, _ly in _settled_leaves):
                    self.target = pygame.Vector2(tx, ty)
                self.wander_timer = random.randint(40, 100)
            self.wander_timer -= _tick

            if self.pos.distance_to(self.target) > 1:
                move_dir = (self.target - self.pos).normalize()
                home_pos = _nearest_anthill_pos(self.pos)
                near_home = self.pos.distance_to(home_pos) < 80

                if _tending is None and not near_home and 0<=gx<COLS and 0<=gy<ROWS and pheromone_grid[gx][gy] > 0.1 and len(active_pheromone_cells) < 8000:
                    # Three scent samples 18 px ahead, 35 degrees left and right
                    # (plain float maths: same values as the earlier Vector2 version)
                    ar = math.radians(self.angle)
                    _px, _py = self.pos.x, self.pos.y
                    _fx = _px + math.cos(ar) * 18;           _fy = _py + math.sin(ar) * 18
                    _lx_ = _px + math.cos(ar - _SENSE_ANG) * 18; _ly_ = _py + math.sin(ar - _SENSE_ANG) * 18
                    _rx_ = _px + math.cos(ar + _SENSE_ANG) * 18; _ry_ = _py + math.sin(ar + _SENSE_ANG) * 18
                    _g = int(_fx // GRID_SIZE), int(_fy // GRID_SIZE)
                    ph_f = pheromone_grid[_g[0]][_g[1]] if 0 <= _g[0] < COLS and 0 <= _g[1] < ROWS else 0.0
                    _g = int(_lx_ // GRID_SIZE), int(_ly_ // GRID_SIZE)
                    ph_l = pheromone_grid[_g[0]][_g[1]] if 0 <= _g[0] < COLS and 0 <= _g[1] < ROWS else 0.0
                    _g = int(_rx_ // GRID_SIZE), int(_ry_ // GRID_SIZE)
                    ph_r = pheromone_grid[_g[0]][_g[1]] if 0 <= _g[0] < COLS and 0 <= _g[1] < ROWS else 0.0
                    if PHEROMONE_FOLLOW_OUTWARD:
                        # Trails are laid by ants carrying food home, so the food end is
                        # the end away from the nest: ignore samples that lead homeward.
                        _awx, _awy = _px - home_pos.x, _py - home_pos.y
                        if (_fx - _px) * _awx + (_fy - _py) * _awy < 0: ph_f = 0.0
                        if (_lx_ - _px) * _awx + (_ly_ - _py) * _awy < 0: ph_l = 0.0
                        if (_rx_ - _px) * _awx + (_ry_ - _py) * _awy < 0: ph_r = 0.0
                    mx_ph = max(ph_f, ph_l, ph_r)

                    if mx_ph > 0.01:
                        best_pos = pygame.Vector2(_fx, _fy)
                        if mx_ph == ph_l and ph_l > ph_f: best_pos = pygame.Vector2(_lx_, _ly_)
                        if mx_ph == ph_r and ph_r > ph_l and ph_r > ph_f: best_pos = pygame.Vector2(_rx_, _ry_)

                        # Don't follow pheromones toward a settled leaf
                        # (uses the _settled_leaves cache built once per frame)
                        _near_leaf = any(
                            math.hypot(best_pos.x - _lx, best_pos.y - _ly) < LEAF_RADIUS + 6
                            for _lx, _ly in _settled_leaves
                        )
                        if not _near_leaf:
                            tv  = (best_pos - self.pos).normalize()
                            inf = pheromone_influence * 0.8
                            _blend = move_dir*(1-inf) + tv*inf
                            if _blend.length_squared() > 1e-9:  # opposite vectors can cancel out
                                move_dir = _blend.normalize()

        elif self.state == "carrying_body":
            # Undertaker carries dead ants to a fixed drop point computed at pickup.
            # The drop point never changes mid-journey, preventing oscillation.
            # (Body position synced to ant after all movement at bottom of update)
            # Fallback: if drop point is missing, compute it now (should not happen)
            if self._carry_drop is None:
                _p_ah = _nearest_anthill_pos(self.pos)
                _ang  = self._carry_angle if self._carry_angle is not None else random.uniform(0, math.tau)
                _dist = max(self.pos.distance_to(_p_ah), UNDERTAKER_DROP_RADIUS)
                self._carry_drop = pygame.Vector2(
                    max(20, min(MAP_W-20, _p_ah.x + math.cos(_ang) * _dist)),
                    max(20, min(MAP_H-20, _p_ah.y + math.sin(_ang) * _dist))
                )
            drop = self._carry_drop
            self.target = drop
            _to_drop = drop - self.pos

            if _to_drop.length() > 15:
                move_dir = _to_drop.normalize()
                # If stuck, deflect to navigate around obstacles
                if self.stuck_timer > 30:
                    _deflect = math.radians(random.choice([-70, -45, 45, 70]))
                    _cur_ang = math.atan2(move_dir.y, move_dir.x) + _deflect
                    move_dir = pygame.Vector2(math.cos(_cur_ang), math.sin(_cur_ang))
                    self.stuck_timer = 0
            else:
                # Arrived at drop point — drop the body
                if self.dead_body in dead_ants:
                    dead_ants.remove(self.dead_body)
                    self.kill_count += 1; self.food_delivered += 1; game_stats['score'] += 10
                    play_sound(sfx_drop_ant)
                self.dead_body = None
                self._carry_angle = None; self._carry_drop = None
                self.state = "wandering"

        elif self.state in ("returning", "carrying_enemy"):
            # With highways, a carrier may head for a farther anthill if riding a
            # road there is quicker (re-checked every ROAD_REPLAN_FRAMES).
            if _roads and len(anthills) > 1:
                self._home_t -= _tick
                if self._home_pick is None or self._home_pick not in anthills or self._home_t <= 0:
                    self._home_t = ROAD_REPLAN_FRAMES
                    self._home_pick = _choose_home(self.pos.x, self.pos.y, self._home_pick)
                home = self._home_pick.pos
            else:
                home = _nearest_anthill_pos(self.pos)
            self.target = home  # keep target updated for detour system
            _home_dist = self.pos.distance_to(home)
            if _home_dist > 2:
                move_dir = (home - self.pos).normalize()
            if self.dead_body: self.dead_body.pos = pygame.Vector2(self.pos)
            if _home_dist < 15:
                if self.state == "carrying_enemy" and self.dead_body in dead_enemies:
                    dead_enemies.remove(self.dead_body)
                    game_stats['food'] += self.dead_body.food_value
                    game_stats['food_gathered'] = game_stats.get('food_gathered', 0) + self.dead_body.food_value
                    game_stats['score'] += self.dead_body.food_value * 5
                    self.kill_count += 1; self.food_delivered += 1
                    play_sound(sfx_dead_enemy)
                elif self.state == "returning":
                    game_stats['food'] += self.carry_amount; game_stats['score'] += self.carry_amount * 5
                    game_stats['food_gathered'] = game_stats.get('food_gathered', 0) + self.carry_amount
                    self.food_delivered += 1
                    play_sound(sfx_food)
                self.dead_body = None; self.state = "wandering"
                self._home_pick = None

        elif self.state == "gathering":
            if self.pos.distance_to(self.target) > 2:
                move_dir = (self.target - self.pos).normalize()
            food_found = False
            for f in _food_grid.nearby(self.pos.x, self.pos.y):
                if not f._taken and self.pos.distance_to(f.pos) < 10:
                    try:
                        food_list.remove(f)
                    except ValueError:
                        f._taken = True; continue  # already removed elsewhere
                    f._taken = True
                    self.state = "returning"; food_found = True; break
            if not food_found and self.pos.distance_to(self.target) <= 2:
                self.state = "wandering"; self.wander_timer = 0
            # Give up if stuck near a leaf for too long — can't reach the food
            elif not food_found and self.stuck_timer > 60:
                self.state = "wandering"; self.wander_timer = 0; self.stuck_timer = 0

        # Leaf-cutter states
        elif self.state == "lc_fetching":
            # Walk to the target leaf
            lf = getattr(self, '_lc_target_leaf', None)
            if lf is None or lf not in leaves:
                self.state = "wandering"
            else:
                dist = math.hypot(self.pos.x - lf.x, self.pos.y - lf.y)
                # Store leaf pos in self.target each frame so detour uses correct goal
                self.target = pygame.Vector2(lf.x, lf.y)
                if dist < LEAF_RADIUS + 10:
                    # Pick it up — remove from map so it moves with us
                    self._carried_leaf = lf
                    if lf in leaves:
                        leaves.remove(lf)
                    self._lc_target_leaf = None
                    self.food_delivered += 1   # +1 action point toward evolution
                    play_sound(sfx_leaf_pick)
                    self.state = "lc_carrying"
                elif dist > 1:
                    move_dir = pygame.Vector2(lf.x - self.pos.x, lf.y - self.pos.y).normalize()

        elif self.state == "lc_carrying":
            # Auto-deliver to nearest anthill only when the toggle is on.
            # When off, the ant wanders freely holding the leaf, waiting for
            # a player click to instruct it (deliver or place).
            if auto_leaf_retrieval and anthills:
                _near = _nearest_anthill_pos(self.pos)
                self._lc_deliver_target = (_near.x, _near.y)
                self.state = "lc_delivering"
            else:
                # Wander freely while holding the leaf.
                if self.pos.distance_to(self.target) < 10 or self.wander_timer <= 0:
                    tx = self.pos.x + random.randint(-120, 120)
                    ty = self.pos.y + random.randint(-120, 120)
                    self.target = pygame.Vector2(max(15, min(MAP_W-15, tx)),
                                                max(15, min(MAP_H-15, ty)))
                    self.wander_timer = random.randint(40, 100)
                self.wander_timer -= _tick
                if self.pos.distance_to(self.target) > 1:
                    move_dir = (self.target - self.pos).normalize()

        elif self.state == "lc_placing":
            # Walk to _lc_place_target, then drop the leaf there
            tgt = getattr(self, '_lc_place_target', None)
            if tgt is None:
                self.state = "lc_carrying"
            else:
                # Keep self.target on the real destination: the movement step is
                # clamped to it and highway steering reads it (a stale target froze
                # or jittered carriers in place).
                self.target = pygame.Vector2(tgt[0], tgt[1])
                dist = math.hypot(self.pos.x - tgt[0], self.pos.y - tgt[1])
                if dist < 8:
                    # Drop the leaf here
                    lf = self._carried_leaf
                    if lf is not None:
                        lf.x = max(LEAF_RADIUS+5, min(MAP_W-LEAF_RADIUS-5, tgt[0]))
                        lf.y = max(LEAF_RADIUS+5, min(MAP_H-LEAF_RADIUS-5, tgt[1]))
                        lf.falling = False
                        lf.rest_y  = lf.y
                        if lf not in leaves:
                            leaves.append(lf)
                    self._carried_leaf = None
                    self._lc_place_target = None
                    self.food_delivered += 1   # +1 action point toward evolution
                    play_sound(sfx_leaf_place)
                    # Auto-seek next highlighted leaf if any are waiting
                    _next_leaf = None
                    for _lf in leaves:
                        if not _lf.falling and _lf in [l for l in leaves
                                if not any(getattr(a2, "_lc_target_leaf", None) is _lf
                                           for a2 in ants if a2.alive and a2 is not self)]:
                            _next_leaf = _lf
                            break
                    if _next_leaf is not None and auto_leaf_retrieval and anthills:
                        self._lc_target_leaf = _next_leaf
                        self.state = "lc_fetching"
                    else:
                        self.state = "wandering"
                else:
                    move_dir = pygame.Vector2(tgt[0] - self.pos.x, tgt[1] - self.pos.y).normalize()

        elif self.state == "lc_delivering":
            # Walk to the anthill, then deliver the leaf
            tgt = getattr(self, '_lc_deliver_target', None)
            if tgt is None:
                self.state = "lc_carrying"
            else:
                self.target = pygame.Vector2(tgt[0], tgt[1])   # see lc_placing note
                dist = math.hypot(self.pos.x - tgt[0], self.pos.y - tgt[1])
                if dist < 20:
                    # Deliver leaf
                    self._carried_leaf = None
                    self._lc_deliver_target = None
                    game_stats['leaves'] = game_stats.get('leaves', 0) + 1
                    game_stats['score']  += 20
                    self.food_delivered += 1   # +1 action point toward evolution
                    play_sound(sfx_leaf_place)
                    self.state = "wandering"
                else:
                    move_dir = pygame.Vector2(tgt[0] - self.pos.x, tgt[1] - self.pos.y).normalize()

        # Anti-stuck
        if self.state in ("wandering", "returning", "carrying_body", "carrying_enemy", "lc_fetching", "gathering"):
            if (gx, gy) == self.last_grid_pos: self.stuck_timer += _tick
            else: self.last_grid_pos = (gx, gy); self.stuck_timer = 0

            if self.stuck_timer > 90:
                if self.state == "lc_fetching":
                    # Stuck while fetching — approach leaf from a slight angle
                    _lf_stuck = getattr(self, "_lc_target_leaf", None)
                    if _lf_stuck is not None:
                        _ang_off = math.radians(random.randint(-45, 45))
                        _dx = _lf_stuck.x - self.pos.x; _dy = _lf_stuck.y - self.pos.y
                        _base = math.atan2(_dy, _dx)
                        _dist = math.hypot(_dx, _dy)
                        tx = self.pos.x + math.cos(_base + _ang_off) * min(_dist, 60)
                        ty = self.pos.y + math.sin(_base + _ang_off) * min(_dist, 60)
                        self.target = pygame.Vector2(max(20, min(MAP_W-20, tx)),
                                                    max(20, min(MAP_H-20, ty)))
                else:
                    # Pick a target that steers away from walls and map edges
                    near_wall = (self.pos.x < 40 or self.pos.x > MAP_W-40 or
                                 self.pos.y < 40 or self.pos.y > MAP_H-40)
                    if near_wall:
                        tx = MAP_W//2 + random.randint(-150, 150)
                        ty = MAP_H//2 + random.randint(-100, 100)
                    else:
                        ar = math.radians(self.angle + random.randint(-90, 90))
                        tx = self.pos.x + math.cos(ar) * 80
                        ty = self.pos.y + math.sin(ar) * 80
                    self.target = pygame.Vector2(max(20, min(MAP_W-20, tx)),
                                                max(20, min(MAP_H-20, ty)))
                self.wander_timer = 40; self.stuck_timer = 0

        # lc_placing and lc_delivering also carry a leaf — keep sync
        if self._carried_leaf is not None and self.state in ("lc_carrying", "lc_placing", "lc_delivering"):
            self._carried_leaf.x = self.pos.x
            self._carried_leaf.y = self.pos.y

        if move_dir.length() > 0 and not _detour_moved:
            _step = self.speed * speed_mult
            _dist_to_tgt = self.pos.distance_to(self.target)
            # Highways: ants travelling the same way as a nearby road steer onto it,
            # and move ROAD_SPEED_MULT× faster while on it.
            if _roads:
                # Rally / siege / forage ants plan a highway detour when it's quicker:
                # walk to the road (stage 0), ride it toward the exit point (stage 1).
                _rt = self.target          # point the road logic steers toward
                _rt_dist = _dist_to_tgt
                _dest = None
                if self.state == "wandering":
                    if self._rally is not None and self._is_combat:
                        _dest = (self._rally.target.pos if self._rally.kind in ("siege", "defend")
                                 else pygame.Vector2(self._rally.point))
                    elif self._forage_target is not None:
                        _dest = pygame.Vector2(self._forage_target)
                elif self.state in ("returning", "carrying_enemy") and len(anthills) > 1:
                    _dest = self.target      # chosen home (set in the returning state)
                if _dest is None or self.pos.distance_to(_dest) < ROAD_MIN_TRIP * 2:
                    self._road_plan = None
                else:
                    self._road_plan_t -= _tick
                    if self._road_plan_t <= 0:
                        self._road_plan_t = ROAD_REPLAN_FRAMES
                        _op = self._road_plan
                        if (_op is not None and _op[1] >= 1
                                and math.hypot(_dest.x - _op[2][0], _dest.y - _op[2][1]) < 60):
                            pass        # already riding toward the same destination: stay the course
                        else:
                            _np = _plan_road_route(self.pos.x, self.pos.y, _dest.x, _dest.y)
                            if _np is not None:
                                _np.append((_dest.x, _dest.y))
                            # still walking to an on-ramp: keep it unless the new one is elsewhere
                            if not (_np and _op and _op[1] == 0 and
                                    math.hypot(_np[0][0][0]-_op[0][0][0], _np[0][0][1]-_op[0][0][1]) < 60):
                                self._road_plan = _np
                    _pl = self._road_plan
                    if _pl is not None:
                        _wps = _pl[0]
                        if _pl[1] == 0:
                            _ev = pygame.Vector2(_wps[0][0] - self.pos.x, _wps[0][1] - self.pos.y)
                            if _ev.length() < ROAD_HALF_WIDTH * 0.7:
                                _pl[1] = 1                  # reached the road — start riding
                            else:
                                move_dir = _ev.normalize()  # head for the on-ramp
                        if _pl[1] >= 1:
                            # ride from waypoint to waypoint (junctions), then off at the last one;
                            # move on once inside the radius where road steering lets go
                            while _pl[1] < len(_wps) - 1 and math.hypot(_wps[_pl[1]][0] - self.pos.x,
                                                                        _wps[_pl[1]][1] - self.pos.y) < ROAD_MIN_TRIP * 0.4 + 6:
                                _pl[1] += 1
                            _xv = pygame.Vector2(_wps[_pl[1]])
                            if _pl[1] == len(_wps) - 1 and self.pos.distance_to(_xv) < 40:
                                self._road_plan = None      # reached the off-ramp
                            else:
                                _rt, _rt_dist = _xv, self.pos.distance_to(_xv)
                                if _rt_dist > 0.5:      # head for the next junction / off-ramp
                                    move_dir = (_xv - self.pos) / _rt_dist
                # Road proximity is refreshed every other frame (each ant on its own
                # parity); in between the previous result is reused. Ants updated only
                # every other frame (fast graphics) refresh on every update.
                if _tick == 2 or pygame._frame_counter % 2 == self._rn_parity:
                    self._rn_cache = _road_near(self.pos.x, self.pos.y)
                _rn = self._rn_cache
                if _rn is not None:
                    _rd, _rux, _ruy, _rcx, _rcy, (_rax, _ray, _cux, _cuy, _rln) = _rn
                    if _rd < ROAD_ATTRACT_DIST and _rt_dist > ROAD_MIN_TRIP * (0.4 if _rt is not self.target else 1.0):
                        # Use the road only if it actually leads toward the target:
                        # target lies near the road and further along it than the ant
                        # (measured along the road's straight chord).
                        _t_ant = (self.pos.x - _rax) * _cux + (self.pos.y - _ray) * _cuy
                        _t_tgt = (_rt.x - _rax) * _cux + (_rt.y - _ray) * _cuy
                        _t_tc  = 0.0 if _t_tgt < 0 else (_rln if _t_tgt > _rln else _t_tgt)
                        _tgt_off = math.hypot(_rt.x - (_rax + _cux * _t_tc),
                                              _rt.y - (_ray + _cuy * _t_tc))
                        _sg = 1.0 if _t_tgt > _t_ant else -1.0
                        # ...and the stretch of road under the ant isn't heading away from it
                        _along_ok = ((_rux * _sg) * (_rt.x - self.pos.x) + (_ruy * _sg) * (_rt.y - self.pos.y)
                                     > (-0.5 if _rt is not self.target else 0.0) * _rt_dist)
                        if _along_ok and _tgt_off < 150 and abs(_t_tgt - _t_ant) > (20 if _rt is not self.target else ROAD_MIN_TRIP * 0.5):
                            _pull = min(1.0, _rd / ROAD_HALF_WIDTH) * 0.6
                            _nd = pygame.Vector2(_rux * _sg, _ruy * _sg) * 0.75 + move_dir * 0.25
                            if _rd > 0.5:
                                _nd += pygame.Vector2((_rcx - self.pos.x) / _rd, (_rcy - self.pos.y) / _rd) * _pull
                            if _nd.length_squared() > 1e-9:
                                move_dir = _nd.normalize()
                    if _rd < ROAD_HALF_WIDTH:
                        _step *= ROAD_SPEED_MULT
            # Wandering guard-class ants turn smoothly instead of snapping to each new
            # heading (pheromone samples flip left/right frame to frame, which made the
            # big ants look like they were vibrating). Bigger ants turn more slowly.
            # (Skipped on the final approach so ants settle on the spot instead of circling it.)
            if self._is_combat and self.state == "wandering" and _dist_to_tgt > 25:
                _k = COMBAT_TURN_SMOOTH.get(self.role, 0.45)
                if _tick == 2: _k = 1 - (1 - _k) ** 2
                _hd = self._head * (1 - _k) + move_dir * _k
                if _hd.length_squared() > 1e-6:
                    move_dir = _hd.normalize()
                self._head = pygame.Vector2(move_dir)
            elif move_dir.length_squared() > 1e-9:
                self._head = pygame.Vector2(move_dir)
            # Clamp step so ant never overshoots target — prevents vibration in fast mode
            if _dist_to_tgt > 0 and _step > _dist_to_tgt:
                _step = _dist_to_tgt
            self.pos += move_dir * _step
            self.angle = math.degrees(math.atan2(move_dir.y, move_dir.x))
            if not fast_graphics: self.leg_phase += 0.22 * speed_mult
        # Sync carried objects to ant position AFTER all movement this frame
        if self.state == "carrying_body" and self.dead_body:
            self.dead_body.pos = pygame.Vector2(self.pos)

        hit_wall = False
        if self.pos.x <= 5:               self.pos.x = 5;               hit_wall = True
        elif self.pos.x >= MAP_W-5: self.pos.x = MAP_W-5;         hit_wall = True
        if self.pos.y <= 5:               self.pos.y = 5;               hit_wall = True
        elif self.pos.y >= MAP_H-5:      self.pos.y = MAP_H-5;         hit_wall = True
        if hit_wall and self.state in ("wandering", "lc_carrying"):
            # Pick a target that steers inward — bias toward map centre
            cx = MAP_W // 2
            cy = MAP_H // 2
            inward_x = self.pos.x + (cx - self.pos.x) * 0.5 + random.randint(-80, 80)
            inward_y = self.pos.y + (cy - self.pos.y) * 0.5 + random.randint(-80, 80)
            self.target = pygame.Vector2(
                max(30, min(MAP_W - 30, inward_x)),
                max(30, min(MAP_H - 30, inward_y))
            )
            self.wander_timer = random.randint(40, 80)

    def _die(self, dead_ants, game_stats):
        """Mark ant dead, drop any carried body or leaf, and trigger a
        Poison Ant's death burst."""
        self.alive = False
        game_stats['ants_killed'] += 1
        if self.dead_body:
            self.dead_body.being_carried = False
            self.dead_body = None

        # Leaf-cutter: drop carried leaf at death position
        if self._carried_leaf is not None:
            self._carried_leaf.x = self.pos.x
            self._carried_leaf.y = self.pos.y
            self._carried_leaf.falling = False
            self._carried_leaf.rest_y  = self.pos.y
            if self._carried_leaf not in leaves:
                leaves.append(self._carried_leaf)
            self._carried_leaf = None

        # Poison Ant: releases venom burst on death
        if self.role == "poison_ant":
            for b in beetles:
                if b.alive and self.pos.distance_to(b.pos) < POISON_ANT_DEATH_BURST_RANGE:
                    b.take_damage(POISON_ANT_DEATH_BURST, game_stats)
            for c in caterpillars:
                if c.alive and self.pos.distance_to(c.pos) < POISON_ANT_DEATH_BURST_RANGE:
                    c.take_damage(POISON_ANT_DEATH_BURST)
            for l in antlions:
                if l.alive and self.pos.distance_to(l.pos) < POISON_ANT_DEATH_BURST_RANGE:
                    l.take_damage(POISON_ANT_DEATH_BURST, game_stats)
            for lz in lizards:
                if lz.alive and self.pos.distance_to(lz.pos) < POISON_ANT_DEATH_BURST_RANGE:
                    lz.take_damage(POISON_ANT_DEATH_BURST, game_stats)
            # Enemy ants and enemy anthills are poisoned too
            for _pe in enemy_ants:
                if _pe.alive and self.pos.distance_to(_pe.pos) < POISON_ANT_DEATH_BURST_RANGE:
                    _pe.take_damage(POISON_ANT_DEATH_BURST, game_stats)
            for _peh in enemy_anthills:
                if _peh.alive and self.pos.distance_to(_peh.pos) < POISON_ANT_DEATH_BURST_RANGE + 20:
                    _peh.take_damage(POISON_ANT_DEATH_BURST)

        dead_ants.append(self)
        play_sound(sfx_ally_die)

    # Class-level role property cache: {role: (body_col, leg_col, eye_col, size_mult, sol)}
    _role_props = {}

    def draw(self, surface):
        if not self.alive: return
        cx, cy  = int(self.pos.x - cam_x), int(self.pos.y - cam_y)
        ar      = math.radians(self.angle)
        ca, sa  = math.cos(ar), math.sin(ar)

        # Fast graphics: skip all animation, draw 3 plain circles only
        if fast_graphics:
            _fp = _ANT_FAST_PROPS.get(self.role, (( 85, 85, 85), 1.0))
            body_col, size_mult = _fp
            r = max(2, int(3 * size_mult))
            pygame.draw.circle(surface, body_col, (cx, cy), r)
            pygame.draw.circle(surface, body_col, (int(cx-ca*4*size_mult), int(cy-sa*4*size_mult)), max(1,r-1))
            pygame.draw.circle(surface, body_col, (int(cx+ca*4*size_mult), int(cy+sa*4*size_mult)), max(1,r-1))
            if self.state == "returning":
                pygame.draw.circle(surface,(80,255,80),(int(cx-ca*6*size_mult),int(cy-sa*6*size_mult)),max(1,int(2*size_mult)))
            if self.role in ("leaf_cutter","aphid_farmer") and self._carried_leaf is not None:
                _lf2 = self._carried_leaf
                _R2  = max(4, int(LEAF_RADIUS * 0.4 * size_mult))
                _lx2, _ly2 = cx, cy - int(8*size_mult)
                _lar2 = math.radians(_lf2.angle)
                _lca2, _lsa2 = math.cos(_lar2), math.sin(_lar2)
                for _i2 in range(5):
                    _t2 = (_i2/4)-0.5
                    _along2 = _t2*_R2*1.5
                    _r2 = max(1, int(_R2*0.38*math.sin((_i2/4)*math.pi+0.15)+_R2*0.18))
                    pygame.draw.circle(surface, _lf2.col,
                                       (int(_lx2+_lca2*_along2), int(_ly2+_lsa2*_along2)), _r2)
            return

        # Best graphics: blit a cached sprite of this ant (role, heading, leg pose,
        # food dot) instead of drawing ~20 shapes per ant every frame. Sprites are
        # drawn with exactly the same shapes, at headings rounded to a few degrees
        # and leg poses rounded to 1/16 of the leg cycle (well under a pixel).
        _look = _ANT_LOOK.get(self.role, _ANT_LOOK_DEFAULT)
        size_mult = _look[3]
        _na = _look[5]
        _ak = int(round(self.angle * _na / 360.0)) % _na
        _pk = int(round((self.leg_phase % _ANT_PHASE_PERIOD) * (_ANT_PHASE_STEPS / _ANT_PHASE_PERIOD))) % _ANT_PHASE_STEPS
        _key = (self.role, _ak, _pk)
        _spr = _ANT_SPRITES.get(_key)
        if _spr is None:
            _spr = _build_ant_sprite(_look, _ak * 360.0 / _na, _pk * _ANT_PHASE_PERIOD / _ANT_PHASE_STEPS)
            _ANT_SPRITES[_key] = _spr
        _R = _look[6]
        surface.blit(_spr, (cx - _R, cy - _R))
        if self.state == "returning":       # green food dot behind the abdomen
            _qa = math.radians(_ak * 360.0 / _na)
            _qc, _qs = math.cos(_qa), math.sin(_qa)
            _qb = math.sin(_pk * _ANT_PHASE_PERIOD / _ANT_PHASE_STEPS * 1.5) * 0.6
            _abx = int(cx - _qc*5*size_mult); _aby = int(cy - _qs*5*size_mult + _qb)
            pygame.draw.circle(surface, (80,255,80), (int(_abx - _qc*4*size_mult), int(_aby - _qs*4*size_mult + _qb)),
                               max(1, int(2*size_mult)))

        # Leaf-cutter / aphid-farmer: draw a mini oak leaf above the ant when carrying
        if self.role in ("leaf_cutter", "aphid_farmer") and self._carried_leaf is not None:
            _lf = self._carried_leaf
            _R  = max(6, int(LEAF_RADIUS * 0.45 * size_mult))
            _lx, _ly = cx, cy - int(10 * size_mult)
            _lar = math.radians(_lf.angle)
            _lca, _lsa = math.cos(_lar), math.sin(_lar)
            # Spine circles
            for _i in range(5):
                _t = (_i / 4) - 0.5
                _along = _t * _R * 1.5
                _r = max(2, int(_R * 0.38 * math.sin((_i/4)*math.pi+0.15) + _R*0.18))
                pygame.draw.circle(surface, _lf.col,
                                   (int(_lx+_lca*_along), int(_ly+_lsa*_along)), _r)
            # Center lobes
            for _lt, _lside, _lr in [(-0.10,1,_R*0.24),(-0.10,-1,_R*0.22),(0.15,1,_R*0.23),(0.15,-1,_R*0.20)]:
                _lalong = _lt * _R * 1.5
                _lacross = _lside * _R * 0.40
                pygame.draw.circle(surface, _lf.col,
                                   (int(_lx+_lca*_lalong-_lsa*_lacross), int(_ly+_lsa*_lalong+_lca*_lacross)),
                                   max(1, int(_lr)))
            # Vein
            pygame.draw.line(surface, _lf.col_vein,
                             (int(_lx-_lca*_R*0.75), int(_ly-_lsa*_R*0.75)),
                             (int(_lx+_lca*_R*0.75), int(_ly+_lsa*_R*0.75)), 1)

# ===========================================================================
# ANTHILL -- the player's base; maximum one per game
# Pre-renders a detailed dirt mound at construction time.
# Ants return here to deposit food and bodies.
# ===========================================================================
# ---------------------------------------------------------------------------
# Anthill mound artwork (shared by player and enemy anthills).
# Purely visual: the mound is drawn ~1.5x larger than before, but collision,
# click and attack distances still use each anthill's position and code radii.
# Drawn at 2x resolution then smooth-scaled down for soft, anti-aliased edges.
# ---------------------------------------------------------------------------
ANTHILL_DRAW_SCALE = 1.5          # visual size relative to the original 64x40 px mound
_MOUND_PALETTES = {
    # base (darkest) -> top (lightest), granule colours, entrance, spoil/pebble tint
    "player": dict(layers=[(92, 60, 26), (112, 75, 34), (132, 90, 43), (152, 106, 53),
                           (170, 121, 63), (186, 137, 75), (200, 152, 88)],
                   dark=(78, 50, 22), light=(214, 172, 112), mid=(150, 104, 52),
                   hole=((40, 22, 8), (20, 10, 3), (8, 4, 1)), rim=(222, 182, 122),
                   spoil=[(176, 132, 80), (196, 156, 102), (158, 116, 68)],
                   pebble=[(158, 146, 128), (138, 126, 108), (176, 164, 140)],
                   twig=(86, 58, 28)),
    "enemy":  dict(layers=[(70, 18, 9), (88, 26, 12), (106, 34, 15), (124, 43, 18),
                           (142, 52, 21), (158, 62, 25), (172, 72, 29)],
                   dark=(58, 14, 7), light=(196, 96, 48), mid=(124, 42, 18),
                   hole=((28, 6, 2), (12, 2, 1), (4, 0, 0)), rim=(205, 110, 60),
                   spoil=[(150, 62, 30), (170, 80, 42), (132, 50, 24)],
                   pebble=[(120, 104, 98), (100, 86, 82), (140, 124, 116)],
                   twig=(64, 26, 12)),
}

ANTHILL_VARIANTS = 6               # distinct mound shapes in the library (per colour scheme)
_mound_cache = {}

def _mound_variant(x, y):
    """Variant index from an anthill's position. A site keeps the same mound
    shape whether it's an enemy hill, defeated, or reclaimed by the player."""
    return ((int(round(x)) * 73856093) ^ (int(round(y)) * 19349663)) % ANTHILL_VARIANTS

def _mound_surface(x, y, kind):
    """(surface, visual_half_height) for an anthill at (x, y), from the shared library."""
    key = (kind, _mound_variant(x, y))
    if key not in _mound_cache:
        surf, top = _build_mound_surface(key[1], kind)
        _mound_cache[key] = (surf.convert_alpha(), top)
    return _mound_cache[key]

def _build_mound_surface(variant, kind):
    """Draw library mound #variant in the given colour scheme. Shape, texture and
    entrance placement depend only on the variant, so player/enemy versions of
    the same variant are identical apart from colour."""
    pal = _MOUND_PALETTES[kind]
    rng = random.Random(9173 + variant * 7919)
    k   = 2                                     # supersample factor
    sc  = ANTHILL_DRAW_SCALE * k
    RX  = 32 * sc * rng.uniform(0.92, 1.08)     # per-variant proportions
    RY  = 20 * sc * rng.uniform(0.90, 1.10)
    S   = int((max(RX, RY * 1.6) + 26 * sc) * 2)
    cx, cy = S // 2, S // 2
    surf = pygame.Surface((S, S), pygame.SRCALPHA)

    # Irregular outline: radius wobble from a few random harmonics
    harm = [(h, rng.uniform(0.025, 0.07) / (h * 0.5), rng.uniform(0, math.tau)) for h in (2, 3, 5, 7)]
    lean = rng.uniform(-0.12, 0.12)             # slight lopsided bulge
    def outline(f, ox=0.0, oy=0.0, jitter=0.0):
        """Mound outline scaled by f and shifted by (ox, oy)."""
        pts = []
        for i in range(72):
            t = i / 72 * math.tau
            r = 1.0 + sum(a * math.sin(h * t + ph) for h, a, ph in harm) + lean * math.cos(t)
            r *= f * (1.0 + (rng.uniform(-jitter, jitter) if jitter else 0.0))
            pts.append((cx + ox + math.cos(t) * RX * r, cy + oy + math.sin(t) * RY * r))
        return pts
    def inside(x, y, f=1.0):
        """True if (x, y) lies within the outline scaled by f."""
        t = math.atan2((y - cy) / RY, (x - cx) / RX)
        r = 1.0 + sum(a * math.sin(h * t + ph) for h, a, ph in harm) + lean * math.cos(t)
        return math.hypot((x - cx) / RX, (y - cy) / RY) < r * f

    # Soft ground shadow (several faint layers, offset down-right)
    for i in range(6):
        g = 1.0 + i * 0.07
        sh = pygame.Surface((S, S), pygame.SRCALPHA)
        pygame.draw.polygon(sh, (0, 0, 0, 16), outline(g, 4*sc, 6*sc))
        surf.blit(sh, (0, 0))

    # Ring of excavated soil grains, heavier on one side (where ants dump spoil)
    dump = rng.uniform(0, math.tau)
    for _ in range(int(280 * ANTHILL_DRAW_SCALE)):
        a = rng.uniform(0, math.tau)
        bias = 0.5 + 0.5 * math.cos(a - dump)
        d = rng.uniform(0.92, 1.25 + 0.25 * bias)
        x = cx + math.cos(a) * RX * d
        y = cy + math.sin(a) * RY * d + 3*sc
        pygame.draw.circle(surf, rng.choice(pal["spoil"]), (int(x), int(y)), int(rng.uniform(0.6, 1.4) * k))

    # Dome body: irregular layers shrinking toward a light source up-left
    n = len(pal["layers"])
    for i, col in enumerate(pal["layers"]):
        f = 1.0 - i / n * 0.80
        pygame.draw.polygon(surf, col, outline(f, -i * 1.1 * sc, -i * 1.5 * sc, jitter=0.015))

    # Granular texture: dark grains low/right, bright grains high/left
    for _ in range(int(560 * ANTHILL_DRAW_SCALE)):
        a = rng.uniform(0, math.tau); r = math.sqrt(rng.random())
        x = cx + math.cos(a) * RX * r * 1.1; y = cy + math.sin(a) * RY * r * 1.1
        if not inside(x, y, 0.97): continue
        lit = (-(x - cx) / RX - (y - cy) / RY) * 0.5 + rng.uniform(-0.45, 0.45)
        col = pal["light"] if lit > 0.35 else (pal["dark"] if lit < -0.35 else pal["mid"])
        pygame.draw.circle(surf, col, (int(x), int(y)), int(rng.uniform(0.7, 1.6) * k))

    # Pebbles and twigs worked into the slope
    for _ in range(rng.randint(9, 16)):
        a = rng.uniform(0, math.tau); d = rng.uniform(0.5, 0.92)
        x = cx + math.cos(a) * RX * d; y = cy + math.sin(a) * RY * d
        w, h = rng.uniform(3, 6) * sc * 0.7, rng.uniform(2, 4) * sc * 0.7
        pc = rng.choice(pal["pebble"])
        pygame.draw.ellipse(surf, pc, (x - w/2, y - h/2, w, h))
        pygame.draw.ellipse(surf, tuple(min(255, c + 30) for c in pc), (x - w/2 + w*0.15, y - h/2, w*0.5, h*0.45))
    for _ in range(rng.randint(3, 7)):
        a = rng.uniform(0, math.tau); d = rng.uniform(0.3, 0.85)
        x = cx + math.cos(a) * RX * d; y = cy + math.sin(a) * RY * d
        ang = rng.uniform(0, math.pi); ln = rng.uniform(6, 11) * sc * 0.6
        pygame.draw.line(surf, pal["twig"], (x, y), (x + math.cos(ang)*ln, y + math.sin(ang)*ln*0.6), max(1, k))

    # Entrance crater near the top of the dome (position and size vary), lit lower rim
    ex, ey = cx + rng.uniform(-6, 3) * sc, cy + rng.uniform(-7, -3) * sc
    hw, hh = rng.uniform(7.5, 10) * sc, rng.uniform(5, 6.5) * sc
    rim = []
    for i in range(36):
        t = i / 36 * math.tau
        r = 1.0 + 0.08 * math.sin(3 * t + variant) + rng.uniform(-0.04, 0.04)
        rim.append((ex + math.cos(t) * hw * 1.25 * r, ey + math.sin(t) * hh * 1.25 * r + hh * 0.12))
    pygame.draw.polygon(surf, pal["rim"], rim)
    pygame.draw.ellipse(surf, pal["layers"][-1], (ex - hw*1.12, ey - hh*1.2, hw*2.24, hh*2.15))
    for (c, f) in zip(pal["hole"], (1.0, 0.72, 0.45)):
        pygame.draw.ellipse(surf, c, (ex - hw*f, ey - hh*f, hw*2*f, hh*2*f))
    # 0-2 small side entrances
    for _ in range(rng.choice((0, 1, 1, 2))):
        a = rng.uniform(-0.3, math.pi + 0.3); d = rng.uniform(0.45, 0.7)
        sx, sy = cx + math.cos(a) * RX * d, cy + math.sin(a) * RY * d
        pygame.draw.ellipse(surf, pal["hole"][0], (sx - 3*sc, sy - 2*sc, 6*sc, 4*sc))
        pygame.draw.ellipse(surf, pal["hole"][2], (sx - 1.8*sc, sy - 1.2*sc, 3.6*sc, 2.4*sc))

    out = pygame.transform.smoothscale(surf, (S // k, S // k))
    return out, int(RY * 1.15 / k) + 6


class Anthill:
    """A player anthill (nest). New ants appear here and food is brought here."""
    def __init__(self, x, y):
        self.pos        = pygame.Vector2(x, y)
        self.rect       = pygame.Rect(x-20, y-20, 40, 40)
        self.health     = PLAYER_ANTHILL_MAX_HEALTH
        self.max_health = PLAYER_ANTHILL_MAX_HEALTH
        self.under_attack_timer = 0     # >0 while recently hit; nearby guards defend
        self.threat     = None          # enemy nearest the anthill while under attack
        self._surf      = self._build_surface().convert_alpha()

    def _build_surface(self):
        """Mound artwork in the player's colours."""
        surf, self._vis_top = _mound_surface(self.pos.x, self.pos.y, "player")
        return surf

    def update(self):
        """Track attacks so nearby combat ants can come to the anthill's defence."""
        if self.under_attack_timer > 0:
            self.under_attack_timer -= 1
            if self.threat is None or not self.threat.alive or pygame._frame_counter % 10 == 0:
                _best, _bd = None, 160
                for _e in _enemy_grid.nearby(self.pos.x, self.pos.y, radius=2):
                    if not _e.alive: continue
                    _d = self.pos.distance_to(_e.pos)
                    if _d < _bd:
                        _best, _bd = _e, _d
                self.threat = _best
        else:
            self.threat = None

    def draw(self, surface):
        """Draw the mound, its health bar when damaged, and its name."""
        S=self._surf.get_width()
        surface.blit(self._surf,(int(self.pos.x - cam_x)-S//2, int(self.pos.y - cam_y)-S//2))
        # Draw health bar only when damaged
        if self.health < self.max_health:
            _bw = 60; _bh = 5
            _bx = int(self.pos.x - cam_x) - _bw//2
            _by = int(self.pos.y - cam_y) - self._vis_top - 10
            pygame.draw.rect(surface, (80, 20, 20), (_bx, _by, _bw, _bh))
            pygame.draw.rect(surface, (200, 80, 30),
                             (_bx, _by, int(_bw * self.health / self.max_health), _bh))
        # Draw this anthill's name — above health bar if damaged, else just above anthill
        _is_naming_this = colony_naming_mode and _naming_anthill is self
        _this_name = colony_names.get(id(self), "")
        _display_name = (_this_name + "|") if _is_naming_this else _this_name
        if _display_name or _is_naming_this:
            _ns = font_small.render(_display_name or "Name this anthill...", True,
                                    (255, 220, 80) if _is_naming_this else (220, 200, 140))
            _name_offset = (5 + 5 + 3) if self.health < self.max_health else 2  # clear health bar
            surface.blit(_ns, (int(self.pos.x - cam_x) - _ns.get_width()//2,
                               int(self.pos.y - cam_y) - self._vis_top - _ns.get_height() - _name_offset))


# ===========================================================================
# Body colours for enemy ants — dark red/maroon to distinguish from player ants
# Enemy ants: vivid orange-red body, dark legs, bright white eyes
_ENEMY_ANT_BODY  = (200,  50,  10)   # deep orange-red
_ENEMY_ANT_LEG   = ( 80,  20,   5)   # dark brown
_ENEMY_ANT_EYE   = (255, 255, 200)   # bright near-white
_ENEMY_ANT_MAND  = (255, 180,  50)   # gold mandibles to look aggressive

# Enemy ant sprite cache (best graphics): same shapes as before, built once per
# heading / leg pose and then blitted.
_ENEMY_SPRITES = {}
_ENEMY_SPR_R   = 19
def _build_enemy_ant_sprite(angle, leg_phase):
    """Draw one enemy ant at the given heading and leg pose (cached sprite)."""
    R = _ENEMY_SPR_R
    surface = pygame.Surface((2 * R + 1, 2 * R + 1), 0, 8)
    surface.set_palette([_ANT_SPRITE_KEY, _ENEMY_ANT_BODY, _ENEMY_ANT_LEG, _ENEMY_ANT_EYE, _ENEMY_ANT_MAND] + [(0, 0, 0)] * 251)
    surface.fill(_ANT_SPRITE_KEY)
    cx = cy = R
    ar = math.radians(angle)
    ca, sa = math.cos(ar), math.sin(ar)
    px, py = -sa, ca
    size_mult = 1.4   # larger than player ants to be visually distinct
    # Legs
    for j, along in enumerate((-2, 1, 4)):
        for side in (-1, 1):
            bx = int(cx + ca*along*size_mult + px*2*size_mult*side)
            by = int(cy + sa*along*size_mult + py*2*size_mult*side)
            leg_ph = leg_phase + j * 0.8 + (0 if side == 1 else math.pi)
            sp = 3.5 + math.sin(leg_ph) * 1.5
            pygame.draw.line(surface, _ENEMY_ANT_LEG, (bx, by),
                             (int(bx + px*sp*size_mult), int(by + py*sp*size_mult)),
                             max(1, int(size_mult)))
    # Body segments — slightly larger head
    abx = int(cx - ca*5*size_mult); aby = int(cy - sa*5*size_mult)
    pygame.draw.circle(surface, _ENEMY_ANT_BODY, (abx, aby), int(3*size_mult))
    pygame.draw.circle(surface, _ENEMY_ANT_BODY, (cx, cy), int(2*size_mult))
    hx = int(cx + ca*5*size_mult); hy = int(cy + sa*5*size_mult)
    pygame.draw.circle(surface, _ENEMY_ANT_BODY, (hx, hy), int(5*size_mult))  # bigger head
    # Bright eyes
    for s in (-1, 1):
        pygame.draw.circle(surface, _ENEMY_ANT_EYE,
                           (int(hx + px*1.8*size_mult*s + ca*size_mult),
                            int(hy + py*1.8*size_mult*s + sa*size_mult)),
                           max(1, int(size_mult*1.2)))
    # Gold mandibles — distinctive aggressive look
    for s in (-1, 1):
        mx1 = int(hx + px*2*size_mult*s + ca*size_mult)
        my1 = int(hy + py*2*size_mult*s + sa*size_mult)
        pygame.draw.line(surface, _ENEMY_ANT_MAND, (mx1, my1),
                         (int(mx1 + ca*4*size_mult + px*1.5*size_mult*s),
                          int(my1 + sa*4*size_mult + py*1.5*size_mult*s)),
                         max(2, int(1.5*size_mult)))
    surface.set_colorkey(_ANT_SPRITE_KEY, pygame.RLEACCEL)
    return surface


class QueenAnt:
    """A royal queen ant walking from the player's nearest anthill to a defeated
    enemy anthill, which becomes a new player anthill when she arrives.
    If she dies the player can spend QUEEN_COST again to send another."""

    def __init__(self, start_pos, target_anthill):
        """start_pos: pygame.Vector2 from which the queen departs.
        target_anthill: EnemyAnthill instance (defeated) she is heading to."""
        self.pos            = pygame.Vector2(start_pos)
        self.target_anthill = target_anthill          # EnemyAnthill destination
        self.alive          = True
        self.health         = QUEEN_MAX_HEALTH
        self.max_health     = QUEEN_MAX_HEALTH
        self.speed          = QUEEN_SPEED
        self.angle          = 0.0
        self.leg_phase      = 0.0
        self._road_plan     = None   # [waypoints, stage, destination] like worker ants
        self._plan_key      = None   # highway network the plan was made for

    def _move_dir(self, dest):
        """Direction to walk this frame and whether she's on a highway. If the
        highways make the trip quicker she walks to the nearest on-ramp, follows
        the roads' exact curves through the junctions, then walks the rest."""
        if _roads and self._plan_key is not _roads_key:
            self._plan_key = _roads_key
            pts = _road_route_polyline(self.pos.x, self.pos.y, dest.x, dest.y)
            self._road_plan = [pts, 0] if pts and len(pts) >= 2 else None
        pl = self._road_plan if _roads else None
        if pl is not None:
            pts, i = pl
            # advance past points she has reached (closer than one step)
            while i < len(pts) and math.hypot(pts[i][0] - self.pos.x, pts[i][1] - self.pos.y) < max(3.0, self.speed * ROAD_SPEED_MULT):
                i += 1
            pl[1] = i
            if i >= len(pts):
                self._road_plan = None
            else:
                g = pygame.Vector2(pts[i]) - self.pos
                if g.length_squared() > 1e-9:
                    return g.normalize(), i >= 1        # on the road once past the on-ramp
        g = dest - self.pos
        return (g.normalize() if g.length_squared() > 1e-9 else pygame.Vector2(0, 0)), False

    def update(self, enemy_ants, beetles, caterpillars, lizards, antlions):
        """Move toward the target anthill; take damage from enemies en route."""
        if not self.alive:
            return
        dest = self.target_anthill.pos
        dist = self.pos.distance_to(dest)
        if dist > 6:
            _md, _on_road = self._move_dir(dest)
            _spd = self.speed * (ROAD_SPEED_MULT if _on_road else 1.0)
            move = _md * min(_spd, dist)
            if move.length_squared() < 1e-9:
                move = (dest - self.pos).normalize() * min(self.speed, dist)
            self.pos += move
            self.angle = math.degrees(math.atan2(move.y, move.x))
            self.leg_phase += 0.18
            self.pos.x = max(5, min(MAP_W - 5, self.pos.x))
            self.pos.y = max(5, min(MAP_H - 5, self.pos.y))
        else:
            # Arrived — only convert if the target anthill is actually defeated
            if any(h.pos.distance_to(dest) < 40 for h in anthills):
                self.alive = False      # another queen (dev command) already settled here
            elif not self.target_anthill.alive:
                new_ah = Anthill(self.target_anthill.pos.x, self.target_anthill.pos.y)
                anthills.append(new_ah)
                self.alive = False  # queen's job is done
                play_sound(sfx_queen)
                _push_event("Your queen founded a new colony!", (255, 215, 90))
                game_stats['anthills_captured'] = game_stats.get('anthills_captured', 0) + 1
            else:
                # Target is still alive (e.g. dev mode targeting a live anthill);
                # queen waits nearby and does nothing until it falls
                pass
        # Take damage from nearby enemies (queen can't fight back)
        if self.alive:
            for _e in list(enemy_ants) + list(beetles) + list(caterpillars):
                if getattr(_e, 'alive', False):
                    if self.pos.distance_to(getattr(_e, 'pos', self.pos)) < 25:
                        self.health -= 2.0
            for _lz in lizards:
                if getattr(_lz, 'alive', False):
                    if self.pos.distance_to(_lz.pos) < 40:
                        self.health -= 5.0
            if self.health <= 0:
                self.alive = False
                global defeated_anthills_available
                defeated_anthills_available += 1  # player may try again
                _push_event("Your queen was killed on the way", (255, 110, 90))

    def draw(self, surface):
        """Draw the queen as an oversized super major — black body, gold outline, pulsing aura."""
        if not self.alive:
            return
        cx, cy = int(self.pos.x - cam_x), int(self.pos.y - cam_y)
        if not (-50 <= cx <= SCREEN_WIDTH + 50 and -50 <= cy <= PLAY_H + 50):
            return

        # ── Pulsing golden aura (pre-allocated surfaces cached on instance) ──
        _tick   = getattr(pygame, '_frame_counter', 0)
        _pulse  = (math.sin(_tick * 0.07) + 1.0) * 0.5
        _pulse2 = (math.sin(_tick * 0.07 + math.pi) + 1.0) * 0.5
        if not hasattr(self, '_aura_surfs'):
            self._aura_surfs = [pygame.Surface((_r * 2 + 2, _r * 2 + 2), pygame.SRCALPHA)
                                for _r in (26, 38)]
        for (_aura_s, _r, _base_a, _ph) in zip(self._aura_surfs,
                                                (26, 38), (55, 30), (_pulse, _pulse2)):
            _aura_s.fill((0, 0, 0, 0))
            _a = int(_base_a * 0.4 + _ph * _base_a)
            pygame.draw.circle(_aura_s, (255, 210, 40, _a), (_r + 1, _r + 1), _r)
            surface.blit(_aura_s, (cx - _r - 1, cy - _r - 1))

        ar = math.radians(self.angle)
        ca, sa = math.cos(ar), math.sin(ar)
        px, py = -sa, ca

        # ── Super major silhouette, 20% larger (2.7 * 1.2 = 3.24) ────────────
        sz  = 3.24
        bob = math.sin(self.leg_phase * 1.5) * 0.6

        # Colours: jet black body, bright gold outline/details
        _black  = (10, 10, 10)
        _gold   = (220, 175, 20)
        _gold_l = (255, 215, 50)   # lighter gold for eyes / highlights
        _eye    = (255, 240, 120)  # warm gold eye

        if fast_graphics:
            r = max(2, int(3 * sz))
            pygame.draw.circle(surface, _black, (cx, cy), r)
            pygame.draw.circle(surface, _gold,  (cx, cy), r, max(1, int(sz * 0.4)))
            pygame.draw.circle(surface, _black, (int(cx - ca * 4 * sz), int(cy - sa * 4 * sz)), max(1, r - 1))
            pygame.draw.circle(surface, _black, (int(cx + ca * 4 * sz), int(cy + sa * 4 * sz)), max(1, r - 1))
            _bw = 40; _bh = 4
            _bx = cx - _bw // 2; _by = cy - 18
            pygame.draw.rect(surface, (60, 20, 20), (_bx, _by, _bw, _bh))
            pygame.draw.rect(surface, _gold, (_bx, _by, int(_bw * self.health / self.max_health), _bh))
            _ql = font_small.render("QUEEN", True, _gold_l)
            surface.blit(_ql, (cx - _ql.get_width() // 2, _by - _ql.get_height() - 1))
            return

        # ── Legs (drawn first, under body) ───────────────────────────────────
        for j, along in enumerate((-2, 1, 4)):
            for side in (-1, 1):
                wave = math.sin(self.leg_phase + j * 1.1 * side) * 1.5
                bx = int(cx + ca * along * sz + px * 2 * sz * side)
                by = int(cy + sa * along * sz + py * 2 * sz * side + bob)
                ex = int(bx + px * 3 * sz * side + ca * wave)
                ey = int(by + py * 3 * sz * side + sa * wave)
                pygame.draw.line(surface, _gold, (bx, by), (ex, ey), max(1, int(sz * 0.8)))

        # ── Body segments ─────────────────────────────────────────────────────
        # Abdomen
        abx = int(cx - ca * 5 * sz); aby = int(cy - sa * 5 * sz + bob)
        pygame.draw.circle(surface, _black, (abx, aby), int(4 * sz))
        pygame.draw.circle(surface, _gold,  (abx, aby), int(4 * sz), max(1, int(sz * 0.35)))

        # Thorax
        thx = int(cx + bob * px * 0.3); thy = int(cy + bob * py * 0.3 + bob)
        pygame.draw.circle(surface, _black, (thx, thy), int(2 * sz))
        pygame.draw.circle(surface, _gold,  (thx, thy), int(2 * sz), max(1, int(sz * 0.3)))

        # Head
        hx = int(cx + ca * 5 * sz); hy = int(cy + sa * 5 * sz + bob)
        pygame.draw.circle(surface, _black, (hx, hy), int(4 * sz))
        pygame.draw.circle(surface, _gold,  (hx, hy), int(4 * sz), max(1, int(sz * 0.35)))

        # ── Eyes ─────────────────────────────────────────────────────────────
        for s in (-1, 1):
            ex = int(hx + px * 1.8 * sz * s + ca * sz)
            ey = int(hy + py * 1.8 * sz * s + sa * sz)
            pygame.draw.circle(surface, _eye, (ex, ey), max(1, int(sz)))

        # ── Antennae ─────────────────────────────────────────────────────────
        for s in (-1, 1):
            ax1 = int(hx + px * 1.5 * sz * s); ay1 = int(hy + py * 1.5 * sz * s + bob)
            ax2 = int(ax1 + ca * 3 * sz + px * 1.5 * sz * s)
            ay2 = int(ay1 + sa * 3 * sz + py * 1.5 * sz * s)
            pygame.draw.line(surface, _gold, (ax1, ay1), (ax2, ay2), max(1, int(sz * 0.8)))
            pygame.draw.circle(surface, _black, (ax2, ay2), max(1, int(sz * 0.8)))

        # ── Mandibles (sol=True feature of super major) ───────────────────────
        for s in (-1, 1):
            mx1 = int(hx + px * 2 * sz * s + ca * sz)
            my1 = int(hy + py * 2 * sz * s + sa * sz + bob)
            mx2 = int(mx1 + ca * 3 * sz + px * sz * s)
            my2 = int(my1 + sa * 3 * sz + py * sz * s)
            pygame.draw.line(surface, _gold, (mx1, my1), (mx2, my2), max(1, int(sz)))

        # ── Crown: three gold dots above head ────────────────────────────────
        for _off in (-2.5, 0, 2.5):
            _dx = int(hx + px * _off * sz * 0.5 - ca * 5.5 * sz * 0.5)
            _dy2 = int(hy + py * _off * sz * 0.5 - sa * 5.5 * sz * 0.5)
            pygame.draw.circle(surface, _gold,  (_dx, _dy2), max(1, int(sz * 0.55)))
            pygame.draw.circle(surface, _gold_l, (_dx, _dy2), max(1, int(sz * 0.25)))

        # ── Health bar and label ──────────────────────────────────────────────
        _bw = 42; _bh = 4
        _by_bar = cy - int(4 * sz) - 10
        _bx_bar = cx - _bw // 2
        pygame.draw.rect(surface, (60, 20, 20), (_bx_bar, _by_bar, _bw, _bh))
        pygame.draw.rect(surface, _gold,
                         (_bx_bar, _by_bar, int(_bw * self.health / self.max_health), _bh))
        _ql = font_small.render("QUEEN", True, _gold_l)
        surface.blit(_ql, (cx - _ql.get_width() // 2, _by_bar - _ql.get_height() - 1))

class EnemyAnt:
    """A hostile ant spawned by the EnemyAnthill.

    Wanders the map, hunts player ants when nearby, and attacks both player
    ants and the player anthill. Player combat ants can attack it via the
    existing _enemy_grid spatial lookup.
    """

    def __init__(self, x, y, home_pos):
        self.pos          = pygame.Vector2(x, y)
        self.home_pos     = pygame.Vector2(home_pos)  # enemy anthill position
        self.target       = pygame.Vector2(x, y)
        self.alive        = True
        self.health       = ENEMY_ANT_MAX_HEALTH
        self.max_health   = ENEMY_ANT_MAX_HEALTH
        self.angle        = random.uniform(0, 360)
        self.state        = "wandering"
        self.attack_timer = 0
        self.wander_timer = 0
        self._locked_target    = None   # current committed target object
        self._lock_timer       = 0      # frames remaining on current target lock
        self.speed        = ENEMY_ANT_SPEED
        self._detour      = None   # leaf avoidance waypoint (same system as player ants)
        self.leg_phase    = random.uniform(0, math.pi * 2)

    def take_damage(self, dmg, game_stats=None):
        """Called by player combat ants hitting this enemy."""
        self.health -= dmg
        if self.health <= 0:
            self.alive = False
            if game_stats is not None:
                game_stats['score'] += 15

    def update(self, player_anthills, game_stats):
        """AI tick: wander (mostly toward the player's anthills) → hunt the nearest
        ant or anthill → attack. Hunts without a distance limit from home, and also
        fights beetles and caterpillars that get in range.
        Uses the _ant_grid spatial lookup for efficient player ant detection."""
        if not self.alive:
            return

        self.attack_timer = max(0, self.attack_timer - 1)
        self.wander_timer = max(0, self.wander_timer - 1)
        # Health regeneration — slower when actively attacking
        if self.health < self.max_health:
            self.health = min(self.max_health,
                              self.health + ENEMY_ANT_REGEN_RATE)
        move_dir = pygame.Vector2(0, 0)

        # --- Leaf detour (same system as player ants) ---
        if self._detour is not None:
            d_dist = self.pos.distance_to(self._detour)
            if d_dist > 4:
                move_dir = (self._detour - self.pos).normalize()
                self.pos += move_dir * self.speed
                self.angle = math.degrees(math.atan2(move_dir.y, move_dir.x))
                self.pos.x = max(5, min(MAP_W - 5, self.pos.x))
                self.pos.y = max(5, min(MAP_H - 5, self.pos.y))
            self._detour = None
            return

        # --- Bird flee ---
        for _bird in birds:
            if _bird.alive and self.pos.distance_to(_bird.pos) < BIRD_FLEE_RADIUS:
                fd = self.pos - _bird.pos
                if fd.length() > 0:
                    self.pos += fd.normalize() * self.speed * 2.0
                    self.pos.x = max(5, min(MAP_W - 5, self.pos.x))
                    self.pos.y = max(5, min(MAP_H - 5, self.pos.y))
                return

        # --- Attack: scan nearby player ants via spatial grid ---
        if self.attack_timer == 0:
            _atk_range = ENEMY_ANT_ATTACK_RANGE
            _hit = False
            # Attack player ants (priority target)
            for _a in _ant_grid.nearby(self.pos.x, self.pos.y, radius=1):
                if _a.alive and self.pos.distance_to(_a.pos) < _atk_range:
                    _a.health -= ENEMY_ANT_DAMAGE
                    # (the ant dies in its own update via _die(), like other enemy
                    #  kills — leaving a corpse and triggering poison bursts)
                    self.attack_timer = ENEMY_ANT_ATTACK_COOL
                    _hit = True
                    break
            # Attack beetles (they're enemies of the colony's enemies — fight them too)
            if not _hit:
                for _b in beetles:
                    if _b.alive and self.pos.distance_to(_b.pos) < _atk_range + 6:
                        _b.take_damage(ENEMY_ANT_DAMAGE, game_stats)
                        self.attack_timer = ENEMY_ANT_ATTACK_COOL
                        _hit = True
                        break
            # Attack caterpillars
            if not _hit:
                for _c in caterpillars:
                    if _c.alive and self.pos.distance_to(_c.pos) < _atk_range + 10:
                        _c.take_damage(ENEMY_ANT_DAMAGE)
                        self.attack_timer = ENEMY_ANT_ATTACK_COOL
                        _hit = True
                        break
            # Attack player anthill
            if not _hit:
                for _ah in player_anthills:
                    if self.pos.distance_to(_ah.pos) < _atk_range + 20:
                        _ah.health = max(0, _ah.health - ENEMY_ANT_HILL_DAMAGE)
                        if _ah.under_attack_timer == 0 and \
                                pygame._frame_counter - getattr(_ah, "_last_alert_fr", -99999) > 900:
                            _ah._last_alert_fr = pygame._frame_counter   # at most one alert per 900 frames
                            _nm = colony_names.get(id(_ah), "")
                            _push_event((f"{_nm} is" if _nm else "An anthill is") + " under attack!", (255, 90, 90))
                            play_sound(sfx_alarm)
                        _ah.under_attack_timer = DEFEND_ALERT_FRAMES
                        if _ah.threat is None or not _ah.threat.alive:
                            _ah.threat = self
                        self.attack_timer = ENEMY_ANT_ATTACK_COOL
                        break

        # --- State machine ---
        if self.state == "wandering":
            if self.pos.distance_to(self.target) < 10 or self.wander_timer <= 0:
                # 70% chance to wander directly toward nearest player anthill
                if player_anthills and random.random() < 0.70:
                    _nearest_pah = min(player_anthills, key=lambda a: self.pos.distance_to(a.pos))
                    _offset = pygame.Vector2(random.uniform(-80, 80), random.uniform(-80, 80))
                    tx = max(20, min(MAP_W-20, _nearest_pah.pos.x + _offset.x))
                    ty = max(20, min(MAP_H-20, _nearest_pah.pos.y + _offset.y))
                else:
                    angle = random.uniform(0, math.tau)
                    dist  = random.uniform(80, 250)
                    tx = max(20, min(MAP_W-20, self.pos.x + math.cos(angle)*dist))
                    ty = max(20, min(MAP_H-20, self.pos.y + math.sin(angle)*dist))
                self.target = pygame.Vector2(tx, ty)
                self.wander_timer = random.randint(60, 180)
            if self.pos.distance_to(self.target) > 1:
                move_dir = (self.target - self.pos).normalize()

            # Scan for nearby threats/targets using spatial grid
            nearest, nearest_d = None, ENEMY_ANT_HUNT_RANGE
            for _a in _ant_grid.nearby(self.pos.x, self.pos.y, radius=2):
                if _a.alive:
                    d = self.pos.distance_to(_a.pos)
                    if d < nearest_d:
                        nearest_d, nearest = d, _a
            # Also hunt player anthill directly if within range
            for _ah in player_anthills:
                d = self.pos.distance_to(_ah.pos)
                if d < nearest_d:
                    nearest_d, nearest = d, _ah
            if nearest is not None:
                self.state = "hunting"
                self.target = pygame.Vector2(nearest.pos)

        elif self.state == "hunting":
            # Sticky target: only switch targets when lock expires or target is gone
            self._lock_timer = max(0, self._lock_timer - 1)
            _locked_valid = (self._locked_target is not None and
                             getattr(self._locked_target, "alive", True) and
                             self._lock_timer > 0)
            if not _locked_valid:
                # Choose new target: anthill or nearest ant
                _ah_target, _ah_dist = None, MAP_W
                for _ah in player_anthills:
                    d = self.pos.distance_to(_ah.pos)
                    if d < _ah_dist:
                        _ah_dist, _ah_target = d, _ah
                _ant_target, _ant_dist = None, MAP_W
                for _a in _ant_grid.nearby(self.pos.x, self.pos.y, radius=2):
                    if _a.alive:
                        d = self.pos.distance_to(_a.pos)
                        if d < _ant_dist:
                            _ant_dist, _ant_target = d, _a
                # Prefer anthill: choose it unless an ant is significantly closer (>30%)
                if _ah_target and (_ant_target is None or _ah_dist < _ant_dist * 1.3):
                    self._locked_target = _ah_target
                elif _ant_target:
                    self._locked_target = _ant_target
                else:
                    self._locked_target = None
                self._lock_timer = 90  # commit to this target for 1.5 seconds

            nearest = self._locked_target
            nearest_d = self.pos.distance_to(nearest.pos) if nearest else MAP_W

            if nearest is None or nearest_d > ENEMY_ANT_HUNT_RANGE * 2.0:
                self.state = "wandering"
                self._locked_target = None
            else:
                tgt_pos = getattr(nearest, 'pos', None)
                if tgt_pos:
                    self.target = pygame.Vector2(tgt_pos)
                    if nearest_d > 1:
                        move_dir = (tgt_pos - self.pos).normalize()

        # Move and clamp
        if move_dir.length() > 0:
            self.pos += move_dir * self.speed
            self.angle = math.degrees(math.atan2(move_dir.y, move_dir.x))
            if not fast_graphics:
                self.leg_phase += 0.18
        self.pos.x = max(5, min(MAP_W - 5, self.pos.x))
        self.pos.y = max(5, min(MAP_H - 5, self.pos.y))

    def draw(self, surface):
        """Draw the ant and its health bar."""
        if not self.alive:
            return
        cx, cy = int(self.pos.x - cam_x), int(self.pos.y - cam_y)

        if fast_graphics:
            pygame.draw.circle(surface, _ENEMY_ANT_BODY, (cx, cy), 5)
            pygame.draw.rect(surface, (200, 0, 0),
                             (cx - 10, cy - 12, int(20 * self.health / self.max_health), 2))
            return

        # Best graphics: cached sprite (heading in 5 degree steps, 16 leg poses)
        _ak = int(round(self.angle / 5.0)) % 72
        _pk = int(round((self.leg_phase % math.tau) * (16 / math.tau))) % 16
        _spr = _ENEMY_SPRITES.get((_ak, _pk))
        if _spr is None:
            _spr = _build_enemy_ant_sprite(_ak * 5.0, _pk * math.tau / 16)
            _ENEMY_SPRITES[(_ak, _pk)] = _spr
        surface.blit(_spr, (cx - _ENEMY_SPR_R, cy - _ENEMY_SPR_R))
        # Health bar
        bar_w = 16
        bar_x, bar_y = cx - bar_w//2, cy - 12
        pygame.draw.rect(surface, (80, 0, 0), (bar_x, bar_y, bar_w, 3))
        pygame.draw.rect(surface, (220, 30, 30),
                         (bar_x, bar_y, int(bar_w * self.health / self.max_health), 3))


class EnemyAnthill:
    """An enemy colony's base. Spawns EnemyAnts until it is destroyed.

    New ones keep appearing as the threat rises, and a player anthill that is
    lost (while others remain) turns into one. A destroyed anthill stays on the
    map as a mound (alive = False) that a queen can claim."""

    def __init__(self):
        # Placeholder position: every caller sets pos (and rebuilds _surf) itself
        margin = 200
        self.pos = pygame.Vector2(
            random.randint(MAP_W//2, MAP_W - margin),
            random.randint(MAP_H//2, MAP_H - margin)
        )
        self.health      = ENEMY_ANTHILL_MAX_HEALTH
        self.max_health  = ENEMY_ANTHILL_MAX_HEALTH
        self.alive       = True
        self.spawn_timer = ENEMY_ANTHILL_SPAWN_INTERVAL // 2  # half-interval head-start
        self.under_attack_timer = 0  # frames left in the 'recently hit' window (used by surge spawning)
        self._surf       = self._build_surface().convert_alpha()

    def _build_surface(self):
        """Dark reddish mound that contrasts with the player's hill."""
        surf, self._vis_top = _mound_surface(self.pos.x, self.pos.y, "enemy")
        return surf

    def take_damage(self, dmg):
        """Called by player combat ants attacking this anthill."""
        global defeated_anthills_available
        self.health -= dmg
        self.under_attack_timer = 15 * 60  # 'recently hit' for the next 15 s
        if self.health <= 0 and self.alive:
            self.health = 0
            self.alive  = False
            game_stats["score"] += 500  # bonus for destroying enemy anthill
            defeated_anthills_available += 1  # player can now send a queen here
            _push_event("Enemy anthill destroyed!", (140, 255, 140))
            play_sound(sfx_hill_destroyed)
            game_stats['enemy_hills_destroyed'] = game_stats.get('enemy_hills_destroyed', 0) + 1

    def update(self, enemy_ants):
        """Tick the spawn timer; create a new enemy ant when ready.
        Being attacked speeds up spawning only if ENEMY_ANTHILL_SURGE_ENABLED."""
        if not self.alive:
            return
        if self.health <= 0:
            self.alive = False
            return
        # Tick the under-attack window
        if self.under_attack_timer > 0:
            self.under_attack_timer -= 1
        # Per-difficulty enemy ant cap — disabled by default (ENEMY_ANT_CAP_DEFAULT);
        # toggle at runtime with the dev command "horde".
        if enemy_ant_cap_enabled:
            alive_count = sum(1 for a in enemy_ants if a.alive)
            if   difficulty_speed == 0.8: _ant_cap = 3   # Beginner
            elif difficulty_speed == 1.8: _ant_cap = 11  # Hard
            elif difficulty_speed == 2.7: _ant_cap = 15  # Extreme
            else:                         _ant_cap = ENEMY_ANTHILL_MAX_ANTS  # Normal (8)
            if alive_count >= _ant_cap:
                return
        # Surge: faster spawn rate while under attack; base interval scales with difficulty
        _base_interval = max(60, int(ENEMY_ANTHILL_SPAWN_INTERVAL / difficulty_speed))
        tick = ENEMY_ANTHILL_SURGE_MULT if (ENEMY_ANTHILL_SURGE_ENABLED and self.under_attack_timer > 0) else 1
        self.spawn_timer -= tick
        if self.spawn_timer <= 0:
            self.spawn_timer = _base_interval
            enemy_ants.append(EnemyAnt(self.pos.x, self.pos.y, self.pos))

    def draw(self, surface):
        """Draw the living anthill with its health bar, or the greyed-out mound."""
        # Always draw — even when defeated, the mound remains as a landmark
        global _font_anthill_lbl
        cx = int(self.pos.x - cam_x)
        cy = int(self.pos.y - cam_y)
        S  = self._surf.get_width()
        # Draw greyed-out mound when defeated
        if not self.alive:
            if not hasattr(self, "_grey_surf"):
                self._grey_surf = self._surf.copy()
                _gsurf = pygame.Surface(self._grey_surf.get_size(), pygame.SRCALPHA)
                _gsurf.fill((80, 80, 80, 160))
                self._grey_surf.blit(_gsurf, (0, 0), special_flags=pygame.BLEND_RGBA_MULT)
            surface.blit(self._grey_surf, (cx - S//2, cy - S//2))
            # Hide label if a queen is en route, or if a player anthill now
            # occupies (or is very close to) this spot
            _queen_coming = any(q.target_anthill is self for q in queen_ants)
            _converted = any(math.hypot(ah.pos.x - self.pos.x, ah.pos.y - self.pos.y) < 40
                             for ah in anthills)
            if not _queen_coming and not _converted:
                if _font_anthill_lbl is None:
                    _fah = pygame.font.SysFont("Arial", 10, bold=True)
                    _font_anthill_lbl = (
                        _fah.render("Defeated Anthill", True, (160, 120, 80)),
                        _fah.render("Enemy Hill", True, (255, 100, 80))
                    )
                _dlbl = _font_anthill_lbl[0]
                surface.blit(_dlbl, (cx - _dlbl.get_width()//2, cy - self._vis_top - _dlbl.get_height() - 2))
            return
        surface.blit(self._surf, (cx - S//2, cy - S//2))
        # Health bar
        bar_w = 50
        bx, by = cx - bar_w//2, cy - self._vis_top - 8
        pygame.draw.rect(surface, (60, 0, 0),    (bx, by, bar_w, 5))
        pygame.draw.rect(surface, (200, 30, 10), (bx, by, int(bar_w * self.health / self.max_health), 5))
        if _font_anthill_lbl is None:
            _fah2 = pygame.font.SysFont("Arial", 10, bold=True)
            _font_anthill_lbl = (
                _fah2.render("Defeated Anthill", True, (160, 120, 80)),
                _fah2.render("Enemy Hill", True, (255, 100, 80))
            )
        lbl = _font_anthill_lbl[1]
        surface.blit(lbl, (cx - lbl.get_width()//2, by - lbl.get_height() - 1))

SPATIAL_CELL = 80  # pixel size of each spatial grid cell

_SENSE_ANG = math.radians(35)   # angle of the left/right pheromone samples (see Ant.update)

# SpatialGrid divides the play area into SPATIAL_CELL×SPATIAL_CELL pixel buckets.
# Entities are inserted by position each frame; nearby() returns all objects
# within a (2*radius+1)² neighbourhood of cells — O(1) vs O(n) linear scan.
class SpatialGrid:
    """Uniform spatial hash grid for O(1) average neighbour lookups.
    Used to avoid O(n²) ant-vs-enemy distance checks each frame.

    Cell size is SPATIAL_CELL pixels. Objects are inserted each frame
    and queried by nearby() for combat, toxicity, and threat detection."""
    _EMPTY = ()

    def __init__(self, precompute=False):
        self._grid = {}
        # precompute=True: on first query after a rebuild, each object is copied
        # into every cell of its neighbourhood, so nearby() becomes a single dict
        # lookup instead of 9-25. Best for grids that are queried far more often
        # than they hold objects (enemies, food, toxic dead ants).
        self._precompute = precompute
        self._nb = {}   # radius -> {cell: [objs in that cell's neighbourhood]}

    def clear(self):
        """Empty the grid."""
        self._grid.clear()
        self._nb.clear()

    def insert(self, obj, x, y):
        """Add obj at world position (x, y)."""
        key = (int(x) // SPATIAL_CELL, int(y) // SPATIAL_CELL)
        if key in self._grid:
            self._grid[key].append(obj)
        else:
            self._grid[key] = [obj]
        if self._nb: self._nb.clear()

    def _build_nb(self, radius):
        """Precompute the nearby() lists of every cell for this radius."""
        nb = {}
        offs = [(dx, dy) for dx in range(-radius, radius + 1) for dy in range(-radius, radius + 1)]
        for (cx, cy), objs in self._grid.items():
            for dx, dy in offs:
                k = (cx + dx, cy + dy)
                lst = nb.get(k)
                if lst is None: nb[k] = list(objs)
                else: lst.extend(objs)
        self._nb[radius] = nb
        return nb

    def nearby(self, x, y, radius=1):
        """Return all objects in the (2*radius+1)² neighbourhood of cell (x,y).
        radius=1 covers a 3×3 block — sufficient for all interaction distances
        up to one cell (SPATIAL_CELL = 80 px); each extra step adds 80 px more."""
        if not self._grid:
            return SpatialGrid._EMPTY
        cx, cy = int(x) // SPATIAL_CELL, int(y) // SPATIAL_CELL
        if self._precompute:
            nb = self._nb.get(radius)
            if nb is None: nb = self._build_nb(radius)
            return nb.get((cx, cy), SpatialGrid._EMPTY)
        get = self._grid.get
        out = []
        for dx in range(-radius, radius + 1):
            for dy in range(-radius, radius + 1):
                cell = get((cx + dx, cy + dy))
                if cell:
                    out.extend(cell)
        return out

# One grid per entity type that participates in proximity queries
_ant_grid      = SpatialGrid()   # live ants  — queried by beetles
_enemy_grid    = SpatialGrid(precompute=True)  # live enemies — queried by ants
_dead_ant_grid = SpatialGrid(precompute=True)  # toxic dead ants — queried by live ants
_food_grid     = SpatialGrid(precompute=True)  # food on the map — queried by foragers

# Pre-allocated overlay surfaces — reused every frame to avoid memory allocation.
_ph_overlay      = pygame.Surface((SCREEN_WIDTH, PLAY_H), pygame.SRCALPHA)
_dark_overlay    = pygame.Surface((SCREEN_WIDTH, PLAY_H), pygame.SRCALPHA)
_dark_overlay.fill((0, 0, 0, 150))
_pause_overlay   = pygame.Surface((SCREEN_WIDTH, PLAY_H), pygame.SRCALPHA)
_pause_overlay.fill((0, 0, 0, 100))

def draw_dead_ant(surface, da):
    """Draw a dead ant in collapsed pose. Colour fades to grey over DEATH_GRACE
    frames. Red dot eyes appear at 60% fade. Toxic aura pulses after grace period."""
    cx, cy  = int(da.pos.x - cam_x), int(da.pos.y - cam_y)
    if fast_graphics:
        # Fast mode: single grey dot per corpse, no legs, no aura animation
        pygame.draw.circle(surface, (90, 90, 80), (cx, cy), 3)
        return
    ar      = math.radians(da.angle+90)
    ca, sa  = math.cos(ar), math.sin(ar)
    px, py  = -sa, ca
    fade    = min(1.0, da.death_timer/DEATH_GRACE)

    size_mult = 1.0
    if da.role == "super_major": size_mult = 2.7
    elif da.role == "major_soldier": size_mult = 2.2
    elif da.role == "soldier": size_mult = 1.8
    elif da.role == "necrophorist": size_mult = 1.8
    elif da.role == "harvester": size_mult = 1.6
    elif da.role == "gravekeeper": size_mult = 1.5
    elif da.role == "undertaker": size_mult = 1.2
    elif da.role == "hauler": size_mult = 2.1
    elif da.role == "porter": size_mult = 1.8
    elif da.role == "carrier": size_mult = 1.5
    elif da.role == "scavenger": size_mult = 1.3
    elif da.role == "leaf_cutter": size_mult = 1.4
    elif da.role == "aphid_farmer": size_mult = 1.7
    elif da.role == "fire_ant": size_mult = 1.4
    elif da.role == "poison_ant": size_mult = 1.0
    elif da.role == "scout": size_mult = 1.2

    sol = da.role in ("guard", "poison_ant", "fire_ant", "soldier", "major_soldier", "super_major")

    if   da.role == "super_major":    raw = (255,160, 20)
    elif da.role == "major_soldier":   raw = (240,100, 10)
    elif da.role == "soldier":         raw = (220, 50, 20)
    elif da.role == "fire_ant":      raw = (195, 30, 15)
    elif da.role == "guard":         raw = (160, 20, 10)
    elif da.role == "necrophorist":  raw = ( 30, 90,100)
    elif da.role == "gravekeeper":   raw = ( 40,110, 95)
    elif da.role == "undertaker":    raw = ( 55,130,115)
    elif da.role == "poison_ant":     raw = (185, 20,160)
    elif da.role == "hauler":        raw = ( 18, 18, 18)
    elif da.role == "porter":        raw = ( 30, 30, 30)
    elif da.role == "carrier":       raw = ( 48, 48, 48)
    elif da.role == "scout":         raw = ( 65, 65, 65)
    elif da.role == "leaf_cutter":   raw = ( 40, 160, 40)
    elif da.role == "aphid_farmer":  raw = ( 20, 180, 140)
    elif da.role == "harvester":     raw = (195,105, 30)
    elif da.role == "scavenger":     raw = (165, 90, 25)
    else:                            raw = ( 85, 85, 85)

    bc  = (int(raw[0]+(110-raw[0])*fade), int(raw[1]+(105-raw[1])*fade), int(raw[2]+(100-raw[2])*fade))
    lc  = (max(0,bc[0]-20), max(0,bc[1]-20), max(0,bc[2]-20))
    for j,along in enumerate((-2,1,4)):
        for side in (-1,1):
            sp=5*side+(j-1)*1.5
            bx=int(cx+ca*along*size_mult+px*2*size_mult*side); by=int(cy+sa*along*size_mult+py*2*size_mult*side)
            pygame.draw.line(surface,lc,(bx,by),(int(bx+px*sp*size_mult+ca*(j-1)*1.2*size_mult), int(by+py*sp*size_mult+sa*(j-1)*1.2*size_mult)), max(1, int(size_mult)))
    abx=int(cx-ca*5*size_mult); aby=int(cy-sa*5*size_mult)
    pygame.draw.circle(surface,bc,(abx,aby), int((4 if sol else 3) * size_mult))
    pygame.draw.circle(surface,bc,(cx,cy), int(2 * size_mult))
    hx=int(cx+ca*5*size_mult); hy=int(cy+sa*5*size_mult)
    pygame.draw.circle(surface,bc,(hx,hy), int((4 if sol else 3) * size_mult))
    if fade > 0.6:
        for s in (-1,1):
            pygame.draw.circle(surface,(200,60,60),(int(hx+px*1.8*size_mult*s+ca*size_mult), int(hy+py*1.8*size_mult*s+sa*size_mult)), max(1, int(size_mult)))
    if da.death_timer > DEATH_GRACE:
        pulse  = 0.75+0.25*math.sin(da.death_timer*0.05)
        aura_r = int(TOXIC_RADIUS*pulse)
        _aura_s = TOXIC_RADIUS * 2 + 4   # fixed max size
        if not hasattr(draw_dead_ant, "_aura_surf"):
            draw_dead_ant._aura_surf = pygame.Surface((_aura_s*2, _aura_s*2), pygame.SRCALPHA)
        _aura_c = draw_dead_ant._aura_surf; _aura_c.fill((0,0,0,0))
        _off = _aura_s  # draw at centre of fixed surface
        pygame.draw.circle(_aura_c,(180,30,30,18), (_off,_off), aura_r)
        pygame.draw.circle(_aura_c,(220,60,20,35), (_off,_off), max(4,aura_r//2))
        surface.blit(_aura_c,(int(da.pos.x - cam_x)-_off, int(da.pos.y - cam_y)-_off))

def draw_ant_icon(surface, cx, cy, role, scale=1.0):
    """Draw a small upward-facing ant icon for the advancement tree UI.
    Colour and scale vary by role to distinguish each evolution tier."""
    ar = math.radians(-90); ca, sa = math.cos(ar), math.sin(ar); px, py = -sa, ca
    if   role == "hauler":       body_col=( 18, 18, 18); leg_col=(  8,  8,  8); eye_col=(140,140,140); size_mult=2.1*scale; sol=False
    elif role == "porter":       body_col=( 30, 30, 30); leg_col=( 16, 16, 16); eye_col=(130,130,130); size_mult=1.8*scale; sol=False
    elif role == "carrier":      body_col=( 48, 48, 48); leg_col=( 28, 28, 28); eye_col=(125,125,125); size_mult=1.5*scale; sol=False
    elif role == "scout":        body_col=( 65, 65, 65); leg_col=( 42, 42, 42); eye_col=(120,120,120); size_mult=1.2*scale; sol=False
    elif role == "leaf_cutter":  body_col=( 40, 160, 40); leg_col=( 20, 110, 20); eye_col=(200,255,200); size_mult=1.4*scale; sol=False
    elif role == "aphid_farmer": body_col=( 20, 180, 140); leg_col=( 10, 120,  90); eye_col=(180,255,230); size_mult=1.7*scale; sol=False
    elif role == "harvester":    body_col=(195,105, 30); leg_col=(140, 70, 15); eye_col=(255,230,160); size_mult=1.6*scale; sol=False
    elif role == "scavenger":    body_col=(165, 90, 25); leg_col=(115, 60, 12); eye_col=(255,215,140); size_mult=1.3*scale; sol=False
    elif role == "super_major":   body_col=(255,160, 20); leg_col=(195,105,  8); eye_col=(255,255,220); size_mult=2.7*scale; sol=True
    elif role == "major_soldier":  body_col=(240,100, 10); leg_col=(180, 60,  5); eye_col=(255,240,180); size_mult=2.2*scale; sol=True
    elif role == "soldier":        body_col=(220, 50, 20); leg_col=(160, 25,  8); eye_col=(255,220,140); size_mult=1.8*scale; sol=True
    elif role == "fire_ant":     body_col=(195, 30, 15); leg_col=(140, 12,  6); eye_col=(255,200,100); size_mult=1.4*scale; sol=True
    elif role == "guard":        body_col=(160, 20, 10); leg_col=(110, 10,  5); eye_col=(255,180, 80); size_mult=1.0*scale; sol=True
    elif role == "necrophorist": body_col=( 30, 90,100); leg_col=( 15, 55, 65); eye_col=( 80,255,220); size_mult=1.8*scale; sol=False
    elif role == "gravekeeper":  body_col=( 40,110, 95); leg_col=( 22, 70, 60); eye_col=( 80,240,200); size_mult=1.5*scale; sol=False
    elif role == "undertaker":   body_col=( 55,130,115); leg_col=( 30, 85, 75); eye_col=( 80,225,180); size_mult=1.2*scale; sol=False
    elif role == "poison_ant":    body_col=(185, 20,160); leg_col=(130,  8,110); eye_col=(255,180,255); size_mult=1.0*scale; sol=True
    else:                        body_col=( 85, 85, 85); leg_col=( 55, 55, 55); eye_col=(115,115,115); size_mult=1.0*scale; sol=False

    for j, along in enumerate((-2,1,4)):
        for side in (-1,1):
            bx=int(cx+ca*along*size_mult+px*2*size_mult*side); by=int(cy+sa*along*size_mult+py*2*size_mult*side)
            pygame.draw.line(surface,leg_col,(bx,by),(int(bx+px*3*size_mult*side), int(by+py*3*size_mult*side)), max(1, int(size_mult*0.8)))
    abx=int(cx-ca*5*size_mult); aby=int(cy-sa*5*size_mult)
    pygame.draw.circle(surface,body_col,(abx,aby), int((4 if sol else 3) * size_mult))
    pygame.draw.circle(surface,body_col,(cx, cy), int(2 * size_mult))
    hx=int(cx+ca*5*size_mult); hy=int(cy+sa*5*size_mult)
    pygame.draw.circle(surface,body_col,(hx,hy), int((4 if sol else 3) * size_mult))
    for s in (-1,1):
        pygame.draw.circle(surface,eye_col,(int(hx+px*1.8*size_mult*s+ca*size_mult), int(hy+py*1.8*size_mult*s+sa*size_mult)), max(1, int(1*size_mult)))
        ax1=int(hx+px*1.5*size_mult*s); ay1=int(hy+py*1.5*size_mult*s)
        pygame.draw.line(surface,leg_col,(ax1,ay1),(int(ax1+ca*3*size_mult+px*1.5*size_mult*s), int(ay1+sa*3*size_mult+py*1.5*size_mult*s)), max(1, int(size_mult*0.8)))
        pygame.draw.circle(surface,body_col,(int(ax1+ca*3*size_mult+px*1.5*size_mult*s), int(ay1+sa*3*size_mult+py*1.5*size_mult*s)), max(1, int(size_mult*0.8)))
    if sol:
        for s in (-1,1):
            mx1=int(hx+px*2*size_mult*s+ca*size_mult); my1=int(hy+py*2*size_mult*s+sa*size_mult)
            pygame.draw.line(surface,body_col,(mx1,my1),(int(mx1+ca*3*size_mult+px*size_mult*s), int(my1+sa*3*size_mult+py*size_mult*s)), max(1, int(1*size_mult)))

# Pheromone trails are drawn into a tiny surface with one pixel per grid cell,
# then scaled up GRID_SIZE times (nearest-neighbour, so each cell is the same
# solid square as before) and blitted once. Uses numpy when it is installed,
# otherwise a plain Python loop over the visible cells.
try:
    import numpy as _np
except Exception:
    _np = None
_PH_VIS_W = SCREEN_WIDTH // GRID_SIZE + 2
_PH_VIS_H = PLAY_H // GRID_SIZE + 2
_ph_small = pygame.Surface((_PH_VIS_W, _PH_VIS_H), pygame.SRCALPHA)
_ph_big   = pygame.Surface((_PH_VIS_W * GRID_SIZE, _PH_VIS_H * GRID_SIZE), pygame.SRCALPHA)
_ph_last  = [None, -1]   # [(gx0, gy0, w, h) of the cached overlay, frame it was built]

def draw_pheromones(surface):
    """Render pheromone trails (cells above 2) as a translucent blue-purple overlay."""
    _cxi_ph, _cyi_ph = int(cam_x), int(cam_y)
    gx0 = max(0, _cxi_ph // GRID_SIZE)
    gy0 = max(0, _cyi_ph // GRID_SIZE)
    w = min(COLS - gx0, _PH_VIS_W)
    h = min(ROWS - gy0, _PH_VIS_H)
    if w <= 0 or h <= 0:
        return
    bw, bh = w * GRID_SIZE, h * GRID_SIZE
    big = _ph_big.subsurface((0, 0, bw, bh))
    _fc = getattr(pygame, "_frame_counter", 0)
    # Trails change slowly: rebuild the overlay every other frame (or at once if
    # the view moved to different cells); in between the cached one is reused.
    if _ph_last[0] == (gx0, gy0, w, h) and _fc - _ph_last[1] < 2:
        _ph_blit(surface, big, gx0, gy0, _cxi_ph, _cyi_ph)
        return
    _ph_last[0] = (gx0, gy0, w, h); _ph_last[1] = _fc
    small = _ph_small
    small.fill((0, 0, 0, 0))
    if _np is not None:
        arr = _np.array(pheromone_grid[gx0:gx0 + w])[:, gy0:gy0 + h]
        v   = _np.minimum(255, arr * 3).astype(_np.int32)          # int(min(255, val*3))
        on  = arr > 2
        rgb = pygame.surfarray.pixels3d(small)
        rgb[:w, :h, 0] = _np.maximum(0, 60 - v // 4)
        rgb[:w, :h, 1] = 0
        rgb[:w, :h, 2] = _np.maximum(90, 170 - v // 4)
        del rgb
        alp = pygame.surfarray.pixels_alpha(small)
        alp[:w, :h] = _np.where(on, _np.minimum(140, v) // 2, 0)   # half opacity (visual only)
        del alp
    else:
        _set = small.set_at
        for gx in range(gx0, gx0 + w):
            col = pheromone_grid[gx]
            for gy in range(gy0, gy0 + h):
                val = col[gy]
                if val > 2:
                    v = int(min(255, val*3))
                    _set((gx - gx0, gy - gy0), (max(0,60-v//4), 0, max(90,170-v//4), min(140, v) // 2))
    pygame.transform.scale(small.subsurface((0, 0, w, h)), (bw, bh), big)
    _ph_blit(surface, big, gx0, gy0, _cxi_ph, _cyi_ph)

def _ph_blit(surface, big, gx0, gy0, cxi, cyi):
    """Blit the scaled trail overlay at its place in the view, never over the toolbar."""
    _old_clip = surface.get_clip()
    surface.set_clip(pygame.Rect(0, 0, SCREEN_WIDTH, PLAY_H))   # never over the toolbar
    surface.blit(big, (gx0 * GRID_SIZE - cxi, gy0 * GRID_SIZE - cyi))
    surface.set_clip(_old_clip)

_tech_tree_cache_surf = None
_tech_tree_cache_key  = None  # invalidated when seen_roles or toggles change

def draw_tech_tree(surface):
    """Draw both advancement trees side-by-side in the toolbar.
    Nodes with a green border are toggled on; red border means off.
    Clicking a node toggles whether ants can advance into that role.
    All rendered rects are stored in tech_tree_rects for hover/click detection.
    Forager tree on the left (XF), guard tree on the right (XS).
    The tree is cached to a surface and only redrawn when state changes."""
    global _tech_tree_cache_surf, _tech_tree_cache_key

    _cache_key = (frozenset(seen_roles),
                  frozenset(k for k, v in advancement_toggles.items() if v))

    C  = 65   # column step
    R  = 40   # row step
    XF = 255  # forager origin x
    XS = 710  # soldier origin x

    NODES = {
        "forager":       (None,            XF,       toolbar_y + 8+R,    0),
        "scout": ("forager",       XF+C,     toolbar_y + 8+R,    ADVANCE_COST_SCOUT),
        "carrier":  ("scout", XF+C*2,   toolbar_y + 8+R,    ADVANCE_COST_CARRIER),
        "porter":  ("carrier",  XF+C*3,   toolbar_y + 8+R,    ADVANCE_COST_PORTER),
        "hauler": ("porter",  XF+C*4,   toolbar_y + 8+R,    ADVANCE_COST_HAULER),
        "leaf_cutter":   ("scout",  XF+C*2,   toolbar_y + 8,      ADVANCE_COST_LEAF_CUTTER),
        "aphid_farmer":  ("leaf_cutter", XF+C*3, toolbar_y + 8,    ADVANCE_COST_APHID_FARMER),
        "scavenger":     ("scout", XF+C*2,   toolbar_y + 8+R*2,  ADVANCE_COST_SCAVENGER),
        "harvester":     ("scavenger",     XF+C*3,   toolbar_y + 8+R*2,  ADVANCE_COST_HARVESTER),
        "guard":       (None,            XS,       toolbar_y + 8,      0),
        "fire_ant":      ("guard",       XS+C,     toolbar_y + 8,      ADVANCE_COST_GUARD),
        "undertaker":    ("guard",       XS+C,     toolbar_y + 8+R,    ADVANCE_COST_UNDERTAKER),
        "poison_ant":     ("guard",       XS+C,     toolbar_y + 8+R*2,  ADVANCE_COST_POISON_ANT),
        "soldier":   ("fire_ant",      XS+C*2,   toolbar_y + 8,      ADVANCE_COST_SOLDIER),
        "major_soldier":   ("soldier",   XS+C*3,   toolbar_y + 8,      ADVANCE_COST_MAJOR_SOLDIER),
        "super_major":    ("major_soldier",   XS+C*4,   toolbar_y + 8,      ADVANCE_COST_SUPER_MAJOR),
        "gravekeeper":   ("undertaker",    XS+C*2,   toolbar_y + 8+R,    ADVANCE_COST_GRAVEKEEPER),
        "necrophorist":   ("gravekeeper",   XS+C*3,   toolbar_y + 8+R,    ADVANCE_COST_NECROPHORIST),
    }

    # Always update tech_tree_rects (used for click/hover detection each frame)
    tech_tree_rects.clear()
    for role, (prereq, x, y, cost) in NODES.items():
        if prereq is None or prereq in seen_roles:
            tech_tree_rects[role] = pygame.Rect(x, y, 36, 30)

    # Only redraw the cached surface when state has changed
    if _tech_tree_cache_surf is None or _cache_key != _tech_tree_cache_key:
        _th = SCREEN_HEIGHT - PLAY_H
        if _tech_tree_cache_surf is None:
            _tech_tree_cache_surf = pygame.Surface((SCREEN_WIDTH, _th), pygame.SRCALPHA).convert_alpha()
        _tech_tree_cache_surf.fill((0, 0, 0, 0))
        _cs = _tech_tree_cache_surf
        _yo = PLAY_H  # y-offset: toolbar starts at PLAY_H

        for role, (prereq, x, y, cost) in NODES.items():
            if prereq is not None and (prereq in seen_roles):
                px, py = NODES[prereq][1], NODES[prereq][2]
                if role in ("leaf_cutter", "undertaker", "scavenger", "poison_ant"):
                    pygame.draw.line(_cs, (100,100,100), (px+18, py+30-_yo), (px+18, y+15-_yo), 2)
                    pygame.draw.line(_cs, (100,100,100), (px+18, y+15-_yo), (x, y+15-_yo), 2)
                else:
                    pygame.draw.line(_cs, (100,100,100), (px+36, py+15-_yo), (x, y+15-_yo), 2)

        for role, (prereq, x, y, cost) in NODES.items():
            if prereq is None or prereq in seen_roles:
                rect = pygame.Rect(x, y - _yo, 36, 30)
                if prereq is not None:
                    border_color = (40, 220, 40) if advancement_toggles[role] else (220, 40, 40)
                    pygame.draw.rect(_cs, border_color, rect.inflate(4, 4))
                else:
                    pygame.draw.rect(_cs, (100, 100, 100), rect.inflate(4, 4))
                pygame.draw.rect(_cs, (40, 40, 40), rect)
                draw_ant_icon(_cs, rect.centerx, rect.centery + 1, role, scale=0.8)

        _tech_tree_cache_key = _cache_key

    surface.blit(_tech_tree_cache_surf, (0, PLAY_H))


# ===========================================================================
# GAME STATE
# ===========================================================================


# ---------------------------------------------------------------------------
# BALANCE REPORT (switched off) — the calls to _take_snapshot and
# _print_balance_report in the main loop are commented out
# ---------------------------------------------------------------------------
_balance_snapshots = []
_snapshot_timer    = 0
SNAPSHOT_INTERVAL  = 1800   # frames (~30s at 60fps)
_game_number       = 0      # increments each reset

_ROLE_LEVEL = {
    "forager":1,"scout":2,"carrier":3,"porter":4,"hauler":5,
    "leaf_cutter":3,"aphid_farmer":4,"scavenger":3,"harvester":4,
    "guard":1,"fire_ant":2,"soldier":3,"major_soldier":4,"super_major":5,
    "undertaker":2,"gravekeeper":3,"necrophorist":4,"poison_ant":2,
}
_ROLE_SHORT = {
    "forager":"Forg","scout":"Scout","carrier":"Carr","porter":"Port","hauler":"Haul",
    "leaf_cutter":"LfCut","aphid_farmer":"AphFm","scavenger":"Scav","harvester":"Harv",
    "guard":"Grd","fire_ant":"Fire","soldier":"Sldr","major_soldier":"Majr",
    "super_major":"SupMj","undertaker":"Undr","gravekeeper":"Grvk",
    "necrophorist":"Ncrp","poison_ant":"Psn",
}
_ROLE_ORDER = ["forager","scout","carrier","porter","hauler",
               "leaf_cutter","aphid_farmer","scavenger","harvester",
               "guard","fire_ant","soldier","major_soldier","super_major",
               "undertaker","gravekeeper","necrophorist","poison_ant"]

def _take_snapshot(game_t, food, ants_list, diff_mult, score):
    """Record food, ants per role, threat and score for the balance report."""
    counts = {}
    for a in ants_list:
        if a.alive:
            counts[a.role] = counts.get(a.role, 0) + 1
    detail = []
    for r in _ROLE_ORDER:
        if r in counts:
            detail.append("%s(L%s)x%d" % (_ROLE_SHORT.get(r, r), _ROLE_LEVEL.get(r, "?"), counts[r]))
    _balance_snapshots.append({
        "time_s":   int(game_t / 60),
        "threat":   round(diff_mult, 2),
        "food":     food,
        "ants":     sum(counts.values()),
        "detail":   detail,
        "score":    score,
    })

def _print_balance_report(diff_label, final_score):
    """Print a per-game balance snapshot to the terminal (disabled in release)."""
    pass

def reset_game():
    """Start over: reset every piece of game state to its starting value.

    Called at startup, by New Game / Play Again and after accepting a victory.
    Player settings (sound, music, edge scroll, graphics, pheromone sliders) are
    kept. Leaves choosing_difficulty = True so the start screen is shown.
    """
    # Map and camera
    global TERRAIN_SURF, _terrain_draw, _roads_key, _terrain_fresh, cam_x, cam_y
    global pheromone_grid, FOOD_SOURCES, foods, _food_hotspot
    # Ants, anthills and everything else on the map
    global ants, dead_ants, dead_enemies, anthills, queen_ants, defeated_anthills_available
    global leaves, leaf_spawn_timer, aphid_farms, streams, birds, bird_spawn_timer
    global beetles, beetle_spawn_timer, alive_beetles, current_max_beetles
    global caterpillars, caterpillar_spawn_timer, alive_caterpillars, current_max_caterpillars
    global antlions, antlion_spawn_timer, alive_antlions, current_max_antlions
    global lizards, lizard_spawn_timer, alive_lizards, current_max_lizards, current_lizard_interval
    global enemy_ants, enemy_anthills, enemy_colony_timer, enemy_anthill_enabled, enemy_ant_cap_enabled
    global _enemy_anthill_next_threshold, _first_eh_delay
    # Progress, timers and victory
    global game_stats, game_timer, grace_timer, _grace_total, game_over, game_paused, game_won
    global choosing_difficulty, seen_roles, advancement_toggles, _summary, _confirm_reset
    global _territory_hold, _territory_contested
    global _victory_prompt, _victory_declined, _victory_btns, _victory_preview, _victory_at_frames
    # Orders, placement modes and selections
    global build_mode, build_mode_rally, build_mode_forage, build_mode_queen, build_mode_aphid_farm
    global rally_cooldown, rally_charges, forage_point, forage_cooldown, forage_timer, forage_used_once
    global auto_buy_forager, auto_buy_guard, _auto_buy_timer, _auto_buy_sound_timer
    global selected_leaf_cutter, selected_leaf, auto_leaf_retrieval, _tab_hill_idx
    global colony_names, colony_naming_mode, _naming_anthill, _hill_click, _order_click_ms
    # Notices, tips, developer mode, balance report and music
    global _lowfps_frames, _lowfps_showing, _lowfps_btns, _lowfps_offers
    global _tip_shown_at, _last_tip_dismissed_at
    global dev_mode_active, _dev_cmd_buf, _dev_place_hill, _dev_queen_mode
    global _balance_snapshots, _snapshot_timer, _game_number
    global _music_queue, _music_q_idx, _bird_override

    # --- Map and camera ---
    if not _terrain_fresh:   # every game gets its own look: new grass noise and sandy patches
        TERRAIN_SURF = build_terrain(MAP_W, MAP_H + 150, seed=random.randrange(1 << 30)).convert()
        _terrain_draw = TERRAIN_SURF
        _roads_key = None
        _terrain_fresh = True
    cam_x = cam_y = 0.0
    pheromone_grid = [[0.0]*ROWS for _ in range(COLS)]
    active_pheromone_cells.clear()
    FOOD_SOURCES, foods = _generate_fair_food()
    _food_hotspot = None          # recomputed from the new game's food on first draw

    # --- Ants, anthills and everything else on the map ---
    ants = []; dead_ants = []; dead_enemies = []
    anthills = []; queen_ants = []; defeated_anthills_available = 0
    leaves = []; leaf_spawn_timer = LEAF_SPAWN_INTERVAL // 2
    aphid_farms = []; streams = []
    birds = []; bird_spawn_timer = BIRD_SPAWN_INTERVAL
    beetles = []; beetle_spawn_timer = BEETLE_SPAWN_INTERVAL // 2
    caterpillars = []; caterpillar_spawn_timer = CATERPILLAR_SPAWN_INTERVAL
    antlions = []; antlion_spawn_timer = ANTLION_SPAWN_INTERVAL
    lizards = []; lizard_spawn_timer = LIZARD_SPAWN_INTERVAL
    # Running alive counters: +1 on spawn, -1 on death (saves recounting every frame)
    alive_beetles = alive_caterpillars = alive_antlions = alive_lizards = 0
    current_max_beetles = current_max_caterpillars = current_max_antlions = current_max_lizards = 0
    current_lizard_interval = 0
    enemy_ants = []; enemy_anthills = []
    enemy_colony_timer = 1        # 0 = place an enemy anthill now (set by the main loop)
    enemy_anthill_enabled = True
    enemy_ant_cap_enabled = ENEMY_ANT_CAP_DEFAULT
    _enemy_anthill_next_threshold = 4.0
    _first_eh_delay = FIRST_ENEMY_ANTHILL_DELAY

    # --- Progress, timers and victory ---
    game_stats = {'food':5,'ants_killed':0,'beetles_killed':0,'score':0,'leaves':0,
                  'food_gathered':0,'enemies_killed':0,'enemy_hills_destroyed':0,
                  'anthills_captured':0,'peak_ants':0,'play_frames':0,'peak_territory':0.0}
    game_timer = 0
    grace_timer = GRACE_FRAMES    # grace period before enemies spawn
    _grace_total = 0
    game_over = game_paused = game_won = False
    choosing_difficulty = True    # show the start screen before play begins
    seen_roles = set()            # roles the colony has had so far; unlocks tree nodes and tips
    advancement_toggles = {       # which roles ants may advance into
        "scout": True, "carrier": True, "porter": True, "hauler": True, "scavenger": True, "harvester": True, "leaf_cutter": True, "aphid_farmer": True,
        "fire_ant": True, "soldier": True, "major_soldier": True, "super_major": True, "undertaker": True, "gravekeeper": True,
        "necrophorist": True, "poison_ant": True,
    }
    _summary = None; _confirm_reset = False
    _territory_hold = 0; _territory_contested = False
    _victory_prompt = _victory_declined = False
    _victory_btns = _victory_preview = _victory_at_frames = None

    # --- Orders, placement modes and selections ---
    build_mode = build_mode_rally = build_mode_forage = build_mode_queen = build_mode_aphid_farm = False
    rallies.clear()
    rally_cooldown = 0; rally_charges = RALLY_MAX_CHARGES
    forage_point = None; forage_cooldown = 0; forage_timer = 0; forage_used_once = False
    auto_buy_forager = auto_buy_guard = False
    _auto_buy_timer = _auto_buy_sound_timer = 0
    selected_leaf_cutter = None; selected_leaf = None; auto_leaf_retrieval = True
    _tab_hill_idx = -1
    colony_names = {}; colony_naming_mode = False; _naming_anthill = None
    _hill_click = (None, -99999); _order_click_ms = -99999

    # --- Notices, tips, developer mode and balance report ---
    _events.clear(); _alert_arrow_rects.clear()
    _lowfps_frames = 0; _lowfps_showing = False; _lowfps_btns = None; _lowfps_offers = 0
    beginner_tips_dismissed.clear()
    _tip_shown_at = {}; _last_tip_dismissed_at = -99999
    dev_mode_active = False; _dev_cmd_buf = ""; _dev_place_hill = False; _dev_queen_mode = False
    _balance_snapshots = []; _snapshot_timer = 0; _game_number += 1

    # --- Back to the base music track (also ends a bird's track) ---
    _bird_override = False
    _music_queue = [TRACK_BASE]; _music_q_idx = 0
    try:
        if music_enabled: _load_track(TRACK_BASE)
    except Exception: pass

# Module-level defaults for state that reset_game() and the main loop use
FOOD_SOURCES = []
leaves = []
leaf_spawn_timer = LEAF_SPAWN_INTERVAL // 2
aphid_farms = []
build_mode_aphid_farm = False  # True while player is placing an aphid farm
alive_beetles = 0
alive_caterpillars = 0
alive_antlions = 0
alive_lizards = 0
current_lizard_interval = 0
birds = []
bird_spawn_timer = BIRD_SPAWN_INTERVAL
enemy_ants = []
enemy_anthills = []
active_pheromone_cells = set()  # tracks only cells with pheromone > 0
difficulty_speed    = 1.0        # multiplier on threat progression rate
difficulty_mult     = 0.0        # current threat multiplier — updated each frame
choosing_difficulty = True       # starts True; set False once player picks
fast_graphics       = False      # True = minimal drawing for large unit counts
dev_mode_screen     = False      # True = showing developer parameter input screen
_dev_cmd_buf        = ""         # accumulated keystrokes for dev mode commands
_dev_cmd_msg        = ""         # feedback shown in the dev prompt after a command
_dev_cmd_msg_until  = 0          # pygame ticks (ms) until the feedback message hides
_dev_place_hill     = False      # True while waiting for player to click map to place enemy anthill
_dev_queen_mode     = False      # dev "queen": next click on an enemy anthill sends a free queen
dev_fields          = ["50000", "5", "2", "1000"]  # [food, threat_level, difficulty_index, leaves]
dev_active_field    = 0          # which field is currently focused
dev_mode_active     = False      # True while playing a developer-launched session
dev_type_buffer          = ""         # accumulates keypresses on difficulty screen; "dev" triggers dev mode
show_about               = False      # True = showing About/README overlay on launch screen
about_scroll             = 0          # scroll offset for about overlay
selected_leaf_cutter     = None   # the ant currently selected for leaf-cutting commands
_dev_last_click          = {}     # {role: time_ms} for double-click detection in dev mode
selected_leaf            = None   # Leaf object the player has clicked to assign to a leaf-cutter
auto_leaf_retrieval      = True   # when True, leaf-cutters/aphid-farmers auto-deliver leaves to anthill
beginner_tips_dismissed = set()  # IDs of tips the player has dismissed
_tip_shown_at          = {}    # {tip_id: ms} when the tip first appeared
_last_tip_dismissed_at  = -99999  # ms timestamp; large negative so gap is elapsed at start
_TIP_AFTER_DISMISS_MS   = 3000    # 3 second gap before next tip (ms)
# Settings remembered between sessions (sound, music, edge scroll, graphics mode,
# full screen and the pheromone sliders)
SETTINGS_PATH = os.path.join(os.path.expanduser("~"), ".belligerant_settings.json")

def _settings_snapshot():
    """Current values of the settings that are remembered between sessions."""
    return {"sound": bool(sound_enabled), "music": bool(music_enabled),
            "edge_scroll": bool(edge_scroll_enabled), "fast_graphics": bool(fast_graphics),
            "fullscreen": bool(is_fullscreen),
            "scent": round(float(pheromone_influence), 4),
            "deposit": round(float(deposit_strength), 4),
            "evap": round(float(evap_rate), 6)}

def _save_settings(snap):
    """Write a settings snapshot to SETTINGS_PATH."""
    try:
        with open(SETTINGS_PATH, "w") as fh:
            json.dump(snap, fh)
    except Exception:
        pass

def _load_settings():
    """Apply saved settings, if any. Bad or missing values keep the defaults."""
    global sound_enabled, music_enabled, edge_scroll_enabled, fast_graphics
    global pheromone_influence, deposit_strength, evap_rate
    try:
        with open(SETTINGS_PATH) as fh:
            d = json.load(fh)
    except Exception:
        return {}
    if not isinstance(d, dict):
        return {}
    def _b(k, cur): return d[k] if isinstance(d.get(k), bool) else cur
    def _f(k, cur, lo, hi):
        """Saved number for k limited to lo..hi, or cur if missing or invalid."""
        v = d.get(k)
        return max(lo, min(hi, float(v))) if isinstance(v, (int, float)) and not isinstance(v, bool) else cur
    sound_enabled       = _b("sound", sound_enabled)
    music_enabled       = _b("music", music_enabled)
    edge_scroll_enabled = _b("edge_scroll", edge_scroll_enabled)
    fast_graphics       = _b("fast_graphics", fast_graphics)
    pheromone_influence = _f("scent", pheromone_influence, 0.0, SCENT_MAX)
    deposit_strength    = _f("deposit", deposit_strength, 0.0, DEPOSIT_MAX)
    evap_rate           = _f("evap", evap_rate, _evap_from_slider(0.0), _evap_from_slider(1.0))
    return d

_saved_settings = _load_settings()   # before reset_game() so saved Music: Off never starts a track
if not music_enabled:
    try: pygame.mixer.music.stop()
    except Exception: pass
reset_game()

toolbar_rect  = pygame.Rect(0, toolbar_y, SCREEN_WIDTH, 150)
# Dev mode field rects — defined once, used in both click handler and draw
_DEV_FIELD_RECTS = [
    pygame.Rect(SCREEN_WIDTH//2 - 100, 228, 200, 58),
    pygame.Rect(SCREEN_WIDTH//2 - 100, 313, 200, 58),
    pygame.Rect(SCREEN_WIDTH//2 - 100, 398, 200, 58),
    pygame.Rect(SCREEN_WIDTH//2 - 100, 483, 200, 58),
]
hill_btn      = pygame.Rect(10,  toolbar_y + 55, 60,  35)
PLAY_AGAIN_RECT = pygame.Rect(SCREEN_WIDTH//2 - 140, PLAY_H//2 + 170, 280, 60)
RECORDS_PATH  = os.path.join(os.path.expanduser("~"), ".belligerant_records.json")  # best runs
aphid_farm_btn   = pygame.Rect(75,  toolbar_y + 97, 75, 35)
auto_leaf_btn    = pygame.Rect(157, toolbar_y + 97, 78, 35)
forager_btn   = pygame.Rect(75,  toolbar_y + 55, 75,  35)
guard_btn   = pygame.Rect(160, toolbar_y + 55, 75,  35)
rally_btn   = pygame.Rect(160, toolbar_y + 12, 75,  35)  # rally point — directly above Guard button
forage_btn  = pygame.Rect(75,  toolbar_y + 12, 75,  35)  # forage call — directly above Forager button
queen_btn   = pygame.Rect(10,  toolbar_y + 97, 60,  35)  # send queen — below Hill button
# Dev mode spawn buttons — placed in the gap between forager and soldier trees
# Forager tree right edge ~551, soldier tree left edge 710 — 159px gap
dev_lizard_btn = pygame.Rect(558, toolbar_y + 15, 72, 30)
dev_bird_btn   = pygame.Rect(558, toolbar_y + 52, 72, 30)

# Button layout:
#   Default: standalone near sliders (left side of button area)
#   Right grid 2×3:
#     Row 1: Pause       | (wide — spans both cols)  <- just Pause full width row
#     Row 2: SFX: On/Off | Music: On/Off
#     Row 3: New Game    | Graphics
_BX  = 1210   # right grid left edge
_BTW = 96     # button width
_BTH = 38     # button height
_BG  = 6      # gap between buttons
# Default sits left of the grid, aligned with sliders
preset_1_btn   = pygame.Rect(1090, toolbar_y + 8, 100, _BTH)
edge_scroll_btn = pygame.Rect(_BX,          toolbar_y + 8,      _BTW, _BTH)
pause_btn    = pygame.Rect(_BX + _BTW+_BG,  toolbar_y + 8,      _BTW, _BTH)
sfx_btn      = pygame.Rect(_BX,            toolbar_y + 8+(_BTH+_BG),   _BTW, _BTH)
music_btn    = pygame.Rect(_BX + _BTW+_BG, toolbar_y + 8+(_BTH+_BG),   _BTW, _BTH)
reset_btn    = pygame.Rect(_BX,            toolbar_y + 8+(_BTH+_BG)*2,  _BTW, _BTH)
gfx_btn      = pygame.Rect(_BX + _BTW+_BG, toolbar_y + 8+(_BTH+_BG)*2, _BTW, _BTH)

# Tooltip display name lookup — defined once at module level (not per frame)
_DISPLAY_NAMES = {
    "forager":       "Forager — collects food.  (base unit)",
    "scout":         f"Scout — faster forager, carries more.  ({ADVANCE_COST_SCOUT} food)",
    "carrier":       f"Carrier — heavy hauler, carries a lot.  ({ADVANCE_COST_CARRIER} food)",
    "porter":        f"Porter — large food loads.  ({ADVANCE_COST_PORTER} food)",
    "hauler":        f"Hauler — elite food carrier.  ({ADVANCE_COST_HAULER} food)",
    "scavenger":     f"Scavenger — collects dead enemies for food.  ({ADVANCE_COST_SCAVENGER} food)",
    "harvester":     f"Harvester — faster scavenger.  ({ADVANCE_COST_HARVESTER} food)",
    "leaf_cutter":   f"Leaf-Cutter — picks up leaves; leads to Aphid Farmer.  ({ADVANCE_COST_LEAF_CUTTER} food)",
    "aphid_farmer":  f"Aphid Farmer — tends the aphid farm for passive income.  ({ADVANCE_COST_APHID_FARMER} food)",
    "guard":         "Guard — fights enemies.  (base unit)",
    "fire_ant":      f"Fire Ant — tougher, harder-hitting fighter.  ({ADVANCE_COST_GUARD} food)",
    "soldier":       f"Soldier — heavy fighter, high health.  ({ADVANCE_COST_SOLDIER} food)",
    "major_soldier": f"Major Soldier — advanced fighter, very high health.  ({ADVANCE_COST_MAJOR_SOLDIER} food)",
    "super_major":   f"Super Major — the colony's mightiest warrior.  ({ADVANCE_COST_SUPER_MAJOR} food)",
    "undertaker":    f"Undertaker — removes dead ant bodies; immune to toxin.  ({ADVANCE_COST_UNDERTAKER} food)",
    "gravekeeper":   f"Gravekeeper — faster undertaker.  ({ADVANCE_COST_GRAVEKEEPER} food)",
    "necrophorist":  f"Necrophorist — elite corpse removal, fastest undertaker.  ({ADVANCE_COST_NECROPHORIST} food)",
    "poison_ant":    f"Poison Ant — attacks twice as fast; big venom burst on death.  ({ADVANCE_COST_POISON_ANT} food)",
}

def _get_active_tips(anthills, ants, dead_enemies,
                     seen_roles, alive_beetles, alive_caterpillars,
                     alive_lizards, game_timer, game_stats):
    """Return ordered list of (tip_id, lines) for tips that are eligible to show.

    The draw loop shows only the FIRST entry.  Tips form a staged onboarding
    sequence: each stage only unlocks once the previous REQUIRED tip has been
    dismissed.  Optional tips (whose trigger conditions may not be met) are
    skipped so they don't permanently block later stages.
    """
    tips = []
    D = beginner_tips_dismissed
    n_guards = sum(1 for a in ants if a.alive and a.role in
                   ("guard","fire_ant","soldier","major_soldier","super_major","poison_ant"))

    # Helper: add a tip; return True if it was added (used to choose the
    # "waiting" tip when nothing else qualifies for a stage).
    def add(tip_id, lines):
        """Add a tip to the list."""
        tips.append((tip_id, lines)); return True

    # ── STAGE 0: no anthill yet ──────────────────────────────────────────────
    if not anthills:
        add("place_hill", [
            "Click Hill, then click the map near",
            "a food cluster to place your nest.",
            "The glowing patch on the minimap",
            "marks the richest food area.",
            "Scroll: arrow keys or drag the minimap.",
        ])
        return tips

    # Colony naming tip — shown as soon as anthill placed and not yet named
    if anthills and not colony_names.get(id(anthills[0]),"") and "colony_name_tip" not in D:
        tips.append(("colony_name_tip", [
            "Tip: double-click your anthill to",
            "name your colony!",
            "Press Enter, Esc, or click the",
            "map anywhere when done.",
        ]))
        return tips  # show naming tip before any other tutorial tip

    # ── STAGE 1: forager_intro (required — blocks until dismissed) ───────────
    if "forager" in seen_roles:
        add("forager_intro", [
            "Foragers collect food automatically.",
            "Watch them carry food back to the nest.",
            "Food (top of screen) rises as they",
            "deliver — you will spend it soon.",
        ])
    if "forager_intro" not in D:
        return tips

    # ── STAGE 1b: how to advance foragers (required; skipped once there is a Scout) ─
    if "scout" not in seen_roles:
        add("advance_forager", [
            "Upgrade your Foragers to Scouts!",
            "Click the highlighted Scout icon in",
            "the toolbar: green = on, red = off.",
            f"After {FORAGER_ADVANCE_FOOD} deliveries a Forager becomes",
            f"a Scout for {ADVANCE_COST_SCOUT} food. Scouts are faster",
            f"and carry {SCOUT_CARRY} food at a time.",
        ])
        if "advance_forager" not in D:
            return tips

    # ── STAGE 2: food_counter (required) ─────────────────────────────────────
    add("food_counter", [
        "Food (top of screen) lets you buy",
        "more ants and unlock new roles.",
        "Keep foragers working to grow",
        "your reserves!",
    ])
    if "food_counter" not in D:
        return tips

    # ── STAGE 3: recruit_hint — waits until player can afford something ───────
    if game_stats["food"] >= FORAGER_COST:
        add("recruit_hint", [
            "You have enough food to recruit!",
            f"Forager ({FORAGER_COST} food): collects food.",
            f"Guard ({GUARD_COST} food): fights enemies.",
            "Click the buttons or press F / G.",
            "Shift-click a button to auto-buy.",
        ])
    if "recruit_hint" not in D:
        return tips

    # ── STAGE 4: forage_hint ──────────────────────────────────────────────────
    add("forage_hint", [
        "Forage (above Forager), then click",
        "the map: half your foragers head",
        "there for 30 s, and nearby foragers",
        "keep joining. Click the small x on",
        "the green marker to cancel it.",
    ])
    if "forage_hint" not in D:
        return tips

    # ── STAGE 4b: grace period / threat warnings ─────────────────────────────
    add("grace_intro", [
        "The GRACE PERIOD bar (top left)",
        "fills before enemies start coming.",
        "Later, an INCOMING bar warns you",
        "before a new enemy anthill or a",
        "lizard arrives. P pauses the game.",
    ])
    if "grace_intro" not in D:
        return tips

    # ── STAGE 4c: how to win (required) ───────────────────────────────────────
    add("win_condition", [
        "HOW TO WIN: claim territory.",
        f"Hold {TERRITORY_WIN_FRAC*100:.0f}% of the map for {TERRITORY_HOLD_FRAMES // 60} s",
        "(Territory % is in the top bar).",
        "Destroy enemy anthills, send Queens",
        "to found new nests on the ruins, and",
        "highways between nests claim land.",
    ])
    if "win_condition" not in D:
        return tips

    # ── STAGE 5: recruit_guards (optional — skip if player already has guards) ─
    if "guard" not in seen_roles:
        add("recruit_guards", [
            "Guards protect your colony from",
            "beetles, caterpillars and enemy ants.",
            "Recruit one with G or the Guard",
            f"button ({GUARD_COST} food each).",
        ])
        if "recruit_guards" not in D:
            return tips

    # ── STAGE 6: tree_intro (optional — a forager is ready but Scout is still off) ─
    if (not advancement_toggles.get("scout", False) and "scout" not in seen_roles
            and any(a.alive and a.role == "forager" and a.food_delivered >= FORAGER_ADVANCE_FOOD
                    for a in ants)):
        add("tree_intro", [
            "A Forager is ready to advance, but",
            "Scout is switched off. Click the",
            "Scout icon so it turns green.",
        ])
        if "tree_intro" not in D:
            return tips

    # ── STAGE 7: rally_explain (optional — skip until player has guards) ──────
    if n_guards >= 1:
        add("rally_explain", [
            "Rally (above Guard), then click:",
            " map = gather guards there (30 s)",
            " enemy = hunt it until it dies",
            " enemy anthill = siege it",
            " your anthill = defend it",
            "Click the small x on a marker to",
            "cancel it.",
        ])
        if "rally_explain" not in D:
            return tips

    # ── From here on tips are reactive (threat/event based) ─────────────────
    # These can fire in any order based on what's happening in the game.

    # Beetle with no guards
    if alive_beetles >= 1 and n_guards == 0:
        tips.append(("beetle_no_guard", [
            "Warning: a Beetle is on the map",
            "and you have no Guards yet.",
            f"Recruit one now ({GUARD_COST} food)!"
        ]))

    # What comes after Scout
    if "scout" in seen_roles and not seen_roles & {"carrier", "scavenger", "leaf_cutter"}:
        tips.append(("scout_paths", [
            "Tip: Scouts can advance too, into",
            "Carriers (haul more food), Scavengers",
            "(collect dead enemies) or",
            "Leaf-Cutters (fetch leaves). Click",
            "an icon to switch that role on.",
        ]))

    # Dead ant warning (undertaker)
    if len(dead_ants) > 0 and "undertaker" not in seen_roles and "guard" in seen_roles:
        tips.append(("try_undertaker", [
            "Warning: dead ants release harmful",
            "chemicals that poison living ants!",
            "Only Undertaker-line ants are safe.",
            "Unlock Undertaker in the tree now.",
        ]))

    # Caterpillar eating food
    if alive_caterpillars >= 1 and game_stats['food'] < 20:
        tips.append(("caterpillar_eating", [
            "Warning: Caterpillars are eating",
            "your food! Guards can kill them",
            "— prioritise them over Beetles."
        ]))

    # Lizard warning
    if alive_lizards >= 1:
        tips.append(("lizard_warning", [
            "Warning: a Lizard has appeared!",
            "It eats ants, beetles and enemy ants.",
            "Rally on it (click it) to hunt it",
            "with many Guards. Poison Ants are",
            "deadly: their death burst is huge."
        ]))

    # Scavenger hint (dead enemies on field)
    if len(dead_enemies) >= 2 and "scavenger" not in seen_roles and "scout" in seen_roles:
        tips.append(("try_scavenger", [
            "Tip: there are dead enemies on",
            "the field. Unlock a Scavenger",
            "to collect them for bonus food."
        ]))

    # Plenty of food
    if game_stats['food'] > 200:
        tips.append(("plenty_food", [
            "Tip: you have plenty of food!",
            "Spend it on more ants or unlock",
            "new roles in the tree."
        ]))

    # Soldier line explanation — shown when fire ant unlocked
    if "fire_ant" in seen_roles and "soldier" not in seen_roles:
        tips.append(("soldier_line_explain", [
            "Tip: Fire Ants can advance to",
            "Soldiers, then Major Soldiers,",
            "then the mighty Super Major.",
            "Each tier is stronger but costs",
            "more food to unlock.",
        ]))

    # Poison Ant explanation
    if "guard" in seen_roles and "poison_ant" not in seen_roles:
        tips.append(("poison_ant_explain", [
            "Tip: Poison Ants attack quickly and",
            "release a big venom burst when",
            "killed, hurting every enemy nearby,",
            "even enemy anthills. Deadly against",
            "large predators!"
        ]))

    # Leaves — only after the early game tips are done
    if len(leaves) > 0 and "leaf_cutter" not in seen_roles:
        tips.append(("leaves_explain", [
            "Tip: leaves fall from above and",
            "block the paths of ants and enemies.",
            "Unlock a Leaf-Cutter ant to pick",
            "them up and move them."
        ]))

    # Leaf multi-select tip — after first leaf_cutter delivery
    if "leaf_cutter" in seen_roles and game_stats.get("leaves", 0) >= 1:
        tips.append(("leaf_multiselect", [
            "Tip: click multiple leaves in",
            "a row to queue up retrievals.",
            "Each click assigns another",
            "idle Leaf-Cutter to fetch it.",
        ]))

    # Leaf-cutter usage
    if "leaf_cutter" in seen_roles and "aphid_farmer" not in seen_roles:
        tips.append(("leaf_cutter_explain", [
            "Tip: click a leaf to send a",
            "Leaf-Cutter to fetch it. Then click",
            "the ant to place the leaf elsewhere.",
            "Turn on Bring Leaves Home to have",
            "fetched leaves carried to the nest."
        ]))

    # Aphid farm
    if ("aphid_farmer" in seen_roles and
            any(a.alive and a.role == "aphid_farmer" for a in ants) and
            not aphid_farms):
        tips.append(("aphid_farm_explain", [
            "Tip: you have an Aphid Farmer!",
            f"Place an Aphid Farm ({APHID_FARM_FOOD_COST} food +",
            f"{APHID_FARM_LEAF_COST} leaves) with the button below",
            "Forager, in clear ground away from",
            "anthills and other farms. It makes",
            "food while an Aphid Farmer tends it."
        ]))

    # Anthill health explanation — shown when enemy anthill is enabled and ants arrive
    if enemy_anthill_enabled and len(enemy_ants) > 0 and "anthill_health_intro" not in D:
        tips.append(("anthill_health_intro", [
            "Enemy ants damage your anthill!",
            "Watch the health bar above it.",
            "If it reaches zero with no other",
            "anthill, the game is over.",
        ]))

    # Enemy ant warning — shown when enemy ants first arrive
    if enemy_anthill_enabled and len(enemy_ants) > 0:
        tips.append(("enemy_ants_warning", [
            "Enemy ants are attacking!",
            "They are tough: one Guard alone",
            "loses. A Guard that fights one calls",
            "nearby Guards to swarm it, so keep",
            "your Guards together.",
        ]))

    # Enemy anthill hint — shown when the anthill exists on the map
    if enemy_anthill_enabled and enemy_anthills:
        tips.append(("enemy_anthill_hint", [
            "An enemy anthill is on the map!",
            "Destroy it to stop its enemy ants:",
            "Rally, then click it to lay siege.",
            "Guards keep joining until it falls;",
            "the SIEGE panel (top left) shows",
            "its health.",
        ]))

    # Enemy anthill rally hint — only show once
    if enemy_anthill_enabled and n_guards >= 2 and "rally_hint" not in D:
        tips.append(("rally_hint", [
            "Tip: Rally charges stack up to 3.",
            "The Rally button gets bluer the",
            "more charges are ready; each one",
            "refills in 30 s. Up to 3 rallies",
            "can be active at once.",
        ]))

    # Queen ant tip — show when a defeated anthill is available
    if enemy_anthill_enabled and defeated_anthills_available > 0:
        tips.append(("queen_available", [
            "An enemy anthill is defeated!",
            f"Click Queen ({QUEEN_COST} food), then click",
            "the defeated mound. She walks (and",
            "rides your highways) there and",
            "founds a new nest. Guard her!",
        ]))

    # Anthill conversion warning — shown when anthill health is critical
    if (len(anthills) == 1 and anthills and
            anthills[0].health < anthills[0].max_health * 0.3 and
            "anthill_critical" not in D):
        tips.append(("anthill_critical", [
            "Warning: your anthill is critical!",
            "If it falls and you have no other",
            "anthill, the game ends. Click your",
            "anthill now to rally guards to it!",
        ]))

    # Second anthill tip — shown once the player has 2+ anthills
    if len(anthills) >= 2:
        tips.append(("second_anthill", [
            "You have a second anthill!",
            "Highways now link your nests; ants",
            f"move {ROAD_SPEED_MULT:g}x faster on them and use",
            "them when it saves time.",
            "Press Tab to jump between nests.",
        ]))

    # Territory and the win condition — once there are 3+ anthills
    if len(anthills) >= 3:
        tips.append(("territory_intro", [
            "Your territory now covers the land",
            "between your nests (see the minimap).",
            f"Reach {TERRITORY_WIN_FRAC*100:.0f}% and hold it for {TERRITORY_HOLD_FRAMES // 60} s to",
            "win. Each enemy anthill inside it",
            "cuts a hole until you destroy it.",
        ]))

    # Anthill health bar tip — shown when a player anthill takes damage
    if any(ah.health < ah.max_health for ah in anthills):
        tips.append(("anthill_under_attack", [
            "Your anthill is under attack!",
            "If it reaches zero health it",
            "becomes an enemy anthill! Nearby",
            "Guards rush to help; Rally on the",
            "anthill to pull in more. If it is",
            "off screen, click the red arrow at",
            "the screen edge to jump there.",
        ]))

    # Undertaker upgrade tip — shown when bodies are piling up
    if (len(dead_ants) > 10 and "undertaker" in seen_roles and
            "gravekeeper" not in seen_roles and "undertaker_upgrade" not in D):
        tips.append(("undertaker_upgrade", [
            "Tip: dead bodies are piling up!",
            "Upgrade Undertakers to Gravekeepers",
            "or Necrophorists for faster",
            "corpse removal.",
        ]))

    # Bird warning
    if game_timer > BIRD_SPAWN_THRESHOLD and alive_lizards == 0:
        tips.append(("bird_warning", [
            "Tip: junco birds visit late in",
            "the game. They eat dead ants and",
            "dead beetles — keeping the field",
            "clean. Ants and most enemies flee",
            "from them. They leave on their own."
        ]))

    # Bird helpful reminder
    if len(dead_enemies) + alive_beetles > 10 and game_timer > BIRD_HELPFUL_THRESHOLD:
        tips.append(("bird_helpful", [
            "Tip: a bird may visit soon."
        ]))

    return tips


# ===========================================================================
# MAIN GAME LOOP (60 fps)
# Each frame: events -> difficulty scaling -> enemy spawning -> entity updates
# -> pheromone evaporation -> drawing -> UI
# ===========================================================================
if _saved_settings.get("fullscreen") is True and not is_fullscreen:
    _toggle_fullscreen()
_settings_last  = _settings_snapshot()
_settings_check = 0
PERF_DIAGNOSTICS = False   # True = print FPS and object counts to the terminal every 5 s
_perf_since_ms  = None     # start of the current measuring period
_perf_frames    = 0        # frames drawn in it


while True:
    # Frame counter — increments every iteration regardless of game state
    if not hasattr(pygame, '_frame_counter'):
        pygame._frame_counter = 0
    pygame._frame_counter += 1
    if not choosing_difficulty:
        _terrain_fresh = False     # this map is in use: the next New Game builds a new one
    # Save settings once a second if any of them changed
    _settings_check += 1
    if _settings_check >= 60:
        _settings_check = 0
        _snap_now = _settings_snapshot()
        if _snap_now != _settings_last:
            _save_settings(_snap_now); _settings_last = _snap_now
    # ── Role presence cache — computed ONCE per frame ──────────────────
    # All per-frame any()/sum() scans over ants replaced with these flags.
    _alive_ants       = [a for a in ants if a.alive]
    _FORAGER_ROLES_F      = frozenset(("forager","scout","carrier","porter","hauler","harvester","scavenger"))
    _GUARD_ROLES_F    = frozenset(("guard","fire_ant","soldier","major_soldier","super_major","poison_ant"))
    _UNDERTAKER_ROLES_F   = frozenset(("undertaker","gravekeeper","necrophorist"))
    _role_counts = {}
    _frame_forage_active = False
    for _ra in _alive_ants:
        _role_counts[_ra.role] = _role_counts.get(_ra.role, 0) + 1
        if _ra._forage_target is not None: _frame_forage_active = True
    _frame_has_forager    = any(r in _FORAGER_ROLES_F for r in _role_counts)
    _frame_n_guards       = sum(n for r, n in _role_counts.items() if r in _GUARD_ROLES_F)
    _frame_has_guard      = _frame_n_guards > 0
    _frame_has_lc     = "leaf_cutter" in _role_counts or "aphid_farmer" in _role_counts
    _frame_has_af     = "aphid_farmer" in _role_counts
    # ────────────────────────────────────────────────────────────────────
    for event in pygame.event.get():
        if event.type == pygame.QUIT: _save_settings(_settings_snapshot()); pygame.quit(); exit()
        if event.type in (pygame.VIDEORESIZE, getattr(pygame, "WINDOWSIZECHANGED", -1)):
            _sync_fullscreen_flag()
        # Full screen: Cmd+Ctrl+F (Mac standard), F11, or Option/Alt+Enter; Esc leaves it
        if event.type == pygame.KEYDOWN:
            _fmods = pygame.key.get_mods()
            if (event.key == pygame.K_F11 or
                    (event.key == pygame.K_f and (_fmods & pygame.KMOD_META) and (_fmods & pygame.KMOD_CTRL)) or
                    (event.key in (pygame.K_RETURN, pygame.K_KP_ENTER) and (_fmods & pygame.KMOD_ALT))):
                _toggle_fullscreen()
                continue
            if (event.key == pygame.K_ESCAPE and not choosing_difficulty and not dev_mode_screen
                    and not show_about and not colony_naming_mode and not game_over
                    and _cancel_orders(include_rallies=False)):
                continue   # Esc cancels a placement mode only (rallies are cancelled with their x badge)
            if (event.key == pygame.K_ESCAPE and is_fullscreen and not show_about
                    and not dev_mode_screen and not colony_naming_mode):
                _toggle_fullscreen()
                continue
        # Music toggle: M key only. (Earlier versions also matched raw scancodes
        # 228/229, which are actually Right Ctrl / Right Shift in SDL2.)
        _is_music_key = (event.type == pygame.KEYDOWN and event.key == pygame.K_m)
        if _is_music_key and event.type == pygame.KEYDOWN:
            # Don't toggle music via K_m if the player is typing a colony name
            if event.key == pygame.K_m and colony_naming_mode:
                pass  # let naming mode handle the keystroke instead
            else:
                music_enabled = not music_enabled
                try:
                    if music_enabled:
                        pygame.mixer.music.unpause()          # pick up where it paused...
                        if not pygame.mixer.music.get_busy():  # ...or start the current track
                            _current_track = None
                            _load_track(_music_queue[_music_q_idx] if _music_queue else TRACK_BASE)
                    else:
                        pygame.mixer.music.pause()
                except Exception: pass
        # Colony naming mode — intercept all typing
        if event.type == pygame.KEYDOWN and colony_naming_mode and _naming_anthill is not None:
            _nk = id(_naming_anthill)
            if event.key in (pygame.K_RETURN, pygame.K_KP_ENTER, pygame.K_ESCAPE):
                colony_naming_mode = False; _naming_anthill = None
            elif event.key == pygame.K_BACKSPACE:
                colony_names[_nk] = colony_names.get(_nk, "")[:-1]
            elif event.unicode and event.unicode.isprintable() and len(colony_names.get(_nk,"")) < 24:
                colony_names[_nk] = colony_names.get(_nk, "") + event.unicode
        if event.type == pygame.MOUSEWHEEL and show_about:
            about_scroll = max(0, about_scroll - event.y * 20)
        if event.type == pygame.KEYDOWN and show_about:
            if event.key in (pygame.K_ESCAPE, pygame.K_RETURN):
                show_about = False
        if (event.type == pygame.KEYDOWN and not game_over and not choosing_difficulty and not dev_mode_screen
                and not (pygame.key.get_mods() & (pygame.KMOD_META | pygame.KMOD_CTRL))):
            if colony_naming_mode:
                pass   # typing a colony name: f and g are letters, not hotkeys
            elif event.key == pygame.K_f and game_stats['food'] >= FORAGER_COST and len(anthills) > 0 and not game_paused:
                sp = random.choice(anthills).pos
                _n = 10 if game_stats['food']>=1000 else (5 if game_stats['food']>=500 else (2 if game_stats['food']>=100 else 1))
                for _ in range(_n):
                    if game_stats['food'] >= FORAGER_COST:
                        game_stats['food'] -= FORAGER_COST
                        ants.append(Ant(sp.x, sp.y, "forager"))
                seen_roles.add("forager"); play_sound(sfx_create)
            elif event.key == pygame.K_g and game_stats['food'] >= GUARD_COST and len(anthills) > 0 and not game_paused:
                sp = random.choice(anthills).pos
                _n = 10 if game_stats['food']>=1000 else (5 if game_stats['food']>=500 else (2 if game_stats['food']>=100 else 1))
                for _ in range(_n):
                    if game_stats['food'] >= GUARD_COST:
                        game_stats['food'] -= GUARD_COST
                        ants.append(Ant(sp.x, sp.y, "guard"))
                seen_roles.add("guard"); play_sound(sfx_create)
        # Tab: jump the camera to the next of the player's anthills
        if (event.type == pygame.KEYDOWN and event.key == pygame.K_TAB and anthills
                and not choosing_difficulty and not dev_mode_screen and not colony_naming_mode):
            _tab_hill_idx = (_tab_hill_idx + 1) % len(anthills)
            _th = anthills[_tab_hill_idx]
            cam_x = max(0.0, min(MAP_W - SCREEN_WIDTH, _th.pos.x - SCREEN_WIDTH / 2))
            cam_y = max(0.0, min(MAP_H - PLAY_H, _th.pos.y - PLAY_H / 2))
        # P: pause / resume
        if event.type == pygame.KEYDOWN and event.key == pygame.K_p and not colony_naming_mode and not game_over and not choosing_difficulty and not dev_mode_screen and not _victory_prompt:
            game_paused = not game_paused

        # --- Dev mode in-game command input ---
        # While playing a dev session, type a command and press Enter to execute.
        # Commands: "hill" (place an enemy anthill), "queen" (free queen), "all" (spawn 5 of
        # every role), "road" (toggle highways), "horde" (toggle enemy ant cap).
        if dev_mode_active and not colony_naming_mode and event.type == pygame.KEYDOWN:
            if event.key in (pygame.K_RETURN, pygame.K_KP_ENTER):
                _cmd = _dev_cmd_buf.strip().lower()
                _dev_cmd_buf = ""
                if _cmd == "hill" and not game_paused:
                    _dev_place_hill = True  # next map click places an enemy anthill
                elif _cmd == "road":
                    ROADS_ENABLED = not ROADS_ENABLED  # toggle anthill highways
                    _dev_cmd_msg = f"Highways toggled {'ON' if ROADS_ENABLED else 'OFF'}"
                    _dev_cmd_msg_until = pygame.time.get_ticks() + 3000
                elif _cmd == "horde":
                    enemy_ant_cap_enabled = not enemy_ant_cap_enabled  # toggle enemy ant cap
                    _dev_cmd_msg = f"Enemy ant cap toggled {'ON' if enemy_ant_cap_enabled else 'OFF'}"
                    _dev_cmd_msg_until = pygame.time.get_ticks() + 3000
                elif _cmd == "queen" and anthills and not game_paused:
                    # Dev version of the Queen button: free, and any enemy anthill
                    # (defeated or not) can be picked. Typing "queen" again cancels.
                    if not enemy_anthills:
                        _dev_queen_mode = False
                        _dev_cmd_msg = "No enemy anthills to send a queen to"
                        _dev_cmd_msg_until = pygame.time.get_ticks() + 3000
                    else:
                        _dev_queen_mode = not _dev_queen_mode
                        if _dev_queen_mode:
                            _dev_place_hill = False
                            build_mode = False; build_mode_rally = False
                            build_mode_forage = False; build_mode_queen = False
                            build_mode_aphid_farm = False
                elif _cmd == "all" and anthills and not game_paused:
                    _ALL_ROLES = [
                        "forager","scout","carrier","porter","hauler",
                        "leaf_cutter","aphid_farmer","scavenger","harvester",
                        "guard","fire_ant","soldier","major_soldier","super_major",
                        "undertaker","gravekeeper","necrophorist","poison_ant",
                    ]
                    for _role in _ALL_ROLES:
                        sp = random.choice(anthills).pos
                        for _ in range(5):
                            ants.append(Ant(sp.x, sp.y, _role))
                        seen_roles.add(_role)
                        advancement_toggles[_role] = True
                    play_sound(sfx_queen)
            elif event.key == pygame.K_BACKSPACE:
                _dev_cmd_buf = _dev_cmd_buf[:-1]
            elif event.unicode and event.unicode.isalpha() and len(_dev_cmd_buf) < 12:
                _dev_cmd_buf += event.unicode

        # --- Developer screen keyboard input ---
        if dev_mode_screen and event.type == pygame.KEYDOWN:
            _DEV_DIFF_OPTIONS = [("Beginner", 0.8), ("Normal", 1.0), ("Hard", 1.8), ("Extreme", 2.7)]
            if event.key == pygame.K_TAB:
                dev_active_field = (dev_active_field + 1) % 4
            elif event.key in (pygame.K_RETURN, pygame.K_KP_ENTER):
                try:
                    _food_val   = max(5, int(dev_fields[0]) if dev_fields[0] else 5)
                    _threat_val = max(0, int(dev_fields[1]) if dev_fields[1] else 0)
                    _diff_idx   = max(0, min(3, int(dev_fields[2]) - 1 if dev_fields[2] else 0))
                    _, _speed   = _DEV_DIFF_OPTIONS[_diff_idx]
                    _leaves_val = max(0, int(dev_fields[3]) if dev_fields[3] else 0)
                    game_stats['food'] = _food_val
                    game_stats['leaves'] = _leaves_val
                    game_timer         = _threat_val * 3960
                    difficulty_speed   = _speed
                    grace_timer        = 60 * 20  # 20-second grace period in dev mode
                    if _speed == 0.8: grace_timer = BEGINNER_GRACE_FRAMES  # beginner grace period
                    # All modes: side branches off by default
                    for _sb in ("scavenger","harvester","undertaker","gravekeeper","necrophorist","poison_ant","leaf_cutter","aphid_farmer"):
                        advancement_toggles[_sb] = False
                    if _speed == 0.8: advancement_toggles["scout"] = False  # beginner: scout off

                    dev_mode_screen    = False
                    choosing_difficulty = False
                    dev_mode_active    = True
                except ValueError:
                    pass
            elif event.key == pygame.K_ESCAPE:
                dev_mode_screen = False
            elif event.key == pygame.K_BACKSPACE:
                dev_fields[dev_active_field] = dev_fields[dev_active_field][:-1]
            elif event.unicode in '0123456789' and dev_active_field in (0, 1, 3):
                if len(dev_fields[dev_active_field]) < 8:
                    dev_fields[dev_active_field] += event.unicode
            elif event.unicode in '1234' and dev_active_field == 2:
                dev_fields[2] = event.unicode

        # --- "dev" typed on difficulty screen triggers developer mode ---
        if choosing_difficulty and event.type == pygame.KEYDOWN:
            if event.unicode and event.unicode.isalpha():
                dev_type_buffer = (dev_type_buffer + event.unicode.lower())[-3:]
                if dev_type_buffer == "dev":
                    dev_type_buffer  = ""
                    dev_fields       = ["50000", "5", "2", "1000"]
                    dev_active_field = 0
                    dev_mode_screen  = True

        # Right-click on the map: cancel a placement mode or the active rally/siege
        if (event.type == pygame.MOUSEBUTTONDOWN and event.button == 3 and not choosing_difficulty
                and not dev_mode_screen and not game_over and not toolbar_rect.collidepoint(event.pos)):
            _cancel_orders()
            continue
        dragging = (event.type == pygame.MOUSEMOTION and pygame.mouse.get_pressed()[0])
        clicking = (event.type == pygame.MOUSEBUTTONDOWN and event.button == 1)

        if clicking or dragging:
            mp = event.pos
            # world_mp: screen coordinates converted to map/world coordinates
            world_mp = (mp[0] + int(cam_x), mp[1] + int(cam_y))

            # --- Minimap drag: click or drag on minimap moves the camera ---
            # Skip on overlay screens so it cannot consume their clicks
            _MM_W_e, _MM_H_e = 140, 74
            _MM_X_e = SCREEN_WIDTH - _MM_W_e - 8
            _MM_Y_e = 8
            _mm_rect = pygame.Rect(_MM_X_e, _MM_Y_e, _MM_W_e, _MM_H_e)
            if not choosing_difficulty and not dev_mode_screen:
                if clicking and _mm_rect.collidepoint(mp):
                    _mm_dragging = True
                if not pygame.mouse.get_pressed()[0]:
                    _mm_dragging = False
            if _mm_dragging and _mm_rect.collidepoint(mp) and not choosing_difficulty and not dev_mode_screen:
                _mm_rel_x = mp[0] - _MM_X_e
                _mm_rel_y = mp[1] - _MM_Y_e
                cam_x = (_mm_rel_x / _MM_W_e) * MAP_W - SCREEN_WIDTH / 2
                cam_y = (_mm_rel_y / _MM_H_e) * MAP_H - PLAY_H / 2
                cam_x = max(0.0, min(MAP_W - SCREEN_WIDTH, cam_x))
                cam_y = max(0.0, min(MAP_H - PLAY_H, cam_y))
                continue  # don't process as a game click
            # Off-screen attack arrows and the siege panel jump the camera
            if clicking and _victory_prompt:
                if _victory_btns is not None and _victory_btns[0].collidepoint(mp):
                    _victory_prompt = False; game_paused = False
                    game_won = True; game_over = True        # accept: record the win...
                    play_sound(sfx_queen)
                    _summary = _build_summary()
                    reset_game()                             # ...and return to the start screen
                    continue
                elif _victory_btns is not None and _victory_btns[1].collidepoint(mp):
                    _victory_prompt = False; game_paused = False
                    _victory_declined = True                 # keep playing; no further prompts
                    _push_event("Victory declined - the colony fights on!", (200, 220, 255))
                continue   # the prompt swallows every other click
            if clicking and _lowfps_btns is not None and not choosing_difficulty:
                if _lowfps_btns[0].collidepoint(mp):
                    fast_graphics = True; _lowfps_btns = None; _lowfps_frames = 0; _lowfps_showing = False
                    _push_event("Switched to Fast Graphics", (180, 220, 255))
                    continue
                if _lowfps_btns[1].collidepoint(mp):
                    _lowfps_btns = None; _lowfps_frames = 0; _lowfps_showing = False   # closes it; may return once more this game
                    continue
            # Clicking a rally marker on the map cancels that rally
            if (clicking and _rally_click_spots and not build_mode_rally and not build_mode_forage
                    and not build_mode_queen and not toolbar_rect.collidepoint(mp)):
                _hit_r = next((r for (cx_, cy_, rad_, r) in _rally_click_spots
                               if (mp[0] - cx_) ** 2 + (mp[1] - cy_) ** 2 <= rad_ * rad_), None)
                if _hit_r == "forage":
                    _cancel_forage()
                    continue
                if _hit_r is not None:
                    _end_rally(_hit_r, f"{_rally_name(_hit_r)} called off")
                    continue
            if clicking and not choosing_difficulty and not dev_mode_screen:
                _jump = None
                for _ar_rect, _ar_hill in _alert_arrow_rects:
                    if _ar_rect.collidepoint(mp): _jump = _ar_hill.pos; break
                if _jump is None and _attack_banner is not None and _attack_banner[0].collidepoint(mp):
                    _jump = _attack_banner[1].pos
                if _jump is None:
                    for _spr, _spr_r in _siege_panel_rects:
                        if _spr.collidepoint(mp) and _spr_r in rallies:
                            _jump = _spr_r.target.pos; break
                if _jump is not None:
                    cam_x = max(0.0, min(MAP_W - SCREEN_WIDTH, _jump.x - SCREEN_WIDTH / 2))
                    cam_y = max(0.0, min(MAP_H - PLAY_H, _jump.y - PLAY_H / 2))
                    continue

            # Settings buttons always available on every screen
            if clicking:
                if sfx_btn.collidepoint(mp):
                    sound_enabled = not sound_enabled
                elif gfx_btn.collidepoint(mp):
                    fast_graphics = not fast_graphics
                elif edge_scroll_btn.collidepoint(mp):
                    edge_scroll_enabled = not edge_scroll_enabled
                elif music_btn.collidepoint(mp):
                    music_enabled = not music_enabled
                    try:
                        if music_enabled:
                            pygame.mixer.music.unpause()
                            if not pygame.mixer.music.get_busy():
                                _current_track = None
                                _load_track(_music_queue[_music_q_idx] if _music_queue else TRACK_BASE)
                        else: pygame.mixer.music.pause()
                    except Exception: pass

            # --- Developer sub-screen clicks ---
            if dev_mode_screen and clicking:
                _field_rects = _DEV_FIELD_RECTS
                for fi, fr in enumerate(_field_rects):
                    if fr.collidepoint(mp):
                        dev_active_field = fi
                _launch_rect = pygame.Rect(SCREEN_WIDTH//2 - 130, 570, 260, 50)
                if _launch_rect.collidepoint(mp):
                    try:
                        _DEV_DIFF_OPTIONS = [("Beginner", 0.8), ("Normal", 1.0), ("Hard", 1.8), ("Extreme", 2.7)]
                        _food_val   = max(5, int(dev_fields[0]) if dev_fields[0] else 5)
                        _threat_val = max(0, int(dev_fields[1]) if dev_fields[1] else 0)
                        _diff_idx   = max(0, min(3, int(dev_fields[2]) - 1 if dev_fields[2] else 0))
                        _, _speed   = _DEV_DIFF_OPTIONS[_diff_idx]
                        _leaves_val = max(0, int(dev_fields[3]) if dev_fields[3] else 0)
                        game_stats['food'] = _food_val
                        game_stats['leaves'] = _leaves_val
                        game_timer         = _threat_val * 3960
                        difficulty_speed   = _speed
                        grace_timer        = 60 * 20  # 20-second grace period in dev mode
                        if _speed == 0.8: grace_timer = BEGINNER_GRACE_FRAMES  # beginner grace period
                        # All modes: side branches off by default
                        for _sb in ("scavenger","harvester","undertaker","gravekeeper","necrophorist","poison_ant","leaf_cutter","aphid_farmer"):
                            advancement_toggles[_sb] = False
                        if _speed == 0.8: advancement_toggles["scout"] = False  # beginner: scout off
                        dev_mode_screen    = False
                        choosing_difficulty = False
                        dev_mode_active    = True
                    except ValueError:
                        pass
                _back_rect = pygame.Rect(SCREEN_WIDTH//2 - 130, 630, 120, 40)
                if _back_rect.collidepoint(mp):
                    dev_mode_screen = False
                # Enemy anthill toggle
                _eah_rect_dev = pygame.Rect(SCREEN_WIDTH//2 + 140, 570, 220, 50)
                if _eah_rect_dev.collidepoint(mp):
                    enemy_anthill_enabled = not enemy_anthill_enabled
                continue

            # --- Difficulty selection screen ---
            if choosing_difficulty and clicking:
                cx_d = SCREEN_WIDTH // 2
                btn_w, btn_h = 260, 60
                options = [
                    ("Beginner",  0.8,  (60, 160, 60)),
                    ("Normal",    1.0,  (60, 120, 200)),
                    ("Hard",      1.8,  (210, 130, 20)),
                    ("Extreme",    2.7,  (200, 40, 40)),
                ]
                for i, (label, speed, _) in enumerate(options):
                    btn_rect = pygame.Rect(cx_d - btn_w//2, 280 + i * 90, btn_w, btn_h)
                    if btn_rect.collidepoint(mp):
                        difficulty_speed    = speed
                        choosing_difficulty = False
                        if speed == 0.8:
                            game_stats['food'] = 30  # beginner bonus starting food
                        # Beginner: 3 min grace; Hard/Extreme: 25% shorter grace
                        if speed == 0.8:
                            grace_timer = BEGINNER_GRACE_FRAMES  # beginner grace period
                        elif speed >= 1.8:
                            grace_timer = int(grace_timer * 0.75)
                        # All modes: side branches off by default
                        for _sb in ("scavenger","harvester","undertaker","gravekeeper","necrophorist","poison_ant","leaf_cutter","aphid_farmer"):
                            advancement_toggles[_sb] = False
                        if speed == 0.8: advancement_toggles["scout"] = False  # beginner: scout off


                # Full screen button (left of About)
                if pygame.Rect(SCREEN_WIDTH - 250, PLAY_H - 50, 120, 34).collidepoint(mp) and not show_about:
                    _toggle_fullscreen()
                    continue
                # About button
                _about_btn = pygame.Rect(SCREEN_WIDTH - 120, PLAY_H - 50, 100, 34)
                if _about_btn.collidepoint(mp):
                    show_about = not show_about
                    about_scroll = 0
                elif show_about:
                    # Click outside the overlay panel closes it
                    _ov_w_c, _ov_h_c = 860, 620
                    _ov_panel = pygame.Rect(SCREEN_WIDTH // 2 - _ov_w_c // 2,
                                            PLAY_H // 2 - _ov_h_c // 2, _ov_w_c, _ov_h_c)
                    if not _ov_panel.collidepoint(mp):
                        show_about = False
                # Enemy anthill toggle (hidden; see SHOW_HOME_ENEMY_ANTHILL_TOGGLE)
                _eah_rect = pygame.Rect(cx_d - 160, 660, 320, 40)
                if SHOW_HOME_ENEMY_ANTHILL_TOGGLE and _eah_rect.collidepoint(mp):
                    enemy_anthill_enabled = not enemy_anthill_enabled
                continue   # skip all other input while on difficulty screen
            if scent_slider.inflate(0,20).collidepoint(mp) and not choosing_difficulty and not dev_mode_screen: pheromone_influence = max(0.0,min(1.0,(mp[0]-scent_slider.left)/scent_slider.width))*SCENT_MAX
            elif deposit_slider.inflate(0,20).collidepoint(mp) and not choosing_difficulty and not dev_mode_screen: deposit_strength = max(0.0,min(1.0,(mp[0]-deposit_slider.left)/deposit_slider.width))*DEPOSIT_MAX
            elif evap_slider.inflate(0,20).collidepoint(mp) and not choosing_difficulty and not dev_mode_screen: evap_rate = _evap_from_slider((mp[0]-evap_slider.left)/evap_slider.width)


            # Confirmation modal click handling — intercepts all other game clicks
            if clicking and _confirm_reset:
                _mo_w, _mo_h = 400, 160
                _mo_x = SCREEN_WIDTH//2 - _mo_w//2
                _mo_y = PLAY_H//2 - _mo_h//2
                _yes_rect = pygame.Rect(_mo_x + 40,  _mo_y + 95, 140, 40)
                _no_rect  = pygame.Rect(_mo_x + 220, _mo_y + 95, 140, 40)
                if _yes_rect.collidepoint(mp):
                    _confirm_reset = False; reset_game()
                elif _no_rect.collidepoint(mp) or not pygame.Rect(_mo_x, _mo_y, _mo_w, _mo_h).collidepoint(mp):
                    _confirm_reset = False  # cancel
                continue   # the modal swallows every click

            if clicking and not choosing_difficulty and not dev_mode_screen:
                # A click that places something, or gives a leaf order, must not also
                # pick up leaves or open the naming of an anthill under the cursor
                _map_click_used = (build_mode or build_mode_rally or build_mode_forage or build_mode_queen
                                   or build_mode_aphid_farm or _dev_place_hill or _dev_queen_mode)
                _was_naming = _naming_anthill if colony_naming_mode else None
                colony_naming_mode = False; _naming_anthill = None    # any click ends naming
                # A plain click on an anthill that is under attack defends it at once
                # (same as Rally, then clicking it)
                _defend_click = None
                if (not _map_click_used and selected_leaf_cutter is None and not game_paused and not game_over
                        and not toolbar_rect.collidepoint(mp)):
                    _defend_click = min((h for h in anthills if h.under_attack_timer > 0
                                         and math.hypot(world_mp[0]-h.pos.x, world_mp[1]-h.pos.y) < ATTACKED_CLICK_RADIUS),
                                        key=lambda h: math.hypot(world_mp[0]-h.pos.x, world_mp[1]-h.pos.y), default=None)
                if _defend_click is not None:
                    _map_click_used = True
                    if any(_r.kind == "defend" and _r.target is _defend_click for _r in rallies):
                        _push_event("Guards are already rallied to defend this anthill", (140, 220, 255))
                        _defend_click = None
                    elif not any(a.alive and a._is_combat for a in ants):
                        _push_event("No guards to defend with - recruit some", (255, 170, 120))
                        _defend_click = None
                    elif rally_charges <= 0 or len(rallies) >= MAX_RALLIES:
                        _push_event(f"Rally is ready in {math.ceil(rally_cooldown / 60)} s" if rally_charges <= 0
                                    else f"Already {MAX_RALLIES} rallies - click an x to call one off", (255, 170, 120))
                        _defend_click = None
                for role, rect in tech_tree_rects.items():
                    if rect.collidepoint(mp):
                        if dev_mode_active and role in ("forager", "guard") and anthills:
                            # Single-click on base units spawns one in dev mode
                            sp = random.choice(anthills).pos
                            ants.append(Ant(sp.x, sp.y, role))
                            seen_roles.add(role)
                            play_sound(sfx_create)
                            break
                        elif role in advancement_toggles:
                            now_ms = pygame.time.get_ticks()
                            if dev_mode_active and (now_ms - _dev_last_click.get(role, 0)) < 400:
                                # Double-click in dev mode: spawn this unit at the anthill
                                if anthills:
                                    sp = random.choice(anthills).pos
                                    ants.append(Ant(sp.x, sp.y, role))
                                    seen_roles.add(role)
                                    play_sound(sfx_create)
                                _dev_last_click[role] = 0
                            else:
                                advancement_toggles[role] = not advancement_toggles[role]
                                _dev_last_click[role] = now_ms
                            break  # only process one tree node per click
                if pause_btn.collidepoint(mp):
                    if not game_over: game_paused = not game_paused
                elif preset_1_btn.collidepoint(mp): pheromone_influence,deposit_strength,evap_rate = PHEROMONE_DEFAULTS
                elif reset_btn.collidepoint(mp):
                    if not game_over and difficulty_mult > 4.0:
                        _confirm_reset = True  # show confirmation modal
                    else:
                        reset_game()
                elif game_over and PLAY_AGAIN_RECT.collidepoint(mp): reset_game()
                elif hill_btn.collidepoint(mp) and game_stats['food']>=5 and len(anthills)==0 and not game_paused:
                    build_mode = not build_mode
                    if build_mode: build_mode_rally = build_mode_forage = build_mode_queen = build_mode_aphid_farm = False
                elif dev_mode_active and toolbar_rect.collidepoint(mp) and dev_lizard_btn.collidepoint(mp) and not game_paused and not game_over:
                    lizards.append(Lizard(max(1.0, difficulty_mult)))
                    alive_lizards += 1
                    play_sound(sfx_lizard)
                elif dev_mode_active and toolbar_rect.collidepoint(mp) and dev_bird_btn.collidepoint(mp) and not game_paused and not game_over:
                    birds.append(Bird())
                    play_sound(sfx_bird)
                    if music_enabled: _start_bird_music()
                elif auto_leaf_btn.collidepoint(mp) and not game_paused and not game_over:
                    auto_leaf_retrieval = not auto_leaf_retrieval
                elif (aphid_farm_btn.collidepoint(mp) and not game_paused and not game_over
                      and _frame_has_af
                      and game_stats['food'] >= APHID_FARM_FOOD_COST
                      and game_stats.get('leaves', 0) >= APHID_FARM_LEAF_COST):
                    build_mode_aphid_farm = not build_mode_aphid_farm
                    if build_mode_aphid_farm: build_mode_rally = build_mode_forage = build_mode_queen = False
                elif (forager_btn.collidepoint(mp) and (pygame.key.get_mods() & pygame.KMOD_SHIFT)
                      and not game_over and not game_paused and len(anthills)>0):
                    auto_buy_forager = not auto_buy_forager  # shift+click toggles continuous buying
                    play_sound(sfx_create)
                elif (guard_btn.collidepoint(mp) and (pygame.key.get_mods() & pygame.KMOD_SHIFT)
                      and not game_over and not game_paused and len(anthills)>0):
                    auto_buy_guard = not auto_buy_guard
                    play_sound(sfx_create)
                elif forager_btn.collidepoint(mp) and game_stats['food']>=FORAGER_COST and not game_over and not game_paused and len(anthills)>0:
                    sp = random.choice(anthills).pos
                    _n = 10 if game_stats['food']>=1000 else (5 if game_stats['food']>=500 else (2 if game_stats['food']>=100 else 1))
                    _spawned = 0
                    for _ in range(_n):
                        if game_stats['food'] >= FORAGER_COST:
                            game_stats['food'] -= FORAGER_COST
                            ants.append(Ant(sp.x, sp.y, "forager"))
                            _spawned += 1
                    if _spawned:
                        seen_roles.add("forager")
                        play_sound(sfx_create)
                elif (rally_btn.collidepoint(mp) and not game_over and not game_paused and rally_charges > 0
                      and len(rallies) < MAX_RALLIES):
                    build_mode_rally = not build_mode_rally  # toggle; re-click deselects
                    if build_mode_rally: build_mode = build_mode_forage = build_mode_queen = build_mode_aphid_farm = False
                elif rally_btn.collidepoint(mp) and not game_over and not game_paused:
                    _push_event(f"Rally is ready in {math.ceil(rally_cooldown / 60)} s" if rally_charges <= 0
                                else f"Already {MAX_RALLIES} rallies - click an x to call one off", (255, 170, 120))
                elif forage_btn.collidepoint(mp) and not game_over and not game_paused and forage_cooldown == 0:
                    _has_foragers_btn = _frame_has_forager
                    if _has_foragers_btn:
                        build_mode_forage = not build_mode_forage
                        if build_mode_forage: build_mode = build_mode_rally = build_mode_queen = build_mode_aphid_farm = False
                elif guard_btn.collidepoint(mp) and game_stats['food']>=GUARD_COST and not game_over and not game_paused and len(anthills)>0:
                    sp = random.choice(anthills).pos
                    _n = 10 if game_stats['food']>=1000 else (5 if game_stats['food']>=500 else (2 if game_stats['food']>=100 else 1))
                    _spawned = 0
                    for _ in range(_n):
                        if game_stats['food'] >= GUARD_COST:
                            game_stats['food'] -= GUARD_COST
                            ants.append(Ant(sp.x, sp.y, "guard"))
                            _spawned += 1
                    if _spawned:
                        seen_roles.add("guard")
                        play_sound(sfx_create)
                # --- Leaf-cutter ant click commands (skipped while placing something) ---
                if not game_over and not game_paused and not toolbar_rect.collidepoint(mp) and not _map_click_used:
                    # Use world coordinates for game-area clicks
                    wmp = world_mp

                    if selected_leaf_cutter is not None and selected_leaf_cutter.alive:
                        # An ant carrying a leaf is selected — determine what to do with the click.
                        # Click on an anthill → deliver. Click anywhere else → place leaf there.
                        _clicked_ah = next(
                            (ah for ah in anthills
                             if math.hypot(wmp[0]-ah.pos.x, wmp[1]-ah.pos.y) < 40),
                            None
                        )
                        if _clicked_ah is not None:
                            # Player clicked an anthill — deliver there
                            selected_leaf_cutter._lc_deliver_target = (_clicked_ah.pos.x, _clicked_ah.pos.y)
                            selected_leaf_cutter.state = "lc_delivering"
                        else:
                            # Player clicked a map spot — place the leaf there
                            # Don't allow placing leaves within 200px of any anthill
                            _ptx, _pty = float(wmp[0]), float(wmp[1])
                            _too_close_ah = any(
                                math.hypot(_ptx - _ah.pos.x, _pty - _ah.pos.y) < 200
                                for _ah in anthills
                            )
                            if not _too_close_ah:
                                selected_leaf_cutter._lc_place_target = (_ptx, _pty)
                                selected_leaf_cutter.state = "lc_placing"
                            # else: too close to anthill — silently cancel
                        selected_leaf_cutter = None
                        _map_click_used = True

                    else:
                        # Check if player clicked a carrying ant to select it
                        _clicked_ant = None
                        for a in ants:
                            if a.alive and a.role in ("leaf_cutter","aphid_farmer") and a._carried_leaf is not None:
                                if math.hypot(wmp[0]-a.pos.x, wmp[1]-a.pos.y) < 28:
                                    _clicked_ant = a
                                    break
                        if _clicked_ant is not None:
                            selected_leaf_cutter = _clicked_ant
                            _map_click_used = True
                        else:
                            # Check if player clicked a leaf on the ground
                            _clicked_leaf = None
                            for lf in leaves:
                                if not lf.falling and math.hypot(wmp[0]-lf.x, wmp[1]-lf.y) < LEAF_RADIUS + 10:
                                    _clicked_leaf = lf
                                    break
                            if _clicked_leaf is not None:
                                if selected_leaf == _clicked_leaf:
                                    # Second click on same leaf — deselect
                                    selected_leaf = None
                                else:
                                    selected_leaf = _clicked_leaf
                                    # Find nearest available leaf-cutter (not already carrying or fetching)
                                    _best_lc, _best_d = None, 999999
                                    for a in ants:
                                        if a.alive and a.role in ("leaf_cutter","aphid_farmer") and a._carried_leaf is None and a.state != "lc_fetching":
                                            d = math.hypot(a.pos.x - _clicked_leaf.x, a.pos.y - _clicked_leaf.y)
                                            if d < _best_d:
                                                _best_d, _best_lc = d, a
                                    if _best_lc is not None:
                                        _best_lc._lc_target_leaf = _clicked_leaf
                                        _best_lc.state = "lc_fetching"
                                    # Always stay in selection mode — player can keep clicking leaves
                                    # regardless of whether an ant was available
                                    selected_leaf = _clicked_leaf
                            else:
                                # Click on empty ground — deselect everything
                                selected_leaf = None

                # Aphid farm placement
                if not toolbar_rect.collidepoint(mp) and build_mode_aphid_farm and not game_paused:
                    _ok = _aphid_spot_ok(world_mp[0], world_mp[1])
                    _can_afford = (game_stats['food'] >= APHID_FARM_FOOD_COST and
                                   game_stats.get('leaves', 0) >= APHID_FARM_LEAF_COST)
                    if _ok and _can_afford:
                        af = AphidFarm(world_mp[0], world_mp[1])
                        af.push_away_entities(ants)
                        af.push_away_entities(beetles)
                        af.push_away_entities(caterpillars)
                        af.push_away_entities(dead_ants)
                        af.push_away_entities(dead_enemies)
                        af.push_away_entities(leaves)
                        aphid_farms.append(af)
                        play_sound(sfx_aphid_farm)
                        game_stats['food'] -= APHID_FARM_FOOD_COST
                        game_stats['leaves'] = game_stats.get('leaves', 0) - APHID_FARM_LEAF_COST
                        build_mode_aphid_farm = False
                        play_sound(sfx_create)
                    else:
                        # Failed placement — exit mode so player knows to try elsewhere
                        build_mode_aphid_farm = False

                # Dismiss beginner tips on click — iterate all visible stacked tips
                _NON_CLICK_DISMISS = {"place_hill"}
                if difficulty_speed == 0.8 and not game_over:
                    _active_tips = _get_active_tips(
                            anthills, ants, dead_enemies,
                            seen_roles, alive_beetles, alive_caterpillars,
                            alive_lizards, game_timer, game_stats)
                    _ms2 = pygame.time.get_ticks() - _last_tip_dismissed_at
                    # Only check the single visible tip (matches draw logic)
                    _pad2 = 8; _line_h2 = 17
                    for _tid, _tl in _active_tips:
                        if _tid not in beginner_tips_dismissed:
                            if _tid in {"place_hill", "forager_intro"} or _ms2 >= _TIP_AFTER_DISMISS_MS:
                                if _tid not in _NON_CLICK_DISMISS:
                                    _th = _pad2*2 + len(_tl)*_line_h2 + 14
                                    _trect = pygame.Rect(15, PLAY_H - 15 - _th, 340, _th)
                                    if _trect.collidepoint(mp):
                                        beginner_tips_dismissed.add(_tid)
                                        _last_tip_dismissed_at = pygame.time.get_ticks()
                            break  # only ever check the first undismissed tip

                # Dev: free queen to a clicked enemy anthill
                if _dev_queen_mode and dev_mode_active and not toolbar_rect.collidepoint(mp) and not game_paused and anthills:
                    _dq_opts = [eh for eh in enemy_anthills
                                if math.hypot(world_mp[0]-eh.pos.x, world_mp[1]-eh.pos.y) < QUEEN_TARGET_CLICK_R]
                    if _dq_opts:
                        _dq_eh = min(_dq_opts, key=lambda eh: math.hypot(world_mp[0]-eh.pos.x, world_mp[1]-eh.pos.y))
                        _dq_start = min(anthills, key=lambda ah: ah.pos.distance_to(_dq_eh.pos)).pos
                        queen_ants.append(QueenAnt(_dq_start, _dq_eh))
                        play_sound(sfx_queen)
                        _dev_queen_mode = False
                        _dev_cmd_msg = "Queen sent" + ("" if not _dq_eh.alive else " (she'll wait until it falls)")
                        _dev_cmd_msg_until = pygame.time.get_ticks() + 3000
                # Dev: enemy anthill placement
                if (_dev_place_hill and dev_mode_active and not toolbar_rect.collidepoint(mp) and not game_paused
                        and not _anthill_spot_free(world_mp[0], world_mp[1])):
                    _dev_cmd_msg = "Too close to another anthill - click somewhere else"
                    _dev_cmd_msg_until = pygame.time.get_ticks() + 3000
                elif _dev_place_hill and dev_mode_active and not toolbar_rect.collidepoint(mp) and not game_paused:
                    _dev_eh = EnemyAnthill()
                    _dev_eh.pos = pygame.Vector2(float(world_mp[0]), float(world_mp[1]))
                    _dev_eh._surf = _dev_eh._build_surface().convert_alpha()
                    for _ in range(ENEMY_ANTHILL_INITIAL_ANTS):
                        enemy_ants.append(EnemyAnt(world_mp[0], world_mp[1], _dev_eh.pos))
                    enemy_anthills.append(_dev_eh)
                    enemy_anthill_enabled = True  # auto-enable the feature
                    _dev_place_hill = False
                    play_sound(sfx_queen)
                # Forage point placement
                if build_mode_forage and not toolbar_rect.collidepoint(mp) and not game_paused:
                    _ftx, _fty = float(world_mp[0]), float(world_mp[1])
                    if forage_point is not None:
                        _cancel_forage(msg=None)     # a new signal replaces the old one
                    forage_point = (_ftx, _fty)
                    forage_cooldown = FORAGE_COOLDOWN
                    forage_timer    = FORAGE_DURATION
                    build_mode_forage = False
                    forage_used_once = True
                    # Assign forage target to half of forager-class ants (random shuffle)
                    _FORAGE_ROLES = ("forager","scout","carrier","porter","hauler","harvester","scavenger")
                    _forage_ants = [a for a in ants if a.alive and a.role in _FORAGE_ROLES]
                    random.shuffle(_forage_ants)
                    _n_forage = max(1, len(_forage_ants) // 2)
                    for _fa in _forage_ants[:_n_forage]:
                        _fa._forage_target = (_ftx, _fty)
                # Rally point placement — only fires when guards exist
                _has_guards_now = any(a.alive and a.role in
                    ("guard","fire_ant","soldier","major_soldier","super_major","poison_ant")
                    for a in ants)
                if ((build_mode_rally or _defend_click is not None) and _has_guards_now and not toolbar_rect.collidepoint(mp) and not game_paused
                        and len(rallies) < MAX_RALLIES):
                    # Check if player clicked on or near an enemy to target-follow it
                    _RALLY_ROLES = ("guard","fire_ant","soldier","major_soldier","super_major","poison_ant")
                    _clicked_enemy = None
                    _ce_best = HUNT_CLICK_RADIUS         # the creature nearest the click wins
                    for _ce in enemy_ants + beetles + lizards + caterpillars + antlions:
                        _ce_d = math.hypot(world_mp[0]-_ce.pos.x, world_mp[1]-_ce.pos.y)
                        if _ce.alive and _ce_d < _ce_best:
                            _ce_best, _clicked_enemy = _ce_d, _ce
                    # Clicking near an enemy anthill sieges it (takes priority over units)
                    _clicked_hill = None
                    for _eh in enemy_anthills:
                        if _eh.alive and math.hypot(world_mp[0]-_eh.pos.x, world_mp[1]-_eh.pos.y) < SIEGE_CLICK_RADIUS:
                            _clicked_hill = _eh
                            break
                    # A click right on your own anthill defends it, even with an enemy ant on it
                    if _defend_click is not None or any(
                            math.hypot(world_mp[0]-_hh.pos.x, world_mp[1]-_hh.pos.y) < HILL_CLICK_RADIUS for _hh in anthills):
                        _clicked_hill = None
                        _clicked_enemy = None
                    if _clicked_hill is not None:
                        _clicked_enemy = None
                    # Clicking near one of your own anthills sets a home defence rally
                    _clicked_home = None
                    if _defend_click is not None:
                        _clicked_home = _defend_click
                    elif _clicked_hill is None and _clicked_enemy is None:
                        _hh = min(anthills, key=lambda h: math.hypot(world_mp[0]-h.pos.x, world_mp[1]-h.pos.y), default=None)
                        if _hh is not None and math.hypot(world_mp[0]-_hh.pos.x, world_mp[1]-_hh.pos.y) < SIEGE_CLICK_RADIUS:
                            _clicked_home = _hh
                    if _clicked_home is not None:
                        _new_r = Rally("defend", (float(_clicked_home.pos.x), float(_clicked_home.pos.y)), _clicked_home)
                        _push_event((colony_names.get(id(_clicked_home)) or "Anthill") + " - guards rallying to defend", (140, 220, 255))
                    elif _clicked_hill is not None:
                        _new_r = Rally("siege", (float(_clicked_hill.pos.x), float(_clicked_hill.pos.y)), _clicked_hill)
                    elif _clicked_enemy is not None:
                        _new_r = Rally("hunt", (float(_clicked_enemy.pos.x), float(_clicked_enemy.pos.y)), _clicked_enemy)
                    else:
                        _new_r = Rally("point", (float(world_mp[0]), float(world_mp[1])))
                    rallies.append(_new_r)
                    del rallies[:-MAX_RALLIES]          # safety: never more than MAX_RALLIES
                    rally_charges -= 1                  # each placement uses one stacked charge
                    if rally_cooldown == 0:
                        rally_cooldown = RALLY_COOLDOWN  # start recharging
                    build_mode_rally = False
                    # Send half of the guard-type ants that aren't on another rally
                    # (at least one); if all are busy, borrow half of everyone.
                    _rally_ants = [a for a in ants if a.alive and a.role in _RALLY_ROLES]
                    _free = [a for a in _rally_ants if a._rally is None] or _rally_ants
                    random.shuffle(_free)
                    for _a in _free[:max(1, len(_free) // 2)]:
                        _a._rally = _new_r
                        _a._road_plan = None
                # Queen button — toggles queen targeting; next map click on a
                # defeated enemy anthill sends the queen there.
                if (queen_btn.collidepoint(mp) and not game_paused and not game_over
                        and defeated_anthills_available > 0
                        and game_stats['food'] >= QUEEN_COST
                        and anthills and _queen_targets()):
                    build_mode_queen = not build_mode_queen
                    if build_mode_queen:
                        build_mode = build_mode_rally = build_mode_forage = build_mode_aphid_farm = False
                elif (build_mode_queen and not toolbar_rect.collidepoint(mp)
                        and not game_paused and not game_over and anthills):
                    _q_opts = [eh for eh in _queen_targets()
                               if math.hypot(world_mp[0]-eh.pos.x, world_mp[1]-eh.pos.y) < QUEEN_TARGET_CLICK_R]
                    if _q_opts and game_stats['food'] >= QUEEN_COST and defeated_anthills_available > 0:
                        _dest_eh = min(_q_opts, key=lambda eh: math.hypot(world_mp[0]-eh.pos.x, world_mp[1]-eh.pos.y))
                        game_stats['food'] -= QUEEN_COST
                        defeated_anthills_available -= 1
                        _start = min(anthills, key=lambda ah: ah.pos.distance_to(_dest_eh.pos)).pos
                        queen_ants.append(QueenAnt(_start, _dest_eh))
                        play_sound(sfx_queen)
                        build_mode_queen = False

                # Double-click an anthill to name it. (A single click only shows a hint, and
                # clicks that gave an order don't count, so naming can't get in the way of
                # defending. An anthill under attack never opens naming: see _defend_click.)
                _click_ms = pygame.time.get_ticks()
                if _map_click_used:
                    _order_click_ms = _click_ms
                    _hill_click = (None, -99999)
                elif not toolbar_rect.collidepoint(mp) and not game_paused and not game_over:
                    _ah_click = next((h for h in anthills if math.hypot(world_mp[0]-h.pos.x, world_mp[1]-h.pos.y)
                                      < HILL_CLICK_RADIUS), None)
                    if _ah_click is None or _click_ms - _order_click_ms < 1000:
                        _hill_click = (None, -99999)
                    elif _hill_click[0] is _ah_click and _click_ms - _hill_click[1] <= NAME_DOUBLE_CLICK_MS:
                        colony_naming_mode = True; _naming_anthill = _ah_click
                        _hill_click = (None, -99999)
                    else:
                        _hill_click = (_ah_click, _click_ms)
                        if _was_naming is None:
                            _push_event("Double-click an anthill to name it", (200, 200, 200))
                if not toolbar_rect.collidepoint(mp) and build_mode and len(anthills)==0 and not game_paused:
                    _on_leaf = any(math.hypot(world_mp[0]-lf.x, world_mp[1]-lf.y) < LEAF_RADIUS+20
                                  for lf in leaves if not lf.falling)
                    _hill_clear = _anthill_spot_free(world_mp[0], world_mp[1])
                    if not _hill_clear:
                        _push_event("Too close to another anthill", (255, 170, 120))
                    if not _on_leaf and _hill_clear:
                        anthills.append(Anthill(world_mp[0],world_mp[1])); game_stats['food']-=5; build_mode=False
                        ants.append(Ant(world_mp[0], world_mp[1], "forager"))
                        seen_roles.add("forager")
                        play_sound(sfx_create)

    # -----------------------------------------------------------------------
    # Game Timer & Difficulty Scaling

    if not game_over and not game_paused and not choosing_difficulty and not dev_mode_screen:
        # --- Leaf spawning and update (runs always, including during grace period) ---
        leaf_spawn_timer -= 1
        if leaf_spawn_timer <= 0:
            leaf_spawn_timer = LEAF_SPAWN_INTERVAL + random.randint(-60, 60)
            leaves.append(Leaf(anthills))
        for lf in leaves:
            lf.update()
        # Build a fast lookup of settled leaf positions used by pheromone steering
        # and push_away detour code. Avoids O(ants × leaves) scans per frame.
        _settled_leaves = [(lf.x, lf.y) for lf in leaves if not lf.falling]

        # Auto-dismiss place_hill when anthill is placed (doesn't set gap — forager_intro is immediate)
        if anthills and "place_hill" not in beginner_tips_dismissed:
            beginner_tips_dismissed.add("place_hill")

        # forager_intro: no auto-dismiss — stays until player clicks to dismiss

        # recruit_hint: no auto-dismiss — stays until player clicks to dismiss
        # Auto-dismiss tips when the player completes the instructed action.
        # Only auto-dismiss a tip if it has already been shown to the player
        # (i.e. it appeared in _active at least once) — prevents immediate
        # dismissal of tips whose conditions are trivially true at game start.
        _auto_dismissed_any = False
        def _check_auto_dismiss(tip_id, condition):
            """Dismiss a tip that has been shown once its condition is met."""
            # Only dismiss if shown before AND condition now met
            if (condition and difficulty_speed == 0.8
                    and tip_id not in beginner_tips_dismissed
                    and tip_id in _tip_shown_at):
                beginner_tips_dismissed.add(tip_id)
                return True
            return False
        n_guards_cur = _frame_n_guards  # from per-frame cache
        _dismissals = [
            _check_auto_dismiss("tree_intro",         advancement_toggles.get("scout", False)),
            _check_auto_dismiss("beetle_no_guard",    n_guards_cur >= 1),
            _check_auto_dismiss("early_guards",       n_guards_cur >= 2),
            _check_auto_dismiss("recruit_guards",     n_guards_cur >= 1),
            _check_auto_dismiss("caterpillar_eating", alive_caterpillars == 0 or game_stats["food"] >= 20),
            _check_auto_dismiss("lizard_warning",     alive_lizards == 0),
            _check_auto_dismiss("advance_forager",    advancement_toggles.get("scout", False)),
            _check_auto_dismiss("scout_paths",        bool(seen_roles & {"carrier", "scavenger", "leaf_cutter"})),
            _check_auto_dismiss("try_scavenger",      "scavenger" in seen_roles),
            _check_auto_dismiss("try_undertaker",     "undertaker" in seen_roles),
            _check_auto_dismiss("recruit_hint",       len([a for a in ants if a.role in ("forager","guard")]) > 1),
            _check_auto_dismiss("forage_hint",        forage_used_once),
            _check_auto_dismiss("grace_intro",        grace_timer <= 0),
            _check_auto_dismiss("rally_explain",      bool(rallies)),
            _check_auto_dismiss("colony_name_tip",    bool(colony_names.get(id(anthills[0]),"")) if anthills else True),
            _check_auto_dismiss("rally_hint",         bool(rallies)),
            _check_auto_dismiss("queen_available",    defeated_anthills_available == 0 or len(anthills) >= 2),
            _check_auto_dismiss("second_anthill",     len(anthills) < 2),
            _check_auto_dismiss("anthill_under_attack", all(ah.health >= ah.max_health for ah in anthills)),
            _check_auto_dismiss("anthill_health_intro", all(ah.health >= ah.max_health for ah in anthills)),
            _check_auto_dismiss("anthill_critical",     all(ah.health >= ah.max_health * 0.3 for ah in anthills)),
            _check_auto_dismiss("soldier_line_explain", "soldier" in seen_roles),
            _check_auto_dismiss("leaf_multiselect",     game_stats.get("leaves", 0) >= 2),
            _check_auto_dismiss("undertaker_upgrade",   "gravekeeper" in seen_roles or len(dead_ants) == 0),
            _check_auto_dismiss("enemy_ants_warning", len(enemy_ants) == 0),
            _check_auto_dismiss("enemy_anthill_hint", not enemy_anthills or not any(e.alive for e in enemy_anthills)),
        ]
        if any(_dismissals):
            _last_tip_dismissed_at = pygame.time.get_ticks()

        if grace_timer > 0:
            if anthills:            # grace only counts down once the first anthill is placed
                grace_timer -= 1
            difficulty_mult = 0.0
            if grace_timer == 0:
                # Grace just ended — reset spawn timers so enemies don't
                # arrive immediately (they had been counting down in reset_game)
                beetle_spawn_timer      = BEETLE_SPAWN_INTERVAL
                caterpillar_spawn_timer = CATERPILLAR_SPAWN_INTERVAL
        # Territory victory: control TERRITORY_WIN_FRAC of the map and hold it for TERRITORY_HOLD_FRAMES in a row.
        # Living enemy anthills inside the territory cut a circle out of it; the
        # territory is recomputed whenever enemy anthills appear or are destroyed.
        if anthills and _enemy_hill_key() != _territory_eh_key:
            _was_contested = _territory_contested
            _update_territory(anthills)
            if _territory_contested and not _was_contested:
                _push_event("An enemy anthill is cutting into your territory - destroy it to win it back", (255, 170, 120))
        if not game_over and not _victory_declined:
            if _territory_frac >= TERRITORY_WIN_FRAC and _roads:
                if _territory_hold == 0:
                    _push_event(f"Territory at {_territory_frac*100:.0f}% - hold it to win!", (150, 255, 170))
                _territory_hold += 1
                if _territory_hold >= TERRITORY_HOLD_FRAMES:
                    _victory_prompt = True; game_paused = True; _victory_preview = None
                    _victory_at_frames = game_stats.get('play_frames', 0)
            else:
                if _territory_hold > 60:
                    _push_event("Territory lost - victory timer reset", (255, 170, 120))
                _territory_hold = 0
        if anthills and not game_over:
            game_stats['play_frames'] = game_stats.get('play_frames', 0) + 1
            if len(_alive_ants) > game_stats.get('peak_ants', 0):
                game_stats['peak_ants'] = len(_alive_ants)
        # Auto-buy (shift+click Forager/Guard) — spend food as it comes in,
        # one click-sized batch per AUTO_BUY_INTERVAL frames for each active order.
        if (auto_buy_forager or auto_buy_guard) and anthills and not game_over:
            _auto_buy_timer -= 1
            if _auto_buy_sound_timer > 0: _auto_buy_sound_timer -= 1
            if _auto_buy_timer <= 0:
                _auto_buy_timer = AUTO_BUY_INTERVAL
                _ab_any = False
                for _ab_on, _ab_role, _ab_cost in ((auto_buy_forager, "forager", FORAGER_COST),
                                                   (auto_buy_guard,   "guard",   GUARD_COST)):
                    if not _ab_on or game_stats['food'] < _ab_cost: continue
                    _ab_sp = random.choice(anthills).pos
                    _ab_f = game_stats['food']
                    _ab_n = 10 if _ab_f>=1000 else (5 if _ab_f>=500 else (2 if _ab_f>=100 else 1))
                    for _ in range(_ab_n):
                        if game_stats['food'] < _ab_cost: break
                        game_stats['food'] -= _ab_cost
                        ants.append(Ant(_ab_sp.x, _ab_sp.y, _ab_role))
                        _ab_any = True
                    seen_roles.add(_ab_role)
                if _ab_any and _auto_buy_sound_timer == 0:
                    play_sound(sfx_create)
                    _auto_buy_sound_timer = 45  # don't spam the spawn sound
        # Rally and forage timers — gated by the not game_paused block above
        for _r in rallies[:]:
            if _r.kind == "point":
                _r.timer -= 1
                if _r.timer <= 0: _end_rally(_r)
                elif pygame._frame_counter % RALLY_RECRUIT_INTERVAL == 0:
                    _recruit_for(_r, RALLY_RECRUIT_RADIUS)
            elif _r.kind == "hunt":
                # Lasts until the creature is dead (or no longer in the world) or the player cancels
                _ht = _r.target
                if getattr(_ht, "alive", False) and (_ht in enemy_ants or _ht in beetles or _ht in lizards
                                                     or _ht in caterpillars or _ht in antlions):
                    _r.point = (float(_ht.pos.x), float(_ht.pos.y))
                    if pygame._frame_counter % RALLY_RECRUIT_INTERVAL == 0:
                        _recruit_for(_r, RALLY_RECRUIT_RADIUS)
                else:
                    _end_rally(_r)
            elif _r.kind == "siege":
                # Lasts until the enemy anthill falls; keeps recruiting nearby guards
                if _r.target.alive:
                    if pygame._frame_counter % SIEGE_RECRUIT_INTERVAL == 0:
                        _recruit_for(_r, SIEGE_RECRUIT_RADIUS)
                else:
                    _end_rally(_r)
            elif _r.kind == "defend":
                # Lasts while the anthill is in danger; ends once it has been safe for a while
                _dh = _r.target
                if _dh not in anthills:
                    _end_rally(_r)
                    continue
                _danger = _dh.under_attack_timer > 0 or any(
                    _e.alive and _e.pos.distance_to(_dh.pos) < DEFEND_DANGER_RADIUS
                    for _e in _enemy_grid.nearby(_dh.pos.x, _dh.pos.y, radius=3))
                _r.safe = 0 if _danger else _r.safe + 1
                if _r.safe >= DEFEND_SAFE_FRAMES:
                    _end_rally(_r, (colony_names.get(id(_dh)) or "Anthill") + " is safe - defenders stand down", (140, 220, 255))
                elif pygame._frame_counter % SIEGE_RECRUIT_INTERVAL == 0:
                    _recruit_for(_r, DEFEND_RECRUIT_RADIUS)
        # Rally charges refill one at a time, one per RALLY_COOLDOWN, up to RALLY_MAX_CHARGES
        if rally_charges < RALLY_MAX_CHARGES:
            if rally_cooldown > 0:
                rally_cooldown -= 1
            if rally_cooldown <= 0:
                rally_charges += 1
                rally_cooldown = RALLY_COOLDOWN if rally_charges < RALLY_MAX_CHARGES else 0
        if forage_cooldown > 0:
            forage_cooldown -= 1
        if forage_timer > 0:
            forage_timer -= 1
            if forage_point is not None and pygame._frame_counter % FORAGE_RECRUIT_INTERVAL == 0:
                _recruit_foragers()
            if forage_timer == 0:
                forage_point = None          # signal expired (ants already en route still arrive)
        if build_mode_forage and not _frame_has_forager:
            build_mode_forage = False
        if grace_timer == 0:
            game_timer += difficulty_speed * THREAT_PACE
            _snapshot_timer += 1
            if _snapshot_timer >= SNAPSHOT_INTERVAL:
                _snapshot_timer = 0
                # _take_snapshot(game_timer, game_stats['food'], ants, difficulty_mult, game_stats['score'])  # balance reporting disabled
            difficulty_mult = 1.0 + (game_timer / DIFF_MULT_DIVISOR)

            current_max_beetles      = min(MAX_BEETLES_HARD_CAP,  max(1, int((MAX_BEETLES      + (difficulty_mult - 1.0) * 2) * difficulty_speed)))
            current_max_caterpillars = min(MAX_CATERPILLARS_HARD_CAP, max(1, int((MAX_CATERPILLARS  + (difficulty_mult - 1.0) * 1.5) * difficulty_speed)))

            current_beetle_interval = max(90,  int(BEETLE_SPAWN_INTERVAL      / (difficulty_mult * difficulty_speed)))
            current_cat_interval    = max(180, int(CATERPILLAR_SPAWN_INTERVAL  / (difficulty_mult * difficulty_speed)))

            # Only spawn enemies after grace period has fully ended.
            # In Beginner mode, beetle/caterpillar escalation starts gently:
            #   - No beetles until game_timer >= BEGINNER_BEETLE_DELAY
            #   - Max 1 beetle/caterpillar until game_timer >= BEGINNER_CAP_THRESHOLD
            #   - Lizards appear from difficulty_mult 5.0 (in every mode)
            _bgn = (difficulty_speed == 0.8)
            _bgn_early = _bgn and game_timer < BEGINNER_BEETLE_DELAY
            _bgn_cap   = 1 if (_bgn and game_timer < BEGINNER_CAP_THRESHOLD) else current_max_beetles
            _bgn_cap_c = 1 if (_bgn and game_timer < BEGINNER_CAP_THRESHOLD) else current_max_caterpillars
            if not _bgn_early:
                beetle_spawn_timer -= 1
                if beetle_spawn_timer <= 0:
                    beetle_spawn_timer = current_beetle_interval
                    if alive_beetles < _bgn_cap:
                        beetles.append(Beetle(difficulty_mult)); alive_beetles += 1

                caterpillar_spawn_timer -= 1
                if caterpillar_spawn_timer <= 0:
                    caterpillar_spawn_timer = current_cat_interval
                    if alive_caterpillars < _bgn_cap_c:
                        caterpillars.append(Caterpillar(difficulty_mult)); alive_caterpillars += 1

            if ANTLIONS_ENABLED and difficulty_mult >= 3.0:
                antlion_spawn_timer -= 1
                if antlion_spawn_timer <= 0:
                    current_antlion_interval = max(MIN_ANTLION_INTERVAL, int(ANTLION_SPAWN_INTERVAL / ((difficulty_mult - 1.5) * difficulty_speed)))
                    antlion_spawn_timer = current_antlion_interval
                    current_max_antlions = max(1, int((MAX_ANTLIONS + (difficulty_mult - 3.0) * 2) * difficulty_speed))
                    if alive_antlions < current_max_antlions:
                        antlions.append(Antlion(difficulty_mult)); alive_antlions += 1

            # LIZARD SPAWNING LOGIC (Late game boss)
            _lizard_threshold = 5.0  # threat level before first lizard spawn
            if difficulty_mult >= _lizard_threshold:
                lizard_spawn_timer -= 1
                if lizard_spawn_timer <= 0:
                    current_lizard_interval = max(MIN_LIZARD_INTERVAL, int(LIZARD_SPAWN_INTERVAL * 2 / ((difficulty_mult - 2.5) * difficulty_speed)))
                    lizard_spawn_timer = current_lizard_interval
                    current_max_lizards = max(1, int((MAX_LIZARDS + (difficulty_mult - 5.0) * 1) * difficulty_speed))
                    if alive_lizards < current_max_lizards:
                        lizards.append(Lizard(difficulty_mult)); alive_lizards += 1
                        play_sound(sfx_lizard)
                        _push_event("A lizard is coming!", (255, 170, 60))

        # --- Music manager tick (after lizard spawn so alive_lizards is current) ---
        if not choosing_difficulty and not dev_mode_screen:
            _music_tick(difficulty_mult, alive_lizards,
                        lizard_spawn_timer if not game_over else 9999,
                        current_lizard_interval if not game_over else 0,
                        alive_beetles, alive_caterpillars, len(enemy_ants))

        # --- Aphid farm food production ---
        # _has_aphid_farmer is also used in the UI draw section below.
        _has_aphid_farmer = _frame_has_af
        for af in aphid_farms:
            af.update(foods, _has_aphid_farmer)

        if len(foods) < MAX_FOOD_COUNT:
            _MIN_FOOD_DIST = 28   # minimum pixels between food items
            _MAX_FOOD_DIST = 120  # maximum pixels from any existing food (cluster limit)
            _src = random.choice(FOOD_SOURCES) if random.random() < FOOD_CLUSTER_SHARE else \
                   pygame.Vector2(random.randint(20, MAP_W-20), random.randint(20, MAP_H-20))
            # Try up to 8 candidate positions; pick first that satisfies spacing rules
            for _attempt in range(8):
                _cand = _src + pygame.Vector2(random.uniform(-40,40), random.uniform(-40,40))
                _cand.x = max(20, min(MAP_W-20, _cand.x))
                _cand.y = max(20, min(MAP_H-20, _cand.y))
                _too_close = any(f.pos.distance_to(_cand) < _MIN_FOOD_DIST for f in foods)
                _too_far   = len(foods) > 0 and all(f.pos.distance_to(_cand) > _MAX_FOOD_DIST for f in foods)
                if not _too_close and not _too_far:
                    foods.append(Food(_cand)); break
            else:
                foods.append(Food(_src))  # fallback: just spawn near source

        # --- Rebuild spatial grids (every frame; every other in fast_graphics) ---
        if not fast_graphics or pygame._frame_counter % 2 == 0:   # (game_timer is a float: its parity never repeats)
            _ant_grid.clear()
            for a in ants:
                if a.alive: _ant_grid.insert(a, a.pos.x, a.pos.y)

            _enemy_grid.clear()
            for b in beetles:
                if b.alive: _enemy_grid.insert(b, b.pos.x, b.pos.y)
            for c in caterpillars:
                if c.alive: _enemy_grid.insert(c, c.pos.x, c.pos.y)
            for lz in lizards:
                if lz.alive: _enemy_grid.insert(lz, lz.pos.x, lz.pos.y)
            for l in antlions:
                if l.alive: _enemy_grid.insert(l, l.pos.x, l.pos.y)
            for _ea in enemy_ants:
                if _ea.alive: _enemy_grid.insert(_ea, _ea.pos.x, _ea.pos.y)

            _food_grid.clear()
            for _fd in foods:
                _food_grid.insert(_fd, _fd.pos.x, _fd.pos.y)

            _dead_ant_grid.clear()
            _hill_ps = [h.pos for h in anthills] + [h.pos for h in enemy_anthills]
            _safe_sq = TOXIC_HILL_SAFE_R * TOXIC_HILL_SAFE_R
            for da in dead_ants:
                if not da.being_carried and da.death_timer > DEATH_GRACE:
                    # Corpses lying on an anthill mound don't poison living ants
                    if any((da.pos.x - _hp.x) ** 2 + (da.pos.y - _hp.y) ** 2 < _safe_sq for _hp in _hill_ps):
                        continue
                    _dead_ant_grid.insert(da, da.pos.x, da.pos.y)

        # --- Bird spawning and update ---
        bird_spawn_timer -= 1
        if bird_spawn_timer <= 0 and difficulty_mult >= 5.0 and len(dead_ants) + len(dead_enemies) > 5:
            bird_spawn_timer = BIRD_SPAWN_INTERVAL + random.randint(-600, 600)
            birds.append(Bird())
            play_sound(sfx_bird)
            if music_enabled: _start_bird_music()
        for bird in birds[:]:
            bird.update(dead_ants, dead_enemies)
            if not bird.alive:
                birds.remove(bird)
        if _bird_override and not any(b.alive for b in birds):
            _stop_bird_music()

        for h in anthills: h.update()

        # --- Queen ant updates ---
        for _qa in queen_ants[:]:
            _qa.update(enemy_ants, beetles, caterpillars, lizards, antlions)
            if not _qa.alive:
                queen_ants.remove(_qa)

        # --- Enemy ant colony update (only when feature is enabled) ---
        # The first enemy anthill comes at threat 4.0, then one at each further
        # ENEMY_ANTHILL_STEP. There is no limit on how many can appear. When the threat
        # crosses a threshold, _first_eh_delay counts down and then enemy_colony_timer is
        # set to 0, which places the anthill below.
        if not game_over and enemy_anthill_enabled:
            if anthills and difficulty_mult >= 4.0:
                if difficulty_mult >= _enemy_anthill_next_threshold:
                    if _first_eh_delay > 0:
                        _first_eh_delay -= 1     # each enemy anthill arrives a while after its threshold
                        enemy_colony_timer = 1
                    else:
                        enemy_colony_timer = 0   # threshold crossed — attempt spawn this frame
                else:
                    enemy_colony_timer = 1   # not yet — keep timer positive so spawn block skipped
            if enemy_colony_timer <= 0 and difficulty_mult >= 4.0 and anthills:
                # Spawn a new enemy anthill far from the player's anthills and from
                # living enemy anthills (every anthill also needs ANTHILL_MIN_SPACING room)
                # As more anthills accumulate, relax the exclusion distances so
                # the map never becomes geometrically impossible to place in.
                _alive_ehs = [_eh for _eh in enemy_anthills if _eh.alive]
                # Relax the exclusion distances by the TOTAL number of anthills on the
                # map (player + living enemy + defeated mounds), so a map full of
                # captured / defeated hills doesn't stop enemy anthills appearing.
                _n_total = len(anthills) + len(enemy_anthills)
                # Relax player exclusion: 1200 → 200 as the anthill count grows
                _min_dist = max(200, ANTHILL_MIN_SPAWN_DIST - _n_total * 100)
                # Relax spacing from living enemy anthills: 600 → 200
                _min_eh_dist = max(200, 600 - _n_total * 50)
                for _attempt in range(50):
                    _ex = random.randint(150, MAP_W - 150)
                    _ey = random.randint(150, MAP_H - 150)
                    _player_ah = _nearest_anthill_pos(pygame.Vector2(_ex, _ey))
                    _far_from_player = math.hypot(_ex - _player_ah.x, _ey - _player_ah.y) >= _min_dist
                    _far_from_others = all(
                        math.hypot(_ex - _eh.pos.x, _ey - _eh.pos.y) >= _min_eh_dist
                        for _eh in _alive_ehs)
                    if _far_from_player and _far_from_others and _anthill_spot_free(_ex, _ey):
                        _new_eh = EnemyAnthill()
                        _new_eh.pos = pygame.Vector2(_ex, _ey)
                        _new_eh._surf = _new_eh._build_surface().convert_alpha()
                        for _ in range(ENEMY_ANTHILL_INITIAL_ANTS):
                            enemy_ants.append(EnemyAnt(_ex, _ey, _new_eh.pos))
                        enemy_anthills.append(_new_eh)
                        _push_event("An enemy anthill has appeared", (255, 120, 90))
                        # Set the threat level at which the next one is due
                        _advance_anthill_threshold(difficulty_mult)
                        _first_eh_delay = LATER_ENEMY_ANTHILL_DELAY   # next one waits after its threshold too
                        enemy_colony_timer = 1  # park timer; threshold check drives next spawn
                        break
                else:
                    # All 50 attempts failed — keep timer at 0 to retry next frame
                    enemy_colony_timer = 0
            for _eh in enemy_anthills:
                _eh.update(enemy_ants)  # stops spawning when alive=False
            for _ea in enemy_ants[:]:
                _ea.update(anthills, game_stats)
                if not _ea.alive:
                    dead_enemies.append(DeadEnemy(_ea.pos.x, _ea.pos.y, "enemy_ant"))
                    enemy_ants.remove(_ea)
                    game_stats['enemies_killed'] = game_stats.get('enemies_killed', 0) + 1

        # --- Leaf collision: run BEFORE entity updates so entities start each
        #     frame in valid (non-overlapping) positions. Two passes handle the case
        #     where pushing an ant out of leaf A moves it into adjacent leaf B. ---
        _leaf_passes = 1 if fast_graphics else 2
        for _ in range(_leaf_passes):
            for lf in leaves:
                if not lf.falling:
                    lf.push_away(ants)
                    if not fast_graphics or pygame._frame_counter % 2 == 0:
                        lf.push_away(beetles)
                        lf.push_away(lizards)
                    if not fast_graphics: lf.push_away(dead_ants)
                if not fast_graphics or pygame._frame_counter % 2 == 1:
                    lf.push_away(enemy_ants)

        _frame_parity = pygame._frame_counter % 2
        for _ai, a in enumerate(ants[:]):
            # In fast mode, stagger updates: each ant updates every other frame.
            # Never skip ants with active forage targets, carrying bodies/enemies,
            # or a pending leaf detour (push_away sets _detour every frame for stuck ants).
            _smult = 1.0
            if fast_graphics:
                _pinned = (a._detour is not None or a._forage_target is not None or
                           a.state in ("carrying_body", "carrying_enemy", "lc_delivering"))
                if not _pinned:
                    if _ai % 2 != _frame_parity:
                        continue
                    # Catch-up: ants on alternating frames move 2× to maintain real-world speed
                    _smult = 2.0
            a.update(foods, anthills, game_stats, dead_ants, dead_enemies, beetles, caterpillars, antlions, lizards, streams, speed_mult=_smult)
            if not a.alive: ants.remove(a)
        for b in beetles[:]:
            b.update(ants, game_stats, streams)
            if not b.alive:
                size_m = math.sqrt(b.max_health / BEETLE_MAX_HEALTH)
                dead_enemies.append(DeadEnemy(b.pos.x, b.pos.y, "beetle", size_m))
                beetles.remove(b); alive_beetles -= 1
                game_stats['enemies_killed'] = game_stats.get('enemies_killed', 0) + 1
        for c in caterpillars[:]:
            c.update(foods)
            if not c.alive:
                size_m = math.sqrt(c.max_health / CATERPILLAR_MAX_HEALTH)
                dead_enemies.append(DeadEnemy(c.pos.x, c.pos.y, "caterpillar", size_m))
                caterpillars.remove(c); alive_caterpillars -= 1
                game_stats['enemies_killed'] = game_stats.get('enemies_killed', 0) + 1
        for l in antlions[:]:
            l.update(ants, game_stats)
            if not l.alive:
                antlions.remove(l); alive_antlions -= 1
                game_stats['enemies_killed'] = game_stats.get('enemies_killed', 0) + 1
        for lz in lizards[:]:
            lz.update(ants, game_stats)
            if not lz.alive:
                size_m = math.sqrt(lz.max_health / LIZARD_MAX_HEALTH)
                dead_enemies.append(DeadEnemy(lz.pos.x, lz.pos.y, "lizard", size_m))
                lizards.remove(lz); alive_lizards -= 1
                game_stats['enemies_killed'] = game_stats.get('enemies_killed', 0) + 1

        # Pheromones simulate in both modes (only drawing is skipped in fast graphics).
        # Fast graphics evaporates every other frame at the equivalent 2-frame rate.
        if active_pheromone_cells and (not fast_graphics or pygame._frame_counter % 2 == 0):
            ev = evap_rate if fast_graphics else math.sqrt(evap_rate)
            dead_cells = []
            for (gx, gy) in active_pheromone_cells:
                v = pheromone_grid[gx][gy] * ev
                if v > 0.01:
                    pheromone_grid[gx][gy] = v
                else:
                    pheromone_grid[gx][gy] = 0.0
                    dead_cells.append((gx, gy))
            for cell in dead_cells:
                active_pheromone_cells.discard(cell)
            # Over the cap: drop just the weakest excess cells (nsmallest with a small
            # count is much cheaper than sorting all 8000 cells every frame).
            _PHERO_CAP = 8000
            if len(active_pheromone_cells) > _PHERO_CAP:
                _n_trim = len(active_pheromone_cells) - _PHERO_CAP
                for _pc in heapq.nsmallest(_n_trim, active_pheromone_cells,
                                           key=lambda c: pheromone_grid[c[0]][c[1]]):
                    pheromone_grid[_pc[0]][_pc[1]] = 0.0
                    active_pheromone_cells.discard(_pc)

        # Check for anthill deaths (health <= 0)
        for _dead_ah in anthills[:]:
            if _dead_ah.health <= 0:
                anthills.remove(_dead_ah)
                colony_names.pop(id(_dead_ah), None)      # ids get reused: don't pass the name on
                if _naming_anthill is _dead_ah:
                    colony_naming_mode = False; _naming_anthill = None
                if len(anthills) == 0:
                    # Last anthill destroyed — game over
                    game_over = True
                    play_sound(sfx_game_over)
                    _music_queue = [TRACK_BASE]; _music_q_idx = 0
                    try:
                        if music_enabled: _load_track(TRACK_BASE)
                    except Exception: pass
                else:
                    # Still have other anthills — convert this one to an enemy anthill
                    # (if it was a captured one, the new enemy anthill replaces the old mound)
                    enemy_anthills[:] = [e for e in enemy_anthills
                                         if e.alive or e.pos.distance_to(_dead_ah.pos) >= 40]
                    _new_eh = EnemyAnthill()
                    _new_eh.pos = pygame.Vector2(_dead_ah.pos)
                    _new_eh._surf = _new_eh._build_surface().convert_alpha()
                    _new_eh.health = ENEMY_ANTHILL_MAX_HEALTH  # starts at full health
                    for _ in range(3):
                        enemy_ants.append(EnemyAnt(_dead_ah.pos.x, _dead_ah.pos.y, _new_eh.pos))
                    enemy_anthills.append(_new_eh)
                    play_sound(sfx_hill_lost)  # collapse + sinking line
                    _push_event("An anthill was lost to the enemy!", (255, 80, 80))
        if len(anthills) > 0 and len(ants) == 0 and not game_over:
            game_over = True
            play_sound(sfx_game_over)
            _diff_lbl = "Beginner" if difficulty_speed==0.8 else ("Hard" if difficulty_speed==1.8 else ("Extreme" if difficulty_speed==2.7 else "Normal"))
            # _take_snapshot(game_timer, game_stats['food'], ants, difficulty_mult, game_stats['score'])  # balance reporting disabled
            # _print_balance_report(_diff_lbl, game_stats['score'])  # balance reporting disabled
            # Switch back to base track on game over
            _music_queue = [TRACK_BASE]; _music_q_idx = 0
            try:
                if music_enabled: _load_track(TRACK_BASE)
            except Exception: pass

    # --- Camera scrolling (edge-of-screen mouse + arrow keys) ---
    _mx, _my = pygame.mouse.get_pos()
    _keys = pygame.key.get_pressed()
    _on_toolbar = toolbar_rect.collidepoint(_mx, _my)
    # Arrow key and edge scrolling work even when paused
    if not choosing_difficulty and not dev_mode_screen and not game_over:
        if _keys[pygame.K_LEFT]:               cam_x -= CAM_KEY_SPEED
        elif edge_scroll_enabled and _mx < CAM_MARGIN and not _on_toolbar:                cam_x -= CAM_SPEED
        if _keys[pygame.K_RIGHT]:              cam_x += CAM_KEY_SPEED
        elif edge_scroll_enabled and _mx > SCREEN_WIDTH - CAM_MARGIN and not _on_toolbar: cam_x += CAM_SPEED
        if _keys[pygame.K_UP]:                 cam_y -= CAM_KEY_SPEED
        elif edge_scroll_enabled and _my < CAM_MARGIN and not _on_toolbar:                cam_y -= CAM_SPEED
        if _keys[pygame.K_DOWN]:               cam_y += CAM_KEY_SPEED
        elif edge_scroll_enabled and _my > PLAY_H - CAM_MARGIN and not _on_toolbar:       cam_y += CAM_SPEED
    cam_x = max(0.0, min(MAP_W - SCREEN_WIDTH, cam_x))
    cam_y = max(0.0, min(MAP_H - PLAY_H, cam_y))
    _cxi, _cyi = int(cam_x), int(cam_y)  # integer camera for drawing

    if _roads_key is None or _roads_key[0] != ROADS_ENABLED or \
            _roads_key[1] != tuple(sorted((float(h.pos.x), float(h.pos.y)) for h in anthills)):
        _rebuild_roads(anthills)   # anthill set changed (placed, captured, lost) or toggle flipped
    screen.blit(_terrain_draw, (-_cxi, -_cyi))
    if STREAMS_ENABLED:
        for s in streams: s.draw(screen)
    if not fast_graphics:
        draw_pheromones(screen)

    for l in antlions:      l.draw(screen)

    for de in dead_enemies[:]:
        if not game_over and not game_paused:
            if not fast_graphics or pygame._frame_counter % 2 == 0:
                de.death_timer += 2 if fast_graphics else 1
            # Despawn uncollected bodies after ~60 seconds
            if de.death_timer > 3600 and not de.being_carried:
                dead_enemies.remove(de)
                continue
        _dex = de.pos.x - cam_x; _dey = de.pos.y - cam_y
        if -30 <= _dex <= SCREEN_WIDTH+30 and -30 <= _dey <= PLAY_H+30:
            de.draw(screen)

    # Build set of farm food items so they aren't drawn twice (farm draws them above mound)
    _farm_food_ids = {id(ff) for af in aphid_farms for ff in af.farm_foods} if aphid_farms else set()
    for f in foods:
        _fx = f.pos.x - cam_x; _fy = f.pos.y - cam_y
        if -10 <= _fx <= SCREEN_WIDTH+10 and -10 <= _fy <= PLAY_H+10:
            if id(f) not in _farm_food_ids:
                f.draw(screen)
    # Reuse the value computed in the game logic block above
    for af in aphid_farms: af.draw(screen, _has_aphid_farmer)
    # Aphid farm placement preview — show valid/invalid zones
    if build_mode_aphid_farm and not game_paused:
        _mpos = pygame.mouse.get_pos()
        _wmpx = _mpos[0] + cam_x
        _wmpy = _mpos[1] + cam_y
        # Grey out exclusion zones around each anthill
        _excl_surf = pygame.Surface((SCREEN_WIDTH, PLAY_H), pygame.SRCALPHA)
        for _pah in anthills:
            _excl_cx = int(_pah.pos.x - cam_x)
            _excl_cy = int(_pah.pos.y - cam_y)
            pygame.draw.circle(_excl_surf, (80, 80, 80, 90), (_excl_cx, _excl_cy), 100)
            pygame.draw.circle(_excl_surf, (180, 80, 80, 120), (_excl_cx, _excl_cy), 100, 2)
        for _eah in enemy_anthills:      # enemy anthills and defeated mounds
            _ecx, _ecy = int(_eah.pos.x - cam_x), int(_eah.pos.y - cam_y)
            pygame.draw.circle(_excl_surf, (80, 80, 80, 90), (_ecx, _ecy), 100)
            pygame.draw.circle(_excl_surf, (180, 80, 80, 120), (_ecx, _ecy), 100, 2)
        for _ef in aphid_farms:          # existing farms: no overlapping
            _efx, _efy = int(_ef.pos.x - cam_x), int(_ef.pos.y - cam_y)
            pygame.draw.circle(_excl_surf, (80, 80, 80, 90), (_efx, _efy), APHID_FARM_MIN_SPACING)
            pygame.draw.circle(_excl_surf, (180, 80, 80, 120), (_efx, _efy), APHID_FARM_MIN_SPACING, 2)
        screen.blit(_excl_surf, (0, 0))
        # Cursor preview: green if valid, red if too close to anthill
        _af_ok = not toolbar_rect.collidepoint(_mpos) and _aphid_spot_ok(_wmpx, _wmpy)
        _prev_col = (80, 200, 80, 160) if _af_ok else (200, 60, 60, 160)
        _prev_surf = pygame.Surface((SCREEN_WIDTH, PLAY_H), pygame.SRCALPHA)
        pygame.draw.circle(_prev_surf, _prev_col, _mpos, APHID_FARM_RADIUS + 4)
        pygame.draw.circle(_prev_surf, (*_prev_col[:3], 220), _mpos, APHID_FARM_RADIUS + 4, 2)
        screen.blit(_prev_surf, (0, 0))
    for lf in leaves:  lf.draw(screen)
    # Rally markers. Siege: rotating magenta ring; defence: rotating cyan ring;
    # rally/hunt: plain ring (orange / red) with a time-left bar. Every rally has a small circled x
    # badge next to it; clicking the badge cancels that rally.
    _rally_click_spots = []
    _tk = pygame.time.get_ticks()
    _sp = 0.5 + 0.5 * math.sin(_tk * 0.006)
    for _r in rallies:
        if _r.kind in ("siege", "defend"):
            _sx = _r.target.pos.x - cam_x
            _sy = _r.target.pos.y - cam_y
            if _r.kind == "siege":
                _SRX = 74 + 4 * _sp; _rcol = (255, int(60 + 60 * _sp), 200); _rdark = (40, 0, 30); _rot = _tk * 0.0012
            else:
                _SRX = 78 + 4 * _sp; _rcol = (int(80 + 60 * _sp), 220, 255); _rdark = (0, 30, 50); _rot = -_tk * 0.0012
            _SRY = _SRX * 0.86
            for _di in range(12):
                _a0 = _rot + _di * math.tau / 12
                _dash = [(_sx + math.cos(_a0 + j * 0.06) * _SRX, _sy + math.sin(_a0 + j * 0.06) * _SRY)
                         for j in range(5)]
                pygame.draw.lines(screen, _rdark, False, _dash, 7)
                pygame.draw.lines(screen, _rcol, False, _dash, 4)
            _bx_, _by_ = int(_sx + _SRX * 0.72), int(_sy - _SRY * 0.72)   # cancel badge
            pygame.draw.circle(screen, _rdark, (_bx_, _by_), 10)
            pygame.draw.circle(screen, _rcol, (_bx_, _by_), 10, 2)
            pygame.draw.line(screen, (255, 255, 255), (_bx_ - 4, _by_ - 4), (_bx_ + 4, _by_ + 4), 2)
            pygame.draw.line(screen, (255, 255, 255), (_bx_ - 4, _by_ + 4), (_bx_ + 4, _by_ - 4), 2)
            _rally_click_spots.append((_bx_, _by_, 14, _r))
        else:
            _rx = int(_r.point[0] - cam_x)
            _ry = int(_r.point[1] - cam_y)
            # Plain ring (orange = rally, red = hunt), no centre dot or label
            _rally_lbl_col = (255, 80, 80) if _r.kind == "hunt" else (255, 180, 0)
            pygame.draw.circle(screen, (220, 50, 40) if _r.kind == "hunt" else (220, 120, 0), (_rx, _ry), 22, 3)
            if _r.timer is not None:      # time left as a bar under the ring
                _marker_bar(screen, _rx, _ry + 28, _r.timer / RALLY_DURATION, _rally_lbl_col)
            _bx_, _by_ = _rx + 28, _ry - 16                               # cancel badge
            pygame.draw.circle(screen, (40, 20, 0), (_bx_, _by_), 8)
            pygame.draw.circle(screen, _rally_lbl_col, (_bx_, _by_), 8, 2)
            pygame.draw.line(screen, (255, 255, 255), (_bx_ - 3, _by_ - 3), (_bx_ + 3, _by_ + 3), 2)
            pygame.draw.line(screen, (255, 255, 255), (_bx_ - 3, _by_ + 3), (_bx_ + 3, _by_ - 3), 2)
            _rally_click_spots.append((_bx_, _by_, 12, _r))
    if _dev_queen_mode:
        if not (dev_mode_active and anthills and enemy_anthills):
            _dev_queen_mode = False
        else:
            _dqp = int(180 + 70 * math.sin(pygame.time.get_ticks() * 0.008))
            for _dq_eh in enemy_anthills:
                pygame.draw.circle(screen, (_dqp, _dqp * 4 // 5, 40),
                                   (int(_dq_eh.pos.x - cam_x), int(_dq_eh.pos.y - cam_y)), 46, 3)
    if build_mode_queen:
        if not (anthills and _queen_targets() and game_stats['food'] >= QUEEN_COST) or game_over:
            build_mode_queen = False  # nothing left to target / can't afford
        else:
            _qp = int(180 + 70 * math.sin(pygame.time.get_ticks() * 0.008))
            for _qt_eh in _queen_targets():
                _qx, _qy = int(_qt_eh.pos.x - cam_x), int(_qt_eh.pos.y - cam_y)
                pygame.draw.circle(screen, (_qp, _qp * 4 // 5, 40), (_qx, _qy), 46, 3)
            _bql = font_small.render("Click a defeated anthill to send your queen there (click Queen again to cancel)",
                                     True, (255, 220, 80))
            screen.blit(_bql, (SCREEN_WIDTH//2 - _bql.get_width()//2, PLAY_H - 30))
    if build_mode_rally:
        _brl = font_small.render("Click map to rally, an enemy to hunt it, an enemy anthill to siege it, or your own anthill to defend it", True, (255, 200, 80))
        screen.blit(_brl, (SCREEN_WIDTH//2 - _brl.get_width()//2, PLAY_H - 30))
    if build_mode_forage:
        _bfl = font_small.render("Click to call foragers here", True, (100, 255, 120))
        screen.blit(_bfl, (SCREEN_WIDTH//2 - _bfl.get_width()//2, PLAY_H - 30))
    # Forage beacon — same style as rally beacon, green colour, with a time-left bar
    # and a circled x badge that cancels it
    if forage_point is not None and forage_timer > 0:
        _fbx = int(forage_point[0] - cam_x)
        _fby = int(forage_point[1] - cam_y)
        pygame.draw.circle(screen, (0, 180, 40), (_fbx, _fby), 22, 3)     # plain ring, no centre dot or label
        _marker_bar(screen, _fbx, _fby + 28, forage_timer / FORAGE_DURATION, (80, 255, 120))
        _bx_, _by_ = _fbx + 28, _fby - 16
        pygame.draw.circle(screen, (0, 35, 10), (_bx_, _by_), 8)
        pygame.draw.circle(screen, (80, 255, 120), (_bx_, _by_), 8, 2)
        pygame.draw.line(screen, (255, 255, 255), (_bx_ - 3, _by_ - 3), (_bx_ + 3, _by_ + 3), 2)
        pygame.draw.line(screen, (255, 255, 255), (_bx_ - 3, _by_ + 3), (_bx_ + 3, _by_ - 3), 2)
        _rally_click_spots.append((_bx_, _by_, 12, "forage"))
    # Highlight selected leaf and leaves being fetched
    _pulse = int(180 + 60 * math.sin(pygame.time.get_ticks() * 0.010))
    if selected_leaf is not None and selected_leaf in leaves:
        _slx, _sly = int(selected_leaf.x - cam_x), int(selected_leaf.y - cam_y)
        pygame.draw.circle(screen, (100, _pulse, 100), (_slx, _sly), LEAF_RADIUS + 5, 2)
        pygame.draw.circle(screen, (200, 255, 200), (_slx, _sly), LEAF_RADIUS + 7, 1)
    for a in ants:
        if a.alive and a.role in ("leaf_cutter","aphid_farmer") and a.state == "lc_fetching":
            _tgt = getattr(a, '_lc_target_leaf', None)
            if _tgt is not None and _tgt in leaves:
                pygame.draw.circle(screen, (100, _pulse, 100),
                                   (int(_tgt.x - cam_x), int(_tgt.y - cam_y)), LEAF_RADIUS + 5, 2)
                pygame.draw.circle(screen, (200, 255, 200),
                                   (int(_tgt.x - cam_x), int(_tgt.y - cam_y)), LEAF_RADIUS + 7, 1)
    for _eh in enemy_anthills: _eh.draw(screen)
    for h in anthills: h.draw(screen)
    for _qa in queen_ants: _qa.draw(screen)
    for _ea in enemy_ants:
        _eax = _ea.pos.x - cam_x; _eay = _ea.pos.y - cam_y
        if -20 <= _eax <= SCREEN_WIDTH+20 and -20 <= _eay <= PLAY_H+20:
            _ea.draw(screen)
    # Cull off-screen ants before draw call — avoids function call overhead
    for a in ants:
        _ax = a.pos.x - cam_x; _ay = a.pos.y - cam_y
        if -20 <= _ax <= SCREEN_WIDTH+20 and -20 <= _ay <= PLAY_H+20:
            a.draw(screen)
    # Selection highlight drawn AFTER ants so it renders on top
    if selected_leaf_cutter is not None and selected_leaf_cutter.alive:
        _slc = selected_leaf_cutter
        _pulse = int(180 + 60 * math.sin(pygame.time.get_ticks() * 0.008))
        _base_r = 22 if _slc.role == "aphid_farmer" else 18
        _glow_s = (_base_r + 12) * 2
        if not hasattr(pygame, '_lc_glow') or pygame._lc_glow.get_size() != (_glow_s, _glow_s):
            pygame._lc_glow = pygame.Surface((_glow_s, _glow_s), pygame.SRCALPHA)
        _glow = pygame._lc_glow; _glow.fill((0,0,0,0))
        pygame.draw.circle(_glow, (80, 255, 80, 60), (_glow_s//2, _glow_s//2), _base_r + 10)
        screen.blit(_glow, (int(_slc.pos.x - cam_x) - _glow_s//2, int(_slc.pos.y - cam_y) - _glow_s//2))
        pygame.draw.circle(screen, (80, _pulse, 80), (int(_slc.pos.x - cam_x), int(_slc.pos.y - cam_y)), _base_r, 2)
        pygame.draw.circle(screen, (200, 255, 200), (int(_slc.pos.x - cam_x), int(_slc.pos.y - cam_y)), _base_r + 2, 1)
    for da in dead_ants:
        if not game_over and not game_paused:
            if not fast_graphics or pygame._frame_counter % 2 == 0:
                da.death_timer += 2 if fast_graphics else 1
        _dax = da.pos.x - cam_x; _day = da.pos.y - cam_y
        if -20 <= _dax <= SCREEN_WIDTH+20 and -20 <= _day <= PLAY_H+20:
            draw_dead_ant(screen, da)
    for b in beetles:       b.draw(screen)
    for c in caterpillars:  c.draw(screen)
    for lz in lizards:      lz.draw(screen)
    for bird in birds:      bird.draw(screen)

    # ------------------
    # State Overlays
    # ------------------

    # --- Developer Mode setup screen ---
    if dev_mode_screen:
        screen.blit(_pause_overlay, (0, 0))
        title = font_huge.render("Developer Mode", True, (180, 255, 180))
        screen.blit(title, (SCREEN_WIDTH//2 - title.get_width()//2, 120))

        _DEV_DIFF_NAMES = ["1 — Beginner", "2 — Normal", "3 — Hard", "4 — Extreme"]
        _field_labels = ["Starting Food:", "Starting Threat Level:", "Difficulty (1-4):", "Starting Leaves:"]
        _field_rects = _DEV_FIELD_RECTS
        # Input box is the bottom 36px of each 58px clickable rect
        _field_box_rects = [pygame.Rect(r.x, r.y + 22, r.width, 36) for r in _field_rects]
        _hints = ["e.g. 500", "e.g. 3  (higher = harder start)", "1=Beginner  2=Normal  3=Hard  4=Extreme", "e.g. 10"]
        _mp = pygame.mouse.get_pos()
        for fi, (lbl, rect, box, hint) in enumerate(zip(_field_labels, _field_rects, _field_box_rects, _hints)):
            lbl_s = font.render(lbl, True, (220, 220, 220))
            screen.blit(lbl_s, (box.x, box.y - 22))
            border_col = (120, 220, 120) if fi == dev_active_field else (160, 160, 160)
            pygame.draw.rect(screen, (30, 30, 30), box, border_radius=4)
            pygame.draw.rect(screen, border_col, box, 2, border_radius=4)
            val_s = font.render(dev_fields[fi] + ("|" if fi == dev_active_field and (pygame.time.get_ticks()//500)%2==0 else ""), True, (255, 255, 255))
            screen.blit(val_s, (box.x + 8, box.y + 9))
            hint_s = font_small.render(hint, True, (140, 140, 140))
            screen.blit(hint_s, (box.x, box.y + 42))

        # Launch button
        _launch_rect = pygame.Rect(SCREEN_WIDTH//2 - 130, 570, 260, 50)
        _lhover = _launch_rect.collidepoint(_mp)
        pygame.draw.rect(screen, (0, 160, 80) if _lhover else (0, 120, 60), _launch_rect, border_radius=8)
        pygame.draw.rect(screen, (255,255,255), _launch_rect, 2, border_radius=8)
        ls = font_medium.render("Launch", True, (255,255,255))
        screen.blit(ls, (_launch_rect.centerx - ls.get_width()//2, _launch_rect.centery - ls.get_height()//2))

        # Back button
        _back_rect = pygame.Rect(SCREEN_WIDTH//2 - 130, 630, 120, 40)
        _bhover = _back_rect.collidepoint(_mp)
        pygame.draw.rect(screen, (100,100,100) if _bhover else (70,70,70), _back_rect, border_radius=6)
        pygame.draw.rect(screen, (200,200,200), _back_rect, 2, border_radius=6)
        bs = font_small.render("← Back", True, (220,220,220))
        screen.blit(bs, (_back_rect.centerx - bs.get_width()//2, _back_rect.centery - bs.get_height()//2))

        hint_tab = font_small.render("Tab to switch fields   Enter to launch   Esc to go back", True, (120,120,120))
        screen.blit(hint_tab, (SCREEN_WIDTH//2 - hint_tab.get_width()//2, 685))
        # Enemy anthill toggle — sits to the right of the Launch button
        _eah_rect_dev = pygame.Rect(SCREEN_WIDTH//2 + 140, 570, 220, 50)
        _eah_dev_hover = _eah_rect_dev.collidepoint(_mp)
        _eah_dev_col = (160, 60, 160) if enemy_anthill_enabled else (70, 70, 70)
        if _eah_dev_hover: _eah_dev_col = tuple(min(255,c+30) for c in _eah_dev_col)
        pygame.draw.rect(screen, _eah_dev_col, _eah_rect_dev, border_radius=8)
        pygame.draw.rect(screen, (200,180,200) if enemy_anthill_enabled else (160,160,160), _eah_rect_dev, 2, border_radius=8)
        _eah_dev_lbl = font_small.render(
            f"Enemy Anthill: {'On' if enemy_anthill_enabled else 'Off'}", True, (255,255,255))
        screen.blit(_eah_dev_lbl, (_eah_rect_dev.centerx - _eah_dev_lbl.get_width()//2,
                                   _eah_rect_dev.centery - _eah_dev_lbl.get_height()//2))

    # --- Difficulty selection screen (shown at start and after reset) ---
    elif choosing_difficulty:
        screen.blit(_pause_overlay, (0, 0))  # reuse pause overlay for difficulty screen bg

        title_surf = font_huge.render("Select Difficulty", True, (255, 255, 200))
        screen.blit(title_surf, (SCREEN_WIDTH//2 - title_surf.get_width()//2, 170))

        options = [
            ("Beginner",  "Easy tutorial for first time players",  ( 60, 180,  60)),
            ("Normal",    "Standard threat progression",   ( 80, 140, 220)),
            ("Hard",      "Faster threat progression",     (220, 150,  30)),
            ("Extreme",    "Wild threat progression",       (220,  50,  50)),
        ]
        btn_w, btn_h = 260, 60
        cx_d = SCREEN_WIDTH // 2
        mp = pygame.mouse.get_pos()
        for i, (label, desc, col) in enumerate(options):
            btn_rect = pygame.Rect(cx_d - btn_w//2, 280 + i * 90, btn_w, btn_h)
            hover = btn_rect.collidepoint(mp)
            bg_col = tuple(min(255, c + 40) for c in col) if hover else col
            pygame.draw.rect(screen, bg_col, btn_rect, border_radius=8)
            pygame.draw.rect(screen, (255, 255, 255), btn_rect, 2, border_radius=8)
            lbl_surf = font_medium.render(label, True, (255, 255, 255))
            screen.blit(lbl_surf, (btn_rect.centerx - lbl_surf.get_width()//2,
                                   btn_rect.centery - lbl_surf.get_height() - 2))
            desc_surf = font_small.render(desc, True, (220, 220, 220))
            screen.blit(desc_surf, (btn_rect.centerx - desc_surf.get_width()//2,
                                    btn_rect.centery + 2))

        # Enemy anthill toggle button (hidden; see SHOW_HOME_ENEMY_ANTHILL_TOGGLE)
        if SHOW_HOME_ENEMY_ANTHILL_TOGGLE:
            _eah_rect = pygame.Rect(cx_d - 160, 660, 320, 40)
            _eah_hover = _eah_rect.collidepoint(mp)
            _eah_on = enemy_anthill_enabled
            _eah_col = (160, 60, 160) if _eah_on else (70, 70, 70)
            if _eah_hover: _eah_col = tuple(min(255,c+30) for c in _eah_col)
            pygame.draw.rect(screen, _eah_col, _eah_rect, border_radius=8)
            pygame.draw.rect(screen, (200, 180, 200) if _eah_on else (160,160,160), _eah_rect, 2, border_radius=8)
            _eah_lbl = font_small.render(
                f"Enemy Anthill: {'On' if _eah_on else 'Off'}", True, (255, 255, 255))
            screen.blit(_eah_lbl, (_eah_rect.centerx - _eah_lbl.get_width()//2,
                                   _eah_rect.centery - _eah_lbl.get_height()//2))

        # Version number — lower left corner
        _ver_surf = font_small.render(f"Version {GAME_VERSION} ({GAME_VERSION_DATE})", True, (200, 215, 230))
        screen.blit(_ver_surf, (20, PLAY_H - 33 - _ver_surf.get_height()//2))

        # Full screen button — left of About
        _fs_btn = pygame.Rect(SCREEN_WIDTH - 250, PLAY_H - 50, 120, 34)
        _fs_col = (80, 100, 130) if not _fs_btn.collidepoint(mp) else (110, 140, 180)
        pygame.draw.rect(screen, _fs_col, _fs_btn, border_radius=6)
        pygame.draw.rect(screen, (180, 200, 220), _fs_btn, 1, border_radius=6)
        _fs_lbl = font_small.render("Windowed" if is_fullscreen else "Full Screen", True, (255, 255, 255))
        screen.blit(_fs_lbl, (_fs_btn.centerx - _fs_lbl.get_width()//2, _fs_btn.centery - _fs_lbl.get_height()//2))

        # About button — lower right corner
        _about_btn = pygame.Rect(SCREEN_WIDTH - 120, PLAY_H - 50, 100, 34)
        _about_hover = _about_btn.collidepoint(mp)
        _about_col = (80, 100, 130) if not _about_hover else (110, 140, 180)
        pygame.draw.rect(screen, _about_col, _about_btn, border_radius=6)
        pygame.draw.rect(screen, (180, 200, 220), _about_btn, 1, border_radius=6)
        _about_lbl = font_small.render("About", True, (255, 255, 255))
        screen.blit(_about_lbl, (_about_btn.centerx - _about_lbl.get_width()//2,
                                  _about_btn.centery - _about_lbl.get_height()//2))

        # About overlay — scrollable README display
        if show_about:
            _ov_w, _ov_h = 860, 620
            _ov_x = SCREEN_WIDTH // 2 - _ov_w // 2
            _ov_y = PLAY_H // 2 - _ov_h // 2
            if not hasattr(pygame, "_about_surf") or pygame._about_surf.get_size() != (_ov_w, _ov_h):
                pygame._about_surf = pygame.Surface((_ov_w, _ov_h), pygame.SRCALPHA)
            _ov_surf = pygame._about_surf
            _ov_surf.fill((20, 20, 35, 230))
            screen.blit(_ov_surf, (_ov_x, _ov_y))
            pygame.draw.rect(screen, (120, 160, 200), (_ov_x, _ov_y, _ov_w, _ov_h), 2, border_radius=10)
            # Title bar
            _ov_title = font_medium.render("About BelligerAnt", True, (200, 230, 255))
            screen.blit(_ov_title, (_ov_x + _ov_w // 2 - _ov_title.get_width() // 2, _ov_y + 12))
            _close_lbl = font_small.render("[ Esc to close ]", True, (160, 180, 200))
            screen.blit(_close_lbl, (_ov_x + _ov_w - _close_lbl.get_width() - 12, _ov_y + 16))
            pygame.draw.line(screen, (80, 110, 150), (_ov_x + 10, _ov_y + 44), (_ov_x + _ov_w - 10, _ov_y + 44))
            # Clipping region for scrollable text
            _txt_area = pygame.Rect(_ov_x + 16, _ov_y + 50, _ov_w - 32, _ov_h - 60)
            _readme_lines = [   # kept in step with README.txt
                '================================================================',
                '  BELLIGERANT -- README',
                '================================================================',
                '',
                'ATTRIBUTION',
                '--------------',
                'Version 2.0.1 (22 December 2026)',
                'This game was developed by Daniel Graves (danielrgraves@gmail.com)',
                'and Beth Moore-Graves.',
                'We used AI to help develop the game.',
                'Thank you Claude (Anthropic; models= Sonnet 4.6, Opus 5.5 Medium and',
                'Opus 5.6 Medium, paid Pro plan), Gemini (Google; model= 3 Pro, paid',
                'plan), and Suno (Suno; paid Pro plan).',
                'The goal is to distribute the game as Free and Open-Source.',
                'Feel free to modify and expand the game, but keep it in the',
                'Free and Open-Source spirit.',
                'The game is distributed under the MIT License (see license.txt).',
                'Get the latest version on GitHub:',
                '  https://github.com/danielrussellgraves/BelligerAnt',
                '',
                '================================================================',
                '  HOW TO INSTALL AND LAUNCH (Mac)',
                '================================================================',
                '',
                'STEP 1 -- Install Python',
                '------------------------',
                "If you don't already have it, download Python 3.13 (macOS",
                'installer) from:',
                '  https://www.python.org/downloads/macos/',
                "Python 3.9 to 3.13 all work. Pygame can't be installed the normal",
                'way on Python 3.14 or newer yet -- see Step 2 if that is what you',
                'have.',
                '',
                'STEP 2 -- Install pygame',
                '------------------------',
                'Open Terminal (search "Terminal" in Spotlight) and run:',
                '  python3 -m pip install pygame',
                'On Python 3.14 or newer, run this instead (pygame-ce is a',
                'compatible version of pygame; install one or the other, not both):',
                '  python3 -m pip install pygame-ce',
                'To see which Python you have, run:  python3 --version',
                '',
                'STEP 3 -- Make play.command double-clickable (one time only)',
                '------------------------------------------------------------',
                '  1. Open Terminal (search "Terminal" in Spotlight).',
                '  2. Type or paste:   chmod +x',
                '     then press the SPACE bar once (there must be a space',
                '     after the x).',
                '  3. Drag the play.command file from its folder in Finder into',
                '     the Terminal window. Its full path is typed in for you.',
                '     The line now looks something like:',
                '       chmod +x /Users/you/Downloads/BelligerAnt/play.command',
                '  4. Press Enter.',
                '  5. Type or paste:   xattr -d com.apple.quarantine',
                '     then press the SPACE bar once.',
                '  6. Drag play.command into the Terminal window again.',
                '     The line now looks something like:',
                '       xattr -d com.apple.quarantine /Users/you/.../play.command',
                '  7. Press Enter. (If it says "No such xattr", that is fine --',
                '     the file was never quarantined.)',
                '  8. Now you can double-click the play.command icon in Finder',
                '     and the game should open.',
                '  9. If macOS still blocks it, open System Settings -> Privacy &',
                '     Security, scroll down to Security and click Open Anyway.',
                '     (On macOS 14 or older you can also right-click play.command',
                '     and choose Open.)',
                '',
                'STEP 4 -- Launch the game',
                '-------------------------',
                'Double-click play.command to start the game.',
                '',
                'FALLBACK METHOD (always works):',
                '  1. Open Terminal',
                '  2. Type:  bash  (with a space after "bash")',
                '  3. Drag play.command into the Terminal window',
                '  4. Press Enter',
                '',
                '================================================================',
                '  FILES',
                '================================================================',
                '  main.py                     -- the game',
                '  play.command                -- launch script (Mac)',
                '  main_ant_theme.mp3          -- background music (base)',
                '  variation_main_theme_1.mp3  -- background music (base variation 1)',
                '  variation_main_theme_2.mp3  -- background music (base variation 2)',
                '  Ant_Hill_Panic.mp3          -- background music (enemies present)',
                '  Ant_Hill_Panic_2.mp3        -- background music (enemies, alternate)',
                '  Lizard_Theme.mp3            -- background music (lizard)',
                '  Junco_theme.mp3             -- background music (bird visit)',
                '  README.txt                  -- this file',
                '  license.txt                 -- MIT License',
                '',
                'The game also writes these files:',
                '  ~/.belligerant_settings.json -- your saved settings',
                '  ~/.belligerant_records.json  -- best run on each difficulty',
                '  belligerant_crash.log        -- only if the game crashes',
                '                                  (in the game folder)',
                '',
                '================================================================',
                '',
                'ABOUT THE GAME',
                '--------------',
                'BelligerAnt is a real-time strategy game where you build and',
                'manage an ant colony, gathering food to grow your forces while',
                'defending against increasingly dangerous enemies.',
                '',
                'Place your anthill, then recruit Foragers to collect food and',
                'Guards to fight off invaders. As your ants gain experience',
                'they evolve into more powerful forms -- unlock the advancement',
                'tree to branch into specialised roles like Fire Ants, Soldiers,',
                'Undertakers, Scavengers, Leaf-Cutters, Aphid Farmers, and more.',
                '',
                'Enemies include Beetles, Caterpillars, the fearsome Lizard',
                'boss, rival enemy ant colonies that appear as the threat grows,',
                'and, very late in the game, Antlions. Large junco birds may also',
                'visit in the later game and clean up the dead.',
                '',
                'Every game the map looks a little different, with irregular',
                'sandy patches breaking up the grass (they are just scenery).',
                '',
                '',
                'HOW TO WIN',
                '----------',
                'Claim TERRITORY: hold 35% of the map for 60 seconds in a row.',
                '',
                '  - Your territory is shown in the top bar (Territory: N%) and',
                '    shaded on the minimap.',
                '  - Each anthill claims a circle around it, each highway claims',
                '    a strip along it, and with 3 or more anthills the land',
                '    between your outermost anthills counts too.',
                '  - To grow it: destroy enemy anthills, send Queens to found new',
                '    nests on their ruins, and let the highways link them up.',
                '  - Each living enemy anthill inside your territory cuts out a',
                '    circle covering 10% of the map until you destroy it.',
                '  - At 35% a TERRITORY panel (top left) fills over 60 seconds.',
                '    Drop below 35% and it starts again.',
                '  - When it fills, the Victory screen shows your stats. Choose',
                '    Accept Victory (records the win and returns to the start',
                '    screen) or Keep Playing.',
                '',
                'You lose when your last anthill is destroyed or all of your ants',
                'are dead. If you chose Keep Playing and later lose, the end screen',
                'notes you had already won. Either way, the end screen shows your',
                'stats and your best score on that difficulty.',
                '',
                '',
                'CONTROLS',
                '--------',
                'Starting out',
                '- Select a difficulty on the launch screen to start',
                '- Click "About" (lower-right of launch screen) to read this file',
                '- Click "Hill" to enter build mode, then click the play area',
                '  to place your anthill (costs 5 food). The glowing patch on',
                '  the minimap marks the richest food area at the start.',
                '',
                'Recruiting ants',
                '- Click "Forager" or press F to spawn forager ants (4 food each)',
                '- Click "Guard" or press G to spawn guard ants (6 food each)',
                '- Having 100+ food spawns 2 ants per click/keypress',
                '- Having 500+ food spawns 5 ants per click/keypress',
                '- Having 1000+ food spawns 10 ants per click/keypress',
                '- Shift+click Forager or Guard to auto-buy that ant every 3',
                '  seconds whenever food allows (gold outline); shift+click',
                '  again to stop',
                '- Click advancement tree icons to toggle evolution paths on/off',
                '  (green = on, red = off); hover to see unit descriptions',
                '',
                'Rally (button above Guard)',
                '- Click Rally, then click a target. Roughly half your free',
                '  guard-class ants answer:',
                '  - Open ground: guards gather there for 30 seconds',
                '  - On or near an enemy creature: guards hunt it until it dies',
                '    (red ring)',
                '  - An enemy anthill: siege -- guards attack it until it falls',
                '    (magenta ring)',
                '  - One of your anthills: defend -- guards patrol around it',
                '    until it has been safe for 10 seconds',
                '- Rallies and hunts keep pulling in free guards within a short',
                '  range every few seconds; sieges and defences recruit from',
                '  much farther away',
                '- Rally charges stack up to 3. The Rally button turns a deeper',
                '  blue the more charges are ready; each charge refills in 30',
                '  seconds. Up to 3 rallies can be active at once.',
                '- Click the small circled x next to a rally marker or ring to',
                '  call that order off. Right-click calls off your newest rally',
                '  (or cancels placement, if you are placing something).',
                '',
                'Forage (button above Forager)',
                '- Click Forage, then click the map: half your foragers head',
                '  there for 30 seconds (15-second cooldown). Free foragers that',
                '  come within a short range keep joining while it is up.',
                '- Click the small circled x by the green marker to cancel it.',
                '',
                'Fighting',
                '- Guards near an anthill under attack rush to defend it',
                '- Click an anthill that is under attack to rally guards to it at',
                '  once (no need to press Rally first; uses one Rally charge)',
                '- Enemy ants are tough -- one guard alone loses. A guard that',
                '  engages an enemy ant calls free guards nearby to swarm it,',
                '  so keep your guards together.',
                '',
                'Leaves',
                '- Click a leaf on the map to send a Leaf-Cutter ant to fetch it',
                '  (keep clicking different leaves to queue multiple retrievals)',
                '- Click a carrying ant to tell it where to place the leaf',
                '- Bring Leaves Home (toggle button): when on, a Leaf-Cutter',
                '  carries each leaf you send it for straight back to the anthill',
                '  instead of waiting for you to say where to put it',
                '',
                'Game and settings',
                '- Press P or click the Pause button to pause / resume; the',
                '  pause screen shows a quick list of controls',
                '- Press M to toggle music on/off; SFX and Music can be toggled',
                '  independently with their buttons',
                '- Esc cancels Hill/Rally/Forage/Queen/Aphid Farm placement,',
                '  closes About, and leaves full screen',
                '- Use the Pheromone Trail sliders to tune how foragers follow',
                '  scent trails',
                '- Your settings (SFX, Music, Edge Scroll, graphics mode, full',
                '  screen and the pheromone sliders) are remembered next time',
                '',
                'On-screen information (top left)',
                '- GRACE PERIOD bar: starts when you place your first anthill;',
                '  enemies start coming once it is full',
                '- ENEMY ANTHILL / LIZARD INCOMING bar: fills over the last 10',
                '  seconds before one arrives',
                '- Anthill under attack alerts, siege progress (click a siege',
                '  panel to jump to it) and the territory hold',
                '- Short messages about what is happening in your colony',
                '- Rally and forage markers show a small bar of their time left',
                '',
                '',
                'MAP & CAMERA',
                '------------',
                'The map is larger than the screen. Scroll to explore:',
                '- Use the arrow keys (fast scrolling)',
                '- Press Tab to jump between your anthills',
                '- Click and drag the minimap (top-right corner) to jump anywhere',
                '- Move the mouse to the screen edge (if Edge Scroll is enabled',
                '  with the Edge Scroll toolbar button)',
                '- When an anthill off screen is attacked, a red arrow appears at',
                '  the screen edge; click it to jump there',
                '- The minimap shows your ants, enemies, anthills, rallies,',
                '  enemy anthills and your territory',
                '- Full screen: Cmd+Ctrl+F (or F11, or Option+Enter), the green',
                '  window button, or the Full Screen button on the start screen;',
                '  Esc returns to a window',
                '',
                '',
                'GRAPHICS',
                '--------',
                '- Best Graphics draws everything in full detail',
                '- Fast Graphics draws simpler ants and skips the scent trails,',
                '  and updates ants in turn to keep big colonies smooth. The',
                '  game plays the same either way.',
                '- If the frame rate stays low for a while in a big game, the',
                '  game offers to switch to Fast Graphics (at most twice a game)',
                '',
                '',
                'DIFFICULTY',
                '----------',
                '- Beginner  -- slower threat progression, a 3-minute grace period,',
                '               30 food instead of 5 to start with, and tips',
                '               that walk you through the game',
                '- Normal    -- standard threat progression, 45-second grace period',
                '- Hard      -- faster threat progression, 34-second grace period',
                '- Extreme   -- very fast threat progression, 34-second grace period',
                '',
                'The threat level rises over time once the grace period ends.',
                'Beetles and caterpillars come first, then enemy anthills',
                '(from threat 4.0) and lizards (from threat 5.0). Antlions turn up',
                'much later, in long games.',
                '',
                '',
                'ANTHILL HEALTH',
                '--------------',
                'Your anthill can take damage from enemy ants. A health bar',
                'appears above it when damaged. If it reaches zero:',
                '',
                '  - If you have multiple anthills, the destroyed one converts',
                '    into a new enemy anthill (at full strength!) and the game',
                '    continues. Destroy it and send a Queen to recapture it.',
                '  - If it was your only anthill, the game ends immediately.',
                '',
                'The game also ends if every one of your ants dies.',
                '',
                'Enemy ants aggressively target your anthill -- keep guards',
                'near your nest, and click your anthill while it is under attack',
                'to rally guards to it.',
                '',
                '',
                'ADVANCEMENT TREE',
                '----------------',
                'Ants evolve after gaining experience (deliveries or kills).',
                'Advancing costs food. Click an icon in the toolbar to switch a',
                'role on (green) or off (red).',
                '',
                'The Scavenger, Leaf-Cutter, Undertaker and Poison Ant branches',
                'start switched off (so does Scout in Beginner), so turn on the',
                'ones you want. When several branches are on, your ants split',
                'between them.',
                '',
                'The paths are:',
                '',
                '  Forager -> Scout -> Carrier -> Porter -> Hauler',
                '                   -> Scavenger -> Harvester',
                '                   -> Leaf-Cutter -> Aphid Farmer',
                '  Guard   -> Fire Ant -> Soldier -> Major Soldier -> Super Major',
                '          -> Undertaker -> Gravekeeper -> Necrophorist',
                '          -> Poison Ant',
                '',
                'Key units:',
                '  Forager      -- collects food from the map',
                '  Scout        -- faster forager; carries more',
                '  Carrier      -- heavy hauler; carries a lot of food',
                '  Porter       -- carries large loads of food',
                '  Hauler       -- elite food carrier; carries the most',
                '  Scavenger    -- collects dead enemy bodies for food',
                '  Harvester    -- faster scavenger; collects dead enemies',
                '  Leaf-Cutter  -- retrieves fallen leaves; leads to Aphid Farmer',
                '  Aphid Farmer -- lets you build Aphid Farms and tends them for',
                '                  passive food income',
                '  Guard        -- basic fighter',
                '  Fire Ant     -- tougher, harder-hitting fighter (all fighters',
                '                  slowly regenerate health)',
                '  Soldier      -- heavy fighter; high health',
                '  Major Soldier -- advanced fighter; very high health and damage',
                "  Super Major  -- elite fighter; the colony's mightiest warrior",
                '  Poison Ant   -- attacks twice as fast as other fighters and',
                '                  releases a huge venom burst when it dies,',
                '                  hurting every enemy nearby -- deadly to large',
                '                  predators and enemy anthills',
                '  Undertaker   -- removes dead ant bodies (toxic to living ants)',
                '  Gravekeeper  -- faster undertaker',
                '  Necrophorist -- fastest undertaker; keeps the field clear',
                '',
                '',
                'DEAD ANT TOXICITY',
                '-----------------',
                'Dead ant bodies emit a toxic aura after a few seconds. Living',
                'ants that walk through the aura take continuous damage. In large',
                'battles, piles of corpses can become a serious hazard. Invest in',
                'Undertaker-line ants to remove bodies quickly -- they are immune',
                'to the toxic aura and carry bodies to a safe drop zone. Bodies',
                "lying right on top of an anthill don't harm anyone.",
                '',
                '',
                'THE APHID FARM',
                '--------------',
                'Switch on Leaf-Cutter and Aphid Farmer in the advancement tree',
                'and bring leaves home. Once you have an Aphid Farmer, spend 500',
                'food + 4 leaves to place an Aphid Farm on the map (use the button',
                'below Forager). The farm passively generates food as long as at',
                'least one Aphid Farmer is alive.',
                '',
                'When placing, the area within 100px of any anthill (yours,',
                'enemy or a defeated mound) and the space around existing aphid',
                "farms (farms can't overlap) are invalid, shown as red-outlined",
                'grey zones. Place it in clear ground.',
                '',
                '',
                'HIGHWAYS',
                '--------',
                'Once you have two or more anthills, worn dirt highways link',
                'them into a branching network:',
                '  - new anthills branch off the nearest road at a junction',
                '  - a perimeter road runs around the outside of the colony',
                '  - diagonal roads cut across large open spaces inside it',
                '  - a direct road is added where the network would be a long',
                '    detour',
                'Your ants travel 2.8x faster on highways and use them whenever',
                'that gets them somewhere sooner -- rallies, forage trips, food',
                'carriers heading home (sometimes to a farther anthill), and',
                'Queens. The network is rebuilt whenever you gain or lose an',
                'anthill.',
                '',
                '',
                'THE QUEEN ANT',
                '-------------',
                'When you destroy an enemy anthill, its mound can be claimed.',
                'Click Queen (2000 food), then click the defeated anthill you',
                'want her to claim (it pulses gold); click Queen again to cancel.',
                'She walks there, riding your highways when that is quicker,',
                'and converts it into a new player anthill.',
                '',
                '  - The Queen has the same health as a Forager -- she is',
                '    very vulnerable while walking. Clear the path first!',
                '  - If she is killed, the site remains available and you',
                '    can spend 2000 food to send another Queen.',
                '  - Once converted, new ants appear at any of your anthills',
                '    (picked at random), and the new nest joins your highways and',
                '    territory.',
                '',
                '',
                'NAME YOUR COLONY',
                '----------------',
                'Double-click any of your anthills to name it (not while it is',
                'under attack: clicking it then defends it). Type a name and',
                'press Enter or Escape when done, or click anywhere on the',
                'map to dismiss. Names appear above the anthill on the map.',
                '',
                '',
                'MUSIC',
                '-----',
                '- Main Ant Theme / Variations 1 & 2 -- rotate during calm play',
                '- Ant Hill Panic 1 & 2 -- alternate with the calm tracks while',
                '  enemies are present',
                '- Lizard Theme -- plays when a Lizard is incoming or alive',
                '- Junco Theme -- plays while a bird is visiting the field',
                '',
                'Music keeps playing while the game is paused and on the end',
                'screens. Toggle it on/off with the M key.',
                '',
                '',
                'THE BIRD',
                '--------',
                'From threat 5.0, once enough bodies are lying around, a large',
                'dark-eyed junco may visit the field. It will:',
                '  - Hop from body to body, eating dead ants, beetles and',
                '    caterpillars',
                '  - Scare away nearby ants, beetles, caterpillars and enemy ants',
                '  - Leave on its own after a short visit',
                'The bird has unlimited health and cannot be fought. It plays',
                'its own music track while on the field.',
                '',
                '',
                'THE LIZARD',
                '----------',
                'A large lizard appears from threat 5.0. It is a powerful boss',
                'enemy that:',
                '  - Moves slowly but deals heavy damage on contact',
                '  - Eats your ants, beetles and enemy ants',
                '  - Has a large health pool that grows with the threat level',
                '  - Is particularly vulnerable to Poison Ant death bursts',
                '  - Drops a large food reward when killed (collected by',
                '    Scavengers)',
                '',
                'Rally, then click the lizard, to hunt it with many guards at',
                'once. Multiple lizards can appear at very high threat levels.',
                '',
                '',
                'THE ANTLION',
                '-----------',
                'Very late in a long game (about 13 minutes after threat 3.0)',
                'antlions start digging sandy pits around the map. An antlion:',
                '  - Stays in its pit, pulling in any of your ants that come close',
                '    and biting those that reach the middle',
                '  - Gets tougher and digs a wider pit the higher the threat is',
                '  - Stays until it is killed, and leaves no body to collect',
                '',
                'Rally, then click the pit, to send guards to hunt it.',
                '',
                '',
                'THE ENEMY ANTHILL',
                '-----------------',
                'Rival ant colonies appear as the threat grows: the first a',
                'while after threat 4.0, then more at regular threat steps,',
                'placed well away from your anthills. A warning bar fills over',
                'the last 10 seconds before each one arrives.',
                '',
                '  - Enemy ants are tough, regenerate health, and aggressively',
                '    hunt your ants and anthills',
                '  - Each enemy anthill keeps sending out enemy ants until it',
                '    is destroyed; the mound remains and can be claimed with a',
                '    Queen',
                '  - Enemy ants flee from birds',
                '  - Dead enemy bodies yield food (collected by Scavengers)',
                '    -- larger, stronger enemies drop more food',
                '',
                'Rally, then click an enemy anthill, to lay siege: your rallied',
                'guards focus the anthill until it falls (more keep joining from',
                'far away), while guards near home defend your own anthills.',
                'Poison Ant death bursts also damage enemy anthills.',
                '',
                '',
                'DEVELOPER MODE',
                '--------------',
                'For testing, or just for fun: type  dev  on the launch screen to',
                'choose your starting food, threat level, difficulty and leaves.',
                "Developer games don't count toward your best scores. While",
                'playing one, type a command and press Enter:',
                '  hill  -- then click the map to place an enemy anthill there',
                '           (also turns enemy anthills on if they were off)',
                '  queen -- then click any enemy anthill to send it a free Queen',
                '  all   -- spawn 5 of every kind of ant',
                '  road  -- turn the anthill highways on or off',
                '  horde -- turn a limit on enemy ants on or off (off at the start,',
                '           so enemy anthills keep spawning without limit)',
                'You can also click a tree icon for Forager or Guard, or',
                'double-click any other, to spawn that ant.',
                '',
                '',
                '================================================================',
                '  THIRD-PARTY LIBRARIES & LICENCES',
                '================================================================',
                '',
                'This game uses the following open-source libraries:',
                '',
                'Pygame 2.x (or pygame-ce)',
                '  Role: Game engine -- display, input, audio, and clock.',
                '  Licence: GNU Lesser General Public Licence v2.1 (LGPL-2.1)',
                '  Source: https://www.pygame.org',
                '',
                'Python Standard Library (including math, random, array and json)',
                '  Role: Mathematics, random number generation, memory-efficient',
                '  arrays, file path handling, and saving settings and records.',
                '  Licence: Python Software Foundation Licence (PSF-2.0)',
                '  Source: https://www.python.org',
                '',
                'numpy (optional)',
                '  Role: Speeds up drawing the pheromone trails. The game works',
                '  the same without it.',
                '  Licence: BSD 3-Clause',
                '  Source: https://numpy.org',
                '  Install (optional): python3 -m pip install numpy',
                '',
                'mutagen (optional)',
                '  Role: Reads the duration of the bird music track so it starts',
                '  at a random position. Falls back gracefully if not installed.',
                '  Licence: GNU General Public Licence v2 (GPL-2.0)',
                '  Source: https://mutagen.readthedocs.io',
                '  Install (optional): python3 -m pip install mutagen',
                '',
                '',
                'IF THE GAME CRASHES',
                '-------------------',
                'The error is saved to belligerant_crash.log in the game folder',
                '(next to main.py). Please send that file to',
                'danielrgraves@gmail.com.',
            ]
            _line_h = font_small.get_height() + 2
            _clip_old = screen.get_clip()
            screen.set_clip(_txt_area)
            for _li, _ln in enumerate(_readme_lines):
                _ly = _ov_y + 52 + _li * _line_h - about_scroll
                if _ly + _line_h < _txt_area.top or _ly > _txt_area.bottom:
                    continue
                _ln_col = (255, 220, 80) if _ln.startswith("==") or _ln.startswith("--") else \
                          (180, 210, 255) if _ln.endswith("-") and len(_ln) < 30 else (210, 210, 210)
                _ln_surf = font_small.render(_ln, True, _ln_col)
                screen.blit(_ln_surf, (_txt_area.x, _ly))
            screen.set_clip(_clip_old)
            # Scroll hint
            _max_scroll = max(0, len(_readme_lines) * _line_h - _txt_area.height)
            about_scroll = min(about_scroll, _max_scroll)
            if _max_scroll > 0:
                _sb_h = int(_txt_area.height * _txt_area.height / (len(_readme_lines) * _line_h))
                _sb_h = max(30, _sb_h)
                _sb_y = _txt_area.top + int(about_scroll / _max_scroll * (_txt_area.height - _sb_h))
                pygame.draw.rect(screen, (80, 110, 150), (_ov_x + _ov_w - 10, _sb_y, 6, _sb_h), border_radius=3)


    elif game_over or _victory_prompt:
        # One end screen for both: the victory prompt shows the same stats, with
        # "Accept Victory" / "Keep Playing" in place of "Play Again".
        screen.blit(_dark_overlay, (0, 0))
        if _victory_prompt:
            if _victory_preview is None:
                _victory_preview = _build_summary(save=False)
            _sm = _victory_preview
        else:
            if _summary is None:
                _summary = _build_summary()
            _sm = _summary
        _won = game_won or _victory_prompt
        _cx = SCREEN_WIDTH // 2
        go_surf    = (font_huge.render("Victory!", True, (120, 255, 150)) if _won
                      else font_huge.render("Game Over", True, (255, 50, 50)))
        score_surf = font_huge.render(f"Your score: {game_stats['score']}", True, (255, 200, 100))
        _y = 60
        screen.blit(go_surf, (_cx - go_surf.get_width() // 2, _y)); _y += go_surf.get_height() + 6
        screen.blit(score_surf, (_cx - score_surf.get_width() // 2, _y)); _y += score_surf.get_height() + 10
        if _victory_prompt:
            _won_s = font_medium.render(f"Your colony held {_territory_frac*100:.0f}% of the map for {TERRITORY_HOLD_FRAMES // 60} seconds.",
                                        True, (230, 240, 230))
            screen.blit(_won_s, (_cx - _won_s.get_width() // 2, _y)); _y += _won_s.get_height() + 8
        elif not game_won and _victory_declined and _victory_at_frames is not None:
            _vm, _vsx = divmod(int(_victory_at_frames / 60), 60)
            _won_s = font_medium.render(f"...but you had already won this game - victory earned at {_vm}:{_vsx:02d}",
                                        True, (120, 255, 150))
            screen.blit(_won_s, (_cx - _won_s.get_width() // 2, _y)); _y += _won_s.get_height() + 8
        _y += 8
        _m, _sx = divmod(_sm["secs"], 60)
        _rows = [("Result", "Victory" if _won else ("Won, then fell" if (_victory_declined and _victory_at_frames is not None) else "Defeat")),
                 ("Difficulty", _sm["diff"] + ("  (dev)" if _sm["dev"] else "")),
                 ("Time survived", f"{_m}:{_sx:02d}"),
                 ("Peak colony size", f"{_sm['peak']} ants"),
                 ("Food gathered", f"{_sm['food']}"),
                 ("Enemies defeated", f"{_sm['enemies']}"),
                 ("Enemy anthills destroyed", f"{_sm['hills_destroyed']}"),
                 ("Anthills captured", f"{_sm['captured']}"),
                 ("Peak territory", f"{game_stats.get('peak_territory', 0.0)*100:.0f}% of map"),
                 ("Ants lost", f"{_sm['lost']}")]
        _pw, _ph = 460, len(_rows) * 26 + 20
        _panel = pygame.Surface((_pw, _ph), pygame.SRCALPHA); _panel.fill((20, 20, 20, 190))
        screen.blit(_panel, (_cx - _pw // 2, _y))
        pygame.draw.rect(screen, (120, 120, 120), (_cx - _pw // 2, _y, _pw, _ph), 1, border_radius=6)
        _ry = _y + 10
        for _lbl, _val in _rows:
            _ls = font_medium.render(_lbl, True, (200, 200, 200))
            _vs = font_medium.render(_val, True, (255, 255, 255))
            screen.blit(_ls, (_cx - _pw // 2 + 20, _ry))
            screen.blit(_vs, (_cx + _pw // 2 - 20 - _vs.get_width(), _ry))
            _ry += 26
        _y += _ph + 12
        if _sm["dev"]:
            _bt = "Dev games don't count toward records"; _bc = (170, 170, 170)
        elif _sm["new_best"]:
            _bt = f"New best {_sm['diff']} score!"; _bc = (140, 255, 140)
        elif _sm["best"]:
            _bm, _bs = divmod(_sm["best"].get("time", 0), 60)
            _bt = f"Best {_sm['diff']} run: {_sm['best'].get('score', 0)} points, {_bm}:{_bs:02d}"; _bc = (255, 220, 120)
        else:
            _bt = ""; _bc = (255, 255, 255)
        if _bt:
            _bsurf = font_medium.render(_bt, True, _bc)
            screen.blit(_bsurf, (_cx - _bsurf.get_width() // 2, _y))
            _y += _bsurf.get_height()
        _mpv = pygame.mouse.get_pos()
        if _victory_prompt:
            _by0 = min(_y + 16, PLAY_H - 66)
            _acc = pygame.Rect(_cx - 250, _by0, 230, 56)
            _kp  = pygame.Rect(_cx + 20,  _by0, 230, 56)
            for _r3, _t3, _c3 in ((_acc, "Accept Victory", (0, 140, 70)), (_kp, "Keep Playing", (60, 90, 140))):
                pygame.draw.rect(screen, tuple(min(255, c + 30) for c in _c3) if _r3.collidepoint(_mpv) else _c3, _r3, border_radius=10)
                pygame.draw.rect(screen, (255, 255, 255), _r3, 2, border_radius=10)
                _ts3 = font_medium.render(_t3, True, (255, 255, 255))
                screen.blit(_ts3, (_r3.centerx - _ts3.get_width() // 2, _r3.centery - _ts3.get_height() // 2))
            _victory_btns = (_acc, _kp)
        else:
            PLAY_AGAIN_RECT.top = min(_y + 16, PLAY_H - 66)   # sits just under the summary
            _play_again_rect = PLAY_AGAIN_RECT
            _pa_hover = _play_again_rect.collidepoint(_mpv)
            pygame.draw.rect(screen, (0,160,80) if _pa_hover else (0,120,60), _play_again_rect, border_radius=10)
            pygame.draw.rect(screen, (255,255,255), _play_again_rect, 2, border_radius=10)
            _pa_surf = font_medium.render("Play Again", True, (255,255,255))
            screen.blit(_pa_surf, (_play_again_rect.centerx - _pa_surf.get_width()//2,
                                    _play_again_rect.centery - _pa_surf.get_height()//2))


    elif game_paused and not _victory_prompt:
        screen.blit(_pause_overlay, (0, 0))
        pause_surf = font_huge.render("PAUSED", True, (255, 255, 255))
        _pz_y = PLAY_H//2 - 200
        screen.blit(pause_surf, (SCREEN_WIDTH//2 - pause_surf.get_width()//2, _pz_y))
        # Controls reference (two columns)
        _pz_rows = [
            ("F  /  G",            "Spawn a Forager / Guard"),
            ("Shift + click",      "Forager or Guard: auto-buy on/off"),
            ("Rally, then click",  "Map: rally   Enemy: hunt"),
            ("",                   "Enemy anthill: siege   Your anthill: defend"),
            ("Forage, then click", "Send foragers to a spot"),
            ("Circled x",          "Cancel that rally, hunt, siege or forage"),
            ("Right-click",        "Cancel newest rally / placement"),
            ("Esc",                "Cancel placement / leave full screen"),
            ("Arrow keys",         "Scroll the map (or drag the minimap)"),
            ("Tab",                "Jump between your anthills"),
            ("P",                  "Pause / resume"),
            ("M",                  "Music on / off"),
            ("Cmd+Ctrl+F / F11",   "Full screen"),
        ]
        _pz_lh = font_notice.get_height() + 6
        _pz_w, _pz_h = 640, 44 + _pz_lh * len(_pz_rows)
        _pz_rect = pygame.Rect(SCREEN_WIDTH//2 - _pz_w//2, _pz_y + pause_surf.get_height() + 16, _pz_w, _pz_h)
        _pz_bg = pygame.Surface(_pz_rect.size, pygame.SRCALPHA); _pz_bg.fill((15, 20, 15, 215))
        screen.blit(_pz_bg, _pz_rect.topleft)
        pygame.draw.rect(screen, (150, 200, 140), _pz_rect, 2, border_radius=6)
        _pz_t = font_notice.render("Controls", True, (200, 255, 190))
        screen.blit(_pz_t, (_pz_rect.centerx - _pz_t.get_width()//2, _pz_rect.y + 10))
        for _i, (_k, _d) in enumerate(_pz_rows):
            _yy = _pz_rect.y + 38 + _i * _pz_lh
            if _k:
                _ks = font_notice.render(_k, True, (255, 220, 120))
                screen.blit(_ks, (_pz_rect.x + 215 - _ks.get_width(), _yy))
            _ds = font_notice.render(_d, True, (235, 235, 235))
            screen.blit(_ds, (_pz_rect.x + 235, _yy))

    # Confirmation modal — "Are you sure you want to reset?"
    if _confirm_reset:
        _mo_w, _mo_h = 400, 160
        _mo_x = SCREEN_WIDTH//2 - _mo_w//2
        _mo_y = PLAY_H//2 - _mo_h//2
        # Dark backdrop
        screen.blit(_pause_overlay, (0, 0))
        # Modal box
        pygame.draw.rect(screen, (30, 20, 20), (_mo_x, _mo_y, _mo_w, _mo_h))
        pygame.draw.rect(screen, (180, 60, 60), (_mo_x, _mo_y, _mo_w, _mo_h), 2)
        # Title
        _mo_t1 = font_medium.render("Reset game?", True, (255, 200, 200))
        screen.blit(_mo_t1, (_mo_x + _mo_w//2 - _mo_t1.get_width()//2, _mo_y + 18))
        # Body
        _mo_t2 = font_small.render("This will end your current game. Are you sure?", True, (200, 180, 180))
        screen.blit(_mo_t2, (_mo_x + _mo_w//2 - _mo_t2.get_width()//2, _mo_y + 52))
        # Buttons
        _yes_rect = pygame.Rect(_mo_x + 40,  _mo_y + 95, 140, 40)
        _no_rect  = pygame.Rect(_mo_x + 220, _mo_y + 95, 140, 40)
        pygame.draw.rect(screen, (180, 40, 40),  _yes_rect)
        pygame.draw.rect(screen, (50,  80, 50),  _no_rect)
        _yes_lbl = font_btn.render("Yes, reset", True, (255, 255, 255))
        _no_lbl  = font_btn.render("Cancel",     True, (255, 255, 255))
        screen.blit(_yes_lbl, (_yes_rect.centerx - _yes_lbl.get_width()//2, _yes_rect.centery - _yes_lbl.get_height()//2))
        screen.blit(_no_lbl,  (_no_rect.centerx  - _no_lbl.get_width()//2,  _no_rect.centery  - _no_lbl.get_height()//2))

    # ------------------
    # UI Rendering
    # ------------------
    # --- Minimap: small overview of the full map in top-right corner ---
    _MM_W, _MM_H = 140, 74   # minimap pixel size (proportional to MAP_W/MAP_H)
    _MM_X, _MM_Y = SCREEN_WIDTH - _MM_W - 8, 8
    if not hasattr(pygame, '_cached_mm_surf') or pygame._cached_mm_surf.get_size() != (_MM_W, _MM_H):
        pygame._cached_mm_surf = pygame.Surface((_MM_W, _MM_H), pygame.SRCALPHA)
    _mm_surf = pygame._cached_mm_surf
    # Stagger minimap dot rebuild: every frame normally, every 3 frames in fast mode
    _mm_rebuild = (not fast_graphics) or (pygame._frame_counter % 3 == 0)
    if _mm_rebuild:
        _mm_surf.fill((20, 40, 20, 180))
        # Anthill
        for ah in anthills:
            pygame.draw.circle(_mm_surf, (180, 120, 60),
                               (int(ah.pos.x/MAP_W*_MM_W), int(ah.pos.y/MAP_H*_MM_H)), 3)
        # Ants (dots)
        for _a in ants:
            if _a.alive:
                pygame.draw.circle(_mm_surf, (80, 200, 80),
                                   (int(_a.pos.x/MAP_W*_MM_W), int(_a.pos.y/MAP_H*_MM_H)), 1)
        for _qa in queen_ants:
            if _qa.alive:
                pygame.draw.circle(_mm_surf, (255, 220, 60),
                                   (int(_qa.pos.x/MAP_W*_MM_W), int(_qa.pos.y/MAP_H*_MM_H)), 3)
        # Enemies
        for _b in beetles:
            if _b.alive:
                pygame.draw.circle(_mm_surf, (200, 60, 20),
                                   (int(_b.pos.x/MAP_W*_MM_W), int(_b.pos.y/MAP_H*_MM_H)), 1)
        # Enemy anthill (dark red square)
        for _eh in enemy_anthills:
            if _eh.alive:
                _emx = int(_eh.pos.x / MAP_W * _MM_W)
                _emy = int(_eh.pos.y / MAP_H * _MM_H)
                pygame.draw.rect(_mm_surf, (180, 20, 10), (_emx-2, _emy-2, 5, 5))
        # Enemy ants (bright red)
        for _ea in enemy_ants:
            if _ea.alive:
                pygame.draw.circle(_mm_surf, (255, 60, 20),
                                   (int(_ea.pos.x/MAP_W*_MM_W), int(_ea.pos.y/MAP_H*_MM_H)), 1)
        # Caterpillars (yellow-green)
        for _c in caterpillars:
            if _c.alive:
                pygame.draw.circle(_mm_surf, (180, 200, 40),
                                   (int(_c.pos.x/MAP_W*_MM_W), int(_c.pos.y/MAP_H*_MM_H)), 1)
        # Lizards (orange)
        for _lz in lizards:
            if _lz.alive:
                pygame.draw.circle(_mm_surf, (240, 140, 20),
                                   (int(_lz.pos.x/MAP_W*_MM_W), int(_lz.pos.y/MAP_H*_MM_H)), 3)
        # Birds (light blue)
        for _bd in birds:
            if _bd.alive:
                pygame.draw.circle(_mm_surf, (100, 180, 255),
                                   (int(_bd.pos.x/MAP_W*_MM_W), int(_bd.pos.y/MAP_H*_MM_H)), 3)
        # Rally markers: orange dot; siege magenta ring; defence cyan ring
        for _r in rallies:
            _mx_, _my_ = int(_r.point[0]/MAP_W*_MM_W), int(_r.point[1]/MAP_H*_MM_H)
            if _r.kind == "defend":   pygame.draw.circle(_mm_surf, (90, 220, 255), (_mx_, _my_), 6, 2)
            elif _r.kind == "siege":  pygame.draw.circle(_mm_surf, (255, 80, 210), (_mx_, _my_), 6, 2)
            else:                     pygame.draw.circle(_mm_surf, (220, 120, 0), (_mx_, _my_), 3)
    # Anthills under attack flash on the minimap
    for _ah in anthills:
        if _ah.under_attack_timer > 0 and (pygame.time.get_ticks() // 250) % 2 == 0:
            pygame.draw.circle(_mm_surf, (255, 50, 50),
                               (int(_ah.pos.x/MAP_W*_MM_W), int(_ah.pos.y/MAP_H*_MM_H)), 6, 2)
    # Territory (faint green wash on the minimap)
    if _territory_mm is not None and _mm_rebuild:
        _mm_surf.blit(_territory_mm, (0, 0))
    # Highways on the minimap
    for _road in _roads:
        pygame.draw.lines(_mm_surf, (170, 135, 85), False,
                          [(int(_q[0]/MAP_W*_MM_W), int(_q[1]/MAP_H*_MM_H)) for _q in _road[9][::3] + [_road[9][-1]]], 1)
    # Viewport rectangle and border drawn every frame (cheap)
    _vx = int(cam_x / MAP_W * _MM_W)
    _vy = int(cam_y / MAP_H * _MM_H)
    _vw = int(SCREEN_WIDTH / MAP_W * _MM_W)
    _vh = int(PLAY_H / MAP_H * _MM_H)
    pygame.draw.rect(_mm_surf, (255, 255, 255, 180), (_vx, _vy, _vw, _vh), 1)
    pygame.draw.rect(_mm_surf, (0, 0, 0, 120), (0, 0, _MM_W, _MM_H), 1)
    screen.blit(_mm_surf, (_MM_X, _MM_Y))

    # Food hotspot — until the first anthill is placed, highlight the 1/16th of the
    # map (4 columns × 4 rows) holding the most food, to help pick a nest site.
    if not anthills and not game_over:
        if _food_hotspot is None and foods:
            _fh_counts = {}
            for _fh_f in foods:
                _fh_k = (min(3, int(_fh_f.pos.x / (MAP_W / 4))), min(3, int(_fh_f.pos.y / (MAP_H / 4))))
                _fh_counts[_fh_k] = _fh_counts.get(_fh_k, 0) + 1
            _food_hotspot = max(_fh_counts, key=_fh_counts.get)
        if _food_hotspot is not None:
            _fh_w, _fh_h = _MM_W / 4, _MM_H / 4
            _fh_rect = pygame.Rect(_MM_X + int(_food_hotspot[0] * _fh_w), _MM_Y + int(_food_hotspot[1] * _fh_h),
                                   int(_fh_w), int(_fh_h))
            # Faint yellow wash that gently pulses (alpha ~35-75)
            if not hasattr(pygame, "_fh_fill") or pygame._fh_fill.get_size() != _fh_rect.size:
                pygame._fh_fill = pygame.Surface(_fh_rect.size, pygame.SRCALPHA)
                pygame._fh_fill.fill((255, 230, 60))
            pygame._fh_fill.set_alpha(int(55 + 20 * math.sin(pygame.time.get_ticks() * 0.003)))
            screen.blit(pygame._fh_fill, _fh_rect.topleft)

    pygame.draw.rect(screen, UI_COLOR, toolbar_rect)
    draw_tech_tree(screen)

    # --- Tech tree hover tooltip ---
    _mp = pygame.mouse.get_pos()
    for role, rect in tech_tree_rects.items():
        if rect.inflate(4, 4).collidepoint(_mp):
            _desc = _DISPLAY_NAMES.get(role, role.replace("_", " ").title())
            tip_surf = font_small.render(_desc, True, (255, 255, 220))
            _tbw, _tbh = tip_surf.get_width() + 8, tip_surf.get_height() + 4
            if not hasattr(pygame, '_tip_bg') or pygame._tip_bg.get_size() != (_tbw, _tbh):
                pygame._tip_bg = pygame.Surface((_tbw, _tbh), pygame.SRCALPHA)
            pygame._tip_bg.fill((30, 30, 30, 200))
            tx = max(2, min(rect.centerx - tip_surf.get_width() // 2 - 4, SCREEN_WIDTH - _tbw - 2))
            ty = toolbar_y - _tbh - 3  # above toolbar top
            screen.blit(pygame._tip_bg, (tx, ty))
            screen.blit(tip_surf, (tx + 4, ty + 2))
            break

    # --- Spawn button tooltips ---
    if len(anthills) > 0 and not game_over:
        _spawn_n = 10 if game_stats['food']>=1000 else (5 if game_stats['food']>=500 else (2 if game_stats['food']>=100 else 1))
        _btn_tips = [
            (forager_btn, f"Spawn {_spawn_n} forager{'s' if _spawn_n>1 else ''} ({FORAGER_COST} food each)"
                          + (" — AUTO-BUY ON (shift+click to stop)" if auto_buy_forager else f" — shift+click to auto-buy every {AUTO_BUY_INTERVAL // 60}s")),
            (guard_btn, f"Spawn {_spawn_n} guard{'s' if _spawn_n>1 else ''} ({GUARD_COST} food each)"
                          + (" — AUTO-BUY ON (shift+click to stop)" if auto_buy_guard else f" — shift+click to auto-buy every {AUTO_BUY_INTERVAL // 60}s")),
        ]
        # Forage button tooltip
        if forage_btn.collidepoint(_mp) and _frame_has_forager:
            if forage_cooldown > 0:
                _forg_tip = "Forage: recharging..."
            elif build_mode_forage:
                _forg_tip = "Click the map to send about half your foragers there"
            else:
                _forg_tip = f"Forage: send half your foragers to a spot for {FORAGE_DURATION // 60}s ({FORAGE_COOLDOWN // 60}s cooldown)"
            tip_surf = font_small.render(_forg_tip, True, (255, 255, 220))
            tip_bg   = pygame.Surface((tip_surf.get_width() + 8, tip_surf.get_height() + 4), pygame.SRCALPHA)
            tip_bg.fill((30, 30, 30, 200))
            tx = max(2, min(forage_btn.centerx - tip_surf.get_width()//2 - 4, SCREEN_WIDTH - tip_bg.get_width() - 2))
            ty = toolbar_y - tip_bg.get_height() - 3
            screen.blit(tip_bg,  (tx, ty))
            screen.blit(tip_surf, (tx + 4, ty + 2))
        # Rally button tooltip
        if rally_btn.collidepoint(_mp) and _frame_has_guard:
            if len(rallies) >= MAX_RALLIES:
                _rly_tip = f"{MAX_RALLIES} rallies active - click the small x on a rally marker to cancel one"
            elif rally_charges == 0:
                _rly_tip = f"Rally: recharging (a charge refills every {RALLY_COOLDOWN // 60}s)"
            elif build_mode_rally:
                _rly_tip = "Click the map to rally, an enemy to hunt, an enemy anthill to siege, or your anthill to defend it"
            else:
                _rly_tip = (f"Send guards somewhere - {rally_charges}/{RALLY_MAX_CHARGES} charges"
                            + f", {len(rallies)}/{MAX_RALLIES} rallies active")
            tip_surf = font_small.render(_rly_tip, True, (255, 255, 220))
            tip_bg   = pygame.Surface((tip_surf.get_width() + 8, tip_surf.get_height() + 4), pygame.SRCALPHA)
            tip_bg.fill((30, 30, 30, 200))
            tx = max(2, min(rally_btn.centerx - tip_surf.get_width()//2 - 4, SCREEN_WIDTH - tip_bg.get_width() - 2))
            ty = toolbar_y - tip_bg.get_height() - 3  # above toolbar top
            screen.blit(tip_bg,  (tx, ty))
            screen.blit(tip_surf, (tx + 4, ty + 2))
        for _b, _tip in _btn_tips:
            if _b.collidepoint(_mp):
                tip_surf = font_small.render(_tip, True, (255, 255, 220))
                tip_bg   = pygame.Surface((tip_surf.get_width() + 8, tip_surf.get_height() + 4), pygame.SRCALPHA)
                tip_bg.fill((30, 30, 30, 200))
                tx = max(2, min(_b.centerx - tip_surf.get_width()//2 - 4, SCREEN_WIDTH - tip_bg.get_width() - 2))
                ty = toolbar_y - tip_bg.get_height() - 3  # always above toolbar top
                screen.blit(tip_bg,  (tx, ty))
                screen.blit(tip_surf, (tx + 4, ty + 2))

    # Slider tooltips were removed for cosmetic reasons but retained here so they can be reimplemented later if desired.
    # _SLIDER_TIPS = [
    #     (scent_slider,   "Trail following behaviour"),
    #     (deposit_slider, "Trail deposition strength"),
    #     (evap_slider,    "Trail evaporation rate"),
    # ]
    # for s_rect, s_tip in _SLIDER_TIPS:
    #     if s_rect.inflate(10, 20).collidepoint(_mp):
    #         tip_surf = font_small.render(s_tip, True, (255, 255, 220))
    #         tip_bg   = pygame.Surface((tip_surf.get_width() + 8, tip_surf.get_height() + 4), pygame.SRCALPHA)
    #         tip_bg.fill((30, 30, 30, 200))
    #         tx = max(2, min(s_rect.centerx - tip_surf.get_width() // 2 - 4, SCREEN_WIDTH - tip_bg.get_width() - 2))
    #         ty = s_rect.top - tip_bg.get_height() - 3
    #         screen.blit(tip_bg,  (tx, ty))
    #         screen.blit(tip_surf, (tx + 4, ty + 2))
    #         break

    # Compute role presence flags once for button visibility checks below
    _has_lc = _frame_has_lc  # from per-frame cache
    _has_af = _frame_has_af  # from per-frame cache
    if _has_lc:
        _al_col = (0, 160, 200) if auto_leaf_retrieval else (80, 80, 80)
        pygame.draw.rect(screen, _al_col, auto_leaf_btn)
        _al_txt = (255, 255, 255) if auto_leaf_retrieval else (160, 160, 160)
        _al_l1 = font_btn.render("Bring Leaves", True, _al_txt)
        _al_l2 = font_btn.render("Home", True, _al_txt)
        _al_total_h = _al_l1.get_height() + 2 + _al_l2.get_height()
        _al_top = auto_leaf_btn.centery - _al_total_h // 2
        screen.blit(_al_l1, (auto_leaf_btn.centerx - _al_l1.get_width()//2, _al_top))
        screen.blit(_al_l2, (auto_leaf_btn.centerx - _al_l2.get_width()//2, _al_top + _al_l1.get_height() + 2))

    # Draw aphid farm button only if player has an aphid farmer
    if _has_af or build_mode_aphid_farm:
        _can_af = (_has_af and game_stats['food'] >= APHID_FARM_FOOD_COST
                   and game_stats.get('leaves', 0) >= APHID_FARM_LEAF_COST)
        _af_col = (0, 180, 120) if build_mode_aphid_farm else ((20, 160, 100) if _can_af else (55, 55, 55))
        _af_txt_col = (255,255,255) if _can_af or build_mode_aphid_farm else (130,130,130)
        pygame.draw.rect(screen, _af_col, aphid_farm_btn)
        _af_l1 = font_btn.render("Aphid", True, _af_txt_col)
        _af_l2 = font_btn.render("Farm",  True, _af_txt_col)
        _af_total_h = _af_l1.get_height() + 2 + _af_l2.get_height()
        _af_top = aphid_farm_btn.centery - _af_total_h // 2
        screen.blit(_af_l1, (aphid_farm_btn.centerx - _af_l1.get_width()//2, _af_top))
        screen.blit(_af_l2, (aphid_farm_btn.centerx - _af_l2.get_width()//2, _af_top + _af_l1.get_height() + 2))

    # Draw rally button only when player has at least one guard-class ant
    _has_guard   = _frame_has_guard    # from per-frame cache
    _has_forager = _frame_has_forager  # from per-frame cache
    # Draw forage button when foragers exist
    if _has_forager or build_mode_forage:
        _forg_col = (55,55,55) if forage_cooldown > 0 \
            else ((0,160,220) if build_mode_forage else (60,100,60))
        _forg_lbl = "Forage"  # greyed out when on cooldown, no timer text
        pygame.draw.rect(screen, _forg_col, forage_btn)
        _forg_txt_col = (130,130,130) if forage_cooldown > 0 else (255,255,255)
        _forg_surf = font_btn.render(_forg_lbl, True, _forg_txt_col)
        screen.blit(_forg_surf, (forage_btn.centerx - _forg_surf.get_width()//2,
                                 forage_btn.centery - _forg_surf.get_height()//2))
    # Queen button — shown when defeated anthills are available
    if defeated_anthills_available > 0 and anthills and not game_over:
        _can_afford_queen = game_stats['food'] >= QUEEN_COST
        _q_col = ((230, 180, 40) if build_mode_queen else (160, 120, 20)) if _can_afford_queen else (55, 55, 55)
        _q_txt_col = (255, 255, 255) if _can_afford_queen else (130, 130, 130)
        pygame.draw.rect(screen, _q_col, queen_btn)
        _q_lbl = font_btn.render("Queen", True, _q_txt_col)
        screen.blit(_q_lbl, (queen_btn.centerx - _q_lbl.get_width()//2,
                              queen_btn.centery - _q_lbl.get_height()//2))
    # Queen button tooltip
    if queen_btn.collidepoint(_mp) and defeated_anthills_available > 0 and anthills and not game_over:
        if game_stats['food'] < QUEEN_COST:
            _qt = f"Queen: need {QUEEN_COST} food to send a queen ant"
        elif build_mode_queen:
            _qt = "Click a defeated anthill on the map (click Queen again to cancel)"
        elif not _queen_targets():
            _qt = f"Queen en route — {len(queen_ants)} queen(s) walking"
        else:
            _qt = f"Choose a defeated anthill to send a queen to ({QUEEN_COST} food)"
        tip_surf = font_small.render(_qt, True, (255, 220, 80))
        tip_bg   = pygame.Surface((tip_surf.get_width() + 8, tip_surf.get_height() + 4), pygame.SRCALPHA)
        tip_bg.fill((30, 30, 30, 200))
        tx = max(2, min(queen_btn.centerx - tip_surf.get_width()//2 - 4, SCREEN_WIDTH - tip_bg.get_width() - 2))
        ty = toolbar_y - tip_bg.get_height() - 3
        screen.blit(tip_bg,  (tx, ty))
        screen.blit(tip_surf, (tx + 4, ty + 2))
    if _has_guard or build_mode_rally or rallies:
        # Colour saturation shows stored charges: grey at 0, deepening to full blue at max
        _rly_blocked = rally_charges == 0 or len(rallies) >= MAX_RALLIES
        if len(rallies) >= MAX_RALLIES:
            _rly_col = (55,55,55)
        else:
            _lvl  = (rally_charges / RALLY_MAX_CHARGES) ** 1.4   # spread the middle levels apart
            _grey = (72, 74, 78)
            _full = (0, 140, 235)
            _rly_col = tuple(int(g + (f - g) * _lvl) for g, f in zip(_grey, _full))
        _rly_lbl = "Rally"
        pygame.draw.rect(screen, _rly_col, rally_btn)
        if build_mode_rally:   # placing: bright outline instead of a colour change
            pygame.draw.rect(screen, (230, 245, 255), rally_btn, 2)
        _rly_txt_col = (130,130,130) if _rly_blocked else (255,255,255)
        _rly_surf = font_btn.render(_rly_lbl, True, _rly_txt_col)
        screen.blit(_rly_surf, (rally_btn.centerx - _rly_surf.get_width()//2,
                                rally_btn.centery - _rly_surf.get_height()//2))

    for btn,label,color in [
        (hill_btn,     "Hill",    (100,100,100)),
        (forager_btn,  "Forager", (100,100,100)),
        (guard_btn,  "Guard", (100,100,100)),
        (pause_btn,    "Resume" if game_paused else "Pause", (0,160,80) if game_paused else (100,100,100)),
        (sfx_btn,      "SFX: On" if sound_enabled else "SFX: Off", (0,150,200) if sound_enabled else (100,100,100)),
        (music_btn,    "Music: On" if music_enabled else "Music: Off", (0,150,200) if music_enabled else (100,100,100)),
        (preset_1_btn, "Default", (0,150,200)),
        (edge_scroll_btn, "Edge Scroll: On" if edge_scroll_enabled else "Edge Scroll: Off",
         (0,150,100) if edge_scroll_enabled else (100,100,100)),
        (reset_btn,    "New Game",  (200,50,50)),
        (gfx_btn,      "Fast Graphics" if fast_graphics else "Best Graphics", (180,80,0) if fast_graphics else (0,120,180))]:
        if label=="Hill":
            btn_col=(55,55,55) if len(anthills)>=1 else ((0,200,0) if build_mode else (100,100,100))
        elif label == "Forager":
            btn_col = color if (game_stats['food'] >= FORAGER_COST and len(anthills)>0) else (55, 55, 55)
        elif label == "Guard":
            btn_col = color if (game_stats['food'] >= GUARD_COST and len(anthills)>0) else (55, 55, 55)
        elif label == "Default":
            _at_default = (abs(pheromone_influence - PHEROMONE_DEFAULTS[0]) < 0.001 and
                           abs(deposit_strength    - PHEROMONE_DEFAULTS[1]) < 0.001 and
                           abs(evap_rate           - PHEROMONE_DEFAULTS[2]) < 0.00001)
            btn_col = (55, 55, 55) if _at_default else color
        else: btn_col=color
        pygame.draw.rect(screen,btn_col,btn)
        if (label == "Forager" and auto_buy_forager) or (label == "Guard" and auto_buy_guard):
            _ab_pulse = int(200 + 55 * math.sin(pygame.time.get_ticks() * 0.006))
            pygame.draw.rect(screen, (_ab_pulse, _ab_pulse * 3 // 4, 0), btn, 3)  # gold auto-buy outline

        text_col = (130, 130, 130) if btn_col == (55, 55, 55) else (255, 255, 255)
        label_surf = font_btn.render(label, True, text_col)
        screen.blit(label_surf, (btn.x + (btn.width - label_surf.get_width())//2, btn.centery - label_surf.get_height()//2))

    for rect,label,val in [(scent_slider,"Scent",pheromone_influence/SCENT_MAX), (deposit_slider,"Deposit",deposit_strength/DEPOSIT_MAX), (evap_slider,"Evap",_slider_from_evap(evap_rate))]:
        pygame.draw.rect(screen,(180,180,180),rect)
        _dv = {"Scent": PHEROMONE_DEFAULTS[0]/SCENT_MAX, "Deposit": PHEROMONE_DEFAULTS[1]/DEPOSIT_MAX,
               "Evap": _slider_from_evap(PHEROMONE_DEFAULTS[2])}[label]
        _dx = int(rect.left + _dv * rect.width)
        pygame.draw.line(screen, (90, 90, 90), (_dx, rect.top - 2), (_dx, rect.bottom + 1), 2)  # default mark
        hx2=rect.left+max(0,min(1,val))*rect.width
        pygame.draw.circle(screen,(255,255,255),(int(hx2),rect.centery),7)
        screen.blit(font.render(f"{label}: {int(val*100)}%",True,(255,255,255)),(rect.x, rect.y - 16))
    header = font_medium.render("Pheromone Trail", True, (200, 200, 200))
    header_x = scent_slider.x + (scent_slider.width - header.get_width()) // 2
    screen.blit(header, (header_x, toolbar_y + 8))

    if grace_timer > 0 and not game_over and not anthills: threat_text = "Threat: after you place your Hill"
    elif grace_timer > 0 and not game_over: threat_text = "Threat: grace"
    elif game_over: threat_text = "Threat: HALTED"
    else: threat_text = f"Threat: {difficulty_mult:.1f}x"

    diff_label = "Beginner" if difficulty_speed == 0.8 else ("Hard" if difficulty_speed == 1.8 else ("Extreme" if difficulty_speed == 2.7 else "Normal"))

    # HUD: render base info in white, Food value in gold to make it prominent
    _first_name = colony_names.get(id(anthills[0]), "") if anthills else ""
    _colony_tag = f" | {_first_name}" if _first_name else ""
    _hud_pre  = f"Score: {game_stats['score']} | {diff_label}{_colony_tag} | {threat_text} | "
    _hud_food = f"Food: {game_stats['food']}"
    _hud_post = f" | Leaves: {game_stats.get('leaves',0)} | Ants: {len(ants)} | Territory: {_territory_frac*100:.0f}%{' (contested)' if _territory_contested else ''}"
    _hud_key = (_hud_pre, _hud_food, _hud_post)
    if not hasattr(pygame, "_hud_cache") or pygame._hud_cache[0] != _hud_key:
        pygame._hud_cache = (_hud_key,
            font.render(_hud_pre,  True, (200, 200, 200)),
            font.render(_hud_food, True, (255, 220, 60)),
            font.render(_hud_post, True, (200, 200, 200)))
    _, _hud_pre_surf, _hud_food_surf, _hud_post_surf = pygame._hud_cache
    _hud_x = 20
    screen.blit(_hud_pre_surf,  (_hud_x, 10))
    _hud_x += _hud_pre_surf.get_width()
    screen.blit(_hud_food_surf, (_hud_x, 10))
    _hud_x += _hud_food_surf.get_width()
    screen.blit(_hud_post_surf, (_hud_x, 10))

    _now_ms = pygame.time.get_ticks()
    _now_fr = pygame._frame_counter
    _events[:] = [e for e in _events if e[2] > _now_fr]

    # --- Off-screen attack alerts: edge arrows pointing at anthills under attack ---
    _alert_arrow_rects.clear()
    if not game_over and not choosing_difficulty:
        _pulse = 0.5 + 0.5 * math.sin(_now_ms * 0.012)
        for _ah in anthills:
            if _ah.under_attack_timer <= 0: continue
            _hx, _hy = _ah.pos.x - cam_x, _ah.pos.y - cam_y
            if 0 <= _hx <= SCREEN_WIDTH and 0 <= _hy <= PLAY_H: continue   # visible already
            _cxs, _cys = SCREEN_WIDTH / 2, PLAY_H / 2
            _dx, _dy = _hx - _cxs, _hy - _cys
            _sc = min((SCREEN_WIDTH / 2 - 34) / abs(_dx) if _dx else 1e9,
                      (PLAY_H / 2 - 34) / abs(_dy) if _dy else 1e9)
            _axp, _ayp = _cxs + _dx * _sc, _cys + _dy * _sc
            _ang = math.atan2(_dy, _dx)
            _ux, _uy = math.cos(_ang), math.sin(_ang); _px, _py = -_uy, _ux
            _sz = 16 + 4 * _pulse
            _tri = [(_axp + _ux*_sz, _ayp + _uy*_sz),
                    (_axp - _ux*_sz*0.7 + _px*_sz*0.8, _ayp - _uy*_sz*0.7 + _py*_sz*0.8),
                    (_axp - _ux*_sz*0.7 - _px*_sz*0.8, _ayp - _uy*_sz*0.7 - _py*_sz*0.8)]
            pygame.draw.circle(screen, (60, 0, 0), (int(_axp), int(_ayp)), int(_sz + 6))
            pygame.draw.polygon(screen, (255, int(60 + 80 * _pulse), 60), _tri)
            pygame.draw.polygon(screen, (255, 230, 230), _tri, 2)
            _alert_arrow_rects.append((pygame.Rect(int(_axp - 26), int(_ayp - 26), 52, 52), _ah))

    # --- Under-attack: red edge pulse and a ring on each attacked anthill ---
    _attacked = [h for h in anthills if h.under_attack_timer > 0] if (not game_over and not choosing_difficulty) else []
    _ap = 0.5 + 0.5 * math.sin(_now_ms * 0.010)
    if _attacked:
        if _vignette is None:
            _vignette = pygame.Surface((SCREEN_WIDTH, PLAY_H), pygame.SRCALPHA)
            for _vi in range(18):
                pygame.draw.rect(_vignette, (255, 0, 0, max(0, 110 - _vi * 6)),
                                 (_vi, _vi, SCREEN_WIDTH - 2 * _vi, PLAY_H - 2 * _vi), 1)
        _vignette.set_alpha(int(90 + 140 * _ap))
        screen.blit(_vignette, (0, 0))
        for _ah in _attacked:
            _hx, _hy = int(_ah.pos.x - cam_x), int(_ah.pos.y - cam_y)
            if -80 < _hx < SCREEN_WIDTH + 80 and -80 < _hy < PLAY_H + 80:
                _rr = int(58 + 10 * _ap)
                pygame.draw.ellipse(screen, (255, int(40 + 60 * _ap), 40), (_hx - _rr, _hy - int(_rr * 0.8), _rr * 2, int(_rr * 1.6)), 3)

    # ===================================================================
    # Notification stack — every notice and countdown lives in one column at
    # the top left, under the HUD line, in priority order:
    #   1 under-attack alert   2 territory countdown   3 siege countdowns
    #   3b threat warnings     4 low frame-rate offer   5 fading event messages
    # All panels share the same left edge, width and style (UI_STACK_* settings).
    # ===================================================================
    _ui_y = UI_STACK_TOP

    def _ui_panel(text, fill, border, txt_col, bar=None, bar_cols=None, extra_w=0):
        """Draw one stacked panel at _ui_y; returns its rect. bar = 0..1 progress."""
        _t = font_notice.render(text, True, txt_col)
        _w = max(UI_STACK_W, _t.get_width() + 24 + extra_w)
        _h = _t.get_height() + 10 + (9 if bar is not None else 0)
        _rect = pygame.Rect(UI_STACK_X, _ui_y, _w, _h)
        _bgp = pygame.Surface(_rect.size, pygame.SRCALPHA); _bgp.fill(fill)
        screen.blit(_bgp, _rect.topleft)
        pygame.draw.rect(screen, border, _rect, 2, border_radius=5)
        screen.blit(_t, (_rect.x + 12, _rect.y + 5))
        if bar is not None:
            _by_ = _rect.bottom - 10
            pygame.draw.rect(screen, bar_cols[0], (_rect.x + 12, _by_, _w - 24 - extra_w, 5))
            pygame.draw.rect(screen, bar_cols[1], (_rect.x + 12, _by_, int((_w - 24 - extra_w) * max(0.0, min(1.0, bar))), 5))
        return _rect

    # 1) Under-attack alert (clickable: jumps to the anthill)
    _attack_banner = None
    if _attacked:
        _ah0 = _attacked[0]
        _nm0 = colony_names.get(id(_ah0), "")
        _btxt = (f"{_nm0} is" if _nm0 else ("Your anthill is" if len(anthills) == 1 else "An anthill is")) + " under attack!"
        if len(_attacked) > 1: _btxt = f"{len(_attacked)} anthills are under attack!"
        _off = not (0 <= _ah0.pos.x - cam_x <= SCREEN_WIDTH and 0 <= _ah0.pos.y - cam_y <= PLAY_H)
        _btxt += ("  (click to view)" if _off else
                  ("  - defenders responding" if any(_r.kind == "defend" and _r.target is _ah0 for _r in rallies)
                   else "  - click the anthill to defend"))
        _ar = _ui_panel(_btxt, (int(150 + 80 * _ap), 10, 10, 225), (255, 220, 220), (255, 255, 255))
        _attack_banner = (_ar, _ah0)
        _ui_y = _ar.bottom + UI_STACK_GAP

    # 2) Territory hold countdown
    if _territory_hold > 0 and not game_over and not _victory_declined:
        _tr = _ui_panel(f"TERRITORY {_territory_frac*100:.0f}%  -  HOLD TO WIN",
                        (10, 60, 25, 210), (110, 230, 140), (220, 255, 225),
                        bar=_territory_hold / TERRITORY_HOLD_FRAMES, bar_cols=((20, 70, 30), (110, 230, 140)))
        _ui_y = _tr.bottom + UI_STACK_GAP

    # 3) Siege countdowns (one per siege; clickable: jumps to the enemy anthill).
    # Timed in game frames (play_frames only advances while unpaused), so estimates
    # freeze during a pause. HP is sampled every 0.5 s of game time over a 12 s
    # window; each shown estimate refreshes every 3 s, rounded to 10 s.
    _siege_panel_rects = []
    _gf = game_stats.get('play_frames', 0)
    for _r in rallies:
        if _r.kind != "siege" or not _r.target.alive or game_over:
            continue
        _eh_t = _r.target
        if not _r.hist or _gf - _r.hist[-1][0] >= 30:
            _r.hist.append((_gf, _eh_t.health))
            while _r.hist and _gf - _r.hist[0][0] > 720:
                _r.hist.pop(0)
        if _r.eta[1] == 0: _r.eta[1] = _gf + 180
        _frac = max(0.0, _eh_t.health / _eh_t.max_health)
        if _gf >= _r.eta[1] and len(_r.hist) >= 4:
            _r.eta[1] = _gf + 180
            _t0, _h0 = _r.hist[0]
            _rate = (_h0 - _eh_t.health) / max(0.001, (_gf - _t0) / 60.0)  # HP per game second
            _r.eta[0] = "" if _rate > 0.5 else "not taking damage"
        _spr = _ui_panel(f"SIEGE  {int(_frac * 100)}% HP" + (f"  -  {_r.eta[0]}" if _r.eta[0] else ""),
                         (60, 0, 45, 200), (255, 90, 210), (255, 220, 245),
                         bar=_frac, bar_cols=((70, 20, 20), (230, 50, 160)))
        _siege_panel_rects.append((_spr, _r))
        _ui_y = _spr.bottom + UI_STACK_GAP

    # 3a) Grace period: bar fills until the threat begins
    # The grace countdown starts when the first hill is placed; until then keep
    # the bar's full length in step with the timer (Hard/Extreme shorten it)
    if not anthills or grace_timer > _grace_total: _grace_total = grace_timer
    if grace_timer > 0 and anthills and not game_over and not choosing_difficulty:
        _gp = _ui_panel("GRACE PERIOD",
                        (20, 45, 60, 200), (120, 190, 230), (220, 240, 255),
                        bar=1 - grace_timer / max(1, _grace_total), bar_cols=((25, 50, 70), (120, 190, 230)))
        _ui_y = _gp.bottom + UI_STACK_GAP

    # 3b) Threat warnings: bar fills until the next enemy anthill / lizard arrives
    if not game_over and not choosing_difficulty and anthills:
        _warns = []
        if (enemy_anthill_enabled and difficulty_mult >= 4.0
                and difficulty_mult >= _enemy_anthill_next_threshold
                and 0 < _first_eh_delay <= THREAT_WARN_FRAMES):
            _warns.append(("Enemy anthill", _first_eh_delay))
        if (difficulty_mult >= 5.0 and 0 < lizard_spawn_timer <= THREAT_WARN_FRAMES
                and alive_lizards < max(1, int((MAX_LIZARDS + (difficulty_mult - 5.0)) * difficulty_speed))):
            _warns.append(("Lizard", lizard_spawn_timer))
        _wp = 0.5 + 0.5 * math.sin(pygame.time.get_ticks() * 0.008)
        for _wn, _wf in _warns:
            _wr = _ui_panel(f"{_wn.upper()} INCOMING",
                            (int(90 + 40 * _wp), 55, 0, 215), (255, 190, 60), (255, 240, 200),
                            bar=1 - _wf / THREAT_WARN_FRAMES, bar_cols=((70, 45, 10), (255, 170, 40)))
            _ui_y = _wr.bottom + UI_STACK_GAP

    # 4) Low frame-rate offer: switch to Fast Graphics (with two buttons).
    # Appears after LOWFPS_SECONDS of low FPS, stays until answered, and is
    # offered at most LOWFPS_MAX_OFFERS times per game.
    _lowfps_btns = None
    if (not fast_graphics and not game_over and not choosing_difficulty and not game_paused
            and (_lowfps_showing or _lowfps_offers < LOWFPS_MAX_OFFERS)):
        if not _lowfps_showing:
            # Timed in real milliseconds: counting frames made the wait far longer
            # than LOWFPS_SECONDS exactly when the frame rate was low (20 s of
            # frames at 25 FPS took 48 s), so the offer rarely appeared.
            _lf_dt = min(250, clock.get_time())
            if clock.get_fps() < LOWFPS_THRESHOLD and len(_alive_ants) >= LOWFPS_MIN_ANTS:
                _lowfps_frames += _lf_dt
            else:
                _lowfps_frames = max(0, _lowfps_frames - 2 * _lf_dt)
            if _lowfps_frames > LOWFPS_SECONDS * 1000:
                _lowfps_showing = True; _lowfps_offers += 1; _lowfps_frames = 0
        if _lowfps_showing:
            _lr = _ui_panel(f"Low frame rate ({clock.get_fps():.0f} FPS) - switch to Fast Graphics?",
                            (20, 40, 70, 225), (120, 170, 230), (255, 255, 255), extra_w=190)
            _sw = pygame.Rect(_lr.right - 186, _lr.y + 4, 84, _lr.height - 8)
            _ds = pygame.Rect(_lr.right - 96, _lr.y + 4, 84, _lr.height - 8)
            for _r2, _t2, _c2 in ((_sw, "Switch", (40, 140, 70)), (_ds, "Keep Best", (90, 90, 90))):
                pygame.draw.rect(screen, _c2, _r2, border_radius=4)
                _ts2 = font_small.render(_t2, True, (255, 255, 255))
                screen.blit(_ts2, (_r2.centerx - _ts2.get_width() // 2, _r2.centery - _ts2.get_height() // 2))
            _lowfps_btns = (_sw, _ds)
            _ui_y = _lr.bottom + UI_STACK_GAP
    else:
        _lowfps_frames = 0
        if fast_graphics: _lowfps_showing = False

    # 5) Fading event messages (larger text; fade out over their last second)
    for _ev in _events:
        if _ev[3] is None:
            _et = font_notice.render(_ev[0], True, _ev[1])
            _eb = pygame.Surface((_et.get_width() + 20, _et.get_height() + 8), pygame.SRCALPHA)
            _eb.fill((15, 15, 15, 185)); _eb.blit(_et, (10, 4))
            _ev[3] = _eb
        _eb = _ev[3]
        _eb.set_alpha(int(255 * min(1.0, (_ev[2] - _now_fr) / 60.0)))   # fades over the last 60 frames
        screen.blit(_eb, (UI_STACK_X, _ui_y)); _ui_y += _eb.get_height() + 4

    if not _victory_prompt:
        _victory_btns = None
    # Keep the music queue going while the game itself isn't running (paused, the
    # victory screen, game over, start screen): the normal music tick only runs
    # during play, so a track that ended there used to leave silence.
    if (music_enabled and not _bird_override and _music_queue
            and (game_paused or game_over or choosing_difficulty or dev_mode_screen)):
        try:
            if not pygame.mixer.music.get_busy():
                _music_q_idx = (_music_q_idx + 1) % len(_music_queue)
                _load_track(_music_queue[_music_q_idx])
        except Exception:
            pass

    # --- Terminal performance diagnostics (every 5 seconds; see PERF_DIAGNOSTICS) ---
    if PERF_DIAGNOSTICS:
        if _perf_since_ms is None:
            _perf_since_ms = pygame.time.get_ticks()
        _perf_frames += 1
        _elapsed = pygame.time.get_ticks() - _perf_since_ms
        if _elapsed >= 5000:
            _actual_fps = _perf_frames / (_elapsed / 1000.0)
            _perf_since_ms = None; _perf_frames = 0
            _n_toxic = sum(1 for da in dead_ants if da.death_timer > DEATH_GRACE)
            _n_ehill = sum(1 for eh in enemy_anthills if eh.alive)
            print(f"\n[DIAG] -- {'FAST' if fast_graphics else 'BEST'} graphics | {_actual_fps:.0f} FPS | Threat {difficulty_mult:.1f}x --")
            print(f"  ants={len(ants)}  dead_ants={len(dead_ants)} (toxic={_n_toxic})  dead_enemies={len(dead_enemies)}")
            print(f"  enemy_ants={len(enemy_ants)}  enemy_hills={_n_ehill}  beetles={alive_beetles}  cats={alive_caterpillars}  lizards={alive_lizards}")
            print(f"  leaves={len(leaves)}  foods={len(foods)}  pheromone_cells={len(active_pheromone_cells)}")

    if dev_mode_active:
        # Draw command buffer prompt in bottom-left corner
        _cmd_col = (100, 255, 100)
        if _dev_cmd_buf:
            _cmd_txt = f"> {_dev_cmd_buf}_"
        elif _dev_cmd_msg and pygame.time.get_ticks() < _dev_cmd_msg_until:
            _cmd_txt = f"> {_dev_cmd_msg}"
            _cmd_col = (255, 230, 120)
        elif _dev_place_hill:
            _cmd_txt = "> [click map to place enemy anthill]"
        elif _dev_queen_mode:
            _cmd_txt = "> [click an enemy anthill to send a free queen — type queen to cancel]"
        else:
            _cmd_txt = "> _"
        _cmd_surf = font_small.render(_cmd_txt, True, _cmd_col)
        screen.blit(_cmd_surf, (8, PLAY_H - _cmd_surf.get_height() - 4))
        fps = clock.get_fps()
        fps_col = (100, 255, 100) if fps >= 50 else ((255, 220, 50) if fps >= 30 else (255, 80, 80))
        fps_surf = font.render(f"DEV  |  FPS: {fps:.0f}", True, fps_col)
        _dev_y = 8 + 74 + 8  # below minimap (MM_Y + MM_H + gap)
        screen.blit(fps_surf, (SCREEN_WIDTH - fps_surf.get_width() - 15, _dev_y))
        # Dev spawn buttons in toolbar
        _mp_dev = pygame.mouse.get_pos()
        for _dbtn, _dlbl, _dcol in [
            (dev_lizard_btn, "Lizard", (180, 40, 20)),
            (dev_bird_btn,   "Bird",   (40, 120, 180)),
        ]:
            _dhov = _dbtn.collidepoint(_mp_dev)
            _dc = tuple(min(255, c+30) for c in _dcol) if _dhov else _dcol
            pygame.draw.rect(screen, _dc, _dbtn)
            pygame.draw.rect(screen, (220,220,220), _dbtn, 1)
            _ls = font_btn.render(_dlbl, True, (255,255,255))
            screen.blit(_ls, (_dbtn.centerx - _ls.get_width()//2, _dbtn.centery - _ls.get_height()//2))

        # Count each ant role
        _role_counts = {}
        for _a in ants:
            _role_counts[_a.role] = _role_counts.get(_a.role, 0) + 1
        _role_order = ["forager","scout","carrier","porter","hauler",
                       "scavenger","harvester","leaf_cutter","aphid_farmer","guard","fire_ant","soldier",
                       "major_soldier","super_major","undertaker","gravekeeper",
                       "necrophorist","poison_ant"]
        _role_display = {"forager":"Forg","scout":"Scout","carrier":"Carr",
                         "porter":"Port","hauler":"Haul","scavenger":"Scav",
                         "harvester":"Harv","leaf_cutter":"LfCut","aphid_farmer":"AphFm","guard":"Grd","fire_ant":"Fire",
                         "soldier":"Sldr","major_soldier":"Majr","super_major":"SupMj",
                         "undertaker":"Undr","gravekeeper":"Grvk",
                         "necrophorist":"Ncrp","poison_ant":"Psn"}
        _ant_parts = [f"{_role_display[r]}:{_role_counts[r]}"
                      for r in _role_order if r in _role_counts]
        _ant_line = "  Ants: " + "  ".join(_ant_parts) if _ant_parts else "  Ants: 0"
        _enemy_line = (f"  Enemies:  Beetle:{alive_beetles}  Cat:{alive_caterpillars}"
                       f"  Lizard:{alive_lizards}  Antlion:{alive_antlions}")
        _misc_line  = f"  Food on map: {len(foods)}   Dead ants: {len(dead_ants)}   Dead enemies: {len(dead_enemies)}"
        _leaf_secs  = round(leaf_spawn_timer / 60, 1)
        _leaf_line  = f"  Leaves on map: {len(leaves)}   Next leaf in: {_leaf_secs}s   Leaves collected: {game_stats.get('leaves',0)}"
        _dy = fps_surf.get_height() + 4
        for _line in [_ant_line, _enemy_line, _misc_line, _leaf_line]:
            _ls = font_small.render(_line, True, (180, 220, 180))
            screen.blit(_ls, (SCREEN_WIDTH - _ls.get_width() - 15, _dev_y + _dy))
            _dy += _ls.get_height() + 2

        # ── Typed command reference ───────────────────────────────────────────
        _dy += 6  # small gap before command list
        _cmd_ref_header = font_small.render("TYPED COMMANDS:", True, (140, 200, 140))
        screen.blit(_cmd_ref_header, (SCREEN_WIDTH - _cmd_ref_header.get_width() - 15, _dev_y + _dy))
        _dy += _cmd_ref_header.get_height() + 3
        _cmd_ref_lines = [
            ("hill",  "click map to place an enemy anthill"),
            ("queen", "click an enemy anthill to send a free queen"),
            ("all",   "spawn 5 of every ant role"),
            ("road",  f"toggle anthill highways (now {'ON' if ROADS_ENABLED else 'OFF'})"),
            ("horde", f"toggle enemy ant cap (now {'ON' if enemy_ant_cap_enabled else 'OFF'})"),
        ]
        for _ck, _cv in _cmd_ref_lines:
            _ck_surf = font_small.render(f"  {_ck}", True, (100, 255, 100))
            _cv_surf = font_small.render(f"  — {_cv}", True, (160, 200, 160))
            screen.blit(_ck_surf, (SCREEN_WIDTH - _ck_surf.get_width() - _cv_surf.get_width() - 15, _dev_y + _dy))
            screen.blit(_cv_surf, (SCREEN_WIDTH - _cv_surf.get_width() - 15, _dev_y + _dy))
            _dy += _ck_surf.get_height() + 2

    # --- Beginner mode tips (ONE at a time, 3s gap, auto-dismiss on action) ---
    if difficulty_speed == 0.8 and not game_over and not choosing_difficulty and not dev_mode_screen:
        _active = _get_active_tips(
            anthills, ants, dead_enemies,
            seen_roles, alive_beetles, alive_caterpillars,
            alive_lizards, game_timer, game_stats)
        _IMMEDIATE_TIPS = {"place_hill", "forager_intro"}
        _NON_DISMISS = {"place_hill"}
        _ms_since_dismiss = pygame.time.get_ticks() - _last_tip_dismissed_at
        # Find exactly ONE tip to show: the first undismissed in priority order
        # Immediate tips bypass the gap; all others wait 3s after last dismissal
        _cur_tip = None
        _cur_lines = []
        for _tid, _tlines in _active:
            if _tid not in beginner_tips_dismissed:
                if _tid in _IMMEDIATE_TIPS or _ms_since_dismiss >= _TIP_AFTER_DISMISS_MS:
                    _cur_tip = _tid
                    _cur_lines = _tlines
                    # Record first appearance for auto-dismiss tracking
                    if _tid not in _tip_shown_at:
                        _tip_shown_at[_tid] = pygame.time.get_ticks()
                break  # stop at first undismissed tip regardless — enforce queue order
        if _cur_tip is not None:
            _dismissable = _cur_tip not in _NON_DISMISS
            _pad = 8; _line_h = 17; _tw = 340
            _extra = 14 if _dismissable else 0
            _th = _pad * 2 + len(_cur_lines) * _line_h + _extra
            _tip_x = 15
            _tip_y = PLAY_H - 15 - _th
            if not hasattr(pygame, "_btip_surf") or pygame._btip_surf.get_size() != (_tw, _th):
                pygame._btip_surf = pygame.Surface((_tw, _th), pygame.SRCALPHA)
            _tip_surf = pygame._btip_surf
            _tip_surf.fill((0, 0, 0, 0))
            _tip_surf.fill((20, 20, 40, 210))
            pygame.draw.rect(_tip_surf, (255, 220, 80), (0, 0, _tw, _th), 2, border_radius=4)
            screen.blit(_tip_surf, (_tip_x, _tip_y))
            for _li, _line in enumerate(_cur_lines):
                _ls = font_small.render(_line, True, (220, 230, 255))
                screen.blit(_ls, (_tip_x + _pad, _tip_y + _pad + _li * _line_h))
            if _dismissable:
                _ds = font_small.render("click to dismiss", True, (180, 160, 80))
                screen.blit(_ds, (_tip_x + _tw - _ds.get_width() - _pad,
                                   _tip_y + _th - _ds.get_height() - 4))
        if _cur_tip is not None:
            # Per-tip highlights — pulse between dim and bright
            _pulse  = int(180 + 60 * math.sin(pygame.time.get_ticks() * 0.006))
            _pulse2 = int(180 + 60 * math.sin(pygame.time.get_ticks() * 0.006 + 1.0))
            _hl_yellow = (_pulse, _pulse, 40)   # all highlights use yellow
            _hl_green  = _hl_yellow
            _hl_red    = _hl_yellow
            _hl_blue   = _hl_yellow
            _hl_orange = _hl_yellow

            def _hl_tree_node(role, col):
                """Highlight a tech tree node by role name."""
                _r = tech_tree_rects.get(role)
                if _r: pygame.draw.rect(screen, col, _r.inflate(8, 8), 3, border_radius=4)

            def _hl_map_entities(entity_list, radius, col, attr="pos"):
                """Ring highlight around on-screen entities."""
                for _e in entity_list:
                    if getattr(_e, "alive", True):
                        _ep = getattr(_e, attr)
                        _ex = int(_ep.x - cam_x); _ey = int(_ep.y - cam_y)
                        if -radius <= _ex <= SCREEN_WIDTH+radius and -radius <= _ey <= PLAY_H+radius:
                            pygame.draw.circle(screen, col, (_ex, _ey), radius, 2)

            def _hl_food_hud():
                """Highlight the Food: value in the HUD bar."""
                _colony_tag_hl = f" | {colony_names.get(id(anthills[0]),'')}" if anthills and colony_names.get(id(anthills[0])) else ""
                _pre  = f"Score: {game_stats['score']} | {diff_label}{_colony_tag_hl} | {threat_text} | "
                _food_str = f"Food: {game_stats['food']}"
                _pw = font.size(_pre)[0]
                _fw = font.size(_food_str)[0]
                _fh = font.get_height() + 4
                _fs = pygame.Surface((_fw + 8, _fh), pygame.SRCALPHA)
                _fs.fill((_pulse//4, _pulse//3, 0, 120))
                pygame.draw.rect(_fs, _hl_yellow, (0, 0, _fw+8, _fh), 2, border_radius=3)
                screen.blit(_fs, (20 + _pw - 4, 7))

            if _cur_tip == "place_hill":
                pygame.draw.rect(screen, _hl_yellow, hill_btn.inflate(6, 6), 3, border_radius=4)
                for _fs in FOOD_SOURCES:
                    _fsx = int(_fs.x - cam_x); _fsy = int(_fs.y - cam_y)
                    if 0 <= _fsx <= SCREEN_WIDTH and 0 <= _fsy <= PLAY_H:
                        pygame.draw.circle(screen, _hl_yellow, (_fsx, _fsy), 40, 2)

            elif _cur_tip == "forager_intro":
                _hl_map_entities([a for a in ants if a.role == "forager"], 10, _hl_yellow)
                _hl_food_hud()

            elif _cur_tip == "food_counter":
                _hl_food_hud()

            elif _cur_tip == "recruit_hint":
                pygame.draw.rect(screen, _hl_green, forager_btn.inflate(6, 6), 3, border_radius=4)
                pygame.draw.rect(screen, _hl_red,   guard_btn.inflate(6, 6),   3, border_radius=4)

            elif _cur_tip == "tree_intro":
                _hl_tree_node("scout", _hl_yellow)

            elif _cur_tip == "early_guards":
                pygame.draw.rect(screen, _hl_red, guard_btn.inflate(6, 6), 3, border_radius=4)

            elif _cur_tip == "beetle_no_guard":
                pygame.draw.rect(screen, _hl_red, guard_btn.inflate(6, 6), 3, border_radius=4)
                _hl_map_entities(beetles, 14, _hl_red)

            elif _cur_tip == "recruit_guards":
                pygame.draw.rect(screen, _hl_red, guard_btn.inflate(6, 6), 3, border_radius=4)

            elif _cur_tip == "try_scavenger":
                _hl_tree_node("scavenger", _hl_yellow)
                # Also highlight dead enemies on the map
                for _de in dead_enemies:
                    _dx = int(_de.pos.x - cam_x); _dy = int(_de.pos.y - cam_y)
                    if -15 <= _dx <= SCREEN_WIDTH+15 and -15 <= _dy <= PLAY_H+15:
                        pygame.draw.circle(screen, _hl_orange, (_dx, _dy), 10, 2)

            elif _cur_tip == "advance_forager":
                _hl_tree_node("scout", _hl_yellow)

            elif _cur_tip == "try_undertaker":
                _hl_tree_node("undertaker", _hl_yellow)
                # Highlight dead ants with solid fill to emphasise danger
                for _da in dead_ants:
                    _dx = int(_da.pos.x - cam_x); _dy = int(_da.pos.y - cam_y)
                    if -14 <= _dx <= SCREEN_WIDTH+14 and -14 <= _dy <= PLAY_H+14:
                        pygame.draw.circle(screen, _hl_yellow, (_dx, _dy), 12, 3)
                        pygame.draw.circle(screen, (200, 200, 0), (_dx, _dy), 6)

            elif _cur_tip == "caterpillar_eating":
                _hl_map_entities(caterpillars, 16, _hl_red)
                pygame.draw.rect(screen, _hl_red, guard_btn.inflate(6, 6), 3, border_radius=4)

            elif _cur_tip == "lizard_warning":
                _hl_map_entities(lizards, 30, _hl_red)
                pygame.draw.rect(screen, _hl_red, guard_btn.inflate(6, 6), 3, border_radius=4)

            elif _cur_tip == "plenty_food":
                _hl_food_hud()
                pygame.draw.rect(screen, _hl_green, forager_btn.inflate(6, 6), 3, border_radius=4)
                pygame.draw.rect(screen, _hl_green, guard_btn.inflate(6, 6),   3, border_radius=4)

            elif _cur_tip == "poison_ant_explain":
                _hl_tree_node("poison_ant", _hl_orange)

            elif _cur_tip == "leaves_explain":
                # Highlight leaves on map AND the leaf-cutter node in the tree
                for _lf in leaves:
                    if not _lf.falling:
                        _lx = int(_lf.x - cam_x); _ly = int(_lf.y - cam_y)
                        if -30 <= _lx <= SCREEN_WIDTH+30 and -30 <= _ly <= PLAY_H+30:
                            pygame.draw.circle(screen, _hl_green, (_lx, _ly), 20, 2)
                _hl_tree_node("leaf_cutter", _hl_green)

            elif _cur_tip == "leaf_cutter_explain":
                _hl_tree_node("leaf_cutter", _hl_green)
                for _lf in leaves:
                    if not _lf.falling:
                        _lx = int(_lf.x - cam_x); _ly = int(_lf.y - cam_y)
                        if -30 <= _lx <= SCREEN_WIDTH+30 and -30 <= _ly <= PLAY_H+30:
                            pygame.draw.circle(screen, _hl_green, (_lx, _ly), 20, 2)

            elif _cur_tip == "aphid_farm_explain":
                pygame.draw.rect(screen, _hl_green, aphid_farm_btn.inflate(6, 6), 3, border_radius=4)
                _hl_map_entities([a for a in ants if a.role == "aphid_farmer"], 14, _hl_green)

            elif _cur_tip == "enemy_ants_warning":
                # Highlight enemy ants on screen
                for _ea in enemy_ants:
                    if _ea.alive:
                        _eax = int(_ea.pos.x - cam_x); _eay = int(_ea.pos.y - cam_y)
                        if -15 <= _eax <= SCREEN_WIDTH+15 and -15 <= _eay <= PLAY_H+15:
                            pygame.draw.circle(screen, _hl_yellow, (_eax, _eay), 14, 2)

            elif _cur_tip == "enemy_anthill_hint":
                for _eh in enemy_anthills:
                    if _eh.alive:
                        _ex2 = int(_eh.pos.x - cam_x); _ey2 = int(_eh.pos.y - cam_y)
                        if -50 <= _ex2 <= SCREEN_WIDTH+50 and -50 <= _ey2 <= PLAY_H+50:
                            pygame.draw.circle(screen, _hl_yellow, (_ex2, _ey2), 50, 3)

            elif _cur_tip == "forage_hint":
                # Highlight the forage button
                pygame.draw.rect(screen, _hl_yellow, forage_btn.inflate(6, 6), 3, border_radius=4)

            elif _cur_tip == "rally_explain":
                # Highlight the rally button
                pygame.draw.rect(screen, _hl_yellow, rally_btn.inflate(6, 6), 3, border_radius=4)

            elif _cur_tip == "rally_hint":
                _has_guard_hl = any(a.alive and a.role in
                    ("guard","fire_ant","soldier","major_soldier","super_major","poison_ant")
                    for a in ants)
                if _has_guard_hl:
                    pygame.draw.rect(screen, _hl_yellow, rally_btn.inflate(6, 6), 3, border_radius=4)

            elif _cur_tip == "queen_available":
                # Highlight the queen button
                pygame.draw.rect(screen, _hl_yellow, queen_btn.inflate(6, 6), 3, border_radius=4)

            elif _cur_tip == "second_anthill":
                # Highlight all player anthills
                for _sah in anthills:
                    _sax = int(_sah.pos.x - cam_x); _say = int(_sah.pos.y - cam_y)
                    if -40 <= _sax <= SCREEN_WIDTH+40 and -40 <= _say <= PLAY_H+40:
                        pygame.draw.circle(screen, _hl_yellow, (_sax, _say), 36, 3)

            elif _cur_tip == "anthill_under_attack":
                # Highlight damaged anthills
                for _dah in anthills:
                    if _dah.health < _dah.max_health:
                        _dax = int(_dah.pos.x - cam_x); _day = int(_dah.pos.y - cam_y)
                        if -40 <= _dax <= SCREEN_WIDTH+40 and -40 <= _day <= PLAY_H+40:
                            pygame.draw.circle(screen, _hl_yellow, (_dax, _day), 36, 3)

            elif _cur_tip == "colony_name_tip":
                # Highlight the anthill on the map
                for _ah in anthills:
                    _ahx = int(_ah.pos.x - cam_x); _ahy = int(_ah.pos.y - cam_y)
                    if -40 <= _ahx <= SCREEN_WIDTH+40 and -40 <= _ahy <= PLAY_H+40:
                        pygame.draw.circle(screen, _hl_yellow, (_ahx, _ahy), 36, 3)
                # Also highlight the colony tag position in HUD
                _cn_pre = font.size(f"Score: {game_stats['score']} | ")
                pygame.draw.rect(screen, _hl_yellow,
                    pygame.Rect(20 + _cn_pre[0] - 2, 6, 160, font.get_height() + 4), 2, border_radius=3)

            elif _cur_tip in ("bird_warning", "bird_helpful"):
                # Highlight birds if on map, otherwise highlight dead enemies
                _hl_map_entities(birds, 30, _hl_blue)
                for _de in dead_enemies:
                    _dx = int(_de.pos.x - cam_x); _dy = int(_de.pos.y - cam_y)
                    if -12 <= _dx <= SCREEN_WIDTH+12 and -12 <= _dy <= PLAY_H+12:
                        pygame.draw.circle(screen, _hl_orange, (_dx, _dy), 10, 2)

    pygame.display.flip()
    clock.tick(60)