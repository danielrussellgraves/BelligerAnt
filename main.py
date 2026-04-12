import pygame
import random
import math
import array

# ===========================================================================
# BelligerAnt -- main.py
# A real-time strategy game. Build an ant colony, gather food, fight enemies.
# Recruit foragers to collect food and guards to fight. Ants advance into
# specialised roles via two advancement trees (forager line / guard line).
# Forager line: Forager->Scout->Carrier/Porter/Hauler/Scavenger/Harvester/Leaf-Cutter/Aphid Farmer
# Guard line:   Guard->Fire Ant/Poison Ant/Undertaker->Soldier->Major Soldier->Super Major
#               Undertaker->Gravekeeper->Necrophorist
# The game ends when all ants are dead or the last anthill is destroyed.
# ===========================================================================
# ===========================================================================
# CONFIGURATION
# ===========================================================================
# ---------------------------------------------------------------------------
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
CAM_SPEED    = 5    # pixels per frame when scrolling
CAM_MARGIN   = 40   # pixels from screen edge that triggers scroll
_mm_dragging = False  # True while the player is dragging the minimap viewport
edge_scroll_enabled    = False  # toggle for mouse-edge-of-screen camera scrolling (off by default)
enemy_anthill_enabled  = True   # on by default
_enemy_anthill_timer_started = False  # True once timer resets at mult 3.0
_enemy_anthill_next_threshold = 4.0  # next difficulty_mult to spawn an anthill at
rally_point            = None   # (world_x, world_y) or None; guards move here when wandering
rally_target_enemy     = None   # enemy entity to track; guards follow it until it dies or rally expires
build_mode_rally       = False  # True while waiting for player to click a rally location
rally_timer            = 0      # frames remaining on current rally point (0 = none)
rally_cooldown         = 0      # frames until player can set a new rally point
RALLY_DURATION         = 30 * 60  # frames the rally point stays active (30s)
RALLY_COOLDOWN         = 15 * 60  # 15-second cooldown between rally uses
FORAGE_COOLDOWN        = 15 * 60  # 15-second cooldown between forage uses
forage_point           = None     # (wx, wy) — forage destination; ants travel here then forget it
forage_used_once       = False    # True after the player has used forage at least once
forage_cooldown        = 0        # frames remaining on forage cooldown
build_mode_forage      = False    # True while waiting for player to click forage location
_confirm_reset         = False    # True while the "are you sure?" modal is showing
colony_names           = {}       # dict: id(anthill) -> name string
colony_naming_mode     = False    # True while player is typing a colony name
_naming_anthill        = None     # which anthill is being named (index into anthills)
queen_ants             = []       # QueenAnt instances currently walking to a new anthill
defeated_anthills_available = 0   # number of defeated enemy anthills awaiting a queen
UNDERTAKER_DROP_RADIUS   = 150  # undertakers drop bodies this far from the anthill
UNDERTAKER_MIN_CARRY     = 120  # min pixels an undertaker must carry before dropping

# --- Game timer thresholds (in game_timer units at difficulty_speed=1.0) ---
DIFF_MULT_DIVISOR        = 3783  # controls threat escalation speed (lower = faster)
BEGINNER_GRACE_FRAMES    = 7200  # 2-minute grace period for Beginner mode
BEGINNER_BEETLE_DELAY    = 900   # game_timer before first beetle in Beginner
BEGINNER_CAP_THRESHOLD   = 3960  # game_timer before enemy caps lift in Beginner
BIRD_SPAWN_THRESHOLD     = 16000 # game_timer before birds can visit
BIRD_HELPFUL_THRESHOLD   = 12000 # game_timer before bird_helpful tip fires
ANTHILL_MIN_SPAWN_DIST   = 1200  # min px distance between enemy anthill and player anthill
QUEEN_COST               = 2000  # food cost to send a queen to a captured anthill
QUEEN_SPEED              = 1.0   # queen walks slowly — she is precious
QUEEN_MAX_HEALTH         = 100.0  # same as forager — queen is vulnerable while walking
PLAYER_ANTHILL_MAX_HEALTH = 219.0  # HP of each player anthill; enemy ants deal 5 dmg/hit
MIN_ANTLION_INTERVAL     = 12000 # minimum frames between antlion spawns
MIN_LIZARD_INTERVAL      = 16000 # minimum frames between lizard spawns
ANT_SPEED = 1.5         # base movement speed for all ants (pixels/frame)

# --- Health & death ---
# DEATH_CHANCE: random per-frame chance an ant takes stochastic damage
# STOCHASTIC_DAMAGE: HP lost when the random roll triggers
# TOXIC_RADIUS/TOXIC_DAMAGE: dead ant bodies emit a toxic aura after DEATH_GRACE frames
ANT_MAX_HEALTH    = 100.0
DEATH_CHANCE      = 0.00525  # ~0.5% per frame ≈ expected 5 HP loss/s at 60 fps
STOCHASTIC_DAMAGE = 2.5      # HP lost per triggered death chance roll
TOXIC_RADIUS      = 35
TOXIC_DAMAGE      = 0.40  # HP/frame dealt to living ants inside a corpse's aura
_TOXIC_AVOID_RADIUS_SQ = (TOXIC_RADIUS * 2.5) ** 2  # precomputed avoidance zone
DEATH_GRACE       = 240   # frames after death before body emits toxic aura (~4 seconds)

# --- Pheromone grid ---
# Play area divided into GRID_SIZE px cells. Each stores 0-MAX_PHEROMONE.
# Ants deposit pheromone as they move; returning ants deposit 10x stronger.
# Grid evaporates each frame by sqrt(evap_rate).
# Slider range: 0.970 (fast) to 0.999 (slow). Default 0.99108 sits at ~73% of range.
GRID_SIZE = 10
COLS = MAP_W // GRID_SIZE
ROWS = MAP_H // GRID_SIZE
MAX_PHEROMONE = 100.0

MAX_FOOD_COUNT = 247    # max simultaneous food items on the map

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
ADVANCE_COST_GUARD = 11  # +25% advancement cost
FIRE_ANT_MAX_HEALTH    = 200.0
FIRE_ANT_DAMAGE_BEETLE = 54.3375

ADVANCE_COST_UNDERTAKER = 11  # +25% advancement cost
UNDERTAKER_MAX_HEALTH  = 180.0
UNDERTAKER_SPEED       = 2.03

FORAGER_ADVANCE_FOOD      = 3   # food deliveries before a Forager can advance to Scout
ADVANCE_COST_SCOUT = 8  # +25% advancement cost
SCOUT_MAX_HEALTH = 150.0
SCOUT_SPEED      = 2.2
SCOUT_CARRY      = 2

# --- Level 3 ---
FIRE_ANT_ADVANCE_KILLS  = 1
ADVANCE_COST_SOLDIER = 21  # +25% advancement cost
SOLDIER_MAX_HEALTH       = 1000.0
SOLDIER_DAMAGE           = 150.94

SCOUT_ADVANCE_FOOD      = 5    # food deliveries before a Scout can advance
ADVANCE_COST_CARRIER = 15  # +25% advancement cost
CARRIER_MAX_HEALTH       = 250.0
CARRIER_SPEED            = 2.4
CARRIER_CARRY            = 5

ADVANCE_COST_SCAVENGER = 15  # +25% advancement cost
SCAVENGER_MAX_HEALTH   = 200.0
SCAVENGER_SPEED        = 2.4

ADVANCE_COST_POISON_ANT = 11  # +25% advancement cost
POISON_ANT_MAX_HEALTH       = ANT_MAX_HEALTH   # same base stats as soldier
POISON_ANT_DEATH_BURST      = 1050.0           # = 2 × SUPER_MAJOR_DAMAGE (525*2)
POISON_ANT_DEATH_BURST_RANGE = 30              # pixel radius of the Poison Ant death burst

UNDERTAKER_ADVANCE_FOOD  = 4
ADVANCE_COST_GRAVEKEEPER = 21  # +25% advancement cost
GRAVEKEEPER_MAX_HEALTH  = 300.0
GRAVEKEEPER_SPEED       = 2.26

# --- Level 4 ---
SOLDIER_ADVANCE_KILLS      = 1
ADVANCE_COST_MAJOR_SOLDIER = 31  # +25% advancement cost
MAJOR_SOLDIER_MAX_HEALTH  = 2000.0
MAJOR_SOLDIER_DAMAGE      = 301.875

CARRIER_ADVANCE_FOOD       = 7
ADVANCE_COST_PORTER = 31  # +25% advancement cost
PORTER_MAX_HEALTH         = 400.0
PORTER_SPEED              = 2.8
PORTER_CARRY              = 8   # food units carried per trip

SCAVENGER_ADVANCE_FOOD   = 5   # deliveries before a Scavenger can advance to Harvester
ADVANCE_COST_HARVESTER = 31  # +25% advancement cost
HARVESTER_MAX_HEALTH    = 350.0
HARVESTER_SPEED         = 2.8

GRAVEKEEPER_ADVANCE_FOOD = 6
ADVANCE_COST_NECROPHORIST = 31  # +25% advancement cost
NECROPHORIST_MAX_HEALTH  = 500.0
NECROPHORIST_SPEED       = 2.49

# --- Level 5 ---
MAJOR_SOLDIER_ADVANCE_KILLS = 1
ADVANCE_COST_SUPER_MAJOR = 65  # +25% advancement cost
SUPER_MAJOR_MAX_HEALTH    = 3000.0  # HP of Super Major
SUPER_MAJOR_DAMAGE        = 525.0

PORTER_ADVANCE_FOOD         = 12
ADVANCE_COST_HAULER = 65  # +25% advancement cost
HAULER_MAX_HEALTH         = 600.0
HAULER_SPEED              = 3.2
HAULER_CARRY              = 12  # food units carried per trip

# Health regeneration per frame for combat ants when their attack timer is idle
HEALTH_REGEN_RATE       = 0.105
FIRE_ANT_REGEN_RATE     = 0.105
SUPER_MAJOR_REGEN_RATE  = 0.084  # HP/frame regen for Super Major (lower than other combat ants)


# ===========================================================================
# ENEMY ANT COLONY CONSTANTS
# ---------------------------------------------------------------------------
# These values are stubs — tune them once the AI is fleshed out.
# ---------------------------------------------------------------------------
ENEMY_ANT_MAX_HEALTH       = 330.0
ENEMY_ANT_SPEED            = 1.6     # matches second definition
ENEMY_ANT_DAMAGE           = 69.3
ENEMY_ANT_ATTACK_RANGE     = 12      # px — same as beetle
ENEMY_ANT_ATTACK_COOLDOWN  = 60      # frames between attacks
ENEMY_ANT_HUNT_RANGE       = 120     # px before it locks onto a player ant
ENEMY_ANT_WANDER_RANGE     = 150     # px of random wander radius
ENEMY_ANTHILL_HEALTH       = 500.0   # anthill can be destroyed by player ants
ENEMY_ANT_SPAWN_INTERVAL   = 600     # frames between auto-spawns (~10s)
ENEMY_ANT_MAX_POP          = 8       # max simultaneous enemy ants per colony
ENEMY_ANTHILL_SPAWN_DELAY  = 24000   # frames before first enemy colony appears (~6.5 min at normal speed)
# ===========================================================================
# ENEMY SETTINGS
# ===========================================================================
# Beetle: most common enemy. Hunts ants, eats food. Scales with difficulty.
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

# NOTE: Antlion code is NOT currently active. It is preserved here so the
# feature can be re-enabled in the future without rewriting it.
ANTLION_MAX_HEALTH     = 250.0
ANTLION_DAMAGE         = 40.0
ANTLION_PIT_RADIUS     = 40
ANTLION_SPAWN_INTERVAL = 48000
MAX_ANTLIONS           = 2

# Lizard: late-game boss. Spawns at difficulty 4x. Scales with difficulty.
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
ADVANCE_COST_LEAF_CUTTER = 15  # +25% advancement cost
LEAF_CUTTER_MAX_HEALTH   = 175.0 # slightly more than scout (150)
LEAF_CUTTER_SPEED        = round(2.2 * 0.85, 4)  # 15% slower than scout (1.87)
LEAF_CUTTER_ADVANCE_FOOD  = 3     # leaf deliveries before a Leaf-Cutter can advance
ADVANCE_COST_APHID_FARMER = 31  # +25% advancement cost
APHID_FARMER_MAX_HEALTH  = 250.0 # level 3 unit — similar to carrier
APHID_FARMER_SPEED       = 2.4   # same as carrier
APHID_FARM_FOOD_COST     = 500   # food cost to place an aphid farm
APHID_FARM_LEAF_COST     = 4     # leaves required to place an Aphid Farm
APHID_FARM_RADIUS        = 35    # visual/interaction radius of the aphid farm
APHID_FARM_SPAWN_INTERVAL= 180   # frames between aphid food items spawning (~3s)
APHID_FARM_WANDER_RADIUS = 80    # aphid farmers stay within this radius of the farm
LEAF_FALL_SPEED      = 1.2   # pixels per frame while falling
LEAF_SPAWN_INTERVAL  = 1200  # frames between leaf spawns (~20s at 60fps)
MAX_LEAVES           = 12    # maximum leaves on the map at once

# ---------------------------------------------------------------------------
# BIRD constants — a finch/junco that visits occasionally to clear corpses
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
pygame.mixer.pre_init(44100, -16, 2, 512)
pygame.init()
screen = pygame.display.set_mode((SCREEN_WIDTH, SCREEN_HEIGHT))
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
sfx_dead_ant   = make_sound([(D4, 200)])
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
sfx_queen        = make_sound([(E4,80),(A4,80),(B4,80),(E5,80),(B5,250)], volume=0.10)  # regal ascending arpeggio
sfx_leaf_pick    = make_sound([(F_sharp_5, 60), (A4, 60)], volume=0.055)  # leaf picked up
sfx_leaf_place   = make_sound([(A4, 60), (F_sharp_4, 80)], volume=0.055)  # leaf placed/delivered
sfx_aphid_farm   = make_sound([(D5, 80), (F_sharp_5, 80), (A4, 120)], volume=0.07)  # aphid farm placed
sfx_game_over    = make_sound([(D5,100),(A4,100),(F_sharp_4,100),(D4,300)], volume=0.10)  # game over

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
import os as _os
_font_anthill_lbl = None  # lazy-init: cached anthill label surfaces
_DIR = _os.path.dirname(_os.path.abspath(__file__))

# Base / variation tracks (rotate through all for variety)
TRACK_BASE    = _os.path.join(_DIR, "main_ant_theme.mp3")
TRACK_VAR1    = _os.path.join(_DIR, "variation_main_theme_1.mp3")
TRACK_VAR2    = _os.path.join(_DIR, "variation_main_theme_2.mp3")
TRACK_PANIC   = _os.path.join(_DIR, "Ant_Hill_Panic.mp3")
TRACK_PANIC2  = _os.path.join(_DIR, "Ant_Hill_Panic_2.mp3")
TRACK_LIZARD  = _os.path.join(_DIR, "Lizard_Theme.mp3")
TRACK_BIRD    = _os.path.join(_DIR, "Junco_theme.mp3")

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
    except Exception as _e:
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

def _music_tick(difficulty_mult, alive_lizards, lizard_spawn_timer, current_lizard_interval, alive_beetles=0, alive_caterpillars=0):
    """Advance the background music queue. Called once per frame.

    Track priority (highest wins):
      1. Bird override  — TRACK_BIRD, while a bird is on the field
      2. Lizard / imminent — TRACK_LIZARD, when lizard alive or <3s from spawn
      3. Panic mix      — [TRACK_BASE, TRACK_PANIC] alternating, threat >= 3x
      4. Base           — TRACK_BASE only

    When the desired queue changes the current track is restarted immediately.
    Within a queue, the next track starts when the current one ends.
    """
    global _music_q_idx, _music_queue, _current_track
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
    elif (alive_beetles > 0 or alive_caterpillars > 0):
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

# Start with base track
_music_queue = [TRACK_BASE]
_music_q_idx = 0
try:
    _load_track(TRACK_BASE)
except Exception:
    pass

# ===========================================================================
# TERRAIN -- pre-rendered grass surface (built once at startup)
# Layers: tiled colour variation -> pixel grain -> grass blade tufts -> vignette
# ===========================================================================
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
    for y in range(height-TB-20, height-TB):
        d = int(((y-(height-TB-20))/20.0)*40)
        for x in range(width):
            c = surf.get_at((x, y))
            surf.set_at((x, y), (max(0,c[0]-d), max(0,c[1]-d), max(0,c[2]-d)))
    pygame.draw.rect(surf, UI_COLOR, (0, height-TB, width, TB))
    return surf

TERRAIN_SURF = build_terrain(MAP_W, MAP_H + 150)  # +150 for toolbar strip

# ===========================================================================
# PHEROMONE GRID initialisation and slider defaults
# ===========================================================================
pheromone_grid = [[0.0]*ROWS for _ in range(COLS)]

pheromone_influence = 0.73
deposit_strength    = 0.54
evap_rate           = 0.99108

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
    _STYLES = [
        ((60,200,60),  (160,255,140), (40,120,30)),
        ((240,200,40), (255,240,160), (120,90,20)),
        ((200,100,40), (240,180,120), (110,55,15)),
        ((80,190,80),  (180,255,160), (35,110,25)),
    ]

    def __init__(self, source_pos):
        offset = pygame.Vector2(random.uniform(-30,30), random.uniform(-30,30))
        self.pos = source_pos + offset
        rng = random.Random(int(self.pos.x*73 + self.pos.y*37))
        self._style     = rng.choice(Food._STYLES)
        self._rng_seed  = rng.randint(0, 99999)
        self._surf      = self._build_surface()

    def _build_surface(self):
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
    """Player-placed structure that generates passive food while an Aphid Farmer is alive."""
    """Permanent structure placed by the player. Produces food while an aphid
    farmer is alive. Maintains its own stock of honeydew food items displayed
    above the mound; ants collect them like normal food."""

    HONEYDEW_STYLE = ((180, 100, 220), (220, 170, 255), (90, 40, 130))
    MAX_STOCK = 8    # maximum food items on the farm at once

    def __init__(self, x, y):
        self.pos        = pygame.Vector2(x, y)
        self.timer      = APHID_FARM_SPAWN_INTERVAL // 2
        self.farm_foods = []   # Food items sitting on this farm
        self._surf      = self._build_surface()
        # Pre-compute fixed display positions for up to MAX_STOCK items (arc above mound)
        self._food_slots = []
        for i in range(self.MAX_STOCK):
            angle = math.pi + (i / (self.MAX_STOCK - 1)) * math.pi  # arc from left to right above
            r = APHID_FARM_RADIUS * 0.7
            fx = self.pos.x + math.cos(angle) * r
            fy = self.pos.y + math.sin(angle) * r - APHID_FARM_RADIUS * 0.4
            self._food_slots.append(pygame.Vector2(fx, fy))

    def _build_surface(self):
        S = APHID_FARM_RADIUS * 2 + 4
        surf = pygame.Surface((S, S), pygame.SRCALPHA)
        cx = cy = S // 2
        pygame.draw.circle(surf, (80, 160, 60),   (cx,   cy),   APHID_FARM_RADIUS)
        pygame.draw.circle(surf, (110, 200, 80),  (cx-4, cy-4), int(APHID_FARM_RADIUS * 0.65))
        pygame.draw.circle(surf, (150, 230, 110), (cx-6, cy-6), int(APHID_FARM_RADIUS * 0.35))
        pygame.draw.circle(surf, (50, 120, 40), (cx, cy), APHID_FARM_RADIUS, 2)
        return surf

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
            # Find the first unoccupied slot
            occupied = {id(f.pos) for f in self.farm_foods}
            slot = self._food_slots[len(self.farm_foods)]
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
        # Draw the mound — grey tint when no aphid farmer is tending it
        if has_farmer:
            surface.blit(self._surf, (int(self.pos.x - cam_x) - self._surf.get_width()//2,
                                       int(self.pos.y - cam_y) - self._surf.get_height()//2))
        else:
            # Draw greyed-out version
            _gs = self._surf.copy()
            _grey = pygame.Surface(_gs.get_size(), pygame.SRCALPHA)
            _grey.fill((80, 80, 80, 140))
            _gs.blit(_grey, (0, 0), special_flags=pygame.BLEND_RGBA_MULT)
            surface.blit(_gs, (int(self.pos.x - cam_x) - _gs.get_width()//2,
                                int(self.pos.y - cam_y) - _gs.get_height()//2))
        # Only draw food when farmer is alive
        if has_farmer:
            for f in self.farm_foods:
                f.draw(surface)


# ===========================================================================
# BIRD — a small finch or junco that flies in occasionally to eat corpses.
# Eats ~50% of dead ants and 100% of dead beetles/caterpillars.
# Has unlimited health; all ants and enemies flee from it.
# Enters from a random screen edge, wanders eating, then exits.
# ===========================================================================
class Bird:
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
        opp = {'top':'bottom','bottom':'top','left':'right','right':'left'}
        edge = opp.get(self._entry_edge, random.choice(('top','bottom','left','right')))
        if   edge == 'top':    self.target = pygame.Vector2(self.pos.x, -80)
        elif edge == 'bottom': self.target = pygame.Vector2(self.pos.x, MAP_H+80)
        elif edge == 'left':   self.target = pygame.Vector2(-80, self.pos.y)
        else:                  self.target = pygame.Vector2(MAP_W+80, self.pos.y)
        self.state = "exiting"

    def update(self, dead_ants, dead_enemies):
        if not self.alive: return
        self.hop_phase += 0.18

        # While pecking: eat exactly one nearby corpse on the last peck frame, then move on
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
        if not self.alive: return
        if not fast_graphics:
            self.leg_phase  += 0.08
            self.tail_phase += 0.04
        self.tongue_timer  = max(0, self.tongue_timer - 1)
        self.attack_timer  = max(0, self.attack_timer-1)

        nearest_ant, nearest_ant_dist = None, 999999
        for a in ants:
            if a.alive:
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
                # Pick a different target — next nearest ant not near an anthill
                for a in sorted(ants, key=lambda a: self.pos.distance_to(a.pos)):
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
            for a in ants:
                if a.alive and self.pos.distance_to(a.pos) < LIZARD_ATTACK_RANGE:
                    a.health -= self.damage
                    self.attack_timer = LIZARD_ATTACK_COOLDOWN
                    self.tongue_timer = 25
                    break

    def take_damage(self, dmg, game_stats):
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
        EYE_W     = (255, 255, 255)
        EYE_IRIS  = ( 80, 185,  50)   # bright green iris
        EYE_PUP   = (  5,   5,   5)
        EYE_SHINE = (255, 255, 220)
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
        lw = math.sin(self.leg_phase)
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
# ANTLION -- NOT currently active in gameplay (preserved for future use)
# Digs pits that trap passing ants. Spawns when difficulty >= 3x.
# To re-enable: lower ANTLION_SPAWN_INTERVAL and restore HUD display.
# May need optimization before stable and balanced gameplay.
# ===========================================================================
class Antlion:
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
# Hunts ants within BEETLE_ANT_HUNT_RANGE, falls back to eating food.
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

        # Find nearest ant using spatial grid (radius=2 covers up to 240px)
        # Flee from bird
        for _bird in birds:
            if _bird.alive and self.pos.distance_to(_bird.pos) < BIRD_FLEE_RADIUS:
                fd = (self.pos - _bird.pos)
                if fd.length() > 0:
                    self.pos += fd.normalize() * self.speed * 2.0
                    self.pos.x = max(5, min(MAP_W-5, self.pos.x))
                    self.pos.y = max(5, min(MAP_H-5, self.pos.y))
                return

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
    return min((h.pos for h in anthills), key=lambda p: pos.distance_to(p))


def _advance_anthill_threshold(current_mult):
    """Advance the enemy anthill spawn threshold to the next interval.
    Below threat 10: every 1.0 level. At/above threat 10: every 0.5 levels."""
    global _enemy_anthill_next_threshold
    _step = 0.5 if current_mult >= 10.0 else 1.0
    _base = round(_enemy_anthill_next_threshold * 2) / 2  # snap to 0.5 grid
    _enemy_anthill_next_threshold = _base + _step


# Pre-built lookup for fast-graphics ant rendering — avoids rebuilding per draw call.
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
        
        self.last_grid_pos = (int(x // GRID_SIZE), int(y // GRID_SIZE))
        self.stuck_timer   = 0
        
        self.kill_count    = 0.0
        self.food_delivered= 0
        self.branch_val    = random.random()
        self._evo_offset   = random.randint(0, 1)  # stagger evolution checks across frames
        self._carried_leaf  = None   # Leaf object this ant is carrying (leaf_cutter only)
        self._lc_target_leaf = None  # Leaf this ant is assigned to fetch
        self._detour        = None   # temporary waypoint set by leaf push_away
        self._follows_rally = False  # set once per rally; 50% chance for guard-class ants
        self._forage_target  = None   # set once per forage call; forager heads here then forgets
        self._body_pickup_pos = None  # world pos where undertaker picked up a body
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
        """Check if this ant meets the criteria to advance to the next role.
        Deducts food cost and updates self.role if advancement_toggles allow it."""
        """Check evolution conditions and upgrade this ant if met.
        branch_val (set at birth) determines which path is chosen when
        multiple evolution options are toggled on simultaneously."""
        global seen_roles, advancement_toggles
        initial_role = self.role
        
        if self.role == "guard" and self.kill_count >= GUARD_ADVANCE_KILLS:
            want_fire  = advancement_toggles.get("fire_ant",   False)
            want_under = advancement_toggles.get("undertaker", False)
            want_poison = advancement_toggles.get("poison_ant", False)
            chosen = None
            if want_fire and want_under and want_poison:
                r = self.branch_val
                chosen = "fire_ant" if r < 0.50 else ("undertaker" if r < 0.90 else "poison_ant")
            elif want_fire and want_under:   chosen = "fire_ant" if self.branch_val < 0.57 else "undertaker"
            elif want_fire and want_poison: chosen = "fire_ant" if self.branch_val < 0.86 else "poison_ant"
            elif want_under and want_poison:chosen = "undertaker" if self.branch_val < 0.85 else "poison_ant"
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
            want_major = advancement_toggles.get("carrier", False)
            want_scav  = advancement_toggles.get("scavenger", False)
            want_lc    = advancement_toggles.get("leaf_cutter", False)
            # Weighted branch selection: carrier 60%, scavenger 20%, leaf_cutter 20%
            chosen = None
            opts = ([("carrier",    0.60)] if want_major else []) +                    ([("scavenger",  0.20)] if want_scav  else []) +                    ([("leaf_cutter",0.20)] if want_lc    else [])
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
                return  # skip carrier check below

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
            pass  # aphid_farmer is currently terminal — further upgrades coming soon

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
        
        if pygame._frame_counter % 2 == self._evo_offset:
            self.check_evolution(game_stats)

        if self.repulsion_timer > 0:
            self.repulsion_timer -= 1
            self.pos += self.repulsion_dir * self.speed * 1.3
            self.pos.x = max(5, min(MAP_W-5, self.pos.x))
            self.pos.y = max(5, min(MAP_H-5, self.pos.y))
            self.angle = math.degrees(math.atan2(self.repulsion_dir.y, self.repulsion_dir.x))
            self.leg_phase += 0.22
            return

        if (not fast_graphics or pygame._frame_counter % 2 == 0) and random.random() < DEATH_CHANCE: self.health -= STOCHASTIC_DAMAGE
        if not self._is_retrieval and dead_ants and (not fast_graphics or pygame._frame_counter % 3 == int(self.pos.x) % 3):
            _AVOID_RADIUS_SQ = _TOXIC_AVOID_RADIUS_SQ  # precomputed module constant
            for da in _dead_ant_grid.nearby(self.pos.x, self.pos.y):
                _da_vec = self.pos - da.pos
                _da_dist_sq = _da_vec.length_squared()
                if _da_dist_sq < 1225:  # TOXIC_RADIUS^2 — take damage
                    self.health -= TOXIC_DAMAGE
                elif _da_dist_sq < _AVOID_RADIUS_SQ and self.state == "wandering":
                    # Steer away from dead ant pile during wandering
                    if _da_dist_sq > 0:
                        away = _da_vec.normalize() * TOXIC_RADIUS * 1.5
                        self.target = pygame.Vector2(
                            max(15, min(MAP_W-15, self.pos.x + away.x)),
                            max(15, min(MAP_H-15, self.pos.y + away.y))
                        )
                    break
        if self.health <= 0:
            self._die(dead_ants, game_stats); return

        self.attack_timer = max(0, self.attack_timer-1)
        
        if self._is_regen and self.attack_timer == 0:
            if self.role == "fire_ant":
                regen = FIRE_ANT_REGEN_RATE
            elif self.role == "super_major":
                regen = SUPER_MAJOR_REGEN_RATE
            else:
                regen = HEALTH_REGEN_RATE
            self.health = min(self.max_health, self.health + regen)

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
                    self.attack_timer = BEETLE_ATTACK_COOLDOWN
                    break

        # Attack enemy ants and enemy anthill if in range (combat roles only)
        if self._is_combat and self.attack_timer == 0:
            for _e in _enemy_grid.nearby(self.pos.x, self.pos.y):
                if not _e.alive: continue
                if isinstance(_e, EnemyAnt):
                    if self.pos.distance_to(_e.pos) < self.atk_range + BEETLE_ATTACK_RANGE:
                        _e.take_damage(self.atk_dmg)
                        self.attack_timer = BEETLE_ATTACK_COOLDOWN
                        if not _e.alive:
                            self.kill_count += 1
                        break
            if self.attack_timer == 0:  # no enemy ant hit — try anthill
                for _eh in enemy_anthills:
                    if _eh.alive and self.pos.distance_to(_eh.pos) < self.atk_range + 20:
                        _eh.take_damage(self.atk_dmg)
                        self.attack_timer = BEETLE_ATTACK_COOLDOWN
                        break

        gx, gy = int(self.pos.x//GRID_SIZE), int(self.pos.y//GRID_SIZE)
        if not fast_graphics and 0<=gx<COLS and 0<=gy<ROWS and pygame._frame_counter % 2 == 0:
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

        # Bird flee — ALL ants (combat and noncombat) run from the bird
        for _bird in birds:
            if _bird.alive and self.pos.distance_to(_bird.pos) < BIRD_FLEE_RADIUS:
                fd = (self.pos - _bird.pos)
                if fd.length() > 0:
                    self.pos += fd.normalize() * self.speed * 2.0
                    self.pos.x = max(5, min(MAP_W-5, self.pos.x))
                    self.pos.y = max(5, min(MAP_H-5, self.pos.y))
                if self.state != "carrying_body":
                    return  # skip state machine while fleeing (not if carrying)

        # Fleeing logic — use spatial grid to avoid scanning all enemies
        # Ants committed to delivering push through enemy ants (so food always gets home)
        # but still flee from deadly threats like beetles and lizards.
        _delivering = self.state in ("returning", "carrying_enemy", "carrying_body")
        if self._is_noncombat:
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
                        self.pos += fd.normalize() * _flee_spd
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
                _thresh = 300 if isinstance(_e, Lizard) else 150
                d = self.pos.distance_to(_e.pos)
                if d < _best_d and d < _thresh:
                    _best_d, _best_e = d, _e
            target_enemy = _best_e

            if target_enemy:
                self.target = target_enemy.pos
                if self.pos.distance_to(self.target) > 2:
                    move_dir = (self.target - self.pos).normalize()
                self.pos += move_dir * self.speed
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
                        self._body_pickup_pos = pygame.Vector2(self.pos)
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
                    for f in food_list:
                        if self.pos.distance_to(f.pos) < 80:
                            # Skip food items that are inside a settled leaf
                            _f_in_leaf = any(
                                math.hypot(f.pos.x - _lx, f.pos.y - _ly) < LEAF_RADIUS
                                for _lx, _ly in _settled_leaves
                            )
                            if not _f_in_leaf:
                                self.target = f.pos; self.state = "gathering"; break
                            
            # Forage call: half of foragers head to forage_point then forget it.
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
            if rally_point is not None and self.role in _RALLY_ROLES and self._follows_rally:
                _rp = pygame.Vector2(rally_point)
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
            # Skip generic wander target if rally or forage is directing this ant
            if not _has_forage and not _rally_active_for_ant and (self.pos.distance_to(self.target) < 10 or self.wander_timer <= 0):
                tx = self.pos.x + random.randint(-120,120)
                ty = self.pos.y + random.randint(-120,120)
                tx = max(15, min(MAP_W-15, tx))
                ty = max(15, min(MAP_H-15, ty))
                # Avoid picking a wander target inside a settled leaf
                if not any(math.hypot(tx-_lx, ty-_ly) < LEAF_RADIUS+10
                           for _lx, _ly in _settled_leaves):
                    self.target = pygame.Vector2(tx, ty)
                self.wander_timer = random.randint(40, 100)
            self.wander_timer -= 1
            
            if self.pos.distance_to(self.target) > 1:
                move_dir = (self.target - self.pos).normalize()
                home_pos = _nearest_anthill_pos(self.pos)
                near_home = self.pos.distance_to(home_pos) < 80
                
                if not fast_graphics and not near_home and 0<=gx<COLS and 0<=gy<ROWS and pheromone_grid[gx][gy] > 0.1 and len(active_pheromone_cells) < 8000:
                    ar = math.radians(self.angle)
                    s_dist = 18
                    s_ang = math.radians(35)
                    
                    f_pos = self.pos + pygame.Vector2(math.cos(ar), math.sin(ar)) * s_dist
                    l_pos = self.pos + pygame.Vector2(math.cos(ar-s_ang), math.sin(ar-s_ang)) * s_dist
                    r_pos = self.pos + pygame.Vector2(math.cos(ar+s_ang), math.sin(ar+s_ang)) * s_dist
                    
                    ph_f, ph_l, ph_r = _get_ph(f_pos), _get_ph(l_pos), _get_ph(r_pos)
                    mx_ph = max(ph_f, ph_l, ph_r)
                    
                    if mx_ph > 0.01:
                        best_pos = f_pos
                        if mx_ph == ph_l and ph_l > ph_f: best_pos = l_pos
                        if mx_ph == ph_r and ph_r > ph_l and ph_r > ph_f: best_pos = r_pos
                        
                        # Don't follow pheromones toward a settled leaf
                        # (uses the _settled_leaves cache built once per frame)
                        _near_leaf = any(
                            math.hypot(best_pos.x - _lx, best_pos.y - _ly) < LEAF_RADIUS + 6
                            for _lx, _ly in _settled_leaves
                        )
                        if not _near_leaf:
                            tv  = (best_pos - self.pos).normalize()
                            inf = pheromone_influence * 0.8
                            move_dir = (move_dir*(1-inf) + tv*inf).normalize()

        elif self.state == "carrying_body":
            # Undertaker carries dead ants to a fixed drop point computed at pickup.
            # The drop point never changes mid-journey, preventing oscillation.
            # (Body position synced to ant after all movement at bottom of update)
            # Fallback: if drop point is missing, compute it now (should not happen)
            if self._carry_drop is None:
                # print(f"[DIAG] carrying_body: _carry_drop is None! role={self.role} pos={self.pos}")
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
                self.dead_body = None; self._body_pickup_pos = None
                self._carry_angle = None; self._carry_drop = None
                self.state = "wandering"

        elif self.state in ("returning", "carrying_enemy"):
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
                    game_stats['score'] += self.dead_body.food_value * 5
                    self.kill_count += 1; self.food_delivered += 1
                    play_sound(sfx_dead_enemy)
                elif self.state == "returning":
                    game_stats['food'] += self.carry_amount; game_stats['score'] += self.carry_amount * 5
                    self.food_delivered += 1
                    play_sound(sfx_food)
                self.dead_body = None; self.state = "wandering"

        elif self.state == "gathering":
            if self.pos.distance_to(self.target) > 2:
                move_dir = (self.target - self.pos).normalize()
            food_found = False
            for f in food_list[:]:
                if self.pos.distance_to(f.pos) < 10:
                    food_list.remove(f); self.state = "returning"; food_found = True; break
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
                self.wander_timer -= 1
                if self.pos.distance_to(self.target) > 1:
                    move_dir = (self.target - self.pos).normalize()

        elif self.role == "aphid_farmer" and self.state == "wandering":
            # Aphid farmers patrol near the aphid farm rather than roaming freely
            if (aphid_farms and self.pos.distance_to(self.target) < 10) or self.wander_timer <= 0:
                if aphid_farms:
                    _af = aphid_farms[0]
                    angle = random.uniform(0, math.pi * 2)
                    r     = random.uniform(10, APHID_FARM_WANDER_RADIUS)
                    tx    = _af.pos.x + math.cos(angle) * r
                    ty    = _af.pos.y + math.sin(angle) * r
                else:
                    tx = self.pos.x + random.randint(-120, 120)
                    ty = self.pos.y + random.randint(-120, 120)
                self.target = pygame.Vector2(max(15, min(MAP_W-15, tx)),
                                             max(15, min(MAP_H-15, ty)))
                self.wander_timer = random.randint(60, 150)
            self.wander_timer -= 1
            if self.pos.distance_to(self.target) > 1:
                move_dir = (self.target - self.pos).normalize()

        elif self.state == "lc_placing":
            # Walk to _lc_place_target, then drop the leaf there
            tgt = getattr(self, '_lc_place_target', None)
            if tgt is None:
                self.state = "lc_carrying"
            else:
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
            if (gx, gy) == self.last_grid_pos: self.stuck_timer += 1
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
        """Mark ant dead, release any carried body, trigger Berserker death burst."""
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

        dead_ants.append(self)
        play_sound(sfx_ally_die)

    # Class-level role property cache: {role: (body_col, leg_col, eye_col, size_mult, sol)}
    _role_props = {}

    def draw(self, surface):
        if not self.alive: return
        cx, cy  = int(self.pos.x - cam_x), int(self.pos.y - cam_y)
        ar      = math.radians(self.angle)
        ca, sa  = math.cos(ar), math.sin(ar)
        px, py  = -sa, ca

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

        bob       = math.sin(self.leg_phase*1.5)*0.6
        size_mult = 1.0
        
        # --- Forager line: dark grey (base) → near-black (top) ---
        if   self.role == "hauler": body_col=( 18, 18, 18); leg_col=(  8,  8,  8); eye_col=(140,140,140); size_mult=2.1; sol=False
        elif self.role == "porter":  body_col=( 30, 30, 30); leg_col=( 16, 16, 16); eye_col=(130,130,130); size_mult=1.8; sol=False
        elif self.role == "carrier":  body_col=( 48, 48, 48); leg_col=( 28, 28, 28); eye_col=(125,125,125); size_mult=1.5; sol=False
        elif self.role == "scout": body_col=( 65, 65, 65); leg_col=( 42, 42, 42); eye_col=(120,120,120); size_mult=1.2; sol=False
        # Scavenger branch: warm brown
        elif self.role == "leaf_cutter":   body_col=( 40, 160, 40); leg_col=( 20, 110, 20); eye_col=(200,255,200); size_mult=1.4; sol=False
        elif self.role == "aphid_farmer":   body_col=( 20, 180, 140); leg_col=( 10, 120,  90); eye_col=(180,255,230); size_mult=1.7; sol=False
        elif self.role == "harvester":     body_col=(140, 85, 30); leg_col=( 95, 55, 15); eye_col=(255,210,140); size_mult=1.6; sol=False
        elif self.role == "scavenger":     body_col=(115, 68, 22); leg_col=( 78, 44, 12); eye_col=(240,195,120); size_mult=1.3; sol=False
        # --- Soldier line: deep crimson → blazing orange-gold ---
        elif self.role == "super_major":    body_col=(255,160, 20); leg_col=(195,105,  8); eye_col=(255,255,220); size_mult=2.7; sol=True
        elif self.role == "major_soldier":   body_col=(240,100, 10); leg_col=(180, 60,  5); eye_col=(255,240,180); size_mult=2.2; sol=True
        elif self.role == "soldier":   body_col=(220, 50, 20); leg_col=(160, 25,  8); eye_col=(255,220,140); size_mult=1.8; sol=True
        elif self.role == "fire_ant":      body_col=(195, 30, 15); leg_col=(140, 12,  6); eye_col=(255,200,100); size_mult=1.4; sol=True
        elif self.role == "guard":       body_col=(160, 20, 10); leg_col=(110, 10,  5); eye_col=(255,180, 80); size_mult=1.0; sol=True
        # Undertaker branch: black body, green eyes deepening each tier
        elif self.role == "necrophorist":   body_col=( 18, 30, 18); leg_col=(  8, 15,  8); eye_col=( 50,255, 80); size_mult=1.8; sol=False
        elif self.role == "gravekeeper":   body_col=( 25, 42, 25); leg_col=( 12, 22, 12); eye_col=( 60,220, 70); size_mult=1.5; sol=False
        elif self.role == "undertaker":    body_col=( 35, 55, 35); leg_col=( 18, 30, 18); eye_col=( 70,190, 60); size_mult=1.2; sol=False
        # Poison Ant: vivid magenta
        elif self.role == "poison_ant":     body_col=(185, 20,160); leg_col=(130,  8,110); eye_col=(255,180,255); size_mult=1.0; sol=True
        # Base forager fallback
        else:                              body_col=( 85, 85, 85); leg_col=( 55, 55, 55); eye_col=(115,115,115); sol=False
            
        for j, along in enumerate((-2,1,4)):
            for side in (-1,1):
                wave = math.sin(self.leg_phase+j*1.1*side)*1.5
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
        
        if self.state == "returning":
            pygame.draw.circle(surface,(80,255,80),(int(abx-ca*4*size_mult), int(aby-sa*4*size_mult+bob)), max(1, int(2*size_mult)))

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
class Anthill:
    def __init__(self, x, y):
        self.pos        = pygame.Vector2(x, y)
        self.rect       = pygame.Rect(x-20, y-20, 40, 40)
        self.last_spawn = pygame.time.get_ticks()
        self.health     = PLAYER_ANTHILL_MAX_HEALTH
        self.max_health = PLAYER_ANTHILL_MAX_HEALTH
        self._surf      = self._build_surface()

    def _build_surface(self):
        rng=random.Random(int(self.pos.x*31+self.pos.y*17))
        S=90; cx=cy=S//2
        surf=pygame.Surface((S,S),pygame.SRCALPHA)
        shadow=pygame.Surface((S,S),pygame.SRCALPHA)
        pygame.draw.ellipse(shadow,(0,0,0,50),(cx-34,cy-10,68,22)); surf.blit(shadow,(0,0))
        for rx,ry,col in [(32,20,(100,65,25)),(27,17,(128,85,38)),(22,14,(152,102,50)),
                           (16,10,(172,118,62)),(10,6,(192,136,74)),(5,3,(210,158,92))]:
            pygame.draw.ellipse(surf,col,(cx-rx,cy-ry,rx*2,ry*2))
        for _ in range(70):
            tx=cx+rng.randint(-24,24); ty=cy+rng.randint(-14,14)
            pygame.draw.circle(surf,rng.choice([(95,60,20),(145,95,44),(180,128,65)]),(tx,ty),rng.randint(1,3))
        for _ in range(12):
            a=rng.uniform(0,math.pi*2); d=rng.uniform(24,31)
            px2=int(cx+math.cos(a)*d); py2=int(cy+math.sin(a)*d*0.52)
            pcol=rng.choice([(158,138,108),(138,118,92),(172,152,118)])
            pw,ph2=rng.randint(4,7),rng.randint(3,5)
            pygame.draw.ellipse(surf,pcol,(px2-pw//2,py2-ph2//2,pw,ph2))
        pygame.draw.ellipse(surf,(38,20,6),(cx-8,cy-3,16,11))
        pygame.draw.ellipse(surf,(18,8,2), (cx-5,cy-2,11,8))
        pygame.draw.ellipse(surf,(8,3,0),  (cx-3,cy-1,7,5))
        for i in range(14):
            a=math.pi*1.1+i*0.08
            surf.set_at((int(cx+math.cos(a)*18), int(cy+math.sin(a)*11)),(218,172,105,200))
        for _ in range(4):
            a=rng.uniform(math.pi*0.6,math.pi*1.4); d=rng.uniform(10,20)
            tx=int(cx+math.cos(a)*d); ty=int(cy+math.sin(a)*d*0.6)
            tx2=int(tx+math.cos(a+rng.uniform(-0.4,0.4))*rng.randint(5,9))
            ty2=int(ty+math.sin(a+rng.uniform(-0.4,0.4))*rng.randint(3,6))
            pygame.draw.line(surf,(80,50,20),(tx,ty),(tx2,ty2),1)
        return surf

    def update(self, ant_list):
        pass  # auto-spawning removed; ants are created manually by the player

    def draw(self, surface):
        S=self._surf.get_width()
        surface.blit(self._surf,(int(self.pos.x - cam_x)-S//2, int(self.pos.y - cam_y)-S//2))
        # Draw health bar only when damaged
        if self.health < self.max_health:
            _bw = 60; _bh = 5
            _bx = int(self.pos.x - cam_x) - _bw//2
            _by = int(self.pos.y - cam_y) - S//2 - 10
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
                               int(self.pos.y - cam_y) - S//2 - _ns.get_height() - _name_offset))


# ===========================================================================
# --- Constants --------------------------------------------------------------
ENEMY_ANT_MAX_HEALTH    = 330.0  # HP of each enemy ant
ENEMY_ANT_SPEED         = 1.6    # slightly faster than base player ants
ENEMY_ANT_DAMAGE        = 69.3  # damage per hit to player ants and anthill
ENEMY_ANT_ATTACK_RANGE  = 14     # pixel radius for melee contact
ENEMY_ANT_ATTACK_COOL   = 50     # frames between attacks
ENEMY_ANT_REGEN_RATE    = 0.08   # HP regenerated per frame when not attacking
ENEMY_ANT_HUNT_RANGE    = 350    # px radius enemy ants use to detect and hunt player entities
ENEMY_ANT_RETURN_DIST   = 900    # legacy; return-home check is disabled — ants pursue freely
ENEMY_ANT_HILL_DAMAGE   = 5.0    # damage per hit to player anthill

ENEMY_ANTHILL_MAX_HEALTH   = 17250.0  # HP of each enemy anthill
ENEMY_ANTHILL_SPAWN_INTERVAL = 497   # frames between normal enemy ant spawns
ENEMY_ANTHILL_MAX_ANTS      = 8      # max live enemy ants per colony at once
ENEMY_ANTHILL_INITIAL_ANTS  = 3      # ants spawned immediately on placement

# Body colours for enemy ants — dark red/maroon to distinguish from player ants
# Enemy ants: vivid orange-red body, dark legs, bright white eyes
_ENEMY_ANT_BODY  = (200,  50,  10)   # deep orange-red
_ENEMY_ANT_LEG   = ( 80,  20,   5)   # dark brown
_ENEMY_ANT_EYE   = (255, 255, 200)   # bright near-white
_ENEMY_ANT_MAND  = (255, 180,  50)   # gold mandibles to look aggressive


class QueenAnt:
    """A royal queen ant walking from the original anthill to a captured enemy
    anthill. Once she arrives the enemy anthill becomes a second player anthill.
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

    def update(self, enemy_ants, beetles, caterpillars, lizards, antlions):
        """Move toward the target anthill; take damage from enemies en route."""
        if not self.alive:
            return
        dest = self.target_anthill.pos
        dist = self.pos.distance_to(dest)
        if dist > 6:
            move = (dest - self.pos).normalize() * self.speed
            self.pos += move
            self.angle = math.degrees(math.atan2(move.y, move.x))
            self.leg_phase += 0.18
            self.pos.x = max(5, min(MAP_W - 5, self.pos.x))
            self.pos.y = max(5, min(MAP_H - 5, self.pos.y))
        else:
            # Arrived — only convert if the target anthill is actually defeated
            if not self.target_anthill.alive:
                new_ah = Anthill(self.target_anthill.pos.x, self.target_anthill.pos.y)
                anthills.append(new_ah)
                self.alive = False  # queen's job is done
                play_sound(sfx_queen)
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

    def update(self, player_ants, player_anthills, game_stats):
        """AI tick: wander → hunt player ants/anthill → attack → return home.
        Also fights beetles and caterpillars that get in range.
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
                    if _a.health <= 0:
                        _a.alive = False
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
                self.target = pygame.Vector2(getattr(nearest, 'pos', nearest.pos))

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

            # No return distance limit — enemy ants pursue until they find a target

        elif self.state == "returning":
            self.target = pygame.Vector2(self.home_pos)
            dist_home = self.pos.distance_to(self.home_pos)
            if dist_home < 20:
                self.state = "wandering"
            else:
                move_dir = (self.home_pos - self.pos).normalize()

        # Move and clamp
        if move_dir.length() > 0:
            self.pos += move_dir * self.speed
            self.angle = math.degrees(math.atan2(move_dir.y, move_dir.x))
            if not fast_graphics:
                self.leg_phase += 0.18
        self.pos.x = max(5, min(MAP_W - 5, self.pos.x))
        self.pos.y = max(5, min(MAP_H - 5, self.pos.y))
        self.pos.y = max(5, min(MAP_H - 5, self.pos.y))

    def draw(self, surface):
        if not self.alive:
            return
        cx, cy = int(self.pos.x - cam_x), int(self.pos.y - cam_y)
        ar = math.radians(self.angle)
        ca, sa = math.cos(ar), math.sin(ar)
        px, py = -sa, ca

        if fast_graphics:
            pygame.draw.circle(surface, _ENEMY_ANT_BODY, (cx, cy), 5)
            pygame.draw.rect(surface, (200, 0, 0),
                             (cx - 10, cy - 12, int(20 * self.health / self.max_health), 2))
            return

        size_mult = 1.4   # larger than player ants to be visually distinct
        # Legs
        for j, along in enumerate((-2, 1, 4)):
            for side in (-1, 1):
                bx = int(cx + ca*along*size_mult + px*2*size_mult*side)
                by = int(cy + sa*along*size_mult + py*2*size_mult*side)
                leg_ph = self.leg_phase + j * 0.8 + (0 if side == 1 else math.pi)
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
        # Health bar
        bar_w = 16
        bar_x, bar_y = cx - bar_w//2, cy - 12
        pygame.draw.rect(surface, (80, 0, 0), (bar_x, bar_y, bar_w, 3))
        pygame.draw.rect(surface, (220, 30, 30),
                         (bar_x, bar_y, int(bar_w * self.health / self.max_health), 3))


class EnemyAnthill:
    """The enemy colony's base. Spawns EnemyAnts and can be destroyed.

    Placed once per game at a random location on the map, well away from
    the player's starting area. When destroyed the enemy ant spawner stops.
    """

    def __init__(self):
        # Spawn in the opposite quadrant from the player anthill
        # (or random if no anthill placed yet — caller should pass hint)
        margin = 200
        self.pos = pygame.Vector2(
            random.randint(MAP_W//2, MAP_W - margin),
            random.randint(MAP_H//2, MAP_H - margin)
        )
        self.health      = ENEMY_ANTHILL_MAX_HEALTH
        self.max_health  = ENEMY_ANTHILL_MAX_HEALTH
        self.alive       = True
        self.spawn_timer = ENEMY_ANTHILL_SPAWN_INTERVAL // 2  # half-interval head-start
        self.under_attack_timer = 0  # frames since last hit; >0 triggers surge spawning
        self._surf       = self._build_surface()

    def _build_surface(self):
        """Draw a dark reddish mound to visually contrast with the player's hill."""
        rng = random.Random(int(self.pos.x * 13 + self.pos.y * 7))
        S = 90; cx = cy = S // 2
        surf   = pygame.Surface((S, S), pygame.SRCALPHA)
        shadow = pygame.Surface((S, S), pygame.SRCALPHA)
        pygame.draw.ellipse(shadow, (0,0,0,50), (cx-34, cy-10, 68, 22))
        surf.blit(shadow, (0,0))
        # Reddish dirt layers
        for rx, ry, col in [
            (32, 20, ( 80, 20, 10)),
            (27, 17, (100, 30, 15)),
            (22, 14, (120, 40, 18)),
            (16, 10, (140, 50, 20)),
            (10,  6, (160, 60, 22)),
            ( 5,  3, (180, 70, 25)),
        ]:
            pygame.draw.ellipse(surf, col, (cx-rx, cy-ry, rx*2, ry*2))
        # Texture dots
        for _ in range(60):
            tx = cx + rng.randint(-22, 22); ty = cy + rng.randint(-12, 12)
            pygame.draw.circle(surf, rng.choice([(75,15,8),(115,38,18),(155,55,20)]),
                               (tx, ty), rng.randint(1, 3))
        # Dark entrance
        pygame.draw.ellipse(surf, (25,  5,  2), (cx-8,  cy-3, 16, 11))
        pygame.draw.ellipse(surf, ( 8,  1,  0), (cx-5,  cy-2, 11,  8))
        return surf

    def take_damage(self, dmg):
        """Called by player combat ants attacking this anthill."""
        global defeated_anthills_available
        self.health -= dmg
        self.under_attack_timer = 15 * 60  # 15 seconds of surge spawning
        if self.health <= 0 and self.alive:
            self.health = 0
            self.alive  = False
            game_stats["score"] += 500  # bonus for destroying enemy anthill
            defeated_anthills_available += 1  # player can now send a queen here

    def update(self, enemy_ants):
        """Tick the spawn timer; create a new enemy ant when ready.
        While under attack (hit in past 15s) spawn rate increases 8× (tick=8)."""
        if not self.alive:
            return
        if self.health <= 0:
            self.alive = False
            return
        # Tick the under-attack window
        if self.under_attack_timer > 0:
            self.under_attack_timer -= 1
        alive_count = sum(1 for a in enemy_ants if a.alive)
        # Per-difficulty enemy ant cap per colony
        if   difficulty_speed == 0.8: _ant_cap = 3   # Beginner
        elif difficulty_speed == 1.8: _ant_cap = 11  # Hard
        elif difficulty_speed == 2.7: _ant_cap = 15  # Extreme
        else:                         _ant_cap = ENEMY_ANTHILL_MAX_ANTS  # Normal (8)
        if alive_count >= _ant_cap:
            return
        # Surge: 8× faster spawn rate while under attack; base interval scales with difficulty
        _base_interval = max(60, int(ENEMY_ANTHILL_SPAWN_INTERVAL / difficulty_speed))
        tick = 8 if self.under_attack_timer > 0 else 1  # 8× faster spawn rate while under attack
        self.spawn_timer -= tick
        if self.spawn_timer <= 0:
            self.spawn_timer = _base_interval
            enemy_ants.append(EnemyAnt(self.pos.x, self.pos.y, self.pos))

    def draw(self, surface):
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
                surface.blit(_dlbl, (cx - _dlbl.get_width()//2, cy - S//2 - _dlbl.get_height() - 2))
            return
        surface.blit(self._surf, (cx - S//2, cy - S//2))
        # Health bar
        bar_w = 50
        bx, by = cx - bar_w//2, cy - S//2 - 8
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

# Pheromone grid sampler — module-level so it isn't recreated on every ant update()
def _get_ph(p):
    """Sample the pheromone grid at world position p (pygame.Vector2).
    Returns 0.0 if the position is out of bounds."""
    gx, gy = int(p.x // GRID_SIZE), int(p.y // GRID_SIZE)
    if 0 <= gx < COLS and 0 <= gy < ROWS:
        return pheromone_grid[gx][gy]
    return 0.0

# SpatialGrid divides the play area into SPATIAL_CELL×SPATIAL_CELL pixel buckets.
# Entities are inserted by position each frame; nearby() returns all objects
# within a (2*radius+1)² neighbourhood of cells — O(1) vs O(n) linear scan.
class SpatialGrid:
    """Uniform spatial hash grid for O(1) average neighbour lookups.
    Used to avoid O(n²) ant-vs-enemy distance checks each frame.

    Cell size is SPATIAL_CELL pixels. Objects are inserted each frame
    and queried by nearby() for combat, toxicity, and threat detection."""
    def __init__(self):
        self._grid = {}

    def clear(self):
        self._grid.clear()

    def insert(self, obj, x, y):
        key = (int(x) // SPATIAL_CELL, int(y) // SPATIAL_CELL)
        if key in self._grid:
            self._grid[key].append(obj)
        else:
            self._grid[key] = [obj]

    def nearby(self, x, y, radius=1):
        """Yield all objects in the (2*radius+1)² neighbourhood of cell (x,y).
        radius=1 covers a 3×3 block — sufficient for all interaction distances
        up to SPATIAL_CELL * (radius+1) = 160px."""
        cx, cy = int(x) // SPATIAL_CELL, int(y) // SPATIAL_CELL
        for dx in range(-radius, radius + 1):
            for dy in range(-radius, radius + 1):
                cell = self._grid.get((cx + dx, cy + dy))
                if cell:
                    yield from cell

# One grid per entity type that participates in proximity queries
_ant_grid      = SpatialGrid()   # live ants  — queried by beetles
_enemy_grid    = SpatialGrid()   # live enemies (beetles+cats+lizards) — queried by ants
_dead_ant_grid = SpatialGrid()   # toxic dead ants — queried by live ants

# Pre-allocated overlay surfaces — reused every frame to avoid memory allocation.
_ph_overlay      = pygame.Surface((SCREEN_WIDTH, PLAY_H), pygame.SRCALPHA)
_dark_overlay    = pygame.Surface((SCREEN_WIDTH, PLAY_H), pygame.SRCALPHA)
_dark_overlay.fill((0, 0, 0, 150))
_pause_overlay   = pygame.Surface((SCREEN_WIDTH, PLAY_H), pygame.SRCALPHA)
_pause_overlay.fill((0, 0, 0, 100))

def draw_dead_ant(surface, da):
    """Draw a dead ant in a collapsed pose. Colour fades to grey over DEATH_GRACE frames."""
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

def draw_pheromones(surface):
    """Render the pheromone grid as a semi-transparent green overlay (debug/visual aid)."""
    """Render pheromone trails as a semi-transparent blue-purple overlay.
    Only grid cells above value 2 are drawn to minimise overdraw."""
    _ph_overlay.fill((0,0,0,0))
    _cxi_ph, _cyi_ph = int(cam_x), int(cam_y)
    # Only draw cells visible in the current viewport
    gx_min = max(0, _cxi_ph // GRID_SIZE - 1)
    gx_max = min(COLS, gx_min + SCREEN_WIDTH // GRID_SIZE + 2)
    gy_min = max(0, _cyi_ph // GRID_SIZE - 1)
    gy_max = min(ROWS, gy_min + PLAY_H // GRID_SIZE + 2)
    for gx in range(gx_min, gx_max):
        col = pheromone_grid[gx]
        for gy in range(gy_min, gy_max):
            val = col[gy]
            if val > 2:
                v = int(min(255, val*3))
                a = min(140, v)
                sx = gx*GRID_SIZE - _cxi_ph
                sy = gy*GRID_SIZE - _cyi_ph
                pygame.draw.rect(_ph_overlay,
                                 (max(0,60-v//4), 0, max(90,170-v//4), a),
                                 (sx, sy, GRID_SIZE, GRID_SIZE))
    surface.blit(_ph_overlay,(0,0))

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
            _tech_tree_cache_surf = pygame.Surface((SCREEN_WIDTH, _th), pygame.SRCALPHA)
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
# BALANCE REPORT — snapshots every 30s; printed to terminal on game over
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
    """Reset all mutable game state to starting values.
    Called on new game and when the player selects Play Again."""
    """Reset all mutable game state to initial values.

    Called at game startup and whenever the player clicks New Game.
    Clears all entities, timers, pheromones, food, evolution state, and
    balance report data. Sets choosing_difficulty=True so the difficulty
    screen is shown before play begins.
    """
    global ants, dead_ants, dead_enemies, anthills, foods, game_stats, build_mode, FOOD_SOURCES
    global beetles, beetle_spawn_timer, streams, pheromone_grid
    global birds, bird_spawn_timer
    global enemy_anthills, enemy_ants, enemy_colony_timer
    global leaves, leaf_spawn_timer
    global aphid_farms, build_mode_aphid_farm
    global caterpillars, caterpillar_spawn_timer
    global antlions, antlion_spawn_timer
    global lizards, lizard_spawn_timer
    global game_timer, grace_timer, current_max_beetles, current_max_caterpillars, current_max_antlions, current_max_lizards
    global seen_roles, advancement_toggles, game_over, game_paused, choosing_difficulty, active_pheromone_cells
    global alive_beetles, alive_caterpillars, alive_antlions, alive_lizards
    global dev_mode_active, beginner_tips_dismissed
    global _dev_cmd_buf, _dev_place_hill
    _dev_cmd_buf = ""
    _dev_place_hill = False
    global enemy_ants, enemy_anthills
    global selected_leaf_cutter, leaf_cutter_mode, selected_leaf, auto_leaf_retrieval
    global _balance_snapshots, _snapshot_timer, _game_number
    global cam_x, cam_y
    global edge_scroll_enabled, enemy_anthill_enabled
    global rally_point, rally_target_enemy, rally_timer, rally_cooldown
    edge_scroll_enabled   = False
    enemy_anthill_enabled = True
    rally_point          = None
    rally_target_enemy   = None
    rally_timer          = 0
    rally_cooldown       = 0
    build_mode_rally     = False
    global forage_point, forage_cooldown, build_mode_forage
    forage_point     = None
    forage_cooldown  = 0
    build_mode_forage = False
    global forage_used_once
    forage_used_once = False
    global _confirm_reset
    _confirm_reset = False
    global colony_names, colony_naming_mode, _naming_anthill
    colony_names = {}
    colony_naming_mode = False
    _naming_anthill = None
    global queen_ants, defeated_anthills_available
    queen_ants = []
    defeated_anthills_available = 0
    cam_x = cam_y = 0.0
    _balance_snapshots = []
    _snapshot_timer    = 0
    _game_number      += 1
    
    pheromone_grid = [[0.0]*ROWS for _ in range(COLS)]
    active_pheromone_cells.clear()
    game_stats  = {'food':5,'ants_killed':0,'beetles_killed':0,'score':0,'leaves':0}
    ants        = []
    dead_ants   = []
    dead_enemies= []
    anthills    = []
    
    FOOD_SOURCES = [pygame.Vector2(random.randint(50, MAP_W-50), random.randint(50, MAP_H-50)) for _ in range(10)]  # +30% food piles
    
    foods = []
    for _ in range(MAX_FOOD_COUNT):
        if random.random() < 0.75: foods.append(Food(random.choice(FOOD_SOURCES)))
        else:
            random_pos = pygame.Vector2(random.randint(20, MAP_W-20), random.randint(20, MAP_H-20))
            foods.append(Food(random_pos))
            
    build_mode  = False
    game_over   = False
    game_paused = False
    enemy_anthills     = []
    enemy_ants         = []
    enemy_colony_timer = ENEMY_ANTHILL_SPAWN_DELAY
    global _enemy_anthill_timer_started
    _enemy_anthill_timer_started = False
    global _enemy_anthill_next_threshold
    _enemy_anthill_next_threshold = 4.0
    dev_mode_active = False
    beginner_tips_dismissed.clear()
    global _tip_paused_by, _tip_shown_at, _last_tip_dismissed_at
    global _forager_tip_food_start, _forager_tip_timer, _forager_tip_deliveries
    _tip_paused_by         = None
    _tip_shown_at          = {}
    _last_tip_dismissed_at = -99999
    _forager_tip_food_start = 0
    _forager_tip_timer      = 0
    _forager_tip_deliveries = 0
    selected_leaf_cutter = None
    leaf_cutter_mode     = None
    selected_leaf        = None
    auto_leaf_retrieval  = True
    
    seen_roles = set()   # starts empty; "forager" added on first forager spawn, "guard" on first soldier spawn
    advancement_toggles = {
        "scout": True, "carrier": True, "porter": True, "hauler": True, "scavenger": True, "harvester": True, "leaf_cutter": True, "aphid_farmer": True,
        "fire_ant": True, "soldier": True, "major_soldier": True, "super_major": True, "undertaker": True, "gravekeeper": True,
        "necrophorist": True, "poison_ant": True,
    }
    
    game_timer  = 0
    grace_timer = 1800  # 30-second grace period before enemies spawn
    
    current_max_beetles = 0
    current_max_caterpillars = 0
    current_max_antlions = 0
    current_max_lizards = 0
    current_lizard_interval = 0
    # Running alive-entity counters — incremented on spawn, decremented on death
    # avoids sum(1 for x in list if x.alive) scans in the spawn logic every frame
    
    beetles = []; beetle_spawn_timer = BEETLE_SPAWN_INTERVAL//2
    caterpillars = []; caterpillar_spawn_timer = CATERPILLAR_SPAWN_INTERVAL
    antlions = []; antlion_spawn_timer = ANTLION_SPAWN_INTERVAL
    lizards = []; lizard_spawn_timer = LIZARD_SPAWN_INTERVAL
    alive_beetles = 0; alive_caterpillars = 0; alive_antlions = 0; alive_lizards = 0
    birds = []; bird_spawn_timer = BIRD_SPAWN_INTERVAL
    enemy_ants = []; enemy_anthills = []
    streams = []
    leaves = []; leaf_spawn_timer = LEAF_SPAWN_INTERVAL // 2
    aphid_farms = []; build_mode_aphid_farm = False
    choosing_difficulty = True   # show difficulty screen before play begins
    # Return to base track when returning to launch screen
    global _music_queue, _music_q_idx
    _music_queue = [TRACK_BASE]; _music_q_idx = 0
    try:
        if music_enabled: _load_track(TRACK_BASE)
    except Exception: pass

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
_dev_place_hill     = False      # True while waiting for player to click map to place enemy anthill
dev_fields          = ["50000", "5", "2", "1000"]  # [food, threat_level, difficulty_index, leaves]
dev_active_field    = 0          # which field is currently focused
dev_mode_active     = False      # True while playing a developer-launched session
dev_type_buffer          = ""         # accumulates keypresses on difficulty screen; "dev" triggers dev mode
show_about               = False      # True = showing About/README overlay on launch screen
about_scroll             = 0          # scroll offset for about overlay
selected_leaf_cutter     = None   # the ant currently selected for leaf-cutting commands
leaf_cutter_mode         = None   # "pick_leaf" | "place_leaf" — what next click does
_dev_last_click          = {}     # {role: time_ms} for double-click detection in dev mode
selected_leaf            = None   # Leaf object the player has clicked to assign to a leaf-cutter
auto_leaf_retrieval      = True   # when True, leaf-cutters/aphid-farmers auto-deliver leaves to anthill
beginner_tips_dismissed = set()  # IDs of tips the player has dismissed
_tip_paused_by         = None  # unused now but kept for compat
_tip_shown_at          = {}    # {tip_id: game_timer_value} when tip first appeared
_TIP_MIN_GAP           = 5 * 60
_last_tip_dismissed_at  = -99999  # ms timestamp; large negative so gap is elapsed at start
_TIP_AFTER_DISMISS_MS   = 3000    # 3 second gap before next tip (ms)
_forager_tip_food_start = 0   # game_stats[food] when forager_intro tip began
_forager_tip_timer      = 0   # frames since forager_intro tip appeared
_forager_tip_deliveries = 0   # food deliveries made since forager_intro began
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
    "fire_ant":      f"Fire Ant — stronger fighter with health regen.  ({ADVANCE_COST_GUARD} food)",
    "soldier":       f"Soldier — heavy fighter, high health.  ({ADVANCE_COST_SOLDIER} food)",
    "major_soldier": f"Major Soldier — advanced fighter, very high health.  ({ADVANCE_COST_MAJOR_SOLDIER} food)",
    "super_major":   f"Super Major — the colony's mightiest warrior.  ({ADVANCE_COST_SUPER_MAJOR} food)",
    "undertaker":    f"Undertaker — removes dead ant bodies; immune to toxin.  ({ADVANCE_COST_UNDERTAKER} food)",
    "gravekeeper":   f"Gravekeeper — faster undertaker.  ({ADVANCE_COST_GRAVEKEEPER} food)",
    "necrophorist":  f"Necrophorist — elite corpse removal, fastest undertaker.  ({ADVANCE_COST_NECROPHORIST} food)",
    "poison_ant":    f"Poison Ant — releases venom burst on death.  ({ADVANCE_COST_POISON_ANT} food)",
}

def _get_active_tips(diff_speed, anthills, ants, dead_enemies,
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
        tips.append((tip_id, lines)); return True

    # ── STAGE 0: no anthill yet ──────────────────────────────────────────────
    if not anthills:
        add("place_hill", [
            "Click Hill, then click the map near",
            "a food cluster to place your nest.",
            "Scroll: arrow keys or drag the minimap.",
            "Enable Edge Scroll in Settings.",
        ])
        return tips

    # Colony naming tip — shown as soon as anthill placed and not yet named
    if anthills and not colony_names.get(id(anthills[0]),"") and "colony_name_tip" not in D:
        tips.append(("colony_name_tip", [
            "Tip: click your anthill to name",
            "your colony!",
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
        ])
    if "recruit_hint" not in D:
        return tips

    # ── STAGE 4: forage_hint ──────────────────────────────────────────────────
    add("forage_hint", [
        "Use the Forage button (above",
        "Forager) to send half your",
        "foragers to any spot on the map.",
        "Great for reaching distant food!",
    ])
    if "forage_hint" not in D:
        return tips

    # ── STAGE 5: recruit_guards (optional — skip if player already has guards) ─
    if "guard" not in seen_roles:
        add("recruit_guards", [
            "Guards protect your colony from",
            "beetles and caterpillars.",
            f"Recruit one with G or the Guard",
            f"button ({GUARD_COST} food each).",
        ])
        if "recruit_guards" not in D:
            return tips

    # ── STAGE 6: tree_intro (optional — skip until a forager is ready) ────────
    _ready_to_advance = any(
        a.alive and a.role == "forager" and a.food_delivered >= FORAGER_ADVANCE_FOOD
        for a in ants)
    if _ready_to_advance:
        add("tree_intro", [
            "A forager is ready to advance!",
            "Click a branch node to allow it.",
            "Advancing a unit costs food.",
            "Direct your resources wisely!",
            "Green = on, Red = off.",
        ])
        if "tree_intro" not in D:
            return tips

    # ── STAGE 7: rally_explain (optional — skip until player has guards) ──────
    if n_guards >= 1:
        add("rally_explain", [
            "Use the Rally button (above",
            "Guard) to direct half your guards",
            "to any location temporarily.",
            "Use it to focus an attack!",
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
            "Recruit one now (6 food)!"
        ]))

    # Advance forager hint (enough food, no scout yet)
    if game_stats['food'] >= 30 and "scout" not in seen_roles:
        tips.append(("advance_forager", [
            "Tip: a Forager is ready to advance!",
            "Enable Scout in the advancement tree.",
            "Scouts are faster and carry more food.",
            "Scouts can evolve further into",
            "Carriers, Scavengers, or Leaf-Cutters.",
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
            "Send many Guards to fight it.",
            "Poison Ants are deadly against it",
            "-- their death burst does massive",
            "damage in a burst around them."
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
            "Tip: Poison Ants are a weak fighter",
            "but release venom when killed,",
            "poisoning nearby enemies.",
            "Deadly against large predators!"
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
            "the ant to place the leaf elsewhere",
            "or deliver it to the anthill."
        ]))

    # Aphid farm
    if ("aphid_farmer" in seen_roles and
            any(a.alive and a.role == "aphid_farmer" for a in ants) and
            not aphid_farms):
        tips.append(("aphid_farm_explain", [
            "Tip: you have an Aphid Farmer!",
            "Place an Aphid Farm (costs 500",
            "food + 4 leaves) using the button",
            "below Forager. It produces food",
            "while your Aphid Farmer is alive."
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
            "They target your ants and anthill.",
            "Send Guards to intercept them,",
            "or Rally your guards to fight back.",
        ]))

    # Enemy anthill hint — shown when the anthill exists on the map
    if enemy_anthill_enabled and enemy_anthills:
        tips.append(("enemy_anthill_hint", [
            "An enemy anthill is on the map!",
            "Attack it to stop enemy ant spawns.",
            "Use Rally to send guards there.",
        ]))

    # Enemy anthill rally hint — only show once
    if enemy_anthill_enabled and n_guards >= 2 and "rally_hint" not in D:
        tips.append(("rally_hint", [
            "Tip: use the Rally button (above",
            "Guard) to send ~half your guards",
            "to a target area for 15 seconds.",
            "The rest stay to defend the nest.",
        ]))

    # Queen ant tip — show when a defeated anthill is available
    if enemy_anthill_enabled and defeated_anthills_available > 0:
        tips.append(("queen_available", [
            "An enemy anthill is defeated!",
            "Spend 2000 food on the Queen",
            "button to send a queen there.",
            "She will found a second nest!",
        ]))

    # Anthill conversion warning — shown when anthill health is critical
    if (len(anthills) == 1 and anthills and
            anthills[0].health < anthills[0].max_health * 0.3 and
            "anthill_critical" not in D):
        tips.append(("anthill_critical", [
            "Warning: your anthill is critical!",
            "If it falls and you have no other",
            "anthill, the game ends.",
            "Rally Guards to defend it NOW!",
        ]))

    # Second anthill tip — shown once the player has 2+ anthills
    if len(anthills) >= 2:
        tips.append(("second_anthill", [
            "You have a second anthill!",
            "New ants spawn from any nest.",
            "Ants navigate to their nearest",
            "anthill automatically.",
        ]))

    # Anthill health bar tip — shown when a player anthill takes damage
    if any(ah.health < ah.max_health for ah in anthills):
        tips.append(("anthill_under_attack", [
            "Your anthill is under attack!",
            "If it reaches zero health it",
            "becomes an enemy anthill!",
            "Send Guards to defend it now.",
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
            "clean. All ants and enemies flee",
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
while True:
    # Frame counter — increments every iteration regardless of game state
    if not hasattr(pygame, '_frame_counter'):
        pygame._frame_counter = 0
    pygame._frame_counter += 1
    # ── Role presence cache — computed ONCE per frame ──────────────────
    # All per-frame any()/sum() scans over ants replaced with these flags.
    _alive_ants       = [a for a in ants if a.alive]
    _FORAGER_ROLES_F      = frozenset(("forager","scout","carrier","porter","hauler","harvester","scavenger"))
    _GUARD_ROLES_F    = frozenset(("guard","fire_ant","soldier","major_soldier","super_major","poison_ant"))
    _UNDERTAKER_ROLES_F   = frozenset(("undertaker","gravekeeper","necrophorist"))
    _frame_has_forager    = any(a.role in _FORAGER_ROLES_F for a in _alive_ants)
    _frame_has_guard      = any(a.role in _GUARD_ROLES_F   for a in _alive_ants)
    _frame_has_lc     = any(a.role in ("leaf_cutter","aphid_farmer") for a in _alive_ants)
    _frame_has_af     = any(a.role == "aphid_farmer"   for a in _alive_ants)
    _frame_n_guards       = sum(1 for a in _alive_ants if a.role in _GUARD_ROLES_F)
    _frame_forage_active  = any(getattr(a, "_forage_target", None) is not None for a in _alive_ants)
    # ────────────────────────────────────────────────────────────────────
    for event in pygame.event.get():
        if event.type == pygame.QUIT: pygame.quit(); exit()
        # Press P to toggle pause
        # Music toggle: M key, F8 (Mac play/pause), AirPods media button,
        # or any SDL2 audio key (covers headphone inline remote and keyboard media keys).
        # On Mac, F8 alone sends SDL_SCANCODE_MEDIA_PLAY_PAUSE (scancode 228 / 0xE4).
        # We check both event.key and event.scancode to catch all Mac/SDL2 configurations.
        _MUSIC_KEYS = {pygame.K_m, pygame.K_F8,
                       getattr(pygame, "K_AUDIOPLAY",  1073742093),
                       getattr(pygame, "K_AUDIOMUTE",  1073742086),
                       getattr(pygame, "K_AUDIOPREV",  1073742091),
                       getattr(pygame, "K_AUDIONEXT",  1073742092),
                       1073741892,   # SDL_SCANCODE_MEDIA_PLAY_PAUSE keycode variant
                       1073742085,   # SDL_SCANCODE_MEDIA_STOP
                       }
        _MUSIC_SCANCODES = {
            228,   # SDL_SCANCODE_MEDIA_PLAY_PAUSE  — Mac F8 without Fn
            229,   # SDL_SCANCODE_MEDIA_STOP
            232,   # SDL_SCANCODE_AUDIOMUTE
            233,   # SDL_SCANCODE_AUDIOVOLDOWN (ignore vol but catch just in case)
        }
        _is_music_key = (event.type in (pygame.KEYDOWN, pygame.KEYUP) and
                         (event.key in _MUSIC_KEYS or
                          getattr(event, 'scancode', -1) in _MUSIC_SCANCODES))
        if _is_music_key and event.type == pygame.KEYDOWN:
            # Don't toggle music via K_m if the player is typing a colony name
            if event.key == pygame.K_m and colony_naming_mode:
                pass  # let naming mode handle the keystroke instead
            else:
                music_enabled = not music_enabled
                try:
                    if music_enabled:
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
        if event.type == pygame.KEYDOWN and not game_over and not choosing_difficulty and not dev_mode_screen:
            if event.key == pygame.K_f and game_stats['food'] >= FORAGER_COST and len(anthills) > 0 and not game_paused:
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
        if event.type == pygame.KEYDOWN and event.key == pygame.K_p and not game_over and not choosing_difficulty and not dev_mode_screen:
            game_paused = not game_paused

        # --- Dev mode in-game command input ---
        # While playing a dev session, type a command and press Enter to execute.
        # Commands: "all" — spawn 5 of every ant role at a random anthill.
        if dev_mode_active and not colony_naming_mode and event.type == pygame.KEYDOWN:
            if event.key in (pygame.K_RETURN, pygame.K_KP_ENTER):
                _cmd = _dev_cmd_buf.strip().lower()
                _dev_cmd_buf = ""
                if _cmd == "hill" and not game_paused:
                    _dev_place_hill = True  # next map click places an enemy anthill
                elif _cmd == "queen" and anthills and not game_paused:
                    # Spawn a queen heading to the nearest defeated enemy anthill
                    _targeted = {id(q.target_anthill) for q in queen_ants}
                    _converted_positions = {(int(ah.pos.x), int(ah.pos.y)) for ah in anthills}
                    _dest_dev = next((eh for eh in enemy_anthills
                                      if not eh.alive
                                      and id(eh) not in _targeted
                                      and (int(eh.pos.x), int(eh.pos.y)) not in _converted_positions), None)
                    if _dest_dev is None and enemy_anthills:
                        _dest_dev = enemy_anthills[0]  # dev: target any anthill
                    if _dest_dev:
                        _start = random.choice(anthills).pos
                        queen_ants.append(QueenAnt(_start, _dest_dev))
                        play_sound(sfx_queen)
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

            # --- Developer sub-screen clicks ---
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
                        if music_enabled: _load_track(_music_queue[_music_q_idx] if _music_queue else TRACK_BASE)
                        else: pygame.mixer.music.pause()
                    except Exception: pass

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
                        grace_timer        = 60 * 20  # was 30s — shorter pre-threat window
                        if _speed == 0.8: grace_timer = BEGINNER_GRACE_FRAMES  # beginner grace period
                        # All modes: side branches off by default
                        for _sb in ("scavenger","harvester","undertaker","gravekeeper","necrophorist","poison_ant","leaf_cutter","aphid_farmer"):
                            advancement_toggles[_sb] = False
                        if _speed == 0.8: advancement_toggles["scout"] = False  # beginner: scout off
                        dev_mode_screen    = False
                        choosing_difficulty = False
                        dev_mode_active    = True
                        # Beginner gets extra grace time to learn controls
                        if _speed == 0.8: grace_timer = BEGINNER_GRACE_FRAMES  # beginner grace period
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
                        # Beginner: 4 min grace; Hard/Extreme: shorter grace
                        if speed == 0.8:
                            grace_timer = BEGINNER_GRACE_FRAMES  # beginner grace period
                        elif speed >= 1.8:
                            grace_timer = int(grace_timer * 0.75)
                        # All modes: side branches off by default
                        for _sb in ("scavenger","harvester","undertaker","gravekeeper","necrophorist","poison_ant","leaf_cutter","aphid_farmer"):
                            advancement_toggles[_sb] = False
                        if speed == 0.8: advancement_toggles["scout"] = False  # beginner: scout off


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
                # Enemy anthill toggle
                _eah_rect = pygame.Rect(cx_d - 160, 660, 320, 40)
                if _eah_rect.collidepoint(mp):
                    enemy_anthill_enabled = not enemy_anthill_enabled
                continue   # skip all other input while on difficulty screen
            if scent_slider.inflate(0,20).collidepoint(mp) and not choosing_difficulty and not dev_mode_screen: pheromone_influence = max(0.0,min(1.0,(mp[0]-scent_slider.left)/scent_slider.width))
            elif deposit_slider.inflate(0,20).collidepoint(mp) and not choosing_difficulty and not dev_mode_screen: deposit_strength = max(0.0,min(2.0,((mp[0]-deposit_slider.left)/deposit_slider.width)*2.0))
            elif evap_slider.inflate(0,20).collidepoint(mp) and not choosing_difficulty and not dev_mode_screen: evap_rate = 0.970+max(0.0,min(1.0,(mp[0]-evap_slider.left)/evap_slider.width))*0.029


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

            if clicking and not choosing_difficulty and not dev_mode_screen:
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
                if pause_btn.collidepoint(mp): game_paused = not game_paused
                elif preset_1_btn.collidepoint(mp): pheromone_influence,deposit_strength,evap_rate = 0.73,0.54,0.99108
                elif reset_btn.collidepoint(mp):
                    if not game_over and difficulty_mult > 4.0:
                        _confirm_reset = True  # show confirmation modal
                    else:
                        reset_game()
                elif game_over and pygame.Rect(SCREEN_WIDTH//2 - 140, PLAY_H//2 + 110, 280, 60).collidepoint(mp): reset_game()
                elif hill_btn.collidepoint(mp) and game_stats['food']>=5 and len(anthills)==0 and not game_paused:
                    build_mode = not build_mode
                    if build_mode: build_mode_rally = False  # deselect rally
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
                elif rally_btn.collidepoint(mp) and not game_over and not game_paused and rally_cooldown == 0:
                    build_mode_rally = not build_mode_rally  # toggle; re-click deselects
                    if build_mode_rally: build_mode = False; build_mode_forage = False
                elif forage_btn.collidepoint(mp) and not game_over and not game_paused and forage_cooldown == 0:
                    _has_foragers_btn = _frame_has_forager
                    if _has_foragers_btn:
                        build_mode_forage = not build_mode_forage
                        if build_mode_forage: build_mode = False; build_mode_rally = False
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
                # --- Leaf-cutter ant click commands (skip during anthill build mode) ---
                if not game_over and not game_paused and not toolbar_rect.collidepoint(mp) and not build_mode:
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
                        leaf_cutter_mode = None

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
                            leaf_cutter_mode = "carrying"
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

                # Aphid farm placement — must be checked before leaf/ant click logic
                if not toolbar_rect.collidepoint(mp) and build_mode_aphid_farm and not game_paused:
                    _ok = (not anthills or all(
                        math.hypot(world_mp[0]-_pah.pos.x, world_mp[1]-_pah.pos.y) > 100
                        for _pah in anthills))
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
                            difficulty_speed, anthills, ants, dead_enemies,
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

                # Dev: enemy anthill placement
                if _dev_place_hill and dev_mode_active and not toolbar_rect.collidepoint(mp) and not game_paused:
                    _dev_eh = EnemyAnthill()
                    _dev_eh.pos = pygame.Vector2(float(world_mp[0]), float(world_mp[1]))
                    _dev_eh._surf = _dev_eh._build_surface()
                    for _ in range(ENEMY_ANTHILL_INITIAL_ANTS):
                        enemy_ants.append(EnemyAnt(world_mp[0], world_mp[1], _dev_eh.pos))
                    enemy_anthills.append(_dev_eh)
                    enemy_anthill_enabled = True  # auto-enable the feature
                    _dev_place_hill = False
                    play_sound(sfx_queen)
                # Forage point placement
                if build_mode_forage and not toolbar_rect.collidepoint(mp) and not game_paused:
                    _ftx, _fty = float(world_mp[0]), float(world_mp[1])
                    forage_point = (_ftx, _fty)
                    forage_cooldown = FORAGE_COOLDOWN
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
                if build_mode_rally and _has_guards_now and not toolbar_rect.collidepoint(mp) and not game_paused:
                    # Check if player clicked on or near an enemy to target-follow it
                    _RALLY_ROLES = ("guard","fire_ant","soldier","major_soldier","super_major","poison_ant")
                    _clicked_enemy = None
                    _click_radius = 30  # px in world coords
                    for _ce in list(enemy_ants) + list(beetles) + list(lizards):
                        if getattr(_ce, 'alive', False):
                            if math.hypot(world_mp[0]-_ce.pos.x, world_mp[1]-_ce.pos.y) < _click_radius:
                                _clicked_enemy = _ce
                                break
                    rally_target_enemy = _clicked_enemy
                    rally_point   = (float(_clicked_enemy.pos.x), float(_clicked_enemy.pos.y)) if _clicked_enemy else (float(world_mp[0]), float(world_mp[1]))
                    rally_timer   = RALLY_DURATION
                    rally_cooldown = RALLY_COOLDOWN
                    build_mode_rally = False
                    for _a in ants:
                        if _a.alive and _a.role in _RALLY_ROLES:
                            _a._follows_rally = (random.random() < 0.5)
                # Queen button — send a queen to the next defeated enemy anthill
                if (queen_btn.collidepoint(mp) and not game_paused and not game_over
                        and defeated_anthills_available > 0
                        and game_stats['food'] >= QUEEN_COST
                        and anthills):
                    # Find an unoccupied defeated anthill (alive=False, not already targeted,
                    # and not already converted to a player anthill)
                    _targeted = {id(q.target_anthill) for q in queen_ants}
                    _converted_positions = {(int(ah.pos.x), int(ah.pos.y)) for ah in anthills}
                    _dest_eh = next((eh for eh in enemy_anthills
                                     if not eh.alive
                                     and id(eh) not in _targeted
                                     and (int(eh.pos.x), int(eh.pos.y)) not in _converted_positions), None)
                    if _dest_eh:
                        game_stats['food'] -= QUEEN_COST
                        defeated_anthills_available -= 1
                        _start = random.choice(anthills).pos
                        queen_ants.append(QueenAnt(_start, _dest_eh))
                        play_sound(sfx_queen)

                # Click on placed anthill to rename it.
                # Clicking anywhere else on the map dismisses naming mode.
                if colony_naming_mode and not toolbar_rect.collidepoint(mp):
                    # Any map click dismisses unless it hits the same anthill
                    _hit_naming_ah = (_naming_anthill is not None and
                        math.hypot(world_mp[0]-_naming_anthill.pos.x,
                                   world_mp[1]-_naming_anthill.pos.y) < 30)
                    if not _hit_naming_ah:
                        colony_naming_mode = False; _naming_anthill = None
                if anthills and not build_mode and not game_paused and not game_over:
                    for _ah_click in anthills:
                        if math.hypot(world_mp[0]-_ah_click.pos.x, world_mp[1]-_ah_click.pos.y) < 30:
                            if colony_naming_mode and _naming_anthill is _ah_click:
                                colony_naming_mode = False; _naming_anthill = None
                            else:
                                colony_naming_mode = True; _naming_anthill = _ah_click
                            break
                if not toolbar_rect.collidepoint(mp) and build_mode and len(anthills)==0 and not game_paused:
                    _on_leaf = any(math.hypot(world_mp[0]-lf.x, world_mp[1]-lf.y) < LEAF_RADIUS+20
                                  for lf in leaves if not lf.falling)
                    if not _on_leaf:
                        anthills.append(Anthill(world_mp[0],world_mp[1])); game_stats['food']-=5; build_mode=False
                        ants.append(Ant(world_mp[0], world_mp[1], "forager"))
                        seen_roles.add("forager")
                        play_sound(sfx_create)
                    # Spawn enemy anthill only if enabled AND threat >= 3
                    if enemy_anthill_enabled and not enemy_anthills and difficulty_mult >= 4.0:
                        _eh = EnemyAnthill()
                        # Nudge away from player if too close
                        while _eh.pos.distance_to(pygame.Vector2(world_mp)) < 1200:
                            _eh.pos.x = random.randint(MAP_W//4, MAP_W - 200)
                            _eh.pos.y = random.randint(MAP_H//4, MAP_H - 200)
                        # Spawn initial enemy ants
                        for _ in range(ENEMY_ANTHILL_INITIAL_ANTS):
                            enemy_ants.append(EnemyAnt(_eh.pos.x, _eh.pos.y, _eh.pos))
                        enemy_anthills.append(_eh)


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
            _tip_paused_by = None

        # forager_intro: no auto-dismiss — stays until player clicks to dismiss

        # recruit_hint: no auto-dismiss — stays until player clicks to dismiss
        # Auto-dismiss tips when the player completes the instructed action.
        # Only auto-dismiss a tip if it has already been shown to the player
        # (i.e. it appeared in _active at least once) — prevents immediate
        # dismissal of tips whose conditions are trivially true at game start.
        _auto_dismissed_any = False
        def _check_auto_dismiss(tip_id, condition):
            # Only dismiss if shown before AND condition now met
            if (condition and difficulty_speed == 0.8
                    and tip_id not in beginner_tips_dismissed
                    and tip_id in _tip_shown_at):
                beginner_tips_dismissed.add(tip_id)
                return True
            return False
        n_guards_cur = _frame_n_guards  # from per-frame cache
        _dismissals = [
            _check_auto_dismiss("tree_intro",         "scout" in seen_roles),
            _check_auto_dismiss("beetle_no_guard",    n_guards_cur >= 1),
            _check_auto_dismiss("early_guards",       n_guards_cur >= 2),
            _check_auto_dismiss("recruit_guards",     n_guards_cur >= 1),
            _check_auto_dismiss("caterpillar_eating", alive_caterpillars == 0 or game_stats["food"] >= 20),
            _check_auto_dismiss("lizard_warning",     alive_lizards == 0),
            _check_auto_dismiss("advance_forager",     "scout" in seen_roles),
            _check_auto_dismiss("try_scavenger",      "scavenger" in seen_roles),
            _check_auto_dismiss("try_undertaker",     "undertaker" in seen_roles),
            _check_auto_dismiss("recruit_hint",       len([a for a in ants if a.role in ("forager","guard")]) > 1),
            _check_auto_dismiss("forage_hint",        forage_used_once),
            _check_auto_dismiss("rally_explain",      rally_point is not None or rally_timer > 0),
            _check_auto_dismiss("colony_name_tip",    bool(colony_names.get(id(anthills[0]),"")) if anthills else True),
            _check_auto_dismiss("rally_hint",         rally_point is not None or rally_timer > 0),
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
            grace_timer -= 1
            difficulty_mult = 0.0
            if grace_timer == 0:
                # Grace just ended — reset spawn timers so enemies don't
                # arrive immediately (they had been counting down in reset_game)
                beetle_spawn_timer      = BEETLE_SPAWN_INTERVAL
                caterpillar_spawn_timer = CATERPILLAR_SPAWN_INTERVAL
        # Rally and forage timers — gated by the not game_paused block above
        if rally_timer > 0:
            rally_timer -= 1
            # If tracking an enemy, update rally_point to follow it; expire if dead
            if rally_target_enemy is not None:
                if getattr(rally_target_enemy, 'alive', False):
                    rally_point = (float(rally_target_enemy.pos.x), float(rally_target_enemy.pos.y))
                else:
                    rally_target_enemy = None
                    rally_point = None
                    rally_timer = 0
            if rally_timer <= 0:
                rally_target_enemy = None
                rally_point = None
                for _a in ants:
                    _a._follows_rally = False
        if rally_cooldown > 0:
            rally_cooldown -= 1
        if forage_cooldown > 0:
            forage_cooldown -= 1
        if build_mode_forage and not _frame_has_forager:
            build_mode_forage = False
        if grace_timer == 0:
            game_timer += difficulty_speed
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
            #   - Lizards hard-gated to difficulty_mult >= 5.0 in Beginner
            _bgn = (difficulty_speed == 0.8)
            _bgn_early = _bgn and game_timer < 900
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
                    
            if difficulty_mult >= 3.0:
                antlion_spawn_timer -= 1
                if antlion_spawn_timer <= 0:
                    current_antlion_interval = max(MIN_ANTLION_INTERVAL, int(ANTLION_SPAWN_INTERVAL / ((difficulty_mult - 1.5) * difficulty_speed)))
                    antlion_spawn_timer = current_antlion_interval
                    current_max_antlions = max(1, int((MAX_ANTLIONS + (difficulty_mult - 3.0) * 2) * difficulty_speed))
                    if alive_antlions < current_max_antlions:
                        antlions.append(Antlion(difficulty_mult)); alive_antlions += 1

            # LIZARD SPAWNING LOGIC (Late game boss)
            # Beginner mode requires a higher difficulty_mult before lizards appear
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

        # --- Music manager tick (after lizard spawn so alive_lizards is current) ---
        if not choosing_difficulty and not dev_mode_screen:
            _music_tick(difficulty_mult, alive_lizards,
                        lizard_spawn_timer if not game_over else 9999,
                        current_lizard_interval if not game_over else 0,
                        alive_beetles, alive_caterpillars)

        # --- Aphid farm food production ---
        # _has_aphid_farmer is also used in the UI draw section below.
        _has_aphid_farmer = _frame_has_af
        for af in aphid_farms:
            af.update(foods, _has_aphid_farmer)

        if len(foods) < MAX_FOOD_COUNT:
            _MIN_FOOD_DIST = 28   # minimum pixels between food items
            _MAX_FOOD_DIST = 120  # maximum pixels from any existing food (cluster limit)
            _src = random.choice(FOOD_SOURCES) if random.random() < 0.75 else \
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
        if not fast_graphics or game_timer % 2 == 0:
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

            _dead_ant_grid.clear()
            for da in dead_ants:
                if not da.being_carried and da.death_timer > DEATH_GRACE:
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

        for h in anthills: h.update(ants)

        # --- Queen ant updates ---
        for _qa in queen_ants[:]:
            _qa.update(enemy_ants, beetles, caterpillars, lizards, antlions)
            if not _qa.alive:
                queen_ants.remove(_qa)

        # --- Enemy ant colony update (only when feature is enabled) ---
        # New anthill spawns each time difficulty_mult crosses a whole-number
        # threshold (3.0, 4.0, 5.0 ...). No cap — spawns continue indefinitely.
        if not game_over and enemy_anthill_enabled:
            # Once past 3.0 the timer ticks down every frame. Crossing the
            # threshold sets the timer to 0 so the next frame triggers a spawn.
            if anthills and difficulty_mult >= 4.0:
                if difficulty_mult >= _enemy_anthill_next_threshold:
                    enemy_colony_timer = 0   # threshold crossed — attempt spawn this frame
                else:
                    enemy_colony_timer = 1   # not yet — keep timer positive so spawn block skipped
            if enemy_colony_timer <= 0 and difficulty_mult >= 4.0 and anthills:
                # Spawn a new enemy anthill far from the player anthill
                # and far from any existing ALIVE enemy anthills (dead mounds don't block)
                # As more anthills accumulate, relax the exclusion distances so
                # the map never becomes geometrically impossible to place in.
                _alive_ehs = [_eh for _eh in enemy_anthills if _eh.alive]
                _n_alive = len(_alive_ehs)
                # Relax player exclusion: 1200 → 600 → 200 as anthill count grows
                _min_dist = max(200, ANTHILL_MIN_SPAWN_DIST - _n_alive * 100)
                # Relax inter-anthill spacing: 600 → 200 as anthill count grows
                _min_eh_dist = max(200, 600 - _n_alive * 50)
                for _attempt in range(50):
                    _ex = random.randint(150, MAP_W - 150)
                    _ey = random.randint(150, MAP_H - 150)
                    _player_ah = _nearest_anthill_pos(pygame.Vector2(_ex, _ey))
                    _far_from_player = math.hypot(_ex - _player_ah.x, _ey - _player_ah.y) >= _min_dist
                    _far_from_others = all(
                        math.hypot(_ex - _eh.pos.x, _ey - _eh.pos.y) >= _min_eh_dist
                        for _eh in _alive_ehs)
                    if _far_from_player and _far_from_others:
                        _new_eh = EnemyAnthill()
                        _new_eh.pos = pygame.Vector2(_ex, _ey)
                        _new_eh._surf = _new_eh._build_surface()
                        for _ in range(ENEMY_ANTHILL_INITIAL_ANTS):
                            enemy_ants.append(EnemyAnt(_ex, _ey, _new_eh.pos))
                        enemy_anthills.append(_new_eh)
                        # Advance threshold: every 0.5 levels above 10, every 1.0 below
                        _advance_anthill_threshold(difficulty_mult)
                        enemy_colony_timer = 1  # park timer; threshold check drives next spawn
                        break
                else:
                    # All 50 attempts failed — keep timer at 0 to retry next frame
                    enemy_colony_timer = 0
            for _eh in enemy_anthills:
                _eh.update(enemy_ants)  # stops spawning when alive=False
            for _ea in enemy_ants[:]:
                _ea.update(ants, anthills, game_stats)
                if not _ea.alive:
                    dead_enemies.append(DeadEnemy(_ea.pos.x, _ea.pos.y, "enemy_ant"))
                    enemy_ants.remove(_ea)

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
            _has_detour = getattr(a, '_detour', None) is not None
            _skip = (fast_graphics and _ai % 2 != _frame_parity and
                     not _has_detour and
                     a.state not in ("carrying_body", "carrying_enemy", "lc_delivering") and
                     getattr(a, "_forage_target", None) is None)
            if _skip:
                continue
            # Catch-up: ants on alternating frames move 2× to maintain real-world speed
            _smult = 2.0 if (fast_graphics and _ai % 2 == _frame_parity and
                             not _has_detour and
                             a.state not in ("carrying_body", "carrying_enemy", "lc_delivering") and
                             getattr(a, "_forage_target", None) is None) else 1.0
            a.update(foods, anthills, game_stats, dead_ants, dead_enemies, beetles, caterpillars, antlions, lizards, streams, speed_mult=_smult)
            if not a.alive: ants.remove(a)
        for b in beetles[:]:
            b.update(ants, game_stats, streams)
            if not b.alive:
                size_m = math.sqrt(b.max_health / BEETLE_MAX_HEALTH)
                dead_enemies.append(DeadEnemy(b.pos.x, b.pos.y, "beetle", size_m))
                beetles.remove(b); alive_beetles -= 1
        for c in caterpillars[:]:
            c.update(foods)
            if not c.alive:
                size_m = math.sqrt(c.max_health / CATERPILLAR_MAX_HEALTH)
                dead_enemies.append(DeadEnemy(c.pos.x, c.pos.y, "caterpillar", size_m))
                caterpillars.remove(c); alive_caterpillars -= 1
        for l in antlions[:]:
            l.update(ants, game_stats)
            if not l.alive: antlions.remove(l); alive_antlions -= 1
        for lz in lizards[:]:
            lz.update(ants, game_stats)
            if not lz.alive:
                size_m = math.sqrt(lz.max_health / LIZARD_MAX_HEALTH)
                dead_enemies.append(DeadEnemy(lz.pos.x, lz.pos.y, "lizard", size_m))
                lizards.remove(lz); alive_lizards -= 1

        if not fast_graphics and active_pheromone_cells:
            ev = math.sqrt(evap_rate)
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
            # Hard cap: purge weakest cells if count exceeds limit
            _PHERO_CAP = 8000
            if len(active_pheromone_cells) > _PHERO_CAP:
                _sorted_cells = sorted(active_pheromone_cells,
                                       key=lambda c: pheromone_grid[c[0]][c[1]])
                for _pc in _sorted_cells[:len(active_pheromone_cells) - _PHERO_CAP]:
                    pheromone_grid[_pc[0]][_pc[1]] = 0.0
                    active_pheromone_cells.discard(_pc)

        # Check for anthill deaths (health <= 0)
        for _dead_ah in anthills[:]:
            if _dead_ah.health <= 0:
                anthills.remove(_dead_ah)
                if len(anthills) == 0:
                    # Last anthill destroyed — game over
                    game_over = True
                    play_sound(sfx_game_over)
                    _diff_lbl = "Beginner" if difficulty_speed==0.8 else ("Hard" if difficulty_speed==1.8 else ("Extreme" if difficulty_speed==2.7 else "Normal"))
                    _music_queue = [TRACK_BASE]; _music_q_idx = 0
                    try:
                        if music_enabled: _load_track(TRACK_BASE)
                    except Exception: pass
                else:
                    # Still have other anthills — convert this one to an enemy anthill
                    _new_eh = EnemyAnthill()
                    _new_eh.pos = pygame.Vector2(_dead_ah.pos)
                    _new_eh._surf = _new_eh._build_surface()
                    _new_eh.health = ENEMY_ANTHILL_MAX_HEALTH  # starts at full health
                    for _ in range(3):
                        enemy_ants.append(EnemyAnt(_dead_ah.pos.x, _dead_ah.pos.y, _new_eh.pos))
                    enemy_anthills.append(_new_eh)
                    play_sound(sfx_game_over)  # dramatic sting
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
        if _keys[pygame.K_LEFT]:               cam_x -= CAM_SPEED * 2.4
        elif edge_scroll_enabled and _mx < CAM_MARGIN and not _on_toolbar:                cam_x -= CAM_SPEED
        if _keys[pygame.K_RIGHT]:              cam_x += CAM_SPEED * 2.4
        elif edge_scroll_enabled and _mx > SCREEN_WIDTH - CAM_MARGIN and not _on_toolbar: cam_x += CAM_SPEED
        if _keys[pygame.K_UP]:                 cam_y -= CAM_SPEED * 2.4
        elif edge_scroll_enabled and _my < CAM_MARGIN and not _on_toolbar:                cam_y -= CAM_SPEED
        if _keys[pygame.K_DOWN]:               cam_y += CAM_SPEED * 2.4
        elif edge_scroll_enabled and _my > PLAY_H - CAM_MARGIN and not _on_toolbar:       cam_y += CAM_SPEED
    cam_x = max(0.0, min(MAP_W - SCREEN_WIDTH, cam_x))
    cam_y = max(0.0, min(MAP_H - PLAY_H, cam_y))
    _cxi, _cyi = int(cam_x), int(cam_y)  # integer camera for drawing

    screen.blit(TERRAIN_SURF, (-_cxi, -_cyi))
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
        screen.blit(_excl_surf, (0, 0))
        # Cursor preview: green if valid, red if too close to anthill
        _af_ok = not toolbar_rect.collidepoint(_mpos) and (not anthills or all(
            math.hypot(_wmpx - _pah.pos.x, _wmpy - _pah.pos.y) > 100 for _pah in anthills))
        _prev_col = (80, 200, 80, 160) if _af_ok else (200, 60, 60, 160)
        _prev_surf = pygame.Surface((SCREEN_WIDTH, PLAY_H), pygame.SRCALPHA)
        pygame.draw.circle(_prev_surf, _prev_col, _mpos, APHID_FARM_RADIUS + 4)
        pygame.draw.circle(_prev_surf, (*_prev_col[:3], 220), _mpos, APHID_FARM_RADIUS + 4, 2)
        screen.blit(_prev_surf, (0, 0))
    for lf in leaves:  lf.draw(screen)
    # Rally point visual — pulsing ring on the map
    if rally_point is not None:
        _rx = int(rally_point[0] - cam_x)
        _ry = int(rally_point[1] - cam_y)
        _rp = int(180 + 60 * math.sin(pygame.time.get_ticks() * 0.008))
        pygame.draw.circle(screen, (220, 120, 0, 180), (_rx, _ry), 22, 3)
        pygame.draw.circle(screen, (_rp, _rp//2, 0), (_rx, _ry), 8)
        _rally_lbl_txt = "HUNT" if rally_target_enemy is not None else "RALLY"
        _rally_lbl_col = (255, 80, 80) if rally_target_enemy is not None else (255, 180, 0)
        if not hasattr(pygame, "_rally_lbl_cache") or pygame._rally_lbl_cache[0] != _rally_lbl_txt:
            pygame._rally_lbl_cache = (_rally_lbl_txt, font_small.render(_rally_lbl_txt, True, _rally_lbl_col))
        _rl = pygame._rally_lbl_cache[1]
        screen.blit(_rl, (_rx - _rl.get_width()//2, _ry - 34))
    if build_mode_rally:
        _brl = font_small.render("Click map to set rally point, or click an enemy to hunt it", True, (255, 200, 80))
        screen.blit(_brl, (SCREEN_WIDTH//2 - _brl.get_width()//2, PLAY_H - 30))
    if build_mode_forage:
        _bfl = font_small.render("Click to call foragers here", True, (100, 255, 120))
        screen.blit(_bfl, (SCREEN_WIDTH//2 - _bfl.get_width()//2, PLAY_H - 30))
    # Forage beacon — same style as rally beacon, green colour
    _forage_active = forage_point is not None and forage_cooldown > 0
    if _forage_active and forage_point is not None:
        _fbx = int(forage_point[0] - cam_x)
        _fby = int(forage_point[1] - cam_y)
        _fbp = int(180 + 60 * math.sin(pygame.time.get_ticks() * 0.008))
        pygame.draw.circle(screen, (0, 180, 40), (_fbx, _fby), 22, 3)
        pygame.draw.circle(screen, (0, _fbp, 40), (_fbx, _fby), 8)
        if not hasattr(pygame, "_forage_lbl"):
            pygame._forage_lbl = font_small.render("FORAGE", True, (80, 255, 120))
        _fbl = pygame._forage_lbl
        screen.blit(_fbl, (_fbx - _fbl.get_width()//2, _fby - 34))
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
        # Tooltip (disabled for now — re-enable for beginner mode tips later):
        # _hint = "Click a leaf to pick up" if leaf_cutter_mode == "pick_leaf" else "Click to place leaf (or anthill to deliver)"
        # _hs = font_small.render(_hint, True, (180, 255, 180))
        # screen.blit(_hs, (int(_slc.pos.x) - _hs.get_width()//2, int(_slc.pos.y) - 28))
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

    # --- Difficulty selection screen (shown at start and after reset) ---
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

        # Enemy anthill toggle button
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
            _readme_lines = [
                '================================================================',
                '  BELLIGERANT -- README',
                '================================================================',
                '',
                'ATTRIBUTION',
                '--------------',
                '11 April 2026',
                'This game was developed by Daniel Graves (danielrgraves@gmail.com)',
                'and Beth Moore-Graves.',
                'We used AI to help develop the game.',
                'Thank you Claude (Anthropic; model= Sonnet 4.6, paid Pro plan), Gemini (Google; model= 3 Pro, paid plan), and Suno (Suno; paid Pro plan).',
                'The goal is to distribute the game as Free and Open-Source.',
                'Feel free to modify and expand the game, but keep it in the',
                'Free and Open-Source spirit.',
                'The game is distributed under the MIT License (see license.txt).',
                '',
                '================================================================',
                '  HOW TO INSTALL AND LAUNCH (Mac)',
                '================================================================',
                '',
                'STEP 1 -- Install Python',
                '------------------------',
                "If you don't already have Python 3 installed, download it from:",
                '  https://www.python.org/downloads/',
                '',
                'STEP 2 -- Install pygame',
                '------------------------',
                'Open Terminal (search "Terminal" in Spotlight) and run:',
                '  pip3 install pygame',
                '',
                'STEP 3 -- Make play.command double-clickable (one time only)',
                '------------------------------------------------------------',
                '  1. Open Terminal',
                '  2. Run this command (drag play.command into Terminal for path):',
                '       chmod +x',
                '  3. Then run:',
                '       xattr -d com.apple.quarantine',
                '  4. If macOS shows a security warning, right-click play.command',
                '     -> Open -> Open to dismiss it permanently.',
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
                '  main.py                           -- the game',
                '  play.command                      -- launch script (Mac)',
                '  main_ant_theme.mp3          -- background music (base)',
                '  variation_main_theme_1.mp3  -- background music (base variation 1)',
                '  variation_main_theme_2.mp3  -- background music (base variation 2)',
                '  Ant_Hill_Panic.mp3          -- background music (enemies present)',
                '  Ant_Hill_Panic_2.mp3        -- background music (enemies, alternate)',
                '  Lizard_Theme.mp3            -- background music (lizard)',
                '  Junco_theme.mp3             -- background music (bird visit)',
                '  README.txt                        -- this file',
                '  license.txt                       -- MIT License',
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
                'Enemies include Beetles, Caterpillars, and the fearsome Lizard',
                'boss. The Enemy Anthill option (on by default) adds a rival ant',
                'colony to the map. Late in the game, large junco birds may visit',
                'to help clean the field of dead enemies.',
                '',
                'Your colony survives as long as you have at least one ant alive',
                'and one anthill standing. If your last anthill is destroyed by',
                'enemy ants, the game ends immediately. Survive as long as',
                'possible and aim for a high score!',
                '',
                '',
                'CONTROLS',
                '--------',
                '- Select a difficulty on the launch screen to start',
                '- Enemy Anthill is ON by default; toggle it on the launch screen',
                '- Click "About" (lower-right of launch screen) to read this file',
                '- Click "Hill" to enter build mode, then click the play area',
                '  to place your anthill (costs 5 food)',
                '- Click "Forager" or press F to spawn forager ants (4 food each)',
                '- Click "Guard" or press G to spawn guard ants (6 food each)',
                '- Having 100+ food spawns 2 ants per click/keypress',
                '- Having 500+ food spawns 5 ants per click/keypress',
                '- Having 1000+ food spawns 10 ants per click/keypress',
                '- Click "Rally" (above Guard) to send roughly half your',
                '  guard-class ants to a target location for 15 seconds',
                '  (15-second cooldown; button greys out when unavailable)',
                '- Click "Forage" (above Forager) to send half your foragers',
                '  to a target location (15-second cooldown)',
                '- Click advancement tree icons to toggle evolution paths on/off',
                '- Hover over advancement tree icons to see unit descriptions',
                '- Use the Pheromone Trail sliders to tune ant behaviour',
                '- Press P or click the Pause button to pause / resume',
                '- Press M to toggle music on/off',
                '- SFX and Music can be toggled on/off independently',
                '- Click a leaf on the map to send a Leaf-Cutter ant to fetch it',
                '  (keep clicking different leaves to queue multiple retrievals)',
                '- Click a carrying ant to instruct it to place or deliver the leaf',
                '',
                'MAP & CAMERA',
                '------------',
                'The map is larger than the screen. Scroll to explore:',
                '- Use the arrow keys (fast scrolling)',
                '- Move the mouse to the screen edge (if Edge Scroll is enabled)',
                '- Click and drag the minimap (top-right corner) to jump anywhere',
                '- The minimap shows your ants, enemies, anthill, rally point,',
                '  and the enemy anthill when that feature is enabled',
                '- Toggle edge scrolling on/off with the Edge Scroll toolbar button',
                '',
                '',
                'DIFFICULTY',
                '----------',
                '- Beginner  -- slower threat progression; includes helpful tips',
                '- Normal    -- standard threat progression',
                '- Hard      -- faster threat progression',
                '- Extreme   -- very fast threat progression',
                '',
                'The Enemy Anthill adds significant pressure at all difficulties.',
                'Your anthill has limited health -- if enemy ants destroy it and',
                'you have no other anthills, the game is over.',
                '',
                '',
                'ANTHILL HEALTH',
                '--------------',
                'Your anthill can take damage from enemy ants. A health bar',
                'appears above it when damaged. If it reaches zero:',
                '',
                '  - If you have multiple anthills, the destroyed one converts',
                '    into a new enemy anthill (at full strength!) and the game',
                '    continues. Send a Queen to recapture it.',
                '  - If it was your only anthill, the game ends immediately.',
                '',
                'Enemy ants aggressively target your anthill -- keep guards',
                'near your nest and use the Rally button to intercept attacks.',
                '',
                '',
                'ADVANCEMENT TREE',
                '----------------',
                'Ants evolve after gaining experience (deliveries or kills).',
                'Advancing costs food. Paths include:',
                '',
                '  Forager -> Scout -> Carrier / Porter / Hauler',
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
                '  Scavenger    -- collects dead enemy bodies for food',
                '  Leaf-Cutter  -- retrieves fallen leaves; enables Aphid Farm',
                '  Aphid Farmer -- tends the Aphid Farm for passive food income',
                '  Guard        -- basic fighter',
                '  Fire Ant     -- stronger fighter with health regeneration',
                '  Poison Ant   -- weak fighter but releases a massive venom',
                '                  burst on death -- deadly to large predators',
                '  Soldier      -- heavy fighter; high health',
                '  Major Soldier -- advanced fighter; very high health and damage',
                "  Super Major  -- elite fighter; the colony's mightiest warrior",
                '  Undertaker   -- removes dead ant bodies (toxic to living ants)',
                '  Gravekeeper  -- faster undertaker',
                '  Necrophorist -- fastest undertaker; keeps the field clear',
                '  Porter       -- carries large loads of food',
                '  Hauler       -- elite food carrier; carries the most',
                '  Harvester    -- faster scavenger; collects dead enemies',
                '',
                '',
                'DEAD ANT TOXICITY',
                '-----------------',
                'Dead ant bodies emit a toxic aura after a few seconds. Living',
                'ants that walk through the aura take continuous damage. In large',
                'battles, piles of corpses can become a serious hazard. Invest in',
                'Undertaker-line ants to remove bodies quickly -- they are immune',
                'to the toxic aura and carry bodies to a safe drop zone.',
                '',
                '',
                'THE APHID FARM',
                '--------------',
                'Unlock the Leaf-Cutter advancement, then collect leaves and',
                'spend 500 food + 4 leaves to place an Aphid Farm on the map',
                '(use the button below Forager). The farm passively generates',
                'food as long as at least one Aphid Farmer is alive.',
                '',
                'When placing, the area within 100px of any anthill is invalid',
                '(shown as a red-outlined grey zone). Place it in clear ground.',
                'Auto Leaf Retrieval (toggle button) directs Leaf-Cutters to',
                'automatically deliver leaves to the anthill for you.',
                '',
                '',
                'THE QUEEN ANT',
                '-------------',
                'When you destroy an enemy anthill, it becomes capturable.',
                'Spend 2000 food to send a Queen Ant to the site. She will',
                'walk across the map and convert it into a second player anthill.',
                '',
                '  - The Queen has the same health as a Forager -- she is',
                '    very vulnerable while walking. Clear the path first!',
                '  - If she is killed, the site remains available and you',
                '    can spend 2000 food to send another Queen.',
                '  - Once converted, new ants spawn from all your anthills.',
                '  - Ants automatically navigate to their nearest anthill.',
                '',
                '',
                'NAME YOUR COLONY',
                '----------------',
                'Click on any of your anthills to name it. Type a name and',
                'press Enter or Escape when done, or click anywhere on the',
                'map to dismiss. Names appear above the anthill on the map.',
                '',
                '',
                'MUSIC',
                '-----',
                '- Main Ant Theme / Variations 1 & 2 -- rotate during calm play',
                '- Ant Hill Panic 1 & 2 -- alternate with base tracks when enemies are present',
                '- Lizard Theme -- plays when a Lizard is incoming or alive',
                '- Junco Theme -- plays while a bird is visiting the field',
                '',
                'Toggle music on/off with the M key.',
                'Note: Fn+F8 also works on Mac keyboards.',
                '',
                '',
                'THE BIRD',
                '--------',
                'Late in the game (high threat level) a large dark-eyed junco',
                'may visit the field. It will:',
                '  - Eat dead beetles and caterpillars (clears the field)',
                '  - Eat roughly half of the dead ants on the map',
                '  - Cause all ants and enemies to flee while it is present',
                '  - Leave on its own after a short visit',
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


    elif game_over:
        screen.blit(_dark_overlay, (0, 0))
        go_surf    = font_huge.render("Game Over", True, (255, 50, 50))
        score_surf = font_huge.render(f"Your score: {game_stats['score']}", True, (255, 200, 100))
        total_h    = go_surf.get_height() + 20 + score_surf.get_height()
        top_y      = PLAY_H // 2 - total_h // 2 - 40
        screen.blit(go_surf,    (SCREEN_WIDTH // 2 - go_surf.get_width()    // 2, top_y))
        screen.blit(score_surf, (SCREEN_WIDTH // 2 - score_surf.get_width() // 2, top_y + go_surf.get_height() + 20))
        _play_again_rect = pygame.Rect(SCREEN_WIDTH//2 - 140, PLAY_H//2 + 110, 280, 60)
        _pa_hover = _play_again_rect.collidepoint(pygame.mouse.get_pos())
        pygame.draw.rect(screen, (0,160,80) if _pa_hover else (0,120,60), _play_again_rect, border_radius=10)
        pygame.draw.rect(screen, (255,255,255), _play_again_rect, 2, border_radius=10)
        _pa_lbl = font_huge.__class__  # reuse font_medium size
        _pa_surf = font_medium.render("Play Again", True, (255,255,255))
        screen.blit(_pa_surf, (_play_again_rect.centerx - _pa_surf.get_width()//2,
                                _play_again_rect.centery - _pa_surf.get_height()//2))


    elif game_paused:
        screen.blit(_pause_overlay, (0, 0))
        pause_surf = font_huge.render("PAUSED", True, (255, 255, 255))
        screen.blit(pause_surf, (SCREEN_WIDTH//2 - pause_surf.get_width()//2, PLAY_H//2 - pause_surf.get_height()//2))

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
        # Rally point (orange dot)
        if rally_point is not None:
            pygame.draw.circle(_mm_surf, (220, 120, 0),
                               (int(rally_point[0]/MAP_W*_MM_W), int(rally_point[1]/MAP_H*_MM_H)), 3)
    # Viewport rectangle and border drawn every frame (cheap)
    _vx = int(cam_x / MAP_W * _MM_W)
    _vy = int(cam_y / MAP_H * _MM_H)
    _vw = int(SCREEN_WIDTH / MAP_W * _MM_W)
    _vh = int(PLAY_H / MAP_H * _MM_H)
    pygame.draw.rect(_mm_surf, (255, 255, 255, 180), (_vx, _vy, _vw, _vh), 1)
    pygame.draw.rect(_mm_surf, (0, 0, 0, 120), (0, 0, _MM_W, _MM_H), 1)
    screen.blit(_mm_surf, (_MM_X, _MM_Y))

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
            (forager_btn, f"Spawn {_spawn_n} forager{'s' if _spawn_n>1 else ''} ({FORAGER_COST} food each)"),
            (guard_btn, f"Spawn {_spawn_n} guard{'s' if _spawn_n>1 else ''} ({GUARD_COST} food each)"),
        ]
        # Forage button tooltip
        if forage_btn.collidepoint(_mp) and _has_forager:
            if forage_cooldown > 0:
                _forg_tip = "Forage: recharging..."
            elif build_mode_forage:
                _forg_tip = "Click the map to send some of your foragers there"
            else:
                _forg_tip = "Forage: send half your foragers to a spot (15s cooldown)"
            tip_surf = font_small.render(_forg_tip, True, (255, 255, 220))
            tip_bg   = pygame.Surface((tip_surf.get_width() + 8, tip_surf.get_height() + 4), pygame.SRCALPHA)
            tip_bg.fill((30, 30, 30, 200))
            tx = max(2, min(forage_btn.centerx - tip_surf.get_width()//2 - 4, SCREEN_WIDTH - tip_bg.get_width() - 2))
            ty = toolbar_y - tip_bg.get_height() - 3
            screen.blit(tip_bg,  (tx, ty))
            screen.blit(tip_surf, (tx + 4, ty + 2))
        # Rally button tooltip
        if rally_btn.collidepoint(_mp) and _has_guard:
            if rally_cooldown > 0:
                _rly_tip = "Rally: recharging..."
            elif build_mode_rally:
                _rly_tip = "Click the map to set rally point"
            elif rally_point:
                _rly_tip = f"Rally active — guards patrol the marked area ({math.ceil(rally_timer/60)}s left)"
            else:
                _rly_tip = "Send half your guards here temporarily"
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
        _al_l1 = font_btn.render("Auto Leaf", True, _al_txt)
        _al_l2 = font_btn.render("Retrieval", True, _al_txt)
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
        _q_col = (160, 120, 20) if _can_afford_queen else (55, 55, 55)
        _q_txt_col = (255, 255, 255) if _can_afford_queen else (130, 130, 130)
        pygame.draw.rect(screen, _q_col, queen_btn)
        _q_lbl = font_btn.render("Queen", True, _q_txt_col)
        screen.blit(_q_lbl, (queen_btn.centerx - _q_lbl.get_width()//2,
                              queen_btn.centery - _q_lbl.get_height()//2))
    # Queen button tooltip
    if queen_btn.collidepoint(_mp) and defeated_anthills_available > 0 and anthills and not game_over:
        if game_stats['food'] < QUEEN_COST:
            _qt = f"Queen: need {QUEEN_COST} food to send a queen ant"
        elif queen_ants:
            _qt = f"Queen en route — {len(queen_ants)} queen(s) walking"
        else:
            _qt = f"Send a queen to captured anthill ({QUEEN_COST} food)"
        tip_surf = font_small.render(_qt, True, (255, 220, 80))
        tip_bg   = pygame.Surface((tip_surf.get_width() + 8, tip_surf.get_height() + 4), pygame.SRCALPHA)
        tip_bg.fill((30, 30, 30, 200))
        tx = max(2, min(queen_btn.centerx - tip_surf.get_width()//2 - 4, SCREEN_WIDTH - tip_bg.get_width() - 2))
        ty = toolbar_y - tip_bg.get_height() - 3
        screen.blit(tip_bg,  (tx, ty))
        screen.blit(tip_surf, (tx + 4, ty + 2))
    if _has_guard or build_mode_rally or rally_point:
        _rly_col = (55,55,55) if rally_cooldown > 0 \
            else ((0,160,220) if build_mode_rally \
            else ((0,120,80) if rally_point \
            else (70,90,110)))
        _rly_lbl = "Rally"  # greyed out when on cooldown or active, no timer text
        pygame.draw.rect(screen, _rly_col, rally_btn)
        _rly_txt_col = (130,130,130) if rally_cooldown > 0 else (255,255,255)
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
            _at_default = (abs(pheromone_influence - 0.73) < 0.001 and
                           abs(deposit_strength    - 0.54) < 0.001 and
                           abs(evap_rate           - 0.99108) < 0.00001)
            btn_col = (55, 55, 55) if _at_default else color
        else: btn_col=color
        pygame.draw.rect(screen,btn_col,btn)
        
        text_col = (130, 130, 130) if btn_col == (55, 55, 55) else (255, 255, 255)
        label_surf = font_btn.render(label, True, text_col)
        screen.blit(label_surf, (btn.x + (btn.width - label_surf.get_width())//2, btn.centery - label_surf.get_height()//2))

    for rect,label,val in [(scent_slider,"Scent",pheromone_influence), (deposit_slider,"Deposit",deposit_strength/2.0), (evap_slider,"Evap",(evap_rate-0.970)/0.029)]:
        pygame.draw.rect(screen,(180,180,180),rect)
        hx2=rect.left+max(0,min(1,val))*rect.width
        pygame.draw.circle(screen,(255,255,255),(int(hx2),rect.centery),7)
        screen.blit(font.render(f"{label}: {int(val*100)}%",True,(255,255,255)),(rect.x, rect.y - 16))
    header = font_medium.render("Pheromone Trail", True, (200, 200, 200))
    header_x = scent_slider.x + (scent_slider.width - header.get_width()) // 2
    screen.blit(header, (header_x, toolbar_y + 8))

    ab = alive_beetles
    ac = alive_caterpillars
    al = alive_antlions
    alz = alive_lizards
    
    if grace_timer > 0 and not game_over: threat_text = f"Threat: starts in {grace_timer // 60}s"
    elif game_over: threat_text = f"Threat: HALTED"
    else: threat_text = f"Threat: {difficulty_mult:.1f}x"

    diff_label = "Beginner" if difficulty_speed == 0.8 else ("Hard" if difficulty_speed == 1.8 else ("Extreme" if difficulty_speed == 2.7 else "Normal"))
        
    # HUD: render base info in white, Food value in gold to make it prominent
    _first_name = colony_names.get(id(anthills[0]), "") if anthills else ""
    _colony_tag = f" | {_first_name}" if _first_name else ""
    _hud_pre  = f"Score: {game_stats['score']} | {diff_label}{_colony_tag} | {threat_text} | "
    _hud_food = f"Food: {game_stats['food']}"
    _hud_post = f" | Leaves: {game_stats.get('leaves',0)} | Ants: {len(ants)}"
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


    # --- Terminal performance diagnostics (every 5 seconds) ---
    if not hasattr(pygame, '_perf_next_ms'):
        pygame._perf_next_ms = pygame.time.get_ticks() + 5000
        pygame._perf_frame_count = 0
        pygame._perf_last_ms = pygame.time.get_ticks()
    pygame._perf_frame_count += 1
    if pygame.time.get_ticks() >= pygame._perf_next_ms:
        _now_ms = pygame.time.get_ticks()
        _elapsed = max(1, _now_ms - pygame._perf_last_ms)
        _actual_fps = pygame._perf_frame_count / (_elapsed / 1000.0)
        pygame._perf_next_ms = _now_ms + 5000
        pygame._perf_last_ms = _now_ms
        pygame._perf_frame_count = 0

        _perf_gfx   = "FAST" if fast_graphics else "BEST"
        _n_ants     = sum(1 for a in ants if a.alive)
        _n_dead     = len(dead_ants)
        _n_toxic    = sum(1 for da in dead_ants if da.death_timer > DEATH_GRACE)
        _n_dead_en  = len(dead_enemies)
        _n_enemy    = sum(1 for e in enemy_ants if e.alive)
        _n_leaves   = len(leaves)
        _n_foods    = len(foods)
        _n_beetles  = alive_beetles
        _n_cats     = alive_caterpillars
        _n_liz      = alive_lizards
        _n_ehill    = sum(1 for eh in enemy_anthills if eh.alive)
        _n_pheromone = len(active_pheromone_cells)

        _fps_rating = "GOOD" if _actual_fps >= 50 else ("OK" if _actual_fps >= 35 else "SLOW")

        # print(f"\n[DIAG] -- {_perf_gfx} graphics | {_actual_fps:.0f} FPS ({_fps_rating}) | Threat {difficulty_mult:.1f}x --")
        # print(f"  Entities:  ants={_n_ants}  dead_ants={_n_dead} (toxic={_n_toxic})  dead_enemies={_n_dead_en}")
        # print(f"             enemy_ants={_n_enemy}  enemy_hills={_n_ehill}  beetles={_n_beetles}  cats={_n_cats}  lizards={_n_liz}")
        # print(f"             leaves={_n_leaves}  foods={_n_foods}  pheromone_cells={_n_pheromone}")

        _hints = []
        if _n_ants > 150 and not fast_graphics:
            _hints.append(f"  ! {_n_ants} ants in BEST mode -- switch to FAST (Q key) for better FPS")
        if _n_dead > 80:
            _hints.append(f"  ! {_n_dead} dead ant bodies -- toxic aura checks expensive; upgrade Undertakers")
        if _n_toxic > 40:
            _hints.append(f"  ! {_n_toxic} toxic corpses -- each checks nearby ants every frame")
        if _n_dead_en > 30:
            _hints.append(f"  ! {_n_dead_en} dead enemy bodies -- Scavengers would clear these")
        if _n_leaves > 15:
            _hints.append(f"  ! {_n_leaves} leaves -- each runs push_away against all ants every frame")
        if _n_pheromone > 2000 and not fast_graphics:
            _hints.append(f"  ! {_n_pheromone} pheromone cells -- overlay skipped in FAST mode")
        if _actual_fps < 35:
            _hints.append(f"  * FAST mode skips: leg animation, pheromones, staggered updates -- press Q")
        if not _hints:
            _hints.append("  OK No obvious bottlenecks at current entity counts")
        # for _h in _hints:
        #     print(_h)

    if dev_mode_active:
        # Draw command buffer prompt in bottom-left corner
        if _dev_cmd_buf or True:  # always show prompt in dev mode
            _cmd_txt = f"> {_dev_cmd_buf}_" if _dev_cmd_buf else ("> [click map to place enemy anthill]" if _dev_place_hill else "> _")
            _cmd_surf = font_small.render(_cmd_txt, True, (100, 255, 100))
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
            ("queen", "spawn a queen toward nearest anthill"),
            ("all",   "spawn 5 of every ant role"),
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
            difficulty_speed, anthills, ants, dead_enemies,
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