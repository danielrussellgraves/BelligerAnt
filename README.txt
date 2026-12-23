================================================================
  BELLIGERANT -- README
================================================================

ATTRIBUTION
--------------
Version 2.0.1 (22 December 2026)
This game was developed by Daniel Graves (danielrgraves@gmail.com)
and Beth Moore-Graves.
We used AI to help develop the game.
Thank you Claude (Anthropic; models= Sonnet 4.6, Opus 5.5 Medium and
Opus 5.6 Medium, paid Pro plan), Gemini (Google; model= 3 Pro, paid
plan), and Suno (Suno; paid Pro plan).
The goal is to distribute the game as Free and Open-Source.
Feel free to modify and expand the game, but keep it in the
Free and Open-Source spirit.
The game is distributed under the MIT License (see license.txt).
Get the latest version on GitHub:
  https://github.com/danielrussellgraves/BelligerAnt

================================================================
  HOW TO INSTALL AND LAUNCH (Mac)
================================================================

STEP 1 -- Install Python
------------------------
If you don't already have it, download Python 3.13 (macOS
installer) from:
  https://www.python.org/downloads/macos/
Python 3.9 to 3.13 all work. Pygame can't be installed the normal
way on Python 3.14 or newer yet -- see Step 2 if that is what you
have.

STEP 2 -- Install pygame
------------------------
Open Terminal (search "Terminal" in Spotlight) and run:
  python3 -m pip install pygame
On Python 3.14 or newer, run this instead (pygame-ce is a
compatible version of pygame; install one or the other, not both):
  python3 -m pip install pygame-ce
To see which Python you have, run:  python3 --version

STEP 3 -- Make play.command double-clickable (one time only)
------------------------------------------------------------
  1. Open Terminal (search "Terminal" in Spotlight).
  2. Type or paste:   chmod +x
     then press the SPACE bar once (there must be a space
     after the x).
  3. Drag the play.command file from its folder in Finder into
     the Terminal window. Its full path is typed in for you.
     The line now looks something like:
       chmod +x /Users/you/Downloads/BelligerAnt/play.command
  4. Press Enter.
  5. Type or paste:   xattr -d com.apple.quarantine
     then press the SPACE bar once.
  6. Drag play.command into the Terminal window again.
     The line now looks something like:
       xattr -d com.apple.quarantine /Users/you/.../play.command
  7. Press Enter. (If it says "No such xattr", that is fine --
     the file was never quarantined.)
  8. Now you can double-click the play.command icon in Finder
     and the game should open.
  9. If macOS still blocks it, open System Settings -> Privacy &
     Security, scroll down to Security and click Open Anyway.
     (On macOS 14 or older you can also right-click play.command
     and choose Open.)

STEP 4 -- Launch the game
-------------------------
Double-click play.command to start the game.

FALLBACK METHOD (always works):
  1. Open Terminal
  2. Type:  bash  (with a space after "bash")
  3. Drag play.command into the Terminal window
  4. Press Enter

================================================================
  FILES
================================================================
  main.py                     -- the game
  play.command                -- launch script (Mac)
  main_ant_theme.mp3          -- background music (base)
  variation_main_theme_1.mp3  -- background music (base variation 1)
  variation_main_theme_2.mp3  -- background music (base variation 2)
  Ant_Hill_Panic.mp3          -- background music (enemies present)
  Ant_Hill_Panic_2.mp3        -- background music (enemies, alternate)
  Lizard_Theme.mp3            -- background music (lizard)
  Junco_theme.mp3             -- background music (bird visit)
  README.txt                  -- this file
  license.txt                 -- MIT License

The game also writes these files:
  ~/.belligerant_settings.json -- your saved settings
  ~/.belligerant_records.json  -- best run on each difficulty
  belligerant_crash.log        -- only if the game crashes
                                  (in the game folder)

================================================================

ABOUT THE GAME
--------------
BelligerAnt is a real-time strategy game where you build and
manage an ant colony, gathering food to grow your forces while
defending against increasingly dangerous enemies.

Place your anthill, then recruit Foragers to collect food and
Guards to fight off invaders. As your ants gain experience
they evolve into more powerful forms -- unlock the advancement
tree to branch into specialised roles like Fire Ants, Soldiers,
Undertakers, Scavengers, Leaf-Cutters, Aphid Farmers, and more.

Enemies include Beetles, Caterpillars, the fearsome Lizard
boss, rival enemy ant colonies that appear as the threat grows,
and, very late in the game, Antlions. Large junco birds may also
visit in the later game and clean up the dead.

Every game the map looks a little different, with irregular
sandy patches breaking up the grass (they are just scenery).


HOW TO WIN
----------
Claim TERRITORY: hold 35% of the map for 60 seconds in a row.

  - Your territory is shown in the top bar (Territory: N%) and
    shaded on the minimap.
  - Each anthill claims a circle around it, each highway claims
    a strip along it, and with 3 or more anthills the land
    between your outermost anthills counts too.
  - To grow it: destroy enemy anthills, send Queens to found new
    nests on their ruins, and let the highways link them up.
  - Each living enemy anthill inside your territory cuts out a
    circle covering 10% of the map until you destroy it.
  - At 35% a TERRITORY panel (top left) fills over 60 seconds.
    Drop below 35% and it starts again.
  - When it fills, the Victory screen shows your stats. Choose
    Accept Victory (records the win and returns to the start
    screen) or Keep Playing.

You lose when your last anthill is destroyed or all of your ants
are dead. If you chose Keep Playing and later lose, the end screen
notes you had already won. Either way, the end screen shows your
stats and your best score on that difficulty.


CONTROLS
--------
Starting out
- Select a difficulty on the launch screen to start
- Click "About" (lower-right of launch screen) to read this file
- Click "Hill" to enter build mode, then click the play area
  to place your anthill (costs 5 food). The glowing patch on
  the minimap marks the richest food area at the start.

Recruiting ants
- Click "Forager" or press F to spawn forager ants (4 food each)
- Click "Guard" or press G to spawn guard ants (6 food each)
- Having 100+ food spawns 2 ants per click/keypress
- Having 500+ food spawns 5 ants per click/keypress
- Having 1000+ food spawns 10 ants per click/keypress
- Shift+click Forager or Guard to auto-buy that ant every 3
  seconds whenever food allows (gold outline); shift+click
  again to stop
- Click advancement tree icons to toggle evolution paths on/off
  (green = on, red = off); hover to see unit descriptions

Rally (button above Guard)
- Click Rally, then click a target. Roughly half your free
  guard-class ants answer:
  - Open ground: guards gather there for 30 seconds
  - On or near an enemy creature: guards hunt it until it dies
    (red ring)
  - An enemy anthill: siege -- guards attack it until it falls
    (magenta ring)
  - One of your anthills: defend -- guards patrol around it
    until it has been safe for 10 seconds
- Rallies and hunts keep pulling in free guards within a short
  range every few seconds; sieges and defences recruit from
  much farther away
- Rally charges stack up to 3. The Rally button turns a deeper
  blue the more charges are ready; each charge refills in 30
  seconds. Up to 3 rallies can be active at once.
- Click the small circled x next to a rally marker or ring to
  call that order off. Right-click calls off your newest rally
  (or cancels placement, if you are placing something).

Forage (button above Forager)
- Click Forage, then click the map: half your foragers head
  there for 30 seconds (15-second cooldown). Free foragers that
  come within a short range keep joining while it is up.
- Click the small circled x by the green marker to cancel it.

Fighting
- Guards near an anthill under attack rush to defend it
- Click an anthill that is under attack to rally guards to it at
  once (no need to press Rally first; uses one Rally charge)
- Enemy ants are tough -- one guard alone loses. A guard that
  engages an enemy ant calls free guards nearby to swarm it,
  so keep your guards together.

Leaves
- Click a leaf on the map to send a Leaf-Cutter ant to fetch it
  (keep clicking different leaves to queue multiple retrievals)
- Click a carrying ant to tell it where to place the leaf
- Bring Leaves Home (toggle button): when on, a Leaf-Cutter
  carries each leaf you send it for straight back to the anthill
  instead of waiting for you to say where to put it

Game and settings
- Press P or click the Pause button to pause / resume; the
  pause screen shows a quick list of controls
- Press M to toggle music on/off; SFX and Music can be toggled
  independently with their buttons
- Esc cancels Hill/Rally/Forage/Queen/Aphid Farm placement,
  closes About, and leaves full screen
- Use the Pheromone Trail sliders to tune how foragers follow
  scent trails
- Your settings (SFX, Music, Edge Scroll, graphics mode, full
  screen and the pheromone sliders) are remembered next time

On-screen information (top left)
- GRACE PERIOD bar: starts when you place your first anthill;
  enemies start coming once it is full
- ENEMY ANTHILL / LIZARD INCOMING bar: fills over the last 10
  seconds before one arrives
- Anthill under attack alerts, siege progress (click a siege
  panel to jump to it) and the territory hold
- Short messages about what is happening in your colony
- Rally and forage markers show a small bar of their time left


MAP & CAMERA
------------
The map is larger than the screen. Scroll to explore:
- Use the arrow keys (fast scrolling)
- Press Tab to jump between your anthills
- Click and drag the minimap (top-right corner) to jump anywhere
- Move the mouse to the screen edge (if Edge Scroll is enabled
  with the Edge Scroll toolbar button)
- When an anthill off screen is attacked, a red arrow appears at
  the screen edge; click it to jump there
- The minimap shows your ants, enemies, anthills, rallies,
  enemy anthills and your territory
- Full screen: Cmd+Ctrl+F (or F11, or Option+Enter), the green
  window button, or the Full Screen button on the start screen;
  Esc returns to a window


GRAPHICS
--------
- Best Graphics draws everything in full detail
- Fast Graphics draws simpler ants and skips the scent trails,
  and updates ants in turn to keep big colonies smooth. The
  game plays the same either way.
- If the frame rate stays low for a while in a big game, the
  game offers to switch to Fast Graphics (at most twice a game)


DIFFICULTY
----------
- Beginner  -- slower threat progression, a 3-minute grace period,
               30 food instead of 5 to start with, and tips
               that walk you through the game
- Normal    -- standard threat progression, 45-second grace period
- Hard      -- faster threat progression, 34-second grace period
- Extreme   -- very fast threat progression, 34-second grace period

The threat level rises over time once the grace period ends.
Beetles and caterpillars come first, then enemy anthills
(from threat 4.0) and lizards (from threat 5.0). Antlions turn up
much later, in long games.


ANTHILL HEALTH
--------------
Your anthill can take damage from enemy ants. A health bar
appears above it when damaged. If it reaches zero:

  - If you have multiple anthills, the destroyed one converts
    into a new enemy anthill (at full strength!) and the game
    continues. Destroy it and send a Queen to recapture it.
  - If it was your only anthill, the game ends immediately.

The game also ends if every one of your ants dies.

Enemy ants aggressively target your anthill -- keep guards
near your nest, and click your anthill while it is under attack
to rally guards to it.


ADVANCEMENT TREE
----------------
Ants evolve after gaining experience (deliveries or kills).
Advancing costs food. Click an icon in the toolbar to switch a
role on (green) or off (red).

The Scavenger, Leaf-Cutter, Undertaker and Poison Ant branches
start switched off (so does Scout in Beginner), so turn on the
ones you want. When several branches are on, your ants split
between them.

The paths are:

  Forager -> Scout -> Carrier -> Porter -> Hauler
                   -> Scavenger -> Harvester
                   -> Leaf-Cutter -> Aphid Farmer
  Guard   -> Fire Ant -> Soldier -> Major Soldier -> Super Major
          -> Undertaker -> Gravekeeper -> Necrophorist
          -> Poison Ant

Key units:
  Forager      -- collects food from the map
  Scout        -- faster forager; carries more
  Carrier      -- heavy hauler; carries a lot of food
  Porter       -- carries large loads of food
  Hauler       -- elite food carrier; carries the most
  Scavenger    -- collects dead enemy bodies for food
  Harvester    -- faster scavenger; collects dead enemies
  Leaf-Cutter  -- retrieves fallen leaves; leads to Aphid Farmer
  Aphid Farmer -- lets you build Aphid Farms and tends them for
                  passive food income
  Guard        -- basic fighter
  Fire Ant     -- tougher, harder-hitting fighter (all fighters
                  slowly regenerate health)
  Soldier      -- heavy fighter; high health
  Major Soldier -- advanced fighter; very high health and damage
  Super Major  -- elite fighter; the colony's mightiest warrior
  Poison Ant   -- attacks twice as fast as other fighters and
                  releases a huge venom burst when it dies,
                  hurting every enemy nearby -- deadly to large
                  predators and enemy anthills
  Undertaker   -- removes dead ant bodies (toxic to living ants)
  Gravekeeper  -- faster undertaker
  Necrophorist -- fastest undertaker; keeps the field clear


DEAD ANT TOXICITY
-----------------
Dead ant bodies emit a toxic aura after a few seconds. Living
ants that walk through the aura take continuous damage. In large
battles, piles of corpses can become a serious hazard. Invest in
Undertaker-line ants to remove bodies quickly -- they are immune
to the toxic aura and carry bodies to a safe drop zone. Bodies
lying right on top of an anthill don't harm anyone.


THE APHID FARM
--------------
Switch on Leaf-Cutter and Aphid Farmer in the advancement tree
and bring leaves home. Once you have an Aphid Farmer, spend 500
food + 4 leaves to place an Aphid Farm on the map (use the button
below Forager). The farm passively generates food as long as at
least one Aphid Farmer is alive.

When placing, the area within 100px of any anthill (yours,
enemy or a defeated mound) and the space around existing aphid
farms (farms can't overlap) are invalid, shown as red-outlined
grey zones. Place it in clear ground.


HIGHWAYS
--------
Once you have two or more anthills, worn dirt highways link
them into a branching network:
  - new anthills branch off the nearest road at a junction
  - a perimeter road runs around the outside of the colony
  - diagonal roads cut across large open spaces inside it
  - a direct road is added where the network would be a long
    detour
Your ants travel 2.8x faster on highways and use them whenever
that gets them somewhere sooner -- rallies, forage trips, food
carriers heading home (sometimes to a farther anthill), and
Queens. The network is rebuilt whenever you gain or lose an
anthill.


THE QUEEN ANT
-------------
When you destroy an enemy anthill, its mound can be claimed.
Click Queen (2000 food), then click the defeated anthill you
want her to claim (it pulses gold); click Queen again to cancel.
She walks there, riding your highways when that is quicker,
and converts it into a new player anthill.

  - The Queen has the same health as a Forager -- she is
    very vulnerable while walking. Clear the path first!
  - If she is killed, the site remains available and you
    can spend 2000 food to send another Queen.
  - Once converted, new ants appear at any of your anthills
    (picked at random), and the new nest joins your highways and
    territory.


NAME YOUR COLONY
----------------
Double-click any of your anthills to name it (not while it is
under attack: clicking it then defends it). Type a name and
press Enter or Escape when done, or click anywhere on the
map to dismiss. Names appear above the anthill on the map.


MUSIC
-----
- Main Ant Theme / Variations 1 & 2 -- rotate during calm play
- Ant Hill Panic 1 & 2 -- alternate with the calm tracks while
  enemies are present
- Lizard Theme -- plays when a Lizard is incoming or alive
- Junco Theme -- plays while a bird is visiting the field

Music keeps playing while the game is paused and on the end
screens. Toggle it on/off with the M key.


THE BIRD
--------
From threat 5.0, once enough bodies are lying around, a large
dark-eyed junco may visit the field. It will:
  - Hop from body to body, eating dead ants, beetles and
    caterpillars
  - Scare away nearby ants, beetles, caterpillars and enemy ants
  - Leave on its own after a short visit
The bird has unlimited health and cannot be fought. It plays
its own music track while on the field.


THE LIZARD
----------
A large lizard appears from threat 5.0. It is a powerful boss
enemy that:
  - Moves slowly but deals heavy damage on contact
  - Eats your ants, beetles and enemy ants
  - Has a large health pool that grows with the threat level
  - Is particularly vulnerable to Poison Ant death bursts
  - Drops a large food reward when killed (collected by
    Scavengers)

Rally, then click the lizard, to hunt it with many guards at
once. Multiple lizards can appear at very high threat levels.


THE ANTLION
-----------
Very late in a long game (about 13 minutes after threat 3.0)
antlions start digging sandy pits around the map. An antlion:
  - Stays in its pit, pulling in any of your ants that come close
    and biting those that reach the middle
  - Gets tougher and digs a wider pit the higher the threat is
  - Stays until it is killed, and leaves no body to collect

Rally, then click the pit, to send guards to hunt it.


THE ENEMY ANTHILL
-----------------
Rival ant colonies appear as the threat grows: the first a
while after threat 4.0, then more at regular threat steps,
placed well away from your anthills. A warning bar fills over
the last 10 seconds before each one arrives.

  - Enemy ants are tough, regenerate health, and aggressively
    hunt your ants and anthills
  - Each enemy anthill keeps sending out enemy ants until it
    is destroyed; the mound remains and can be claimed with a
    Queen
  - Enemy ants flee from birds
  - Dead enemy bodies yield food (collected by Scavengers)
    -- larger, stronger enemies drop more food

Rally, then click an enemy anthill, to lay siege: your rallied
guards focus the anthill until it falls (more keep joining from
far away), while guards near home defend your own anthills.
Poison Ant death bursts also damage enemy anthills.


DEVELOPER MODE
--------------
For testing, or just for fun: type  dev  on the launch screen to
choose your starting food, threat level, difficulty and leaves.
Developer games don't count toward your best scores. While
playing one, type a command and press Enter:
  hill  -- then click the map to place an enemy anthill there
           (also turns enemy anthills on if they were off)
  queen -- then click any enemy anthill to send it a free Queen
  all   -- spawn 5 of every kind of ant
  road  -- turn the anthill highways on or off
  horde -- turn a limit on enemy ants on or off (off at the start,
           so enemy anthills keep spawning without limit)
You can also click a tree icon for Forager or Guard, or
double-click any other, to spawn that ant.


================================================================
  THIRD-PARTY LIBRARIES & LICENCES
================================================================

This game uses the following open-source libraries:

Pygame 2.x (or pygame-ce)
  Role: Game engine -- display, input, audio, and clock.
  Licence: GNU Lesser General Public Licence v2.1 (LGPL-2.1)
  Source: https://www.pygame.org

Python Standard Library (including math, random, array and json)
  Role: Mathematics, random number generation, memory-efficient
  arrays, file path handling, and saving settings and records.
  Licence: Python Software Foundation Licence (PSF-2.0)
  Source: https://www.python.org

numpy (optional)
  Role: Speeds up drawing the pheromone trails. The game works
  the same without it.
  Licence: BSD 3-Clause
  Source: https://numpy.org
  Install (optional): python3 -m pip install numpy

mutagen (optional)
  Role: Reads the duration of the bird music track so it starts
  at a random position. Falls back gracefully if not installed.
  Licence: GNU General Public Licence v2 (GPL-2.0)
  Source: https://mutagen.readthedocs.io
  Install (optional): python3 -m pip install mutagen


IF THE GAME CRASHES
-------------------
The error is saved to belligerant_crash.log in the game folder
(next to main.py). Please send that file to
danielrgraves@gmail.com.
