================================================================
  BELLIGERANT -- README
================================================================

ATTRIBUTION
--------------
11 April 2026
This game was developed by Daniel Graves (danielrgraves@gmail.com)
and Beth Moore-Graves.
We used AI to help develop the game.
Thank you Claude (Anthropic; model= Sonnet 4.6, paid Pro plan), Gemini (Google; model= 3 Pro, paid plan), and Suno (Suno; paid Pro plan).
The goal is to distribute the game as Free and Open-Source.
Feel free to modify and expand the game, but keep it in the
Free and Open-Source spirit.
The game is distributed under the MIT License (see license.txt).

================================================================
  HOW TO INSTALL AND LAUNCH (Mac)
================================================================

STEP 1 -- Install Python
------------------------
If you don't already have Python 3 installed, download it from:
  https://www.python.org/downloads/

STEP 2 -- Install pygame
------------------------
Open Terminal (search "Terminal" in Spotlight) and run:
  pip3 install pygame

STEP 3 -- Make play.command double-clickable (one time only)
------------------------------------------------------------
  1. Open Terminal
  2. Run this command (type the command below with a space after, then drag play.command into Terminal for path, and press enter):
       chmod +x
  3. Then run this command (type the command below with a space after, then drag play.command into Terminal for path, and press enter):
       xattr -d com.apple.quarantine
  4. If macOS shows a security warning, right-click play.command
     -> Open -> Open to dismiss it permanently.
  5. You should now be able to launch the game by double clicking on play.command

STEP 4 -- Launch the game
-------------------------
Double-click play.command to start the game.

FALLBACK METHOD (always works, as long as you have Python3 and pygame already installed):
  1. Open Terminal
  2. Type:  bash  (with a space after "bash")
  3. Drag play.command into the Terminal window
  4. Press Enter

================================================================
  FILES
================================================================
  main.py                           -- the game
  play.command                      -- launch script (Mac)
  main_ant_theme.mp3          -- background music (base)
  variation_main_theme_1.mp3  -- background music (base variation 1)
  variation_main_theme_2.mp3  -- background music (base variation 2)
  Ant_Hill_Panic.mp3          -- background music (enemies present)
  Ant_Hill_Panic_2.mp3        -- background music (enemies, alternate)
  Lizard_Theme.mp3            -- background music (lizard)
  Junco_theme.mp3             -- background music (bird visit)
  README.txt                        -- this file
  license.txt                       -- MIT License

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

Enemies include Beetles, Caterpillars, and the fearsome Lizard
boss. The Enemy Anthill option (on by default) adds a rival ant
colony to the map. Late in the game, large junco birds may visit
to help clean the field of dead enemies.

Your colony survives as long as you have at least one ant alive
and one anthill standing. If your last anthill is destroyed by
enemy ants, the game ends immediately. Survive as long as
possible and aim for a high score!


CONTROLS
--------
- Select a difficulty on the launch screen to start
- Enemy Anthill is ON by default; toggle it on the launch screen
- Click "About" (lower-right of launch screen) to read this file
- Click "Hill" to enter build mode, then click the play area
  to place your anthill (costs 5 food)
- Click "Forager" or press F to spawn forager ants (4 food each)
- Click "Guard" or press G to spawn guard ants (6 food each)
- Having 100+ food spawns 2 ants per click/keypress
- Having 500+ food spawns 5 ants per click/keypress
- Having 1000+ food spawns 10 ants per click/keypress
- Click "Rally" (above Guard) to send roughly half your
  guard-class ants to a target location for 15 seconds
  (15-second cooldown; button greys out when unavailable)
- Click "Forage" (above Forager) to send half your foragers
  to a target location (15-second cooldown)
- Click advancement tree icons to toggle evolution paths on/off
- Hover over advancement tree icons to see unit descriptions
- Use the Pheromone Trail sliders to tune ant behaviour
- Press P or click the Pause button to pause / resume
- Press M to toggle music on/off
- SFX and Music can be toggled on/off independently
- Click a leaf on the map to send a Leaf-Cutter ant to fetch it
  (keep clicking different leaves to queue multiple retrievals)
- Click a carrying ant to instruct it to place or deliver the leaf

MAP & CAMERA
------------
The map is larger than the screen. Scroll to explore:
- Use the arrow keys (fast scrolling)
- Move the mouse to the screen edge (if Edge Scroll is enabled)
- Click and drag the minimap (top-right corner) to jump anywhere
- The minimap shows your ants, enemies, anthill, rally point,
  and the enemy anthill when that feature is enabled
- Toggle edge scrolling on/off with the Edge Scroll toolbar button


DIFFICULTY
----------
- Beginner  -- slower threat progression; includes helpful tips
- Normal    -- standard threat progression
- Hard      -- faster threat progression
- Extreme   -- very fast threat progression

The Enemy Anthill adds significant pressure at all difficulties.
Your anthill has limited health -- if enemy ants destroy it and
you have no other anthills, the game is over.


ANTHILL HEALTH
--------------
Your anthill can take damage from enemy ants. A health bar
appears above it when damaged. If it reaches zero:

  - If you have multiple anthills, the destroyed one converts
    into a new enemy anthill (at full strength!) and the game
    continues. Send a Queen to recapture it.
  - If it was your only anthill, the game ends immediately.

Enemy ants aggressively target your anthill -- keep guards
near your nest and use the Rally button to intercept attacks.


ADVANCEMENT TREE
----------------
Ants evolve after gaining experience (deliveries or kills).
Advancing costs food. Paths include:

  Forager -> Scout -> Carrier / Porter / Hauler
                   -> Scavenger -> Harvester
                   -> Leaf-Cutter -> Aphid Farmer
  Guard   -> Fire Ant -> Soldier -> Major Soldier -> Super Major
          -> Undertaker -> Gravekeeper -> Necrophorist
          -> Poison Ant

Key units:
  Forager      -- collects food from the map
  Scout        -- faster forager; carries more
  Carrier      -- heavy hauler; carries a lot of food
  Scavenger    -- collects dead enemy bodies for food
  Leaf-Cutter  -- retrieves fallen leaves; enables Aphid Farm
  Aphid Farmer -- tends the Aphid Farm for passive food income
  Guard        -- basic fighter
  Fire Ant     -- stronger fighter with health regeneration
  Poison Ant   -- weak fighter but releases a massive venom
                  burst on death -- deadly to large predators
  Soldier      -- heavy fighter; high health
  Major Soldier -- advanced fighter; very high health and damage
  Super Major  -- elite fighter; the colony's mightiest warrior
  Undertaker   -- removes dead ant bodies (toxic to living ants)
  Gravekeeper  -- faster undertaker
  Necrophorist -- fastest undertaker; keeps the field clear
  Porter       -- carries large loads of food
  Hauler       -- elite food carrier; carries the most
  Harvester    -- faster scavenger; collects dead enemies


DEAD ANT TOXICITY
-----------------
Dead ant bodies emit a toxic aura after a few seconds. Living
ants that walk through the aura take continuous damage. In large
battles, piles of corpses can become a serious hazard. Invest in
Undertaker-line ants to remove bodies quickly -- they are immune
to the toxic aura and carry bodies to a safe drop zone.


THE APHID FARM
--------------
Unlock the Leaf-Cutter advancement, then collect leaves and
spend 500 food + 4 leaves to place an Aphid Farm on the map
(use the button below Forager). The farm passively generates
food as long as at least one Aphid Farmer is alive.

When placing, the area within 100px of any anthill is invalid
(shown as a red-outlined grey zone). Place it in clear ground.
Auto Leaf Retrieval (toggle button) directs Leaf-Cutters to
automatically deliver leaves to the anthill for you.


THE QUEEN ANT
-------------
When you destroy an enemy anthill, it becomes capturable.
Spend 2000 food to send a Queen Ant to the site. She will
walk across the map and convert it into a second player anthill.

  - The Queen has the same health as a Forager -- she is
    very vulnerable while walking. Clear the path first!
  - If she is killed, the site remains available and you
    can spend 2000 food to send another Queen.
  - Once converted, new ants spawn from all your anthills.
  - Ants automatically navigate to their nearest anthill.


NAME YOUR COLONY
----------------
Click on any of your anthills to name it. Type a name and
press Enter or Escape when done, or click anywhere on the
map to dismiss. Names appear above the anthill on the map.


MUSIC
-----
- Main Ant Theme / Variations 1 & 2 -- rotate during calm play
- Ant Hill Panic 1 & 2 -- alternate with base tracks when enemies are present
- Lizard Theme -- plays when a Lizard is incoming or alive
- Junco Theme -- plays while a bird is visiting the field

Toggle music on/off with the M key.
Note: Fn+F8 also works on Mac keyboards.


THE BIRD
--------
Late in the game (high threat level) a large dark-eyed junco
may visit the field. It will:
  - Eat dead beetles and caterpillars (clears the field)
  - Eat roughly half of the dead ants on the map
  - Cause all ants and enemies to flee while it is present
  - Leave on its own after a short visit
The bird has unlimited health and cannot be fought. It plays
its own music track while on the field.


THE LIZARD
----------
A large lizard appears at moderate threat levels. It is a
powerful boss enemy that:
  - Moves slowly but deals heavy damage on contact
  - Has a large health pool that scales with difficulty
  - Is particularly vulnerable to Poison Ant death bursts
  - Drops a large food reward when killed (collected by Scavengers)

Multiple lizards can appear at very high threat levels.


THE ENEMY ANTHILL
-----------------
The Enemy Anthill is ON by default. A rival ant colony
appears starting at threat 3.0, placed well away from your
anthill. A new enemy colony can appear at each subsequent
threat level (4.0, 5.0, 6.0...).

  - Enemy ants aggressively hunt your ants and anthill
  - They strongly prefer to target your anthill
  - Attacking an enemy anthill triggers a rapid spawn surge
    as defenders rush out to protect it
  - Destroying the anthill stops its spawns; the mound
    remains and can be claimed with a Queen
  - Enemy ants have health regeneration and flee from birds
  - Dead enemy bodies yield food (collected by Scavengers)
    -- larger, stronger enemies drop more food

Use the Rally button to send guards to attack the enemy anthill
while keeping the rest of your colony at home to defend.

Dev tip: type "hill" in the in-game command prompt and click
the map to place an enemy anthill anywhere. The feature is
enabled automatically if it was toggled off.


================================================================
  THIRD-PARTY LIBRARIES & LICENCES
================================================================

This game uses the following open-source libraries:

Pygame 2.x
  Role: Game engine -- display, input, audio, and clock.
  Licence: GNU Lesser General Public Licence v2.1 (LGPL-2.1)
  Source: https://www.pygame.org

Python Standard Library (math, random, array, os)
  Role: Mathematics, random number generation, memory-efficient
  arrays, and file path handling.
  Licence: Python Software Foundation Licence (PSF-2.0)
  Source: https://www.python.org

mutagen (optional)
  Role: Reads the duration of the bird music track so it starts
  at a random position. Falls back gracefully if not installed.
  Licence: GNU General Public Licence v2 (GPL-2.0)
  Source: https://mutagen.readthedocs.io
  Install (optional): pip3 install mutagen