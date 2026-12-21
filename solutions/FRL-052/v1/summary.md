# Can offline learning achieve a cubic horizon cost with linear features?

**Yes.** When the recorded games cover every feature direction, ordinary least squares suffices. For fixed accuracy, dimension and confidence, the leading episode count grows as the cube of the horizon, up to logarithms. There are games in which this power is necessary.

## What the learner sees

Imagine trying to learn a game from recordings. At each turn the learner has a list of measurements for every possible move. The expected reward and the probability of each next state must be linear functions of those measurements. Their coefficients can change from turn to turn. The learner fits the last turn first, then works backwards, reusing all the recordings each time.

## Why one power disappears

A surprise on the first move could be worth the whole game. Charging for a surprise that large on every move gives a loose bound. Consider instead the best expected score still available. It cannot increase on average as the recorded player moves, even if the player makes bad choices. The proof uses this fact to put a single budget on the sum of the fluctuations over the game.

To use that budget in the regression, the proof first adds up the noise variances across the measurements. The squared lengths of the measurement vectors are at most one, so this sum fits inside the same budget. A separate estimate handles the fact that the recorded games have already been used to choose future moves.

## What if only the last move pays?

In an example with two states, each move can take the player from waiting to success. Paying a point on every turn in the success state gives the cubic cost. Paying a point only if the player is there at the final turn makes the leading cost linear in horizon. Both statements use a fixed absolute error measured in points. The first game can pay many more points.

The [proof](manuscript.md) gives a sufficient sample threshold that can be large even for small games. It does not estimate how many games a particular neural network will need.
