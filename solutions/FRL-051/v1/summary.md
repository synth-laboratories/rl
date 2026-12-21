# Can we learn an expert’s rewards efficiently despite random transitions?

**Yes.** If we know the rules of the game, we can subtract the part of a demonstration that came from luck. Even a rough first estimate of what the player wants gives a correction that is right on average when applied to fresh games.

## A player and a lottery

Suppose a player chooses left or right, then a coin gives them three extra points or takes three away. The coin is fair and neither choice can change it. The player prefers right but picks it only three times out of four.

Watch eight games. A method that tries to match the total points, including the lottery, identifies the preferred direction about **67%** of the time. Removing the random bonus before fitting the preference raises this to about **93%**. Those are exact probabilities rounded to whole percentages, with ties broken by a fair coin.

## When the action changes the odds

In a longer game the player's move may change the odds of reaching a valuable state. The correction keeps that effect. It subtracts the difference between the features of the future the player actually reached and their expected values **given the move the player chose**.

The learner splits the games in two. It uses each half to make predictions for the other, then fits the reward weights to the corrected observations. All three fits are convex. The main theorem bounds the error in the weights, giving more importance to directions that strongly affect the player's choices.

## What the guarantee needs

The player must make choices according to the specified model, with known randomness in decision making. The dynamics must be known and the demonstrations independent. There must be enough information to identify all reward directions. Weakly identified directions can make the sufficient sample threshold large. The eight-game calculation illustrates the mechanism separately.
