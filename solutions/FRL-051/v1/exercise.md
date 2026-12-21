# Can a lucky streak make a preference look stronger?

In the two-step game the action $a$ is either $+1$ or $-1$ with mean $\mu$. A fair sign $y$ is drawn independently. The feature sum is $a+Cy$. The expert's reward is its feature sum times a single unknown weight.

1. Can increasing $C$ change what the expert chooses in this game?
2. With $\mu=1/2$ and $C=3$, what are the variances before and after the correction?
3. In eight games the player chooses $+1$ six times and receives a positive lottery sign three times. Does the ordinary fit favor $+1$ when $C=3$? Does the corrected one?
4. In a game where actions affect the lottery, should we subtract the entire lottery outcome?
5. Does a wrong pilot necessarily bias the corrected feature mean on fresh games?
6. Can we justify the two-fold argument by conditioning on both fitted pilots at once?
7. Does the theorem give a fast method for learning the unknown transition probabilities as well?

## Answer key

1. No. Both moves face the same lottery with mean zero. The choice probabilities depend only on their reward difference and the known entropy coefficient.
2. The ordinary variance is $1-1/4+9=39/4$. The corrected variance is $3/4$. The ratio is thirteen.
3. No. The sum of actions is four, the lottery contributes minus six and the ordinary total is negative. Yes. The corrected total is four.
4. No. Subtract the deviation from the expectation given the observed move. Otherwise the correction could erase part of the expert's reason for choosing that move.
5. No. For any fixed pilot, each observed future feature prediction minus its conditional expectation has mean zero. Pilot quality determines how much variance remains.
6. No. A fold helped determine its own pilot. For each fold the proof conditions only on the opposite pilot, then combines the two probability bounds.
7. No. The estimator uses the given transition tables to compute conditional expectations.
