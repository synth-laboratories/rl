# Which width controls a burst?

A state has two actions. The upper scores are $9/10,4/5$ and the lower scores are $0,4/5$. The learner chooses the largest upper score.

1. Compute the width between the statewise maxima. Compute the width of the chosen action. If the true action values are $0,4/5$, which width bounds the action gap?
2. Suppose two visits have successor widths $x_1,x_2\ge0$. Three subsequent visits use their average. With no radius added, what is the largest ratio of summed output squares to summed input squares, for a nonzero input?
3. Suppose all the chosen action widths in $H$ layers across many episodes have sum of squares at most $B$. On each visited row the true action gap is at most the width plus $6W$. Bound the total observed gap on any $k$ episodes. Does it matter if we picked those episodes after inspecting the observations?

## Answer key

The state width is $1/10$, the action width is $9/10$, and the action gap is $4/5$. Only the action width covers that gap. Another action can give an excellent lower bound on the best value without giving a useful lower bound on the action we took.

The ratio is $3(x_1+x_2)^2/[4(x_1^2+x_2^2)]$. Cauchy's inequality gives at most $3/2$, with equality when the two widths agree.

The selected $Hk$ terms have sum at most $\sqrt{HkB}$ by the same inequality. Hence the gap is at most $\sqrt{HkB}+6WHk$. The argument is deterministic, so the choice can be retrospective. Moving from observed rows to conditional policy regret requires the additional probability argument in §4 of the [paper](manuscript.md).
