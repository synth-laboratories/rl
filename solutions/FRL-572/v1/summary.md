# How much does an evaluator’s short-term memory cost the learner?

Suppose the reported mean of an action is its true mean times its frequency in the previous $M$ choices. Every report has independent standard Gaussian noise. A learner trying an unfamiliar action may see mostly noise for several rounds. Repeating the action makes each report more informative.

Take $K$ arms, $T$ rounds and suboptimality gaps between $\Delta$ and $2\Delta$. Define
$$
b=\max\{\Delta^{-2},(M/\Delta)^{2/3}\},\qquad L=1+\max\{0,\log(T/(Kb))\}.
$$
Then the minimax expected regret on the true means is within universal constant factors of
$$
\Delta\min\!\left\{T,K\max\!\left(\frac{L}{\Delta^2},
\left(\frac{M^2 L}{\Delta^2}\right)^{1/3}\right)\right\}.
$$
The learner knows the gap scale and sees the starting history, which may be arbitrary.

The cube root comes from adding the squared strengths of successive reports. During a short run the strengths increase linearly, so their squared sum grows cubically. A tournament exploits this growth by testing each contender in a consecutive block. A comparison of two environments bounds how much information any adaptive learner can collect before paying for those pulls.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
