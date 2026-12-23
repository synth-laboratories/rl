# How many comparisons are needed to rank items with several noisy judges?

Suppose a judge ranks A ahead of B, but only just. Must the learner ask the judge to compare A with B millions of times to settle the question? A third item C can change the answer.

## When a third item helps

Suppose A always beats C while B wins only three quarters of the time. Under **strong stochastic transitivity**, if B ranked higher, it would do at least as well against C as A does. The contrast against C thus carries information even when the direct A–B comparison is nearly a coin flip.

## How much information is enough?

For each neighboring pair choose the judge and comparison that separate them most. Measure separation by the difference between the square roots of the two smaller outcome probabilities, using a common opponent. The direct comparison is included by using a reference probability of one half. The manuscript defines this using absolute gaps, so the formula also handles opponents between items.

Square the separation, take its reciprocal and add over consecutive ranks. Call the sum $W$. A maximum spanning tree computes the same value from the unsigned gaps without knowing the order.

For $N$ items at error probability $\delta\le1/8$, the least expected query count at the given instance lies between
$$
\frac{1}{64}\log(1/\delta)W
\quad\text{and}\quad
544\log(16N/\delta)W .
$$

## What choosing the fastest procedure means

Each procedure has to be correct everywhere. It can start by testing a proposed order with proposed judges while also running a slower general method. Some choice of those guesses works well on the given instance. A single learner starting without a useful guess can spend much more just locating a reliable judge.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
