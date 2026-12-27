# FRL-600 · Random improvement subsets can take superpolynomial time

## A discounted construction

No. For all sufficiently large state counts $N$, there are two-action discounted Markov decision processes and starting policies for which the number $T$ of Mansour–Singh policy changes satisfies
\[
\Pr\{T\ge \exp(a\sqrt N)\}\ge 1-\exp(-b\sqrt N)
\]
for absolute constants $a,b>0$. At each update the algorithm evaluates the current policy, chooses a uniformly random nonempty subset of strictly improvable states, and switches them simultaneously. The lower bound counts that operation once, even when it changes many states. [Frozen question](../../../questions/FRL-600/v1/question.json) · [Manuscript §1](manuscript.md#1-result)

The construction uses two registers. One holds its displayed number while the other prepares the next one. Increasing local offers make a delay line reset quickly and then advance one position per policy change. The register that finishes the write can then supply the next input. Independent fair marks allow the lists to advance at different times. Deleting ticks with no policy change gives the uniform nonempty subset law. [Manuscript §§2–6](manuscript.md#2-representation-and-timing) · [Exercise](exercise.md)

With $d$ bits, the family uses $\Theta(d^2)$ states and has effective horizon $H=(1-\gamma)^{-1}=\Theta(d\,2^d)$. With probability $1-\exp(-\Omega(d))$, it makes at least $cH$ policy changes. The discount approaches one along the family. The manuscript also proves a bound of order $NH\log(2NH)$ for the expected work of the uniform nonempty rule at a given discount. Its extensions give strictly separated action comparisons with polynomial rational encoding, and a lower bound for update rules whose conditional selection probabilities stay within a fixed ratio. [Manuscript §§6–8](manuscript.md#6-counting-changes)

## Evidence and precedent

Lean constructs an ordinary discounted binary family, proves an explicit tail bound on actual policy changes, and rules out every polynomial upper bound on their mean. The checked theorem is `RandomPI.no_polynomial`. Friedmann's dissertation already analyzes the same nonempty selection law in the infinitary payoff-game framework. The direct discounted construction here supplies a square-root exponent and an explicit discount tied to the number of changes. [Verification scope](review/scope.md) · [Literature review](review/literature.md) · [Friedmann, §4.7.3](https://edoc.ub.uni-muenchen.de/13294/1/Friedmann_Oliver.pdf#page=203)

Human technical review is pending. Priority remains unestablished.
