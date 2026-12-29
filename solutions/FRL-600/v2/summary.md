# Can random improvements escape a long counter?

No. The [first submission](https://github.com/synth-laboratories/rl/blob/f256a42fb9a6ce8863897cd3c9f30d2014ecd3f2/solutions/FRL-600/v1/manuscript.md) supplies a formal negative answer for uniform nonempty subsets of improving switches in a binary discounted Markov decision process. Its logarithmic running-time lower bound has order $\sqrt N$ in the number of states. This revision asks how close that logarithm can get to $N$.

## Proposed strengthening

At each policy with $b>0$ improving states, choose a size $1\le k\le b$ using the full history and fresh randomness. Conditional on that information, draw a uniform $k$-subset of the improving states. Switch them together. Let $T$ count actual policy changes.

For every sufficiently large $N$ the paper proposes a single rational $N$-state instance and starting policy such that **each** such rule satisfies
\[
  \Pr\{T\ge \exp(D_N)\}\ge 1-\exp(-D_N),
  \qquad D_N=N/(\log N)^C
\]
for an absolute constant $C$. This covers a single random improving switch, a uniform nonempty subset, and all improving switches at once. Each rule has its own probability law. Removing the empty trials in Mansour and Singh gives the uniform nonempty rule.

| Extension | Scope of the paper argument |
| --- | --- |
| Starting policy | A modified construction works for all but an $\exp(-D_N)$ fraction of centers and throughout a Hamming ball of radius $\lfloor D_N\rfloor$ around each good center. |
| Unequal single-switch probabilities | Each improving state's probability may vary within a prescribed polylogarithmic factor of $1/b$. The exponent constant may depend on that factor. |
| Linear programming | The discounted occupation polytope has the face lattice of a cube. The improving neighbors correspond to improving single switches. A comparison with the Random-Facet upper bound gives a separation on the same realizable instances. |

The discount varies with $N$, and transition rows may be dense. The bounds concern counts of policy changes or pivots. The exact exponential base, fixed discounts and unrestricted choices of which subset to switch are outside the claim.

## Why random moves can still be slow

A pair of registers count by alternately writing the next word. Each word has $d$ information bits. There must be at least one actual change in each of $2^d-2$ successive writes. The challenge is to make a write reliable enough to survive that many repetitions using only $d$ times a polynomial in $\log d$ states.

Three arguments do much of the work. A walk with two possible biases at each site turns many individual decisions into one protected comparison, even with feedback. A collection of repeated group sums tolerates concentrated faults and allows the value of a word to be read exactly. To change the word, a separate circuit looks up the column affected by one bit flip. A bound on the maximum along a path controls a single exceptional set throughout the write. The time estimates allow the watched positions to depend on earlier switches.

## Evidence

Lean checks finite arguments in these steps. The full reliable counter, its resources, and the inference that the constructed process achieves the stated probability are paper arguments. The separate [earlier Lean proof](https://github.com/synth-laboratories/rl/blob/f256a42fb9a6ce8863897cd3c9f30d2014ecd3f2/solutions/FRL-600/v1/lean/Solution.lean) remains the formal answer for the original polynomial-time question. The [scope review](review/scope.md) lists the dependencies, and the [literature review](review/literature.md) explains the source correction and earlier lower bounds. Human technical review and historical priority remain open.
