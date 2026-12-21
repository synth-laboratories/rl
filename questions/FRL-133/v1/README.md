# Can a player in the Big Match beat the log-log memory bound?

FRL-133 · Revision 1 · Open question · Posed 26 Apr 2016 · [FrontierRL](https://frontierrltheory.com/questions/frl-133.html)

Planning › Strategy memory · Big Match · Private memory bits

The Big Match asks a player when to stop and lock in a payoff. How little private memory is enough to keep the expected long-run lower average near the game value?

## Formulation

Both players choose L or R simultaneously at each live stage. The maximizer earns 1 when they match and 0 otherwise. The maximizer’s L continues play and its R repeats that round’s payoff forever. Its strategy uses a private randomized transducer with numbered memory states and time-independent action and update maps. It reads both realized actions after each live round. Space through T is the base-two log of the greatest memory index visited by then, stopping at absorption. For every positive ε, seek a single strategy σ securing the displayed payoff against every opponent τ. For each positive δ, seek a bound bδ(T)=o(log log T) and a cutoff such that, against every τ, space stays within bδ(T) at every T beyond the cutoff on one event of probability at least 1−δ.

$$
\inf_{\tau}\mathbb E_{\sigma,\tau}\!\left[\liminf_{T\to\infty}\frac1T\sum_{t=1}^T r_t\right]\ge\tfrac12-\varepsilon
$$

Little-o of log log T specifies the authors’ smaller-space question as an editorial benchmark. The expected lower limiting average evaluates each play before averaging. The joint memory guarantee follows the authors’ convention in the remark after Theorem 1, with the same cutoff and budget for every opponent.

## What the evidence establishes

- **Hansen et al. · 26 Apr 2016** · [Theorem 18 and Corollary 19, p. 21](<https://arxiv.org/pdf/1604.07634v1#page=21>) — A private randomized strategy uses O(log log T) bits with high probability and guarantees a near-optimal expected lower limiting average.
- **Hansen et al. · 26 Apr 2016** · [Theorem 2, p. 6](<https://arxiv.org/pdf/1604.07634v1#page=6>) — An arbitrary unbounded nondecreasing bit budget suffices up to a constant factor with high probability for the expected upper limiting average.
- **Hansen et al. · 26 Apr 2016** · [Theorem 20, p. 23](<https://arxiv.org/pdf/1604.07634v1#page=23>) — For space log f(T) with failure probability δ, the expected upper limiting average is at most δ+2η against some opponent if f(T) ≤ ¼ log base 1/η of T and the first f(T) states have patience at most T raised to 1/(2 f(T)), eventually.
- **Hansen et al. · Feb 2023** · [Theorem 1, p. 5](<https://pure.au.dk/ws/portalfiles/portal/421718402/The_Big_Match_with_a_Clock_and_a_Bit_of_Memory.pdf#page=5>) — One bit of private memory suffices for the expected lower limiting average if the player can read the exact stage number.

Actions are public and memory states are private. The stage number is absent from the transducer’s inputs.

## Source

Kristoffer Arnsfelt Hansen, Rasmus Ibsen-Jensen, Michal Koucký · [The Big Match in Small Space](<https://arxiv.org/pdf/1604.07634v1#page=7>) · arXiv 1604.07634v1 · Section 1.2, The bottle-neck in the lim inf case, p. 7.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-133) · [All questions](../../../README.md)
