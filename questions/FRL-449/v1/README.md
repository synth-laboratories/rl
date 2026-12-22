# Is the state cost of planning through binary decisions optimal?

FRL-449 · Revision 1 · Open question · Posed 26 Dec 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-449.html)

Planning › Extreme state aggregation · History-dependent control · Surrogate state count

Replacing a large action choice by a sequence of binary choices enables much smaller finite models of history-dependent environments. The worst-case number of states needed for this reduction has an upper bound but no matching lower bound in the paper.

## Formulation

Consider arbitrary history-dependent environments μ with countable percepts (including any reward information used by the policy), bounded rewards in [0,1] and A=2ᵈ actions, d≥1. Fix a bijection from actions to d-bit strings. Before the final bit the wrapper repeats the last observation and emits zero reward. The final bit executes the decoded original action. The discounts are γ∈[0.99,1) and γ^(1/d) per bit. A deterministic abstraction ψ maps every finite binary interaction history, including partial decisions, to a finite state set. Independently for each nonempty cell and bit, choose any probability mass function over histories in the cell and average next abstract-state laws and rewards to form a surrogate MDP. Require that every optimal stationary policy of every surrogate, lifted by sequentially reading d bits as one original action, be ε/(1−γ)-optimal at every original history, with ε in (0,1/2).

$$
\sup_\mu\min_{\psi\ \mathrm{admissible}} |\operatorname{im}\psi|= \Theta\!\left(\frac{d^3}{\epsilon(1-\gamma)^2}\right)
$$

Is the upper bound in Theorem 11 worst-case sharp? The minimum is over all deterministic abstractions with the stated guarantee and the supremum is over the original environments. Requiring joint-order constants universal across d, ε and γ is an editorial specification of the authors’ matching-lower-bound question. The power-of-two action count and parameter ranges specialize the theorem’s simplified bound. Abstractions may depend on the environment; no learning or computation cost is imposed.

## What the evidence establishes

- **Hutter · 22 Feb 2016** · [Theorem 11, p. 19](<https://www.hutter1.net/publ/exsaggx.pdf#page=19>) — The original extreme state aggregation theorem bounds the number of states of a near-optimal surrogate uniformly over environments, with exponential dependence on the number of actions.
- **Majeed & Hutter · 18 Dec 2020** · [Theorem 5.3, p. 15](<https://arxiv.org/pdf/2012.10200v1#page=15>) — Binarized action selection improves the action dependence to a fixed power of its logarithm, at the expense of higher powers of the effective horizon and inverse (unnormalized) error tolerance.
- **Majeed & Hutter · 26 Dec 2021** · [Theorem 10, p. 12](<https://arxiv.org/pdf/2112.13386v1#page=12>) — The finer value-action-distribution-preserving abstraction yields a stronger upper bound even without action binarization.
- **Majeed & Hutter · 26 Dec 2021** · [Theorem 11, Equation (43), p. 13](<https://arxiv.org/pdf/2112.13386v1#page=13>) — Binary sequentialization with the refined abstraction gives at most 17d³/[ε(1−γ)²] states for γ≥0.99, uniformly over the original environments.

The guarantee holds for arbitrary surrogate averaging distributions and every optimal stationary surrogate policy at every original history; allowing a history-dependent bit encoding or requiring only a near-optimal policy from a designated initial history changes this problem.

## Source

Sultan J. Majeed, Marcus Hutter · [Reducing Planning Complexity of General Reinforcement Learning with Non-Markovian Abstractions](<https://arxiv.org/pdf/2112.13386v1#page=14>) · arXiv 2112.13386v1 · Section 4, final paragraph referring to Theorem 11, p. 14.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-449) · [All questions](../../../README.md)
