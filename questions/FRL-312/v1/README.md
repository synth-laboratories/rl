# Can a one-pass bandit keep just one past arm and attain optimal expected regret?

FRL-312 · Revision 1 · Open question · Posed 3 Jun 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-312.html)

Exploration › Streaming bandits · Irreversible action access · Expected regret

A learner encounters uncertain actions one at a time and must discard almost all of them irrevocably. Optimal regret in expectation is known if its number of retained arms grows very slowly with the number of available actions.

## Formulation

There are K≥2 stochastic arms in a stream presented in an arbitrary fixed order. Each arm has an unknown reward law with independent fresh draws. Adopt the bounded reward convention [0,1] used in the paper’s concentration analysis. The learner knows K and a pull budget T≥K. It can pull the currently arriving arm or a retained past arm, advance the stream and replace the retained arm. It stores at most one past arm in addition to the transient arrival. Once discarded, an arm can never be pulled again. At each of T pulls, the learner chooses an accessible arm Aₜ and sees its reward. Let μᵢ be the mean of arm i and μ* the highest mean over all K arms. The desired guarantee is uniform over all these reward laws and arrival orders.

$$
\mathbb E\!\left[\sum_{t=1}^{T}(\mu^*-\mu_{A_t})\right]\le C K^{1/3}T^{2/3}
$$

Does an algorithm with this memory budget achieve the minimax expected regret scale with a universal constant C independent of K and T? Wang also asks the less restrictive question of whether some fixed constant number of retained arms suffices.

## What the evidence establishes

- **Wang · Jul 2023** · [Theorem 1, p. 3](<https://proceedings.mlr.press/v202/wang23a/wang23a.pdf#page=3>) — For arm storage at most K/20, every learner incurs expected regret of order at least K to the one-third times T to the two-thirds on some instance, even with random arrivals.
- **Wang · Jul 2023** · [Theorem 2, p. 4](<https://proceedings.mlr.press/v202/wang23a/wang23a.pdf#page=4>) — A one-past-arm algorithm tuned to a fixed constant failure probability attains this regret scale with the corresponding high probability. This permits rare failures with large regret.
- **Wang · Jul 2023** · [Theorem 3, p. 8](<https://proceedings.mlr.press/v202/wang23a/wang23a.pdf#page=8>) — When T exceeds K, the sharp expected regret bound is attained with ⌈log* K⌉+1 retained arms, where log* counts repeated logarithms until the argument is at most one.
- **He et al. · 6 Jul 2024** · [Theorem 14 and Section 2.1.2, p. 19](<https://arxiv.org/pdf/2405.19752v2#page=19>) — For K≥3, with two slots including the active arrival and T≥(K+1)² large enough for one pass under the paper’s pass restriction, the expected regret bound retains a factor of (log K) to the one-third.
- **Wang · Jul 2023** · [Appendix C, Proposition C.2, p. 15](<https://proceedings.mlr.press/v202/wang23a/wang23a.pdf#page=15>) — With one retained arm and T exceeding K, the original paper gives expected regret O(K^(1/3)T^(2/3) log K). This is a direct upper bound at the memory limit in the question.

When an arm can be sampled again after being dropped, the storage and access model changes.

## Source

Chen Wang · [Tight Regret Bounds for Single-pass Streaming Multi-armed Bandits](<https://proceedings.mlr.press/v202/wang23a/wang23a.pdf#page=9>) · ICML 2023 · Section 6, first open question, and Section 4.2, PDF page 8, p. 9.

[Original formulation · June 2023 preprint, PDF page 22](<https://arxiv.org/pdf/2306.02208v1#page=22>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-312) · [All questions](../../../README.md)
