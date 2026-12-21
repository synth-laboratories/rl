# Can an agent learn its own features and keep square-root regret?

FRL-111 · Revision 1 · Open question · Posed 11 Nov 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-111.html)

Representation learning › Online representation learning · Adversarial low-rank MDP · Expected regret

When a learner observes losses only along its own trajectories, can it learn a useful low-rank representation during play and still keep regret proportional to the square root of episodes, up to logarithmic factors?

## Formulation

Run T ordinary H-step episodes from a fixed start in a layered MDP with countably many states and A actions. Its fixed unknown kernels factor as P_h(x′|x,a)=φ*_h(x,a)ᵀμ*_{h+1}(x′) in d dimensions, with ‖∑_{x′} f(x′)μ*_{h+1}(x′)‖₂ ≤ √d for every f into [0,1]. A finite candidate class Φ contains φ* and consists of feature maps of norm at most one. An oblivious adversary fixes stage losses ℓᵗ_h(x,a)=φ*_h(x,a)ᵀgᵗ_h in [0,1] with coefficient norms at most one. The learner sees visited states and losses of played actions. It has feature-class access with the least-squares oracles used by Algorithm 3 and VoX and the VoX representation oracle in Eq. (6). Write J_t(π) for expected total loss in episode t under policy π and the true kernels.

$$
\mathbb E\!\left[\sum_{t=1}^T J_t(\pi_t)\right]-\min_{\pi\;\mathrm{Markov}}\sum_{t=1}^T J_t(\pi)\ \le\ \widetilde O\!\left(\operatorname{poly}(A,d,H,\log|\Phi|)\sqrt T\right)
$$

Ask for this expected regret uniformly over the stated MDPs and oblivious loss sequences, with time outside the oracles and the number of oracle calls polynomial in T, A, d, H and log |Φ|. This specializes the paper's question to its oblivious-adversary oracle model. Every episode counts, including any preliminary exploration.

## What the evidence establishes

- **Liu et al. · Dec 2024** · [Theorem 4.1, p. 9](<https://proceedings.neurips.cc/paper_files/paper/2024/file/f2ae937c93d45def2b0eb246831c8685-Paper-Conference.pdf#page=9>) — Algorithm 3 gives an oracle-efficient T⁴⁄⁵ regret bound under the same feedback and unknown feature assumptions.
- **Liu et al. · Jul 2025** · [Section 4, low-rank MDP example, p. 10](<https://raw.githubusercontent.com/mlresearch/v291/main/assets/liu25a/liu25a.pdf#page=10>) — Model aggregation gives square-root regret with bandit feedback under adversarial linear losses. Its input and logarithmic complexity include a class of full transition models, in addition to the policy class.
- **Liu et al. · 22 Oct 2026** · [Theorem 2.1, p. 3](<https://arxiv.org/pdf/2610.30801v1#page=3>) — A polynomial-time algorithm attains square-root regret even with only total loss per episode when the common feature map for transitions and losses is supplied to the learner.
- **Mhammedi et al. · 29 Feb 2024** · [Theorem 3.2 and Equation 6, p. 12](<https://arxiv.org/pdf/2307.03997v2#page=12>) — VoX constructs policy covers in the unknown-feature model using a regression-based representation oracle. The guarantee counts reward-free exploration episodes.

Giving the learner the true feature map or a class of full transition models changes the information available to it.

## Source

Haolin Liu, Zakaria Mhammedi, Chen-Yu Wei, Julian Zimmert · [Beating Adversarial Low-Rank MDPs with Unknown Transition and Bandit Feedback](<https://proceedings.neurips.cc/paper_files/paper/2024/file/f2ae937c93d45def2b0eb246831c8685-Paper-Conference.pdf#page=10>) · NeurIPS 2024 · Section 5, Conclusion, p. 10.

[Original formulation · November 2024 preprint, p. 10](<https://arxiv.org/pdf/2411.06739v1#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-111) · [All questions](../../../README.md)
