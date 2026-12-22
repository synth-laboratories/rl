# How many eigenoptions suffice to cover every state with termination sets?

FRL-452 · Revision 1 · Open question · Posed 12 Oct 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-452.html)

Successor representations › Spectral option discovery · Finite reversible chain · Terminal-set coverage

An option keyboard combines intrinsic rewards of previously learned behaviors. How large a spectral library is needed so that for every state, some generated option with a nonempty initiation set specifies stopping there?

## Formulation

Consider a known MDP on n ≥ 2 states S with common finite nonempty primitive action set A, discount γ∈(0,1), and a reference policy inducing an irreducible, aperiodic, reversible matrix P. Fix a real eigenbasis of (I−γP)⁻¹ orthonormal for its stationary distribution. Let E contain both signed entries of each nonconstant basis vector. For e∈E fix a deterministic stationary statewise-optimal policy for rₑ(s,s′)=e(s′)−e(s) augmented by zero-reward stopping. Stop wins ties; primitive ties have a fixed order. For nonempty B⊆E, qᵢⱼ(s,a) is the expected γ-discounted rⱼ-return after taking primitive a then following base policy i until stop (or forever if it never stops). For w∈{−1,0,1}ᴮ, let T(B,w) be the states s where max over i∈B and a∈A of ∑ⱼ∈B wⱼqᵢⱼ(s,a)≤0.

$$
k_*=\min\left\{|B|:\varnothing\ne B\subseteq E,\ \bigcup_{w\in\{-1,0,1\}^{B}:\,T(B,w)\ne S}T(B,w)=S\right\}
$$

Characterize the minimum k* and whether finite coverage is possible for every instance. As a worst-case benchmark, how does the largest finite k* grow with n at fixed γ? In the union the weight may differ by target state, but each option uses a fixed weight vector and all policies in B, including those with zero weight. The minimum is infinite if no B works. We count signed entries even if their policies coincide. The supplied normalized reversible basis, common discount, tie order, ternary experimental weights, exclusion of entirely stopping options and optimization over subsets specify a restricted editorial version of the authors’ question. Coverage is membership in the termination set of a generated option with nonempty initiation, regardless of whether a prescribed starting state can reach that set.

## What the evidence establishes

- **Machado et al. · Aug 2017** · [Section 3, Theorem 3.1, p. 3](<https://proceedings.mlr.press/v70/machado17a/machado17a.pdf#page=3>) — In a finite MDP with discount below one, every eigenoption has a nonempty termination set. The theorem establishes nonemptiness for one eigenoption, leaving the minimum library for coverage by combinations undetermined.
- **Machado et al. · Feb 2023** · [Section 9.1, Figure 18 and following discussion, p. 37](<https://jmlr.org/papers/volume24/21-1213/21-1213.pdf#page=37>) — In a 100-state open room, ten basis eigenoptions terminating collectively in 16 states produced combinations whose termination sets covered 96 states using binary weights. Opposite directions from the same eigenvector cancel when combined with equal weight and do not count as a useful additional option.
- **Alegre et al. · 13 Nov 2025** · [Theorem 4.3, p. 6](<https://arxiv.org/pdf/2505.00787v2#page=6>) — With exact base-policy optimization and meta-policy training as assumed in its proof, a behavior basis at most as large as a convex coverage set attains optimal control for linear reward tasks. Its freely chosen base policies and state-dependent weights do not give terminal-set coverage for fixed eigenoptions.
- **Chandrasekar & Machado · 27 Nov 2026** · [Appendices F–G, p. 29](<https://arxiv.org/pdf/2602.07730v3#page=29>) — A Laplacian keyboard compares continuously parameterized policies with a signed spectral basis combined by generalized policy improvement. Its options use state rewards, a learned meta-policy and a fixed duration. State-dependent termination is left for future work.

Unrestricted real weights, freely rotating a repeated eigenspace, arbitrary handcrafted goal options, relearning for each combined reward, or requiring reachability from a fixed start change the target.

## Source

Marlos C. Machado, André Barreto, Doina Precup, Michael Bowling · [Temporal Abstraction in Reinforcement Learning with the Successor Representation](<https://jmlr.org/papers/volume24/21-1213/21-1213.pdf#page=40>) · JMLR 24(80), 2023 · Section 9.3, A Big Picture View of Combining Eigenoptions with the Option Keyboard, second paragraph, p. 40.

[Original formulation · 2021 preprint, p. 34](<https://arxiv.org/pdf/2110.05740v1#page=34>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-452) · [All questions](../../../README.md)
