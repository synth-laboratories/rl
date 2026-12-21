# Can an algorithm recognize a high limit-superior average reward?

FRL-126 · Revision 1 · Open question · Posed 6 Apr 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-126.html)

Partial observability › Planning decidability · Infinite-horizon POMDPs · Value semidecision

In a partially observed process, a controller with unlimited memory can outperform every finite controller on limit-superior average reward. Can an algorithm recognize models where the best achievable value clears a promised threshold?

## Formulation

The input is a finite POMDP with a rational joint distribution of the next state and signal given the current state and action, a rational reward r(s,a) in [0,1], a rational initial belief b, and rational x ∈ [0,1] and positive ε. A policy chooses actions deterministically from the entire action and signal history, with no memory bound. The policy sees the signals and receives no separate state or reward observation. Write v⁺(b) for the supremum over policy values, where each policy value is the expected limit superior of its running average of actual rewards. The input promises that v⁺(b) exceeds x + ε or falls below x − ε.

$$
v^+(b)=\sup_\pi\mathbb E_b^\pi\!\left[\limsup_{n\to\infty}\frac{1}{n}\sum_{m=1}^n r(S_m,A_m)\right],\qquad v^+(b)>x+\varepsilon\ \text{vs.}\ v^+(b)<x-\varepsilon.
$$

Is there an algorithm that halts and accepts every promised high instance and never accepts a promised low instance? It may run indefinitely on a low instance. Inputs outside the promise are unrestricted.

## What the evidence establishes

- **Chatterjee et al. · 6 Apr 2021** · [Theorem 2.9 on PDF p. 4 and Corollary 3.2 on PDF p. 5, p. 5](<https://raw.githubusercontent.com/saona-raimundo/saona-raimundo.github.io/7310ef5cabdf7324d9d3d6c418916c77d6562763/publications/chatterjee2021FiniteMemoryStrategiesPOMDPs.pdf#page=5>) — For the limit inferior of running averages, finite-memory policies can approach the optimal value arbitrarily closely. The corresponding promised problem is recursively enumerable and undecidable.
- **Chatterjee et al. · 6 Apr 2021** · [Proposition 3.4, printed p. 103, p. 5](<https://raw.githubusercontent.com/saona-raimundo/saona-raimundo.github.io/7310ef5cabdf7324d9d3d6c418916c77d6562763/publications/chatterjee2021FiniteMemoryStrategiesPOMDPs.pdf#page=5>) — There are POMDPs where every finite-memory policy stays a fixed distance below the optimal limit-superior average reward.
- **Venel & Ziliotto · 19 Apr 2020** · [Proposition 4 and Theorem 2 on PDF p. 7, Corollary 1 on PDF p. 8, p. 8](<https://arxiv.org/pdf/2004.08844v1#page=8>) — The limit-superior value agrees with the ordinary asymptotic value for belief-conditional rewards and under the authors’ known-payoffs condition. The agreement can fail for hidden actual rewards.

Taking the limit superior of single-stage rewards would replace the running-average objective. The finite rational encoding is the computational input convention.

## Source

Krishnendu Chatterjee, Raimundo Saona, Bruno Ziliotto · [Finite-Memory Strategies in POMDPs with Long-Run Average Objectives](<https://raw.githubusercontent.com/saona-raimundo/saona-raimundo.github.io/7310ef5cabdf7324d9d3d6c418916c77d6562763/publications/chatterjee2021FiniteMemoryStrategiesPOMDPs.pdf#page=5>) · Mathematics of Operations Research 47(1), online 2021 · §3.2 after Proposition 3.4, with the promise from Definition 3.1, printed p. 103, p. 5.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-126) · [All questions](../../../README.md)
