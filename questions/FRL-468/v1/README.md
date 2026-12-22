# Can KL-UCB-Switch violate the usual finite-time UCB regret bound?

FRL-468 · Revision 1 · Conjecture · Posed Dec 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-468.html)

Exploration › Bandit regret · Bounded rewards · Expected regret

KL-UCB-Switch is both asymptotically optimal and minimax optimal. Qin, Jun and Zhang conjecture that it can nevertheless perform arbitrarily worse than the usual UCB regret guarantee on some families of easy instances.

## Formulation

Take K≥2 arms with independent IID reward streams of unknown laws νₐ on [0,1], known integer horizon T≥K, μ*=maxₐ Eνₐ and at least one positive gap Δₐ=μ*−Eνₐ. Pull every arm once in label order. Thereafter maximize an index, breaking ties by smallest label. For n observations with empirical law Q and mean m, put h=max(0,log(T/(Kn)))/n. If n≤⌊(T/K)^(1/5)⌋, use sup{x∈[0,1] : K_inf(Q,x)≤h}, where K_inf(Q,x)=inf{KL(Q∥P) : P a law on [0,1] with mean strictly above x}, with inf ∅=+∞. Otherwise use the MOSS index m+√(h/2). Write R_T for expected cumulative pseudo-regret ΣₐΔₐ E Nₐ(T). Both K and the reward laws may vary with T.

$$
\sup_{K\ge2, T\ge K,\nu:\exists a:\Delta_a>0}\frac{R_T(\nu)}{\sum_{a:\Delta_a>0}(\log T)/\Delta_a}=\infty
$$

Is the displayed supremum infinite? Table 1 conjectures failure of the uniform sub-UCB bound defined on p. 4. A single constant would have to work for all arm counts, gaps and horizons. The editorial specification selects the fixed-horizon policy of Garivier et al., its recommended switch threshold and a deterministic tie rule.

## What the evidence establishes

- **Garivier et al. · Jun 2022** · [Theorem 1, p. 9](<https://jmlr.org/papers/volume23/20-717/20-717.pdf#page=9>) — The fixed-horizon algorithm has regret at most K−1+23√(KT), uniformly over bounded reward laws.
- **Garivier et al. · Jun 2022** · [Theorem 2, p. 9](<https://jmlr.org/papers/volume23/20-717/20-717.pdf#page=9>) — For fixed instances with interior optimal mean, the expected pulls of a suboptimal arm are bounded above by (log T−log log T)/K_inf(νₐ,μ*)+O(1) for sufficiently large T depending on the instance.
- **Lattimore · Jul 2018** · [Section 3, The failure of MOSS, p. 8](<https://jmlr.org/papers/volume19/17-513/17-513.pdf#page=8>) — For a Gaussian MOSS example with T=K³, the regret is reported to be of order at least K² while the sub-UCB benchmark is of order K log K. The switch policy has a different index at small counts.
- **Qin et al. · Dec 2023** · [Theorems 2–3, p. 7](<https://proceedings.neurips.cc/paper_files/paper/2023/file/bdebb4549d5a79501bc151411abdb6d7-Paper-Conference.pdf#page=7>) — The randomized KL-Maillard sampler has a uniform regret bound of order Σ_{a suboptimal}(log T)/Δₐ up to a universal factor, and its worst-case regret is O(√(KT log K)).

The conjecture concerns the specified KL-UCB-Switch policy and its uniform finite-time regret, with a separate question for the anytime version.

## Source

Hao Qin, Kwang-Sung Jun, Chicheng Zhang · [Kullback-Leibler Maillard Sampling for Multi-armed Bandits with Bounded Rewards](<https://proceedings.neurips.cc/paper_files/paper/2023/file/bdebb4549d5a79501bc151411abdb6d7-Paper-Conference.pdf#page=3>) · NeurIPS 2023 · Table 1 (double-star conjecture), p. 4 under Sub-UCB, and Section 3 on p. 5, p. 3.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-468) · [All questions](../../../README.md)
