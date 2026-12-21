# Can an efficient learner gather evidence for a near-optimal policy at the best rate?

FRL-200 · Revision 1 · Open question · Posed May 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-200.html)

Exploration › Posterior policy identification · Tabular episodic MDP · Trajectory information rate

Several policies can be close enough to optimal in the same environment. A learner can gather evidence for the one that is easiest to verify from its own trajectories.

## Formulation

In a tabular horizon-H MDP M with S states and A actions, episodes reset to a fixed start. The learner observes the next state and an independent unit-variance Gaussian reward with unknown mean in (0,1). Transitions are unknown and stage dependent. For a fixed positive ε, an acceptable answer is a possibly randomized Markov policy within ε of optimal from the start. For each answer π, allow alternatives that put positive probability on every transition possible in M and render π more than ε suboptimal. For a visit vector w, define F_M,ε(w) as the largest over acceptable answers of the infimum, over their alternatives, of the w-weighted sum of local KL divergences. Let Ω_M be the feasible set of one-episode visit vectors in M. Write N_t for the visit counts in the first t episodes.

$$
F_{M,\varepsilon}(N_t/t)\longrightarrow\sup_{w\in\Omega_M}F_{M,\varepsilon}(w)\quad\text{almost surely}
$$

Can a sampling rule using only past trajectories attain the best information rate for every such M with a finite, positive optimal rate? The limit expresses the information objective used to assess the proposed sampling rule after (L.1). Polynomial expected work per episode in S, A, H, t and 1/ε is an editorial reading of efficiency. The question concerns action selection and excludes the stopping test.

## What the evidence establishes

- **Kone & Jamieson · 30 Aug 2026** · [Theorems 3–4 and Lemma 5, with Appendix L p. 68, p. 7](<https://raw.githubusercontent.com/mlresearch/v300/main/assets/kone26a/kone26a.pdf#page=7>) — For exact identification with a unique optimum, PIPS uses challengers from the posterior and online policy updates to attain the optimal posterior rate. Appendix L leaves the positive-tolerance sampling rule open.
- **Al-Marjani et al. · 31 Oct 2023** · [Theorem 1 and Appendix A, p. 13, p. 4](<https://arxiv.org/pdf/2311.05638v1#page=4>) — The positive-tolerance lower bound applies to deterministic answer policies. Its change of measure keeps the transitions fixed and varies Gaussian reward means.
- **Poiani et al. · 10 Mar 2026** · [Theorem 3 and §5.2, pp. 7–8, p. 7](<https://arxiv.org/pdf/2505.22473v2#page=7>) — A sticky sequence of candidate answers gives asymptotically optimal identification when a suitable convergent sequence is available in a bandit experiment. The experiment weights are freely chosen in the simplex.

The target concerns computationally efficient exploration with online trajectory access. It leaves the cost of choosing when to stop and returning a certificate as a separate problem.

## Source

Cyrille Kone, Kevin Jamieson · [Optimal Posterior Sampling for Policy Identification in Tabular Markov Decision Processes](<https://raw.githubusercontent.com/mlresearch/v300/main/assets/kone26a/kone26a.pdf#page=68>) · AISTATS 2026 · Appendix L, text after (L.1), with Theorems 47–48 on p. 67, p. 68.

[Matching May 2026 preprint, p. 68](<https://arxiv.org/pdf/2605.03921v1#page=68>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-200) · [All questions](../../../README.md)
