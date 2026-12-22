# Can shared policy evaluation save two powers of the horizon?

FRL-382 · Revision 1 · Conjecture · Posed 29 Mar 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-382.html)

Learning theory › Policy evaluation · Adaptive episodic collection · Episode complexity

Target policies that visit similar state-action pairs can share data. A stagewise method for estimating their importance weights currently pays an additional horizon cost.

## Formulation

Take a finite tabular H-stage MDP with unknown stage-dependent transitions and unknown deterministic rewards in [0,1]. Given K known Markov target policies, the learner may collect full episodes from the common initial law. Let dₕᵏ(s,a) be the occupancy under policy k at stage h. Let μₕ* minimize maxₖ Σₛ,ₐ (dₕᵏ(s,a))²/μₕ(s,a) over the convex hull of the K target occupancies at stage h. Write C for the sum over h of these minimum values, with 0/0 set to zero and positive numerator over zero set to infinity. Sampling mixtures may vary by stage, with all data collection charged in episodes. For each k, Vₖ is the expected sum of H rewards under policy k.

$$
\Pr\!\left(\max_{k\le K}|\widehat V_k-V_k|\le\varepsilon\right)\ge1-\delta,\quad n_{\rm lead}=\widetilde O(H^2 C/\varepsilon^2)
$$

For any such MDP and target policies, ε in (0,1] and δ in (0,1), can an algorithm, for example by jointly estimating the importance weights, attain the displayed leading episode bound? In addition allow a coarse visitation-estimation cost of order 1/ε multiplied by a fixed polynomial in H, S and A, up to logarithms of H, S, A, K, 1/ε and 1/δ, as in the source’s separate preparation phase. The proposed improvement is in the coefficient of 1/ε², uniformly up to these logarithms. The accuracy range and explicit treatment of the lower-order term are editorial conventions.

## What the evidence establishes

- **Chen et al. · Jul 2025** · [Theorem 4.9, Equation (10), p. 7](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/chen25aw/chen25aw.pdf#page=7>) — CAESAR gives simultaneous high-confidence evaluation with a reported leading episode bound H⁴ C/ε² up to logarithms and a separately charged coarse visitation-estimation phase.
- **Chen et al. · Jul 2025** · [Appendix A.8, Lemma A.5, p. 17](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/chen25aw/chen25aw.pdf#page=17>) — The final reward estimator already has the H² prefactor, conditional on sufficiently accurate importance weights. The density-estimation phase carries the larger prefactor.
- **Dann et al. · Apr 2023** · [Theorem 11, p. 8](<https://proceedings.mlr.press/v206/dann23a/dann23a.pdf#page=8>) — A trajectory-stitching method gives an overlap-dependent high-confidence guarantee without a simulator, using inverse reachable-state occupancies in its measure of overlap and an added preparation cost.
- **Yin et al. · Apr 2021** · [Lemma 3.4 and Theorem 3.5, p. 5](<https://proceedings.mlr.press/v130/yin21a/yin21a.pdf#page=5>) — A tabular plug-in estimator achieves a leading H²/(dₘε²) episode bound for a fixed target under minimum logging occupancy dₘ, with lower-order terms. The uniform bound for all deterministic policies has an additional policy-class cost. This does not provide the stagewise optimized overlap rate.

Access to independent samples at arbitrary state-action pairs or supplied exact target occupancies defines a different evaluation problem.

## Source

Yilei Chen, Aldo Pacchiano, Ioannis Ch. Paschalidis · [Multiple-policy Evaluation via Density Estimation](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/chen25aw/chen25aw.pdf#page=8>) · ICML 2025 · Section 6, first open question, with Equation (4) on p. 5 and Theorem 4.9 on p. 7, p. 8.

[Original formulation · March 2024 preprint, p. 10](<https://arxiv.org/pdf/2404.00195v1#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-382) · [All questions](../../../README.md)
