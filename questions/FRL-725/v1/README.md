# Can model-free online estimation minimize the flipped Bellman divergence, and does the Optimistic DEC admit a matching minimax lower bound?

FRL-725 · Revision 1 · Open question · Adapted from the formulation of 25 Nov 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-725.html)

Learning theory › Model-free Decision-Estimation Coefficient · Value-based episodic RL under asymmetric Bellman divergences · Flipped online estimation error and minimax lower bound

The Optimistic Decision-Estimation Coefficient yields frequentist model-free RL upper bounds via optimistic estimation, whereas the vanilla DEC fails exponentially under the un-flipped Bellman divergence. Whether frequentist online estimation can minimize the flipped Bellman divergence—and whether the Optimistic DEC admits a matching minimax lower bound—remains open.

## Formulation

In model-free episodic RL with a realizable optimal value-function class Q = {Q^{M,*} : M in M} and bilinear Bellman discrepancy ℓ_h^{est}(Q; z_h), define the asymmetric bilinear divergence D_bi^π(Q ‖ M) = ∑_{h=1}^H (E_{M,π}[ℓ_h^{est}(Q; z_h)])^2 and its flipped counterpart D̃_bi^π(M ‖ Q) = D_bi^π(Q ‖ M). Let o-dec_γ^{bi}(M) denote the model-free Optimistic DEC and let Est̃_{D_bi}(T) denote cumulative online estimation error under the flipped divergence where trajectories are evaluated under estimated models M_t ~ μ_t rather than the true MDP M*.

$$
\widetilde{\mathrm{Est}}_{\mathrm{bi}}(T)\le \widetilde{O}(\mathrm{poly}(H)\log|\mathcal{Q}|),\qquad \inf_{\mathrm{Alg}}\sup_{M}\mathbb{E}_M[\mathrm{Reg}(T)]\gtrsim \sup_{\gamma>0}\bigl\{T\,\mathrm{odec}_{\gamma}^{\mathrm{bi}}(\mathcal{M})-\gamma c\bigr\}.
$$

Can a frequentist model-free online estimation algorithm achieve poly(H) log |Q| cumulative error under the flipped Bellman divergence D̃_bi (enabling vanilla randomized E2D without optimistic likelihoods)? Conversely, does o-dec_γ^{bi}(M) admit a universal matching minimax lower bound for value-function classes—and extend to unified non-reward goals such as PAC, reward-free, and preference-based RL?

## What the evidence establishes

- **Foster et al. · 19 Jan 2023** · [Section 1.3, p. 5, and Theorems 2.1–2.2, p. 5](<https://arxiv.org/pdf/2301.08215v1#page=5>) — Establishes matching upper and lower minimax bounds for the model-based Constrained DEC under Hellinger distance, setting the benchmark missing in model-free value-based RL.
- **Foster et al. · 11 Jul 2023** · [Section 1, pp. 4–8, and Section 7, p. 6](<https://arxiv.org/pdf/2112.13487v3#page=6>) — Introduces the DEC framework and obtains non-constructive Bayesian model-free regret bounds via minimax duality under the flipped divergence, leaving frequentist model-free estimation open.
- **Foster et al. · 12 Aug 2023** · [Theorem 2.1, p. 6, Propositions 3.1–3.4, pp. 13–15, and Section 3.1, p. 14, p. 14](<https://arxiv.org/pdf/2211.14250v2#page=14>) — Proves frequentist Optimistic E2D upper bounds for bilinear and Bellman-Eluder classes, proves exponential failure of vanilla DEC under D_bi, and leaves flipped-divergence estimation and Optimistic DEC lower bounds open.
- **Chen et al. · 22 Dec 2024** · [Section 7, p. 26, p. 26](<https://arxiv.org/pdf/2209.11745v4#page=26>) — Unifies model-based PAC, reward-free, and preference-based RL via Generalized DEC, explicitly noting that extending this unification to model-free value-based algorithms remains open.

Model-based Hellinger-distance DEC lower bounds, non-constructive Bayesian minimax-duality proofs, or upper bounds without matching minimax lower bounds in terms of the model-free Optimistic DEC do not settle the question.

## Source

Dylan J. Foster, Noah Golowich, Jian Qian, Alexander Rakhlin, Ayush Sekhari · [Model-Free Reinforcement Learning with the Decision-Estimation Coefficient](<https://arxiv.org/pdf/2211.14250v2#page=14>) · arXiv 2211.14250v2 · Propositions 3.1–3.3, pp. 13–14, and Section 3.1, p. 14.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-725) · [All questions](../../../README.md)
