# Can short observation tests make hidden-state learning quasipolynomial?

FRL-152 · Revision 1 · Open question · Posed 19 Apr 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-152.html)

Partial observability › Efficient POMDP learning · Short observation tests · Total learning time

A short sequence of actions and observations can distinguish hidden states that a single observation cannot. These tests give a polynomial episode bound, with a separate question about the computation needed to learn a policy.

## Formulation

Consider an episodic POMDP with S latent states, O observations, A actions and horizon H. The initial law and stage-dependent transition and emission tables are unknown. Each episode resets independently. Rewards are given functions of the current observation in [0,1]. The learner observes before acting and has no access to the latent state. Fix constants m ≥ 2 and positive α with H ≥ m. At each stage with at least m observations left, form a matrix with one column per current state and one row per pair of an action string of length m−1 and an observation string of length m. Its entries are observation-string probabilities under the prescribed open-loop actions. Require the smallest column singular value of the full stack to be at least α. Compare with the best policy using the full observed history.

$$
V^*-V^{\hat\pi}\le\epsilon,\qquad T\le\exp\!\bigl((\log(2+SAOH/\epsilon))^{O(1)}\bigr)\operatorname{poly}(\log(2/\delta))
$$

For each fixed m and α, can one algorithm meet the total time bound on every such model and return a policy with the stated value guarantee with probability at least 1−δ, for all ε and δ in (0,1)? Values are expected sums of rewards. The time T includes exploration, estimation, planning and running the returned policy for one episode. The fixed constants, quasipolynomial threshold, confidence dependence and execution charge specify an editorial benchmark for the authors’ computational question.

## What the evidence establishes

- **Liu et al. · 28 Jun 2022** · [Theorem 7 on p. 10, Corollary 8 and Theorem 9, p. 11](<https://proceedings.mlr.press/v178/liu22f/liu22f.pdf#page=11>) — Optimistic maximum likelihood uses polynomially many episodes when test length and conditioning are fixed. Finding its optimistic model and policy requires a separate optimization step. The episode lower bound is exponential in the test length.
- **Golowich et al. · Nov 2022** · [Assumption 1.1 on p. 2 and Theorem 3.1, p. 5](<https://papers.nips.cc/paper_files/paper/2022/file/099607cd970f4e1ac2fdd30624dffff8-Paper-Conference.pdf#page=5>) — BaSeCAMP learns in quasipolynomial time and episodes when the next observation alone separates any two beliefs with a fixed factor in the ℓ₁ norm. This one-step condition requires at least as many observations as latent states.
- **Huang et al. · May 2024** · [Remark 1 and Theorem 1, p. 7](<https://proceedings.iclr.cc/paper_files/paper/2024/file/cbfa01fae7875353d954429795d954f5-Paper-Conference.pdf#page=7>) — PSR-UCB returns a single near-optimal policy with a polynomial episode bound under a well-conditioned predictive-state representation. The computational guarantee relies on maximum-likelihood and POMDP planning oracles.
- **Zhang et al. · 9 Nov 2026** · [Assumptions 3.17–3.26 and Theorem 3.29, p. 9](<https://arxiv.org/pdf/2611.12575v1#page=9>) — In a stationary overcomplete model, a small likelihood gap implies parameter recovery under informative blockwise behavior and additional mixing and identifiability assumptions. The theorem starts from a suitable behavior policy and a sufficiently good likelihood fit.

Giving the learner the model, latent-state feedback or a planning oracle changes the access model.

## Source

Qinghua Liu, Alan Chung, Csaba Szepesvári, Chi Jin · [When Is Partially Observable Reinforcement Learning Not Scary?](<https://proceedings.mlr.press/v178/liu22f/liu22f.pdf#page=3>) · COLT 2022 · Introduction, computational efficiency paragraph. Assumption 2 on p. 7 and conclusion on p. 14., p. 3.

[Original formulation · April 2022 preprint, p. 3](<https://arxiv.org/pdf/2204.08967v1#page=3>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-152) · [All questions](../../../README.md)
