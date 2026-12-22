# Can adversarial imitation reuse every past policy and still have vanishing regret?

FRL-294 · Revision 1 · Open question · Posed 26 May 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-294.html)

Imitation learning › Adversarial imitation learning · Episodic tabular MDP · Average imitation regret

An imitation learner can use older rollouts to train its reward. Will using every batch at each reward step still make the learner match the expert on average?

## Formulation

Use a finite H-stage Markov decision process with S states, A actions, a fixed reset law, unknown stage-dependent transitions and exact expert stage-wise state-action probabilities. Fix the known number K of rounds and a positive integer B of fresh episodes per round. All occupancies and reward tables have HSA stage-indexed coordinates. Start with a uniform policy π₀ and zero rewards. At round k collect B episodes under πₖ₋₁. Add η times the difference between expert occupancy and the mean stage-wise empirical occupancy of batches 1 through k to the previous reward table, then project onto ℛ=[0,1]^(HSA). Use the empirical transitions from all visits through round k, with uniform rows for unvisited pairs. Evaluate the action values of πₖ₋₁ using the updated reward, the count bonus and the capped recursion on p. 5. Update the policy by multiplying πₖ₋₁ by exp(σ times these action values) and normalizing at each stage and state, as in Eq. (4). Set η=√(SA/K) and σ=√(2 log A/(H²K)).

$$
K^{-1}\sup_{\mu\in\mathcal R}\sum_{k=1}^K[J(\pi_E,r_\mu)-J(\pi_k,r_\mu)]\to 0
$$

Does the displayed convergence in probability hold for every fixed instance and B as the known number K of rounds increases? Here J is expected total reward from the reset law, with r_μ given by the stage-indexed table μ. A single reward table is used throughout the sum. The full reward box, initialization and count timing are editorial conventions. At a stage-wise state-action count n, fix the bonus from Shani et al., p. 13, by substituting KB total trajectories and failure probability 1/(K+1). The resulting bonus is √(4H²S log(3H²SABK(K+1))/max(1,n)). This substitution is an editorial convention for the batch setting.

## What the evidence establishes

- **Chen et al. · 8 Jul 2026** · [Proposition 4.7 and Theorems 4.4–4.5 on p. 7, p. 8](<https://arxiv.org/pdf/2405.16668v2#page=8>) — The paper reports sublinear regret for a window of recent policies growing more slowly than √K. Its stated bound leaves a gap when the window includes the entire history.
- **Shani et al. · Jun 2022** · [Theorem 1, p. 4](<https://cdn.aaai.org/ojs/20798/20798-13-24811-1-2-20220628.pdf#page=4>) — Online apprenticeship learning gives square-root regret plus a demonstration error term. Its reward step uses estimated occupancy of the current policy under the fitted model.
- **Xu et al. · 3 May 2026** · [Section 5.1, Eq. (4), p. 10](<https://arxiv.org/pdf/2605.01778v1#page=10>) — OPT-AIL trains the reward on every past loss by solving a regularized cumulative optimization and uses a different policy update.
- **Shani et al. · 29 Dec 2021** · [Appendix A.3, count bonus and Lemma 4, p. 13](<https://arxiv.org/pdf/2102.06924v2#page=13>) — The optimistic policy update has sublinear policy regret for adversarial costs with full information. The proof controls the policy side of the game.

Replacing the projected reward step with regularized optimization over the entire history changes the update.

## Source

Yilei Chen, Vittorio Giammarino, James Queeney, Ioannis Ch. Paschalidis · [Provably Efficient Off-Policy Adversarial Imitation Learning with Convergence Guarantees](<https://arxiv.org/pdf/2405.16668v2#page=11>) · TMLR 2026, arXiv 2405.16668v2 · Section 6, first full-history question. Definition 3.1 on p. 4 and Eqs. (3)–(5) on pp. 5–6 specify the regret and updates., p. 11.

[Original formulation · May 2024 arXiv v1, p. 9](<https://arxiv.org/pdf/2405.16668v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-294) · [All questions](../../../README.md)
