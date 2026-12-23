# How does the number of latent contexts affect minimax episode complexity?

FRL-587 · Revision 1 · Open question · Adapted from the formulation of 5 Oct 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-587.html)

Partial observability › Latent bandits · Stationary arms with a fresh hidden context per episode · PAC episode complexity

Each episode starts with a hidden reward model. Early rewards can help a policy choose later arms. How does the number of possible models affect the episodes needed to learn that policy?

## Formulation

The learner is given A arms, a horizon H≥2, the number M≥2 of latent contexts, a common finite reward alphabet ℤ in [−1,1] of fixed size Z, accuracy ε strictly between zero and one, and confidence error δ strictly between zero and one half. At the start of each episode the environment draws a fresh unobserved context from unknown mixing weights and fixes it for all H pulls. Given this context, the chosen arm and the observed past, the reward is a fresh draw from that arm’s unknown stationary law in the context. Contexts may have identical laws or arbitrarily small weights. Training actions may use all observed history across and within episodes. After at most N complete episodes the learner returns a policy that uses only actions and rewards observed within a fresh episode. For an instance B in the stated class ℬ(A,H,M,ℤ), write Vᴮ(π) for the expected sum of H rewards, averaged over the fresh mixture draw and policy randomness, and Vᴮ⋆ for the best such value. The probability in the display is over training data and learner randomness.

$$
N^\star(A,H,M,\mathcal{Z},\epsilon,\delta)=\inf\{N:\exists\mathsf{Alg}\ \forall B\in\mathcal{B}(A,H,M,\mathcal{Z}),\ \Pr_B[V_B^\star-V_B(\widehat\pi)\le\epsilon]\ge1-\delta\}
$$

Determine the joint dependence of this worst-case episode budget on M, A, H, accuracy and confidence. For each fixed alphabet, can a single polynomial in M, A, H, inverse accuracy and log inverse confidence bound the budget? If exponential context dependence is necessary, what growth regime makes it necessary, and what is the dependence there?

## What the evidence establishes

- **Kwon et al. · Nov 2022** · [Theorem 3.8, p. 7, and Remark 3.9, p. 8., p. 7](<https://proceedings.neurips.cc/paper_files/paper/2022/file/95a6fcdc0c8458baa9c6e14736a644f8-Paper-Conference.pdf#page=7>) — The bound has fixed-degree polynomial dependence on the arm count. For H≥2M−1 its additional estimation term raises inverse accuracy to the power 4M−2. The short-horizon branch trades a different exponential term against an inverse-weight estimation term.
- **Kwon et al. · Jul 2023** · [Theorem 4.4, PDF p. 7., p. 7](<https://proceedings.mlr.press/v202/kwon23b/kwon23b.pdf#page=7>) — Specializing to one state gives an alternative upper bound quadratic in inverse accuracy up to logarithms. It includes a factor A raised to d and polynomial factors in d, H and Z raised to d, where d=min(2M−1,H).
- **Kwon et al. · Jul 2023** · [Theorem 5.4, PDF p. 8, and Appendix D.4, PDF pp. 25–26., p. 8](<https://proceedings.mlr.press/v202/kwon23b/kwon23b.pdf#page=8>) — The lower bound for reward-mixing MDPs uses distinct observable states at successive stages and state-specific reward laws. That construction does not provide a lower bound for stationary arms.
- **Kwon et al. · Nov 2022** · [Supplement §E.2, p. 20, printed p. 32, p. 20](<https://proceedings.neurips.cc/paper_files/paper/2022/file/95a6fcdc0c8458baa9c6e14736a644f8-Supplemental-Conference.pdf#page=20>) — Known separation between reward vectors and sufficiently long episodes permit a polynomial recovery bound involving the inverse of the least context weight. Neither separation nor a minimum weight is assumed here.

The question concerns policy learning with stationary arm laws, no side observations and unrestricted computation. The source leaves the scaling of the other parameters with context count unspecified. Ruling out a polynomial bound would answer one part of the question and could still leave the exponential rate open. At fixed horizon and fixed remaining parameters, the source gives an upper bound independent of the context count.

## Source

Jeongyeol Kwon, Yonathan Efroni, Constantine Caramanis, Shie Mannor · [Tractable Optimality in Episodic Latent MABs](<https://proceedings.neurips.cc/paper_files/paper/2022/file/95a6fcdc0c8458baa9c6e14736a644f8-Paper-Conference.pdf#page=9>) · NeurIPS 2022 · Section 5, Lower Bounds, PDF p. 9. Definition 2.1 and Assumption 2.2 give the model on p. 3.

[Minimax dependence on the number of contexts · arXiv v1, Section 5, p. 14](<https://arxiv.org/pdf/2210.03528v1#page=14>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-587) · [All questions](../../../README.md)
