# Can learning across visible mixtures of environments match the regret lower bound?

FRL-486 · Revision 1 · Open question · Posed 14 Mar 2019 · [FrontierRL](https://frontierrltheory.com/questions/frl-486.html)

Learning theory › Contextual reinforcement learning · Online episodic RL with adversarial visible mixture contexts · Expected minimax pseudo-regret

Training episodes may come from environments that share a small collection of unknown base models. Can a learner achieve the worst-case size dependence that the authors target while reusing experience across arbitrary visible mixtures?

## Formulation

Let d,S,A,H,K be positive integers. Let d unknown time-homogeneous base MDPs share S states, A actions, a known common start state s₀ and horizon H. Write Pᵢ for the base transition kernels and rᵢ for their mean rewards in [0,1]. The context sequence x₁,…,x_K is chosen deterministically in advance, possibly depending on the unknown model, independently of the learner's subsequent random observations. Each xₖ lies in the probability simplex Δᵈ⁻¹⊂ℝᵈ and is revealed only at the start of episode k. After seeing xₖ and the earlier logs, the learner chooses a possibly randomized stage-dependent Markov policy πₖ and executes it for H steps. At each step conditional on the history and current state and action, the next-state distribution has rows Pₖ(s′|s,a)=∑ᵢ xₖᵢPᵢ(s′|s,a) and the reward is in [0,1] with conditional mean rₖ(s,a)=∑ᵢ xₖᵢrᵢ(s,a). The learner observes states, actions, rewards and next states. There is no generative model or additional training episode. Define R(K)=∑ₖ[V*_{xₖ}(s₀)−V^{πₖ}_{xₖ}(s₀)], the sum of conditional episode-policy value gaps. The outer expectation is over interaction and learner randomness.

$$
\mathbb E R(K)\le\widetilde O\!\left(H\sqrt{dSAK}\right)
$$

For every choice of d,S,A,H and K≥dSA, is there an algorithm achieving this expected pseudo-regret bound uniformly over admissible base MDPs and prechosen context sequences, with a universal multiplicative constant and fixed powers of logarithms of these size parameters only? Modi and Tewari explicitly ask to close the regret gap and single out the linear-combination model. The question here is their linear-combination case with editorial restrictions to a common known start state and prechosen context sequence. It is an information-theoretic formulation allowing arbitrary computation.

## What the evidence establishes

- **Modi et al. · Apr 2018** · [Theorem 8 (with Theorem 4, p. 5), p. 9](<https://proceedings.mlr.press/v83/modi18a/modi18a.pdf#page=9>) — Smooth contextual models admit a PAC bound via covering the context space. The authors give a separate KWIK-based PAC algorithm for linear mixtures, replacing dependence on a large context cover by polynomial dependence on the mixture dimension.
- **Dann et al. · Jun 2019** · [Theorem 5 and equation (3), with Proposition 2, p. 7](<https://proceedings.mlr.press/v97/dann19a/dann19a.pdf#page=7>) — ORLC-SI produces cumulative policy certificates for linear side information with an upper bound on the sum of episode optimality gaps, hence on regret. Its state dependence is worse than GLM-ORL.
- **Modi & Tewari · Aug 2020** · [Corollary 4.3, p. 5](<https://proceedings.mlr.press/v124/modi20a/modi20a.pdf#page=5>) — GLM-ORL has a high-probability upper bound of order dSH²√(AK), up to logarithmic factors, in the linear-combination model.
- **Modi & Tewari · Aug 2020** · [Theorem 5.1, p. 7](<https://proceedings.mlr.press/v124/modi20a/modi20a.pdf#page=7>) — The authors state an expected worst-case lower bound of order H√(dSAK) for the linear-combination and multinomial-logit models in the theorem's dimension regime with K≥dSA. Appendix D of the extended version uses indicator contexts and a tabular construction.
- **Levy et al. · Jul 2023** · [Theorem 5 and Corollary 6 (with conclusion, p. 9), p. 5](<https://proceedings.mlr.press/v202/levy23a/levy23a.pdf#page=5>) — A reduction to online square-loss and log-loss regression gives order H²⋅⁵√(KSA(Rₛq+Rₗog+H log(1/δ))) with high probability for arbitrary revealed contexts. The finite-class version depends on the logarithms of class sizes, which can encode polynomial model complexity. The horizon and complexity dependence remain different.
- **Levy et al. · Jul 2026** · [Theorem 3.1, p. 6](<https://raw.githubusercontent.com/mlresearch/v306/main/assets/levy26b/levy26b.pdf#page=6>) — An offline-oracle policy optimization method for iid contexts and layered loop-free MDPs gives high-probability regret of order H⁴√(KSA log(|F||P|)), up to logarithmic factors. This uses stochastic contexts and a general function-class metric.

Mixture coefficients are revealed at the beginning of each episode, and the model uses their weighted transition rows throughout that episode. The benchmark is the optimal policy for each visible mixture. The question concerns arbitrary prechosen context sequences and a statistical regret rate. A matching upper bound would settle this deterministic-context specialization. The authors also consider adaptive context choices and efficient computation. General linear-mixture RL with a known state-action feature map, hidden-context learning and stochastic-context guarantees have distinct information structures.

## Source

Aditya Modi, Ambuj Tewari · [No-regret Exploration in Contextual Reinforcement Learning](<https://proceedings.mlr.press/v124/modi20a/modi20a.pdf#page=9>) · UAI 2020 · Section 7.2, Closing the Regret Gap, specialized to Example 2.4, p. 9.

[Original formulation · March 2019 preprint, p. 12](<https://arxiv.org/pdf/1903.06187v1#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-486) · [All questions](../../../README.md)
