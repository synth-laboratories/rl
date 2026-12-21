# Can noisy imitation avoid a cost for each candidate policy?

FRL-163 · Revision 1 · Open question · Posed 29 Jun 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-163.html)

Imitation learning › Noisy imitation · Interactive learner rollouts · Episode complexity

A learner may see noisy actions while trying to reproduce a clean demonstrator. Separate policy tests achieve a sample rate independent of the horizon. The question asks whether the episode budget can grow only logarithmically with the number of candidate policies.

## Formulation

In an unknown H-stage MDP with a fixed initial law, a finite class Π contains the possibly stochastic Markov expert π*. The learner chooses and executes its own policy in each episode. After observing the executed path it can request one independent action label at each visited state and stage. The label law is (1−η)π*+ην, with both η∈[0,1) and the noise policy ν known. Assume κ-domination for κ≥1. For every π in Π and every state and stage, require ν(a)≤κ(π*(a)+π(a)) on the union of the two action supports. Only the learner’s executed actions drive the transitions. Rewards are hidden, and the returned Markov policy acts without label queries.

$$
\Pr\{D_{\rm H}^2(P^{\pi^*},P^{\widehat\pi})\le\varepsilon\}\ge1-\delta,\quad n=O\!\left(\frac{(1+\eta\kappa)\log(|\Pi|/\delta)}{(1-\eta)^2\varepsilon}\right)
$$

Can one learner attain this guarantee uniformly for every admissible MDP, expert and class? P^π is the law of the entire state and executed-action sequence under policy π. The budget counts learner episodes, with up to H labels per episode. The displayed rate keeps the accuracy, noise and confidence dependence of Theorem 16 and drops its leading factor |Π|. That rate is an editorial benchmark for the authors’ question about logarithmic dependence on the class size. Allow unrestricted computation.

## What the evidence establishes

- **Sriraman et al. · 29 Jun 2026** · [Theorem 16 and its proof on pp. 68–69, p. 68](<https://arxiv.org/pdf/2606.30923v1#page=68>) — A likelihood test achieves the target accuracy and confidence without an explicit horizon factor, using an additional multiplicative factor of |Π| in episodes.
- **Sriraman et al. · 29 Jun 2026** · [Theorem 8 and Proposition 2, p. 9](<https://arxiv.org/pdf/2606.30923v1#page=9>) — NAIL achieves logarithmic class-size dependence in its expected error bound with a polynomial horizon cost. The accompanying lower bound is for general noise that may violate κ-domination.
- **Sriraman et al. · 29 Jun 2026** · [Theorem 9, p. 10](<https://arxiv.org/pdf/2606.30923v1#page=10>) — A deterministic clean expert and a bound on the noise probability of each action, together with a margin, yield horizon-free expected error with logarithmic class-size dependence.
- **Foster et al. · 30 Nov 2024** · [Proposition 2.1, p. 7](<https://arxiv.org/pdf/2407.15007v2#page=7>) — With clean expert trajectories, supervised log-loss behavior cloning estimates the trajectory law with a high-probability error bound logarithmic in class size and independent of horizon.

This access model labels the learner’s own rollouts and reveals the noise law. Offline rollouts made by the noisy expert give different coverage.

## Source

Ved Sriraman, Peihan Liu, Daniel Hsu, Adam Block · [Behavior Cloning is Not All You Need: The Optimality of On-Policy Distillation for Noisy Expert Feedback](<https://arxiv.org/pdf/2606.30923v1#page=67>) · arXiv 2606.30923v1 · Appendix F, Candidate Policy Testing, paragraph before Theorem 16, p. 67.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-163) · [All questions](../../../README.md)
