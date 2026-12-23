# Can exact truthfulness coexist with low regret under noisy rewards?

FRL-525 · Revision 1 · Open question · Adapted from the formulation of 1 Jun 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-525.html)

Learning theory › Strategic bandits · Private contextual reports with noisy selected-arm rewards · Expected regret at the worst Nash equilibrium

A recommender sees a seller’s reported features and learns its true value only through noisy outcomes. Can it learn to make good recommendations and make honest reports an exact equilibrium?

## Formulation

There are K strategic arms and T rounds. Nature supplies an arbitrary sequence of true context vectors x*ₜ,ᵢ in the Euclidean unit ball of ℝᵈ. At each round each arm privately observes its current vector and reports a vector xₜ,ᵢ in the same ball. The learner publicly commits to its algorithm before play. It receives all current reports, then selects one arm iₜ and observes only its reward ⟨θ*,x*ₜ,ᵢₜ⟩ plus centered sub-Gaussian noise. Reports leave the reward law unchanged. In each round the largest and smallest true means differ by at most one, and each positive gap from the best true mean is at least a fixed Δ. Each arm’s randomized report may depend on its own history, past public selections and rewards, and θ*. Its utility is its expected number of selections over the horizon. Give θ* to the learner as well. Use independent centered noise with a known sub-Gaussian bound and unknown law, and require the guarantee uniformly over admissible noise laws with positive variance.

$$
\sigma^\star\in\operatorname{NE}(M_T)\quad\mathrm{and}\quad\sup_{\sigma\in\operatorname{NE}(M_T)}R_T(M_T,\sigma)=o(T)
$$

Is there a family of mechanisms M_T for which honest reporting by every arm is a Nash equilibrium and worst-equilibrium expected regret is sublinear, uniformly over the model with K, d, Δ and the noise bound fixed? Honest reporting means reporting the true vector at every decision. For Nash equilibrium, fix the other arms’ entire reporting strategies and allow one arm any admissible history-dependent unilateral deviation. Regret R_T compares the cumulative clean means of the selected arms with the sum of the largest true mean in each round. This version isolates the authors’ noisy case with a known reward parameter and uses their all-equilibrium regret criterion.

## What the evidence establishes

- **Kleine Buening et al. · Dec 2024** · [Appendix A, Lemma A.1, p. 14](<https://proceedings.neurips.cc/paper_files/paper/2024/file/d390199c28b467315b454789b6584f19-Paper-Conference.pdf#page=14>) — When rewards are noiseless and θ* is known, the proposed mechanism makes truthfulness weakly dominant and attains regret at most K+1 at every Nash equilibrium.
- **Kleine Buening et al. · Dec 2024** · [Theorem 4.1 and Assumption 1, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2024/file/d390199c28b467315b454789b6584f19-Paper-Conference.pdf#page=6>) — With known θ* and noisy rewards, the Greedy Grim Trigger Mechanism has an approximate truthful equilibrium under the assumption that reported means are at least the true means. The permitted unilateral gain scales with the horizon.
- **Kleine Buening et al. · Dec 2024** · [Theorem 5.1, p. 9](<https://proceedings.neurips.cc/paper_files/paper/2024/file/d390199c28b467315b454789b6584f19-Paper-Conference.pdf#page=9>) — The main mechanism establishes an approximate truthful equilibrium with unknown θ* under its optimistic-value reporting assumption.
- **Verma et al. · 1 Dec 2026** · [Theorem 4 and Definition 3 (p. 4), p. 10](<https://arxiv.org/pdf/2505.23720v2#page=10>) — The revised COBRA result permits a positive unilateral gain and restricts the deviations covered by its guarantee to over-reporting with valid optimism and no elimination of a truthful arm.

The model has no transfers or access to true contexts, apart from their indirect effect on the selected arm’s reward. The exact incentive test is unilateral Nash at the truthful profile and allows other equilibria. Taking the worst equilibrium for regret is a distinct requirement. The explicit known-parameter, independent-noise and stated history conventions specialize the original question. The authors conjecture an incompatibility. A loss of incentives in the unknown-parameter setting alone would leave this specialization unsettled.

## Source

Thomas Kleine Buening, Aadirupa Saha, Christos Dimitrakakis, Haifeng Xu · [Strategic Linear Contextual Bandits](<https://proceedings.neurips.cc/paper_files/paper/2024/file/d390199c28b467315b454789b6584f19-Paper-Conference.pdf#page=5>) · NeurIPS 2024 proceedings · End of Section 3.3 and Appendix A (pp. 14–15), p. 5.

[Original formulation · June 2024 preprint, p. 6](<https://arxiv.org/pdf/2406.00551v1#page=6>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-525) · [All questions](../../../README.md)
