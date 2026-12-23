# Can OptGTM keep the square-root dependence on the number of arms?

FRL-526 · Revision 1 · Conjecture · Adapted from the formulation of 1 Jun 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-526.html)

Learning theory › Strategic bandits · Private contextual reports with unknown reward parameter · Worst-equilibrium expected contextual regret

The learner selects an arm from self-reported features and observes its actual reward afterward. Can the regret of the published mechanism scale as well with the number of arms as it does when every arm reports honestly?

## Formulation

There are K strategic arms and T rounds. Nature supplies an arbitrary sequence of true context vectors x*ₜ,ᵢ in the Euclidean unit ball of ℝᵈ. At each round each arm privately observes its current vector and reports a vector xₜ,ᵢ in the same ball. The learner publicly commits to its algorithm before play. It receives all current reports, then selects one arm iₜ and observes only its reward ⟨θ*,x*ₜ,ᵢₜ⟩ plus sub-Gaussian noise centered conditionally on the past, current contexts and reports, and chosen arm. Reports leave the reward law unchanged. In each round the largest and smallest true means differ by at most one, and each positive gap from the best true mean is at least a fixed Δ. Each arm’s randomized report may depend on its own history, past public selections and rewards, and θ*. Its utility is its expected number of selections over the horizon. The learner has a known bound on the Euclidean norm of the unknown θ*. Fix the Optimistic Grim Trigger Mechanism from the paper with its stated tuning. It ranks active arms using their own empirical ridge ellipsoids Cₜ,ᵢ fitted to earlier reports and rewards, and can remove an arm using its cumulative report–reward discrepancy. If all arms are removed, it stops selecting arms and receives zero reward afterward.

$$
\sup_{\sigma\in\operatorname{NE}(M)\cap\mathcal{A}} R_T(M,\sigma)\leq\widetilde O(d\sqrt{KT})
$$

Does the fixed mechanism M satisfy the displayed regret bound for every instance and every equilibrium that meets Assumption 2? Here 𝒜 consists of profiles under which almost surely, in every round for each reporting arm, the maximum of ⟨θ,xₜ,ᵢ⟩ over θ in its current ellipsoid Cₜ,ᵢ is at least the true mean ⟨θ*,x*ₜ,ᵢ⟩. An equilibrium means no arm can increase its expected total selection count by a unilateral history-dependent reporting deviation with other strategies fixed. R_T is expected cumulative regret against the arm with the largest true mean at each round, computed on true contexts of all original arms, including eliminated arms. Hold the minimum positive gap, noise scale and parameter norm bound fixed. The rate must be uniform as K, d and T vary. This version fixes the information available to the arms and tests the conjecture for the published mechanism.

## What the evidence establishes

- **Kleine Buening et al. · Dec 2024** · [Theorem 5.2 and Assumption 2, p. 9](<https://proceedings.neurips.cc/paper_files/paper/2024/file/d390199c28b467315b454789b6584f19-Paper-Conference.pdf#page=9>) — The current bound is of order d times K squared times the square root of KT, up to logarithms, over the mechanism’s Nash equilibria covered by Assumption 2. Theorem 5.1 gives the target rate at the all-truthful profile, an approximate equilibrium.
- **Kleine Buening et al. · Dec 2024** · [Corollary E.9 and Assumption 3 (p. 30) and Lemma E.1 (p. 23), p. 31](<https://proceedings.neurips.cc/paper_files/paper/2024/file/d390199c28b467315b454789b6584f19-Paper-Conference.pdf#page=31>) — Corollary E.9 states the target rate when each arm has a fixed coefficient vector whose dot product with that arm’s reported context equals its true mean in every round. Its concentration argument uses a bound on those vectors in the confidence radii. The question requires only Assumption 2 on the equilibrium reports.
- **Verma et al. · 1 Dec 2026** · [Theorem 4, Definition 5 (p. 7), Section B.1 (pp. 17–18), and Eq. 16 (p. 30), p. 10](<https://arxiv.org/pdf/2505.23720v2#page=10>) — Revised COBRA gives a bound of order Cd√T + √KT up to logarithms under over-reporting and validity of the pooled upper estimate for the reported mean. The oracle ranges over surviving arms only. The peer-coverage factor C is the largest ratio of confidence widths after excluding an arm’s observations to widths with all observations and can grow as √T.
- **Verma et al. · 29 May 2025** · [Theorem 3 and Assumption 1, p. 8](<https://arxiv.org/pdf/2505.23720v1#page=8>) — The earlier preprint gives a bound of order d√T + √KT up to logarithms for COBRA with no explicit peer factor. It assumes over-reporting and two optimism conditions using full and leave-one-out estimates. The revised result states its coverage dependence explicitly.

The bound concerns an exact equilibrium of the full reporting game whose realized reports satisfy the optimistic-value assumption throughout. The question leaves equilibrium existence unrestricted and fixes the mechanism whose ellipsoids define the assumption.

## Source

Thomas Kleine Buening, Aadirupa Saha, Christos Dimitrakakis, Haifeng Xu · [Strategic Linear Contextual Bandits](<https://proceedings.neurips.cc/paper_files/paper/2024/file/d390199c28b467315b454789b6584f19-Paper-Conference.pdf#page=9>) · NeurIPS 2024 proceedings · Section 5.1 after Theorem 5.2, p. 9.

[Original formulation · June 2024 preprint, p. 11](<https://arxiv.org/pdf/2406.00551v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-526) · [All questions](../../../README.md)
