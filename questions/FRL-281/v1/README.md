# Can robust transfer tolerate a value gap that stays fixed as episodes get longer?

FRL-281 · Revision 1 · Conjecture · Posed 10 Feb 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-281.html)

Learning theory › Transfer across tasks · Parallel tabular MDPs · Target pseudo-regret

When two tasks have the same best action at a state, practice on the source can save costly trials on the target. Does the value difference they can tolerate have to shrink as episodes get longer?

## Formulation

Two finite H-step MDPs share the state and action sets and a fixed start. Their transition tables are unknown and stage dependent, and deterministic rewards in [0,1] are supplied. Each round produces one episode in each task. The source uses its own past data and satisfies Condition D.1. The target sees both past histories and receives no list of qualifying states. Every state and stage has a unique optimal action in each task. Let Δmin be the least positive action gap across both tasks. Give the learner a lower bound Δ̃min in (0,Δmin]. At each stage-state pair reached with positive probability under the source optimum, the source optimal value is at least the target optimal value minus Δmin/[2(H+1)]. For a fixed occupancy threshold λ in (0,1), a stage-state pair qualifies if source optimal occupancy exceeds λ, the optimal actions agree and the displayed bound holds.

$$
V^*_{\mathrm{Lo},h}(s)-V^*_{\mathrm{Hi},h}(s)\le c\widetilde\Delta_{\min},\qquad 0<c<1/2
$$

Do a universal c and one target learning rule work for every allowed task pair and supplied gap lower bound? The expected cumulative target action gap at every qualifying stage-state pair must stay bounded as the episode count K grows, and total expected target pseudo-regret must be O(log K) on every allowed pair. Condition D.1 requires deterministic source policies and cumulative source pseudo-regret at round j≥2 bounded by C₁+αC₂ log j with probability at least 1−j^(−α), for fixed α greater than two and constants C₁,C₂ depending only on the state count, action count, H and Δmin. The displayed tolerance isolates the conjectured removal of the horizon factor in Definition 2.2 while retaining unique optima and the original dominance assumption.

## What the evidence establishes

- **Huang & He · Dec 2023** · [Lemma D.15 and Theorem D.16, p. 33](<https://proceedings.neurips.cc/paper_files/paper/2023/file/a39ab46bf619ada0e90ceed846648a81-Supplemental-Conference.pdf#page=33>) — At the supplied gap divided by 4(H+1), the target chooses the optimal action at a qualifying state after a fixed number of rounds on events with summable failure probabilities. Overall expected target pseudo-regret grows at most logarithmically.
- **Huang & He · Dec 2023** · [Theorem 3.2, p. 5](<https://proceedings.neurips.cc/paper_files/paper/2023/file/a39ab46bf619ada0e90ceed846648a81-Paper-Conference.pdf#page=5>) — With two Bernoulli arms per task, a tolerance between half and all of the true minimum gap can make bounded target regret on close pairs incompatible with sublinear target regret on every allowed pair.
- **Huang et al. · Nov 2022** · [Theorem 4.9, p. 9](<https://papers.neurips.cc/paper_files/paper/2022/file/0463ec87d0ac1e98a6cbe3d95d4e3e35-Paper-Conference.pdf#page=9>) — When the two tiers share the same MDP, the target has bounded cumulative regret even with multiple optimal deterministic policies. The result uses trajectories from the tier that explores.
- **Zhang & Wang · Dec 2021** · [Theorem 6, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2021/file/a440a3d316c5614c7a9310e902f4a43e-Paper.pdf#page=8>) — Known uniform bounds on differences in rewards and transitions allow agents to share samples and improve the gap-dependent collective regret bound.

The target uses concurrent trajectories and local optimal-value comparisons. A priori guarantees on all reward and transition differences or access to a supplied source policy define separate transfer models.

## Source

Jiawei Huang, Niao He · [Robust Knowledge Transfer in Tiered RL](<https://proceedings.neurips.cc/paper_files/paper/2023/file/a39ab46bf619ada0e90ceed846648a81-Supplemental-Conference.pdf#page=16>) · NeurIPS 2023 supplemental PDF · Appendix A.4, first conjecture and Definition 2.2 on p. 4, p. 16.

[Original formulation · February 2023 preprint, conclusion p. 13](<https://arxiv.org/pdf/2302.05534v1#page=13>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-281) · [All questions](../../../README.md)
