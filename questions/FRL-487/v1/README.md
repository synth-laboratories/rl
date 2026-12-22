# Can adaptive example ordering save arbitrarily many binary mistakes?

FRL-487 · Revision 1 · Open question · Posed 20 Feb 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-487.html)

Learning theory › Self-directed learning · Adaptive curriculum on a known finite pool · Worst-case total classification mistakes

A learner knows which examples it must classify and gets the correct label after each prediction. Can the freedom to reorder the remaining examples using these labels save arbitrarily many mistakes compared with the best order chosen in advance?

## Formulation

Let X be a nonempty instance space and H a nonempty class of total binary functions on X. The learner knows H and a given nonempty finite subset S of X. A deterministic learner selects an unused point of S, predicts its binary label, and receives the true label from an unknown target h∈H. It continues until all points of S have been predicted. Let M_sd(H,S) be the minimum, over such learners, of the maximum total mistakes over h∈H. Define M_best(H,S) with the additional requirement that the learner choose the entire permutation of S in advance, before receiving any labels. Its predictions along that permutation may still use previous labels. Define M_sd(H) and M_best(H) as the respective suprema over all nonempty finite subsets S of X. Domains and classes may be infinite, and computation is unrestricted.

$$
\exists d\in\mathbb N\;\forall n\in\mathbb N\;\exists X\ne\varnothing,\,\varnothing\ne H\subseteq\{0,1\}^{X},\quad M_{\mathrm{sd}}(H)=d,\quad M_{\mathrm{best}}(H)=d+n
$$

Can one fixed finite adaptive mistake bound d coexist with every prescribed larger finite bound d+n for optimal fixed ordering? Both values are evaluated over all finite subsets of the same class’s domain. The class and domain may depend on n. The equalities are exact.

## What the evidence establishes

- **Ben-David et al. · Oct 1997** · [Section 4.1, fixed-pool example, printed pp. 54–55, proof on p. 55, p. 11](<https://link.springer.com/content/pdf/10.1023/A%3A1007465907571.pdf#page=11>) — Ben-David, Eiron and Kushilevitz (COLT 1995, Theorem 9) established a separation on a fixed pool. The 1997 article of Ben-David, Kushilevitz and Mansour gives a binary example with adaptive cost at most two and optimal fixed-order cost growing logarithmically in pool size. Devulapalli and Hanneke explain in Section 2.2, p. 4, that the separation for that construction disappears when each cost is maximized over all finite pools.
- **Ben-David et al. · Oct 1997** · [Theorem 2 and Corollary 2, Theorems 4–5, PDF pp. 12–14 (printed pp. 56–58), p. 12](<https://link.springer.com/content/pdf/10.1023/A%3A1007465907571.pdf#page=12>) — Tree rank characterizes the fixed-order and self-directed mistake values on a fixed pool. For a pool of N≥2 binary instances, even adversarial online mistakes are bounded by the adaptive cost times a factor of order log N. This factor depends on the pool size.
- **Devulapalli & Hanneke · 15 Mar 2024** · [Theorem 1 and Sections 3–4, p. 2](<https://proceedings.mlr.press/v237/devulapalli24a/devulapalli24a.pdf#page=2>) — The self-directed dimension defined using a labeling game exactly characterizes the optimal adaptive mistake bound over all finite pools.
- **Devulapalli & Hanneke · 15 Mar 2024** · [Theorems 9–10 and Corollary 11 on pp. 10–11, p. 10](<https://proceedings.mlr.press/v237/devulapalli24a/devulapalli24a.pdf#page=10>) — Both bounds equal one for exactly the same classes. With finite label spaces allowed to grow, the authors obtain adaptive cost two and fixed-order cost at least n, for every n≥3. They also give an unbounded separation for an infinite label space.
- **Hanneke & Shaeiri · 30 Nov 2026** · [Table 1 and Section 1, p. 2](<https://arxiv.org/pdf/2612.00319v1#page=2>) — Hanneke and Shaeiri distinguish the four known-pool ordering protocols. Their new results characterize learning when the adversary selects the order adaptively and compare that game with the one in which the adversary selects the order in advance. The learner-directed binary separation remains a separate question.

This is deterministic realizable classification with full label feedback and exactly two possible labels. Each mistake value takes its own worst case over all finite pools. The known fixed-pool and multiclass separations concern different quantifiers or label spaces.

## Source

Pramith Devulapalli, Steve Hanneke · [The Dimension of Self-Directed Learning](<https://proceedings.mlr.press/v237/devulapalli24a/devulapalli24a.pdf#page=11>) · ALT 2024 · Section 5.1.1, Open Problem 1, p. 11.

[Original formulation · February 2024 preprint, p. 11](<https://arxiv.org/pdf/2402.13400v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-487) · [All questions](../../../README.md)
