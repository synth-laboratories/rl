# What does a learner lose when it sees only the exact episode total?

FRL-139 · Revision 1 · Open question · Posed 14 Feb 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-139.html)

Learning theory › Outcome supervision · Offline exact returns · Horizon dependence

A recorded playthrough can report its exact final score or the points earned at every step. Can the final score support the same horizon dependence for offline policy learning?

## Formulation

Consider a layered H-step MDP with a fixed initial state, unknown transitions and deterministic state-action rewards in [0,1]. A known finite model class M contains the true transition and reward model. The learner gets n independent trajectories from a fixed Markov behavior policy μ. Each record shows the whole state and action sequence and its exact total reward, the sum of the H step rewards. Fix an optimal Markov policy π* whose maximum state-action occupancy ratio to μ over all stages is finite, and call that ratio C, with 0/0=0. Write J for expected total reward. The learner uses only these records to return a policy.

$$
J(\pi^*)-J(\widehat\pi)\le \widetilde O\!\left(H\sqrt{\frac{C\log(|\mathcal M|/\delta)}{n}}\right)
$$

For every realizable instance, n and δ in (0,1), can one learner achieve this error with probability at least 1−δ? The displayed H dependence is the step-labeled rate in Eq. (21), expressed using the state-action coverage ratio C. The authors ask for the sharp horizon gap between the two feedback types.

## What the evidence establishes

- **Jia et al. · 6 Oct 2025** · [Appendix C, Eq. (21) and discussion of Theorem 11 on p. 22, p. 24](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/jia25f/jia25f.pdf#page=24>) — The authors’ total-reward ARMOR uses single-policy state-action coverage. With per-step rewards bounded by one, the analysis on p. 24 gives an H to the five-halves factor in value error. Eq. (21) gives a linear H factor for the step-labeled comparison.
- **Yuan et al. · Dec 2025** · [Lemma 1 and Theorem 2 on p. 8, p. 7](<https://papers.nips.cc/paper_files/paper/2025/file/a9a3c5df70368a2f8c3fd2ed12620203-Paper-Conference.pdf#page=7>) — The square of a policy’s mean trajectory sum is at most H times its state-action coverage coefficient times the behavior policy’s second moment. The policy-learning theorem uses all-policy coverage and a KL-regularized objective.
- **Ren & Xie · 17 Dec 2026** · [Theorem 2 and Remark 1, continued on p. 6, p. 5](<https://arxiv.org/pdf/2606.18531v2#page=5>) — The lower bound gives an H-squared factor in expected value error for bounded, unbiased noisy labels, matching the leading powers of horizon and coverage in the upper bound under its approximation assumptions. Remark 1 singles out the exact-total case as unresolved.

A terminal label whose conditional mean is the return can add observation noise even when the underlying step rewards are deterministic.

## Source

Zeyu Jia, Alexander Rakhlin, Tengyang Xie · [Do We Need to Verify Step by Step? Rethinking Process Supervision from a Theoretical Perspective](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/jia25f/jia25f.pdf#page=24>) · ICML 2025 · PMLR 267 · Appendix C, discussion after Eq. (21) and Theorem 11, p. 24.

[Original formulation · 2025 preprint v1, Appendix B, p. 28](<https://arxiv.org/pdf/2502.10581v1#page=28>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-139) · [All questions](../../../README.md)
