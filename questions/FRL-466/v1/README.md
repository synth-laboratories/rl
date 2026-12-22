# When is the approachability error-exponent bound tight?

FRL-466 · Revision 1 · Open question · Posed 26 Apr 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-466.html)

Exploration › Active hypothesis testing · Finite known hypotheses · Minimax error exponent

To infer a fixed hidden hypothesis, a learner can choose which experiment to run at every step. When does a particular geometric certificate reach the best exponential rate at which errors disappear?

## Formulation

There are K≥2 known hypotheses with K arms. Under hypothesis i, an observation from arm a, conditional on the past and the chosen arm, has known mass function ν_a^i, positive on a common finite alphabet of real outcomes. Arm i has the unique largest mean under hypothesis i. An unknown hypothesis stays fixed. A sequence of horizon-dependent algorithms takes T adaptive observations at budget T and outputs a guess ĩ_T. Define R*=sup over algorithm sequences of min_i liminf_{T→∞} (−log Pr_i(ĩ_T≠i))/T, including learner randomness. For b in the simplex Δ_K let I_a(b)=−log Σ_x ∏_i ν_a^i(x)^{b_i}, I(b)=min_a I_a(b), and L(b)=max_a I_a(b). For R≥0, let M(R) be the pairs i,j with i strictly below j and max over b in the edge [e_i,e_j] of I(b) strictly below R.

$$
R^*-R_{\mathrm{app}}
$$

Here e_i is the i-th coordinate vector. For each R, choose one b_ij on the simplex edge joining e_i and e_j for every pair in M(R). Let G(R) be the supremum over these choices of the minimum of L(Σ_{ij}λ_ij b_ij) over probability vectors λ on M(R). Set R_app=sup{R≥0 : R≤G(R)}, with G(R)=+∞ for empty M(R), the editorial empty-infimum convention in equation (50). Characterize when R*=R_app and quantify their gap in general. Use this specific 2025 geometric certificate.

## What the evidence establishes

- **Nitinawarat et al. · Oct 2013** · [Proposition 1, Theorem 1 and Section V (p. 7), p. 4](<https://vvv.ece.illinois.edu/papers/journal/niti-atia-veer-tac-2013.pdf#page=4>) — Binary hypothesis testing admits an optimal fixed choice of experiment. For multiple hypotheses the best static rate is characterized, and a three-hypothesis example gives a strict advantage to adaptive choices.
- **Komiyama et al. · Nov 2022** · [Theorem 7 and Remark 4, p. 7](<https://proceedings.neurips.cc/paper_files/paper/2022/file/43c18853329c7504996b255252b6cb1f-Paper-Conference.pdf#page=7>) — The batch-oracle limit characterizes the optimal worst-case error exponent in the fixed-budget framework. The delayed tracking algorithm approaches that rate with an intractable oracle and sufficiently many batches.
- **Vijayan · 26 Apr 2025** · [Corollary 7.6 and Lemma 7.9 on p. 25, Theorem 7.10 on p. 26, p. 25](<https://arxiv.org/pdf/2504.19014v1#page=25>) — The paper establishes that the certificate is at least as large as the best static exponent and reports its asymptotic attainability as the number of batches grows. Table 2 on p. 27 gives a numerical equality example with three hypotheses.
- **Vijayan · Jul 2026** · [Theorem 4.7 and Remark 4.8, p. 5](<https://api2.openreview.net/notes/attachment?id=ksn4C1zL3H&name=pdf#page=5>) — The workshop follow-up states approachability of a potentially nonconvex level set of the optimal differential-game value. The earlier certificate is based on one selected simplex point per difficult pair of hypotheses.

Allowing the hidden hypothesis to evolve, stopping at a random time, or changing the certificate to an unrestricted approachable set changes the question.

## Source

Sushant Vijayan · [Towards minimax optimal algorithms for Active Simple Hypothesis Testing](<https://arxiv.org/pdf/2504.19014v1#page=28>) · arXiv 2504.19014v1 · Remark 7.11 on p. 27 and Section 9, item 4 on p. 28; definition in Corollary 7.6, Eq. (50) on p. 25, p. 28.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-466) · [All questions](../../../README.md)
