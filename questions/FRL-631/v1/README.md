# Can oracle-free online learning solve general well-conditioned low-rank predictive state representations in quasipolynomial time?

FRL-631 · Revision 1 · Open question · Adapted from the formulation of 16 Dec 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-631.html)

Partial observability › Predictive state representations · Signed low-rank B-stable PSRs · Oracle-free runtime complexity

Well-conditioned rank-d predictive state representations admit polynomial episode complexity via optimistic maximum likelihood and PSR-UCB, yet both rely on intractable nonconvex optimization oracles. Unlike latent-state POMDPs, PSR operators can have negative entries. Can an oracle-free algorithm learn general low-rank PSRs in quasipolynomial time?

## Formulation

Consider a finite-horizon rank-d predictive state representation (PSR) with observation alphabet size O, action count A, horizon H, core test sets of size at most U, and signed observable operator matrices M_h(o, a) in R^(d×d) satisfying B-stability (or γ-well-conditioning of core-test matrices, with inverse operator norm at most 1/γ). The learner interacts online across episodes with unknown operators and rewards in [0, 1] and must output an ε-optimal policy with probability at least 1 − δ without access to an external MLE or planning oracle.

$$
V^* - V^{\widehat\pi} \le \varepsilon,\qquad T_{\mathrm{compute}} \le \bigl(\operatorname{poly}(d, O, A, U, H, \varepsilon^{-1})\bigr)^{\operatorname{poly}(\gamma^{-1}, \log(dOH/\varepsilon))}\operatorname{poly}(\log\delta^{-1}).
$$

For fixed conditioning parameter γ (and test length), does there exist an oracle-free online algorithm achieving the displayed quasipolynomial runtime bound (or polynomial time) for every γ-well-conditioned rank-d PSR, or do signed observable operators trigger an exponential computational barrier beyond latent-state POMDPs?

## What the evidence establishes

- **Chen et al. · 16 Dec 2022** · [Sections 3–5, pp. 6–12, p. 12](<https://arxiv.org/pdf/2209.14990v2#page=12>) — Unifies low-rank PSRs under B-stability and proves polynomial episode complexity for OMLE while requiring an intractable nonconvex likelihood optimization oracle.
- **Huang et al. · May 2024** · [Remark 1 and Theorem 1, p. 7, p. 7](<https://proceedings.iclr.cc/paper_files/paper/2024/file/cbfa01fae7875353d954429795d954f5-Paper-Conference.pdf#page=7>) — Establishes polynomial episode complexity for UCB-style exploration in well-conditioned PSRs, again relying on an unimplemented optimistic planning oracle.
- **Liu et al. · 28 Jun 2022** · [Introduction, p. 3, and Section 6, p. 14, p. 3](<https://proceedings.mlr.press/v178/liu22f/liu22f.pdf#page=3>) — Highlights computational efficiency of online partially observable RL beyond one-step observable latent-state models as a central open challenge.

One-step observable latent-state POMDPs enjoy nonnegative belief contractions in l_1 and are already quasipolynomially learnable; multi-step latent-state POMDPs are treated separately. This question targets general signed-operator low-rank PSRs where no latent Markov state space exists.

## Source

Fan Chen, Yu Bai, Song Mei · [Partially Observable RL with B-Stability: Unified Structural Condition and Sharp Sample-Efficient Algorithms](<https://arxiv.org/pdf/2209.14990v2#page=12>) · arXiv 2209.14990v2 · Section 3 and Section 5, pp. 6–12, p. 12.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-631) · [All questions](../../../README.md)
