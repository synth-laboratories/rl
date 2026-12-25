# When does the sequence of static numeraire e-variables form a valid e-process, and what is the sequential log-growth penalty when it fails?

FRL-668 · Revision 1 · Open question · Adapted from the formulation of 29 Feb 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-668.html)

Learning theory › Sequential hypothesis testing · Anytime-valid composite nulls · Numeraire e-process gap

For any static composite null and point alternative, a unique log-optimal numeraire e-variable and reverse information projection exist without regularity conditions. Under sequential filtrations, characterizing when horizon-t numeraires lift to an anytime-valid e-process—and the exact growth-rate price when they do not—remains open.

## Formulation

Let (Ω, F, (F_t)_{t≥1}) be a filtered probability space carrying sequential observations Z_1, Z_2, …, with composite null family P of probability measures and alternative Q. For each fixed horizon t ≥ 1, let X_t^* be the unique Q-a.s. strictly positive numeraire e-variable for P_t = {P|_{F_t} : P in P} against Q_t, inducing the reverse information projection sub-probability dP_t^*/dQ_t = 1/X_t^*. An adapted nonnegative process (M_t)_{t≥1} is an e-process for P if sup_{P in P} E_P[M_τ] ≤ 1 for every (F_t)-stopping time τ.

$$
\sup_{P\in\mathcal{P}}\mathbb{E}_P[M_\tau]\le 1\ \forall\tau,\qquad \Delta_t(\mathcal{P},Q):=\mathbb{E}_Q[\log X_t^*]-\sup_{M\in\mathcal{E}_{\mathrm{proc}}(\mathcal{P})}\mathbb{E}_Q[\log M_t].
$$

First, establish exact necessary and sufficient structural conditions on (P, Q, (F_t)) under which the sequence of static numeraires (X_t^*)_{t≥1} is itself a valid e-process for P. Second, when (X_t^*) fails optional-stopping validity (such as for non-fork-convex i.i.d. composite nulls), characterize the sequential log-optimal e-process M^* and the sharp non-asymptotic growth-rate gap Δ_t(P, Q).

## What the evidence establishes

- **Grünwald et al. · 18 Jun 2019** · [Section 6, Open Problems, pp. 29–30, p. 30](<https://arxiv.org/pdf/1906.07801v1#page=30>) — Develops GROW safe testing via reverse information projection and highlights general theoretical characterization of composite sequential e-values as open.
- **Larsson et al. · 29 Feb 2024** · [Section 2, Proposition 2.4, p. 5, and Section 5, pp. 21–22, p. 5](<https://arxiv.org/pdf/2402.18810v1#page=5>) — Proves unconditional existence and uniqueness of the static numeraire e-variable and generalized RIPr for arbitrary composite nulls while leaving sequential filtration and e-variable cone characterizations open.
- **Ramdas & Wang · 31 Oct 2024** · [Preface, p. 7, and Chapters 5–6, pp. 50–63, p. 7](<https://arxiv.org/pdf/2410.23614v1#page=7>) — Synthesizes e-variables, RIPr, and e-processes, explicitly noting that sequential optimality theory and fundamental filtration questions remain open.

Fixed-horizon static e-variable results (for a single t) and sufficient conditions restricted to group-invariant or already fork-convex null classes do not resolve general composite sequential filtrations.

## Source

Martin Larsson, Aaditya Ramdas, Johannes Ruf · [The numeraire e-variable and reverse information projection](<https://arxiv.org/pdf/2402.18810v1#page=5>) · arXiv 2402.18810v1 · Section 2, Proposition 2.4, p. 5, and Section 5, Remarks 5.1–5.2, pp. 21–22.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-668) · [All questions](../../../README.md)
