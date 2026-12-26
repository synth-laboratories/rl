# Literature and Novelty Review · FRL-787

*Search and source inspection conducted 26 December 2026. Human technical review is pending. No priority claim is made.*

---

## 1. Primary Source and Exact Open Question

Emrecan Kutay, Atilla Eryilmaz, and Ness Shroff, *Finite-Memory Control of POMDPs: Fundamental Limits and Efficient Design*, arXiv:2611.03414v1, posted 2 November 2026. Inspection used the 42-page versioned PDF. Its SHA-256 digest is *50aba911a77c4bbb066727c3e7e8fe51268cc1f0f265f3dbaf79f94334774525*, matching the source pin in the public question. The PDF's Section 6, printed p. 10, asks how fast $D_e(B)$ decreases as $B$ grows and how closely constructions follow the converse. The question's reading links this to general discounted finite POMDPs beyond the TV certificate $\gamma\Lambda_\delta<1$. [Versioned PDF](https://arxiv.org/pdf/2611.03414v1), [arXiv record](https://arxiv.org/abs/2611.03414v1).

| Source location | Correspondence |
| --- | --- |
| Definition 1, p. 3 | Counts $Z_t$ states and allows time-dependent kernels and free current $Y_t$. This timing governs all comparisons here. |
| Definition 2 and Theorem 1, p. 4, Appendix B, eqs. (11), (13), (19)–(20) | A witness with an injective optimal action map incurs Bellman action margin times error. Equation (1) is fixed-time and minimizes the Fano expression over bounded-alphabet history summaries. Appendix B gives the trajectorywise Bellman derivation and a summed lower bound with the controller infimum outside the sum. The top-mass result tightens the classification step. |
| Proposition 1, p. 5, Appendix C, eqs. (22), (26)–(31) | Already uses a stronger cardinality bound for the uniform witness and defines the fixed quotient controller. Provides exact tightness at $p=0$ under divisibility and bounds at $p>0$. The present results refine the noisy interval and show strict nonattainment in one nondivisible cycle. |
| Definition 3 and Theorem 2, pp. 6–7, eqs. (5) and (7), Appendix E, Definition 5 | Provides the correct–act–predict–quantize architecture and a TV analysis using regularization or an exact-correction tube. The new bound concerns a support-closed variant in Hilbert distance. |
| Section 6, p. 10 | The present results are partial progress on general memory–performance behavior, and give no general exact curve. |

## 2. Core Cited Evidence in the Public Question

- **Jayakumar Subramanian, Amit Sinha, Raihan Seraj, and Aditya Mahajan (arXiv v2, 3 September 2021, JMLR 2022).** Theorems 9 and 27 bound value and performance using approximate information states that approximately predict rewards and future statistics, including integral probability metrics. The residual argument here pairs the error with the particular surrogate value and integrates it along the two relevant policies. The general AIS methodology precedes this work. [Primary paper](https://arxiv.org/pdf/2010.08843v2).
- **Yunus Emre Demirci, Ali Devran Kara, and Serdar Yüksel (arXiv v3, 30 July 2024).** Sections 2–4 study average-cost optimality, contraction of nonlinear filters, and approximation under stated filter conditions. Their discussion also points to Hilbert projective metrics for filter stability. The scope differs in the objective, finite memory model and converse. [Primary paper](https://arxiv.org/pdf/2312.14111v3).
- **Mintae Kim (arXiv v2, 13 December 2026).** Theorems 1–3 study closed-loop loss from finite-history restarted filtering with Wasserstein prediction errors and include a small-gain stability condition in the linear–Gaussian specialization. This is a near-optimality study of restarted windows. It supplies no correspondence between a cardinality converse and recursive FSC achievability. [Primary paper](https://arxiv.org/pdf/2601.03132v2), [version record](https://arxiv.org/abs/2601.03132v2).

## 3. Related Approximation, Active Sensing, and Coding Literature

| Work | What predates the present contribution | Comparison to FRL-787 |
| --- | --- | --- |
| Birkhoff (1957), Bushell (1973), and Le Gland and Oudjane (2004) | Positive-operator projective contraction and use of Hilbert distance to cancel normalization in nonlinear filtering. The filter approximation analysis treats mixing and particle-filter errors. [Birkhoff](https://doi.org/10.2307/1992971), [Bushell](https://doi.org/10.1007/BF00247467), [Le Gland and Oudjane](https://projecteuclid.org/journals/annals-of-applied-probability/volume-14/issue-1/Stability-and-uniform-approximation-of-nonlinear-filters-using-the-Hilbert/10.1214/aoap/1075828050.full). | The projective correction and contraction facts are prior ingredients. Here the same-support codebook recurrence is discounted and is allowed to be nonexpansive, giving a bit-budgeted value bound. |
| Cohen and Fausti (arXiv v1, 5 September 2023, v2, 12 November 2024) | Sharp comparison between TV and Hilbert distance, with convention-dependent TV normalization, and hyperbolic contraction geometry. [Primary paper](https://arxiv.org/abs/2309.02413v2). | The manuscript uses this comparison in a finite controller, with $\lVert\cdot\rVert_{\rm TV}=\tfrac12\lVert\cdot\rVert_1$. The comparison itself is established prior work. |
| Saldi, Yüksel, and Linder (arXiv, 19 October 2017, IEEE TAC 2020) | Section III, Theorem 3 gives near-optimal finite belief-MDP discretizations under weak continuity and other stated assumptions. The policy is extended from the finite grid to the belief space. [Primary paper](https://arxiv.org/pdf/1710.07009). | A related finite-model approximation. It does not identify the tight $D_e(B)$ law. The present bound tracks the error of a recursively maintained finite predictive register. |
| Kara and Yüksel (arXiv, 2020, JMLR 2022), Demirci, Kara and Yüksel (arXiv, 6 September 2024) | Near-optimal discounted finite-window feedback under filter stability, with refinements in expected Wasserstein and pathwise TV. [2022 paper](https://jmlr.org/papers/v23/20-1152.html), [2024 preprint](https://arxiv.org/abs/2409.04351v1). | Stability of a sliding window differs from a recursive memory cardinality constraint. These sources do not give a matching general cardinality converse. |
| Amato, Bernstein, and Zilberstein (IJCAI 2007) | A QCLP formulation for optimizing a prescribed-size controller using Bellman constraints. [Primary paper](https://ijcai.org/proceedings/2007/389). | Fixed-size policy optimization predates the present work. It does not supply a closed-form bit-versus-value law or a certificate for the specified projective controller. The controller timing assumptions also differ. |
| Ahmad and Yu (arXiv, 28 May 2013) | Bayes-optimal active sensing trades information, delay, response error, and effort in a sequential belief-based policy. [Primary paper](https://arxiv.org/abs/1305.6650). | Controlled sensing is established. The active-probe result here analyzes the specific persistent-rule model with a register cap and an exact high-cost curve. |
| Shannon (1959), Blahut (1972), Kostina and Verdú (2012), Kontoyiannis and Verdú (2014) | Shannon Hamming rate distortion uses a test channel constrained by mutual information. Fixed-blocklength source coding explicitly constrains code size and uses the most probable words in the almost-lossless case. [Shannon's paper](https://gwern.net/doc/cs/algorithm/information/1959-shannon.pdf), [Blahut's paper](https://doi.org/10.1109/TIT.1972.1054855), [Kostina and Verdú](https://authors.library.caltech.edu/records/azxwc-3dx27), [Kontoyiannis and Verdú](https://www.dpmms.cam.ac.uk/~ik355/PAPERS/SVYK-J.pdf). | The top-mass formula is an established single-stage coding quantity. Its use here conditions on the current POMDP observation and connects it to Bellman action regret, while retaining a controller-dependent trajectory law. |
| Charikar, Guha, Tardos, and Shmoys (JCSS, August 2002) | Natural fractional assignment and facility selection in metric $k$-median. [Primary paper](https://people.orie.cornell.edu/shmoys/pdf/kmedian.pdf). | The underlying LP formulation is standard. Its costs here are conditional Bellman action losses and may lack metric structure. Its exact dual is the dual of the fractional relaxation. |

The primary paper is the closest located source for the precise beacon–odometry model, including the unshifted quotient, uniform counting and noiseless equality. The reviewed material did not supply the all-erasure conditional bounds with a single $r$-independent per-erasure shift, the five-position obstruction, or the active-probe family with its stated high-cost formula. This comparison is limited to the sources inspected.

## 4. Search Coverage Summary

The review searched public web indexes and arXiv full-text results on 26 December 2026. The following queries were run, in addition to direct lookups of the pinned source PDFs.

- “Finite-Memory Control of POMDPs” “Kutay” RECAP decision witness
- POMDP bit budget finite memory Hilbert metric projective quantization discounted exact rate distortion finite state controller
- “POMDP” “Hilbert” projective metric belief quantization finite memory nonexpansive
- “POMDP” “active sensing” finite memory exact discounted probe persistent hidden state costly observation renewal
- “POMDP” finite state controller single shot fixed length coding top K list decision witness Bayes error converse
- circularly symmetric unimodal distributions convolution finite cyclic group theorem simple random walks
- POMDP finite-state controller exact discounted bit memory rate distortion predictive quantization projective Hilbert active sensing stopping time
- finite memory control POMDP decision witness quotient propagation erasure cyclic odometry
- Kara Yüksel finite memory POMDP without filter stability general discounted non mixing window Refined Bounds Near Optimality Finite Window Policies arxiv
- “finite blocklength” “fixed length” lossless source coding most probable sequences error probability Kostina Verdu
- POMDP “predictive quantization” Hilbert metric memory 2026 2025 support closed
- “finite-state” “active sensing” POMDP memory capacity controlled observation discounted exact curve 2025 2026
- POMDP fixed memory bits exact performance cardinality converses 2026 “finite-memory” lower bound

The latest pinned source among the question's cited evidence is Kim's 13 December 2026 revision. Checked topical overlaps included discounted and average-cost approximation, Hilbert filtering, finite-window and fixed-size controllers, active sensing, coding limits, and facility location. The search establishes dated overlap and a limited negative finding. A general tight curve for arbitrary discounted POMDPs remains outside the result reviewed here.
