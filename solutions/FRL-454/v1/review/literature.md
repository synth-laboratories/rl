# Literature and Novelty Audit — FRL-454 v1

**Audit date:** 2026-12-22  
**Question:** FRL-454 v1 (*Do TD-learned features converge to the leading transition subspace?*)  
**Audit verdict:** **No prior resolution located as of 2026-12-22.** None of the parent paper, later revisions, author thesis/follow-ups, citing papers, Oja-flow literature, neural TD feature-evolution papers, or public formal-proof / AI-claim records through December 2026 proves or disproves global almost-everywhere convergence of the exact continuous-time LSTD representation ODE $\dot{\Phi} = -2\Xi(L\Phi W(\Phi) - I_n)W(\Phi)^T$ under Assumption 1 for general real-diagonalizable transition matrices with a strict spectral gap.

---

## 1. Attribution and Provenance of the Question

- **Original research direction:** Charline Le Lan, Stephen Tu, Mark Rowland, Anna Harutyunyan, Rishabh Agarwal, Marc G. Bellemare, and Will Dabney, *Bootstrapped Representations in Reinforcement Learning*, ICML 2023 (PMLR 202:18686–18713; first public preprint arXiv:2306.10171v1, June 16, 2023), Section 3, Eq. (2), Assumption 1, Theorem 1, and discussion on pp. 4–5 (with informal convergence remark in the introduction, p. 2).
- **Editorial specification:** The archived question FRL-454 v1 sharpens the authors' convergence-or-divergence discussion after Theorem 1 into a concrete universal claim by fixing uniform state weighting $\Xi = I_n / n$, identity auxiliary cumulants $G = I_n$, real diagonalizability with a strict gap $\lambda_d > \lambda_{d+1}$, Assumption 1 ($\Phi^T \Xi L \Phi$ invertible for all full-column-rank $\Phi$), Lebesgue-almost-every full-column-rank initialization, and Euclidean orthogonal projector convergence $\|\Pi_{\operatorname{col}(\Phi(t))} - \Pi_U\|_{\mathrm{op}} \to 0$.

---

## 2. Closest Prior Results and Exact Assumption / Quantifier Mismatches

### 2.1 Parent paper and author thesis

1. **Le Lan, Tu, Rowland, Harutyunyan, Agarwal, Bellemare, and Dabney (ICML 2023 / arXiv:2306.10171v1)** — [*Bootstrapped Representations in Reinforcement Learning*](https://proceedings.mlr.press/v202/le-lan23a/le-lan23a.pdf#page=4) ([preprint](https://arxiv.org/pdf/2306.10171v1#page=4)).
   - **Closest results:** Lemma 1, Corollary 1, and Theorem 1 (p. 4; proofs in Appendix C, pp. 17–20).
   - **What is proved:** Full-column-rank stationary representations correspond to $d$-dimensional $P$-invariant subspaces, and any non-leading critical point **whose columns are eigenvectors of $P$** ($\Phi = [v_{i_1}, \dots, v_{i_d}]$ containing at least one eigenvector outside the top-$d$ eigenspace) is linearly unstable under the continuous-time TD representation ODE.
   - **Exact mismatch:** Theorem 1 analyzes local linearization *only* at eigenvector bases $\Phi = [v_{i_1}, \dots, v_{i_d}]$, and the authors explicitly note after Theorem 1 (pp. 4–5) that global trajectory convergence versus divergence lies outside the theorem. Because the ODE conserves the feature Gram matrix $\Phi(t)^T \Phi(t) = M_0$, changing the basis of the *same* non-leading invariant subspace $V$ changes $M_0$ and alters the normal linearization $\frac{2}{3}(B B^T)^{-1} A_V^T$. In our $(3, 2)$ counterexample, Theorem 1's instability holds verbatim at the eigenvector basis $[v_3, v_2 / 20]$ (eigenvalues $+1.4484, +0.1889$), yet an orthonormal (or near-orthonormal) basis of the *exact same subspace $V$* has eigenvalues $-0.2426 \pm 0.4337i$ and attracts an open set of strictly positive 6D Lebesgue measure. No erratum or arXiv v2 revision resolving this gap was found.

2. **Charline Le Lan (2023 DPhil thesis, University of Oxford)** — *Understanding representation learning for deep reinforcement learning* (ORA / University of Oxford, 2023; supervised by Yee Whye Teh, Marc Bellemare, and Shimon Whiteson).
   - **Closest material:** Integrates the bootstrapped-representations analysis (ICML 2023) and generalization analysis (AISTATS 2022).
   - **Exact mismatch:** Contains no new global convergence proof or non-leading attractor counterexample beyond Theorem 1 of the ICML 2023 paper.

### 2.2 Closely related TD and self-predictive representation dynamics

3. **Tang and Munos (ICML 2023, PMLR 202)** — [*Towards a Better Understanding of Representation Dynamics under TD-learning*](https://proceedings.mlr.press/v202/tang23g/tang23g.pdf#page=5).
   - **Closest results:** Eq. (9) and Lemma 7 (p. 5: preservation of the feature Gram matrix / column orthonormality along two-timescale continuous-time TD trajectories); Theorem 8 and Corollary 9 (p. 6: monotonic ascent on a spectral trace objective away from equilibrium).
   - **Exact mismatch:** Theorem 8 and Corollary 9 assume a **symmetric (reversible) transition matrix $P = P^T$** and identity reward covariance $R_\pi R_\pi^T = I$. In the symmetric case the upper-triangular Schur coupling $\alpha$ vanishes, so $\operatorname{tr}(A_V^T) > 0$ always and our counterexample mechanism is excluded. For general non-symmetric real-diagonalizable $P$, Tang and Munos do not prove convergence or exhibit an attracting non-leading subspace.

4. **Tang, Guo, Richemond, Pires, Chandak, Munos, Rowland, Azar, Le Lan, Lyle, György, Thakoor, Dabney, Valko, and Piot (ICML 2023)** — [*Understanding Self-Predictive Learning for Reinforcement Learning*](https://proceedings.mlr.press/v202/tang23a/tang23a.pdf).
   - **Closest results:** Continuous-time ODE analysis of BYOL/SPR-style self-predictive representation learning with stop-gradient and faster predictor dynamics, connected to spectral decomposition of asymmetric transition matrices.
   - **Exact mismatch:** Uses a self-predictive stop-gradient regression update rather than the exact LSTD oblique-projection head $W(\Phi) = (\Phi^T \Xi L \Phi)^{-1} \Phi^T \Xi$ of Eq. (1).

5. **Lyle, Rowland, Ostrovski, and Dabney (AISTATS 2021, PMLR 130)** — [*On the Effect of Auxiliary Tasks on Representation Dynamics*](https://proceedings.mlr.press/v130/lyle21a/lyle21a.pdf#page=6).
   - **Closest results:** Theorem 4.3 and Corollary 4.4 (p. 6).
   - **Exact mismatch:** Analyzes a many-task limit with **fixed random linear prediction heads**, yielding a resolvent covariance formula, rather than the adapting exact LSTD head $W(\Phi)$.

6. **Ghosh and Bellemare (ICML 2020, PMLR 119)** — [*Representations for Stable Off-Policy Reinforcement Learning*](https://proceedings.mlr.press/v119/ghosh20a/ghosh20a.pdf).
   - **Closest results:** Stability of off-policy TD value estimation for fixed transition-based representations (proto-value functions, Schur bases, Krylov subspaces).
   - **Exact mismatch:** Analyzes stability of the *linear value weights* for a fixed representation (or SGD toward constructed stable bases), not the continuous-time feature ODE $\dot{\Phi} = -2\Xi(L\Phi W(\Phi) - I_n)W(\Phi)^T$.

7. **Le Lan, Greaves, Farebrother, Rowland, Pedregosa, Agarwal, and Bellemare (AISTATS 2023, PMLR 206)** — [*A Novel Stochastic Gradient Descent Algorithm for Learning Principal Subspaces*](https://proceedings.mlr.press/v206/le-lan23a/le-lan23a.pdf).
   - **Closest results:** Sample-based streaming SGD for principal subspaces.
   - **Exact mismatch:** Targets symmetric PCA/SVD principal subspaces rather than bootstrapped non-symmetric LSTD representation dynamics.

8. **Li, Zhang, Zou, and Zhang (arXiv:2611.04158, November 2026)** — [*On the Feature Evolution of Temporal Difference Learning*](https://arxiv.org/abs/2611.04158).
   - **Closest results:** Theorem 5.2 (feature acquisition at an initial TD update) and coupled finite-sample prediction-risk bounds for finite-width two-layer ReLU critics under discrete semi-gradient TD updates.
   - **Exact mismatch:** Studies discrete coupled updates of a nonlinear two-layer ReLU neural network on structured MDP families, not the exact tabular continuous-time LSTD representation ODE of FRL-454.

### 2.3 Non-symmetric subspace / Oja flows

9. **Tsuzuki and Ohki (arXiv:2510.00801v1–v3, October–November 2025 / 2026)** — [*Global Convergence of Oja's Component Flow for General Square Matrices and Its Applications*](https://arxiv.org/pdf/2510.00801v2#page=7) ([abstract](https://arxiv.org/abs/2510.00801)).
   - **Closest results:** Theorem 12 and Eq. (9) (pp. 6–7), proving global exponential convergence from almost every orthonormal initial frame on the Stiefel manifold to the leading invariant subspace of a general non-symmetric square matrix under a real-part spectral gap.
   - **Exact mismatch:** Analyzes the standard Oja flow $\dot{Q} = -(I_n - Q Q^T) L Q$ without state-dependent preconditioning. On the Stiefel manifold ($\Phi^T \Phi = I_d$), the exact LSTD TD ODE (1) equals $\dot{Q} = -\frac{2}{n}(I_n - Q Q^T) L Q (Q^T L Q)^{-1} (Q^T L Q)^{-T}$. The extra state-dependent factor $(Q^T L Q)^{-1}(Q^T L Q)^{-T}$ changes the normal linearization at a non-leading invariant subspace $V$ from $L_{11} - \mu_1 I_2$ (always repelling under a spectral gap) to $L_{11}^{-1}(I_2 - \mu_1 L_{11}^{-T})$, whose trace flips strictly negative under sufficiently strong non-normal Schur coupling $\alpha$.

---

## 3. Search Log (Conducted 2026-12-22)

| # | Date | Query | Scope / Sources Inspected | Outcome |
|---|---|---|---|---|
| 1 | 2026-12-22 | `"Bootstrapped Representations in Reinforcement Learning" "Le Lan" "Theorem 1" OR "arXiv:2306.10171"` | arXiv:2306.10171, PMLR v202 (`le-lan23a`), OpenReview | Confirmed Theorem 1 covers eigenvector-basis critical points; no later erratum or global theorem. |
| 2 | 2026-12-22 | `"Bootstrapped Representations in Reinforcement Learning" citing OR "cited by" "subspace" OR "converge" OR "counterexample" 2024 OR 2025 OR 2026` | PMLR, arXiv, Semantic Scholar | No citing paper resolving global convergence or reporting a non-leading attractor. |
| 3 | 2026-12-22 | `"Towards a Better Understanding of Representation Dynamics under TD-learning" "Tang" "Munos" non-symmetric OR asymmetric OR convergence 2024 OR 2025 OR 2026` | PMLR v202 (`tang23g`), arXiv | Confirmed convergence proof restricted to reversible/symmetric transitions. |
| 4 | 2026-12-22 | `"Charline Le Lan" thesis OR dissertation OR "bootstrapped representations" "invariant subspace"` | PMLR, arXiv | Located ICML 2023 work; no separate resolution. |
| 5 | 2026-12-22 | `"2510.00801" OR "Global Convergence of Oja's Component Flow for General Square Matrices" "Tsuzuki" "Ohki"` | arXiv:2510.00801, ResearchGate | Confirmed standard Oja flow only (no LSTD head preconditioning). |
| 6 | 2026-12-22 | `"TD representation" OR "representation dynamics" "non-reversible" OR "non-symmetric" OR "non-normal" "subspace" "converge" 2024 OR 2025 OR 2026` | arXiv | General non-reversible TD dynamics discussion; no resolution of FRL-454 ODE. |
| 7 | 2026-12-22 | `"Le Lan" "2306.10171" OR "le-lan23a" "unstable" OR "saddle" OR "converge" OR "diverge" "Appendix C"` | arXiv, PMLR v202 | Confirmed Appendix C proves oblique-projection stationarity and eigenvector-basis instability only. |
| 8 | 2026-12-22 | `"Representations for Stable Off-Policy Reinforcement Learning" "Ghosh" "Bellemare" OR "On the Effect of Auxiliary Tasks on Representation Dynamics" "Lyle"` | PMLR v119, PMLR v130, arXiv | Confirmed fixed-representation / fixed-random-head scope mismatch. |
| 9 | 2026-12-22 | `"Charline Le Lan" "DPhil" OR "PhD thesis" OR "Oxford" "Bootstrapped" OR "Representation" 2023 OR 2024 OR 2025` | Oxford ORA (`ox.ac.uk`), Google Scholar | Located 2023 Oxford DPhil thesis (*Understanding representation learning for deep reinforcement learning*); no new global convergence resolution. |
| 10 | 2026-12-22 | `"Tang" "Munos" "Understanding Self-Predictive" OR "Representation Dynamics under TD" "non-symmetric" OR "Gram matrix" OR "counterexample" 2023 OR 2024 OR 2025 OR 2026` | PMLR v202, arXiv, Oxford ORA | Confirmed asymmetry breaks monotonic decrease in Tang–Munos; no attracting non-leading LSTD counterexample. |
| 11 | 2026-12-22 | `"LSTD" "representation" "ODE" OR "continuous-time" "invariant subspace" "attracting" OR "stable" OR "non-leading" OR "fails to converge"` | Web / academic indices | No paper matching the exact LSTD feature-learning ODE. |
| 12 | 2026-12-22 | `"le-lan23a" OR "2306.10171" "erratum" OR "correction" OR "v2" OR "counterexample" OR "Gram" OR "orthonormal"` | Web | No erratum, v2, or counterexample found. |
| 13 | 2026-12-22 | `"temporal difference" "representation dynamics" "global convergence" OR "non-convergence" OR "spurious" "eigenvector" OR "subspace" 2024 OR 2025 OR 2026` | arXiv | Surfaced Li et al. (Nov 2026, arXiv:2611.04158) on ReLU critic feature evolution; checked separately below. |
| 14 | 2026-12-22 | `"On the Feature Evolution of Temporal Difference Learning" authors arxiv year theorem` | arXiv:2611.04158 | Confirmed two-layer ReLU discrete TD setup (Li, Zhang, Zou, Zhang, Nov 2026); distinct model from FRL-454. |
| 15 | 2026-12-22 | `"Bootstrapped Representations in Reinforcement Learning" "Le Lan"` (domains: `arxiv.org`, `openreview.net`) | arXiv, OpenReview (ICML 2023 & ICLR 2023 RRL workshop) | Confirmed v1 preprint and ICML 2023 proceedings match archived source. |
| 16 | 2026-12-22 | `"Charline Le Lan" 2024 2025 2026 reinforcement learning representation` | DBLP, PMLR, arXiv, ResearchGate | Checked author's 2023–2026 trajectory (AISTATS 2023 principal subspaces, ICML 2024 online preference optimization, Gemini/Gemma); no follow-up resolving FRL-454. |
| 17 | 2026-12-22 | `"Yunhao Tang" "Remi Munos" 2024 2025 2026 representation dynamics TD` & `"Mark Rowland" "Will Dabney" "bootstrapped" OR "representation dynamics" 2024 2025 2026` | PMLR, arXiv, OpenReview | No 2024–2026 coauthor follow-up resolving the non-symmetric LSTD ODE. |
| 18 | 2026-12-22 | `"Oja" "non-symmetric" OR "non-normal" "invariant subspace" "attracting" OR "convergence" 2024 2025 2026` & `"2510.00801" "v2" OR "v3" "Theorem 12" "Tsuzuki" "Ohki"` | arXiv:2510.00801v1–v3 | Confirmed Theorem 12 applies to unpreconditioned Oja flow on the Stiefel manifold. |
| 19 | 2026-12-22 | `"Understanding Self-Predictive Learning for Reinforcement Learning" "Tang" "Le Lan" "invariant subspace" OR "ODE" OR "asymmetric"` | PMLR v202, arXiv | Confirmed stop-gradient self-predictive ODE, distinct from LSTD head. |
| 20 | 2026-12-22 | `"Bootstrapped Representations in Reinforcement Learning" "Assumption 1" OR "LSTD" OR "stationary points" OR "unstable"` & `"tang23g" "Lemma 7" "Theorem 8" "Gram"` | PMLR v202, arXiv | Verified exact correspondence of Assumption 1, Theorem 1, and Tang–Munos Lemma 7 / Theorem 8. |
| 21 | 2026-12-22 | `"frontierrltheory.com" "frl-454"` & `"MathAudit" OR "We-Solve" OR "Lean 4" "Bootstrapped Representations" OR "TD representation" OR "Oja flow"` | Public web / formal-proof and AI-claim indices | No prior public resolution, AI-assisted claim, or Lean 4 formalization located. |

---

## 4. Access Gaps and Priority Caveats

- Direct full-text inspection of Charline Le Lan's 2023 Oxford DPhil thesis PDF and of every citing workshop paper or unindexed technical report from late 2026 was limited to indexed summaries and bibliographic records.
- As with any literature search, unindexed preprints, private notes, workshop discussions, or papers using wholly independent terminology can escape search. We report **no matching resolution located as of 2026-12-22**; independent priority confirmation and human technical review remain pending.
