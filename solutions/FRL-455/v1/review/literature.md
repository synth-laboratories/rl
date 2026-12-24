# Literature and novelty audit — FRL-455 v1

**Audit date:** 2026-12-22  
**Question:** FRL-455 v1 (*Can harmonic stochastic approximation match the iterated-logarithm rate?*)  
**Disposition:** **No matching public resolution located as of 2026-12-22.** Independent priority confirmation and direct full-PDF inspection of two concurrent late-2025/2026 anytime-valid preprints (`arXiv:2511.18273`, `arXiv:2610.23570`) remain noted coverage limits below.

---

## 1. Parent paper and exact open question

- **Xinyu Liu, Zixuan Xie, Shangtong Zhang**, *Almost Sure Convergence Rates of Stochastic Approximation and Reinforcement Learning via a Poisson-Moreau Drift*, `arXiv:2605.07104v3` (originally submitted May 2026; revision v3 dated 2026-11-04; accepted at NeurIPS 2026). URL: `https://arxiv.org/pdf/2605.07104v3` (archived SHA-256 `2c9065912e6957a144b42418cabd200b3cc7b215ac5442f09100f1559cc0688d`).
- **Closest theorem:** Theorem 1 (p. 4). Under the same arbitrary-norm $\kappa$-contraction and uniform Poisson-solution assumptions with harmonic step size $\alpha_n = a/(n+1)$ and $2a(1-\kappa) > 1$, the authors prove $n^\zeta \|\theta_n - \theta_*\|^2 \to 0$ almost surely for every $\zeta \in (0, 1)$.
- **Explicit open question (Section 6 / Discussion, second open question, p. 10 of v1 and retained in v3):**
  > *"Second, although our almost sure rates are sharper than Qian et al. [2024], they are still not tight. It is not clear to us whether we can fully match the $O(n^{-1}\log\log n)$ rate given by the law of the iterated logarithm."*
- **Version and citation check (as of 2026-12-22):** `v3` (November 2026) is the latest arXiv version; no `v4`, erratum, or citing paper resolving this open question was located.

---

## 2. Closest prior and concurrent results (and exact assumption mismatches)

| Reference | URL / Identifier | Closest Theorem / Remark | Exact Mismatch vs. FRL-455 v1 |
| --- | --- | --- | --- |
| **Liu, Xie, Zhang (2026)** | `https://arxiv.org/pdf/2605.07104v3` (NeurIPS 2026) | Theorem 1 (p. 4), Section 6 (p. 10) | Proves only $o(n^{-\zeta})$ a.s. for $\zeta < 1$; explicitly leaves $O(\log\log n / n)$ open. |
| **Agrawal, Maguluri, Zubeldia (2026)** | `https://arxiv.org/abs/2605.20999` (May 2026) | Theorem 2.1 Part 1 & Remark 3 (p. 11) | (i) Maximal concentration bound is $O(\log k / k)$, **not** $O(\log\log k / k)$ — Remark 3 explicitly notes the $\log k$ vs. $\log\log k$ looseness; (ii) assumes a **finite-state** Markovian component plus martingale difference and an auxiliary projected algorithm, whereas FRL-455 allows an arbitrary measurable state space and unprojected iterates. |
| **Chen, Feng, Wang (2025/2026)** | `https://arxiv.org/pdf/2508.20823v2` (rev. 2026-03-18) | Main theorem & Appendix Assumption 3, Lemma 6, concluding paragraph (pp. 11–12) | Achieves uniform-in-time $(\log\log k + \log(1/\beta))/k$ via conditional MGF supermartingales and dyadic Ville inequalities, but requires: (i) **Euclidean** ($\ell_2$) strong convexity / PL / contraction geometry (not arbitrary nonsmooth norms), (ii) **conditionally centered uniformly sub-Gaussian** martingale-difference noise (no Markovian Poisson bias or Lipschitz state-dependent noise growth $L_H > 0$), and (iii) a selected harmonic gain rather than every $a > 0$ with $2a(1-\kappa) > 1$. |
| **Qian, Xie, Liu, Zhang (2026)** | `https://www.jmlr.org/papers/volume27/24-2075/24-2075.pdf` (*JMLR* 27, 2026; `arXiv:2411.13711`) | Theorem 3 (p. 6) | (i) Requires **geometric mixing** of the Markov chain (stronger than the uniform Poisson equation); (ii) for harmonic steps, yields stretched-logarithmic / sub-LIL rates rather than $O(\log\log n / n)$. |
| **Tadić (2002, 2004)** | `https://skoge.folk.ntnu.no/prost/proceedings/ifac2002/data/content/02523/2523.pdf` (IFAC 2002); *IEEE Trans. Inform. Theory* (2004) | Theorem 1 (IFAC 2002, p. 3) | Restricted to **linear** stochastic approximation and discounted linear TD (relying on explicit linear product recursions and recurrence/moment/gain conditions); excludes nonlinear, possibly nonsmooth contractive operators $T$ and arbitrary contraction norms. |
| **Pelletier (1998); Mokkadem & Pelletier (2006)** | *Stochastic Processes Appl.* 78(2):217–244 (1998); *Ann. Appl. Probab.* (2006) | Main LIL & compact LIL theorems | Require **local smoothness / differentiability** ($C^2$ or locally linearizable mean field around $\theta_*$ with a Hurwitz Jacobian), Euclidean geometry, and martingale-difference noise; do not cover nonsmooth nonlinear contractions (e.g., max-norm Bellman operators with tied actions) or general Markovian Poisson noise without linearization. |
| **Fort (2015)** | *ESAIM: Probab. Stat.* (controlled Markov SA CLT) | CLT & stability theorems | Establishes central limit theorems and stability for controlled Markov chains under smoothness/Lyapunov assumptions; does not give an arbitrary-norm nonsmooth almost-sure $O(\log\log n / n)$ LIL rate. |
| **Chen, Maguluri, Shakkottai, Shanmugam (2020)** | `https://arxiv.org/abs/2002.00874` (NeurIPS 2020) | Finite-sample Moreau-envelope SA theorems | Uses generalized Moreau envelopes for arbitrary-norm contractions, but bounds **expected mean-squared error** $\mathbb{E}[\|\theta_n - \theta_*\|^2]$ at fixed time $n$, not almost-sure trajectory-wise $O(\log\log n / n)$ fluctuations. |
| **Durmus, Moulines, Naumov, Samsonov; Mou et al.** | Non-asymptotic Markovian LSA / averaging literature (2021–2026) | High-probability LSA & Polyak–Ruppert CLT bounds | Focused on **linear** stochastic approximation, Euclidean geometry, geometric mixing, or Polyak–Ruppert averaged iterates rather than unaveraged nonlinear nonsmooth contractive SA in arbitrary norms. |
| **Pham, Rinaldo, Sarkar (2025)** | `https://arxiv.org/abs/2511.18273` (Nov 2025) | Quantitative Robbins–Siegmund time-uniform concentration bounds | Targets SGD, Oja's algorithm, and recursive algorithms satisfying martingale / almost-supermartingale noise conditions without Markovian Poisson bias or arbitrary non-Euclidean Moreau smoothing. *(Access note: verified via arXiv abstract and indexed summaries; full appendix text not directly fetched.)* |
| **Bonnerjee & Ramdas (2026)** | `https://arxiv.org/abs/2610.23570` (Oct 16, 2026; rev. Oct 30, 2026) | General data-adaptive anytime-valid envelope framework; Sections 10.2 (TD) and 10.4 (Q-learning) | Constructs data-adaptive anytime-valid boundaries using one-step recursions plus a strongly adapted sub-$\psi$ statistical module for predictably weighted noise sums, rather than proving a universal almost-sure deterministic $O(\log\log n / n)$ upper bound for arbitrary-norm nonlinear nonsmooth SA under general measurable-space Markovian Poisson noise for all $2a(1-\kappa) > 1$. *(Access note: verified via arXiv abstract and indexed section summaries; direct PDF inspection of Sections 10.2 and 10.4 is recommended before public priority claims.)* |
| **Bonnerjee, Lou, Wu (2026)** | `https://arxiv.org/abs/2604.04218` (Apr 2026) | Asymptotic theory & Gaussian approximations for Q-learning | Uses horizon-dependent LD2Z / PD2Z-$\nu$ step sizes $\eta_{t,n} = \eta(1-t/n)^\nu$ and tail Polyak–Ruppert averaging, not unaveraged harmonic steps $\alpha_n = a/(n+1)$ on general contractive SA. |

---

## 3. Methodological attribution

Our proof of FRL-455 v1 synthesizes three known analytical themes into a self-contained end-to-end argument:
1. **Moreau-envelope smoothing of arbitrary norms** (cf. Chen, Maguluri, Shakkottai, Shanmugam 2020; Liu, Xie, Zhang 2026), tuned explicitly via $\mu = \frac{(\kappa_*/\kappa)^2 - 1}{u^2}$ so that the strict gain margin $2a(1-\kappa) > 1$ survives as $c = 2a(1-\kappa\sqrt{1+u^2\mu}) > 1$.
2. **Perturbed-iterate Poisson reduction** $z_n = (\theta_n - \theta_*) + \alpha_n H_{\theta_n}(Y_n)$, converting general measurable-space Markovian noise directly into a bounded martingale difference plus an $O(\alpha_n^2(1+\|z_n\|))$ remainder without any topological or mixing assumptions.
3. **Conditional MGF supermartingale + dyadic-block Ville maximal inequality** (sharing the core exponential-supermartingale / dyadic-Ville mechanism of Chen, Feng, Wang 2025/2026), paired here with **zero-absorbing localization** $\widetilde{V}_n = V_n \mathbf{1}_{\{\tau_m > n\}}$ so that Lipschitz state-dependent Markov noise ($L_H > 0$) remains bounded by $\frac{B}{n+1}\sqrt{\widetilde{V}_n}$ and yields exact linear cancellation in the Hoeffding exponent for every $2a(1-\kappa) > 1$.

We make no claim that individual building blocks (Moreau envelopes, Poisson corrections, or dyadic Ville inequalities) are new in isolation; the contribution is resolving the full open question of Liu, Xie, and Zhang (2026, Section 6) in the generality frozen in FRL-455 v1, with a complete machine-checked Lean 4 proof.

---

## 4. Public AI claims and formal-proof registry check

As of 2026-12-22, web searches across arXiv, GitHub, Lean/Mathlib, Hexagon, We-Solve, and MathAudit located no public resolution or formal proof of FRL-455 / `arXiv:2605.07104` Section 6's iterated-logarithm open question.

---

## 5. Complete search log (all executed on 2026-12-22)

1. `"2605.07104" OR "Almost Sure Convergence Rates of Stochastic Approximation and Reinforcement Learning via a Poisson-Moreau Drift"` — confirmed Liu, Xie, Zhang (`arXiv:2605.07104`, NeurIPS 2026), Theorem 1 rate $o(n^{-\zeta})$ for $\zeta < \min\{1, 2(1-\kappa)\alpha\}$.
2. `"2605.20999" stochastic approximation OR iterated logarithm OR Remark 3` — broad check; followed up with targeted query below.
3. `"2508.20823" "Revisiting Stochastic Gradient Descent for Strongly Convex Objectives" iterated logarithm` — confirmed Chen, Feng, Wang (`arXiv:2508.20823`), uniform-in-time $(\log\log k + \log(1/\beta))/k$ for strongly convex / PL SGD and Euclidean additive-noise SA.
4. `"law of the iterated logarithm" "stochastic approximation" Markovian OR contractive OR "Moreau" 2025 OR 2026` — surfaced NeurIPS 2026 acceptance of Liu–Xie–Zhang and adjacent 2025–2026 non-smooth/contractive SA works; no exact resolution.
5. `"Shangtong Zhang" "Poisson-Moreau" OR "iterated logarithm" OR "almost sure convergence rates" 2026` — confirmed no follow-up by Zhang's group closing the LIL rate.
6. `"Pelletier" 1998 "almost sure asymptotic behaviour of stochastic algorithms" "iterated logarithm"` — confirmed Pelletier (1998) *SPA* 78(2):217–244 (smooth/Euclidean/martingale LIL).
7. `"Agrawal" "Remark 3" "stochastic approximation" OR "iterated logarithm" 2026` — identified Agrawal, Maguluri, Zubeldia (`arXiv:2605.20999`).
8. `site:arxiv.org "2605.20999" OR "2605.07104v3" OR "2605.07104v4"` — confirmed `2605.20999` title/authors and `2605.07104` up to v3.
9. `"Zaiwei Chen" "Maguluri" "almost sure" OR "Moreau" "stochastic approximation"` — confirmed Chen–Maguluri–Shakkottai–Shanmugam (NeurIPS 2020, `arXiv:2002.00874`) finite-sample expectation bounds.
10. `"Mokkadem" "Pelletier" OR "Gersende Fort" "iterated logarithm" "stochastic approximation" Markovian` — confirmed Mokkadem–Pelletier (smooth/two-time-scale LIL) and Fort (controlled Markov chain CLTs).
11. `"Qian" "Xie" "Liu" "Zhang" "Almost Sure Convergence Rates and Concentration of Stochastic Approximation" JMLR 2026` — confirmed JMLR Vol. 27 (2026), `arXiv:2411.13711`, geometric mixing + stretched-log rates.
12. `"Tadic" "Almost Sure Rate of Convergence of Temporal-Difference Learning" OR "iterated logarithm" "temporal difference"` — confirmed Tadić (IFAC 2002; IEEE TIT 2004) linear SA / linear TD LIL rates.
13. `"2605.07104" "Section 6" OR "open question" OR "iterated logarithm" OR "v3" OR "v4"` — confirmed v3 (Nov 2026) is latest version.
14. `"2605.20999" "Concentration of General Stochastic Approximation" "Remark 3" OR "iterated logarithm" OR "log log"` — retrieved verbatim text of Remark 3 confirming $O(\log k / k)$ upper bound vs. $O(\log\log k / k)$ LIL benchmark.
15. `"2508.20823" "Lemma 6" OR "Assumption 3" OR "Markovian" OR "contractive"` — confirmed `arXiv:2508.20823` scope (strongly convex / PL / Euclidean contractive SA with additive/sub-Gaussian noise).
16. `"iterated logarithm" "stochastic approximation" "arbitrary norm" OR "Moreau envelope" OR "Q-learning" 2025 OR 2026` — no resolution of FRL-455 found.
17. `"Durmus" OR "Samsonov" OR "Mou" "iterated logarithm" "stochastic approximation" Markovian` — confirmed LSA / Polyak–Ruppert averaging / non-asymptotic concentration scope.
18. `("FRL-455" OR "2605.07104" OR "Poisson-Moreau") (Lean OR "We-Solve" OR "MathAudit" OR "Hexagon" OR "github.com")` — no public formalization or AI-claim record found.
19. `"Poisson-Moreau" OR "Almost Sure Convergence Rates of Stochastic Approximation and Reinforcement Learning via a Poisson-Moreau Drift" citing OR cited OR "follow-up" 2026` — no citing paper resolving Section 6 LIL found.
20. `"log log n / n" OR "log log k / k" "stochastic approximation" "Markovian" 2026` — no matching resolution found.
21. `"time-uniform" OR "uniform-in-time" "iterated logarithm" "stochastic approximation" OR "Q-learning" OR "TD learning" 2025 OR 2026` — surfaced Pham–Rinaldo–Sarkar (Nov 2025) and Bonnerjee–Ramdas (Oct 2026).
22. `"2508.20823" cited OR citing OR "v3" OR "Markovian" 2026` — confirmed no Markovian/arbitrary-norm extension of `2508.20823` indexed.
23. `"Shangtong Zhang" "2026" arXiv stochastic approximation OR reinforcement learning` — checked Zhang's 2026 corpus (`2605.31172`, `2411.13711`, `2409.19546`, `2401.07844`, `2605.07104`); none resolves the LIL question.
24. `"Pham" "Rinaldo" "Sarkar" "time-uniform" OR "Robbins-Siegmund" 2025 OR 2026` — identified `arXiv:2511.18273` (*Time-uniform concentration bounds for iterative algorithms*, Nov 2025).
25. `"A general recipe for data-adaptive anytime-valid envelopes for iterative algorithms"` — identified Bonnerjee & Ramdas (`arXiv:2610.23570`, Oct 2026).
26. `"Agrawal" "Maguluri" "Zubeldia" "2605.20999" Theorem 2.1 OR "arbitrary norm" OR "Moreau"` — confirmed finite-state Markovian + martingale-difference noise and projected auxiliary algorithm.
27. `"Almost Sure Convergence Rates of Stochastic Approximation and Reinforcement Learning via a Poisson-Moreau Drift" openreview OR neurips 2026` — confirmed NeurIPS 2026 poster acceptance.
28. `"Q-learning" "law of the iterated logarithm" OR "LD2Z" OR "iterated logarithm" 2025 OR 2026` — surfaced Bonnerjee, Lou, Wu (`arXiv:2604.04218`, LD2Z/PD2Z-$\nu$ Q-learning).
29. `"Gersende Fort" "iterated logarithm" OR "almost sure" "stochastic approximation" "Markov"` — confirmed CLT / almost-sure convergence scope.
30. `"2610.23570" "Q-learning" "TD" OR "temporal difference" OR "strongly adapted"` (domain `arxiv.org`) — confirmed Oct 2026 dates and Sections 10.2 (TD) / 10.4 (Q-learning) via strongly adapted sub-$\psi$ processes.
31. `"2605.07104v3" "iterated logarithm" OR "open" OR "Section 6"` (domain `arxiv.org`) — retrieved verbatim open-question quote confirming v3 leaves $O(n^{-1}\log\log n)$ unresolved.
32. `"2605.20999" "Theorem 2.1" OR "Remark 3" OR "Moreau" OR "Markovian"` (domain `arxiv.org`) — confirmed abstract details (finite-state Markovian + martingale difference, Poisson-MGF Lyapunov function, auxiliary projected algorithm).
33. `"2610.23570" "10.2" OR "10.4" OR "Q-learning" OR "Markov" OR "i.i.d." OR "generative"` and `"2610.23570" "strongly adapted" "sub-" OR "Section 10.4" ...` (domain `arxiv.org`) — confirmed Section 10.4 uses strongly adapted sub-$\psi$ module; recorded direct-PDF access limit.
34. `"2511.18273" "stochastic approximation" OR "Markov" OR "i.i.d." OR "martingale" OR "log log"` and `"2511.18273" "Theorem" "log" "step" OR "martingale" OR "Oja"` (domain `arxiv.org`) — confirmed quantitative Robbins–Siegmund scope for SGD/Oja/SA; recorded direct-PDF access limit.

---

## 6. Limitations of this audit

- Search coverage runs through 2026-12-22; very recent preprints, private drafts, conference workshops not yet indexed, or unpublished notes can escape web search.
- Direct full-PDF download was not available inside the sandbox for `arXiv:2511.18273` and `arXiv:2610.23570`; our mismatch analysis for those two concurrent preprints relies on indexed arXiv abstracts and section summaries. Human editorial inspection of Sections 10.2 and 10.4 of `arXiv:2610.23570` is recommended before any public priority claim.
- Independent priority confirmation and human technical review remain pending.
