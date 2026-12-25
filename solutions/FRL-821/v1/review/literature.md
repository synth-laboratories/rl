# Literature and Novelty Review · FRL-821

**Audit Date:** `2026-12-25`  
**Status:** **No matching prior resolution located as of 2026-12-25.** *Human technical review is pending; no priority claim is made.*

---

## 1. Primary Sources and Exact Open Questions

1. **Lin Xiao (2022)**, *On the Convergence Rates of Policy Gradient Methods*, *Journal of Machine Learning Research* 23(282):1–36, 2022 (`arXiv:2201.07443v2`, 6 March 2022; first posted 19 January 2022), Section 3.1 (pp. 10–13, Eqs. (27)–(31), Definition 3, Eq. (34)), Section 6 (p. 30), and Appendix A.2 (Definition 16 and Eqs. (75)–(77), pp. 31–32).
   - **What it proves:** Develops a general non-convex composite optimization framework for projected policy gradient (PPG) and policy mirror descent (PMD) under weak and strong gradient-mapping domination. Proves $O(1/T)$ sublinear convergence for PPG under weak gradient-mapping domination (applied to tabular discounted MDPs) and linear convergence under strong gradient-mapping domination (Definition 16, Eq. (75)): $\frac{1}{2}\|G_L(x)\|_2^2 \ge \mu_{\mathrm{GM}}(F(x^+) - F^\star)$.
   - **Open conjecture (`FRL-821`, Part I):** In Appendix A.2 (p. 32), Xiao observes that Karimi–Nutini–Schmidt's proximal Polyak–Łojasiewicz condition $\frac{1}{2}P_L(x) \ge \mu_{\mathrm{PL}}(F(x) - F^\star)$ (Eq. (77)) and his strong gradient-mapping domination (Eq. (75)) select alternating pairs in the four-term interlacing chain $\frac{1}{2}P_L(x) \ge \frac{1}{2}\|G_L(x)\|_2^2$ and $F(x) - F^\star \ge F(x^+) - F^\star$ (noting that Karimi et al. 2016 already proved equivalence between proximal-PL and $\mathrm{KL}_{1/2}$). Xiao explicitly conjectures that proximal-PL and strong gradient-mapping domination imply each other.

2. **Jalaj Bhandari and Daniel Russo (2024)**, *Global Optimality Guarantees for Policy Gradient Methods*, *Operations Research* 72(5):1906–1927, 2024 (`arXiv:1906.01786v3`, 20 June 2022; first posted 4 June 2019), Section 5.1–5.4 (Theorems 2–3, pp. 14–18), Example 8 (inventory control, pp. 23–24), Appendix D.1–D.2 (pp. 38–42), and Appendix E.6 (pp. 52–53).
   - **What it proves:** Connects policy gradient landscapes to single-period weighted policy iteration subproblems. Under closure under policy improvement (Condition 1) and stagewise gradient dominance (Condition 2.B), Theorem 2 establishes global $(C, \mu)$-gradient dominance for discounted infinite-horizon MDPs with a $(1-\gamma)^{-1}$ factor. For layered finite-horizon MDPs with non-stationary product policy classes $\Pi_\Theta = \Pi_{\Theta_1} \times \cdots \times \Pi_{\Theta_H}$ without closure under policy improvement (requiring only $\pi^\star \in \Pi_\Theta$ and regularity of the Bellman subproblem at $J^\star$), Theorem 3 proves qualitatively that every stationary point is globally optimal.
   - **Open problem (`FRL-821`, Part II):** Immediately following Theorem 3 (Section 5.4, p. 18), Bhandari and Russo explicitly remark: *"Note that Theorem 3 only gives a characterization of the stationary points of $\ell(\cdot)$. We leave the study of a gradient dominance condition for finite horizon problems as future work."*

---

## 2. Core Cited Evidence in `question.json`

1. **Alekh Agarwal, Sham M. Kakade, Jason D. Lee, and Gaurav Mahajan (2021)**, *On the Theory of Policy Gradient Methods: Optimality, Approximation, and Distribution Shift*, *Journal of Machine Learning Research* 22(98):1–76, 2021 (Lemma 4.1, p. 14).
   - **Role:** Establishes variational gradient dominance for tabular infinite-horizon discounted MDPs via the performance-difference lemma, introducing distribution-mismatch ratios $\|d_{\pi^\star}/\rho\|_\infty$ to replace convexity in policy gradient convergence analysis. Does not settle Xiao's general composite equivalence or non-stationary finite-horizon gradient dominance for general (especially non-closed) policy classes.

2. **Lin Xiao (2022)**, *On the Convergence Rates of Policy Gradient Methods*, *JMLR* 23(282) (`arXiv:2201.07443v2`, Theorem 8, Definition 16, Section 6, p. 30, and Appendix A.2, pp. 31–32).
   - **Role:** Poses the proximal-PL vs. strong gradient-mapping domination conjecture and proves linear convergence under strong gradient-mapping domination.

3. **Jalaj Bhandari and Daniel Russo (2024)**, *Global Optimality Guarantees for Policy Gradient Methods*, *Operations Research* 72(5) (`arXiv:1906.01786v3`, Section 5.4, Theorem 3, p. 18).
   - **Role:** Proves qualitative stationary-point global optimality in finite-horizon MDPs under optimal-value regularity while leaving quantitative finite-horizon gradient dominance open.

---

## 3. Related Composite Optimization and Policy Gradient Literature

| Work | Domain / Setting | Main Result | Separation from FRL-821 |
| --- | --- | --- | --- |
| **Karimi, Nutini, & Schmidt (2016)**, ECML PKDD 2016 (`arXiv:1608.04636`, Appendix G) | Non-convex composite optimization | Introduced the proximal-PL condition $\mathcal{D}_L(x) \ge 2\mu(F(x) - F^\star)$ and proved equivalence with $\mathrm{KL}_{1/2}$, proximal error bound (EB), and (for convex $f$) quadratic growth | Compares $\mathcal{D}_L(x)$ with $\mathrm{dist}(0, \partial F(x))^2$ at the *same* point $x$; does not treat Xiao's shifted-point $\mathrm{SGMD}$ comparing $\|G_L(x)\|_2^2$ with $F(x^+) - F^\star$ or establish exact constants |
| **Luo & Tseng (1993)**, *Ann. Oper. Res.* 46–47; **Drusvyatskiy & Lewis (2018)**, *SIAM J. Optim.* 28(1) | Composite error bounds & quadratic growth | Connects proximal residual $\|G_L(x)\|_2$ to distance-to-solution error bounds and quadratic growth (primarily under convexity or local regularity) | Does not resolve global equivalence between $\mathrm{PPL}(x)$ and shifted-point $\mathrm{SGMD}(x^+)$ for general non-convex $f$, nor exact constants $\mu_{\mathrm{PL}}/4$ and $\frac{L\mu_{\mathrm{GM}}}{L+3\mu_{\mathrm{GM}}}$ |
| **Li & Pong (2018)**, *Found. Comput. Math.* 18; **Bolte, Nguyen, Peypouquet, & Suter (2017)**, *Math. Program.* 165 | Kurdyka–Łojasiewicz (KL) exponents | Calculus rules for KL exponents $\theta \in [0, 1)$ and local equivalence with metric subregularity / error bounds | Concerns local subdifferential KL exponents at $x$; does not establish the global-vs.-sublevel-vs.-local trichotomy for shifted-point $\mathrm{GMD}_\theta(x^+)$ |
| **Agarwal, Kakade, Lee, & Mahajan (2021)**, *JMLR* 22(98) | Tabular / function-approximation discounted PG | Variational gradient dominance (Lemma 4.1) and $O(1/\varepsilon^2)$ / $O(1/\varepsilon)$ rates for direct and softmax PG | Infinite-horizon discounted MDPs; no quantitative finite-horizon non-closed gradient dominance or matching lower bounds |
| **Mei, Xiao, Szepesvári, & Schuurmans (2020)**, ICML 2020 | Softmax & entropy-regularized PG | Non-uniform Łojasiewicz inequalities for tabular softmax PG ($O(1/T)$) and entropy-regularized PG (linear rate) | Stationary discounted tabular softmax policies; does not address general composite $\mathrm{SGMD} \iff \mathrm{PPL}$ or Bhandari–Russo finite-horizon non-closed classes |
| **Xiao (2022)**, *JMLR* 23(282) (`arXiv:2201.07443v2`) | Composite non-convex optimization & PPG/PMD | Weak and strong gradient-mapping domination; $O(1/T)$ for PPG and linear rate under $\mathrm{SGMD}$ | Posed Part I of `FRL-821` as an explicit open conjecture (Appendix A.2, p. 32) |
| **Bhandari & Russo (2024)**, *Oper. Res.* 72(5) (`arXiv:1906.01786v3`) | Structural policy gradient theory | Discounted $(C, \mu)$-GD under closure (Thm. 2); finite-horizon stationary-point global optimality without closure (Thm. 3) | Posed Part II of `FRL-821` as an explicit open problem (Section 5.4, p. 18) |
| **This resolution (Theorems 1.1–1.3 & 2.1–2.3)** | **General composite optimization (Hilbert / inner product spaces) & finite-horizon non-stationary MDPs** | **Exact $\mathrm{PPL} \iff \mathrm{SGMD} \iff \mathrm{KL}_{1/2}$ with sharp constants $\mu_{\mathrm{PL}}/4$ and $\frac{L\mu_{\mathrm{GM}}}{L+3\mu_{\mathrm{GM}}}$, tightness witnesses, $\beta^\star$, and $\theta \in (0,1]$ trichotomy (Lean 4.24.0 verified); exact closed-class GD for $\gamma \in (0,1]$, non-closed KGS global degree-1 & factor-$e$ local PL, plus matching $\Omega((\gamma\Lambda)^{H-1})$ lower bounds** | **Resolves both parts of `FRL-821` completely (Part I Lean 4.24.0 certified; Part II manuscript + symbolic/numerical verification; human review pending)** |

---

## 4. Search Coverage Summary

Targeted searches executed on `2026-12-25` across arXiv, JMLR, Operations Research, SIAM Journal on Optimization, Mathematical Programming, ICML, NeurIPS, and COLT reviewed Xiao (`arXiv:2201.07443v2`, JMLR 2022), Bhandari & Russo (`arXiv:1906.01786v3`, OR 2024), Karimi, Nutini, & Schmidt (ECML PKDD 2016), Agarwal, Kakade, Lee, & Mahajan (JMLR 2021), Mei et al. (ICML 2020), Luo & Tseng (1993), Drusvyatskiy & Lewis (2018), Li & Pong (2018), and subsequent 2022–2026 composite-PL and policy-gradient literature. Checking `FrontierRL-public/solutions/` confirmed no existing public solution for `FRL-821`. No prior work proving the exact mutual equivalence between Xiao's strong gradient-mapping domination and proximal-PL with sharp constants $\mu_{\mathrm{PL}}/4$ and $\frac{L\mu_{\mathrm{GM}}}{L + 3\mu_{\mathrm{GM}}}$, the general-$\theta$ trichotomy, or the quantitative non-closed finite-horizon gradient-dominance bounds with matching exponential lower bounds was located. Human technical review is pending; no priority claim is made.
