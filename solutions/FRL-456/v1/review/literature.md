# Literature and Novelty Audit · FRL-456

- **Audit date:** 2026-12-24
- **Question:** FRL-456 v1 (*"Can unrestricted Bellman queries beat the inverse-linear error rate?"*, Edition 2026.16)
- **Disposition:** **No matching prior resolution located as of December 24, 2026.** (Provisional novelty assessment; independent human review and priority confirmation remain pending.)

---

## 1. Primary Source and Closely Related Literature (2022–2026)

### Primary Source (`anchoredvi`)
- **Jongmin Lee and Ernest K. Ryu (2023).** *Accelerating Value Iteration with Anchoring.* arXiv:2305.16569v1 (2023-05-26, p. 8); published in *Advances in Neural Information Processing Systems (NeurIPS 2023)*, 40 pp. (`https://arxiv.org/abs/2305.16569`, `https://proceedings.neurips.cc/paper_files/paper/2023/file/a8f2713b5c6bdcd3d264f1aa9b9c6f03-Paper-Conference.pdf`).
- **Closest theorems and exact mismatch:**
  - *Section 4, Theorem 5 (p. 7)* establishes a complexity lower bound $\frac{\gamma^k}{1 + \gamma + \dots + \gamma^k} \|V_0 - V^*\|_\infty$ (order $\Theta(1/k)$ at $\gamma_k = 1 - \frac{1}{k+1}$ for unit initial error) using a deterministic directed chain MDP **under the span condition** $v_i \in v_0 + \operatorname{span}\{T v_0 - v_0, \dots, T v_{i-1} - v_{i-1}\}$.
  - *Section 4, discussion following Theorem 5 (p. 8 of v1)* explicitly leaves open whether an algorithm violating the span condition can beat this complexity lower bound.
- **Follow-up by the same authors:** Jongmin Lee and Ernest K. Ryu, *Optimal Non-Asymptotic Rates of Value Iteration for Average-Reward Markov Decision Processes*, ICLR 2025 / arXiv:2504.09913 (submitted Apr 2025, revised Feb 2026). Extends the $O(1/k)$ Bellman-error rate and matching constant-factor lower bound to undiscounted average-reward MDPs, still relying on a **span condition**. Their October 2025 preprint *Finite-Time Bounds for Average-Reward Fitted Q-Iteration* (arXiv:2510.17391) addresses sample-based fitted Q-iteration, not exact deterministic Bellman-oracle lower bounds.

### Supporting Upper-Bound and Fixed-Point Sources Cited in `question.json`

1. **Matthew Zurek and Yudong Chen (2025).** *Faster Fixed-Point Methods for Multichain MDPs.* NeurIPS 2025 / arXiv:2506.20910 (52 pp., Dec 2025).
   - **Closest result:** Theorem 4.2 and following discussion (p. 8) prove that Halpern iteration followed by ordinary iteration attains the $O(1/k)$ residual order for every initialization and discount on contractive maps in general normed spaces.
   - **Mismatch:** Algorithmic upper bound only; does not establish a span-free Bellman-oracle lower bound.

2. **Xi Chen, Yuhao Li, and Mihalis Yannakakis (2024/2025).** *Computing a Fixed Point of Contraction Maps in Polynomial Queries.* STOC 2024; arXiv:2403.19911v2 (2025-08-11, 23 pp.).
   - **Closest result:** Theorem 1 (p. 3) achieves residual $\varepsilon$ for $\ell_\infty$-contractions on $[0, 1]^d$ in $O(d \log(1/\varepsilon))$ unrestricted evaluation queries (refined from $O(d^2 \log(1/\varepsilon))$ in v1).
   - **Mismatch:** Explicitly depends on dimension $d$ (explaining why fixing $S \le S_0$ breaks FRL-456's lower bound). The authors explicitly state they are unaware of lower bounds stronger than $\Omega(\log(1/\varepsilon))$ for general $\ell_\infty$-contractions.
   - **Related 2025–2026 query-upper-bound follow-ups:** Sebastian Haslebacher, Jonas Lill, Patrick Schnider, and Simon Weber, *Query-Efficient Fixpoints of $\ell_p$-Contractions* (arXiv:2503.16089, Mar 2025, $O(d^2(\log(1/\varepsilon) + \log(1/(1-\lambda))))$); Andrei Feodorov and Sebastian Haslebacher, *Faster Approximate Fixed Points of $\ell_\infty$-Contractions* (arXiv:2604.01006, Apr 2026). Both prove dimension-dependent upper bounds, not dimension-free Bellman lower bounds.

3. **Jelena Diakonikolas, Cristóbal Guzmán, and David Martínez-Rubio (2026).** *Oracle complexity lower bounds for approximating fixed points of weakly contractive $\ell_p$ maps.* arXiv:2612.31196v1 (2026-12-18, 9 pp.).
   - **Closest result:** Theorem 2 (p. 5) establishes a randomized evaluation-query lower bound of $\Omega\bigl(\frac{d \log(1/\varepsilon)}{\log d}\bigr)$ (for $d \ll \mathrm{poly}(1/\varepsilon)$) for general $\ell_p$-nonexpansive maps $T : [0, 1]^d \to [0, 1]^d$; Remark 2 (p. 2) extends this to $(1 - \text{gap})$-contractions whenever the contraction gap is strictly smaller than $\varepsilon d^{-1/p}$ (i.e., $1 - \gamma < \varepsilon$ for $p = \infty$).
   - **Exact mismatch (two independent barriers):**
     1. *Non-Bellman hard maps:* Their hard operators are general $\ell_\infty$-nonexpansive cube maps without finite-MDP Bellman structure (nonnegative stochastic transition rows and rewards in $[0, 1]$).
     2. *Contraction-gap condition fails at $\gamma_k = 1 - \frac{1}{k+1}$:* Extending their construction to contractions requires $1 - \gamma < \varepsilon$, which cannot refute $\varepsilon_k = o(1/k)$ at contraction gap $1 - \gamma_k = \frac{1}{k+1}$ (where $\varepsilon_k < 1 - \gamma_k$ for all sufficiently large $k$, and even our proven lower bound $\frac{1 - \gamma_k}{2}\gamma_k^k$ lies strictly below $1 - \gamma_k$).

### Additional 2024–2026 Fixed-Point and Oracle-Complexity Preprints Checked

- **Jelena Diakonikolas, Cristóbal Guzmán, and David Martínez-Rubio (Sep 2026).** *Oracle Complexity of Stochastic Fixed-Point Equations with Nonexpansive Maps*, arXiv:2609.09524. Establishes $\tilde{O}(\sigma^2 \varepsilon^{-3} + \varepsilon^{-1})$ stochastic upper bounds via recursive anchoring and near-matching lower bounds for high-dimensional $\ell_\infty$-nonexpansive self-maps under noisy unbiased stochastic oracles ($\sigma^2 > 0$). Does not construct genuine $\gamma_k$-contractive Bellman MDP instances or resolve FRL-456's exact deterministic oracle lower bound below the contraction gap $1 - \gamma_k$.
- **Jongmin Lee (Oct 2026).** *Optimal Oracle Complexity of Dual Halpern Iteration in Normed Spaces*, arXiv:2610.26484. Proves $O(\varepsilon^{-1} + \sigma^2 \varepsilon^{-3})$ stochastic oracle complexity upper bounds for dual Halpern iteration on nonexpansive operators in $(\mathbb{R}^d, \|\cdot\|_p)$ ($p \in [2, \infty]$), matching prior stochastic $\ell_\infty$ lower bounds without logarithmic gaps. Algorithmic upper bound for nonexpansive maps; does not prove a span-free deterministic Bellman MDP lower bound.
- **Yekini Shehu (Sep 2026).** *Adaptivity, Anchoring, and the Exact Oracle Complexity of Stochastic Fixed-Point Iterations*, arXiv:2610.00295. Analyzes stochastic anchored iterations with noisy unbiased oracles ($\sigma^2 > 0$) and modulus-free certification impossibility; distinct oracle and algorithm class.
- **Jelena Diakonikolas (Jun 2025).** *Pushing the Complexity Boundaries of Fixed-Point Equations: Adaptation to Contraction and Controlled Expansion*, arXiv:2506.17698. Analyzes Halpern/GHAL/AdaGHAL upper bounds and exponential hardness for expansive ($\gamma > 1$) operators; Section 6.1 explicitly highlights remaining lower-bound gaps.
- **TaeHo Yoon, Ernest K. Ryu, and Benjamin Grimmer (2026).** *H-invariance theory: A complete characterization of minimax optimal fixed-point algorithms*, *Math. Program. Ser. A*. Characterizes minimax optimal iterations inside the lower-triangular H-matrix (span-restricted) framework.
- **Mario Bravo and Juan Pablo Contreras (2024).** *Stochastic Halpern iteration in normed spaces and applications to reinforcement learning*, arXiv:2403.12338; **Juan Pablo Contreras and Roberto Cominetti (2021/2022)**, arXiv:2108.10969; **Mario Bravo and Roberto Cominetti (2016/2018)**, arXiv:1606.05300. Establish sharp worst-case rates for Krasnoselskii–Mann / Halpern iterations and $\Omega(\varepsilon^{-3})$ stochastic lower bounds for averaged iterations; do not cover unrestricted deterministic adaptive Bellman queries.

### Classical Span-Restricted, Hilbert-Space, and IBC Literature

- **Vineet Goyal and Julien Grand-Clément (2022).** *A First-Order Approach to Accelerated Value Iteration*, *Operations Research* (arXiv:1905.03963): lower bound for first-order / span-restricted MDP value iteration ($k < |S|$).
- **Jisun Park and Ernest K. Ryu (ICML 2022).** *Exact Optimal Accelerated Complexity for Fixed-Point Iterations*: exact $\Omega(1/k)$ lower bound in Hilbert spaces **under the span condition**.
- **Arkadi S. Nemirovski and David B. Yudin (1983)** and **Arkadi S. Nemirovski (1992)** (*Information-based complexity of linear operator equations*, *J. Complexity*): resisting-oracle lower bounds for linear operator equations in Hilbert spaces ($\ell_2$) using orthogonal invariance, which fails for nonnegative row-stochastic transition matrices in $\ell_\infty$.
- **Mark Braverman, Elad Hazan, Max Simchowitz, and Blake Woodworth (COLT 2020, arXiv:1911.02212):** randomized matrix-vector query lower bounds for linear regression via Wishart ensembles in $\ell_2$; not stochastic-matrix Bellman operators in $\ell_\infty$.
- **Spencer D. Shellman and Krzysztof Sikorski (2002, 2003):** recursive and bisection-envelope algorithms for fixed-dimensional $\ell_\infty$-nonexpansive maps in information-based complexity.

### Public Proof Registries and Archive Overlap Check
- Checked `FrontierRL-public/solutions/FRL-456*`: zero matches (no prior solution directory exists).
- Targeted web queries across arXiv, OpenReview, Hexagon (`hexagonmath.org`), We-Solve, and MathAudit located no prior published proof, disproof, or Lean formalization of FRL-456.

---

## 2. Search Log (2026-12-24)

All 57 successful web queries below were executed on 2026-12-24:

| # | Query | Key sources inspected / findings |
| --- | --- | --- |
| 1 | `"Accelerating Value Iteration with Anchoring" "Lee" "Ryu" "2305.16569" "lower bound" OR "span"` | Confirmed NeurIPS 2023 / arXiv:2305.16569 span-restricted lower bound matching Anc-VI within factor $4$. |
| 2 | `"2305.16569" citing OR cited "lower bound" OR "oracle complexity" OR "Bellman" 2024 2025 2026` | Returned primary arXiv and OpenReview records; no citing span-free disproof located. |
| 3 | `"Oracle complexity lower bounds for approximating fixed points" "Diakonikolas" "Guzman" OR "2612.31196"` | Verified arXiv:2612.31196 (Dec 18, 2026) abstract: $\Omega(d\log(1/\varepsilon)/\log d)$ for general $\ell_p$ maps, contraction extension requires gap $< \varepsilon d^{-1/p}$. |
| 4 | `"Computing a Fixed Point of Contraction Maps in Polynomial Queries" "Chen" "Li" "Yannakakis" "2403.19911"` | Confirmed STOC 2024 / arXiv:2403.19911 dimension-dependent $O(d \log(1/\varepsilon))$ upper bound. |
| 5 | `"Faster Fixed-Point Methods for Multichain MDPs" "Zurek" "Chen" NeurIPS 2025` | Confirmed NeurIPS 2025 / arXiv:2506.20910 algorithmic upper bounds in Banach spaces. |
| 6 | `"Bellman" "oracle complexity" "lower bound" "1/k" OR "inverse-linear" "without" "span" OR "linear span"` | No span-free deterministic Bellman $\Omega(1/k)$ lower bound located. |
| 7 | `"Jongmin Lee" "Ernest K. Ryu" OR "Ernest Ryu" "value iteration" "lower bound" 2024 2025 2026` | Confirmed NeurIPS 2023 and ICLR 2025 average-reward papers; both use span-based lower bounds. |
| 8 | `"nonexpansive" OR "contraction" "l_infinity" OR "infinity norm" "oracle complexity" "lower bound" "1/k" OR "1/epsilon" 2024 2025 2026` | General fixed-point literature overview; no Bellman-structured deterministic $\Omega(1/k)$ disproof found. |
| 9 | `"2612.31196" "Remark 2" OR "Theorem 2" OR "Bellman" OR "MDP" OR "contraction" OR "nonexpansive"` | Confirmed general $\ell_p$ cube-map setting without Bellman MDP structure. |
| 10 | `"2305.16569" "span condition" OR "span assumption" OR "without the span" OR "Section 4" OR "Theorem 5"` | Confirmed Section 4 and Theorem 5 span-condition discussion in Lee & Ryu (2023). |
| 11 | `"Optimal Non-Asymptotic Rates of Value Iteration for Average-Reward" "Lee" "Ryu" "span" OR "lower bound"` | Confirmed ICLR 2025 paper uses span-based lower bound (matching within factor $8$). |
| 12 | `"Park" "Ryu" "Exact Optimal Accelerated Complexity for Fixed-Point Iterations" "span" OR "lower bound" OR "ell_infty" OR "infinity"` | Confirmed ICML 2022 Hilbert-space lower bound assumes linear span condition. |
| 13 | `"2506.20910" "lower bound" OR "span" OR "Theorem 4.2" OR "Halpern"` | Confirmed Zurek & Chen (2025) Theorem 4.2 is a Halpern upper bound in Banach spaces. |
| 14 | `"oracle complexity" "value iteration" OR "Bellman operator" "lower bound" 2024 2025 2026 site:arxiv.org` | Surfaced arXiv:2504.09913, arXiv:2610.00295 (Shehu), arXiv:2612.31196, and arXiv:2606.11171 (Xu, sample complexity). |
| 15 | `"fixed point" "contraction" "l_infinity" OR "infinity-norm" "query complexity" "lower bound" site:arxiv.org 2024 2025 2026` | Surfaced arXiv:2403.19911, arXiv:2503.16089 (Haslebacher et al.), and arXiv:2604.01006 (Feodorov & Haslebacher). |
| 16 | `"resisting oracle" "contraction" OR "nonexpansive" OR "Bellman" OR "Markov" "lower bound" "1/k" OR "1/epsilon"` | Returned general Nemirovski–Yudin resisting-oracle background; no stochastic-MDP dyadic pairing proof found. |
| 17 | `"Adaptivity, Anchoring, and the Exact Oracle Complexity of Stochastic Fixed-Point Iterations" "2610.00295"` | Confirmed Shehu (Sep 2026) studies noisy stochastic oracles ($\sigma^2 > 0$) and anchored-class lower bounds. |
| 18 | `"Query-Efficient Fixpoints of" "2503.16089" OR "Faster Approximate Fixed Points of" "2604.01006"` | Verified both are dimension-dependent query upper bounds ($O(d^2 \log \dots)$ and $\ell_\infty$ improvements). |
| 19 | `"Goyal" "Grand-Clement" "First-Order Approach to Accelerated Value Iteration" "lower bound" OR "span"` | Confirmed Operations Research 2022 first-order / span-restricted MDP lower bound. |
| 20 | `"matrix-vector" "query complexity" "lower bound" "Markov" OR "stochastic matrix" OR "Bellman" OR "PageRank" "infinity" OR "l_infinity"` | Returned matrix-free $\ell_2$ linear-system and local PageRank graph-query works; distinct models. |
| 21 | `"Contreras" "Cominetti" OR "Bravo" "Cominetti" "nonexpansive" "lower bound" "infinity" OR "1/k" OR "Bellman"` | Confirmed arXiv:1606.05300 and arXiv:2108.10969 study fixed Krasnoselskii–Mann / Halpern iteration schemes. |
| 22 | `"FRL-456" OR "BellmanQueries456" OR "Can unrestricted Bellman queries beat the inverse-linear error rate"` | Zero matches in public indexes. |
| 23 | `"Braverman" "Hazan" "Simchowitz" "Woodworth" "linear systems" "lower bound" "matrix-vector" OR "Krylov"` | Confirmed COLT 2020 Wishart-matrix $\ell_2$ linear regression lower bound; distinct from stochastic Bellman $\ell_\infty$. |
| 24 | `"Nemirovski" "Yudin" OR "Woodworth" "Srebro" OR "Braun" "Guzman" "Pokutta" "nonexpansive" OR "Bellman" "span" "lower bound"` | Confirmed classical convex optimization lower bounds; no Bellman MDP resolution. |
| 25 | `"Jongmin Lee" "Ernest" "Ryu" 2025 OR 2026 site:arxiv.org` | Listed arXiv:2504.09913 (average-reward VI) and arXiv:2510.17391 (average-reward FQI). |
| 26 | `"Cristobal Guzman" OR "Cristóbal Guzmán" "fixed point" OR "nonexpansive" OR "Bellman" 2025 OR 2026 site:arxiv.org` | Surfaced arXiv:2609.09524 (Sep 2026) on stochastic nonexpansive fixed-point equations. |
| 27 | `"Nemirovski" "Information-based complexity of linear operator equations" OR "Shellman" "Sikorski" "contraction" "lower bound"` | Verified Nemirovski (1992) Hilbert-space linear operator IBC and Shellman–Sikorski (2002/2003) fixed-dimension $\ell_\infty$ algorithms. |
| 28 | `"remove" OR "without" "span condition" OR "span assumption" "value iteration" OR "fixed point" "lower bound"` | No paper removing the span condition for MDP value iteration lower bounds located. |
| 29 | `"Bellman" "lower bound" "unrestricted" OR "black-box" "deterministic" "1/k" OR "anchored value iteration" 2024 2025 2026` | Returned only Anc-VI span-restricted lower bound results. |
| 30 | `"Halpern" "lower bound" "without span" OR "black-box" OR "oracle complexity" "infinity" OR "Banach" 2024 2025 2026` | Surfaced stochastic/dual Halpern works (Bravo–Contreras, Diakonikolas et al., Lee). |
| 31 | `("Hexagon" OR "We-Solve" OR "MathAudit" OR "FrontierMath") ("Bellman" OR "value iteration" OR "anchored" OR "FRL-456")` | No matching proof claim for FRL-456 in public benchmark/proof registries. |
| 32 | `"Dual Halpern" "oracle complexity" OR "dimension-free" OR "lower bound" site:arxiv.org 2024 2025 2026` | Surfaced Jongmin Lee, arXiv:2610.26484 (Oct 2026): $O(\varepsilon^{-1} + \sigma^2 \varepsilon^{-3})$ stochastic dual Halpern upper bound. |
| 33 | `"Bravo" "Contreras" "Halpern" OR "nonexpansive" "lower bound" 2024 2025 2026 site:arxiv.org` | Confirmed arXiv:2403.12338 $\Omega(\varepsilon^{-3})$ stochastic lower bound for averaged/Halpern iterations. |
| 34 | `"Oracle Complexity of Stochastic Fixed-Point Equations with Nonexpansive Maps" "2609.09524" OR "Guzman"` | Confirmed Diakonikolas–Guzmán–Martínez-Rubio (Sep 2026) stochastic oracle framework on nonexpansive self-maps. |
| 35 | `"Matthew Zurek" "Yudong Chen" "value iteration" OR "fixed-point" OR "MDP" 2025 2026` | Confirmed NeurIPS 2025 multichain MDP paper (rerun of transient error on `site:arxiv.org` query); no span-free lower bound. |
| 36 | `"2504.09913" "span" OR "lower bound" OR "unrestricted" OR "black-box" "Lee" "Ryu"` | Verified no span-free removal in Lee & Ryu's average-reward VI work. |
| 37 | `"fixed-point" "lower bound" "Banach" OR "l_infinity" "nonexpansive" "oracle" "1/k" OR "1/epsilon" site:arxiv.org 2025 2026` | Confirmed 2026 arXiv cluster consists of arXiv:2612.31196, arXiv:2609.09524, and arXiv:2610.00295. |
| 38 | `"Diakonikolas" "fixed point" OR "Halpern" "lower bound" 2025 2026 site:arxiv.org` | Surfaced arXiv:2506.17698 (Jun 2025); Section 6.1 notes open lower-bound gaps. |
| 39 | `site:hexagonmath.org "Bellman" OR "value iteration" OR "anchored" OR "nonexpansive" OR "fixed point"` | Only CAT(0) anchored iterations and harmonic-analysis Bellman functions; unrelated to FRL-456. |
| 40 | `"2610.26484" "lower bound" OR "deterministic" OR "Bellman" OR "MDP" OR "span" OR "sigma"` | Confirmed arXiv:2610.26484 is an upper-bound paper for stochastic dual Halpern iteration. |
| 41 | `"2609.09524" "lower bound" OR "deterministic" OR "contraction" OR "Bellman" OR "epsilon^-1" OR "1/epsilon"` | Confirmed arXiv:2609.09524 treats stochastic nonexpansive maps without Bellman MDP contraction-gap lower bounds. |
| 42 | `"2506.17698" "lower bound" OR "contractive" OR "nonexpansive" OR "Bellman" OR "l_infinity" OR "Hilbert"` | Confirmed arXiv:2506.17698 focuses on GHAL/AdaGHAL upper bounds and mildly expansive exponential barriers. |
| 43 | `"2612.31196" "lower bound" "randomized" OR "deterministic" "d log" OR "1/epsilon" OR "Bellman" OR "MDP"` | Confirmed arXiv:2612.31196 proves $\Omega(d\log(1/\varepsilon)/\log d)$ for general $\ell_p$ maps, not Bellman MDPs. |
| 44 | `"2609.09524" "2612.31196" OR "Diakonikolas" "Guzman" "Martinez-Rubio" "fixed-point"` | Cross-verified bibliographic details of both 2026 Diakonikolas–Guzmán–Martínez-Rubio preprints. |
| 45 | `"Jongmin Lee" "2610.26484" OR "Dual Halpern" "lower bound"` | Verified arXiv:2610.26484 matches prior stochastic $p = \infty$ lower bound without proving a Bellman lower bound. |
| 46 | `"2403.19911" "lower bound" "Chen" "Li" "Yannakakis" "ell_infty" OR "infinity"` | Confirmed Chen–Li–Yannakakis v2 focuses on $O(d\log(1/\varepsilon))$ upper bound. |
| 47 | `"Ernest Ryu" OR "Ernest K. Ryu" 2026 "value iteration" OR "Bellman" OR "fixed point" OR "Halpern"` | Surfaced Yoon–Ryu–Grimmer (2026) H-invariance theory (span/H-matrix class). |
| 48 | `"2609.09524" "Theorem" OR "Omega" "sigma" "epsilon" "nonexpansive" "lower bound"` | Confirmed stochastic $\tilde{O}(\sigma^2 \varepsilon^{-3} + \varepsilon^{-1})$ and high-dimensional $\ell_\infty$ nonexpansive lower bound context. |
| 49 | `"2610.26484" "Theorem" OR "lower bound" "Jongmin Lee" "Dual Halpern"` | Confirmed stochastic $O(\varepsilon^{-1} + \sigma^2 \varepsilon^{-3})$ optimality in arXiv:2610.26484. |
| 50 | `"2612.31196" "Bellman" OR "value iteration" OR "MDP" OR "1/epsilon" OR "dimension-free"` | Confirmed no MDP/Bellman-structured $1/\varepsilon$ theorem in arXiv:2612.31196. |
| 51 | `"Optimal Non-Asymptotic Rates of Value Iteration for Average-Reward Markov Decision Processes" arxiv` | Confirmed arXiv:2504.09913 / ICLR 2025 uses span-based lower bounds. |
| 52 | `"Accelerating Value Iteration with Anchoring" "open" OR "future work" OR "span condition" "Section 4" "Theorem 5"` | Confirmed Section 4 explicitly poses bypassing Theorem 5 by violating the span condition as an open problem. |
| 53 | `"Shellman" "Sikorski" "fixed point" "infinity norm" "lower bound" OR "contraction" "query complexity"` | Confirmed classical fixed-dimension $\ell_\infty$ bisection-envelope / recursive algorithms. |
| 54 | `"Oracle Complexity of Stochastic Fixed-Point Equations with Nonexpansive Maps" "stochastic" "lower bound" "sigma" OR "deterministic" OR "Bellman"` | Reconfirmed stochastic nonexpansive oracle scope of arXiv:2609.09524. |
| 55 | `"Optimal Oracle Complexity of Dual Halpern Iteration" "2610.26484" "Jongmin Lee" "stochastic" OR "deterministic" OR "nonexpansive"` | Verified full abstract of arXiv:2610.26484: deterministic analysis covers dual Halpern upper bound only. |
| 56 | `"Chen" "Li" "Yannakakis" "2403.19911" "lower bound" "Omega" "log" OR "d"` | Verified verbatim quote noting only $\Omega(\log(1/\varepsilon))$ lower bound known prior to 2026. |
| 57 | `"Diakonikolas" "Halpern Iteration for Near-Optimal" OR "Yoon" "Ryu" "Accelerated Algorithms for Smooth Convex-Concave Minimax" "lower bound"` | Verified Diakonikolas (COLT 2020) and Yoon & Ryu (ICML 2021) treat Euclidean/Hilbert monotone inclusions and minimax games. |

*(Note: one intermediate `site:arxiv.org` query for Zurek & Chen returned a transient empty search-tool summary and was immediately rerun as query #35.)*

---

## 3. Limitations

Web search cannot rule out private working drafts, unindexed conference submissions under blind review, unarchived seminar notes, or full internal theorem details inside very recent late-2026 preprints (specifically the full PDF appendices of arXiv:2609.09524, arXiv:2610.26484, and arXiv:2612.31196 beyond their abstracts and indexed summaries; note that `questions/FRL-456/v1/question.json` already records arXiv:2612.31196v1 as prior evidence `FRL-456-E4` while keeping FRL-456 open because its Remark 2 requires $1 - \gamma < \varepsilon$ and lacks Bellman structure). Accordingly, this audit certifies that **no matching prior resolution was located as of December 24, 2026**, while independent human literature verification and priority confirmation remain pending.
