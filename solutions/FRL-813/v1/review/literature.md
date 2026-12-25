# Literature and Novelty Review · FRL-813

**Audit Date:** `2026-12-25`  
**Status:** **No matching prior resolution located as of 2026-12-25.** *Human technical review is pending; no priority claim is made.*

---

## 1. Primary Source and Exact Open Question

- **Jeremias Knoblauch and Tom Diethe (2026)**, *Optimal continual learning, revisited: a machine-checked audit of Optimal Continual Learning has Perfect Memory and is NP-hard, and what it means in practice*, `arXiv:2612.28835v1` (17 December 2026), Definition 2.4 (p. 3), Theorem 4.3 and Corollary 4.4 (p. 5), Proposition 5.8 (p. 7), and Section 6.4 (p. 9).
  - **What it proves:** Performs a machine-checked Lean 4 + Mathlib audit of Knoblauch, Husain, & Diethe (ICML 2020), showing that the 2020 literal-optimality definition collapses unless the task family satisfies the Finite Intersection Property and disproving the 2020 set-theoretic perfect-memory argument. Repairs the framework to **weak optimality** (Definition 2.4) and proves a **State-Separation Theorem** (Theorem 4.3 / Corollary 4.4): any weakly optimal learner must distinguish pairwise-separated histories. Using this tool, the authors show that $1$-dimensional intervals and axis-aligned boxes need $0$ bits of auxiliary memory (clamping), whereas expressive discrete Boolean clause tasks require $\Omega(T(n - \log_2 T))$ (and up to $2^n - O(n)$) bits of state.
  - **Open question (`FRL-813`, Section 6.4, p. 9):** Explicitly leaves open whether a realistic continuous-parameter geometric task family—specifically, $\varepsilon$-tube linear regression slabs $\mathrm{SAT}(x, y) = \{\theta \in [-R, R]^d : |y - \theta^\top x| \le \varepsilon\}$ in $\mathbb{R}^d$ for $d \ge 2$—forces state memory to grow with the task count $T$ under a finite-precision ($b$-bit) model, or whether fixed-size $O(\mathrm{poly}(d, b))$-bit geometric summaries suffice for arbitrarily many tasks.

---

## 2. Core Cited Evidence in `question.json`

1. **Jeremias Knoblauch, Hisham Husain, and Tom Diethe (2020)**, *Optimal Continual Learning has Perfect Memory and is NP-HARD*, ICML 2020 (*PMLR* 119:5327–5337; `arXiv:2006.05188v1`, 9 June 2020, Example 1 and Theorems 1–2, pp. 3–5).
   - **Role:** Introduced the continual-learning feasible-set and linear-regression slab/polytope framework (Example 1) claiming NP-hardness and perfect memory, whose original set-theoretic cardinality argument was later audited and shown to be flawed by Knoblauch & Diethe (2026).

2. **Xi Chen, Christos Papadimitriou, and Binghui Peng (2022)**, *Memory Bounds for Continual Learning*, FOCS 2022 (`arXiv:2204.10830v1`, 22 April 2022, Theorem 1.1, p. 3).
   - **Role:** Proves a worst-case $\Omega(k d b / \varepsilon)$-bit (or $\Omega(k d)$) memory lower bound for single-pass continual learning over specially crafted finite-field / algebraic VC-dimension-$d$ hypothesis classes rather than continuous Euclidean linear regression slabs $\mathcal{Q}_{\mathrm{slab}}^{(d, \varepsilon)}$ in $\mathbb{R}^d$. Per the `boundary` clause of `FRL-813`, finite-field VC-class constructions do not resolve finite-precision bit-model memory growth for Euclidean linear slabs.

3. **Jeremias Knoblauch and Tom Diethe (2026)**, `arXiv:2612.28835v1` (see Section 1 above).
   - **Role:** Machine-checks the repaired weak-optimality state-separation theorem in Lean 4, proving $O(1)$ auxiliary memory for $1$D intervals and axis-aligned boxes and $\Omega(Tn)$ bits for Boolean clauses, while explicitly posing $d \ge 2$ linear slabs under a finite-precision bit model as open.

---

## 3. Classical Lattice-Polytope, Hyperplane-Arrangement, and Continual Learning Context

Our resolution connects Knoblauch & Diethe's state-separation framework to classical discrete convex geometry (lattice polytopes) and hyperplane-arrangement counting. None of the classical lattice-polytope works address continual learning, weak optimality, or $\varepsilon$-tube linear slab realization; rather, they supply the matching upper-bound context for the saturation ceiling $\Theta_d(2^{\frac{d(d-1)}{d+1} b})$.

| Work | Domain / Framework | Key Result | Relationship / Separation from `FRL-813` |
| --- | --- | --- | --- |
| **Vojtěch Jarník (1926)**, *Math. Z.* 24:500–518 (*Über die Gitterpunkte auf konvexen Kurven*) | Planar lattice geometry ($d = 2$) | Any convex curve of length $L$ in $\mathbb{R}^2$ contains $O(L^{2/3})$ integer points; explicit Farey-vector polygons achieve $\Theta(N^{2/3})$ vertices in $[-N, N]^2$. | Provides the planar lattice-chain geometry underlying our $d = 2$ vertex-list upper bound and Farey–Jarník lower bound (Theorem 2); predates continual learning and state separation. |
| **George E. Andrews (1963)**, *Trans. Amer. Math. Soc.* 106:270–279 | Convex lattice bodies in $\mathbb{R}^d$ | Strictly convex body in $\mathbb{R}^d$ with $V$ non-coplanar boundary lattice points has volume $\ge k(d) V^{\frac{d+1}{d-1}}$, giving $O_d(N^{\frac{d(d-1)}{d+1}})$ vertices in $\Lambda_N^d$. | Yields the elementary $O_d(b \cdot 2^{\frac{d(d-1)}{d+1} b})$ vertex-list upper bound (Theorem 5(2)); does not address continual learning or lower bounds. |
| **Thomas M. Cover (1965)**, *IEEE Trans. Electron. Comput.* EC-14(3):326–334 (building on Schläfli) | Hyperplane arrangements | At most $2\sum_{k=0}^d \binom{n-1}{k} \le 2 n^d$ linear dichotomies of $n$ points in $\mathbb{R}^d$. | Supplies the canonical-replay upper bound $O(T d^2 b)$ bits for arbitrary continuous slabs over $\Theta_b$ (Theorem 5(1)). |
| **Imre Bárány & Anatoly M. Vershik (1992)**, *Geom. Funct. Anal.* 2(4):381–393 (*On the number of convex lattice polytopes*) | Enumeration of convex lattice polytopes | The number $N(d, V)$ of unimodular classes of convex lattice polytopes in $\mathbb{R}^d$ of volume $\le V$ satisfies $\log N(d, V) = \Theta_d(V^{\frac{d-1}{d+1}})$. | With $V \le (2N)^d$ and $\le 2^{O(d^2 \log N)}$ labeled embeddings per class, yields the exact saturation upper bound $O_d(2^{\frac{d(d-1)}{d+1} b})$ bits (Theorem 5(2)); our Theorem 3 proves the matching continual-learning lower bound from first principles via exposed-edge separation. |
| **Imre Bárány & David G. Larman (1998)**, *Math. Ann.* 312:167–181 (*The convex hull of the integer points in a large ball*) | Face numbers of lattice balls | All $k$-face counts of $\mathrm{conv}(\mathbb{Z}^d \cap r B^d)$ scale as $\Theta_d(r^{\frac{d(d-1)}{d+1}})$. | Classical structural companion to Bárány–Vershik for the ball; does not treat continual learning, linear-slab realization, or pairwise-separated task histories. |
| **Knoblauch, Husain, & Diethe (2020)**, ICML 2020 (`arXiv:2006.05188v1`) | Continual learning theory | Proposed slab/polytope CL model; claimed NP-hardness and perfect memory. | Original set-theoretic memory proof later shown flawed in Knoblauch & Diethe (2026). |
| **Chen, Papadimitriou, & Peng (2022)**, FOCS 2022 (`arXiv:2204.10830v1`) | Streaming / continual learning memory | $\Omega(k d b / \varepsilon)$-bit lower bound for crafted finite-field VC-$d$ classes. | Finite-field VC-class construction; does not resolve Euclidean linear regression slabs in $\mathbb{R}^d$. |
| **Knoblauch & Diethe (2026)**, `arXiv:2612.28835v1` | Weakly optimal CL (Lean 4) | Repaired State-Separation Theorem; $0$ auxiliary bits for $d = 1$ intervals, $\Omega(Tn)$ bits for Boolean clauses. | Explicitly posed `FRL-813` ($d \ge 2$ linear slabs under a finite-precision bit model) as open. |
| **This resolution (Theorems 1–6)** | **Finite-precision & continuous linear-slab CL** | **Exact double phase transition: $\Omega_d(Tb)$ for $T \le c_d 2^{\frac{d-1}{d+1} b}$, saturation $\Theta_d(2^{\frac{d(d-1)}{d+1} b})$ for all $d \ge 2$ ($\alpha(2) = 2/3$), explicit integer paraboloid $\Omega_d(2^{\frac{d-1}{2} b})$ and $T=1$ continuous impossibility certified in Lean 4.** | **Resolves `FRL-813` completely across Models 1–3; Lean 4.24.0 verified for core framework, Lemma 1, Remark 1, Lemma 2, Theorem 4, and Theorem 6 (human review pending).** |

---

## 4. Search Coverage Summary

Targeted searches executed on `2026-12-25` across arXiv, GAFA, AMS Transactions, *Mathematische Zeitschrift*, IEEE, ICML, and FOCS verified the primary source (`arXiv:2612.28835v1`, 17 December 2026), Knoblauch, Husain, & Diethe (ICML 2020), Chen, Papadimitriou, & Peng (FOCS 2022), Jarník (1926), Andrews (1963), Cover (1965), Bárány & Vershik (1992), and Bárány & Larman (1998). Checking `FrontierRL-public/solutions/` confirmed no existing public solution for `FRL-813`. No prior work resolving the finite-precision bit-model memory complexity of weakly optimal continual learning for Euclidean linear regression slabs in $\mathbb{R}^d$ ($d \ge 2$)—or establishing the exact double phase transition and Bárány–Vershik saturation law $\Theta_d(2^{\frac{d(d-1)}{d+1} b})$—was located. Human technical review is pending; no priority claim is made.
