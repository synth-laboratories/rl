# Finite-Precision Bit-Model Memory Complexity of Weakly Optimal Continual Learning for Linear Slabs in $\mathbb{R}^d$ ($d \ge 2$)

*Resolution of FrontierRL open question `FRL-813`. Human technical review is pending; no priority claim is made.*

---

## Abstract

In their machine-checked audit of continual learning theory (*Optimal continual learning, revisited*, `arXiv:2612.28835v1`, 17 December 2026), Knoblauch and Diethe repair literal optimality to **weak optimality** (Definition 2.4), establish a **state-separation theorem** (Theorem 4.3 / Corollary 4.4), and prove that Boolean clause tasks require $\Omega(T(n - \log_2 T))$ bits of state while one-dimensional intervals ($d = 1$) require zero auxiliary memory. In Section 6.4 (p. 9), they leave open whether a canonical continuous-parameter family—$\varepsilon$-tube linear regression slabs $\mathrm{SAT}(x, y) = \{\theta \in [-R, R]^d : |y - \theta^\top x| \le \varepsilon\}$ in $\mathbb{R}^d$ for $d \ge 2$—forces memory growth under a finite-precision ($b$-bit) model.

We resolve this open problem completely, establishing **matching upper and lower bounds** across all dimensions $d \ge 2$, horizons $T \ge 1$, aspect ratios $\kappa = RL/\varepsilon$, and finite-precision bit models (quantized parameters $\Theta_b$, continuous $\Theta = [-R, R]^d$ with finite-bit state space, and strictly equal-precision quantized parameters and tasks). Our main results are:

1. **Exact Convex State-Separation Criterion (Theorem 1).** Unlike expressive Boolean classes (where any two non-nested feasible sets are separated), two nonempty compact convex sets $P_1, P_2 \subset \mathbb{R}^d$ are separated by a convex future history—equivalently, by a *single* linear slab—**if and only if** either $P_1 \cap P_2 = \emptyset$ or $P_1 \cup P_2$ is **not convex**. We exhibit non-nested slab intersections in $[-1, 1]^2$ whose union is convex and hence cannot be separated by any future slab sequence.
2. **Exact Minimax Saturation Exponent $\alpha(d) = \frac{d(d-1)}{d+1}$ for All $d \ge 1$ (Theorems 2, 3, and 5).** Whenever the aspect ratio satisfies $\kappa = RL/\varepsilon \ge \frac{3}{2}$, the horizon-$T$ minimax state complexity $B^\star_{\mathrm{weak}}(T, d, b) := \min_A \log_2 |\{A(H) : H \in \mathcal{Q}^{\le T}\}|$ of weakly optimal continual learning over $b$-bit parameters $\Theta_b = (R/N)\{-N, \dots, N\}^d$ ($N = 2^{b-1}$) undergoes a **sharp double phase transition** governed by the lattice-polytope curvature capacity
   $$M_d(b) := 2^{\frac{d(d-1)}{d+1}\, b}:$$
   - **Dimensional jump at $d = 1 \to 2$:** For $d = 1$, $\alpha(1) = 0$ and $0$ bits of auxiliary memory suffice (clamping). For every $d \ge 2$, $\alpha(d) = \frac{d(d-1)}{d+1} > 0$, so memory grows **linearly in $T$** up to an **exponential-in-$(d, b)$** ceiling—strictly refuting $O(\mathrm{poly}(d, b))$ state budgets.
   - **Small-to-moderate horizon (replay optimality):** In $d = 2$, for all $1 \le T \le c_0 2^{\frac{2}{3} b}$,
     $$B^\star_{\mathrm{weak}}(T, 2, b) \ge T \log_2\!\left(\frac{c_1\, 2^{\frac{2}{3} b}}{T}\right),$$
     matching canonical replay $O(Tb)$ up to an absolute constant factor for all $T \le 2^{\frac{1}{3} b}$ via an explicit **Farey–Jarník** polygon construction. In general $d \ge 2$, for all $1 \le T \le c_d 2^{\frac{d-1}{d+1} b}$,
     $$B^\star_{\mathrm{weak}}(T, d, b) \ge T \log_2\!\left(\frac{c'_d\, 2^{\frac{d(d-1)}{d+1} b}}{T}\right) = \Omega_d(T b),$$
     matching canonical replay $O(T d^2 b)$ (and $O(T d b)$ for $b$-bit tasks) up to $d$-dependent constants.
   - **Large-horizon saturation (exact Bárány–Vershik ceiling):** For all $T \ge c''_d M_d(b)$,
     $$B^\star_{\mathrm{weak}}(T, d, b) = \Theta_d\!\left(2^{\frac{d(d-1)}{d+1}\, b}\right),$$
     proved from first principles via a **shallow paraboloid + pairwise-independent tilting + Universal Exposed-Edge Separation** lower bound matching the Bárány–Vershik (1992) convex lattice polytope count $\log_2 \mathcal{L}(N, d) = \Theta_d(N^{\frac{d(d-1)}{d+1}})$ with the **exact** exponent in every dimension $d \ge 1$.
3. **Forced Forgetting with a Single-Task Suffix (Corollaries 2.1 and 3.1).** Any fixed-$B$-bit continual learner must fail on a satisfiable sequence of length $T + 1$ (a single separating test slab, improving over the $2^n$-clause suffix of Corollary 5.9 of Knoblauch & Diethe 2026) as soon as $B < T \log_2(c'_d M_d(b)/T)$.
4. **Simultaneous Validity Across Bit Models & Standalone Lean 4 Certification (Theorems 4 and 6).** Because every emptiness witness in our lower bounds holds over all of $\mathbb{R}^d$ while every feasibility witness lies on $\Theta_b \subset [-R, R]^d$, every lower bound proved for $(\Theta_b, \mathcal{Q})$ transfers verbatim to finite-state weakly optimal algorithms on continuous $\Theta = [-R, R]^d$ for the same task class $\mathcal{Q}$ (including $\mathcal{Q}_{L, \varepsilon}$ in Theorems 2–4, and strictly equal-precision fixed-point tasks $b_\theta = b_x = b_y = b$ with dyadic $\kappa \ge 2$ in Corollaries 2.2 and 4.1, yielding $\Omega((2^b/\kappa)^{1/2})$ in $d = 2$ and $\Omega_d((2^b/\kappa)^{\frac{d-1}{3}})$ for all $d \ge 2$). The Knoblauch–Diethe framework, Lemma 1, Remark 1 ($\kappa \le 1$ and $y = 0$), the non-nested counterexample, Lemma 2, the explicit integer paraboloid lower bound $\Omega_d(2^{\frac{d-1}{2} b})$ for all $d \ge 2$ (Theorem 4), and continuous-parameter transfer and $T = 1$ impossibility (Theorem 6) are machine-checked in standalone Lean 4.24.0 + Mathlib (`lean/Solution.lean`, 16 certified declarations, standard axioms only).

---

## Summary of Main Results

| Dimension $d$ | Regime / Bit Model | Minimax Memory Lower Bound $B^\star_{\mathrm{weak}}$ | Matching Upper Bound | Method |
| :---: | :--- | :--- | :--- | :--- |
| $d = 1$ | Intervals / 1D slabs, any $T$ | $0$ bits of $\mathcal{I}$ ($\le b+1$ total) | $0$ bits of $\mathcal{I}$ (clamping) | Knoblauch–Diethe §4.3 |
| $d = 2$ | Parameter $b$-bit, $1 \le T \le c_0 2^{\frac{2}{3}b}$ | $\Omega\!\big(T \log(2^{\frac{2}{3}b}/T)\big)$ | $O(\min\{T b,\, 2^{\frac{2}{3}b}\})$ | Explicit Farey–Jarník Edge-Blocks (Thm 2) |
| $d = 2$ | Parameter $b$-bit, $T \ge c_0 2^{\frac{2}{3}b}$ | $\Omega(2^{\frac{2}{3} b})$ | $O(2^{\frac{2}{3} b})$ | Explicit Farey–Jarník Vertex-Cutting (Thm 2) |
| $d = 2$ | Equal-precision $b_\theta = b_x = b_y = b$ (dyadic $\kappa \ge 2$) | $\Omega\!\big((2^b/\kappa)^{1/2}\big)$ | $O(\min\{T b,\, 2^{\frac{2}{3} b}\})$ | Subgrid Farey–Jarník (Cor 2.2) |
| All $d \ge 2$ | Parameter $b$-bit, $1 \le T \le c_d 2^{\frac{d-1}{d+1}b}$ | $\Omega_d\!\big(T \log(2^{\frac{d(d-1)}{d+1}b}/T)\big) = \Omega_d(T b)$ | $O(T d^2 b)$ (or $O(T d b)$) | Shallow-Paraboloid Macro-Blocks (Thm 3) |
| All $d \ge 2$ | Parameter $b$-bit, $T \ge c''_d 2^{\frac{d(d-1)}{d+1}b}$ | $\Omega_d\!\big(2^{\frac{d(d-1)}{d+1} b}\big)$ | $O_d\!\big(2^{\frac{d(d-1)}{d+1} b}\big)$ | Tilted Shallow Paraboloid + Exposed Edges (Thm 3) |
| All $d \ge 2$ | Explicit / Lean 4 certified ($b_\theta = b$) | $\Omega_d\!\big(2^{\frac{d-1}{2} b}\big)$ | $O_d\!\big(2^{\frac{d(d-1)}{d+1} b}\big)$ | Explicit Integer Paraboloid (Thm 4) |
| All $d \ge 2$ | Equal-precision $b_\theta = b_x = b_y = b$ (dyadic $\kappa \ge 2$) | $\Omega_d\!\big((2^b/\kappa)^{\frac{d-1}{3}}\big)$ | $O_d\!\big(2^{\frac{d(d-1)}{d+1} b}\big)$ | Subgrid Integer Paraboloid (Cor 4.1) |
| All $d \ge 2$ | Continuous $\Theta = [-R,R]^d$ & continuous $(x,y)$ | $\infty$ (impossible for any finite $B$, even $T = 1$) | N/A | Open-semicircle packing (Thm 6, Lean 4 certified) |

---

## 1. Formal Setting and Alignment with Knoblauch & Diethe (`arXiv:2612.28835v1`)

We adopt Definitions 2.1–2.4, Theorem 4.3, and Corollary 4.4 of Knoblauch & Diethe (`arXiv:2612.28835v1`) verbatim.

### 1.1 Continual Learning Settings, Weak Optimality, and Separation

- **Setting (Definition 2.1).** A continual learning (CL) setting is a tuple $(\Theta, \mathcal{P}, C, \mathcal{Q})$ consisting of a parameter space $\Theta$, a task space $\mathcal{P}$, a binary feasibility criterion $C : \Theta \times \mathcal{P} \to \{0, 1\}$, and a class $\mathcal{Q} \subseteq \mathcal{P}$ of admissible tasks. For $\hat{P} \in \mathcal{P}$, let $\mathrm{SAT}(\hat{P}) := \{\theta \in \Theta : C(\theta, \hat{P}) = 1\}$. For a finite task history $H = (\hat{P}_1, \dots, \hat{P}_t) \in \mathcal{Q}^t$, define $\mathrm{SAT}(H) = \mathrm{SAT}_{1:t} := \bigcap_{i=1}^t \mathrm{SAT}(\hat{P}_i)$ with $\mathrm{SAT}(\emptyset) := \Theta$.
- **CL algorithm (Definition 2.2).** A CL algorithm $A = (\hat{A}_\theta, \hat{A}_I, \theta_0, I_0)$ with information space $\mathcal{I}$ updates
  $$\theta_t = \hat{A}_\theta(\theta_{t-1}, I_{t-1}, \hat{P}_t), \qquad I_t = \hat{A}_I(\theta_t, I_{t-1}, \hat{P}_t),$$
  and reaches state $A(H) := (\theta_t, I_t) \in \Theta \times \mathcal{I}$ after history $H = (\hat{P}_1, \dots, \hat{P}_t)$.
- **Weak optimality (Definition 2.4).** $A$ is *weakly optimal* if:
  - **(i$'$)** $\theta_t \in \mathrm{SAT}_{1:t}$ for every admissible history $H = (\hat{P}_1, \dots, \hat{P}_t)$ with $\mathrm{SAT}_{1:t} \neq \emptyset$; and
  - **(ii)** $\hat{A}_\theta(\theta', I', \hat{P}) = \hat{A}_\theta(\theta', I', \hat{Q})$ and $\hat{A}_I(\theta', I', \hat{P}) = \hat{A}_I(\theta', I', \hat{Q})$ whenever $\hat{P}, \hat{Q} \in \mathcal{Q}$ satisfy $\mathrm{SAT}(\hat{P}) = \mathrm{SAT}(\hat{Q})$.
- **State-separation theorem (Theorem 4.3 & Corollary 4.4 of Knoblauch & Diethe 2026).** Let $A$ be weakly optimal and let $H, H', G$ be admissible histories with $A(H) = A(H')$. If $\mathrm{SAT}(H) \cap \mathrm{SAT}(G) \neq \emptyset$ and $\mathrm{SAT}(H') \cap \mathrm{SAT}(G) \neq \emptyset$, then $\mathrm{SAT}(H) \cap \mathrm{SAT}(H') \cap \mathrm{SAT}(G) \neq \emptyset$. Calling $H, H'$ *separated* if some admissible task (or history) $G$ meets $\mathrm{SAT}(H)$ and $\mathrm{SAT}(H')$ but not $\mathrm{SAT}(H) \cap \mathrm{SAT}(H')$, the map $H \mapsto A(H)$ is injective on any family $\mathcal{H}_{\mathrm{sep}}$ of pairwise-separated admissible histories. Consequently,
  $$|\Theta \times \mathcal{I}| \ge |\mathcal{H}_{\mathrm{sep}}|, \qquad \text{and hence} \qquad \log_2 |\Theta \times \mathcal{I}| \ge \log_2 |\mathcal{H}_{\mathrm{sep}}|.$$
  Moreover, if $\mathcal{H}_{\mathrm{sep}} \subseteq \mathcal{Q}^T$ consists of histories of length $T$, then the set of states reachable after $T$ tasks has cardinality at least $|\mathcal{H}_{\mathrm{sep}}|$.

*(Remark on condition (ii): As in the proof of Theorem 4.3 of Knoblauch & Diethe 2026, all our lower bounds use only condition (i$'$) and never require extensionality (ii). Conversely, all our matching upper bounds satisfy both (i$'$) and (ii).)*

### 1.2 Finite-Precision Linear-Slab Settings

Fix dimension $d \ge 2$, parameter radius $R > 0$, feature norm bound $L > 0$, tolerance $\varepsilon > 0$, and precision $b \in \mathbb{Z}_{\ge 2}$. Let $N := 2^{b-1}$ and define the integer cube
$$\Lambda_N^d := \{-N, -N+1, \dots, N\}^d \subset \mathbb{Z}^d, \qquad |\Lambda_N^d| = (2N + 1)^d.$$
The **$b$-bit fixed-point parameter grid** in $[-R, R]^d$ is
$$\Theta_b := \frac{R}{N}\, \Lambda_N^d = \left\{\frac{R}{N}\, z : z \in \Lambda_N^d\right\} \subset [-R, R]^d,$$
with $|\Theta_b| = (2^b + 1)^d$ (step size $h = R / 2^{b-1}$). A 1-point linear regression slab task is a pair $\hat{P} = (x, y) \in \mathbb{R}^d \times \mathbb{R}$ with binary $\varepsilon$-tube criterion
$$C(\theta, (x, y)) = 1 \iff |y - \theta^\top x| \le \varepsilon.$$
We consider the admissible slab class with bounded features and realizable-scale targets:
$$\mathcal{Q}_{L, \varepsilon} := \left\{(x, y) \in \mathbb{R}^d \times \mathbb{R} : \|x\|_2 \le L,\; |y| \le R L\right\},$$
and define the dimensionless geometric aspect ratio
$$\kappa := \frac{R L}{\varepsilon}.$$
We analyze **three** natural finite-precision models simultaneously:
1. **Model 1 (Parameter Bit Model):** $\Theta = \Theta_b$, $\mathcal{Q} = \mathcal{Q}_{L, \varepsilon}$. Memory complexity after horizon $T$ is $B^\star_{\mathrm{weak}}(T, d, \kappa, b) := \min_A \log_2 |\{A(H) : H \in \mathcal{Q}^{\le T}\}| \le \log_2 |\Theta_b \times \mathcal{I}|$, where $A$ ranges over all weakly optimal algorithms.
2. **Model 2 (Continuous-Parameter Finite-State Model):** $\Theta = [-R, R]^d$, $\mathcal{Q} \subseteq \mathcal{Q}_{L, \varepsilon}$, and the algorithm's reachable state space $\mathcal{S} \subseteq \Theta \times \mathcal{I}$ has finite size $|\mathcal{S}| \le 2^B$.
3. **Model 3 (Fully Quantized Bit Model $\mathcal{Q}_{L, \varepsilon, b_x, b_y}$):** Both $\Theta = \Theta_b$ and tasks $(x, y) \in \mathcal{Q}_{L, \varepsilon}$ lie on fixed-point grids: $x \in \frac{L}{2^{b_x - 1}} \mathbb{Z}^d$ and $y \in \frac{RL}{2^{b_y - 1}} \mathbb{Z}$. The strictest case is **equal precision** $b_x = b_y = b_\theta = b$.

Restricting to 1-point slabs only strengthens lower bounds relative to multi-point linear regression datasets $\{(x_j, y_j)\}_{j=1}^m$ (Example 1 of Knoblauch, Husain, & Diethe, 2020), since a 1-point slab is a special case.

---

## 2. Structural Foundations: Half-Space Realization and Convex Separation

### 2.1 Exact Half-Space Realization as $\varepsilon$-Tube Slabs

**Lemma 1 (Half-Space Realization Lemma).** *Suppose $\kappa = \frac{RL}{\varepsilon} \ge \frac{3}{2}$. Let $a \in \mathbb{R}^d \setminus \{0\}$ and $c \in \mathbb{R}$ satisfy $|c| \le \|a\|_1 N$ (i.e., the hyperplane $\{z : a^\top z = c\}$ intersects $[-N, N]^d$). Set*
$$\gamma := \min\!\left(\frac{L}{\|a\|_1},\; \frac{\varepsilon N}{2 R (\|a\|_1 N + 1)}\right) > 0, \qquad x := \gamma a, \qquad y := \gamma \frac{R}{N} c - \varepsilon.$$
*Then $(x, y) \in \mathcal{Q}_{L, \varepsilon}$ (i.e., $\|x\|_2 \le L$ and $|y| \le RL$), and for **every** continuous parameter $\theta \in [-R, R]^d$ (and hence every $\theta \in \Theta_b$),*
$$|y - \theta^\top x| \le \varepsilon \iff a^\top \!\left(\frac{N}{R}\theta\right) \le c.$$

*Proof.* First, $\|x\|_2 \le \|x\|_1 = \gamma \|a\|_1 \le L$. Writing $M_{\mathrm{val}} := \|a\|_1 N$, since $|c| \le M_{\mathrm{val}}$, we have
$$\left|\gamma \frac{R}{N} c\right| \le \frac{\varepsilon N}{2 R (M_{\mathrm{val}} + 1)} \cdot \frac{R}{N} M_{\mathrm{val}} < \frac{\varepsilon}{2},$$
so $|y| = |\gamma \frac{R}{N} c - \varepsilon| \le \frac{3}{2}\varepsilon \le RL$ (using $\kappa = RL/\varepsilon \ge \frac{3}{2}$). Thus $(x, y) \in \mathcal{Q}_{L, \varepsilon}$.

Now let $\theta \in [-R, R]^d$ and write $z := \frac{N}{R}\theta \in [-N, N]^d$. Note that $\theta^\top x = \gamma \frac{R}{N} a^\top z$, and $|a^\top z| \le \|a\|_1 \|z\|_\infty \le M_{\mathrm{val}}$. By definition of $y$,
$$y + \varepsilon = \gamma \frac{R}{N} c,$$
so $\theta^\top x \le y + \varepsilon \iff a^\top z \le c$ holds identically. For the lower boundary $y - \varepsilon$,
$$(y + \varepsilon) - \theta^\top x = \gamma \frac{R}{N}(c - a^\top z) \le \gamma \frac{R}{N}(2 M_{\mathrm{val}}) \le \frac{\varepsilon N}{2R(M_{\mathrm{val}}+1)} \cdot \frac{2 R M_{\mathrm{val}}}{N} < \varepsilon < 2\varepsilon,$$
hence $\theta^\top x > y - \varepsilon$ for **all** $\theta \in [-R, R]^d$. Therefore $|y - \theta^\top x| \le \varepsilon \iff \theta^\top x \le y + \varepsilon \iff a^\top z \le c$ on all of $[-R, R]^d$. $\blacksquare$

**Remark 1 (Exact $\kappa = 1$ threshold and necessity of non-zero targets $y$).**
1. *Exact dimension-independent threshold $\kappa = 1$:* Whenever $\kappa = RL/\varepsilon \le 1$, the origin $\theta = 0 \in \Theta_b$ satisfies $|y - 0^\top x| = |y| \le RL \le \varepsilon$ for **every** $(x, y) \in \mathcal{Q}_{L, \varepsilon}$. Thus $\mathrm{SAT}_{\mathcal{Q}}$ has the Finite Intersection Property (Theorem 3.1 of Knoblauch & Diethe 2026), and the memoryless constant algorithm $\theta_t \equiv 0$ is literally optimal with $0$ bits of auxiliary memory in **every** dimension $d \ge 1$. Conversely, Lemma 1 extends to any $\kappa > 1$ by shrinking $\gamma$ so that $|\gamma \frac{R}{N} c| \le (\kappa - 1)\varepsilon$; thus $\kappa = 1$ is the exact dimension-independent phase boundary separating $0$-bit triviality from exponential memory (we fix $\kappa \ge \frac{3}{2}$ throughout for clean constants).
2. *Zero-bias (homogeneous) slabs:* If targets are restricted to $y = 0$, then again $0 \in \mathrm{SAT}(x, 0)$ for every $x$, so $\theta_t \equiv 0$ is literally optimal. Non-zero targets $y$ are therefore essential.
3. *No $\kappa$-ceiling once $\kappa \ge \frac{3}{2}$:* Crucially, Lemma 1 works for **all** $\kappa \ge \frac{3}{2}$ using small $\|x\|_2 = \gamma \|a\|_2 \le L$. Consequently, once $\kappa \ge \frac{3}{2}$, the memory ceiling in Model 1 is governed **entirely** by the bit precision $b$ (not by $\kappa$).

---

### 2.2 Convex State-Separation Equivalence

In Knoblauch & Diethe's Theorem 5.4, any two non-nested feasible sets $P_1, P_2$ in an *expressive* class are separated by $G = P_1 \triangle P_2$. For linear slabs, every $\mathrm{SAT}(G)$ is convex, so $P_1 \triangle P_2$ is generally unavailable. The following theorem characterizes convex state separation completely.

**Theorem 1 (Convex State-Separation Equivalence).** *Let $P_1, P_2 \subset \mathbb{R}^d$ be nonempty compact convex sets. The following are equivalent:*
1. *There exists a convex set $G \subset \mathbb{R}^d$ such that $P_1 \cap G \neq \emptyset$, $P_2 \cap G \neq \emptyset$, and $P_1 \cap P_2 \cap G = \emptyset$.*
2. *There exists a single closed half-space $H^+ = \{\theta \in \mathbb{R}^d : u^\top \theta \ge \alpha\}$ separating $P_1$ and $P_2$ in the same sense (hence, if $P_1, P_2 \subset [-R, R]^d$ and $\kappa \ge \frac{3}{2}$, a single linear slab in $\mathcal{Q}_{L, \varepsilon}$).*
3. *Either $P_1 \cap P_2 = \emptyset$, or $P_1 \cup P_2$ is **not convex**.*

*Proof.*
- $(2) \Rightarrow (1)$ is immediate since every half-space is convex.
- $(1) \Rightarrow (3)$: Suppose $P_1 \cap P_2 \neq \emptyset$ and $G$ is convex with $p \in P_1 \cap G$, $q \in P_2 \cap G$, and $P_1 \cap P_2 \cap G = \emptyset$. By convexity of $G$, the closed line segment $[p, q] \subseteq G$, so $[p, q] \cap (P_1 \cap P_2) = \emptyset$. Consider the two closed subsets $E_1 := [p, q] \cap P_1$ and $E_2 := [p, q] \cap P_2$ of the connected interval $[p, q]$. We have $p \in E_1$, $q \in E_2$, and $E_1 \cap E_2 = \emptyset$. By connectedness of $[p, q]$, $E_1 \cup E_2 \neq [p, q]$, so there exists $z \in (p, q)$ with $z \notin P_1 \cup P_2$. Since $p, q \in P_1 \cup P_2$, the union $P_1 \cup P_2$ is not convex.
- $(3) \Rightarrow (2)$: If $P_1 \cap P_2 = \emptyset$, take $H^+ = \mathbb{R}^d$ (or any half-space containing $P_1 \cup P_2$). Otherwise, $K := P_1 \cap P_2$ is nonempty and compact convex, and $P_1 \cup P_2$ is not convex: there exist $p, q \in P_1 \cup P_2$ and $z \in (p, q)$ with $z \notin P_1 \cup P_2$. Since $P_1$ and $P_2$ are convex, $p$ and $q$ cannot lie in the same $P_i$; without loss of generality $p \in P_1 \setminus P_2$ and $q \in P_2 \setminus P_1$. We claim $[p, q] \cap K = \emptyset$. Indeed, if some $w \in [p, q] \cap K$, then $z \in (p, q)$ lies either in $[p, w]$ or in $[w, q]$. In the first case $p, w \in P_1 \implies z \in P_1$; in the second case $w, q \in P_2 \implies z \in P_2$; both contradict $z \notin P_1 \cup P_2$. Thus $[p, q]$ and $K$ are disjoint compact convex sets in $\mathbb{R}^d$. By the Strict Separating Hyperplane Theorem, there exist $u \in \mathbb{R}^d \setminus \{0\}$ and $\alpha \in \mathbb{R}$ such that $u^\top \theta > \alpha$ for all $\theta \in [p, q]$ and $u^\top \theta < \alpha$ for all $\theta \in K$. The half-space $H^+ = \{\theta : u^\top \theta \ge \alpha\}$ satisfies $p \in P_1 \cap H^+$, $q \in P_2 \cap H^+$, and $K \cap H^+ = \emptyset$. $\blacksquare$

**Counterexample (Non-nested $\not\Rightarrow$ Separated for Slabs).** In $[-1, 1]^2$, let $P_1 = [-1, 1]^2 \cap \{\theta_1 + \theta_2 \le \frac{3}{2}\}$ and $P_2 = [-1, 1]^2 \cap \{\theta_1 + \theta_2 \ge -\frac{3}{2}\}$. Then $(-1, -1) \in P_1 \setminus P_2$ and $(1, 1) \in P_2 \setminus P_1$, so $P_1, P_2$ are non-nested. Yet $P_1 \cup P_2 = [-1, 1]^2$ is convex: for any $a \in P_1 \setminus P_2$ ($\theta_1 + \theta_2 < -\frac{3}{2}$) and $b \in P_2 \setminus P_1$ ($\theta_1 + \theta_2 > \frac{3}{2}$), the segment $[a, b]$ crosses the line $\theta_1 + \theta_2 = 0$ inside $[-1, 1]^2$, hence meets $P_1 \cap P_2$. By Theorem 1, **no** convex future task sequence separates $P_1$ and $P_2$. Thus any memory lower bound for slabs must carefully arrange non-convex pairwise unions—and on $\Theta_b$, ensure the separating witnesses lie on the discrete grid $\Lambda_N^d$.

---

### 2.3 Universal Exposed-Edge Separation Lemma

Recall that an edge $e = [p, q]$ of a convex polytope $P \subset \mathbb{R}^d$ is *exposed* (in fact, every edge of a finite polytope is exposed): there exists $\nu \in \mathbb{R}^d \setminus \{0\}$ and $\gamma \in \mathbb{R}$ such that $\nu^\top p = \nu^\top q = \gamma$ and $\nu^\top w > \gamma$ for all $w \in P \setminus e$.

**Lemma 2 (Universal Exposed-Edge Separation Lemma).** *Let $P \subset [-N, N]^d$ be a lattice polytope (i.e., $P = \mathrm{conv}(V)$ for a finite set $V \subseteq \Lambda_N^d$) possessing $M \ge 1$ pairwise vertex-disjoint edges $e_1 = [p_1, q_1], \dots, e_M = [p_M, q_M]$ with $p_m, q_m \in V$. Then there exist $2M$ closed half-spaces $\{F_{p_m}^+, F_{q_m}^+\}_{m=1}^M$ and $M$ test half-spaces $\{G_m\}_{m=1}^M$ in $\mathbb{R}^d$ such that:*
1. *For every $m \in [M]$: $p_m \notin F_{p_m}^+$, $q_m \in F_{p_m}^+$, $q_m \notin F_{q_m}^+$, $p_m \in F_{q_m}^+$, and every other endpoint $w \in \{p_j, q_j : j \neq m\}$ lies in $F_{p_m}^+ \cap F_{q_m}^+$.*
2. *For every $m \in [M]$: $p_m, q_m \in G_m$, while $F_{p_m}^+ \cap F_{q_m}^+ \cap G_m = \emptyset$ over **all of $\mathbb{R}^d$**.*
3. *Consequently, for every $1 \le T \le M$, the $2^T$ histories*
   $$H(x) := \big(F_{x_m = 0 ? p_m : q_m}^+\big)_{m=1}^T, \qquad x \in \{0, 1\}^T,$$
   *are pairwise separated on **both** $\Theta_b$ (Model 1) and $[-R, R]^d$ (Model 2) by a **single** slab in $\mathcal{Q}_{L, \varepsilon}$ (whenever $\kappa \ge \frac{3}{2}$).*

*Proof.* Fix $m \in [M]$ and let $\nu_m \in \mathbb{R}^d \setminus \{0\}$, $\gamma_m \in \mathbb{R}$ support $P$ at $e_m = [p_m, q_m]$: $\nu_m^\top p_m = \nu_m^\top q_m = \gamma_m$ and $\nu_m^\top w > \gamma_m$ for all $w \in P \setminus e_m$. Let $L_m := \|q_m - p_m\|_2 > 0$, $u_m := \frac{q_m - p_m}{L_m} \in S^{d-1}$, and $c_{\mathrm{mid}} := u_m^\top \frac{p_m + q_m}{2}$, so that $u_m^\top p_m = c_{\mathrm{mid}} - \frac{1}{2} L_m$ and $u_m^\top q_m = c_{\mathrm{mid}} + \frac{1}{2} L_m$. When $M \ge 2$, because the edges $e_1, \dots, e_M$ are pairwise vertex-disjoint, every endpoint $w \in \{p_j, q_j : j \neq m\}$ lies in $P \setminus e_m$ (regardless of whether $(p_m, q_m)$ contains interior lattice points), so
$$\Delta_m := \min_{w \in \{p_j, q_j : j \neq m\}} (\nu_m^\top w - \gamma_m) > 0, \qquad \tau_m := \frac{\Delta_m}{4 \sqrt{d} N} > 0.$$
When $M = 1$, $\{p_j, q_j : j \neq 1\} = \emptyset$ and we set $\tau_1 := 1 > 0$. Define
$$a_m := \nu_m + \tau_m u_m, \qquad b_m := \nu_m - \tau_m u_m,$$
$$F_{p_m}^+ := \left\{w \in \mathbb{R}^d : a_m^\top w \ge a_m^\top p_m + \frac{3}{4} \tau_m L_m\right\}, \qquad F_{q_m}^+ := \left\{w \in \mathbb{R}^d : b_m^\top w \ge b_m^\top q_m + \frac{3}{4} \tau_m L_m\right\},$$
$$G_m := \left\{w \in \mathbb{R}^d : \nu_m^\top w \le \gamma_m\right\}.$$
We verify all four properties:
- *At $p_m$ and $q_m$:* Since $a_m^\top (q_m - p_m) = \tau_m L_m > \frac{3}{4}\tau_m L_m > 0$, we have $p_m \notin F_{p_m}^+$ and $q_m \in F_{p_m}^+$. Symmetrically, $b_m^\top (p_m - q_m) = \tau_m L_m > \frac{3}{4}\tau_m L_m > 0$, so $q_m \notin F_{q_m}^+$ and $p_m \in F_{q_m}^+$. Also $\nu_m^\top p_m = \nu_m^\top q_m = \gamma_m$, so $p_m, q_m \in G_m$.
- *At every $w \in \{p_j, q_j : j \neq m\}$:* Since $\|w - p_m\|_2 \le 2\sqrt{d} N$ and $L_m \le 2\sqrt{d} N$,
  $$a_m^\top w - \left(a_m^\top p_m + \frac{3}{4}\tau_m L_m\right) = (\nu_m^\top w - \gamma_m) + \tau_m\!\left(u_m^\top (w - p_m) - \frac{3}{4} L_m\right) \ge \Delta_m - \tau_m\!\left(\frac{7}{2}\sqrt{d} N\right) > 0,$$
  so $w \in F_{p_m}^+$; identically $w \in F_{q_m}^+$.
- *Emptiness over $\mathbb{R}^d$:* Note $a_m + b_m = 2\nu_m$, while $a_m^\top p_m = \gamma_m + \tau_m(c_{\mathrm{mid}} - \frac{1}{2}L_m)$ and $b_m^\top q_m = \gamma_m - \tau_m(c_{\mathrm{mid}} + \frac{1}{2}L_m)$. Adding the defining inequalities of $F_{p_m}^+$ and $F_{q_m}^+$ for any $w \in F_{p_m}^+ \cap F_{q_m}^+ \subset \mathbb{R}^d$ yields
  $$2\nu_m^\top w = (a_m + b_m)^\top w \ge 2\gamma_m - \tau_m L_m + \frac{3}{2}\tau_m L_m = 2\gamma_m + \frac{1}{2}\tau_m L_m \implies \nu_m^\top w \ge \gamma_m + \frac{1}{4}\tau_m L_m > \gamma_m,$$
  so $F_{p_m}^+ \cap F_{q_m}^+ \cap G_m = \emptyset$ over all of $\mathbb{R}^d$.
- *Pairwise separation:* For any $x \neq x' \in \{0, 1\}^T$, pick $m \in [T]$ with $x_m \neq x'_m$; WLOG $x_m = 0, x'_m = 1$. Then $q_m \in \Lambda_N^d$ lies in $\mathrm{SAT}(H(x)) \cap G_m$, $p_m \in \Lambda_N^d$ lies in $\mathrm{SAT}(H(x')) \cap G_m$, and $\mathrm{SAT}_{\mathbb{R}^d}(H(x)) \cap \mathrm{SAT}_{\mathbb{R}^d}(H(x')) \cap G_m \subseteq F_{p_m}^+ \cap F_{q_m}^+ \cap G_m = \emptyset$. By Lemma 1, every $F_{p_m}^+, F_{q_m}^+, G_m$ is realized exactly on $[-R, R]^d$ by a single slab in $\mathcal{Q}_{L, \varepsilon}$. $\blacksquare$

---

## 3. Exact Minimax Memory Complexity in $d = 2$: Explicit Farey–Jarník Theory

In dimension $d = 2$, we obtain an explicit, deterministic, elementary proof of the exact minimax complexity across **all** horizons $T \ge 1$ and precisions $b$, without invoking the probabilistic method or non-elementary number theory.

### 3.1 The Farey–Jarník Convex Lattice Chain

For an integer $Q \ge 2$, let $\mathcal{F}_Q := \{(p_1, q_1), \dots, (p_L, q_L)\}$ be the standard Farey sequence of order $Q$ in $(0, 1]$: all coprime pairs $(p, q) \in \mathbb{Z}^2$ with $1 \le q \le p \le Q$, ordered by strictly increasing slope $\theta_k := q_k / p_k$ (so $\frac{1}{Q} = \theta_1 < \theta_2 < \dots < \theta_L = 1$). We also write $(p_0, q_0) := (1, 0)$ with $\theta_0 = 0$ when partitioning $[0, 1]$.

**Proposition 1 (Elementary Farey Properties).** *For every integer $Q \ge 2$:*
1. *(Unimodularity)* For every $1 \le a \le L - 1$, $p_a q_{a+1} - q_a p_{a+1} = 1$, and $p_a + p_{a+1} > Q$.
2. *(Mediant triple identity)* For every $1 \le a \le L - 2$, setting $k_{a+1} := p_a q_{a+2} - q_a p_{a+2} \in \mathbb{Z}_{\ge 1}$, the outward edge normals $n_j := (q_j, -p_j)$ satisfy
   $$n_a + n_{a+2} = k_{a+1}\, n_{a+1}.$$
3. *(Cardinality)* $|\mathcal{F}_Q| \ge \frac{1}{16} Q^2$ for all $Q \ge 1$.

*Proof.* (1) is standard (if $p_a + p_{a+1} \le Q$, the mediant $\frac{q_a + q_{a+1}}{p_a + p_{a+1}}$ lies strictly between $\theta_a$ and $\theta_{a+1}$ and belongs to $\mathcal{F}_Q$; unimodularity follows by induction on $Q$ via mediant insertion).
For (2), by Cramer's rule in $\mathbb{R}^2$,
$$\det(n_{a+1}, n_{a+2})\, n_a + \det(n_a, n_{a+1})\, n_{a+2} = \det(n_a, n_{a+2})\, n_{a+1}.$$
Since $\det(n_i, n_j) = p_i q_j - q_i p_j$, (1) gives $\det(n_a, n_{a+1}) = \det(n_{a+1}, n_{a+2}) = 1$, while $\det(n_a, n_{a+2}) = k_{a+1} \ge 1$ as $\theta_a < \theta_{a+2}$.
For (3), there are $\frac{Q(Q+1)}{2}$ integer pairs with $1 \le q \le p \le Q$. A non-coprime pair is divisible by some $d \in \{2, \dots, Q\}$, and there are $\frac{\lfloor Q/d \rfloor(\lfloor Q/d \rfloor + 1)}{2} \le \frac{Q^2}{2d^2} + \frac{Q}{2d}$ pairs divisible by $d$. Using $\sum_{d=2}^Q \frac{1}{d^2} \le \frac{1}{4} + \sum_{d=3}^Q \frac{1}{(d-1)d} < \frac{3}{4}$ and $\sum_{d=2}^Q \frac{1}{d} \le \ln Q$,
$$|\mathcal{F}_Q| \ge \frac{Q^2}{2}\!\left(1 - \frac{3}{4}\right) - \frac{Q \ln Q}{2} = \frac{Q^2}{8} - \frac{Q \ln Q}{2}.$$
For $Q \ge 32$, $\frac{\ln Q}{Q} \le \frac{\ln 32}{32} < 0.109$, giving $|\mathcal{F}_Q| > 0.07 Q^2 > \frac{1}{16} Q^2$. For the finite base range $1 \le Q \le 31$, direct arithmetic enumeration of $|\mathcal{F}_Q| = \sum_{m=1}^Q \varphi(m)$ verifies $|\mathcal{F}_Q| \ge \frac{1}{4} Q^2 > \frac{1}{16} Q^2$. $\blacksquare$

Define the **Farey–Jarník convex lattice chain** $w_0, w_1, \dots, w_L \in \mathbb{Z}_{\ge 0}^2$ by
$$w_0 := (0, 0), \qquad w_k := w_{k-1} + (p_k, q_k) = \left(\sum_{j=1}^k p_j,\; \sum_{j=1}^k q_j\right) \qquad (1 \le k \le L).$$
Its maximum coordinate satisfies $\max(w_{L,1}, w_{L,2}) = \sum_{j=1}^L p_j \le Q L \le Q^3$. For each edge $e_k = [w_{k-1}, w_k]$ ($1 \le k \le L$), the outward integer normal $n_k = (q_k, -p_k)$ satisfies $n_k^\top w_{k-1} = n_k^\top w_k =: c_k \in \mathbb{Z}$, and since $n_k^\top (p_j, q_j) = q_k p_j - p_k q_j$ is $\ge +1$ for $j < k$ and $\le -1$ for $j > k$, we have
$$n_k^\top w_m \le c_k - 1 \qquad \forall m \in \{0, \dots, L\} \setminus \{k-1, k\}.$$

### 3.2 Theorem 2: Exact Minimax Memory Complexity in $d = 2$

**Theorem 2 (Exact Minimax Complexity for $d = 2$ Linear Slabs).** *Let $d = 2$, $\kappa = RL/\varepsilon \ge \frac{3}{2}$, and $b \ge 22$ ($N = 2^{b-1}$). Every weakly optimal CL algorithm $A$ for $(\Theta_b, \mathcal{Q}_{L, \varepsilon})$ satisfies:*
1. *(Saturation lower bound)* *With $M_2 := \left\lfloor \frac{|\mathcal{F}_{\lfloor N^{1/3} \rfloor}| - 1}{2} \right\rfloor \ge \frac{1}{36} N^{2/3} = \Omega(2^{\frac{2}{3} b})$, there exist $2^{M_2}$ histories of length $M_2$ pairwise separated by a single slab in $\mathcal{Q}_{L, \varepsilon}$. Hence for all $1 \le T \le M_2$, the state space reachable after $T$ tasks satisfies $\log_2 |\Theta_b \times \mathcal{I}| \ge T$, and at saturation $T \ge M_2$,*
   $$\log_2 |\Theta_b \times \mathcal{I}| \ge M_2 = \Omega\!\left(2^{\frac{2}{3} b}\right).$$
2. *(Sharp horizon lower bound)* *Set $Q := \lfloor (N/3)^{1/3} \rfloor$. For every horizon $1 \le T \le \frac{Q^2}{2.2 \times 10^6} = \Theta(2^{\frac{2}{3} b})$ (nonempty whenever $b \ge 35$), there exist at least*
   $$\left(\frac{Q^2}{6 \times 10^4\, T}\right)^T$$
   *histories of length $T$ pairwise separated on both $\Theta_b$ and $[-R, R]^2$ by a single slab in $\mathcal{Q}_{L, \varepsilon}$. Consequently,*
   $$\log_2 |\{A(H) : H \in \mathcal{Q}_{L, \varepsilon}^{\le T}\}| \ge T \log_2\!\left(\frac{c_1\, 2^{\frac{2}{3} b}}{T}\right),$$
   *where $c_1 > 0$ is an absolute constant. In particular, for $T \le 2^{\frac{1}{3} b}$, $B^\star_{\mathrm{weak}}(T, 2, b) = \Omega(T b)$.*
3. *(Matching upper bound)* *There exists a globally weakly optimal CL algorithm for $(\Theta_b, \mathcal{Q}_{L, \varepsilon})$ whose reachable state space within horizon $T$ uses at most $O\!\left(\min\{T b,\, 2^{\frac{2}{3} b}\}\right)$ bits (and an elementary vertex-list algorithm using $O\!\left(\min\{T b,\, b \cdot 2^{\frac{2}{3} b}\}\right)$ bits).*

*Proof.*

**Part 1 (Explicit Vertex-Cutting Construction for Saturation).**
Set $Q := \lfloor N^{1/3} \rfloor$ so that $w_0, \dots, w_L \in [0, Q^3]^2 \subseteq \Lambda_N^2$. For each interior vertex $w_k$ ($1 \le k \le L - 1$), define the integer normal $m_k := n_k + n_{k+1} \in \mathbb{Z}^2$ and the closed half-space
$$F_k^- := \left\{z \in \mathbb{R}^2 : m_k^\top z \le m_k^\top w_k - 1\right\}.$$
At $w_k$, $m_k^\top w_k > m_k^\top w_k - 1$, so $w_k \notin F_k^-$. For every $j \in \{0, \dots, L\} \setminus \{k\}$, at least one of $n_k^\top w_j \le c_k - 1$ or $n_{k+1}^\top w_j \le c_{k+1} - 1$ holds (while the other is $\le c_k$ or $\le c_{k+1}$), hence $m_k^\top w_j \le c_k + c_{k+1} - 1 = m_k^\top w_k - 1$, so $w_j \in F_k^-$.

Now consider any two **consecutive** vertices $w_a, w_{a+1}$ ($1 \le a \le L - 2$) and the single test half-space
$$G_{a, a+1} := \left\{z \in \mathbb{R}^2 : n_{a+1}^\top z \ge c_{a+1}\right\}.$$
Clearly $w_a, w_{a+1} \in G_{a, a+1}$. We prove $F_a^- \cap F_{a+1}^- \cap G_{a, a+1} = \emptyset$ over **all of $\mathbb{R}^2$**. Let $z \in F_a^- \cap F_{a+1}^-$ and write $u := z - w_a$. Notice $w_{a+1} - w_a = (p_{a+1}, q_{a+1})$, so $n_{a+1}^\top (w_{a+1} - w_a) = 0$ and $n_{a+2}^\top (w_{a+1} - w_a) = q_{a+2} p_{a+1} - p_{a+2} q_{a+1} = 1$ (Proposition 1(1)). The two inequalities $z \in F_a^-$ and $z \in F_{a+1}^-$ rewrite as
$$(n_a + n_{a+1})^\top u \le -1,$$
$$(n_{a+1} + n_{a+2})^\top u \le -1 + (n_{a+1} + n_{a+2})^\top (w_{a+1} - w_a) = -1 + 1 = 0.$$
Adding them and substituting the mediant triple identity $n_a + n_{a+2} = k_{a+1} n_{a+1}$ (Proposition 1(2), $k_{a+1} \ge 1$) gives
$$(k_{a+1} + 2)\, n_{a+1}^\top u \le -1 \implies n_{a+1}^\top z = c_{a+1} + n_{a+1}^\top u \le c_{a+1} - \frac{1}{k_{a+1} + 2} < c_{a+1},$$
so $z \notin G_{a, a+1}$.

Pair up the $L - 1$ interior vertices into $M_2 := \lfloor (L - 1)/2 \rfloor$ disjoint consecutive pairs $(w_1, w_2), \dots, (w_{2M_2 - 1}, w_{2M_2})$. For each bit string $x \in \{0, 1\}^{M_2}$, define the history $H(x) := (F_{2m - 1 + x_m}^-)_{m=1}^{M_2}$ (realized via Lemma 1 as slabs in $\mathcal{Q}_{L, \varepsilon}$). For any $x \neq x'$, pick $m$ with $x_m \neq x'_m$; WLOG $x_m = 0, x'_m = 1$, putting $a = 2m - 1$ in $H(x)$ and $a + 1 = 2m$ in $H(x')$. Then $w_{a+1} \in \Lambda_N^2$ witnesses $\mathrm{SAT}(H(x)) \cap G_{a, a+1} \neq \emptyset$, $w_a \in \Lambda_N^2$ witnesses $\mathrm{SAT}(H(x')) \cap G_{a, a+1} \neq \emptyset$, and $\mathrm{SAT}_{\mathbb{R}^2}(H(x)) \cap \mathrm{SAT}_{\mathbb{R}^2}(H(x')) \cap G_{a, a+1} \subseteq F_a^- \cap F_{a+1}^- \cap G_{a, a+1} = \emptyset$. By Corollary 4.4 of Knoblauch & Diethe (2026), $|\Theta_b \times \mathcal{I}| \ge 2^{M_2}$.

---

**Part 2 (Explicit Edge-Block Construction for All Horizons $1 \le T \le c_0 2^{\frac{2}{3} b}$).**
Set $Q := \lfloor (N/3)^{1/3} \rfloor$ (so $3 Q^3 \le N$) and form the Farey–Jarník chain $w_0, \dots, w_L \in [0, Q^3]^2$ with edge half-spaces
$$H_k^- := \{z \in \mathbb{R}^2 : n_k^\top z \le c_k\} \qquad (1 \le k \le L).$$

*Step 2a (Farey long-gap uniformity).* Consider the Farey partition of $[0, 1]$ by $0 = \theta_0 < \theta_1 < \dots < \theta_L = 1$, with gaps $\Delta_m := \theta_{m+1} - \theta_m = \frac{1}{p_m p_{m+1}}$. Call a gap **long** if $\min(p_m, p_{m+1}) < Q / 80$, and **short** otherwise.
- Every short gap satisfies $\frac{1}{Q^2} \le \Delta_m \le \frac{6400}{Q^2}$.
- If $\Delta_m$ is long, let $p := \min(p_m, p_{m+1}) < Q/80$ and $p' := \max(p_m, p_{m+1})$. By Proposition 1(1), $p + p' > Q$, so $p' > \frac{79}{80} Q > \frac{Q}{2}$, whence $\Delta_m < \frac{2}{p Q}$. Each fraction $\frac{q}{p}$ with $1 \le p < Q/80$ and $1 \le q \le p$ is an endpoint of at most two gaps (for $p = 1$, $\frac{0}{1}$ and $\frac{1}{1}$ each have one gap of length $\frac{1}{Q}$, totalling $\frac{2}{Q} \le \frac{4}{Q}$). Summing over all $1 \le p < Q/80$:
  $$\mu_{\mathrm{long}}([0, 1]) := \sum_{\text{long gaps}} \Delta_m \le \sum_{1 \le p < Q/80} p \cdot 2 \cdot \frac{2}{p Q} = \sum_{1 \le p < Q/80} \frac{4}{Q} < \frac{4}{Q} \cdot \frac{Q}{80} = \frac{1}{20}.$$

*Step 2b (Good buffered blocks via Markov's inequality).* Given $1 \le T \le \frac{Q^2}{2.2 \times 10^6}$, set $R_0 := 2T$ and $W := \frac{1}{3 R_0} = \frac{1}{6T} \ge \frac{3.6 \times 10^5}{Q^2}$. Partition $[0, 1]$ into $R_0$ disjoint triples $T_s = L_s \cup M_s \cup R_s$ ($s = 1, \dots, R_0$), where each of $L_s, M_s, R_s$ is an interval of length $W$. Since $\sum_{s=1}^{R_0} \mu_{\mathrm{long}}(T_s) < \frac{1}{20}$, Markov's inequality implies that at least $R_0 / 2 = T$ triples satisfy $\mu_{\mathrm{long}}(T_s) < \frac{1}{10 R_0} = \frac{3}{10} W$. Select $T$ such good triples $T_{s_1}, \dots, T_{s_T}$ and define block $B_r := \{k \in [L] : \theta_k \in M_{s_r}\}$.

In every good triple $T_s$:
- The middle interval $M_s$ (width $W$) has short-gap measure at least $0.7 W$. Since each short gap has length $\le \frac{6400}{Q^2}$ and at most two short gaps cross the endpoints of $M_s$, $M_s$ contains at least $\frac{0.7 W Q^2}{6400} - 2 \ge \frac{W Q^2}{10^4} = \frac{Q^2}{6 \times 10^4 T}$ Farey fractions (all $> 0$ since $L_s$ lies to the left of $M_s$). Thus $|B_r| \ge \frac{Q^2}{6 \times 10^4 T}$.
- Both the right half of $L_s$ (adjacent to $M_s$, width $W/2$) and the left half of $R_s$ (adjacent to $M_s$, width $W/2$) have short-gap measure at least $0.5 W - 0.3 W = 0.2 W$, hence each contains at least $\frac{0.2 W Q^2}{6400} - 2 \ge 9$ Farey fractions. By Proposition 1(1) ($p_m + p_{m+1} > Q$), any $9$ consecutive Farey fractions satisfy $\sum p_m \ge 4(Q + 1) > 4Q$.

*Step 2c (Exact lattice separation of all tuples in $B_1 \times \dots \times B_T$).* For each tuple $\mathbf{i} = (i_1, \dots, i_T) \in B_1 \times \dots \times B_T$, let $H(\mathbf{i}) := (H_{i_1}^-, \dots, H_{i_T}^-)$. Consider any two distinct tuples $\mathbf{i} \neq \mathbf{i}'$, and choose $r \in [T]$ with $i_r \neq i'_r$; WLOG $a := i_r < b := i'_r$ (both in $B_r$). Define the single test half-space
$$G_{a, b} := \left\{z \in \mathbb{R}^2 : (n_a + n_b)^\top z \ge c_a + c_b + 1\right\}.$$
1. *Emptiness over $\mathbb{R}^2$:* Any $z \in H_a^- \cap H_b^-$ satisfies $(n_a + n_b)^\top z \le c_a + c_b < c_a + c_b + 1$, so $H_a^- \cap H_b^- \cap G_{a, b} = \emptyset$.
2. *Explicit lattice witness $p \in \Lambda_N^2 \cap \mathrm{SAT}(H(\mathbf{i})) \cap G_{a, b}$:* Walk along edge line $L_a : n_a^\top z = c_a$ from $w_a$ in direction $(p_a, q_a)$: set $p(t) := w_a + t(p_a, q_a) \in \mathbb{Z}^2$ for $t \in \mathbb{Z}_{\ge 1}$. Since $b > a$, $n_b^\top (p_a, q_a) = q_b p_a - p_b q_a \ge 1$. Let $t^\star \ge 1$ be the smallest integer with $n_b^\top p(t^\star) \ge c_b + 1$, and set $p := p(t^\star) \in \mathbb{Z}^2$.
   - Clearly $n_a^\top p = c_a$ ($p \in H_a^-$) and $(n_a + n_b)^\top p = c_a + n_b^\top p \ge c_a + c_b + 1$ ($p \in G_{a, b}$).
   - *Box bound $p \in \Lambda_N^2$:* Let $v_{a, b} = w_a + \tau(p_a, q_a)$ be the continuous intersection $L_a \cap L_b$ (so $t^\star \le \tau + 1$). Writing $w_b - w_a = \sum_{m=a+1}^b (p_m, q_m)$, taking dot product with $n_b$ gives
     $$\tau p_a (\theta_b - \theta_a) = \sum_{m=a+1}^b p_m (\theta_b - \theta_m) \implies \tau p_a \le \sum_{m=a+1}^b p_m \le Q^3,$$
     and $\tau q_a = \theta_a (\tau p_a) \le Q^3$. Thus $0 \le p_1, p_2 \le w_{a, 1} + Q^3 + Q \le 3 Q^3 \le N$, so $p \in \Lambda_N^2$.
   - *Other blocks $j \in B_{r'}$ ($r' < r$, so $j < a$):* Since $n_j^\top (p_a, q_a) = q_j p_a - p_j q_a \le -1$, $n_j^\top p = n_j^\top w_a + t^\star n_j^\top (p_a, q_a) \le c_j - t^\star < c_j$, so $p \in H_j^-$.
   - *Other blocks $j \in B_{r'}$ ($r' > r$, so $j > b$):* Notice $v_{a, b} = w_b - s(p_b, q_b)$ with $s > 0$, so $n_j^\top v_{a, b} = n_j^\top w_b - s(q_j p_b - p_j q_b) \le n_j^\top w_b$. Because $p - v_{a, b} = (t^\star - \tau)(p_a, q_a)$ with $0 < t^\star - \tau \le 1$,
     $$c_j - n_j^\top p = (c_j - n_j^\top v_{a, b}) - (t^\star - \tau) n_j^\top (p_a, q_a) \ge n_j^\top (w_{j-1} - w_b) - n_j^\top (p_a, q_a).$$
     Expanding via $n_j^\top (p_m, q_m) = p_j p_m (\theta_j - \theta_m)$ and factoring out $p_j > 0$:
     $$\frac{c_j - n_j^\top p}{p_j} \ge \sum_{m=b+1}^{j-1} p_m (\theta_j - \theta_m) - p_a (\theta_j - \theta_a).$$
     Write $M_{s_r} = [u, v]$ (so $v - u = W$). Because $a, b \in M_{s_r}$ and $j \in M_{s_{r'}}$ ($r' > r$) lies past **both** $R_{s_r}$ and $L_{s_{r'}}$, we have $\theta_j \ge v + 2W$, hence $\theta_b - \theta_a \le W \le \frac{1}{2}(\theta_j - \theta_b)$ and $\theta_j - \theta_a \le 2(\theta_j - \theta_b)$. Meanwhile, every Farey index $m$ in the left half of $R_{s_r}$ (there are at least $9$ such indices, with $\sum p_m > 4Q$) satisfies $\theta_m \le v + \frac{W}{2}$, and since $\theta_j - v \ge 2W$,
     $$\theta_j - \theta_m \ge (\theta_j - v) - \frac{W}{2} = \frac{1}{2}(\theta_j - v) + \frac{1}{2}(\theta_j - v - W) \ge \frac{1}{2}(\theta_j - v) + \frac{W}{2} = \frac{1}{2}(\theta_j - u) \ge \frac{1}{2}(\theta_j - \theta_b).$$
     Therefore
     $$\sum_{m=b+1}^{j-1} p_m (\theta_j - \theta_m) \ge \frac{1}{2}(\theta_j - \theta_b) \cdot 4Q = 2 Q (\theta_j - \theta_b) \ge p_a (\theta_j - \theta_a),$$
     whence $n_j^\top p \le c_j$ and $p \in H_j^-$.
3. *Explicit lattice witness $q \in \Lambda_N^2 \cap \mathrm{SAT}(H(\mathbf{i}')) \cap G_{a, b}$:* Symmetrically, walking backwards along $L_b$ from $w_{b-1}$ in direction $-(p_b, q_b)$ to the smallest integer $s^\star \ge 1$ with $n_a^\top q \ge c_a + 1$ yields $q \in [-2Q^3, Q^3]^2 \subset \Lambda_N^2$ satisfying $q \in H_b^- \cap G_{a, b}$, automatically $q \in H_j^-$ for $j > b$, and $q \in H_j^-$ for $j < a$ via the double buffer $R_{s_{r'}} \cup L_{s_r}$ ($\theta_j \le u - 2W$) and the $\ge 9$ Farey fractions in the right half of $L_{s_r}$.

Applying Corollary 4.4 of Knoblauch & Diethe (2026) yields $|\Theta_b \times \mathcal{I}| \ge \prod_{r=1}^T |B_r| \ge \left(\frac{Q^2}{6 \times 10^4 T}\right)^T$.

**Part 3 (Upper bound).** Proven in full generality in Theorem 5 below. $\blacksquare$

---

### 3.3 Corollaries: Forced Forgetting and Equal-Precision Quantized Tasks

**Corollary 2.1 (Forced Forgetting with a Single-Task Suffix in $d = 2$).** *Let $A$ be **any** CL algorithm (no optimality assumed) for $(\Theta_b, \mathcal{Q}_{L, \varepsilon})$ in $d = 2$ ($\kappa \ge \frac{3}{2}$) whose total state fits in $B$ bits ($|\Theta_b \times \mathcal{I}| \le 2^B$). Whenever $1 \le T \le c_0 2^{\frac{2}{3} b}$ satisfies*
$$T \log_2\!\left(\frac{c_1\, 2^{\frac{2}{3} b}}{T}\right) > B,$$
*there exists a satisfiable sequence of at most $T + 1$ linear slabs after which $A$ outputs an infeasible parameter $\theta_{T+1} \notin \mathrm{SAT}_{1:T+1}$.*

*Proof.* By pigeonhole, two distinct tuples $\mathbf{i} \neq \mathbf{i}'$ reach the same state $A(H(\mathbf{i})) = A(H(\mathbf{i}'))$. Appending the single separating slab $G_{a, b}$ yields two satisfiable length-$(T+1)$ histories $H(\mathbf{i}) G_{a, b}$ and $H(\mathbf{i}') G_{a, b}$ on which $A$ produces the identical output $\theta_{T+1}$; since $\mathrm{SAT}(H(\mathbf{i})) \cap \mathrm{SAT}(H(\mathbf{i}')) \cap \mathrm{SAT}(G_{a, b}) = \emptyset$, $\theta_{T+1}$ violates one of them. $\blacksquare$

**Corollary 2.2 (Quantized-Task and Strictly Equal-Precision Bounds in $d = 2$).**
1. *In Theorem 2(1), every normal $m_k$ satisfies $\|m_k\|_\infty \le 2 Q \le 2 N^{1/3}$ and $|m_k^\top w_k| \le 4 Q N \le 4 N^{4/3}$. Thus the full $\Omega(2^{\frac{2}{3} b})$ lower bound holds in Model 3 whenever $b_x \ge \lceil \frac{1}{3} b \rceil + 3$ and $b_y \ge \lceil \frac{4}{3} b \rceil + 5$.*
2. *Under **strictly equal fixed-point precision** $b_\theta = b_x = b_y = b$ (with $\theta \in \frac{R}{N}\Lambda_N^2$, $x \in \frac{L}{N}\mathbb{Z}^2$, $y \in \frac{RL}{N}\mathbb{Z}$, $N = 2^{b-1}$, and $\kappa = RL/\varepsilon$ a power of $2$ satisfying $2 \le \kappa \le N / 2^8$), restricting $\theta$ to the dyadic subgrid of resolution $N_{\mathrm{eff}} := 2^{\lfloor \frac{3}{4}\log_2(N/\kappa) \rfloor - 3} \mid N$ yields exact $b$-bit fixed-point $(x, y, \theta)$ with $Q = \lfloor N_{\mathrm{eff}}^{1/3} \rfloor$ and $2\kappa S_{\mathrm{pow}} \mid N$, giving*
   $$\log_2 |\Theta_b \times \mathcal{I}| = \Omega\!\left(\left(\frac{2^b}{\kappa}\right)^{\frac{1}{2}}\right).$$

*Proof of (2).* Since $N/\kappa \ge 2^8$, we have $N_{\mathrm{eff}} \ge 8$ and $Q = \lfloor N_{\mathrm{eff}}^{1/3} \rfloor \ge 2$. Set $Q_{\mathrm{pow}} := 2^{\lceil \log_2(2Q) \rceil} < 4 Q \le 4 N_{\mathrm{eff}}^{1/3}$ and $S_{\mathrm{pow}} := N_{\mathrm{eff}} Q_{\mathrm{pow}}$. Then
$$2\kappa S_{\mathrm{pow}} = 2\kappa N_{\mathrm{eff}} Q_{\mathrm{pow}} < 8 \kappa N_{\mathrm{eff}}^{4/3} \le 8\kappa \cdot \left(\frac{(N/\kappa)^{3/4}}{8}\right)^{4/3} = \frac{N}{2} < N.$$
Since $2\kappa S_{\mathrm{pow}}$ and $N$ are both powers of $2$, we have $2\kappa S_{\mathrm{pow}} \mid N$ (and hence $2\kappa Q_{\mathrm{pow}} \mid N$ and $\kappa \mid N$). For each vertex-cutting normal $m_k$ ($\|m_k\|_\infty \le 2Q \le Q_{\mathrm{pow}}$, $\|m_k\|_1 \le 2 Q_{\mathrm{pow}}$) and $r_k := m_k^\top w_k - 1$ ($|r_k| \le S_{\mathrm{pow}} + 1 \le 2 S_{\mathrm{pow}}$, since $w_k \in [0, N_{\mathrm{eff}}]^2$ and $m_k$ has opposite signs), choose
$$x_k := \frac{\varepsilon}{2 R Q_{\mathrm{pow}}}\, m_k = \frac{N}{2\kappa Q_{\mathrm{pow}}} \cdot \frac{L}{N}\, m_k, \qquad y_k := \frac{\varepsilon}{2 S_{\mathrm{pow}}}\, r_k - \varepsilon = \left(\frac{N}{2\kappa S_{\mathrm{pow}}}\, r_k - \frac{N}{\kappa}\right)\frac{RL}{N}.$$
Because $2\kappa S_{\mathrm{pow}} \mid N$, both $x_k \in \frac{L}{N}\mathbb{Z}^2$ and $y_k \in \frac{RL}{N}\mathbb{Z}$ lie **exactly** on the $b$-bit fixed-point task grids. Moreover, $\|x_k\|_2 \le \|x_k\|_1 \le \frac{\varepsilon}{2 R Q_{\mathrm{pow}}}(2 Q_{\mathrm{pow}}) = \frac{\varepsilon}{R} = \frac{L}{\kappa} \le \frac{L}{2} < L$ and $|y_k| \le \varepsilon + \varepsilon = 2\varepsilon \le RL$ (as $\kappa \ge 2$). For every $\theta = \frac{R}{N_{\mathrm{eff}}} z_{\mathrm{sub}} \in [-R, R]^2$, we have $|\theta^\top x_k| \le R \|x_k\|_1 \le \varepsilon$ and $y_k - \varepsilon \le -\varepsilon \le \theta^\top x_k$, so $|y_k - \theta^\top x_k| \le \varepsilon \iff m_k^\top z_{\mathrm{sub}} \le r_k$ identically on $[-R, R]^2$. The identical scaling realizes $G_{a, a+1}$ (since $\|-n_{a+1}\|_\infty \le Q < Q_{\mathrm{pow}}$ and $|-c_{a+1}| \le Q N_{\mathrm{eff}} < S_{\mathrm{pow}}$). Thus all $2^{M_{\mathrm{eff}}}$ histories with $M_{\mathrm{eff}} = \Omega(N_{\mathrm{eff}}^{2/3}) = \Omega((2^b/\kappa)^{1/2})$ are exact in the $b_\theta = b_x = b_y = b$ model. $\blacksquare$

---

## 4. Exact Minimax Exponent $\frac{d(d-1)}{d+1}$ for All Dimensions $d \ge 2$

We now prove from first principles that the exact lattice-polytope exponent $\alpha(d) = \frac{d(d-1)}{d+1}$ is achieved for **every** dimension $d \ge 2$—matching the Bárány–Vershik (1992) upper bound—along with the horizon-dependent lower bound $\Omega_d(T \log(M_d(b)/T))$ for small-to-moderate $T$.

### 4.1 The Tilted Shallow Paraboloid and Pairwise Independence

Fix $d \ge 2$ and $N = 2^{b-1}$ sufficiently large relative to $d$; explicitly,
$$N \ge \max\!\left((3000\, d^{3/2})^{\frac{d+1}{d}},\; (20000\, d)^{\frac{d+1}{d-1}}\right).$$
Set
$$L_{\max} := \left\lfloor \frac{N}{4 d} \right\rfloor, \qquad \rho := 4\sqrt{d}\cdot (4N)^{\frac{1}{d+1}}, \qquad \delta := \frac{\rho^2}{N} = 16 d \cdot 4^{\frac{2}{d+1}} N^{-\frac{d-1}{d+1}} \le \frac{16 \cdot 4^{2/3}}{20000} < \frac{1}{400}.$$
For any shift-tilt pair $(\alpha, \beta) \in [0, 1) \times [0, 1)^{d-1}$, define the tilted shallow paraboloid epigraph in $\mathbb{R}^d = \mathbb{R}^{d-1} \times \mathbb{R}$:
$$\mathcal{E}_{\alpha, \beta} := \left\{(x, z) \in \mathbb{R}^{d-1} \times \mathbb{R} : z \ge g_{\alpha, \beta}(x)\right\}, \qquad g_{\alpha, \beta}(x) := \frac{\|x\|_2^2}{N} + \beta^\top x - \alpha.$$
For every integer vector $x \in [-L_{\max}, L_{\max}]^{d-1} \cap \mathbb{Z}^{d-1}$, let $z_{\alpha, \beta}(x) := \lceil g_{\alpha, \beta}(x) \rceil \in \mathbb{Z}$ and define the vertical residual
$$r_{\alpha, \beta}(x) := z_{\alpha, \beta}(x) - g_{\alpha, \beta}(x) = (-g_{\alpha, \beta}(x)) \bmod 1 \in [0, 1).$$
Note that for all $x \in [-L_{\max}, L_{\max}]^{d-1}$,
$$|z_{\alpha, \beta}(x)| \le \frac{(d-1) L_{\max}^2}{N} + (d-1) L_{\max} + 2 \le \frac{N}{16} + \frac{N}{4} + 2 < \frac{N}{2} < N,$$
so $(x, z_{\alpha, \beta}(x)) \in \Lambda_N^d$. Define the $\delta$-shell $\mathcal{S}(\alpha, \beta) := \{(x, z_{\alpha, \beta}(x)) : x \in [-L_{\max}, L_{\max}]^{d-1} \cap \mathbb{Z}^{d-1},\; r_{\alpha, \beta}(x) < \delta\}$ and the convex lattice polytope
$$P_{\alpha, \beta} := \mathrm{conv}\!\left(\mathcal{E}_{\alpha, \beta} \cap \Lambda_N^d\right) \subset [-N, N]^d.$$

**Lemma 3 (Exact Pairwise Independence of Residuals).** *When $(\alpha, \beta) \sim \mathrm{Unif}([0, 1) \times [0, 1)^{d-1})$, for every pair of distinct integer vectors $x \neq x' \in \mathbb{Z}^{d-1}$, the residuals $r_{\alpha, \beta}(x)$ and $r_{\alpha, \beta}(x')$ are **exact independent** $\mathrm{Unif}[0, 1)$ random variables.*

*Proof.* Set $U := r_{\alpha, \beta}(x) = (\alpha - \frac{\|x\|^2}{N} - \beta^\top x) \bmod 1$ and $V := r_{\alpha, \beta}(x')$, and let $D := (V - U) \bmod 1 = \left(\frac{\|x\|^2 - \|x'\|^2}{N} + \beta^\top(x - x')\right) \bmod 1$.
1. Conditional on any fixed $\beta \in [0, 1)^{d-1}$, $D$ is deterministic while $\alpha \sim \mathrm{Unif}[0, 1)$, so $U \mid \beta \sim \mathrm{Unif}[0, 1)$. Hence $U \sim \mathrm{Unif}[0, 1)$ is independent of $\beta$, and therefore independent of $D$.
2. Because $x \neq x'$, there exists a coordinate $j \in \{1, \dots, d-1\}$ with $k := x_j - x'_j \in \mathbb{Z} \setminus \{0\}$. Conditional on $\beta_{-j}$, as $\beta_j \sim \mathrm{Unif}[0, 1)$, the map $s \mapsto (k s + \text{const}) \bmod 1$ wraps $[0, 1)$ around itself $|k|$ times uniformly: the preimage of any interval $[0, t) \subset [0, 1)$ is a union of $|k|$ disjoint intervals of length $t/|k|$, having total Lebesgue measure $t$. Thus $D \sim \mathrm{Unif}[0, 1)$.
3. Since $U, D \stackrel{\text{i.i.d.}}{\sim} \mathrm{Unif}[0, 1)$, the pair $(U, V) = (U, (U + D) \bmod 1)$ is uniform on $[0, 1)^2$. $\blacksquare$

For any center $c \in \mathbb{R}^{d-1}$, define the tangent linear functional to $\partial \mathcal{E}_{\alpha, \beta}$ at $c$:
$$h_c(x, z) := z - \left(\frac{2 c^\top x - \|c\|_2^2}{N} + \beta^\top x - \alpha\right).$$
A direct algebraic expansion yields the **exact quadratic identity**:
$$h_c(x, z) = \big(z - g_{\alpha, \beta}(x)\big) + \frac{\|x - c\|_2^2}{N} \qquad \forall (x, z) \in \mathbb{R}^d. \tag{1}$$
In particular, $h_c(x, z) \ge \frac{\|x - c\|_2^2}{N}$ for all $(x, z) \in \mathcal{E}_{\alpha, \beta}$.

### 4.2 Theorem 3: Exact Saturation Exponent and Horizon Bound for All $d \ge 2$

**Theorem 3 (Sharp Minimax Complexity for All Dimensions $d \ge 2$).** *Let $d \ge 2$, $\kappa = RL/\varepsilon \ge \frac{3}{2}$, and $b \ge b_0(d)$ ($N = 2^{b-1}$). Then there exist positive constants $c_d, c'_d, c''_d$ depending only on $d$ such that every weakly optimal CL algorithm $A$ for $(\Theta_b, \mathcal{Q}_{L, \varepsilon})$ (and every finite-state weakly optimal algorithm on $[-R, R]^d$) satisfies:*
1. *(Saturation lower bound)* *There exists a lattice polytope $P_{\alpha, \beta} \subset \Lambda_N^d$ possessing $M \ge c''_d\, 2^{\frac{d(d-1)}{d+1}\, b}$ pairwise vertex-disjoint edges, yielding $2^M$ histories of length $M$ pairwise separated by a single slab in $\mathcal{Q}_{L, \varepsilon}$. Hence for all $T \ge 1$,*
   $$\log_2 |\Theta_b \times \mathcal{I}| \ge \min\!\left\{T,\; c''_d\, 2^{\frac{d(d-1)}{d+1}\, b}\right\},$$
   *and at saturation ($T \ge c''_d\, 2^{\frac{d(d-1)}{d+1}\, b}$),*
   $$\log_2 |\Theta_b \times \mathcal{I}| = \Theta_d\!\left(2^{\frac{d(d-1)}{d+1}\, b}\right).$$
2. *(Horizon lower bound matching replay)* *For every horizon $1 \le T \le c_d\, 2^{\frac{d-1}{d+1}\, b}$, there exist at least $\left(\frac{c'_d\, 2^{\frac{d(d-1)}{d+1}\, b}}{T}\right)^T$ histories of length $T$ pairwise separated on both $\Theta_b$ and $[-R, R]^d$ by a single slab in $\mathcal{Q}_{L, \varepsilon}$. Consequently,*
   $$\log_2 |\{A(H) : H \in \mathcal{Q}_{L, \varepsilon}^{\le T}\}| \ge T \log_2\!\left(\frac{c'_d\, 2^{\frac{d(d-1)}{d+1}\, b}}{T}\right) = \Omega_d(T b).$$

*Proof.*

**Part 1 (Double-Active Boxes and Cone-Ratio Exposed-Edge Localization).**
Place $M_0 := \left\lfloor \frac{L_{\max}}{20\rho} \right\rfloor^{d-1}$ grid centers $c_1, \dots, c_{M_0} \in [-L_{\max}/2, L_{\max}/2]^{d-1}$ at pairwise Euclidean distance $\ge 20\rho$ (so the open balls $B(c_m, 10\rho)$ are pairwise disjoint and contained in $[-L_{\max}, L_{\max}]^{d-1}$). Inside each ball $B(c_m, \rho)$, define two disjoint sub-balls
$$B_m^- := B\!\left(c_m - \frac{\rho}{2} e_1,\; \frac{\rho}{4}\right), \qquad B_m^+ := B\!\left(c_m + \frac{\rho}{2} e_1,\; \frac{\rho}{4}\right).$$
Notice that every $x^- \in B_m^-$ and $x^+ \in B_m^+$ satisfy $\|x^\pm - c_m\|_2 < \frac{3}{4}\rho$ and $\|x^+ - x^-\|_2 \ge \frac{\rho}{2}$. Each sub-ball contains an axis-aligned cube of side length $\frac{\rho}{2\sqrt{d-1}} \ge 2$, hence at least $K_{\mathrm{pts}} \ge \left(\frac{\rho}{4\sqrt{d}}\right)^{d-1}$ integer lattice points.

Let $X_m^\pm := |\{x \in B_m^\pm \cap \mathbb{Z}^{d-1} : r_{\alpha, \beta}(x) < \delta\}|$. By Lemma 3, $X_m^\pm$ is a sum of $K_{\mathrm{pts}}$ pairwise-independent $\mathrm{Bernoulli}(\delta)$ indicators, with mean
$$\mu := \mathbb{E}[X_m^\pm] = K_{\mathrm{pts}} \delta \ge \left(\frac{\rho}{4\sqrt{d}}\right)^{d-1} \frac{\rho^2}{N} = \frac{\rho^{d+1}}{(4\sqrt{d})^{d-1} N} = (4\sqrt{d})^2 \cdot 4 = 64 d \ge 128$$
and variance $\mathrm{Var}(X_m^\pm) = K_{\mathrm{pts}} \delta(1 - \delta) \le \mu$. By the second-moment (Paley–Zygmund) inequality,
$$\Pr(X_m^\pm \ge 1) \ge \frac{\mu^2}{\mathbb{E}[(X_m^\pm)^2]} = \frac{\mu^2}{\mu^2 + \mathrm{Var}(X_m^\pm)} \ge \frac{\mu}{\mu + 1} \ge \frac{128}{129} > \frac{3}{4}.$$
By a union bound, $\Pr(X_m^- \ge 1 \text{ and } X_m^+ \ge 1) > \frac{1}{2}$ for every $m \in [M_0]$. By linearity of expectation, there exists a deterministic $(\alpha, \beta) \in [0, 1) \times [0, 1)^{d-1}$ for which at least $M \ge \frac{1}{2} M_0 = \Omega_d\!\left(N^{\frac{d(d-1)}{d+1}}\right)$ boxes are *double-active* ($X_m^- \ge 1$ and $X_m^+ \ge 1$).

We claim that every double-active box $m$ yields an **exposed edge** $e_m = [p_m, q_m]$ of $P_{\alpha, \beta}$ with both endpoints $p_m = (x_{p_m}, z_{p_m})$ and $q_m = (x_{q_m}, z_{q_m})$ satisfying $x_{p_m}, x_{q_m} \in B(c_m, 10\rho)$.
Fix a double-active box $m$, and pick $p^- = (x^-, z^-) \in \mathcal{S}(\alpha, \beta)$ with $x^- \in B_m^-$ and $p^+ = (x^+, z^+) \in \mathcal{S}(\alpha, \beta)$ with $x^+ \in B_m^+$. By (1),
$$h_{c_m}(p^\pm) = r_{\alpha, \beta}(x^\pm) + \frac{\|x^\pm - c_m\|_2^2}{N} < \frac{\rho^2}{N} + \frac{(3\rho/4)^2}{N} < \frac{2\rho^2}{N}.$$
Let $F_0 := \arg\min_{w \in P_{\alpha, \beta}} h_{c_m}(w)$ be the minimizing exposed face of the finite polytope $P_{\alpha, \beta}$, and pick any vertex $p_m = (x_{p_m}, z_{p_m}) \in V(P_{\alpha, \beta}) \cap F_0$. By (1),
$$\frac{\|x_{p_m} - c_m\|_2^2}{N} \le h_{c_m}(p_m) \le h_{c_m}(p^-) < \frac{2\rho^2}{N} \implies \|x_{p_m} - c_m\|_2 < \sqrt{2}\, \rho.$$
- **Case 1 ($\dim F_0 \ge 1$):** Since $F_0$ is a face of $P_{\alpha, \beta}$ of dimension $\ge 1$, $p_m$ is incident to some edge $e_m = [p_m, q_m] \subseteq F_0$ of $P_{\alpha, \beta}$. Then $h_{c_m}(q_m) = h_{c_m}(p_m) < \frac{2\rho^2}{N}$, so $\|x_{q_m} - c_m\|_2 < \sqrt{2}\, \rho < 10\rho$.
- **Case 2 ($F_0 = \{p_m\}$):** Since $\|x^+ - x^-\|_2 \ge \frac{\rho}{2}$, by the triangle inequality at least one of $p^-, p^+$—call it $p^\star = (x^\star, z^\star)$—satisfies $\|x^\star - x_{p_m}\|_2 \ge \frac{\rho}{4}$. Set $u := \frac{x^\star - x_{p_m}}{\|x^\star - x_{p_m}\|_2} \in S^{d-2}$. Let $E(p_m) \subset V(P_{\alpha, \beta})$ be the set of vertices adjacent to $p_m$ in the 1-skeleton of $P_{\alpha, \beta}$. Because $P_{\alpha, \beta}$ is a finite polytope and $p^\star \in P_{\alpha, \beta}$, $p^\star - p_m$ lies in the tangent cone at $p_m$:
  $$p^\star - p_m = \sum_{q \in E(p_m)} \lambda_q (q - p_m), \qquad \lambda_q \ge 0.$$
  Applying $h_{c_m}$ and $u^\top(\cdot)$:
  $$\sum_{q \in E(p_m)} \lambda_q \big(h_{c_m}(q) - h_{c_m}(p_m)\big) = h_{c_m}(p^\star) - h_{c_m}(p_m) < \frac{2\rho^2}{N},$$
  $$\sum_{q \in E(p_m)} \lambda_q\, u^\top (x_q - x_{p_m}) = \|x^\star - x_{p_m}\|_2 \ge \frac{\rho}{4} > 0.$$
  Since $h_{c_m}(q) - h_{c_m}(p_m) > 0$ for every $q \in E(p_m)$ (as $F_0 = \{p_m\}$ is the unique minimizer), there must exist a neighbor $q_m = (x_{q_m}, z_{q_m}) \in E(p_m)$ with $u^\top(x_{q_m} - x_{p_m}) > 0$ and
  $$\frac{h_{c_m}(q_m) - h_{c_m}(p_m)}{u^\top (x_{q_m} - x_{p_m})} \le \frac{h_{c_m}(p^\star) - h_{c_m}(p_m)}{\|x^\star - x_{p_m}\|_2} < \frac{2\rho^2/N}{\rho/4} = \frac{8\rho}{N}.$$
  Using (1) and $u^\top(x_{q_m} - x_{p_m}) \le \|x_{q_m} - x_{p_m}\|_2 \le \|x_{q_m} - c_m\|_2 + \sqrt{2}\rho$, setting $r := \|x_{q_m} - c_m\|_2$ gives
  $$\frac{r^2}{N} \le h_{c_m}(q_m) < \frac{2\rho^2}{N} + \frac{8\rho}{N}(r + \sqrt{2}\rho) \implies r^2 - 8\rho r - 14\rho^2 < 0 \implies r < (4 + \sqrt{30})\rho < 10\rho.$$

Since the balls $B(c_m, 10\rho)$ are pairwise disjoint, the $M \ge \frac{1}{2} M_0 = \Omega_d\!\left(N^{\frac{d(d-1)}{d+1}}\right)$ exposed edges $\{e_m = [p_m, q_m]\}$ are pairwise vertex-disjoint. Applying Lemma 2 and Corollary 4.4 of Knoblauch & Diethe (2026) proves Part 1 (with the matching upper bound from Theorem 5).

---

**Part 2 (Macro-Block Horizon Construction for $1 \le T \le c_d\, 2^{\frac{d-1}{d+1} b}$).**
Place $2T$ disjoint macro-balls $C_1, \dots, C_{2T} \subset [-L_{\max}/2, L_{\max}/2]^{d-1}$ of radius $R_{\mathrm{blk}} := \frac{L_{\max}}{20 (2T)^{\frac{1}{d-1}}}$ whose centers $C_r^\star$ have pairwise Euclidean distance $\ge 10 R_{\mathrm{blk}}$. Assume $T \le c_d N^{\frac{d-1}{d+1}}$ with $c_d$ small enough that $R_{\mathrm{blk}} \ge \frac{N}{10\rho}$ and $R_{\mathrm{blk}} \ge 40\rho$. Pack each macro-ball $C_r$ with $K_0 = \Omega_d\!\left((R_{\mathrm{blk}} / \rho)^{d-1}\right) = \Omega_d\!\left(N^{\frac{d(d-1)}{d+1}} / T\right)$ sub-box centers $c_{r, j} \in C_r$ at pairwise distance $\ge 20\rho$.

Call a sub-box $c_{r, j}$ *single-active* if $B(c_{r, j}, \rho/2)$ contains at least one point of $\mathcal{S}(\alpha, \beta)$. By the same Paley–Zygmund bound as in Part 1, $\Pr(c_{r, j} \text{ is single-active}) > \frac{3}{4}$. By linearity of expectation and Markov's inequality on the $2T$ macro-balls, there exists a deterministic $(\alpha, \beta)$ for which at least $T$ macro-balls—reindexed $C_1, \dots, C_T$—each contain $K \ge \frac{1}{2} K_0 = \Omega_d\!\left(N^{\frac{d(d-1)}{d+1}} / T\right)$ single-active sub-box centers.

For each active center $c_m$, let $h_m^\star := \min_{w \in P_{\alpha, \beta}} h_{c_m}(w) \in [0, \frac{2\rho^2}{N})$, and define its supporting half-space
$$H_m^+ := \left\{(x, z) \in \mathbb{R}^d : z \ge L_m(x)\right\}, \qquad L_m(x) := \frac{2 c_m^\top x - \|c_m\|_2^2}{N} + \beta^\top x - \alpha + h_m^\star.$$
By (1), we have the exact identity
$$g_{\alpha, \beta}(x) - L_m(x) = \frac{\|x - c_m\|_2^2}{N} - h_m^\star \qquad \forall x \in \mathbb{R}^{d-1}. \tag{2}$$

For each tuple $\mathbf{i} = (i_1, \dots, i_T) \in [K]^T$, form the length-$T$ history $H(\mathbf{i}) := (H_{1, i_1}^+, \dots, H_{T, i_T}^+)$. Given $\mathbf{i} \neq \mathbf{i}'$, pick $r \in [T]$ with $a := i_r \neq i'_r =: b$ inside macro-ball $C_r$, with centers $c_a, c_b \in C_r$ satisfying $20\rho \le D_{ab} := \|c_b - c_a\|_2 \le 2 R_{\mathrm{blk}}$. Define the single test half-space
$$G_{a, b} := \left\{(x, z) \in \mathbb{R}^d : z \le \frac{L_a(x) + L_b(x)}{2} - \frac{1}{8}\right\}.$$
Clearly $H_a^+ \cap H_b^+ \cap G_{a, b} = \emptyset$ over all of $\mathbb{R}^d$. To construct the lattice witness $p \in \Lambda_N^d \cap \mathrm{SAT}(H(\mathbf{i})) \cap G_{a, b}$, let $\bar{c} := \frac{c_a + c_b}{2} \in C_r$, $u := \frac{c_b - c_a}{D_{ab}}$, and $s := \frac{2N}{D_{ab}}$. Since $D_{ab} \ge 20\rho$ and $R_{\mathrm{blk}} \ge \frac{N}{10\rho}$, we have $s \le \frac{N}{10\rho} \le R_{\mathrm{blk}}$. Let $x^{(p)} \in \mathbb{Z}^{d-1}$ be the nearest integer vector to $\bar{c} + s u$, so $\delta_x := x^{(p)} - (\bar{c} + s u)$ satisfies $\|\delta_x\|_2 \le \frac{\sqrt{d}}{2}$. Since $2(c_b - c_a)^\top \bar{c} - (\|c_b\|^2 - \|c_a\|^2) = 0$,
$$L_b(x^{(p)}) - L_a(x^{(p)}) = \frac{2 D_{ab} s}{N} + \frac{2(c_b - c_a)^\top \delta_x}{N} + (h_b^\star - h_a^\star) \ge 4 - \frac{2 R_{\mathrm{blk}} \sqrt{d}}{N} - \frac{2\rho^2}{N} > 4 - \frac{1}{2} - \frac{1}{2} = 3.$$
Hence the interval $\left[L_a(x^{(p)}),\; \frac{L_a(x^{(p)}) + L_b(x^{(p)})}{2} - \frac{1}{8}\right]$ has length $> \frac{3}{2} - \frac{1}{8} = \frac{11}{8} > 1$, so it contains an integer $z^{(p)} := \lceil L_a(x^{(p)}) \rceil \in \mathbb{Z}$. Set $p := (x^{(p)}, z^{(p)}) \in \mathbb{Z}^d$.
- Clearly $p \in H_a^+ \cap G_{a, b}$, and $\|x^{(p)}\|_\infty \le \frac{1}{2} L_{\max} + 2 R_{\mathrm{blk}} + 1 \le L_{\max}$, so $|z^{(p)}| \le \frac{N}{2} < N$ and $p \in \Lambda_N^d$.
- For **every** active center $c_j$ in any other macro-ball $C_{r'}$ ($r' \neq r$): we have $\|x^{(p)} - c_a\|_2 \le \|x^{(p)} - \bar{c}\|_2 + \|\bar{c} - c_a\|_2 \le s + \frac{\sqrt{d}}{2} + R_{\mathrm{blk}} \le 2.5 R_{\mathrm{blk}}$, while $\|c_j - C_r^\star\|_2 \ge 9 R_{\mathrm{blk}}$ and $\|x^{(p)} - C_r^\star\|_2 \le 2.5 R_{\mathrm{blk}}$, so $\|x^{(p)} - c_j\|_2 \ge 6.5 R_{\mathrm{blk}}$. By (2),
  $$z^{(p)} - L_j(x^{(p)}) \ge L_a(x^{(p)}) - L_j(x^{(p)}) = \frac{\|x^{(p)} - c_j\|_2^2 - \|x^{(p)} - c_a\|_2^2}{N} + h_a^\star - h_j^\star \ge \frac{(6.5^2 - 2.5^2) R_{\mathrm{blk}}^2 - 2\rho^2}{N} > 0,$$
  hence $p \in H_j^+$.
Symmetrically, $x^{(q)} := \mathrm{round}(\bar{c} - s u)$ and $z^{(q)} := \lceil L_b(x^{(q)}) \rceil$ produce $q \in \Lambda_N^d \cap \mathrm{SAT}(H(\mathbf{i}')) \cap G_{a, b}$. By Lemma 1 and Corollary 4.4 of Knoblauch & Diethe (2026), $|\{A(H) : H \in \mathcal{Q}_{L, \varepsilon}^{\le T}\}| \ge K^T \ge \left(\frac{c'_d N^{\frac{d(d-1)}{d+1}}}{T}\right)^T$. Since $T \le c_d N^{\frac{d-1}{d+1}}$, $\log_2(M_d(b)/T) \ge \frac{(d-1)^2}{d+1} b - O_d(1) = \Omega_d(b)$. $\blacksquare$

**Corollary 3.1 (Forced Forgetting in $\mathbb{R}^d$).** *For any $d \ge 2$ and $\kappa \ge \frac{3}{2}$, any $B$-bit CL algorithm on $(\Theta_b, \mathcal{Q}_{L, \varepsilon})$ fails on some satisfiable sequence of $T + 1$ slabs whenever $1 \le T \le c_d 2^{\frac{d-1}{d+1} b}$ and $T \log_2(c'_d 2^{\frac{d(d-1)}{d+1} b}/T) > B$, or whenever $1 \le T \le c''_d 2^{\frac{d(d-1)}{d+1} b}$ and $T > B$.*

---

## 5. Elementary Explicit Paraboloid Lower Bound for All $d \ge 2$ (Lean 4 Certified)

Theorem 3 achieves the sharp exponent $\frac{d(d-1)}{d+1}$ via a probabilistic tilt $(\alpha, \beta)$. To provide a completely explicit, deterministic, zero-probabilistic-method refutation of $O(\mathrm{poly}(d, b))$ memory in every dimension $d \ge 2$ that is directly machine-checked in Lean 4.24.0 + Mathlib (`lean/Solution.lean`), we establish the following algebraic construction.

**Theorem 4 (Explicit Integer Paraboloid Lower Bound for All $d \ge 2$).** *Let $d \ge 2$, $\kappa = RL/\varepsilon \ge \frac{3}{2}$, and $N = 2^{b-1} \ge d - 1$. Set $K := \left\lfloor \sqrt{\frac{N}{d-1}} \right\rfloor \ge 1$ and $M_{\mathrm{par}} := \left\lfloor \frac{K+1}{2} \right\rfloor (K + 1)^{d-2}$. Then there is an **explicit** family of $2^{M_{\mathrm{par}}}$ histories of length $M_{\mathrm{par}}$ pairwise separated on both $\Theta_b$ and $[-R, R]^d$ by a single slab in $\mathcal{Q}_{L, \varepsilon}$. Hence*
$$\log_2 |\Theta_b \times \mathcal{I}| \ge M_{\mathrm{par}} \ge c_d \cdot 2^{\frac{d-1}{2}\, b}, \qquad c_d := \frac{1}{3\big(2(d-1)\big)^{(d-1)/2}} > 0.$$

*Proof.* For each $x \in \{0, 1, \dots, K\}^{d-1}$, define the lattice point $p_x := (x, \|x\|_2^2) \in \Lambda_N^d$ (since $\|x\|_2^2 \le (d-1) K^2 \le N$). For each $x \in \{0, \dots, K\}^{d-1}$, define the integer half-space
$$F_x := \left\{(y, z) \in \mathbb{R}^{d-1} \times \mathbb{R} : z - 2 x^\top y + \|x\|_2^2 \ge 1\right\}.$$
Evaluated at any $p_y = (y, \|y\|_2^2)$ ($y \in \{0, \dots, K\}^{d-1}$), the left-hand side equals $\|y - x\|_2^2 \in \mathbb{Z}_{\ge 0}$, which is $0$ for $y = x$ and $\ge 1$ for all $y \neq x$. Hence $p_x \notin F_x$ and $p_y \in F_x$ for all $y \neq x$.

Partition $\{0, \dots, K\}^{d-1}$ into $M_{\mathrm{par}}$ disjoint adjacent pairs $(x, x')$ where $x' = x + e_1$ and $x_1 \in \{0, 2, 4, \dots, 2\lfloor (K-1)/2 \rfloor\}$. For each pair $(x, x')$, define the single integer test half-space
$$G_{x, x'} := \left\{(y, z) \in \mathbb{R}^d : \ell_{x, x'}(y, z) \le 0\right\}, \qquad \ell_{x, x'}(y, z) := z - (x + x')^\top y + x^\top x'.$$
1. At $p_x$: $\ell_{x, x'}(x, \|x\|^2) = \|x\|^2 - \|x\|^2 - (x')^\top x + x^\top x' = 0$, so $p_x \in G_{x, x'}$. Symmetrically, $p_{x'} \in G_{x, x'}$.
2. For **every** $(y, z) \in F_x \cap F_{x'} \subset \mathbb{R}^d$, averaging the defining inequalities of $F_x$ and $F_{x'}$ gives
   $$z - (x + x')^\top y + \frac{\|x\|_2^2 + \|x'\|_2^2}{2} \ge 1.$$
   Since $\frac{\|x\|_2^2 + \|x'\|_2^2}{2} - x^\top x' = \frac{1}{2}\|x' - x\|_2^2 = \frac{1}{2}$, subtracting $\frac{1}{2}$ gives
   $$\ell_{x, x'}(y, z) \ge 1 - \frac{1}{2} = +\frac{1}{2} > 0,$$
   so $F_x \cap F_{x'} \cap G_{x, x'} = \emptyset$ over **all of $\mathbb{R}^d$**.

For each choice vector $\sigma \in \{0, 1\}^{M_{\mathrm{par}}}$ selecting $F_x$ or $F_{x'}$ from each pair, the $2^{M_{\mathrm{par}}}$ histories are pairwise separated by $G_{x, x'}$ (realized via Lemma 1). Corollary 4.4 gives $|\Theta_b \times \mathcal{I}| \ge 2^{M_{\mathrm{par}}}$. Finally, since $K \ge 1$ gives $\lfloor (K+1)/2 \rfloor \ge (K+1)/3$ and $(K+1)^2 > N/(d-1) = 2^b/(2(d-1))$, we obtain $M_{\mathrm{par}} \ge \frac{1}{3}(K+1)^{d-1} \ge c_d \cdot 2^{\frac{d-1}{2} b}$. $\blacksquare$

**Corollary 4.1 (Equal-Precision Fixed-Point Lower Bound in All $d \ge 2$).** *Suppose $\kappa = RL/\varepsilon$ is a power of $2$ with $2 \le \kappa \le \frac{N}{64 d^2}$ ($N = 2^{b-1}$). Under strictly equal fixed-point precision $b_\theta = b_x = b_y = b$ ($\theta \in \frac{R}{N}\Lambda_N^d$, $x \in \frac{L}{N}\mathbb{Z}^d$, $y \in \frac{RL}{N}\mathbb{Z}$), restricting $\theta$ to the dyadic subgrid of resolution $N_{\mathrm{eff}} := 2^{\lfloor \frac{2}{3}\log_2(\frac{N}{8\kappa\sqrt{d}}) \rfloor} \mid N$ yields exact $b$-bit fixed-point $(x, y, \theta)$ in Theorem 4 and hence*
$$\log_2 |\Theta_b \times \mathcal{I}| = \Omega_d\!\left(\left(\frac{2^b}{\kappa}\right)^{\frac{d-1}{3}}\right).$$

*Proof.* Set $K := \lfloor \sqrt{N_{\mathrm{eff}} / (d-1)} \rfloor$. Every normal $a \in \mathbb{Z}^d$ in Theorem 4 ($F_x$ with $a = (2x, -1)$ and $G_{x, x'}$ with $a = (-(x+x'), 1)$) satisfies $\|a\|_1 \le 2(d-1) K + 1 \le 3\sqrt{d}\sqrt{N_{\mathrm{eff}}}$, and every threshold $c$ satisfies $|c| \le N_{\mathrm{eff}}$. Let $A_{\mathrm{pow}} := 2^{\lceil \log_2(3\sqrt{d}\sqrt{N_{\mathrm{eff}}}) \rceil} < 6\sqrt{d}\sqrt{N_{\mathrm{eff}}}$ and $S_{\mathrm{pow}} := A_{\mathrm{pow}} N_{\mathrm{eff}}$. Then
$$\kappa S_{\mathrm{pow}} < 6\kappa\sqrt{d}\, N_{\mathrm{eff}}^{3/2} \le 6\kappa\sqrt{d}\cdot \frac{N}{8\kappa\sqrt{d}} = \frac{3}{4} N < N,$$
so $\kappa S_{\mathrm{pow}} \mid N$ (both being powers of $2$). Setting $x_{\mathrm{task}} := \frac{\varepsilon}{R A_{\mathrm{pow}}} a = \frac{N}{\kappa A_{\mathrm{pow}}}\frac{L}{N} a \in \frac{L}{N}\mathbb{Z}^d$ and $y_{\mathrm{task}} := \frac{\varepsilon}{S_{\mathrm{pow}}} c - \varepsilon = (\frac{N}{\kappa S_{\mathrm{pow}}} c - \frac{N}{\kappa})\frac{RL}{N} \in \frac{RL}{N}\mathbb{Z}$ gives $\|x_{\mathrm{task}}\|_2 \le \|x_{\mathrm{task}}\|_1 \le \frac{\varepsilon}{R} = \frac{L}{\kappa} \le \frac{L}{2} < L$, $|y_{\mathrm{task}}| \le 2\varepsilon \le RL$, $|\theta^\top x_{\mathrm{task}}| \le \varepsilon$, and $y_{\mathrm{task}} - \varepsilon \le -\varepsilon \le \theta^\top x_{\mathrm{task}}$ on all of $[-R, R]^d$. Hence $|y_{\mathrm{task}} - \theta^\top x_{\mathrm{task}}| \le \varepsilon \iff a^\top z_{\mathrm{sub}} \le c$ identically on $[-R, R]^d$, yielding $M_{\mathrm{par}} = \Omega_d(K^{d-1}) = \Omega_d(N_{\mathrm{eff}}^{\frac{d-1}{2}}) = \Omega_d((2^b/\kappa)^{\frac{d-1}{3}})$. $\blacksquare$

---

## 6. Matching Upper Bounds and Continuous-Parameter Impossibility

### 6.1 Theorem 5: Canonical Replay and Convex Lattice Polytope Upper Bounds

**Theorem 5 (Matching Upper Bounds for $(\Theta_b, \mathcal{Q}_{L, \varepsilon})$).** *For every $d \ge 1$, $T \ge 1$, $b \ge 2$, and $\kappa > 0$, there exist weakly optimal CL algorithms (satisfying both (i$'$) and (ii) of Definition 2.4) for $(\Theta_b, \mathcal{Q}_{L, \varepsilon})$ achieving:*
1. *(Canonical replay for arbitrary continuous tasks $(x, y) \in \mathcal{Q}_{L, \varepsilon}$)* *Reachable state space over all histories of length $t \le T$ at most*
   $$B_{\mathrm{replay}}(T, d, b) \le T \cdot \big(2 d^2 \log_2(2N + 1) + 3\big) + d \log_2(2N + 1) + 1 = O(T d^2 b) \text{ bits}.$$
   *For quantized $b$-bit tasks $\mathcal{Q}_{L, \varepsilon, b, b}$, canonicalized replay (indexing distinct feasible sets in $\mathrm{SAT}_{\mathcal{Q}_{L, \varepsilon, b, b}}$) preserves extensionality (ii) and uses at most $O(T d b)$ bits.*
2. *(Exact $T$-independent saturation ceiling via convex lattice polytopes)* *State size independent of $T$ (valid for all $T \ge 1$, even $T = \infty$) at most*
   $$B_{\mathrm{poly}}(d, b) := \log_2 \mathcal{L}(N, d) + d \log_2(2N + 1) + 1 = O_d\!\left(2^{\frac{d(d-1)}{d+1}\, b}\right) \text{ bits},$$
   *where $\mathcal{L}(N, d)$ is the number of distinct convex lattice polytopes contained in $\Lambda_N^d$. Moreover, an elementary vertex-list representation achieves $O_d\!\left(b \cdot 2^{\frac{d(d-1)}{d+1}\, b}\right)$ bits (with a self-contained 5-line proof in $d = 2$). Switching from canonical replay for $t \le T^\star$ to polytope storage for $t > T^\star$ yields a single globally weakly optimal algorithm whose reachable state space within every horizon $T$ uses $O_d\!\left(\min\{T d^2 b,\, 2^{\frac{d(d-1)}{d+1} b}\}\right)$ bits (and $O(\min\{Tb,\, 2^{\frac{2}{3} b}\})$ in $d = 2$).*

*Proof.*
**Part 1 (Self-contained Schläfli–Cover half-space counting).** Let $n := |\Theta_b| = (2N + 1)^d$. We first show that the number of distinct closed half-space subsets $\{\theta \in \Theta_b : w^\top \theta \le c\}$ (over all $w \in \mathbb{R}^d, c \in \mathbb{R}$) is at most $2 \sum_{k=0}^d \binom{n-1}{k} \le 2 n^d$ (for $n \ge 2$). Indeed, every realizable dichotomy of a finite point set $X \subset \mathbb{R}^d$ of size $n$ by a closed half-space can be realized by a strict open half-space (perturbing $c$ by a tiny $\eta > 0$ so no point of $X$ lies on the boundary). By the classic Schläfli–Cover recurrence (Cover, 1965), letting $C(n, d)$ be the maximum number of strict linear threshold dichotomies on $n$ points in $\mathbb{R}^d$: adding an $n$-th point $x_n$ splits an existing dichotomy iff some separating hyperplane passes through $x_n$, which corresponds to a dichotomy of the remaining $n - 1$ points projected from $x_n$ into $\mathbb{R}^{d-1}$, giving $C(n, d) \le C(n - 1, d) + C(n - 1, d - 1)$ with $C(1, d) = 2$ and $C(n, 0) = 2$. Induction yields $C(n, d) \le 2 \sum_{k=0}^d \binom{n-1}{k} \le 2 n^d$ (using $\sum_{k=0}^d \binom{n-1}{k} \le n^d$ for $n \ge 2$).

Every linear slab $\{|y - \theta^\top x| \le \varepsilon\}$ is the intersection of two closed half-spaces $\{\theta^\top x \le y + \varepsilon\}$ and $\{-\theta^\top x \le -y + \varepsilon\}$. Thus the number of distinct sets $\mathrm{SAT}(x, y) \subseteq \Theta_b$ across **all** continuous $(x, y) \in \mathbb{R}^d \times \mathbb{R}$ is at most $M_{\mathrm{slab}} := (2 n^d)^2 = 4 n^{2d}$. Assigning each distinct set $S \in \mathrm{SAT}_{\mathcal{Q}}$ a canonical index in $\{1, \dots, M_{\mathrm{slab}}\}$ (taking $\lceil \log_2 M_{\mathrm{slab}} \rceil \le 2 d^2 \log_2(2N+1) + 3$ bits), the algorithm that stores the tuple of canonical indices of $\mathrm{SAT}(\hat{P}_1), \dots, \mathrm{SAT}(\hat{P}_t)$ (at most $\sum_{t=0}^T M_{\mathrm{slab}}^t \le 2 M_{\mathrm{slab}}^T$ distinct tuples over $t \le T$, adding at most $1$ bit for history length) and outputs the lexicographically first point of $\mathrm{SAT}_{1:t}$ (when nonempty) depends on $\hat{P}_t$ solely through $\mathrm{SAT}(\hat{P}_t)$, hence satisfies both (i$'$) and (ii) of Definition 2.4. For quantized $b$-bit tasks $\mathcal{Q}_{L, \varepsilon, b, b}$, indexing the distinct sets in $\mathrm{SAT}_{\mathcal{Q}_{L, \varepsilon, b, b}}$ (at most $|\mathcal{Q}_{L, \varepsilon, b, b}| \le (2^b + 1)^{d+1}$ sets) similarly preserves (ii) while using $O(db)$ bits per task ($O(Tdb)$ total).

**Part 2 (Convex lattice polytope representation).** For **any** history $H$ of linear slabs, $\mathrm{SAT}_{\Theta_b}(H) = P_H \cap \Theta_b$ where $P_H \subset \mathbb{R}^d$ is a convex polytope. Therefore $\mathrm{SAT}_{\Theta_b}(H) = \mathrm{conv}(\mathrm{SAT}_{\Theta_b}(H)) \cap \Theta_b$: two histories have the same feasible subset of $\Theta_b$ if and only if they have the same lattice convex hull $\mathrm{conv}(\frac{N}{R}\mathrm{SAT}_{\Theta_b}(H)) \subseteq \Lambda_N^d$. Thus the intersection algorithm of Proposition 4.1 of Knoblauch & Diethe (2026)—maintaining $I_t = \mathrm{SAT}_{1:t}$ indexed by the canonical bijection onto the set of lattice polytopes in $\Lambda_N^d$ (plus one empty-set symbol)—requires at most $\lceil \log_2(\mathcal{L}(N, d) + 1) \rceil$ bits of auxiliary state $\mathcal{I}$, is independent of $T$, and is weakly optimal.

- By **Bárány & Vershik (1992)** (*On the number of convex lattice polytopes*, Geom. Funct. Anal. 2(4):381–393, Theorem 1), the number $N(d, V)$ of unimodular affine equivalence classes of full-dimensional convex lattice polytopes of volume $\le V$ satisfies $\log_2 N(d, V) = \Theta_d(V^{\frac{d-1}{d+1}})$. Every full-dimensional polytope in $\Lambda_N^d$ has volume $V \le (2N)^d$, and each unimodular affine map $z \mapsto A z + t$ embedding a fixed representative into $\Lambda_N^d$ is uniquely determined by the images of $d + 1$ affinely independent vertices (at most $(2N+1)^{d(d+1)} = 2^{O(d^2 \log N)}$ labeled embeddings per class; lower-dimensional polytopes lie in affine hyperplanes specified by $O(d^2 \log N)$ bits and recurse to dimension $\le d - 1$). Since $O(d^2 \log N) = o_d(N^{\frac{d(d-1)}{d+1}})$ for $d \ge 2$, the labeled count satisfies $\log_2 \mathcal{L}(N, d) = \Theta_d\!\left(N^{\frac{d(d-1)}{d+1}}\right) = \Theta_d\!\left(2^{\frac{d(d-1)}{d+1}\, b}\right)$.
- By **Andrews (1963)** (*A lower bound for the volume of strictly convex bodies with many boundary lattice points*, Trans. AMS 106:270–279), every convex lattice polytope in $\Lambda_N^d$ has at most $V_{\max}(N, d) = O_d\!\left(N^{\frac{d(d-1)}{d+1}}\right)$ vertices; explicitly listing those vertices (each taking $d \log_2(2N+1)$ bits) gives an elementary representation in $O_d\!\left(b \cdot 2^{\frac{d(d-1)}{d+1}\, b}\right)$ bits.
- *Self-contained proof of $V_{\max}(N, 2) = O(N^{2/3})$ (Jarník, 1926):* The edges of any convex lattice polygon $P \subseteq [-N, N]^2$ are distinct nonzero integer vectors $v_1, \dots, v_k \in \mathbb{Z}^2 \setminus \{0\}$ with $\sum_{i=1}^k \|v_i\|_1 \le 8N$ (its $\ell_1$-perimeter is bounded by the perimeter of $[-N, N]^2$). For any integer $r \ge 1$, there are at most $(2r + 1)^2 - 1 \le 8 r^2$ nonzero integer vectors with $\|v\|_1 \le r$. Choose $r := \lfloor (k / 16)^{1/2} \rfloor$; then at least $k/2$ of the $k$ edges satisfy $\|v_i\|_1 > r$, so $8N \ge \frac{k}{2} r = \Omega(k^{3/2})$, whence $k = O(N^{2/3})$. $\blacksquare$

---

### 6.2 Theorem 6: Continuous Parameter Space $\Theta = [-R, R]^d$ with Finite-State Algorithms

**Theorem 6 (Continuous $\Theta = [-R, R]^d$ under Model 2).** *Let $d \ge 2$ and $\kappa = RL/\varepsilon \ge \frac{3}{2}$, and consider continuous parameters $\Theta = [-R, R]^d$.*
1. *(Unquantized tasks)* *If $\mathcal{Q} = \mathcal{Q}_{L, \varepsilon}$, then **no** weakly optimal CL algorithm can have a finite state space $\mathcal{S} \subseteq \Theta \times \mathcal{I}$—even at horizon $T = 1$.*
2. *(Exact transfer to continuous $\Theta$ for any matching task class)* *For any task class $\mathcal{Q} \subseteq \mathcal{Q}_{L, \varepsilon}$—specifically, $\mathcal{Q} = \mathcal{Q}_{L, \varepsilon}$ in Theorems 2, 3, and 4, and quantized $\mathcal{Q} = \mathcal{Q}_{L, \varepsilon, b_x, b_y}$ under the explicit precision hypotheses of Corollaries 2.2 and 4.1—every memory lower bound proved for $(\Theta_b, \mathcal{Q})$ holds verbatim for every finite-state weakly optimal CL algorithm on continuous $\Theta = [-R, R]^d$. (Note that Theorem 3 uses real-valued task parameters in $\mathcal{Q}_{L, \varepsilon}$, while Theorems 2(1) and 4 transfer to quantized tasks via Corollaries 2.2 and 4.1.)*

*Proof.*
1. For any $M \ge 1$, pick $M$ **pairwise non-antipodal** unit vectors $u_1, \dots, u_M \in S^{d-1}$ on the open upper semicircle—explicitly, $u_i := (\cos\phi_i, \sin\phi_i, 0, \dots, 0)$ with $\phi_i = \frac{i\pi}{M+1} \in (0, \pi)$—and form the half-spaces $H_i^- := \{\theta \in [-R, R]^d : u_i^\top \theta \le 0\}$ (realizable in $\mathcal{Q}_{L, \varepsilon}$ by Lemma 1). For any $i < j$, we have $u_j \neq \pm u_i$, so $v := u_i + u_j \neq 0$, $w := u_j - u_i \neq 0$, $u_i^\top v = u_j^\top v = 1 + u_i^\top u_j > 0$, and $u_j^\top w = -u_i^\top w = 1 - u_i^\top u_j > 0$. Set $t := \frac{1 + u_i^\top u_j}{1 - u_i^\top u_j} + 1 > 0$, and choose $\eta := \frac{R}{2 + 2t} > 0$ so that $p := \eta(v + t w)$ and $q := \eta(v - t w)$ lie in $[-R, R]^d$. Then $u_i^\top p = u_j^\top q = -\eta(1 - u_i^\top u_j) < 0$ (so $p \in H_i^-$, $q \in H_j^-$), while their midpoint $\frac{p+q}{2} = \eta v$ satisfies $u_i^\top (\eta v) = u_j^\top (\eta v) = \eta(1 + u_i^\top u_j) > 0$, so $\eta v \notin H_i^- \cup H_j^-$. Moreover, the single half-space $G_{i, j} := \{\theta : v^\top \theta \ge \eta(1 + u_i^\top u_j)\}$ contains $p$ and $q$ (since $v^\top p = v^\top q = 2\eta(1 + u_i^\top u_j)$) while $H_i^- \cap H_j^- \cap G_{i, j} = \emptyset$. Hence the $M$ single-task histories $(H_1^-), \dots, (H_M^-)$ are pairwise separated by a single slab in $\mathcal{Q}_{L, \varepsilon}$. By Corollary 4.4, $|\mathcal{S}| \ge M$ for every $M \ge 1$.
2. In every lower-bound family $\mathcal{H}_{\mathrm{sep}}$ constructed in Theorems 2, 3, and 4 and Corollaries 2.2 and 4.1 (within its stated task class $\mathcal{Q}$), every feasibility witness $p, q$ lies in $\Theta_b \subset [-R, R]^d$, and every emptiness proof $\mathrm{SAT}_{\mathbb{R}^d}(H) \cap \mathrm{SAT}_{\mathbb{R}^d}(H') \cap \mathrm{SAT}_{\mathbb{R}^d}(G) = \emptyset$ holds over all of $\mathbb{R}^d$ (hence over $[-R, R]^d$). Thus the identical families $\mathcal{H}_{\mathrm{sep}}$ remain pairwise separated on continuous $\Theta = [-R, R]^d$. $\blacksquare$

---

## 7. Practical Takeaways and Resolution of `FRL-813`

Our theorems resolve Knoblauch & Diethe's Section 6.4 open problem (`FRL-813`) decisively:

1. **Yes—linear slabs in $\mathbb{R}^d$ ($d \ge 2$) force memory growth with $T$ up to an exponential-in-$(d, b)$ ceiling under any finite-precision bit model, refuting fixed $O(\mathrm{poly}(d, b))$ geometric summaries.** The memoryless clamping phenomenon of $d = 1$ intervals (Section 4.3 of Knoblauch & Diethe 2026) is a strictly one-dimensional artifact ($\alpha(1) = 0$). At $d = 2$, the exponent jumps discontinuously to $\alpha(2) = \frac{2}{3}$, and for general $d$ it climbs to $\alpha(d) = \frac{d(d-1)}{d+1} \to d - 1$.
2. **Double phase transition and minimax optimality of replay.** For realistic horizons $T \ll 2^{\frac{d-1}{d+1} b}$ (which encompasses essentially all practical continual learning horizons even at 16-bit or 32-bit precision once $d \ge 2$), the minimax memory scales linearly in $T$ ($\Omega_d(T b)$ bits), so **experience replay is minimax optimal up to dimension-dependent factors**, while any fixed-size summary (EWC, SI, fixed-size covariance/Fisher approximations, fixed-capacity buffers) is mathematically forced to forget after $T + 1$ tasks once $B < \Omega_d(T b)$.
3. **Geometric origin of memory.** Memory is governed neither by computational hardness (linear slab feasibility is in $\mathbf{P}$ via linear programming!) nor by non-convexity, nor even by simple non-nestedness of feasible sets (Theorem 1). Rather, it is governed by the **discrete curvature complexity** of convex lattice polytopes in $[-2^{b-1}, 2^{b-1}]^d$—the exact Bárány–Vershik / Andrews exponent $\frac{d(d-1)}{d+1}$.
4. **Machine-checked formalization.** The core framework, Lemma 1, Remark 1, the non-nested counterexample, Lemma 2, Theorem 4 (the explicit integer paraboloid $\Omega_d(2^{\frac{d-1}{2} b})$ bound for all $d \ge 2$), and Theorem 6 (both continuous transfer and $T = 1$ impossibility) are verified end to end in standalone Lean 4.24.0 + Mathlib (`lean/Solution.lean`; see [review/scope.md](review/scope.md) for the exact clause-by-clause audit).
