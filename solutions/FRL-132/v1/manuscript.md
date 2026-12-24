# Uniform Convergence of Values Implies the Constant Payoff Property in Regular Zero-Sum Repeated Games

**Yes.** In any regular two-player zero-sum repeated game with bounded stage payoffs—without any finiteness, countability, or compactness assumptions on the state, action, or signal spaces, and without assuming existence of a uniform strategic value—uniform convergence of the $n$-stage values $v_n \to v$ over the initial state space $S$ implies that for every $\varepsilon > 0$ there exists a horizon threshold $n_0 \in \mathbb{N}_{\ge 1}$ (independent of $s \in S$) such that for every $n \ge n_0$ and every $s \in S$, there exists a pair $(\sigma_n, \tau_n)$ of $\varepsilon$-optimal strategies in the $n$-stage game $G_n(s)$ satisfying
$$\sup_{0 \le t \le 1} \left| \frac{1}{n} \mathbb{E}^s_{\sigma_n, \tau_n}\!\left[\sum_{m=1}^{\lfloor t n \rfloor} f_m\right] - t v(s) \right| \;\le\; \frac{33}{32}\varepsilon \;<\; 3\varepsilon.$$
In fact, a strictly stronger decoupled statement holds (Corollary 1): for any $\varepsilon > 0$ and any independent prefix tolerance $\rho > 0$, there exist $\delta > 0$ and $n_0 \in \mathbb{N}_{\ge 1}$ (independent of $s$) such that for every $n \ge n_0$, every $s \in S$, and **every** $\delta$-optimal strategy $\tau_n$ of Player 2 in $G_n(s)$, Player 1 admits an $\varepsilon$-optimal strategy $\sigma_n$—a convex combination of at most $K + 1$ strategies, realizable as a single behavioral strategy under perfect recall—whose expected cumulative payoff tracks $t v(s)$ to within $\rho$ uniformly across all $t \in [0, 1]$.

This affirmatively resolves the first conjecture of Section 5.4 of Sylvain Sorin, Xavier Venel, and Guillaume Vigeral, *Asymptotic Properties of Optimal Trajectories in Dynamic Programming* (October 2009 manuscript, p. 5; *Sankhyā A* 72(1):237–245, 2010, pp. 243–244), as well as the general infinite-state, infinite-action, and imperfect-observation open problem highlighted in Section 5 of Ragel and Ziliotto (2024/2026). Every theorem, lemma, corollary, and behavioral realization result in Sections 2–5 (minimax value equivalence, Lemmas 1–3, Lemma 4 under framework R-Op, Lemma 5 under framework R-Stoc, Theorem 1 under both frameworks, Corollary 1 under both frameworks, and Proposition 7 for perfect-recall behavioral realization on arbitrary countably generated action spaces) is formally verified in standalone Lean 4.24.0 (`Solution.lean`, 11 certified targets, standard axioms only); see [the correspondence audit](review/scope.md).

---

## 1. Exact Problem Statement and Formal Model

### 1.1. The Sorin–Venel–Vigeral Conjecture (FRL-132)

Consider a two-player zero-sum repeated game in its recursive representation with nonempty state space $S$ (no finiteness, countability, or compactness assumption on $S$ or on the players' action or signal spaces is imposed) and bounded stage payoffs $(f_m)_{m \ge 1}$. Let $\Sigma$ and $\mathcal{T}$ be nonempty sets of strategies for Player 1 (maximizer) and Player 2 (minimizer). Each initial state $s \in S$ and strategy pair $(\sigma, \tau) \in \Sigma \times \mathcal{T}$ induces a probability space $(\Omega, \mathcal{F}, \mathbb{P}^s_{\sigma, \tau})$ with expectation $\mathbb{E}^s_{\sigma, \tau}$ on which each stage payoff $f_m : \Omega \to \mathbb{R}$ is measurable. (Using infinite-horizon strategy spaces $\Sigma, \mathcal{T}$ allows the same strategy sets to evaluate every finite-horizon game $G_n(s)$ and weighted game $G_N^\theta(s)$.)

We impose the following four standard structural hypotheses:

1. **(Boundedness)** There exists $C \in [0, \infty)$ such that $|f_m| \le C$ holds $\mathbb{P}^s_{\sigma, \tau}$-almost surely for all $m \ge 1$, $s \in S$, and $(\sigma, \tau) \in \Sigma \times \mathcal{T}$.
2. **(Finite-Horizon Values and Regularity)** For each $n \ge 1$ and $s \in S$, the $n$-stage average game $G_n(s)$ with payoff
   $$\gamma_n^s(\sigma, \tau) := \frac{1}{n} \mathbb{E}^s_{\sigma, \tau}\!\left[\sum_{m=1}^n f_m\right]$$
   has a value $v_n(s) \in [-C, C]$, meaning
   $$v_n(s) = \sup_{\sigma \in \Sigma} \inf_{\tau \in \mathcal{T}} \gamma_n^s(\sigma, \tau) = \inf_{\tau \in \mathcal{T}} \sup_{\sigma \in \Sigma} \gamma_n^s(\sigma, \tau).$$
   Equivalently (verified explicitly in Section 2.1), for every $\delta > 0$, both players admit $\delta$-optimal strategies in $G_n(s)$: a strategy $\sigma \in \Sigma$ is **$\delta$-optimal** for Player 1 in $G_n(s)$ if $\gamma_n^s(\sigma, \tau) \ge v_n(s) - \delta$ for all $\tau \in \mathcal{T}$, and a strategy $\tau \in \mathcal{T}$ is **$\delta$-optimal** for Player 2 in $G_n(s)$ if $\gamma_n^s(\sigma, \tau) \le v_n(s) + \delta$ for all $\sigma \in \Sigma$.

   The game is **regular**: there exists a function $v : S \to [-C, C]$ such that $v_n \to v$ uniformly over $S$,
   $$\lim_{n \to \infty} \|v_n - v\|_\infty := \lim_{n \to \infty} \sup_{s \in S} |v_n(s) - v(s)| = 0.$$
3. **(Finite-Mixture Convexity — Mix)** For every $s \in S$, $n \ge 1$, integer $d \ge 1$, strategies $\sigma^{(1)}, \dots, \sigma^{(d)} \in \Sigma$, and nonnegative weights $\lambda_1, \dots, \lambda_d \ge 0$ with $\sum_{i=1}^d \lambda_i = 1$, there exists a strategy $\sigma \in \Sigma$ such that for every $\tau \in \mathcal{T}$ and every $m \in \{1, \dots, n\}$,
   $$\mathbb{E}^s_{\sigma, \tau}[f_m] = \sum_{i=1}^d \lambda_i \mathbb{E}^s_{\sigma^{(i)}, \tau}[f_m].$$
   *(Section 5, Proposition 7 proves directly from standard extensive-form/repeated-game primitives that under perfect recall for Player 1 on any countably generated action space—covering all discrete, countable, and standard Borel spaces—every finite mixture of behavioral strategies is realized by a single behavioral strategy via recursive Bayes updating.)*
4. **(Recursive Representation)** We establish the main theorem under **either** of the two standard formalizations of a recursive repeated game:
   - **(R-Op) Recursive Shapley-Operator Framework** *(canonical Mertens–Sorin–Zamir recursive representation of repeated games with signals or incomplete information, as well as stochastic games whose finite-horizon weighted games satisfy the Shapley recursion)*:  
     Let $\mathcal{B}_b(S)$ be the space of bounded real-valued functions on $S$ with norm $\|h\|_\infty := \sup_{s \in S} |h(s)|$. There is a collection $\mathcal{V} \subseteq \mathcal{B}_b(S)$ containing $0$ and $v$ and closed under scalar multiplication (in particular, any $\|\cdot\|_\infty$-closed subspace $\mathcal{V} \subseteq \mathcal{B}_b(S)$ automatically contains $v = \lim_{n \to \infty} v_n$, and any $1$-Lipschitz operator on $\mathcal{V}$ extends uniquely to $\overline{\mathcal{V}} \ni v$) together with a $1$-Lipschitz operator $\Psi : \mathcal{V} \to \mathcal{V}$,
     $$\|\Psi(h_1) - \Psi(h_2)\|_\infty \le \|h_1 - h_2\|_\infty \qquad \forall h_1, h_2 \in \mathcal{V},$$
     such that for every finite horizon $N \ge 1$ and every positive stage-weight vector $\theta = (\theta_1, \dots, \theta_N) \in (0, \infty)^N$, the weighted $N$-stage game $G_N^\theta(s)$ with payoff $\gamma_N^{\theta, s}(\sigma, \tau) := \mathbb{E}^s_{\sigma, \tau}[\sum_{m=1}^N \theta_m f_m]$ has value $V_N^\theta(s) = U_1(s)$ given by the backward recursion
     $$U_{N+1} \equiv 0, \qquad U_m := \theta_m \cdot \Psi\!\left(\frac{U_{m+1}}{\theta_m}\right) \quad (m = N, N - 1, \dots, 1).$$
     Taking uniform weights $\theta_1 = \dots = \theta_n = 1/n$ immediately yields $\Psi^n(0) = n v_n$.
   - **(R-Stoc) Observable-State Stochastic Game Framework** *(arbitrary possibly infinite measurable state space $(S, \mathcal{S})$ and action sets $I, J$, requiring **no** assumption on weighted games $G_N^\theta$)*:  
     Play generates observable states $(s_m)_{m \ge 1}$ in a measurable space $(S, \mathcal{S})$ with $s_1 = s$ almost surely, measurable stage payoffs $f_m$, and behavioral opponent strategies $\mathcal{T}_{\mathrm{beh}} \subseteq \mathcal{T}$ such that every $\tau \in \mathcal{T}$ is a probability mixture over behavioral strategies $\tau^\xi \in \mathcal{T}_{\mathrm{beh}}$ with stage expectations $\mathbb{E}^s_{\sigma, \tau}[f_m] = \int \mathbb{E}^s_{\sigma, \tau^\xi}[f_m]\,\nu_\tau(d\xi)$. Assume:
     1. *(Measurable finite-horizon values)* For every $m \ge 1$, $v_m : S \to [-C, C]$ is $\mathcal{S}$-measurable (which implies that the uniform limit $v = \lim_{m \to \infty} v_m$ is also $\mathcal{S}$-measurable).
     2. *(Measurable $\delta$-optimal selectors and block-boundary continuation closure)* For every $m \ge 1$ and $\delta > 0$, there exist selectors $x \mapsto \sigma^{(m, \delta, x)} \in \Sigma$ and $x \mapsto \tau^{(m, \delta, x)} \in \mathcal{T}_{\mathrm{beh}}$ of $\delta$-optimal strategies in $G_m(x)$ such that:
        - *(Block concatenation)* Given block count $K \ge 2$, block length $L \ge 1$, $\delta > 0$, and non-negative tail horizons $M_1, \dots, M_K$, playing the first $L$ stages of $\sigma^{(L + M_r, \delta, s_{(r-1)L+1})}$ on each block $r \in \{1, \dots, K\}$ (depending only on the observed boundary state $s_{(r-1)L+1}$ and subsequent block-internal history) defines a valid strategy $\sigma_{\mathrm{cat}} \in \Sigma$ satisfying the standard Markov/tower disintegration at deterministic block boundaries against every behavioral $\tau \in \mathcal{T}_{\mathrm{beh}}$;
        - *(Opponent continuation and tail-switching)* For any $\sigma \in \Sigma$, $\tau \in \mathcal{T}_{\mathrm{beh}}$, initial state $x \in S$, block length $L \ge 1$, tail horizon $M \ge 1$, and $\delta > 0$, there exists a tail-switched opponent strategy $\tilde{\tau} \in \mathcal{T}$ and a continuation family $\omega \mapsto \sigma|_{\omega} \in \Sigma$ such that $(\sigma, \tilde{\tau})$ has the same expected sum of payoffs over stages $1, \dots, L$ and the same law of $s_{L+1}$ (tested against bounded measurable functions) as $(\sigma, \tau)$, while the expected sum of payoffs over stages $L + 1, \dots, L + M$ under $(\sigma, \tilde{\tau})$ disintegrates as $\mathbb{E}^x_{\sigma, \tilde{\tau}}\big[\mathbb{E}^{s_{L+1}}_{\sigma|_\omega, \tau^{(M, \delta, s_{L+1})}}[\sum_{m=1}^M f_m]\big]$.

### 1.2. Overview of the Main Results

- **Theorem 1 (Resolution of FRL-132, Section 4):** Under (Boundedness), (Finite-Horizon Values and Regularity), (Mix), and either (R-Op) or (R-Stoc), for every $\varepsilon > 0$ there exists $n_0 \in \mathbb{N}_{\ge 1}$ independent of $s$ such that for every $n \ge n_0$ and $s \in S$, there exists an $\varepsilon$-optimal pair $(\sigma_n, \tau_n) \in \Sigma \times \mathcal{T}$ in $G_n(s)$ with
  $$\sup_{0 \le t \le 1} \left| \frac{1}{n} \mathbb{E}^s_{\sigma_n, \tau_n}\!\left[\sum_{m=1}^{\lfloor t n \rfloor} f_m\right] - t v(s) \right| \le \frac{33}{32}\varepsilon < 3\varepsilon.$$
- **Corollary 1 (Decoupled Prefix Accuracy and Arbitrary Near-Optimal Opponent, Section 5):** For arbitrary independent $\varepsilon > 0$ and $\rho > 0$, there exist $\delta > 0$ and $n_0 \in \mathbb{N}_{\ge 1}$ (independent of $s$) such that for every $n \ge n_0$, every $s \in S$, and **every** $\delta$-optimal strategy $\tau_n$ of Player 2 in $G_n(s)$, Player 1 has an $\varepsilon$-optimal strategy $\sigma_n$ with uniform prefix deviation at most $\rho$. By symmetry ($f_m \mapsto -f_m$), the dual statement holds for any $\delta$-optimal $\sigma_n$ of Player 1.
- **Proposition 7 (Behavioral Realization of Finite Mixtures under Perfect Recall, Section 5):** In any repeated game with possibly imperfect observation, private signals, and countably generated Player-1 action space, every finite convex combination of behavioral strategies of Player 1 is realized in full-play distribution (and hence in all stage-payoff expectations, discharging (Mix)) by a single behavioral strategy against all behavioral and mixed strategies of Player 2.

---

## 2. Game-Value Preliminaries and Finite-Dimensional Convex Geometry

### 2.1. Equivalence of Minimax Value and $\delta$-Optimal Guarantees

For any nonempty strategy sets $\Sigma, \mathcal{T}$ and any bounded payoff function $u : \Sigma \times \mathcal{T} \to [-B, B]$, the condition
$$\forall \delta > 0,\; \exists \sigma \in \Sigma,\; \forall \tau \in \mathcal{T},\; u(\sigma, \tau) \ge V - \delta \qquad \text{and} \qquad \forall \delta > 0,\; \exists \tau \in \mathcal{T},\; \forall \sigma \in \Sigma,\; u(\sigma, \tau) \le V + \delta$$
is equivalent to
$$\sup_{\sigma \in \Sigma} \inf_{\tau \in \mathcal{T}} u(\sigma, \tau) = V = \inf_{\tau \in \mathcal{T}} \sup_{\sigma \in \Sigma} u(\sigma, \tau).$$
Indeed, weak minimax gives $\sup_\sigma \inf_\tau u \le \inf_\tau \sup_\sigma u$; the $\delta$-guarantees immediately force $V - \delta \le \sup_\sigma \inf_\tau u$ and $\inf_\tau \sup_\sigma u \le V + \delta$ for all $\delta > 0$, giving equality; conversely, strict inequality $V - \delta < \sup_\sigma \inf_\tau u$ and $\inf_\tau \sup_\sigma u < V + \delta$ yield the $\delta$-optimal witnesses. Moreover, $V$ is unique and satisfies $|V| \le B$. In particular, for a regular game with $|f_m| \le C$ a.s., $|v_n(s)| \le C$ and $|v(s)| \le C$ for all $n \ge 1$ and $s \in S$.

### 2.2. Three Self-Contained Convex Geometry Lemmas in $\mathbb{R}^K$

Fix $K \ge 1$. For $\vec{x}, \vec{y} \in \mathbb{R}^K$, write $\vec{x} \cdot \vec{y} := \sum_{j=1}^K x_j y_j$, $\|\vec{x}\|_2 := (\vec{x} \cdot \vec{x})^{1/2}$, $\|\vec{x}\|_1 := \sum_{j=1}^K |x_j|$, and $\|\vec{x}\|_\infty := \max_{1 \le j \le K} |x_j|$.

#### Lemma 1 (Strict Separating Hyperplane Theorem in $\mathbb{R}^K$)
*Let $K \ge 1$, and let $P, Q \subset \mathbb{R}^K$ be nonempty, disjoint, compact, convex sets. Then there exists $\vec{u} \in \mathbb{R}^K$ with $\|\vec{u}\|_1 = 1$ such that*
$$\sup_{\vec{a} \in P} (\vec{u} \cdot \vec{a}) \;<\; \inf_{\vec{b} \in Q} (\vec{u} \cdot \vec{b}).$$

**Proof.** The continuous function $(\vec{a}, \vec{b}) \mapsto \|\vec{b} - \vec{a}\|_2^2$ attains its minimum on the nonempty compact set $P \times Q$ at some $(\vec{a}_0, \vec{b}_0) \in P \times Q$. Since $P \cap Q = \emptyset$, $\vec{w} := \vec{b}_0 - \vec{a}_0 \neq \vec{0}$, so $\|\vec{w}\|_2^2 > 0$ and $\|\vec{w}\|_1 > 0$.

For any $\vec{a} \in P$ and $\theta \in (0, 1]$, convexity of $P$ gives $(1 - \theta)\vec{a}_0 + \theta \vec{a} \in P$, so minimality yields
$$\|\vec{b}_0 - \vec{a}_0\|_2^2 \le \|\vec{b}_0 - \vec{a}_0 - \theta(\vec{a} - \vec{a}_0)\|_2^2 = \|\vec{w}\|_2^2 - 2\theta\, \vec{w} \cdot (\vec{a} - \vec{a}_0) + \theta^2 \|\vec{a} - \vec{a}_0\|_2^2.$$
Dividing by $\theta > 0$ and letting $\theta \downarrow 0$ yields $\vec{w} \cdot (\vec{a} - \vec{a}_0) \le 0$, i.e., $\vec{w} \cdot \vec{a} \le \vec{w} \cdot \vec{a}_0$ for all $\vec{a} \in P$. Symmetrically, for any $\vec{b} \in Q$, convexity of $Q$ gives $\vec{w} \cdot \vec{b} \ge \vec{w} \cdot \vec{b}_0$. Hence
$$\sup_{\vec{a} \in P} (\vec{w} \cdot \vec{a}) = \vec{w} \cdot \vec{a}_0 = \vec{w} \cdot \vec{b}_0 - \|\vec{w}\|_2^2 < \vec{w} \cdot \vec{b}_0 = \inf_{\vec{b} \in Q} (\vec{w} \cdot \vec{b}).$$
Setting $\vec{u} := \vec{w} / \|\vec{w}\|_1$ preserves the strict inequality and satisfies $\|\vec{u}\|_1 = 1$. $\square$

#### Lemma 2 (Carathéodory's Theorem in $\mathbb{R}^K$)
*Let $K \ge 1$ and $E \subseteq \mathbb{R}^K$. Every point $\vec{a} \in \operatorname{conv}(E)$ can be expressed as a convex combination of at most $K + 1$ points of $E$: there exist $d \in \{1, \dots, K + 1\}$, points $\vec{e}_1, \dots, \vec{e}_d \in E$, and scalars $\lambda_1, \dots, \lambda_d \ge 0$ with $\sum_{i=1}^d \lambda_i = 1$ such that $\vec{a} = \sum_{i=1}^d \lambda_i \vec{e}_i$.*

**Proof.** Among all representations $\vec{a} = \sum_{i=1}^m \lambda_i \vec{e}_i$ with $m \ge 1$, $\vec{e}_i \in E$, $\lambda_i > 0$, and $\sum_{i=1}^m \lambda_i = 1$, pick one minimizing $m$. Suppose for contradiction that $m \ge K + 2$. Then the $m - 1 \ge K + 1$ vectors $\vec{e}_2 - \vec{e}_1, \dots, \vec{e}_m - \vec{e}_1 \in \mathbb{R}^K$ are linearly dependent, so there exist scalars $\alpha_2, \dots, \alpha_m \in \mathbb{R}$, not all zero, with $\sum_{i=2}^m \alpha_i(\vec{e}_i - \vec{e}_1) = \vec{0}$. Setting $\alpha_1 := -\sum_{i=2}^m \alpha_i$ gives $(\alpha_1, \dots, \alpha_m) \neq \vec{0}$ with $\sum_{i=1}^m \alpha_i = 0$ and $\sum_{i=1}^m \alpha_i \vec{e}_i = \vec{0}$. Since the sum vanishes and not all $\alpha_i$ are zero, at least one $\alpha_i > 0$. Setting $t_* := \min\{\lambda_i / \alpha_i : \alpha_i > 0\} > 0$ and $\lambda'_i := \lambda_i - t_* \alpha_i$ gives $\lambda'_i \ge 0$, $\sum_{i=1}^m \lambda'_i = 1$, $\sum_{i=1}^m \lambda'_i \vec{e}_i = \vec{a}$, and at least one index with $\lambda'_i = 0$. Deleting zero-weight terms yields a strictly shorter positive convex representation, contradicting minimality of $m$. Thus $m \le K + 1$. $\square$

#### Lemma 3 (Dual $\ell_\infty / \ell_1$ Distance Criterion)
*Let $K \ge 1$, $C \ge 0$, $E \subseteq [-C, C]^K$ be nonempty, $\vec{v} \in \mathbb{R}^K$, and $\eta > 0$. Suppose that for every $\vec{u} \in \mathbb{R}^K$ with $\|\vec{u}\|_1 = 1$, there exists $\vec{e}_{\vec{u}} \in E$ such that*
$$\vec{u} \cdot (\vec{e}_{\vec{u}} - \vec{v}) \;\ge\; -\eta.$$
*Then there exists $\vec{a} \in \operatorname{conv}(E)$ such that $\|\vec{a} - \vec{v}\|_\infty < 2\eta$.*

**Proof.** Let $D := \inf_{\vec{a} \in \operatorname{conv}(E)} \|\vec{a} - \vec{v}\|_\infty$. We claim $D \le \eta$. Suppose for contradiction that $D > \eta$, and set $\eta' := (\eta + D)/2 \in (\eta, D)$. Define $P := \overline{\operatorname{conv}(E)} \subseteq [-C, C]^K$ and $Q := \{\vec{b} \in \mathbb{R}^K : \|\vec{b} - \vec{v}\|_\infty \le \eta'\}$. Both $P$ and $Q$ are nonempty, compact, and convex subsets of $\mathbb{R}^K$. By continuity of $\vec{x} \mapsto \|\vec{x} - \vec{v}\|_\infty$, every $\vec{a} \in P$ satisfies $\|\vec{a} - \vec{v}\|_\infty \ge D > \eta'$, so $P \cap Q = \emptyset$.

By Lemma 1, there exists $\vec{u} \in \mathbb{R}^K$ with $\|\vec{u}\|_1 = 1$ such that $\sup_{\vec{a} \in P} (\vec{u} \cdot \vec{a}) < \inf_{\vec{b} \in Q} (\vec{u} \cdot \vec{b})$. Define $\vec{b}^* \in \mathbb{R}^K$ coordinatewise by $b^*_j := v_j - \eta' \operatorname{sgn}(u_j)$, where $\operatorname{sgn}(x) = 1$ if $x > 0$, $-1$ if $x < 0$, and $0$ if $x = 0$. Then $\|\vec{b}^* - \vec{v}\|_\infty \le \eta'$, so $\vec{b}^* \in Q$, and
$$\vec{u} \cdot \vec{b}^* = \vec{u} \cdot \vec{v} - \eta' \sum_{j=1}^K |u_j| = \vec{u} \cdot \vec{v} - \eta'.$$
Because $\vec{e}_{\vec{u}} \in E \subseteq P$, we obtain
$$\vec{u} \cdot \vec{e}_{\vec{u}} \le \sup_{\vec{a} \in P} (\vec{u} \cdot \vec{a}) < \inf_{\vec{b} \in Q} (\vec{u} \cdot \vec{b}) \le \vec{u} \cdot \vec{b}^* = \vec{u} \cdot \vec{v} - \eta' < \vec{u} \cdot \vec{v} - \eta,$$
contradicting $\vec{u} \cdot (\vec{e}_{\vec{u}} - \vec{v}) \ge -\eta$. Hence $D \le \eta < 2\eta$, so by definition of the infimum there exists $\vec{a} \in \operatorname{conv}(E)$ with $\|\vec{a} - \vec{v}\|_\infty < 2\eta$. $\square$

---

## 3. Perturbed Block Weights and Block-Weighted Value Approximation

Fix an integer $K \ge 2$, set $h := \frac{1}{2K} \in (0, \frac{1}{4}]$, and let $\vec{u} = (u_1, \dots, u_K) \in \mathbb{R}^K$ satisfy $\|\vec{u}\|_1 = \sum_{j=1}^K |u_j| = 1$. Define the perturbed block weights and tail sums:
$$w_j := \frac{1}{K} + h u_j \quad (j = 1, \dots, K), \qquad S_r := \sum_{j=r}^K w_j \quad (r = 1, \dots, K), \qquad S_{K+1} := 0.$$
Since $|u_j| \le \|\vec{u}\|_1 = 1$ and $h = \frac{1}{2K} \le \frac{1}{4}$, these weights satisfy three elementary properties:
1. $\frac{1}{2K} \le w_j \le \frac{3}{2K}$ for all $j \in \{1, \dots, K\}$ (in particular $w_j > 0$).
2. $S_r \le S_1 = 1 + h \sum_{j=1}^K u_j \le 1 + h \le \frac{5}{4}$ for all $r \in \{1, \dots, K\}$.
3. For all $r \in \{1, \dots, K - 1\}$, $S_{r+1} \ge w_K \ge \frac{1}{2K}$ and $w_r \le \frac{3}{2K}$, whence
   $$\frac{S_{r+1}}{w_r} \;\ge\; \frac{1 / (2K)}{3 / (2K)} \;=\; \frac{1}{3}.$$

For any integer block length $L \ge 1$ and any $r \in \{1, \dots, K - 1\}$, define the block stage weight $c_r := \frac{w_r}{L} > 0$ and the integer tail horizon
$$M_r := \left\lfloor \frac{S_{r+1}}{c_r} \right\rfloor = \left\lfloor \frac{L S_{r+1}}{w_r} \right\rfloor.$$
Because $\frac{L S_{r+1}}{w_r} \ge \frac{L}{3}$, whenever $\delta > 0$ and $N_\delta \in \mathbb{N}_{\ge 1}$ satisfy $\sup_{x \in S} |v_m(x) - v(x)| \le \delta$ for all $m \ge N_\delta$, choosing $L \ge 3 N_\delta + 3$ guarantees
$$M_r \ge N_\delta \ge 1, \qquad L \ge N_\delta \ge 1, \qquad L + M_r \ge N_\delta \ge 1 \qquad \forall r \in \{1, \dots, K - 1\}.$$
Moreover, by definition of the floor function, $0 \le \frac{S_{r+1}}{c_r} - M_r < 1$, which implies
$$0 \le S_{r+1} - c_r M_r < c_r = \frac{w_r}{L} \qquad \text{and} \qquad 0 \le S_r - c_r(L + M_r) = S_{r+1} - c_r M_r < c_r.$$

For any horizon $n \ge KL$ and strategy pair $(\sigma, \tau) \in \Sigma \times \mathcal{T}$, define the $K$ expected block-average payoffs from initial state $s \in S$:
$$A_j^s(\sigma, \tau) := \frac{1}{L} \mathbb{E}^s_{\sigma, \tau}\!\left[\sum_{m=(j-1)L+1}^{jL} f_m\right] \in [-C, C] \qquad (j = 1, \dots, K).$$

We now prove the uniform block-weighted guarantee independently under (R-Op) and under (R-Stoc).

### Lemma 4 (Block-Weighted Value Bound — Framework R-Op)
*Assume (R-Op), $|f_m| \le C$ ($C \ge 0$), $K \ge 2$, $\delta > 0$, and $N_\delta \in \mathbb{N}_{\ge 1}$ such that $\sup_{x \in S} |v_m(x) - v(x)| \le \delta$ for all $m \ge N_\delta$. Let $L \ge 3 N_\delta + 3$, and let $\theta = (\theta_1, \dots, \theta_{KL}) \in (0, \infty)^{KL}$ be the piecewise-constant stage weights $\theta_m := w_r / L = c_r$ for $(r - 1)L + 1 \le m \le rL$ ($r = 1, \dots, K$). Then the value $V_{KL}^\theta$ of $G_{KL}^\theta$ satisfies*
$$\left\| V_{KL}^\theta - S_1 v \right\|_\infty \;\le\; \frac{3C}{L} + 3K\delta.$$
*Consequently, for every $s \in S$, there exists a strategy $\sigma_{\vec{u}} \in \Sigma$ (namely any $\delta$-optimal strategy of Player 1 in $G_{KL}^\theta(s)$) satisfying, for every $\tau \in \mathcal{T}$,*
$$\sum_{j=1}^K w_j A_j^s(\sigma_{\vec{u}}, \tau) \;\ge\; S_1 v(s) - \left(\frac{3C}{L} + 5K\delta\right).$$

**Proof.** Let $U^{(r)} := U_{(r-1)L+1} \in \mathcal{V}$ for $r = 1, \dots, K$, with $U^{(K+1)} := U_{KL+1} \equiv 0$, so $V_{KL}^\theta = U^{(1)}$. For any constant $c > 0$, the map $T_c(h) := c \Psi(h / c)$ satisfies $T_c^L(h) = c \Psi^L(h / c)$ by induction on $L$. Because $\theta_m = c_r$ is constant across block $r$, the backward recursion of (R-Op) gives
$$U^{(r)} = c_r \Psi^L\!\left(\frac{U^{(r+1)}}{c_r}\right) \qquad (r = 1, \dots, K).$$
Set $E_r := \|U^{(r)} - S_r v\|_\infty$.

*Base case ($r = K$):* Since $U^{(K+1)} \equiv 0$, $c_K L = w_K = S_K$, and $\Psi^L(0) = L v_L$,
$$U^{(K)} = c_K \Psi^L(0) = c_K L v_L = S_K v_L \implies E_K = S_K \|v_L - v\|_\infty \le S_K \delta.$$

*Inductive step ($r \in \{1, \dots, K - 1\}$):* Because $\Psi$ is $1$-Lipschitz in $\|\cdot\|_\infty$, so is $\Psi^L$. Using $\Psi^L(\Psi^{M_r}(0)) = \Psi^{L + M_r}(0) = (L + M_r) v_{L + M_r}$ and the triangle inequality, split $U^{(r)} - S_r v$ into three pieces:
1. *(Propagating $E_{r+1}$):*
   $$\left\| c_r \Psi^L\!\left(\frac{U^{(r+1)}}{c_r}\right) - c_r \Psi^L\!\left(\frac{S_{r+1} v}{c_r}\right) \right\|_\infty \le c_r \left\| \frac{U^{(r+1)}}{c_r} - \frac{S_{r+1} v}{c_r} \right\|_\infty = E_{r+1}.$$
2. *(Replacing $\frac{S_{r+1}}{c_r} v$ by $M_r v_{M_r} = \Psi^{M_r}(0)$):*
   $$\begin{aligned}
   \left\| c_r \Psi^L\!\left(\frac{S_{r+1} v}{c_r}\right) - c_r \Psi^L\!\left(M_r v_{M_r}\right) \right\|_\infty
   &\le c_r \left\| \frac{S_{r+1}}{c_r} v - M_r v_{M_r} \right\|_\infty \\
   &\le \bigl(S_{r+1} - c_r M_r\bigr) \|v\|_\infty + c_r M_r \|v - v_{M_r}\|_\infty \\
   &\le c_r C + S_{r+1} \delta = \frac{w_r C}{L} + S_{r+1}\delta,
   \end{aligned}$$
   using $\|v\|_\infty \le C$, $0 \le S_{r+1} - c_r M_r < c_r$, $c_r M_r \le S_{r+1}$, and $\|v_{M_r} - v\|_\infty \le \delta$ (as $M_r \ge N_\delta$).
3. *(Comparing $c_r(L + M_r) v_{L + M_r}$ with $S_r v$):*
   $$\begin{aligned}
   \left\| c_r(L + M_r) v_{L + M_r} - S_r v \right\|_\infty
   &\le c_r(L + M_r) \|v_{L + M_r} - v\|_\infty + \bigl(S_r - c_r(L + M_r)\bigr) \|v\|_\infty \\
   &\le S_r \delta + c_r C = S_r \delta + \frac{w_r C}{L},
   \end{aligned}$$
   using $c_r(L + M_r) \le S_r$, $0 \le S_r - c_r(L + M_r) < c_r$, and $\|v_{L + M_r} - v\|_\infty \le \delta$ (as $L + M_r \ge N_\delta$).

Summing the three estimates yields
$$E_r \le E_{r+1} + \frac{2 w_r C}{L} + (S_r + S_{r+1})\delta \qquad (r = 1, \dots, K - 1).$$
Telescoping from $r = 1$ to $K - 1$ and adding $E_K \le S_K \delta$ gives
$$E_1 \le \frac{2C}{L}\sum_{r=1}^{K-1} w_r + \left(S_K + \sum_{r=1}^{K-1}(S_r + S_{r+1})\right)\delta \le \frac{2 S_1 C}{L} + \left(S_K + \frac{5}{2}(K - 1)\right)\delta.$$
Since $S_r \le S_1 \le \frac{5}{4}$ for every $r$, we have $2 S_1 \le \frac{5}{2} < 3$ and $S_K + \frac{5}{2}(K - 1) \le \frac{5}{2}K - \frac{5}{4} < 3K$, establishing $\|V_{KL}^\theta - S_1 v\|_\infty = E_1 \le \frac{3C}{L} + 3K\delta$.

Finally, because $G_{KL}^\theta(s)$ has value $V_{KL}^\theta(s)$, Player 1 admits a $\delta$-optimal strategy $\sigma_{\vec{u}} \in \Sigma$ in $G_{KL}^\theta(s)$, which satisfies, for every $\tau \in \mathcal{T}$,
$$\sum_{j=1}^K w_j A_j^s(\sigma_{\vec{u}}, \tau) = \gamma_{KL}^{\theta, s}(\sigma_{\vec{u}}, \tau) \ge V_{KL}^\theta(s) - \delta \ge S_1 v(s) - \frac{3C}{L} - (3K + 1)\delta \ge S_1 v(s) - \left(\frac{3C}{L} + 5K\delta\right),$$
using $3K + 1 \le 5K$ for $K \ge 2$. $\square$

### Lemma 5 (Direct Block-Concatenation Bound — Framework R-Stoc)
*Assume (R-Stoc), $|f_m| \le C$ ($C \ge 0$), $K \ge 2$, $\delta > 0$, and $N_\delta \in \mathbb{N}_{\ge 1}$ such that $\sup_{x \in S} |v_m(x) - v(x)| \le \delta$ for all $m \ge N_\delta$. Let $L \ge 3 N_\delta + 3$. Let $\sigma_{\vec{u}} \in \Sigma$ be the block-concatenation strategy from (R-Stoc) that plays, on each block $r \in \{1, \dots, K - 1\}$, the first $L$ stages of $\sigma^{(L + M_r, \delta, s_{(r-1)L+1})}$, and on block $K$, the strategy $\sigma^{(L, \delta, s_{(K-1)L+1})}$. Then for every $s \in S$ and every $\tau \in \mathcal{T}$,*
$$\sum_{j=1}^K w_j A_j^s(\sigma_{\vec{u}}, \tau) \;\ge\; S_1 v(s) - \left(\frac{3C}{L} + 5K\delta\right).$$

**Proof.** Fix $s \in S$. Because every $\tau \in \mathcal{T}$ is a probability mixture $\nu_\tau$ over behavioral strategies $\tau^\xi \in \mathcal{T}_{\mathrm{beh}}$ with $\mathbb{E}^s_{\sigma_{\vec{u}}, \tau}[f_m] = \int \mathbb{E}^s_{\sigma_{\vec{u}}, \tau^\xi}[f_m]\,\nu_\tau(d\xi)$, it suffices by linearity of integration to prove the bound for every behavioral opponent strategy $\tau \in \mathcal{T}_{\mathrm{beh}}$.

Fix $\tau \in \mathcal{T}_{\mathrm{beh}}$. By (R-Stoc)(1), $v_m$ ($m \ge 1$) and its uniform limit $v$ are $\mathcal{S}$-measurable and bounded by $C$, so all integrals of $v_{M_r}(s_{rL+1})$ and $v(s_{rL+1})$ below are well-defined and finite.

*Block $r \in \{1, \dots, K - 1\}$:* By the block-concatenation disintegration of (R-Stoc)(2), conditional on the stage-$((r - 1)L + 1)$ history $\omega$ ending at state $x := s_{(r-1)L+1}$, Player 1 plays $\sigma_1 := \sigma^{(L + M_r, \delta, x)}$ against a behavioral continuation $\tau_2 \in \mathcal{T}_{\mathrm{beh}}$ of $\tau$ for $L$ stages. Apply the tail-switching closure of (R-Stoc)(2) to $(\sigma_1, \tau_2, x, L, M_r, \delta)$ to obtain $\tilde{\tau} \in \mathcal{T}$ and continuation family $\omega' \mapsto \sigma_1|_{\omega'} \in \Sigma$.

By $\delta$-optimality of $\sigma_1$ in $G_{L + M_r}(x)$,
$$(L + M_r)\bigl(v_{L + M_r}(x) - \delta\bigr) \le \mathbb{E}^x_{\sigma_1, \tilde{\tau}}\!\left[\sum_{m=1}^{L} f_m\right] + \mathbb{E}^x_{\sigma_1, \tilde{\tau}}\!\left[\sum_{m=1}^{M_r} f_{L + m}\right].$$
The first term equals $\mathbb{E}^x_{\sigma_1, \tau_2}[\sum_{m=1}^L f_m]$ by the first-$L$-stage identity of tail-switching. In the second term, disintegrating at stage $L + 1$ and using $\delta$-optimality of $\tau^{(M_r, \delta, s_{L+1})}$ against $\sigma_1|_{\omega'}$ in $G_{M_r}(s_{L+1})$ bounds the tail sum above by
$$M_r \cdot \mathbb{E}^x_{\sigma_1, \tilde{\tau}}\bigl[v_{M_r}(s_{L+1}) + \delta\bigr] = M_r \cdot \mathbb{E}^x_{\sigma_1, \tau_2}\bigl[v_{M_r}(s_{L+1}) + \delta\bigr].$$
Since $M_r \ge N_\delta$ and $L + M_r \ge N_\delta$, replacing $v_{M_r}(s_{L+1})$ by $v(s_{L+1}) + \delta$ and $v_{L + M_r}(x)$ by $v(x) - \delta$ yields
$$(L + M_r)\bigl(v(x) - 4\delta\bigr) \le \mathbb{E}^x_{\sigma_1, \tau_2}\!\left[\sum_{m=1}^L f_m\right] + M_r\,\mathbb{E}^x_{\sigma_1, \tau_2}\bigl[v(s_{L+1})\bigr].$$
Multiply both sides by $c_r = w_r / L > 0$ (noting $c_r L = w_r$ and $c_r(L + M_r) \le S_r$), subtract $c_r(L + M_r) v(x)$, and add $(S_{r+1} - c_r M_r)(\mathbb{E}^x_{\sigma_1, \tau_2}[v(s_{L+1})] - v(x))$ to both sides. Because $0 \le S_{r+1} - c_r M_r < c_r$ and $|\mathbb{E}^x_{\sigma_1, \tau_2}[v(s_{L+1})] - v(x)| \le 2C$, the added term is at least $-2 c_r C = -\frac{2 w_r C}{L}$ while turning $c_r M_r$ into $S_{r+1}$ and $c_r(L + M_r)$ into $w_r + S_{r+1} = S_r$:
$$c_r\,\mathbb{E}^x_{\sigma_1, \tau_2}\!\left[\sum_{m=1}^L f_m\right] + S_{r+1}\,\mathbb{E}^x_{\sigma_1, \tau_2}\bigl[v(s_{L+1})\bigr] - S_r v(x) \ge -4 S_r \delta - \frac{2 w_r C}{L}.$$
Integrating over $\omega$ with respect to $\mathbb{P}^s_{\sigma_{\vec{u}}, \tau}$ via the block-concatenation disintegration yields
$$w_r A_r^s(\sigma_{\vec{u}}, \tau) + S_{r+1}\,\mathbb{E}^s_{\sigma_{\vec{u}}, \tau}\bigl[v(s_{rL+1})\bigr] - S_r\,\mathbb{E}^s_{\sigma_{\vec{u}}, \tau}\bigl[v(s_{(r-1)L+1})\bigr] \ge -4 S_r \delta - \frac{2 w_r C}{L}.$$

*Block $r = K$:* Since $M_K = 0$, $S_{K+1} = 0$, $S_K = w_K$, and $L \ge N_\delta$, $\delta$-optimality of $\sigma^{(L, \delta, x)}$ in $G_L(x)$ against $\tau_2$ gives $\frac{1}{L}\mathbb{E}^x_{\sigma^{(L,\delta,x)}, \tau_2}[\sum_{m=1}^L f_m] \ge v_L(x) - \delta \ge v(x) - 2\delta$. Multiplying by $w_K = S_K$ and integrating over $\omega$ gives
$$w_K A_K^s(\sigma_{\vec{u}}, \tau) - S_K\,\mathbb{E}^s_{\sigma_{\vec{u}}, \tau}\bigl[v(s_{(K-1)L+1})\bigr] \ge -2 S_K \delta \ge -4 S_K \delta - \frac{2 w_K C}{L}.$$

*Telescoping sum:* Summing the $K$ inequalities over $r = 1, \dots, K$, all intermediate boundary terms $S_{r+1}\,\mathbb{E}^s_{\sigma_{\vec{u}}, \tau}[v(s_{rL+1})]$ ($r = 1, \dots, K - 1$) cancel identically, while $s_1 = s$ almost surely and $S_{K+1} = 0$, yielding
$$\sum_{r=1}^K w_r A_r^s(\sigma_{\vec{u}}, \tau) - S_1 v(s) \ge -\frac{2C}{L}\sum_{r=1}^K w_r - 4\left(\sum_{r=1}^K S_r\right)\delta = -\frac{2 S_1 C}{L} - 4\left(\sum_{r=1}^K S_r\right)\delta.$$
Using $S_r \le S_1 \le \frac{5}{4}$ gives $2 S_1 \le \frac{5}{2} < 3$ and $4\sum_{r=1}^K S_r \le 5K$, completing the proof for all $\tau \in \mathcal{T}_{\mathrm{beh}}$ and hence for all $\tau \in \mathcal{T}$. $\square$

---

## 4. Proof of the Main Theorem (Resolution of FRL-132)

### Theorem 1 (Constant Payoff Property in Regular Zero-Sum Repeated Games)
*Assume (Boundedness), (Finite-Horizon Values and Regularity), (Mix), and either (R-Op) or (R-Stoc). Then for every $\varepsilon > 0$, there exists $n_0 \in \mathbb{N}_{\ge 1}$ (depending only on $\varepsilon$, $C$, and the uniform convergence modulus of $v_n \to v$, and independent of $s \in S$) such that for every $n \ge n_0$ and every initial state $s \in S$, there exists a pair $(\sigma_n, \tau_n) \in \Sigma \times \mathcal{T}$ of $\varepsilon$-optimal strategies in $G_n(s)$ satisfying*
$$\sup_{0 \le t \le 1} \left| \frac{1}{n} \mathbb{E}^s_{\sigma_n, \tau_n}\!\left[\sum_{m=1}^{\lfloor t n \rfloor} f_m\right] - t v(s) \right| \;\le\; \frac{33}{32}\varepsilon \;<\; 3\varepsilon.$$

**Proof.**

**Case 0 ($C = 0$).** If $C = 0$, then $f_m = 0$ almost surely for all $m$, so $\gamma_n^s(\sigma, \tau) = v_n(s) = v(s) = 0$ for all $n \ge 1$, $s \in S$, and $(\sigma, \tau) \in \Sigma \times \mathcal{T}$. Set $n_0 := 1$; since $\Sigma, \mathcal{T} \neq \emptyset$, any pair $(\sigma_n, \tau_n) \in \Sigma \times \mathcal{T}$ is $\varepsilon$-optimal in $G_n(s)$ with prefix error identically $0 \le \frac{33}{32}\varepsilon < 3\varepsilon$.

Henceforth assume $C > 0$, and fix $\varepsilon > 0$.

**Step 1 (Uniform parameter selection).** Define constants depending only on $\varepsilon$ and $C$:
$$K := \max\!\left(2,\; \left\lceil \frac{4C}{\varepsilon} \right\rceil\right) \in \mathbb{N}_{\ge 2}, \qquad h := \frac{1}{2K}, \qquad \eta := \frac{\varepsilon}{4}, \qquad \delta := \frac{\varepsilon}{16 K (5K + 2)}.$$
Immediately:
- $\frac{C}{K} \le \frac{\varepsilon}{4}$, so $2Ch = \frac{C}{K} \le \frac{\varepsilon}{4}$ and $\frac{2C}{K} \le \frac{\varepsilon}{2}$;
- since $K \ge 2$, $0 < \delta \le \frac{\varepsilon}{384} < \varepsilon$, and $(5K + 2)\delta = \frac{\varepsilon}{16K}$.

By regularity, choose $N_\delta \in \mathbb{N}_{\ge 1}$ (independent of $s$) such that $\sup_{x \in S} |v_m(x) - v(x)| \le \delta$ for all $m \ge N_\delta$, and define the uniform horizon threshold
$$n_0 := \max\!\left(K(3 N_\delta + 3),\; \left\lceil \frac{128 K^2 C}{\varepsilon} \right\rceil\right) \in \mathbb{N}_{\ge 1}.$$

Fix any $n \ge n_0$ and any initial state $s \in S$, and set $L := \lfloor n / K \rfloor$. Then:
1. $L \ge 3 N_\delta + 3 \ge 6$, so $L, M_r, L + M_r, n \ge N_\delta \ge 1$ for every $r \in \{1, \dots, K - 1\}$.
2. Since $L \ge 1$ and $n = KL + (n \bmod K) < KL + K \le 2KL$, we have $L \ge \frac{n}{2K}$.
3. Hence
   $$\frac{3C}{L} + \frac{2KC}{n} \le \frac{6KC}{n} + \frac{2KC}{n} = \frac{8KC}{n} \le \frac{8KC}{128 K^2 C / \varepsilon} = \frac{\varepsilon}{16K}.$$
4. Adding $(5K + 2)\delta = \frac{\varepsilon}{16K}$ yields the master error budget:
   $$\frac{3C}{L} + \frac{2KC}{n} + (5K + 2)\delta \;\le\; \frac{\varepsilon}{8K}. \tag{1}$$

**Step 2 (Block-average vs. full-horizon comparison).** For every $(\sigma, \tau) \in \Sigma \times \mathcal{T}$, since $0 \le n - KL < K$, $|A_j^s(\sigma, \tau)| \le C$, and $|f_m| \le C$,
$$\begin{aligned}
\left| \gamma_n^s(\sigma, \tau) - \frac{1}{K}\sum_{j=1}^K A_j^s(\sigma, \tau) \right|
&= \left| \left(\frac{L}{n} - \frac{1}{K}\right) \sum_{j=1}^K A_j^s(\sigma, \tau) + \frac{1}{n}\mathbb{E}^s_{\sigma, \tau}\!\left[\sum_{m=KL+1}^n f_m\right] \right| \\
&\le \frac{n - KL}{nK} \cdot KC + \frac{n - KL}{n} \cdot C = \frac{2(n - KL)C}{n} \le \frac{2KC}{n}. \tag{2}
\end{aligned}$$

**Step 3 (Choice of $\tau_n$ and directional Player-1 strategies $\sigma_{\vec{u}}$).** Let $\tau_n \in \mathcal{T}$ be **any** $\delta$-optimal strategy of Player 2 in $G_n(s)$, so that $\gamma_n^s(\sigma, \tau_n) \le v_n(s) + \delta$ for all $\sigma \in \Sigma$. Because $\delta < \varepsilon$, $\tau_n$ is $\varepsilon$-optimal for Player 2 in $G_n(s)$.

For every $\vec{u} \in \mathbb{R}^K$ with $\|\vec{u}\|_1 = 1$, set $w_j := \frac{1}{K} + h u_j$ and $S_1 := \sum_{j=1}^K w_j = 1 + h \sum_{j=1}^K u_j$. Let $\sigma_{\vec{u}} \in \Sigma$ be the strategy provided by Lemma 4 (under R-Op) or Lemma 5 (under R-Stoc), satisfying
$$\sum_{j=1}^K \left(\frac{1}{K} + h u_j\right) A_j^s(\sigma_{\vec{u}}, \tau) \ge \left(1 + h \sum_{j=1}^K u_j\right) v(s) - \left(\frac{3C}{L} + 5K\delta\right) \qquad \forall \tau \in \mathcal{T}.$$
Subtracting $h (\sum_{j=1}^K u_j) v(s)$ from both sides yields, for every $\tau \in \mathcal{T}$,
$$\frac{1}{K}\sum_{j=1}^K A_j^s(\sigma_{\vec{u}}, \tau) + h \sum_{j=1}^K u_j \bigl(A_j^s(\sigma_{\vec{u}}, \tau) - v(s)\bigr) \ge v(s) - \left(\frac{3C}{L} + 5K\delta\right). \tag{3}$$

We extract two consequences from (3):

- *Consequence 3a ($\varepsilon$-optimality of $\sigma_{\vec{u}}$ in $G_n(s)$):* For every $\tau \in \mathcal{T}$, $|A_j^s(\sigma_{\vec{u}}, \tau) - v(s)| \le 2C$ and $\sum_{j=1}^K |u_j| = 1$, so $\big|h \sum_{j=1}^K u_j(A_j^s(\sigma_{\vec{u}}, \tau) - v(s))\big| \le 2Ch$. Combining (3), (2), and $v(s) \ge v_n(s) - \delta$ (since $n \ge N_\delta$) yields
  $$\gamma_n^s(\sigma_{\vec{u}}, \tau) \ge v_n(s) - \left(2Ch + \frac{3C}{L} + \frac{2KC}{n} + (5K + 1)\delta\right) \ge v_n(s) - \left(\frac{\varepsilon}{4} + \frac{\varepsilon}{8K}\right) \ge v_n(s) - \frac{5}{16}\varepsilon > v_n(s) - \varepsilon,$$
  by (1) and $K \ge 2$. Thus every $\sigma_{\vec{u}}$ is $\varepsilon$-optimal for Player 1 in $G_n(s)$.
- *Consequence 3b (Directional lower bound against $\tau_n$):* Evaluating (2) at $\tau = \tau_n$ and applying $\delta$-optimality of $\tau_n$ together with $v_n(s) \le v(s) + \delta$ gives
  $$\frac{1}{K}\sum_{j=1}^K A_j^s(\sigma_{\vec{u}}, \tau_n) \le \gamma_n^s(\sigma_{\vec{u}}, \tau_n) + \frac{2KC}{n} \le v_n(s) + \delta + \frac{2KC}{n} \le v(s) + 2\delta + \frac{2KC}{n}.$$
  Subtracting this from (3) at $\tau = \tau_n$ yields
  $$h \sum_{j=1}^K u_j \bigl(A_j^s(\sigma_{\vec{u}}, \tau_n) - v(s)\bigr) \ge -\left(\frac{3C}{L} + \frac{2KC}{n} + (5K + 2)\delta\right) \ge -\frac{\varepsilon}{8K}$$
  by (1). Dividing by $h = \frac{1}{2K}$ gives
  $$\vec{u} \cdot \bigl(\vec{A}^s(\sigma_{\vec{u}}, \tau_n) - \vec{v}\bigr) \;\ge\; -2K \cdot \frac{\varepsilon}{8K} \;=\; -\frac{\varepsilon}{4} \;=\; -\eta, \tag{4}$$
  where $\vec{A}^s(\sigma, \tau_n) := (A_1^s(\sigma, \tau_n), \dots, A_K^s(\sigma, \tau_n)) \in [-C, C]^K$ and $\vec{v} := (v(s), \dots, v(s)) \in \mathbb{R}^K$.

**Step 4 (Convex combination via Lemma 3, Carathéodory, and Mix).** Define
$$E := \bigl\{ \vec{A}^s(\sigma, \tau_n) : \sigma \in \Sigma \text{ is } \varepsilon\text{-optimal for Player 1 in } G_n(s) \bigr\} \subseteq [-C, C]^K.$$
By Step 3, $E$ is nonempty (containing $\vec{A}^s(\sigma_{\vec{e}_1}, \tau_n)$) and satisfies the hypothesis of Lemma 3 with $\vec{v}$ and $\eta = \varepsilon/4$ via (4). Hence there exists $\vec{a} \in \operatorname{conv}(E)$ such that $\|\vec{a} - \vec{v}\|_\infty < 2\eta = \frac{\varepsilon}{2}$. By Lemma 2 (Carathéodory's theorem), there exist $d \in \{1, \dots, K + 1\}$, $\varepsilon$-optimal strategies $\sigma^{(1)}, \dots, \sigma^{(d)} \in \Sigma$ in $G_n(s)$, and weights $\lambda_1, \dots, \lambda_d \ge 0$ with $\sum_{i=1}^d \lambda_i = 1$ such that $\vec{a} = \sum_{i=1}^d \lambda_i \vec{A}^s(\sigma^{(i)}, \tau_n)$.

By (Mix), there exists a strategy $\sigma_n \in \Sigma$ satisfying $\mathbb{E}^s_{\sigma_n, \tau}[f_m] = \sum_{i=1}^d \lambda_i \mathbb{E}^s_{\sigma^{(i)}, \tau}[f_m]$ for every $\tau \in \mathcal{T}$ and $1 \le m \le n$. By linearity of expectation:
1. For every $\tau \in \mathcal{T}$, $\gamma_n^s(\sigma_n, \tau) = \sum_{i=1}^d \lambda_i \gamma_n^s(\sigma^{(i)}, \tau) \ge v_n(s) - \varepsilon$, so $\sigma_n$ is $\varepsilon$-optimal for Player 1 in $G_n(s)$.
2. For every $j \in \{1, \dots, K\}$, $A_j^s(\sigma_n, \tau_n) = a_j$, whence
   $$\max_{1 \le j \le K} \bigl|A_j^s(\sigma_n, \tau_n) - v(s)\bigr| \;<\; 2\eta \;=\; \frac{\varepsilon}{2}. \tag{5}$$

**Step 5 (Uniform prefix bound for all $t \in [0, 1]$).** Fix any $t \in [0, 1]$, set $m_t := \lfloor tn \rfloor \in \{0, 1, \dots, n\}$, and set $r := \min(K, \lfloor m_t / L \rfloor) \in \{0, 1, \dots, K\}$. Observe:
- if $m_t < KL$, then $r = \lfloor m_t / L \rfloor < K$, so $0 \le m_t - rL \le L - 1 < L + K$;
- if $m_t \ge KL$, then $r = K$, so $0 \le m_t - rL = m_t - KL \le n - KL \le K - 1 < L + K$.

Hence in every case $0 \le m_t - rL < L + K$, and since $rL \le m_t \le tn < m_t + 1 \le rL + L + K$, we also have $0 \le t - \frac{rL}{n} \le \frac{L + K}{n}$. Decomposing the prefix error into $r$ complete blocks plus remainder stages gives
$$\frac{1}{n}\mathbb{E}^s_{\sigma_n, \tau_n}\!\left[\sum_{m=1}^{m_t} f_m\right] - t v(s)
= \frac{L}{n}\sum_{j=1}^r \bigl(A_j^s(\sigma_n, \tau_n) - v(s)\bigr)
+ \frac{1}{n}\mathbb{E}^s_{\sigma_n, \tau_n}\!\left[\sum_{m=rL+1}^{m_t} f_m\right]
+ \left(\frac{rL}{n} - t\right) v(s).$$
Applying the triangle inequality together with (5), $\frac{rL}{n} \le 1$, $|f_m| \le C$, $|v(s)| \le C$, and $\frac{L}{n} \le \frac{1}{K}$ yields
$$\left| \frac{1}{n}\mathbb{E}^s_{\sigma_n, \tau_n}\!\left[\sum_{m=1}^{\lfloor t n \rfloor} f_m\right] - t v(s) \right|
\le 2\eta + \frac{2(L + K)C}{n}
\le 2\eta + \frac{2C}{K} + \frac{2KC}{n}.$$
Substituting $2\eta = \frac{\varepsilon}{2}$, $\frac{2C}{K} \le \frac{\varepsilon}{2}$, and $\frac{2KC}{n} \le \frac{8KC}{n} \le \frac{\varepsilon}{16K} \le \frac{\varepsilon}{32}$ (as $K \ge 2$) yields
$$\sup_{0 \le t \le 1} \left| \frac{1}{n}\mathbb{E}^s_{\sigma_n, \tau_n}\!\left[\sum_{m=1}^{\lfloor t n \rfloor} f_m\right] - t v(s) \right| \;\le\; \frac{\varepsilon}{2} + \frac{\varepsilon}{2} + \frac{\varepsilon}{32} \;=\; \frac{33}{32}\varepsilon \;<\; 3\varepsilon.$$
This completes the proof. $\square$

---

## 5. Decoupled Prefix Accuracy and Behavioral Realization

### Corollary 1 (Decoupled Prefix Accuracy Against Arbitrary Near-Optimal Opponent)
*Under the hypotheses of Theorem 1, for any $\varepsilon > 0$ and any independent prefix tolerance $\rho > 0$, there exist $\delta > 0$ and $n_0 \in \mathbb{N}_{\ge 1}$ (independent of $s \in S$) such that for every $n \ge n_0$, every $s \in S$, and **every** $\delta$-optimal strategy $\tau_n \in \mathcal{T}$ of Player 2 in $G_n(s)$, there exists an $\varepsilon$-optimal strategy $\sigma_n \in \Sigma$ of Player 1 in $G_n(s)$ satisfying*
$$\sup_{0 \le t \le 1} \left| \frac{1}{n}\mathbb{E}^s_{\sigma_n, \tau_n}\!\left[\sum_{m=1}^{\lfloor t n \rfloor} f_m\right] - t v(s) \right| \;\le\; \rho.$$
*By symmetry of the two players (replacing $f_m$ by $-f_m$), the dual statement holds for every $\delta$-optimal strategy $\sigma_n$ of Player 1.*

**Proof.** Apply Steps 0–5 of Theorem 1 with $\varepsilon_* := \min(\varepsilon, \frac{32}{33}\rho) > 0$ in place of $\varepsilon$. The resulting $\delta > 0$ and $n_0 \ge 1$ yield, for every $n \ge n_0$, $s \in S$, and $\delta$-optimal $\tau_n$, an $\varepsilon_*$-optimal (hence $\varepsilon$-optimal) strategy $\sigma_n$ of Player 1 with uniform prefix deviation at most $\frac{33}{32}\varepsilon_* \le \rho$. $\square$

### Proposition 7 (Behavioral Realization of Finite Mixtures under Perfect Recall)
*Consider a repeated game (allowing imperfect observation and private signals) given by measurable full play history spaces $(\Omega_m, \mathcal{F}_m)_{m \ge 1}$, measurable action spaces $(I, \mathcal{I})$ and $(J, \mathcal{J})$ with $\mathcal{I}$ countably generated (which encompasses all discrete, countable, and standard Borel/Polish action spaces), and measurable private history spaces $(H^1_m, \mathcal{H}^1_m)$ and $(H^2_m, \mathcal{H}^2_m)$ with measurable projections $\pi_1 : \Omega_m \to H^1_m$ and $\pi_2 : \Omega_m \to H^2_m$. Assume:*
1. *(Initial law and transition/signal kernels)* *The initial full history $\omega_1 \in \Omega_1$ has probability law $\nu_s$, and at each stage $m \ge 1$ the next full history $\omega_{m+1} \in \Omega_{m+1}$ is drawn from a Markov kernel $Q_m(d\omega_{m+1} \mid \omega_m, a_m, b_m)$ independent of any stage-$0$ randomization index of Player 1.*
2. *(Perfect recall for Player 1)* *For each $m \ge 1$, there exists a measurable map $\phi_m : H^1_{m+1} \to H^1_m \times I$ such that $\phi_m(\pi_1(\omega_{m+1})) = (\pi_1(\omega_m), a_m)$ holds for $Q_m(\cdot \mid \omega_m, a_m, b_m)$-almost every $\omega_{m+1}$ (for every $\omega_m, a_m, b_m$).*

*Let $\sigma^{(1)}, \dots, \sigma^{(d)}$ be behavioral strategies of Player 1 specified by Markov kernels $\mu^{(i)}_m(da_m \mid h^1_m)$ on $(I, \mathcal{I})$, and let $\lambda_1, \dots, \lambda_d \ge 0$ satisfy $\sum_{i=1}^d \lambda_i = 1$. Then there exists a single behavioral strategy $\tilde{\sigma} = (\tilde{\sigma}_m)_{m \ge 1}$ of Player 1 such that:*
1. *for every behavioral strategy $\tau = (\tau_m)_{m \ge 1}$ of Player 2, every stage $m \ge 1$, and every event $E \in \mathcal{F}_m$ (indeed every $E \subseteq \Omega_m$),*
   $$\mathbb{P}^s_{\tilde{\sigma}, \tau}(E) = \sum_{i=1}^d \lambda_i \mathbb{P}^s_{\sigma^{(i)}, \tau}(E);$$
2. *for every bounded measurable payoff function $f : \Omega_m \to \mathbb{R}$,*
   $$\int_{\Omega_m} f(\omega_m)\,\mathbb{P}^s_{\tilde{\sigma}, \tau}(d\omega_m) = \sum_{i=1}^d \lambda_i \int_{\Omega_m} f(\omega_m)\,\mathbb{P}^s_{\sigma^{(i)}, \tau}(d\omega_m)$$
   *(directly discharging hypothesis (Mix)); and*
3. *for every mixed strategy $\tau$ of Player 2 given as a mixture $\mu_{\mathrm{mix}}(d\xi)$ over a measurable family of behavioral strategies $(\tau^\xi)_{\xi \in \Xi}$, the same mixture identity holds after integrating over $\xi$.*

**Proof.** Define recursively for $m \ge 1$ a measurable posterior map $p_m : H^1_m \to \Delta(\{1, \dots, d\})$ and behavioral action kernel $\tilde{\sigma}_m(da \mid h^1_m)$:
- At $m = 1$, set $p_1(i \mid h^1_1) := \lambda_i$ for all $h^1_1 \in H^1_1$ and $i \in \{1, \dots, d\}$.
- Given measurable $p_m(\cdot \mid h^1_m) \in \Delta(\{1, \dots, d\})$, define the Markov kernel
  $$\tilde{\sigma}_m(da \mid h^1_m) := \sum_{i=1}^d p_m(i \mid h^1_m)\,\mu^{(i)}_m(da \mid h^1_m).$$
- For each $i \in \{1, \dots, d\}$, the weighted kernel $\kappa^{(i)}_m(da \mid h^1_m) := p_m(i \mid h^1_m)\,\mu^{(i)}_m(da \mid h^1_m)$ satisfies $\kappa^{(i)}_m \le \tilde{\sigma}_m$ everywhere. Because $(I, \mathcal{I})$ is countably generated, the measurable martingale kernel density theorem yields jointly measurable nonnegative densities $q^{(i)}_m : H^1_m \times I \to [0, \infty)$ such that
  $$\kappa^{(i)}_m(da \mid h^1_m) = q^{(i)}_m(h^1_m, a)\,\tilde{\sigma}_m(da \mid h^1_m) \qquad \forall h^1_m \in H^1_m,\; \forall i \in \{1, \dots, d\}. \tag{6}$$
  Summing (6) over $i = 1, \dots, d$ shows that for every $h^1_m \in H^1_m$, the measurable set $G_m := \{(h^1_m, a) \in H^1_m \times I : \sum_{j=1}^d q^{(j)}_m(h^1_m, a) = 1\}$ has full $\tilde{\sigma}_m(\cdot \mid h^1_m)$-measure.
- Using perfect recall $\phi_m : H^1_{m+1} \to H^1_m \times I$, define the measurable posterior on $H^1_{m+1}$ by
  $$p_{m+1}(i \mid h^1_{m+1}) := \begin{cases} q^{(i)}_m(\phi_m(h^1_{m+1})) & \text{if } \phi_m(h^1_{m+1}) \in G_m, \\ \lambda_i & \text{otherwise.} \end{cases}$$
  By construction, $p_{m+1}(\cdot \mid h^1_{m+1}) \in \Delta(\{1, \dots, d\})$ everywhere on $H^1_{m+1}$.

Fix any behavioral strategy $\tau = (\tau_m)_{m \ge 1}$ of Player 2. We prove by induction on $m \ge 1$ the **full-play posterior invariant**: for every $i \in \{1, \dots, d\}$ and every $E \in \mathcal{F}_m$,
$$\lambda_i\,\mathbb{P}^s_{\sigma^{(i)}, \tau}(E) = \int_E p_m\bigl(i \mid \pi_1(\omega_m)\bigr)\,\mathbb{P}^s_{\tilde{\sigma}, \tau}(d\omega_m). \tag{7}$$

- *Base case ($m = 1$):* $\mathbb{P}^s_{\sigma^{(i)}, \tau} = \mathbb{P}^s_{\tilde{\sigma}, \tau} = \nu_s$ on $\Omega_1$ and $p_1(i \mid \pi_1(\omega_1)) = \lambda_i$, so (7) is immediate.
- *Inductive step ($m \to m + 1$):* Assume (7) holds at stage $m$, and let $E \in \mathcal{F}_{m+1}$. Write $g(\omega_m, a_m) := \int_J Q_m(E \mid \omega_m, a_m, b_m)\,\tau_m(db_m \mid \pi_2(\omega_m))$ for the one-step conditional probability of $E$ given $(\omega_m, a_m)$, which does not depend on $i$. Applying the definition of the one-step transition law, the inductive hypothesis (7), and (6) gives
  $$\begin{aligned}
  \lambda_i\,\mathbb{P}^s_{\sigma^{(i)}, \tau}(E)
  &= \int_{\Omega_m} p_m(i \mid \pi_1(\omega_m)) \left(\int_I g(\omega_m, a_m)\,\mu^{(i)}_m(da_m \mid \pi_1(\omega_m))\right) \mathbb{P}^s_{\tilde{\sigma}, \tau}(d\omega_m) \\
  &= \int_{\Omega_m} \left(\int_I q^{(i)}_m(\pi_1(\omega_m), a_m)\, g(\omega_m, a_m)\,\tilde{\sigma}_m(da_m \mid \pi_1(\omega_m))\right) \mathbb{P}^s_{\tilde{\sigma}, \tau}(d\omega_m).
  \end{aligned}$$
  For $\tilde{\sigma}_m(\cdot \mid \pi_1(\omega_m))$-almost every $a_m$ (namely $(\pi_1(\omega_m), a_m) \in G_m$) and $Q_m(\cdot \mid \omega_m, a_m, b_m)$-almost every $\omega_{m+1}$ (where perfect recall yields $\phi_m(\pi_1(\omega_{m+1})) = (\pi_1(\omega_m), a_m) \in G_m$), we have $q^{(i)}_m(\pi_1(\omega_m), a_m) = p_{m+1}(i \mid \pi_1(\omega_{m+1}))$. Substituting this equality inside the $Q_m$-integral gives
  $$\lambda_i\,\mathbb{P}^s_{\sigma^{(i)}, \tau}(E) = \int_{\Omega_{m+1}} \mathbf{1}_E(\omega_{m+1})\,p_{m+1}\bigl(i \mid \pi_1(\omega_{m+1})\bigr)\,\mathbb{P}^s_{\tilde{\sigma}, \tau}(d\omega_{m+1}),$$
  closing the induction for (7).

Summing (7) over $i = 1, \dots, d$ and using $\sum_{i=1}^d p_m(i \mid \pi_1(\omega_m)) = 1$ everywhere gives the measure equality $\mathbb{P}^s_{\tilde{\sigma}, \tau} = \sum_{i=1}^d \lambda_i \mathbb{P}^s_{\sigma^{(i)}, \tau}$ on $\Omega_m$. Claims (1)–(3) follow immediately by evaluating on $E$, integrating any bounded measurable $f : \Omega_m \to \mathbb{R}$, and integrating over any mixing measure $\mu_{\mathrm{mix}}(d\xi)$ for mixed opponent strategies. $\square$

---

## 6. Consistency with Known Examples and Relation to Literature

1. **Sorin–Venel–Vigeral (2010), Section 5.3 counterexample:** In their countable-state regular game $\Gamma$, $v_N \equiv v$ identically, yet the exact optimal pair `(always C, always C)` has prefix deviation $\frac{1}{2}$ at $t = \frac{1}{2}$. Theorem 1 and Corollary 1 agree completely: even fixing the adversarial optimal strategy $\tau_n = \text{always } C$, choosing any perturbed weight with $w_1 < w_2$ (or horizon $L + M_1 > 2n$ in Method A) breaks the indifference and forces Player 1 to stop immediately via action $A$, yielding exact constant payoff $0$.
2. **Big Match (Gillette 1957; Catoni–Oliu-Barton–Ziliotto 2021, Section 5.2):** The non-linear trajectory $t^2 / 2$ observed in Catoni–Oliu-Barton–Ziliotto arises when Player 2 plays a best reply (`always L`) that is *not* $\varepsilon$-optimal in $G_n$. Against any $\delta$-optimal strategy $\tau_n$ (for example $(\frac{1}{2}, \frac{1}{2})$), both players earn $t / 2$ steadily.
3. **Lehrer–Sorin (1992) non-regular delay game:** When $v_n \to v$ only pointwise rather than uniformly over $S$, no state-independent $N_\delta$ exists; Lemmas 4 and 5 fail precisely because $v_{M_r}(s_{rL+1})$ and $v_L(s_{(K-1)L+1})$ cannot be replaced uniformly by $v$ across boundary states.
4. **Relation to Ziliotto (2016, 2018) and Ragel–Ziliotto (2024/2026):** Lemma 4 is a quantitative, self-contained specialization (to $K$ equal blocks) of Ziliotto's nonexpansive-operator Tauberian and general-evaluation framework (*Math. Oper. Res.* 2016; *Games Econ. Behav.* 2018). Resolving FRL-132 in full generality relies on four new ingredients beyond that background: (i) perturbed positive block weights $w_j = \frac{1}{K} + h u_j$ driving $\ell_1 / \ell_\infty$ directional separation against an arbitrary $\delta$-optimal opponent $\tau_n$, (ii) finite-dimensional Carathéodory convexification in $\mathbb{R}^K$, (iii) the operator-free telescoping block-concatenation proof of Lemma 5 for infinite observable-state stochastic games, and (iv) the explicit recursive-posterior behavioral realization of Proposition 7 under perfect recall. Unlike Ragel and Ziliotto's finite-game Markovian construction (which uses Bewley–Kohlberg Puiseux series, bounded variation of $\lambda \mapsto v_\lambda$, and Catoni–Oliu-Barton–Ziliotto's discounted theorem), the proof here requires zero semi-algebraic geometry, zero bounded-variation hypotheses, and zero finiteness or compactness assumptions on $S, I, J$.

---

## References

- Bewley, T., and Kohlberg, E. (1976). The asymptotic theory of stochastic games. *Mathematics of Operations Research*, 1(3):197–208.
- Catoni, O., Oliu-Barton, M., and Ziliotto, B. (2021). Constant payoff in zero-sum stochastic games. *Annales de l'Institut Henri Poincaré, Probabilités et Statistiques*, 57(4):1888–1900. (`arXiv:1811.04518`.)
- Gillette, D. (1957). Stochastic games with zero stop probabilities. In *Contributions to the Theory of Games, Vol. III*, Annals of Mathematics Studies 39, pp. 179–187. Princeton University Press.
- Lehrer, E., and Sorin, S. (1992). A uniform Tauberian theorem in dynamic programming. *Mathematics of Operations Research*, 17(2):303–307.
- Mertens, J.-F., and Neyman, A. (1981). Stochastic games. *International Journal of Game Theory*, 10(2):53–66.
- Mertens, J.-F., Sorin, S., and Zamir, S. (2015). *Repeated Games*. Econometric Society Monographs 55, Cambridge University Press.
- Oliu-Barton, M. (2018). The splitting game: value and optimal strategies. *Dynamic Games and Applications*, 8(1):157–179.
- Oliu-Barton, M. (2022). Weighted-average stochastic games with constant payoff. *Operational Research*, 22(3):1675–1696. (`arXiv:2003.02663`.)
- Ragel, T., and Ziliotto, B. (2024/2026). Constant payoff property in zero-sum stochastic games with a finite horizon. `arXiv:2409.05683v2` (2024); *Dynamic Games and Applications*, 16(3):919–934 (2026; online April 2025, DOI `10.1007/s13235-025-00639-1`).
- Sorin, S., Venel, X., and Vigeral, G. (2010). Asymptotic properties of optimal trajectories in dynamic programming. *Sankhyā A*, 72(1):237–245. (October 2009 manuscript; `arXiv:1012.5149`.)
- Sorin, S., and Vigeral, G. (2020). Limit optimal trajectories in zero-sum stochastic games. *Dynamic Games and Applications*, 10(3):775–796. (`arXiv:1812.08414`.)
- Ziliotto, B. (2016). A Tauberian theorem for nonexpansive operators and applications to zero-sum stochastic games. *Mathematics of Operations Research*, 41(4):1522–1534.
- Ziliotto, B. (2018). Tauberian theorems for general iterations of operators: applications to zero-sum stochastic games. *Games and Economic Behavior*, 108:486–503.
