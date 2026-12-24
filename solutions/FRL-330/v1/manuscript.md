# Sharp Minimax Regret Lower Bounds for Finite-Arm Linear Bandits via Quadratic Product Codes and Stopped-Prefix Reverse KL

**Yes.** There exists a positive universal constant—explicitly $c = 1/400$—such that for every integer dimension $d \ge 2$ and every integer cardinality $K$ with $d \le K \le 2^d$, there exists a fixed full-rank action set $X = X(d, K) \subset \mathbb{R}^d$ of $K$ distinct vectors (independent of the time horizon $T$) satisfying
$$\inf_{\pi} \sup_{\mathrm{env}} R_T(\pi, \mathrm{env}) \;\ge\; \frac{1}{400}\sqrt{d \max\{1, \log(K/d)\}} \cdot \sqrt{T} \qquad \text{for all integers } T \ge d^2.$$
In particular, writing $\mathcal{R}(d, K, T) := \sup_{X \in \mathcal{X}(d, K)} \inf_{\pi} \sup_{\mathrm{env}} R_T(\pi, \mathrm{env})$, we obtain
$$\liminf_{T \to \infty} \frac{\mathcal{R}(d, K, T)}{\sqrt{T}} \;\ge\; \frac{1}{400}\sqrt{d \max\{1, \log(K/d)\}}$$
for all integers $d \ge 2$ and $d \le K \le 2^d$. Combined with the matching asymptotic upper bound of Shinji Ito (NeurIPS 2024, Corollary 1) for a singleton context, this resolves FRL-330 in the affirmative and establishes the sharp large-horizon minimax rate $\Theta\bigl(\sqrt{d \max\{1, \log(K/d)\}}\bigr)$ across the entire cardinality range $d \le K \le 2^d$.

All results in Sections 1–9—including the adaptive Markov-kernel bandit model, Kuhn/Yao reduction for unified seed-and-behavioral policies, Exp3 coboundedness upper bound, Lemmas 1–7, Theorems A, B, and 1, a self-contained Erdős proof of Bertrand's postulate, and both `ℝ`-valued and `EReal`-valued $\liminf_{T \to \infty}$ bounds—are completely formalized and machine-checked in standalone Lean 4.24.0 (`Solution.lean`, 7 certified targets, standard axioms only); see [the correspondence audit](review/scope.md). Section 10 places the result in the context of Ito (2024), Bubeck–Cesa-Bianchi–Kakade (2012), Dani–Hayes–Kakade (2007), and contextual linear bandits.

---

## 1. Exact Problem Formulation and Main Theorem

We follow the frozen specification of FRL-330 (Revision 1, Edition 2026.14), originating in Section 1 (discussion following Table 1, p. 2) of Shinji Ito, *On the Minimax Regret for Contextual Linear Bandits and Multi-Armed Bandits with Expert Advice*, NeurIPS 2024.

Let $d \ge 2$ be an integer and let $K$ be an integer with $d \le K \le 2^d$. Let $\mathcal{X}(d, K)$ denote the collection of all subsets $X \subset \mathbb{R}^d$ consisting of $K$ distinct action vectors with $\operatorname{span}(X) = \mathbb{R}^d$. A learner knows a fixed action set $X \in \mathcal{X}(d, K)$ and the time horizon $T \ge 1$. At each round $t \in \{1, \dots, T\}$:

1. The environment selects a loss vector $\theta_t \in \mathbb{R}^d$ (possibly randomly, depending on the full past interaction history $\mathcal{H}_{t-1} = (\theta_1, x_1, y_1, \dots, \theta_{t-1}, x_{t-1}, y_{t-1})$) before the learner acts, subject to
   $$|x \cdot \theta_t| \le 1 \qquad \text{for all } x \in X \text{ (almost surely)}.$$
2. The learner selects an action $x_t \in X$ based on $X$, $T$, internal randomness, and the observed history $(x_1, y_1, \dots, x_{t-1}, y_{t-1})$.
3. The learner observes only a scalar feedback $y_t \in [-1, 1]$ drawn from a transition kernel depending on $(\mathcal{H}_{t-1}, \theta_t, x_t)$ whose conditional mean satisfies
   $$\mathbb{E}[y_t \mid \mathcal{H}_{t-1}, \theta_t, x_t] = x_t \cdot \theta_t.$$
   This observation model encompasses both randomized bounded feedback and exact scalar losses $y_t = x_t \cdot \theta_t$.

The regret of a policy $\pi$ against a valid environment $\mathrm{env}$ is
$$R_T(\pi, \mathrm{env}) := \max_{x \in X} \mathbb{E}\!\left[\sum_{t=1}^T (x_t - x) \cdot \theta_t\right],$$
and the worst-case minimax regret over full-rank $K$-arm sets in $\mathbb{R}^d$ is
$$\mathcal{R}(d, K, T) := \sup_{X \in \mathcal{X}(d, K)} \inf_{\pi} \sup_{\mathrm{env}} R_T(\pi, \mathrm{env}).$$
Throughout this paper, $\log$ denotes the natural logarithm.

**Theorem 1 (Affirmative Resolution of FRL-330).** *For every integer $d \ge 2$ and every integer $K$ with $d \le K \le 2^d$, there exists a fixed action set $X = X(d, K) \in \mathcal{X}(d, K)$ (independent of $T$) such that for every integer $T \ge d^2$,*
$$\inf_{\pi} \sup_{\mathrm{env}} R_T(\pi, \mathrm{env}) \;\ge\; \frac{1}{400}\sqrt{d \max\{1, \log(K/d)\}} \cdot \sqrt{T}.$$
*Moreover, for every $T \ge 1$, $\mathcal{R}(d, K, T) / \sqrt{T} \le 2\sqrt{2 K \max\{1, \log K\}}$ (by Exp3), and therefore the finite real limit inferior satisfies*
$$\liminf_{T \to \infty} \frac{\mathcal{R}(d, K, T)}{\sqrt{T}} \;\ge\; \frac{1}{400}\sqrt{d \max\{1, \log(K/d)\}}.$$

*(Remark on logarithm base: Changing the base of $\log$ to any fixed $b > 1$ rescales $\max\{1, \log_b(K/d)\}$ by at most $\max\{1, 1/\ln b\}$, preserving Theorem 1 with universal constant $c_b = \frac{\sqrt{\min\{1, \ln b\}}}{400} > 0$.)*

---

## 2. Proof Overview

All lower bounds are proved against **stationary oblivious Rademacher environments** $\mathcal{E}(\theta)$ with fixed $\theta_t \equiv \theta$, $\max_{x \in X}|x \cdot \theta| \le 1/2$, and conditionally independent feedback $y_t \in \{-1, +1\}$ of mean $x_t \cdot \theta$. The proof combines four modular components:

1. **Unified Policy Reduction and Coboundedness (Section 3):** A combined Kuhn/Yao reduction (Lemma 1) reduces minimax regret over arbitrary randomized policies (combining an arbitrary private seed space and measurable step-by-step behavioral kernels) to Bayesian average regret over deterministic policies on $\Omega_T = \{-1, +1\}^T$. A self-contained Exp3 regret bound ensures $\mathcal{R}(d, K, T)/\sqrt{T} = O_K(1)$, confirming that $\liminf_{T \to \infty} \mathcal{R}(d, K, T)/\sqrt{T}$ is finite in $\mathbb{R}$.
2. **Simplex Base Bound (Theorem A, Section 5):** Taking the standard basis $\{e_1, \dots, e_d\}$ padded with $K - d$ distinct convex combinations of $e_1$ and $e_2$ yields $\inf_\pi \sup_{\mathrm{env}} R_T(\pi, \mathrm{env}) \ge \frac{\sqrt{6}}{32}\sqrt{dT}$ for all $d \ge 2$, $K \ge d$, and $T \ge d^2$. This immediately settles small dimensions ($2 \le d < 36$) and linear cardinalities ($d \le K < 3 d$).
3. **Product of Quadratic Polynomial Codes + Stopped-Prefix Reverse KL (Lemma 5, Lemma 6, and Theorem B, Sections 6–8):** For $d \ge 36$ and $K \ge 3 d$, graphs of quadratic polynomials over $\mathbb{F}_p$ ($p \ge 5$ prime) yield $p^3$ unit vectors in $\mathbb{R}^{p^2}$ with pairwise inner products in $[0, 2/p]$. Taking $m$ disjoint blocks ($m p^2 \le d$) of a $K_0$-arm subcode ($p^2 < K_0 \le p^3$, $K_0^m + d \le K$) and appending $d$ scaled basis vectors $\frac{1}{2p} e_k$ plus strictly shorter padding vectors yields an explicit full-rank $K$-element action set $X \in \mathcal{X}(d, K)$. In each block $r$, low coherence yields deterministically $S_T^{(r,i)} := \sum_{t=1}^T (u_r(x_t) \cdot v^{(i)})^2 \le N_{r,i} + \frac{4T}{p^2}$. At threshold $B := 8T/p^2$, at most $p^2/4$ targets can trigger $A_i = \{S_T^{(r,i)} \ge B\}$ on any trajectory, giving average null probability $\bar{q} \le p^2/(4 K_0)$. Stopping the observation stream at prefix length $\tau_i - 1$ **before** observing $y_{\tau_i}$ bounds the **reverse** KL divergence without overshoot: $\mathrm{kl}(\mathbb{P}_i(A_i) \,\|\, \mathbb{P}_0(A_i)) \le \frac{4}{3}\Delta^2 B$. Joint convexity of binary KL forces $\bar{p} < 1/2$ at $\Delta = \sqrt{\frac{3}{128}\frac{p^2 \log(K_0/p^2)}{T}}$; summing over all $m$ blocks yields minimax regret strictly exceeding $\frac{3}{100}\, m p \sqrt{T \log(K_0 / p^2)}$.
4. **Bertrand Prime Bracketing (Lemma 7 and Theorem 1, Section 9):** Bertrand's postulate produces primes $p_m \in (\frac{1}{2}\sqrt{d/m}, \sqrt{d/m}]$ for $1 \le m \le M := \lfloor d/36 \rfloor$. Partitioning $[3 d, 2^d]$ into $K < d + p_1^3$ (single block, $K_0 = K - d$) and $K \ge d + p_1^3$ (maximal $m^* \le M$ with $p_{m^*}^{3 m^*} \le K - d$, $K_0 = p_{m^*}^3$) ensures $m^2 p^2 \log(K_0 / p^2) \ge \frac{1}{144} d \log(K/d)$ in every case, producing the universal constant $\frac{3}{100} \cdot \frac{1}{12} = \frac{1}{400}$.

---

## 3. Rademacher Environments, Policy Reduction, and Coboundedness

Fix $X \in \mathcal{X}(d, K)$ and $T \ge 1$. For any $\theta \in \mathbb{R}^d$ satisfying $\max_{x \in X}|x \cdot \theta| \le 1/2$, define the **stationary Rademacher environment** $\mathcal{E}(\theta)$ by setting $\theta_t \equiv \theta$ deterministically and drawing $y_t \in \{-1, +1\} \subset [-1, 1]$ conditionally independently given $(\mathcal{H}_{t-1}, \theta_t, x_t)$ with
$$\mathbb{P}(y_t = 1 \mid \mathcal{H}_{t-1}, \theta_t, x_t) = \frac{1 + x_t \cdot \theta}{2}, \qquad \mathbb{P}(y_t = -1 \mid \mathcal{H}_{t-1}, \theta_t, x_t) = \frac{1 - x_t \cdot \theta}{2}.$$
Because $|x \cdot \theta| \le 1/2 \le 1$, both probabilities lie in $[1/4, 3/4]$ and $\mathbb{E}[y_t \mid \mathcal{H}_{t-1}, \theta_t, x_t] = x_t \cdot \theta$, so $\mathcal{E}(\theta)$ is a valid environment.

A **deterministic policy** $\pi = (\pi_1, \dots, \pi_T)$ (under $\{-1, +1\}$ feedback) is a tuple of functions $\pi_t : \{-1, +1\}^{t-1} \to X$ ($1 \le t \le T$), with $x_t(y) := \pi_t(y_1, \dots, y_{t-1})$ for $y = (y_1, \dots, y_T) \in \Omega_T := \{-1, +1\}^T$. Its induced probability mass function under $\mathcal{E}(\theta)$ is
$$\mathbb{P}_{\pi, \theta}(y) := \prod_{t=1}^T \frac{1 + y_t (x_t(y) \cdot \theta)}{2} \ge 4^{-T} > 0 \qquad \forall y \in \Omega_T,$$
which sums to $1$ over $\Omega_T$ by backwards induction on $t = T, \dots, 1$ (since $\frac{1 + a}{2} + \frac{1 - a}{2} = 1$).

A general **randomized policy** $\tilde{\pi}$ consists of an arbitrary probability space $(\Xi, \mathcal{A}, \nu)$ of private seeds together with measurable behavioral kernels $\tilde{\pi}_t(\cdot \mid \xi, x_1, y_1, \dots, x_{t-1}, y_{t-1})$ on the finite set $X$ for each $t \in \{1, \dots, T\}$; this simultaneously encompasses purely behavioral policies (singleton $\Xi$) and purely seed-randomized policies (Dirac kernels).

**Lemma 1 (Kuhn and Yao Reduction to Deterministic Policies).** *Let $X \in \mathcal{X}(d, K)$, $T \ge 1$, let $J$ be a nonempty finite index set, let $\mu : J \to [0, 1]$ satisfy $\sum_{j \in J} \mu(j) = 1$, and for each $j \in J$ let $\theta^{(j)} \in \mathbb{R}^d$ satisfy $\max_{x \in X}|x \cdot \theta^{(j)}| \le 1/2$ and let $x^{*(j)} \in X$. Suppose there exists $L \in \mathbb{R}$ such that for every deterministic policy $\pi$,*
$$\sum_{j \in J} \mu(j)\, \mathbb{E}_{\pi, \theta^{(j)}}\!\left[\sum_{t=1}^T (x_t - x^{*(j)}) \cdot \theta^{(j)}\right] \ge L.$$
*Then for every randomized policy $\tilde{\pi}$, $\sup_{\mathrm{env}} R_T(\tilde{\pi}, \mathrm{env}) \ge L$, and hence $\inf_{\tilde{\pi}} \sup_{\mathrm{env}} R_T(\tilde{\pi}, \mathrm{env}) \ge L$.*

*Proof.* First fix a realization $\xi \in \Xi$ so that $\tilde{\pi}^\xi$ is a behavioral policy. On the finite interaction tree of Rademacher trajectories $(x_1, y_1, \dots, x_T, y_T) \in (X \times \{-1, +1\})^T$, Kuhn's theorem expresses $\tilde{\pi}^\xi$ as a finite convex combination of pure strategies $s \in \prod_{t=1}^T X^{(X \times \{-1, +1\})^{t-1}}$ with weights
$$w_\xi(s) := \prod_{t=1}^T \prod_{h \in (X \times \{-1, +1\})^{t-1}} \tilde{\pi}^\xi_t(s_t(h) \mid h) \ge 0, \qquad \sum_s w_\xi(s) = 1.$$
Each pure strategy $s$ induces a deterministic policy $\pi_s$ on $\{-1, +1\}^T$ by recursively feeding $x_t$ into the history, and by linearity of finite sums the expected loss difference under $\mathcal{E}(\theta^{(j)})$ satisfies
$$\mathbb{E}_{\tilde{\pi}^\xi, \theta^{(j)}}\!\left[\sum_{t=1}^T (x_t - x^{*(j)}) \cdot \theta^{(j)}\right] = \sum_s w_\xi(s)\, \mathbb{E}_{\pi_s, \theta^{(j)}}\!\left[\sum_{t=1}^T (x_t - x^{*(j)}) \cdot \theta^{(j)}\right].$$
Multiplying by $\mu(j)$, summing over $j \in J$, exchanging the two finite sums, and applying the hypothesis to each $\pi_s$ shows that the $\mu$-averaged loss difference of $\tilde{\pi}^\xi$ is at least $L$ for every $\xi \in \Xi$. Since each inner expectation is measurable and bounded in $[-2T, 2T]$, integrating over $\xi \sim \nu$ and exchanging the finite sum over $j \in J$ with $\int d\nu$ yields
$$\sup_{\mathrm{env}} R_T(\tilde{\pi}, \mathrm{env}) \ge \sum_{j \in J} \mu(j)\, R_T(\tilde{\pi}, \mathcal{E}(\theta^{(j)})) \ge \int_{\Xi} \sum_{j \in J} \mu(j)\, \mathbb{E}_{\tilde{\pi}^\xi, \theta^{(j)}}\!\left[\sum_{t=1}^T (x_t - x^{*(j)}) \cdot \theta^{(j)}\right] d\nu(\xi) \ge L. \quad \square$$

**Remark (Coboundedness via Exp3).** Running standard Exp3 over the $K$ arms with rescaled losses $\tilde{\ell}_t = (y_t + 1)/2 \in [0, 1]$ and learning rate $\eta = \sqrt{2 \max\{1, \log K\} / (K T)}$ guarantees, for every $X \in \mathcal{X}(d, K)$, every valid adaptive environment $\mathrm{env}$, and every $T \ge 1$,
$$R_T(\pi_{\mathrm{Exp3}}, \mathrm{env}) \le 2\sqrt{2 K \max\{1, \log K\}}\,\sqrt{T}.$$
Thus $0 \le \mathcal{R}(d, K, T)/\sqrt{T} \le 2\sqrt{2 K \max\{1, \log K\}}$ uniformly in $T \ge 1$, ensuring that $\liminf_{T \to \infty} \mathcal{R}(d, K, T)/\sqrt{T}$ is a well-defined finite real number.

---

## 4. Self-Contained Information-Theoretic Lemmas

Adopt the convention $0 \log(0 / b) := 0$ for all $b \ge 0$. For probability mass functions $P, Q$ on a finite set $\mathcal{U}$ satisfying $Q(u) = 0 \implies P(u) = 0$, define
$$\mathrm{KL}(P \,\|\, Q) := \sum_{u \in \mathcal{U}} P(u) \log\frac{P(u)}{Q(u)}.$$
For $p, q \in [0, 1]$ with $(q = 0 \implies p = 0)$ and $(q = 1 \implies p = 1)$, define the binary KL divergence
$$\mathrm{kl}(p \,\|\, q) := p \log\frac{p}{q} + (1 - p)\log\frac{1 - p}{1 - q}.$$
For $a \in [-1, 1]$, let $\mathrm{Rad}(a)$ be the distribution on $\{-1, +1\}$ with $\mathrm{Rad}(a)(\pm 1) = (1 \pm a)/2$.

**Lemma 2 (Log-Sum Inequality, Data Processing, and Joint Convexity).**
*(a) Let $I$ be finite and let $a_i, b_i \ge 0$ ($i \in I$) satisfy $b_i = 0 \implies a_i = 0$. With $A := \sum_{i \in I} a_i$ and $B := \sum_{i \in I} b_i$,*
$$\sum_{i \in I} a_i \log\frac{a_i}{b_i} \ge A \log\frac{A}{B}.$$
*(b) (Data Processing.) For strictly positive PMFs $P, Q$ on a finite set $\mathcal{U}$ and any event $E \subseteq \mathcal{U}$, $\mathrm{kl}(P(E) \,\|\, Q(E)) \le \mathrm{KL}(P \,\|\, Q)$.*
*(c) (Joint Convexity of $\mathrm{kl}$.) Let $n \ge 1$ and $p_i, q_i \in [0, 1]$ ($1 \le i \le n$) satisfy $(q_i = 0 \implies p_i = 0)$ and $(q_i = 1 \implies p_i = 1)$. With $\bar{p} := \frac{1}{n}\sum_{i=1}^n p_i$ and $\bar{q} := \frac{1}{n}\sum_{i=1}^n q_i$,*
$$\mathrm{kl}(\bar{p} \,\|\, \bar{q}) \le \frac{1}{n}\sum_{i=1}^n \mathrm{kl}(p_i \,\|\, q_i).$$

*Proof.* (a) If $A = 0$, every $a_i = 0$ and both sides vanish. Otherwise $I_+ := \{i \in I : a_i > 0\}$ is nonempty, every $i \in I_+$ has $b_i > 0$, and $B > 0$. Applying $\log u \le u - 1$ to $u = \frac{b_i A}{a_i B} > 0$, multiplying by $a_i$, and summing over $I_+$ gives
$$\sum_{i \in I_+} a_i \log\frac{b_i A}{a_i B} \le \frac{A}{B}\sum_{i \in I_+} b_i - \sum_{i \in I_+} a_i \le \frac{A}{B} B - A = 0,$$
which rearranges to $\sum_{i \in I} a_i \log(a_i/b_i) \ge A \log(A/B)$.
(b) Apply part (a) separately on $E$ and $E^c$ and sum.
(c) Note that $\bar{q} = 0 \implies \bar{p} = 0$ and $\bar{q} = 1 \implies \bar{p} = 1$; apply part (a) to $(p_i/n, q_i/n)$ and to $((1-p_i)/n, (1-q_i)/n)$ and sum. $\square$

**Lemma 3 (Binary KL Lower Bounds and Pinsker's Inequality).**
*(a) For all $p \in [0, 1]$ and $q \in (0, 1)$, $\mathrm{kl}(p \,\|\, q) \ge p \log(1/q) - \log 2$.*
*(b) For all $p \in [0, 1]$ and $q \in (0, 1)$, $\mathrm{kl}(p \,\|\, q) \ge 2(p - q)^2$.*
*(c) For strictly positive PMFs $P, Q$ on a finite set $\Omega$ and any function $Z : \Omega \to [0, 1]$,*
$$|\mathbb{E}_P[Z] - \mathbb{E}_Q[Z]| \le \sqrt{\frac{1}{2}\mathrm{KL}(P \,\|\, Q)}.$$

*Proof.* (a) Applying Lemma 2(a) to $(p, 1-p)$ and $(1/2, 1/2)$ gives $p\log(2p) + (1-p)\log(2(1-p)) \ge 0$, i.e., $p\log p + (1-p)\log(1-p) \ge -\log 2$. Adding $p\log(1/q) + (1-p)\log(1/(1-q)) \ge p\log(1/q)$ proves (a).
(b) Fix $q \in (0, 1)$ and set $f(p) := \mathrm{kl}(p \,\|\, q) - 2(p - q)^2$ on $[0, 1]$. On $(0, 1)$, $f'(p) = \log\frac{p}{q} - \log\frac{1-p}{1-q} - 4(p - q)$ and $f''(p) = \frac{1}{p(1-p)} - 4 = \frac{(1 - 2p)^2}{p(1-p)} \ge 0$. Since $f(q) = f'(q) = 0$, convexity on $(0, 1)$ and continuity at $\{0, 1\}$ yield $f(p) \ge 0$ on $[0, 1]$.
(c) Let $E := \{\omega \in \Omega : P(\omega) > Q(\omega)\}$. Since $Z \in [0, 1]$, $\mathbb{E}_P[Z] - \mathbb{E}_Q[Z] \le P(E) - Q(E)$. If $E = \emptyset$ or $E = \Omega$, then $P(E) - Q(E) = 0 \le \sqrt{\frac{1}{2}\mathrm{KL}(P \,\|\, Q)}$ (as $\mathrm{KL}(P \,\|\, Q) \ge 0$ by Lemma 2(a)). Otherwise $Q(E) \in (0, 1)$, so parts (b) and Lemma 2(b) give $2(P(E) - Q(E))^2 \le \mathrm{kl}(P(E) \,\|\, Q(E)) \le \mathrm{KL}(P \,\|\, Q)$. Replacing $Z$ by $1 - Z$ yields the reverse inequality. $\square$

**Lemma 4 (Quadratic Upper Bound on Rademacher KL).** *For all $a, b \in [-1/2, 1/2]$,*
$$\mathrm{KL}\bigl(\mathrm{Rad}(a) \,\|\, \mathrm{Rad}(b)\bigr) \le \frac{4}{3}(a - b)^2.$$

*Proof.* Set $p := (1+a)/2 \in [1/4, 3/4]$ and $q := (1+b)/2 \in [1/4, 3/4]$. Using $\log u \le u - 1$,
$$\mathrm{KL}\bigl(\mathrm{Rad}(a) \,\|\, \mathrm{Rad}(b)\bigr) \le p\!\left(\frac{p}{q} - 1\right) + (1 - p)\!\left(\frac{1 - p}{1 - q} - 1\right) = \frac{(p - q)^2}{q(1 - q)} = \frac{(a - b)^2}{1 - b^2} \le \frac{4}{3}(a - b)^2,$$
since $b^2 \le 1/4$ implies $1 - b^2 \ge 3/4$. $\square$

---

## 5. Theorem A: Base $\Omega(\sqrt{dT})$ Lower Bound for All $d \ge 2$ and $K \ge d$

**Theorem A.** *For every integer $d \ge 2$ and every integer $K \ge d$, there exists a fixed action set $X_{\mathrm{simp}}(d, K) \in \mathcal{X}(d, K)$ such that for every integer $T \ge d^2$,*
$$\inf_{\pi} \sup_{\mathrm{env}} R_T(\pi, \mathrm{env}) \ge \frac{\sqrt{6}}{32}\sqrt{d T}.$$

*Proof.* Let $e_1, \dots, e_d$ be the standard basis of $\mathbb{R}^d$, and define
$$X_{\mathrm{simp}}(d, K) := \{e_1, \dots, e_d\} \cup \left\{\!\left(1 - \frac{j}{K - d + 1}\right) e_1 + \frac{j}{K - d + 1} e_2 : j \in \{1, \dots, K - d\}\!\right\}.$$
Because $d \ge 2$, the extra $K - d$ vectors have strictly increasing second coordinates in $(0, 1)$, so they are pairwise distinct and disjoint from $\{e_1, \dots, e_d\}$ (whose coordinates lie in $\{0, 1\}$). Thus $|X_{\mathrm{simp}}(d, K)| = K$ and $\operatorname{span}(X_{\mathrm{simp}}(d, K)) = \mathbb{R}^d$. Every $x \in X_{\mathrm{simp}}(d, K)$ satisfies $x_i \in [0, 1]$ and $\sum_{i=1}^d x_i = 1$.

Fix $T \ge d^2$ and set $\Delta := \frac{1}{4}\sqrt{\frac{3 d}{2 T}}$. Since $T \ge d^2 \ge 2 d$, we have $\Delta^2 = \frac{3 d}{32 T} \le \frac{3}{64} < \frac{1}{4}$, so $\Delta \in (0, 1/2)$. Set $\theta^{(0)} := 0$ and $\theta^{(i)} := -\Delta e_i$ for $i \in \{1, \dots, d\}$; then $|x \cdot \theta^{(i)}| \le \Delta < 1/2$ for all $x \in X_{\mathrm{simp}}(d, K)$.

Fix any deterministic policy $\pi$, and write $\mathbb{P}_i := \mathbb{P}_{\pi, \theta^{(i)}}$ and $\mathbb{E}_i := \mathbb{E}_{\pi, \theta^{(i)}}$ on $\Omega_T$. Put $W_i(y) := \sum_{t=1}^T (x_t(y))_i \in [0, T]$; then $\sum_{i=1}^d W_i(y) = T$ pointwise and the expected loss difference under $\theta^{(i)}$ against $e_i$ is $\Delta(T - \mathbb{E}_i[W_i])$. Expanding the product PMF and summing backwards over $(y_{t+1}, \dots, y_T)$ and then $y_t \in \{-1, +1\}$ yields the KL chain rule
$$\mathrm{KL}(\mathbb{P}_0 \,\|\, \mathbb{P}_i) = \sum_{t=1}^T \mathbb{E}_0\!\left[\mathrm{KL}\bigl(\mathrm{Rad}(0) \,\|\, \mathrm{Rad}(-\Delta (x_t)_i)\bigr)\right] \le \frac{4}{3}\Delta^2\, \mathbb{E}_0\!\left[\sum_{t=1}^T (x_t)_i^2\right] \le \frac{4}{3}\Delta^2\, \mathbb{E}_0[W_i],$$
using Lemma 4 and $(x_t)_i^2 \le (x_t)_i$. Applying Lemma 3(c) to $Z = W_i / T \in [0, 1]$, averaging over $i = 1, \dots, d$, using $\frac{1}{d}\sum_{i=1}^d \mathbb{E}_0[W_i] = T/d \le T/2$ ($d \ge 2$), and applying Cauchy–Schwarz gives
$$\frac{1}{d}\sum_{i=1}^d \mathbb{E}_i[W_i] \le \frac{T}{d} + T\sqrt{\frac{2}{3}\Delta^2\frac{T}{d}} \le \frac{T}{2} + \frac{T}{4} = \frac{3}{4} T.$$
Therefore
$$\frac{1}{d}\sum_{i=1}^d \mathbb{E}_i\!\left[\sum_{t=1}^T (x_t - e_i) \cdot \theta^{(i)}\right] = \Delta\!\left(T - \frac{1}{d}\sum_{i=1}^d \mathbb{E}_i[W_i]\right) \ge \frac{1}{4}\Delta T = \frac{\sqrt{6}}{32}\sqrt{d T}.$$
Applying Lemma 1 with the uniform distribution on $\{1, \dots, d\}$ completes the proof. $\square$

---

## 6. Low-Coherence Quadratic Polynomial Frame Over $\mathbb{F}_p$

**Lemma 5 (Quadratic Polynomial Code).** *For every prime $p \ge 5$, there exists a set $V_p \subset \mathbb{R}^{p^2}$ of cardinality $|V_p| = p^3$ such that:*
1. $\|v\|_2 = 1$ *for all $v \in V_p$;*
2. $0 \le v \cdot w \le \frac{2}{p}$ *for all distinct $v, w \in V_p$.*

*Proof.* Identify $\mathbb{R}^{p^2}$ with $\mathbb{R}^{\mathbb{F}_p \times \mathbb{F}_p}$, where $\mathbb{F}_p = \mathbb{Z}/p\mathbb{Z}$. For each $(c_0, c_1, c_2) \in \mathbb{F}_p^3$, let $f(a) := c_0 + c_1 a + c_2 a^2$ and define $v_f \in \mathbb{R}^{\mathbb{F}_p \times \mathbb{F}_p}$ by
$$(v_f)_{a, b} := \begin{cases} 1/\sqrt{p} & \text{if } b = f(a), \\ 0 & \text{if } b \neq f(a). \end{cases}$$
Each $a \in \mathbb{F}_p$ uniquely determines $b = f(a)$, so $\|v_f\|_2^2 = \sum_{a \in \mathbb{F}_p} \frac{1}{p} = 1$. For distinct triples defining $f \neq g$, the difference $f - g$ is a nonzero polynomial of degree at most $2$ over the field $\mathbb{F}_p$ (no zero divisors), hence has at most $2$ roots in $\mathbb{F}_p$. Therefore
$$0 \le v_f \cdot v_g = \frac{1}{p}\bigl|\{a \in \mathbb{F}_p : f(a) = g(a)\}\bigr| \le \frac{2}{p}.$$
Since $p \ge 5$ implies $2/p < 1 = \|v_f\|_2^2$, distinct triples produce distinct vectors, so $|V_p| = p^3$. $\square$

---

## 7. Stopped-Prefix Reverse-KL Lemma

**Lemma 6 (Stopped-Prefix KL Inequality).** *Let $X \subset \mathbb{R}^d$ be finite, $T \ge 1$, and $\pi$ be a deterministic policy on $X$. Let $\theta^{(0)}, \theta^{(1)} \in \mathbb{R}^d$ satisfy $|x \cdot \theta^{(0)}| \le 1/2$ and $|x \cdot \theta^{(1)}| \le 1/2$ for all $x \in X$. Let $\Delta > 0$ and $w : X \to [0, \infty)$ satisfy*
$$\bigl(x \cdot (\theta^{(1)} - \theta^{(0)})\bigr)^2 \le \Delta^2 w(x) \qquad \forall x \in X.$$
*For any threshold $B > 0$ and each $y \in \Omega_T = \{-1, +1\}^T$, define*
$$S_0(y) := 0, \qquad S_t(y) := \sum_{s=1}^t w(x_s(y)) \quad (1 \le t \le T),$$
$$\tau(y) := \min\bigl(\{t \in \{1, \dots, T\} : S_t(y) \ge B\} \cup \{T\}\bigr), \qquad A := \{y \in \Omega_T : S_T(y) \ge B\}.$$
*Write $\mathbb{P}_0 := \mathbb{P}_{\pi, \theta^{(0)}}$ and $\mathbb{P}_1 := \mathbb{P}_{\pi, \theta^{(1)}}$. Then*
$$\mathrm{kl}\bigl(\mathbb{P}_1(A) \,\|\, \mathbb{P}_0(A)\bigr) \le \frac{4}{3}\Delta^2 B.$$

*Proof.* Define the stopped-prefix map $\Phi : \Omega_T \to \bigsqcup_{k=1}^T \{-1, +1\}^{k-1}$ by $\Phi(y) := (y_1, \dots, y_{\tau(y)-1})$ (empty tuple when $\tau(y) = 1$), with finite image $\mathcal{U} := \Phi(\Omega_T)$. For $\tilde{y} = (y_1, \dots, y_{k-1}) \in \mathcal{U}$, let $|\tilde{y}| := k - 1$ and $C(\tilde{y}) := \{z \in \Omega_T : (z_1, \dots, z_{k-1}) = \tilde{y}\}$.

1. *Cylinder partition ($\Phi^{-1}(\{\tilde{y}\}) = C(\tilde{y})$):* Clearly $\Phi^{-1}(\{\tilde{y}\}) \subseteq C(\tilde{y})$. Conversely, if $z \in C(\tilde{y})$ and $\Phi(y) = \tilde{y}$, then $\tau(y) = k$ and $z_{<k} = y_{<k}$. Since $x_t$ depends only on the first $t - 1$ feedback bits, $x_t(z) = x_t(y)$ and $S_t(z) = S_t(y)$ for all $1 \le t \le k$. Hence $S_t(z) < B$ for all $1 \le t < k$, and if $k < T$ then $S_k(z) = S_k(y) \ge B$. In both cases ($k < T$ and $k = T$), $\tau(z) = k$ and $\Phi(z) = \tilde{y}$.
2. *Pushforward PMF:* For $\theta \in \{\theta^{(0)}, \theta^{(1)}\}$ and $\tilde{y} = (y_1, \dots, y_{k-1}) \in \mathcal{U}$, summing $\mathbb{P}_\theta(z)$ backwards over $z_T, \dots, z_k \in \{-1, +1\}$ yields
   $$\mathbb{P}_\theta^\Phi(\tilde{y}) := \mathbb{P}_\theta(C(\tilde{y})) = \prod_{s=1}^{k-1} \frac{1 + y_s (x_s(y_{<s}) \cdot \theta)}{2} > 0.$$
3. *$\Phi$-measurability of $A$:* By monotonicity of $S_t$ ($w \ge 0$) and the definition of $\tau$, $S_T(y) \ge B \iff S_{\tau(y)}(y) \ge B$. On each cylinder $C(\tilde{y})$ with $|\tilde{y}| = k - 1$, both $\tau = k$ and $S_k$ are constant, so $A = \Phi^{-1}(\tilde{A})$ for $\tilde{A} := \Phi(A) \subseteq \mathcal{U}$, giving $\mathbb{P}_1(A) = \mathbb{P}_1^\Phi(\tilde{A})$ and $\mathbb{P}_0(A) = \mathbb{P}_0^\Phi(\tilde{A})$.
4. *Overshoot-free chain rule:* Expanding $\mathrm{KL}(\mathbb{P}_1^\Phi \,\|\, \mathbb{P}_0^\Phi)$ via Properties 1–2 and exchanging the sums gives
   $$\mathrm{KL}(\mathbb{P}_1^\Phi \,\|\, \mathbb{P}_0^\Phi) = \sum_{s=1}^{T-1} \sum_{y \in \Omega_T} \mathbb{P}_1(y)\,\mathbf{1}[s < \tau(y)] \log\frac{1 + y_s (x_s(y_{<s}) \cdot \theta^{(1)})}{1 + y_s (x_s(y_{<s}) \cdot \theta^{(0)})}.$$
   For each $s \in \{1, \dots, T - 1\}$, since $s < T$ and $S_t$ is nondecreasing, the event $\{s < \tau(y)\}$ equals $\{S_s(y) < B\}$, which depends only on $y_{<s}$ (as does $x_s$). Summing over $(y_{s+1}, \dots, y_T)$ and then over $y_s \in \{-1, +1\}$, and applying Lemma 4 together with $(x \cdot (\theta^{(1)} - \theta^{(0)}))^2 \le \Delta^2 w(x)$, yields
   $$\mathrm{KL}(\mathbb{P}_1^\Phi \,\|\, \mathbb{P}_0^\Phi) = \sum_{s=1}^{T-1} \mathbb{E}_1\!\left[\mathbf{1}[s < \tau]\,\mathrm{KL}\bigl(\mathrm{Rad}(x_s \cdot \theta^{(1)}) \,\|\, \mathrm{Rad}(x_s \cdot \theta^{(0)})\bigr)\right] \le \frac{4}{3}\Delta^2\,\mathbb{E}_1[S_{\tau - 1}].$$
   Pointwise on $\Omega_T$, either $\tau(y) = 1$ (so $S_0(y) = 0 < B$) or $\tau(y) \ge 2$ (so $S_{\tau(y)-1}(y) < B$ by minimality of $\tau(y)$). Thus $S_{\tau - 1} < B$ everywhere, giving $\mathrm{KL}(\mathbb{P}_1^\Phi \,\|\, \mathbb{P}_0^\Phi) \le \frac{4}{3}\Delta^2 B$.

By Property 3 and Lemma 2(b) on $\tilde{A} \subseteq \mathcal{U}$, $\mathrm{kl}(\mathbb{P}_1(A) \,\|\, \mathbb{P}_0(A)) \le \mathrm{KL}(\mathbb{P}_1^\Phi \,\|\, \mathbb{P}_0^\Phi) \le \frac{4}{3}\Delta^2 B$. $\square$

---

## 8. Theorem B: Multi-Block Product-of-Codes Lower Bound

**Theorem B.** *Let integers $d \ge 2$, $K \le 2^d$, $m \ge 1$, prime $p \ge 5$, and integer $K_0$ satisfy*
$$m p^2 \le d, \qquad p^2 < K_0 \le p^3, \qquad K_0^m + d \le K.$$
*Then there exists a fixed action set $X \in \mathcal{X}(d, K)$ (independent of $T$) such that for every integer $T \ge d^2$,*
$$\inf_{\pi} \sup_{\mathrm{env}} R_T(\pi, \mathrm{env}) > \frac{3}{100}\, m p \sqrt{T \log\!\left(\frac{K_0}{p^2}\right)}.$$

*Proof.* **Step 1 (Action set construction and coherence).** Choose a subset $X_0 = \{v^{(1)}, \dots, v^{(K_0)}\} \subseteq V_p \subset \mathbb{R}^{p^2}$ via Lemma 5. Decompose $\mathbb{R}^d = (\mathbb{R}^{p^2})^m \times \mathbb{R}^{d - m p^2}$ and let $u_r(x) \in \mathbb{R}^{p^2}$ denote the $r$-th block projection of $x \in \mathbb{R}^d$ ($1 \le r \le m$). Define
$$X_{\mathrm{code}} := \bigl\{(u_1, \dots, u_m, 0_{d - m p^2}) : u_1, \dots, u_m \in X_0\bigr\},$$
$$X_{\mathrm{span}} := \left\{\frac{1}{2p} e_k : k \in \{1, \dots, d\}\right\}, \qquad X_{\mathrm{pad}} := \left\{\frac{1}{2p}\cdot\frac{j}{r_{\mathrm{pad}} + 1} e_1 : j \in \{1, \dots, r_{\mathrm{pad}}\}\right\},$$
where $r_{\mathrm{pad}} := K - K_0^m - d \ge 0$, and set $X := X_{\mathrm{code}} \cup X_{\mathrm{span}} \cup X_{\mathrm{pad}}$. The $\ell_2$-norms on $X_{\mathrm{code}}$, $X_{\mathrm{span}}$, and $X_{\mathrm{pad}}$ lie in $\{\sqrt{m}\}$ ($\ge 1$), $\{\frac{1}{2p}\}$ ($\le \frac{1}{10}$), and $(0, \frac{1}{2p})$ respectively, so the three sets are pairwise disjoint; elements within each piece are distinct, hence $|X| = K_0^m + d + r_{\mathrm{pad}} = K$, and $X_{\mathrm{span}} \subset X$ guarantees $\operatorname{span}(X) = \mathbb{R}^d$. Moreover, for every $x \in X$, $r \in \{1, \dots, m\}$, and $i \in [K_0] := \{1, \dots, K_0\}$, $\|u_r(x)\|_2 \le 1$, and whenever $u_r(x) \neq v^{(i)}$ we have $|u_r(x) \cdot v^{(i)}| \le 2/p$ (either by Lemma 5 for $x \in X_{\mathrm{code}}$, or by $\|u_r(x)\|_2 \le \frac{1}{2p} < \frac{2}{p}$ for $x \in X_{\mathrm{span}} \cup X_{\mathrm{pad}}$). Therefore
$$0 \le 1 - u_r(x) \cdot v^{(i)}, \qquad u_r(x) \neq v^{(i)} \implies 1 - u_r(x) \cdot v^{(i)} \ge 1 - \frac{2}{p}, \tag{1}$$
and
$$\bigl(u_r(x) \cdot v^{(i)}\bigr)^2 \le \mathbf{1}[u_r(x) = v^{(i)}] + \frac{4}{p^2}. \tag{2}$$

**Step 2 (Parameter family and boundedness).** Fix $T \ge d^2$ and set
$$\Delta := \sqrt{\frac{3}{128}\cdot\frac{p^2 \log(K_0 / p^2)}{T}} > 0.$$
Since $K_0^m \le K \le 2^d$ and $\log 2 < 1$, we have $m \log(K_0 / p^2) < m \log K_0 = \log(K_0^m) \le d \log 2 < d$. Together with $m p^2 \le d$ and $T \ge d^2$,
$$m^2 \Delta^2 = \frac{3}{128}\cdot\frac{(m p^2)\cdot m\log(K_0/p^2)}{T} < \frac{3}{128}\cdot\frac{d^2}{T} \le \frac{3}{128} < \frac{1}{4},$$
so $m \Delta < 1/2$. For each multi-index $\mathbf{i} = (i_1, \dots, i_m) \in [K_0]^m$, define $x^{(\mathbf{i})} := (v^{(i_1)}, \dots, v^{(i_m)}, 0_{d - m p^2}) \in X_{\mathrm{code}}$ and $\theta^{(\mathbf{i})} := -\Delta x^{(\mathbf{i})}$. For every $x \in X$, $|x \cdot \theta^{(\mathbf{i})}| \le \Delta \sum_{r=1}^m |u_r(x) \cdot v^{(i_r)}| \le m\Delta < 1/2$, and similarly zeroing out block $r$ yields $\theta^{(i_{-r}, 0)}$ satisfying $|x \cdot \theta^{(i_{-r}, 0)}| \le (m - 1)\Delta < 1/2$.

**Step 3 (Single-block stopped-prefix reverse KL bound).** Fix a deterministic policy $\pi$, a block $r \in \{1, \dots, m\}$, and indices $i_{-r} \in [K_0]^{m-1}$ for the remaining blocks. Write $\theta^{(0)} := \theta^{(i_{-r}, 0)}$, $\theta^{(i)} := \theta^{(i_{-r}, i)}$ ($i \in [K_0]$), $\mathbb{P}_0 := \mathbb{P}_{\pi, \theta^{(0)}}$, and $\mathbb{P}_i := \mathbb{P}_{\pi, \theta^{(i)}}$. Define
$$N_{r, i}(y) := \sum_{t=1}^T \mathbf{1}[u_r(x_t(y)) = v^{(i)}], \qquad S_t^{(i)}(y) := \sum_{s=1}^t \bigl(u_r(x_s(y)) \cdot v^{(i)}\bigr)^2,$$
$$B := \frac{8 T}{p^2}, \qquad A_i := \bigl\{y \in \Omega_T : S_T^{(i)}(y) \ge B\bigr\}, \qquad p_i := \mathbb{P}_i(A_i), \qquad q_i := \mathbb{P}_0(A_i).$$
By (2), $S_T^{(i)}(y) \le N_{r, i}(y) + \frac{4T}{p^2}$, so $y \in A_i \implies N_{r, i}(y) \ge \frac{4T}{p^2}$. Because $v^{(1)}, \dots, v^{(K_0)}$ are pairwise distinct, $\sum_{i=1}^{K_0} N_{r, i}(y) \le T$, giving $\sum_{i=1}^{K_0} \mathbf{1}[y \in A_i] \le \frac{T}{4T/p^2} = \frac{p^2}{4}$ pointwise. Taking $\mathbb{E}_0$ and dividing by $K_0$ yields
$$\bar{q} := \frac{1}{K_0}\sum_{i=1}^{K_0} q_i \le \frac{p^2}{4 K_0} < \frac{1}{4}. \tag{3}$$
Next, $(x \cdot (\theta^{(i)} - \theta^{(0)}))^2 = \Delta^2 (u_r(x) \cdot v^{(i)})^2$, so Lemma 6 yields
$$\mathrm{kl}(p_i \,\|\, q_i) \le \frac{4}{3}\Delta^2 B = \frac{32}{3}\frac{\Delta^2 T}{p^2} = \frac{1}{4}\log\!\left(\frac{K_0}{p^2}\right) \qquad \forall i \in [K_0].$$
We claim $\bar{p} := \frac{1}{K_0}\sum_{i=1}^{K_0} p_i < 1/2$. Because $\mathbb{P}_0, \mathbb{P}_i > 0$ on $\Omega_T$, $q_i = 0 \implies p_i = 0$ and $q_i = 1 \implies p_i = 1$. If $\bar{q} = 0$, then every $p_i = 0$ and $\bar{p} = 0 < 1/2$. Otherwise $\bar{q} \in (0, 1/4)$, and Lemmas 2(c), 3(a), and (3) give
$$\bar{p}\log\!\left(\frac{4 K_0}{p^2}\right) - \log 2 \le \bar{p}\log\frac{1}{\bar{q}} - \log 2 \le \mathrm{kl}(\bar{p} \,\|\, \bar{q}) \le \frac{1}{K_0}\sum_{i=1}^{K_0}\mathrm{kl}(p_i \,\|\, q_i) \le \frac{1}{4}\log\!\left(\frac{K_0}{p^2}\right).$$
If $\bar{p} \ge 1/2$, the left-hand side would be at least $\frac{1}{2}(\log 4 + \log(K_0/p^2)) - \log 2 = \frac{1}{2}\log(K_0/p^2) > \frac{1}{4}\log(K_0/p^2)$ (since $K_0 > p^2$), a contradiction. Thus $\bar{p} < 1/2$, so $\frac{1}{K_0}\sum_{i=1}^{K_0} \mathbb{P}_i(A_i^c) > 1/2$.

On $A_i^c$, every pull with $u_r(x_t) = v^{(i)}$ contributes $1$ to $S_T^{(i)}$, so $N_{r, i}(y) \le S_T^{(i)}(y) < \frac{8T}{p^2}$. Using (1) and $p \ge 5$,
$$\sum_{t=1}^T \Delta\bigl(1 - u_r(x_t(y)) \cdot v^{(i)}\bigr) \ge \Delta\!\left(1 - \frac{2}{p}\right)\bigl(T - N_{r, i}(y)\bigr) > \Delta\!\left(1 - \frac{2}{p}\right)\!\left(1 - \frac{8}{p^2}\right) T \ge \frac{51}{125}\Delta T.$$
By nonnegativity of each summand, taking expectations and averaging over $i \in [K_0]$ gives
$$\frac{1}{K_0}\sum_{i=1}^{K_0} \mathbb{E}_{\pi, \theta^{(i_{-r}, i)}}\!\left[\sum_{t=1}^T \Delta\bigl(1 - u_r(x_t) \cdot v^{(i)}\bigr)\right] > \frac{51}{250}\Delta T. \tag{4}$$

**Step 4 (Multi-block Assouad sum).** Since $(x - x^{(\mathbf{i})}) \cdot \theta^{(\mathbf{i})} = \sum_{r=1}^m \Delta(1 - u_r(x) \cdot v^{(i_r)})$, averaging uniformly over $\mathbf{i} \in [K_0]^m$ and applying (4) for each $r$ and $i_{-r}$ yields
$$\frac{1}{K_0^m}\sum_{\mathbf{i} \in [K_0]^m} \mathbb{E}_{\pi, \theta^{(\mathbf{i})}}\!\left[\sum_{t=1}^T (x_t - x^{(\mathbf{i})}) \cdot \theta^{(\mathbf{i})}\right] \ge \frac{51}{250} m \Delta T = \frac{51}{250}\sqrt{\frac{3}{128}}\, m p \sqrt{T \log\!\left(\frac{K_0}{p^2}\right)}.$$
Because $(51/250)^2 \cdot (3/128) = 7{,}803 / 8{,}000{,}000 > 7{,}200 / 8{,}000{,}000 = (3/100)^2$, applying Lemma 1 with $L = \frac{51}{250}\sqrt{\frac{3}{128}}\, m p \sqrt{T \log(K_0 / p^2)}$ yields strict inequality $\inf_\pi \sup_{\mathrm{env}} R_T(\pi, \mathrm{env}) \ge L > \frac{3}{100}\, m p \sqrt{T \log(K_0/p^2)}$. $\square$

---

## 9. Bertrand Prime Bracketing and Proof of Theorem 1

**Lemma 7 (Bertrand Prime Bracket).** *For every integer $q \ge 6$, there exists a prime $p \ge 5$ with $\frac{q + 1}{2} \le p \le q$. Consequently, for every integer $d \ge 36$ and every $1 \le m \le M := \lfloor d / 36 \rfloor$, there exists a prime $p_m \ge 5$ satisfying*
$$\frac{1}{2}\sqrt{\frac{d}{m}} < p_m \le \sqrt{\frac{d}{m}}, \qquad \text{and hence} \qquad \frac{d}{4} < m p_m^2 \le d.$$

*Proof.* Put $n := \lfloor q / 2 \rfloor \ge 3$. By Bertrand's postulate (proved self-containedly in `Solution.lean` via Erdős's central-binomial argument with primorial bound $\prod_{p \le n} p \le 4^n$), there exists a prime $p$ with $n < p \le 2 n$. Then $p \le q$, $p \ge 5$ (as $p > 3$ and $4$ is composite), and $p \ge \lfloor q/2 \rfloor + 1 \ge (q + 1)/2$ for both even and odd $q$. Applying this to $q_m := \lfloor \sqrt{d/m} \rfloor \ge 6$ gives $\frac{1}{2}\sqrt{d/m} < \frac{q_m + 1}{2} \le p_m \le q_m \le \sqrt{d/m}$. $\square$

### Proof of Theorem 1

Fix integers $d \ge 2$ and $d \le K \le 2^d$, and let $T \ge d^2$. Using $2 < e < 3$ (so $\log 2 < 1 < \log 3 < 2$), partition all pairs $(d, K)$ into four exhaustive cases:

- **Case 1 ($2 \le d < 36$):** Since $K/d \le 2^d / 2 = 2^{d-1} \le 2^{34}$, we have $\max\{1, \log(K/d)\} < 36$. By Theorem A with $X_{\mathrm{simp}}(d, K)$,
  $$\inf_\pi \sup_{\mathrm{env}} R_T(\pi, \mathrm{env}) \ge \frac{\sqrt{6}}{32}\sqrt{dT} > \frac{\sqrt{6}}{192}\sqrt{d \max\{1, \log(K/d)\}}\sqrt{T} > \frac{1}{400}\sqrt{d \max\{1, \log(K/d)\}}\sqrt{T},$$
  since $6 / 192^2 = 1/6{,}144 > 1/160{,}000 = 1/400^2$.

- **Case 2 ($d \ge 36$ and $d \le K < 3 d$):** Here $\max\{1, \log(K/d)\} < 2$, so Theorem A gives $\frac{\sqrt{6}}{32}\sqrt{dT} > \frac{\sqrt{3}}{32}\sqrt{d \max\{1, \log(K/d)\}}\sqrt{T} > \frac{1}{400}\sqrt{d \max\{1, \log(K/d)\}}\sqrt{T}$.

In the remaining cases ($d \ge 36$ and $K \ge 3 d$), $\log(K/d) \ge \log 3 > 1$, so $\max\{1, \log(K/d)\} = \log(K/d)$. Set $M := \lfloor d/36 \rfloor \ge 1$, pick primes $p_m \ge 5$ via Lemma 7 for $1 \le m \le M$, and set $N_m := p_m^{3m}$.

- **Case 3 ($d \ge 36$ and $3 d \le K < d + p_1^3$):** Apply Theorem B with $m = 1$, $p = p_1$, and $K_0 := K - d$. Then $p_1^2 \le d$, $K_0 \ge 2 d > p_1^2$, $K_0 < p_1^3$, and $K_0^1 + d = K$. For $u = K/d \ge 3$, $(u - 1)^2 - u = u(u - 3) + 1 \ge 1 > 0$ implies $u - 1 > \sqrt{u}$, so
  $$\frac{K_0}{p_1^2} \ge \frac{K}{d} - 1 > \sqrt{\frac{K}{d}} \implies \log\!\left(\frac{K_0}{p_1^2}\right) > \frac{1}{2}\log\!\left(\frac{K}{d}\right).$$
  Combined with $p_1^2 > d/4$, we get $1^2 \cdot p_1^2 \log(K_0 / p_1^2) > \frac{1}{8} d \log(K/d) > \frac{1}{144} d \log(K/d)$, and Theorem B gives $> \frac{3}{100}\cdot\frac{1}{12}\sqrt{d\log(K/d)T} = \frac{1}{400}\sqrt{d\max\{1,\log(K/d)\}T}$.

- **Case 4 ($d \ge 36$ and $\max\{3 d, d + p_1^3\} \le K \le 2^d$):** Since $N_1 = p_1^3 \le K - d$, let $m^* := \max\{m \in \{1, \dots, M\} : N_m \le K - d\}$ and apply Theorem B with $m = m^*$, $p = p_{m^*}$, and $K_0 := p_{m^*}^3$ (so $\log(K_0 / p^2) = \log p_{m^*}$).
  - *Subcase 4a ($m^* < M$):* By maximality, $K - d < N_{m^* + 1}$. Since $m^* < d/36$, $\frac{d}{4 m^*} > 9$, so Lemma 7 gives $\log p_{m^*} > \frac{1}{2}\log(\frac{d}{4 m^*}) > \frac{1}{2}\log 9$ and
    $$\log p_{m^* + 1} \le \frac{1}{2}\log\!\left(\frac{d}{m^* + 1}\right) < \frac{1}{2}\log\!\left(\frac{d}{4 m^*}\right) + \frac{1}{2}\log 4 < \log p_{m^*} + \frac{1}{2}\log 9 < 2 \log p_{m^*}.$$
    With $m^* + 1 \le 2 m^*$ and $K - d > K/d$ (as $K \ge 3 d$ and $d \ge 2$),
    $$\log(K/d) < \log(K - d) < \log N_{m^* + 1} = 3(m^* + 1)\log p_{m^* + 1} < 12 m^* \log p_{m^*}.$$
    Multiplying by $m^* p_{m^*}^2 > d/4$ yields $(m^*)^2 p_{m^*}^2 \log p_{m^*} > \frac{1}{48} d \log(K/d) > \frac{1}{144} d \log(K/d)$.
  - *Subcase 4b ($m^* = M = \lfloor d/36 \rfloor$):* Writing $d = 36 M + r$ ($0 \le r \le 35 < 36 M$) gives $M > d/72$. Since $p_M \ge 5 > 4 = 2^2$, $\log p_M > 2 \log 2$. Together with $M p_M^2 > d/4$ and $\log(K/d) < \log K \le d \log 2$,
    $$M^2 p_M^2 \log p_M > \frac{d}{72} \cdot \frac{d}{4} \cdot (2 \log 2) = \frac{1}{144} d \cdot (d \log 2) > \frac{1}{144} d \log\!\left(\frac{K}{d}\right).$$
  In both subcases, Theorem B gives $\inf_\pi \sup_{\mathrm{env}} R_T(\pi, \mathrm{env}) > \frac{3}{100}\cdot\frac{1}{12}\sqrt{d \log(K/d) T} = \frac{1}{400}\sqrt{d\max\{1,\log(K/d)\}T}$.

Finally, since $\mathcal{R}(d, K, T)/\sqrt{T} \ge \frac{1}{400}\sqrt{d\max\{1, \log(K/d)\}}$ for all $T \ge d^2$ and $\mathcal{R}(d, K, T)/\sqrt{T}$ is uniformly bounded above by the Exp3 bound of Section 3, taking $\liminf_{T \to \infty}$ completes the proof of Theorem 1. $\square$

---

## 10. Discussion and Structural Context

1. **Matching the asymptotic upper bound:** For a singleton context ($S = 1$), Corollary 1 of Ito (NeurIPS 2024) gives an upper bound of order $O\bigl(\sqrt{d T \max\{1, \log(K/d)\}} + \lambda_0 T^{(1-\beta)/2}\bigr)$ with $\beta = \Theta(1/\max\{1, \log(K/d)\})$ and $\lambda_0 \le d$. Dividing by $\sqrt{T}$ and letting $T \to \infty$ kills the lower-order $T^{-\beta/2}$ term, yielding $\limsup_{T \to \infty} \mathcal{R}(d, K, T)/\sqrt{T} = O\bigl(\sqrt{d \max\{1, \log(K/d)\}}\bigr)$. Theorem 1 supplies the matching universal lower bound across the entire range $d \le K \le 2^d$, closing the question posed after Table 1 of Ito (2024) and improving the classical Bubeck–Cesa-Bianchi–Kakade (COLT 2012) $\sqrt{d T \log K}$ scaling to the exact $\sqrt{d T \log_+(K/d)}$ rate whenever $K$ is near $d$.
2. **Comparison with endpoint and contextual lower bounds:** Dani, Hayes, and Kakade (NeurIPS 2007, Theorem 4.3) established $\Omega(d\sqrt{T})$ using the binary hypercube ($K = 2^d$). Ito (NeurIPS 2024, Theorem 4 and Corollary 2) proved a contextual lower bound across $K \le 2^d \le K S$ using $S$ independent contexts, which collapses to $K = 2^d$ when $S = 1$. Meanwhile, allowing time-varying action sets $X_t$ of size $K$ (contextual linear bandits) changes the minimax rate altogether—introducing an unavoidable $\sqrt{\log T}$ factor $\Omega(\sqrt{d T (\log T)(\log K)})$ (Li, Wang, and Zhou, COLT 2019 / IEEE TIT 2024) or polynomial-in-$K$ regimes under adaptive menus (Jin, 2026). Theorem 1 isolates and settles the exact fixed-action-set dependence on $(d, K)$.
3. **Why low-coherence polynomial codes + stopped-prefix reverse KL work:** Any single-block construction in $\mathbb{R}^{p^2}$ with $K_0 \in (p^2, p^3]$ arms can achieve coherence $O(1/p)$ by the Welch bound, which is attained deterministically by quadratic polynomials over $\mathbb{F}_p$ (and in general degree-$r$ polynomials give $p^{r+1}$ vectors of coherence $r/p$; degree $2$ suffices to span the polynomial-to-exponential transition once combined with $m$-fold Cartesian products). Crucially, stopping the observation stream at $\tau - 1$ before observing $y_\tau$ turns the high-coherence direction problem of standard forward-KL Pinsker bounds into an overshoot-free reverse-KL cap, unlocking the $\log(K_0 / p^2)$ factor cleanly with completely elementary finite-sum algebra.
