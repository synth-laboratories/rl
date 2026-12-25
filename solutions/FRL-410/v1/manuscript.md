# Sharp Minimax Characterization of Fallible-Expert Online Multiclass Prediction with Correctness-Only Feedback

*Independent human peer review and priority confirmation remain pending.*

## Abstract

We determine the tight joint asymptotic order of the minimax expected mistake bound $M(n, k, r)$ for online multiclass prediction with $n \ge k \ge 2$ experts, $k$ labels, mistake budget $r \ge 0$, correctness-only bandit feedback, and an oblivious adversary over arbitrary finite horizons. Resolving the open problem of Filmus, Hanneke, Mehalel, and Moran (NeurIPS 2024, Section 1.2 after Theorem 1.6 and Section 4.1), we prove that for all integers $n \ge k \ge 2$ and $r \ge 0$,
$$\max\!\left\{\frac{k - 1}{2}\lfloor \log_k n \rfloor + \frac{k - 1}{k}\, r,\; r\right\} \;\le\; M(n, k, r) \;\le\; \frac{128}{7}\, k \log_k n + 32\, r,$$
and hence $\frac{1}{8}\, k \log_k n + \frac{1}{2}\, r \le M(n, k, r) \le 19\, k \log_k n + 32\, r$, closing the factor-of-$k$ gap on the mistake budget between the prior bounds $\Omega(k \log_k n + r)$ and $O(k \log_k n + k r)$. The upper bound combines a single-round information–mistake tradeoff governed by the exact multiclass mismatch conservation law $\sum_{y=1}^k \mathbb{P}(\mathbf{1}[X = y] \ne \mathbf{1}[Y = y]) = 2\mathbb{P}(X \ne Y)$, Bayesian entropy telescoping over the canonical valid expert, finite-horizon Von Neumann minimax duality with Kuhn's mixed-to-behavioral conversion, and sequential compactness to pass from finite horizons to unbounded finite sequences. A stage-doubling wrapper extends the guarantee to unknown $r^*$ with bound $483\,k\log_k n + 916\,r^*(s)$. Every lemma, theorem, and corollary—including the infinite-product probability-space realization of behavioral learners—is formally verified in standalone Lean 4.24.0 (`Solution.lean`, 9 certified targets, standard axioms only).

---

## 1. Problem Formulation

Fix integers $n \ge k \ge 2$ and $r \ge 0$. Write $[m] := \{1, \dots, m\}$, let $\ln$ denote the natural logarithm, and set $\log_k n := \frac{\ln n}{\ln k} \ge 1$.

1. **Valid oblivious sequences.** For each $T \ge 0$, let
   $$\mathcal{S}_T^{\mathrm{exact}} := \left\{ s = ((x_1, y_1), \dots, (x_T, y_T)) \in ([k]^n \times [k])^T : \exists\, i \in [n],\; \sum_{t=1}^T \mathbf{1}[x_t(i) \ne y_t] \le r \right\}$$
   (with $\mathcal{S}_0^{\mathrm{exact}} = \{()\}$) and $\mathcal{S} := \bigsqcup_{T=0}^\infty \mathcal{S}_T^{\mathrm{exact}}$.

2. **Histories and learners.** For each $t \ge 1$, the finite set of round-$t$ observable histories is $\mathcal{H}_t := ([k]^n \times [k] \times \{0, 1\})^{t-1} \times [k]^n$, and $\mathcal{H} := \bigsqcup_{t=1}^\infty \mathcal{H}_t$.
   - A **behavioral randomized learner** $\mathcal{A} : \mathcal{H} \to \Delta([k])$ assigns to each history a probability distribution over $[k]$ and induces on any sequence $s \in ([k]^n \times [k])^T$ the trajectory law $\mathbb{P}_{\mathcal{A}, s}(\hat{y}) := \prod_{t=1}^T \mathcal{A}(h_t(s, \hat{y}_{<t}))(\hat{y}_t)$ (where $b_j := \mathbf{1}[\hat{y}_j = y_j]$) and expected mistake count $\mathrm{Err}(\mathcal{A}, s) := \sum_{\hat{y} \in [k]^T} \mathbb{P}_{\mathcal{A}, s}(\hat{y}) \sum_{t=1}^T \mathbf{1}[\hat{y}_t \ne y_t]$.
   - A **general randomized learner** $L$ consists of an arbitrary probability space $(\Omega, \mathcal{F}, \mathbb{P})$ and a family of deterministic learners $A_\omega : \mathcal{H} \to [k]$ such that the mistake count $L(A_\omega, s)$ is measurable for every finite sequence $s$, with expected mistakes $\mathrm{Err}(L, s) := \int_\Omega L(A_\omega, s)\,d\mathbb{P}(\omega)$. Every behavioral learner $\mathcal{A}$ embeds into this class with identical expected mistakes on every finite sequence via the infinite product measure $\bigotimes_{h \in \mathcal{H}} \mathcal{A}(h)$ on $[k]^{\mathcal{H}}$.

3. **Minimax mistake bound.**
   $$M(n, k, r) := \inf_{L} \sup_{s \in \mathcal{S}} \mathrm{Err}(L, s),$$
   where the infimum ranges over all general randomized learners knowing $(n, k, r)$ but no upper bound on the horizon $T$.

---

## 2. Main Results

**Theorem 1 (Sharp Minimax Characterization).** *For all integers $n \ge k \ge 2$ and $r \ge 0$,*
$$\max\!\left\{\frac{k - 1}{2}\lfloor \log_k n \rfloor + \frac{k - 1}{k}\, r,\; r\right\} \;\le\; M(n, k, r) \;\le\; \frac{128}{7}\, k \log_k n + 32\, r.$$
*In particular, $\frac{1}{8}\, k \log_k n + \frac{1}{2}\, r \le M(n, k, r) \le 19\, k \log_k n + 32\, r$, so $M(n, k, r) = \Theta(k \log_k n + r)$ jointly in $n, k, r$ with universal constants.*

**Corollary 2 (Budget-Agnostic Doubling Learner).** *For all integers $n \ge k \ge 2$, there exists a single behavioral randomized learner $\mathcal{A}_{n, k}$ (knowing only $n$ and $k$, and knowing neither $T$ nor $r^*$) such that for every finite sequence $s \in ([k]^n \times [k])^T$ with best-expert mistake count $r^*(s) := \min_{i \in [n]} \sum_{t=1}^T \mathbf{1}[x_t(i) \ne y_t]$,*
$$\mathrm{Err}(\mathcal{A}_{n, k}, s) \;\le\; 483\, k \log_k n + 916\, r^*(s).$$

---

## 3. Elementary Entropy and Discrete Information Theory

### Lemma 1 (Binary Entropy Inequalities)
Let $h(x) := -x \ln x - (1 - x)\ln(1 - x)$ on $(0, 1)$ with $h(0) = h(1) = 0$. Then:
- **(a)** $h(1 - x) = h(x)$ on $[0, 1]$; $h$ is continuous on $[0, 1]$ and strictly increasing on $[0, 1/2]$.
- **(b)** For $x \in (0, 1/2]$, $x \ln(1/x) + \frac{1}{2} x \le h(x) \le x \ln(1/x) + x$.
- **(c)** For $x \in (0, 1/2]$, $h(x) - h(x/8) \ge \frac{7}{8} x \ln(1/x)$ and $h(x) - h(x/8) \ge \frac{1}{2} x$.
- **(d)** For integers $k \ge 2$ and $x \in [\frac{1}{4k}, \frac{1}{2}]$, $x \ln(1/x) \ge \frac{\ln(4k)}{4k} > \frac{\ln k}{4k}$.
- **(e)** For integers $k \ge 2$, $\frac{k}{\ln k} \ge e > \frac{9}{4}$.

**Proof.**
(a) Symmetry is immediate; continuity follows from $\lim_{x \to 0^+} x \ln x = 0$; on $(0, 1/2)$, $h'(x) = \ln\frac{1-x}{x} > 0$.
(b) Using $\ln u \le u - 1$ for $u > 0$: at $u = 1 - x \in [1/2, 1)$, $-(1-x)\ln(1-x) \ge x(1-x) \ge \frac{1}{2}x$; at $u = (1-x)^{-1}$, $(1-x)\ln\frac{1}{1-x} \le x$.
(c) Subtracting (b) at $x$ and $x/8 \in (0, 1/16]$ yields $h(x) - h(x/8) \ge \frac{7}{8} x \ln(1/x) + \frac{3 - \ln 8}{8} x$. Since $e > 2 \implies e^3 > 8 \implies \ln 8 < 3$, the second term is positive. Since $e < 2.72 \implies e^2 < 8 \implies \ln 2 > \frac{2}{3}$ and $\ln(1/x) \ge \ln 2$, we also get $h(x) - h(x/8) \ge \frac{7}{12} x > \frac{1}{2} x$.
(d) $f(x) = -x \ln x$ has $f''(x) = -1/x < 0$, hence is concave on $[\frac{1}{4k}, \frac{1}{2}]$. Induction proves $4k \le 4^k$ for $k \ge 2$ ($k = 2$: $8 \le 16$; step: $4(k+1) \le 4\cdot 2k \le 4\cdot 4k \le 4^{k+1}$), so $\frac{\ln(4k)}{4k} \le \frac{\ln 2}{2}$ and $f(x) \ge \frac{\ln(4k)}{4k} > \frac{\ln k}{4k}$.
(e) Applying $\ln u \le u - 1$ to $u = k/e$ gives $\ln k \le k/e$, so $\frac{k}{\ln k} \ge e > \frac{9}{4}$. $\square$

### Lemma 2 (Finite-Space Information Theory)
On any finite probability space $(\Omega, \mathbb{P})$ with random variables $A, B, C$ in finite sets $\mathcal{A}, \mathcal{B}, \mathcal{C}$ (using $0\ln 0 := 0$ and restricting conditional expectations to positive-probability conditioning events):
- **(a)** $0 \le H(A) \le \ln |\mathcal{A}|$ and $H(A \mid B) \ge 0$.
- **(b)** $I(A; C) \ge 0$ and $I(A; C \mid B) \ge 0$.
- **(c)** If $A \perp C \mid B$, then $I(A; C \mid B) = 0$.
- **(d)** Data processing: $I(f(A); g(C)) \le I(A; C)$ for any deterministic maps $f, g$.
- **(e)** For $\{0, 1\}$-valued $Z, B'$ with $q = \mathbb{P}(Z = 1)$ and $\delta = \mathbb{P}(Z \ne B')$, $I(Z; B') \ge h(q) - h(\delta)$.

**Proof.**
(a)–(b) follow directly from $\ln u \le u - 1$ applied to $u = \frac{1}{|\mathcal{A}|p(a)}$ and $u = \frac{p_A(a)p_C(c)}{p(a,c)}$. (c) Conditional independence gives $H(A \mid B = b, C = c) = H(A \mid B = b)$ on every positive-probability $(b, c)$, so $H(A \mid B, C) = H(A \mid B)$. (d) The chain rule and invariance under the bijection $A \mapsto (A, f(A))$ yield $I(A; C) = I(f(A); C) + I(A; C \mid f(A)) \ge I(f(A); C)$; symmetry applies the same step to $g(C)$. (e) Setting $E := \mathbf{1}[Z \ne B']$, on $\{B' = 0\}$ we have $Z = E$ and on $\{B' = 1\}$ we have $Z = 1 - E$, so $H(Z \mid B' = b) = H(E \mid B' = b)$ for each $b$ with $\mathbb{P}(B' = b) > 0$. Averaging gives $H(Z \mid B') = H(E \mid B') \le H(E) = h(\delta)$, hence $I(Z; B') = H(Z) - H(Z \mid B') \ge h(q) - h(\delta)$. $\square$

---

## 4. Single-Round Tradeoff and Upper Bound

### Lemma 3 (Single-Round Information–Mistake Tradeoff)
Fix $k \ge 2$ and $[k]$-valued random variables $(X, Y)$ on a finite probability space. Set $p(y) := \mathbb{P}(X = y)$, $\epsilon := \mathbb{P}(X \ne Y)$, and pick a maximizer $y_{\max} \in \arg\max_{y \in [k]} p(y)$. Define $\tilde{p} \in \Delta([k])$ by $\tilde{p} := \delta_{y_{\max}}$ if $p(y_{\max}) \ge \frac{1}{2}$ and $\tilde{p} := p$ otherwise. With
$$M := \sum_{y=1}^k \tilde{p}(y)\,\mathbb{P}(Y \ne y), \qquad J := \sum_{y=1}^k \tilde{p}(y)\, I(\mathbf{1}[X = y]; \mathbf{1}[Y = y]),$$
we have
$$M \;\le\; \frac{128}{7}\frac{k}{\ln k}\, J + 32\,\epsilon.$$

**Proof.**
*Case 1: $p(y_{\max}) \ge \frac{1}{2}$.* Set $q := 1 - p(y_{\max}) \in [0, 1/2]$, $Z := \mathbf{1}[X = y_{\max}]$, $B := \mathbf{1}[Y = y_{\max}]$, and $\delta := \mathbb{P}(Z \ne B)$. Then $M = \mathbb{P}(Y \ne y_{\max}) \le q + \epsilon$ and $\delta \le \epsilon$.
- If $q \le 8\epsilon$, then $M \le 9\epsilon \le 32\epsilon \le \frac{128}{7}\frac{k}{\ln k} J + 32\epsilon$.
- If $q > 8\epsilon$, then $0 \le \delta \le \epsilon < q/8 \le 1/16 < 1/2$. Lemmas 2(e), 1(a), and 1(c) give $J \ge h(q) - h(\delta) \ge h(q) - h(q/8) \ge \frac{1}{2} q$. Hence $M < \frac{9}{8} q \le \frac{9}{4} J \le \frac{k}{\ln k} J \le \frac{128}{7}\frac{k}{\ln k} J + 32\epsilon$ by Lemma 1(e).

*Case 2: $p(y_{\max}) < \frac{1}{2}$.* Here $\tilde{p} = p$ and $M \le 1$.
- If $\epsilon \ge \frac{1}{32}$, then $M \le 1 \le 32\epsilon \le \frac{128}{7}\frac{k}{\ln k} J + 32\epsilon$.
- If $\epsilon < \frac{1}{32}$, set $\delta_y := \mathbb{P}(\mathbf{1}[X = y] \ne \mathbf{1}[Y = y])$. Because $\{X = y, Y \ne y\}_{y \in [k]}$ and $\{X \ne y, Y = y\}_{y \in [k]}$ each partition $\{X \ne Y\}$, we obtain the exact conservation identity
  $$\sum_{y=1}^k \delta_y = 2\epsilon.$$
  Define $G := \{y \in [k] : \delta_y \le p(y)/8\}$ and $G' := \{y \in G : p(y) \ge \frac{1}{4k}\}$. Then $\sum_{y \notin G} p(y) \le 8\sum_{y \notin G} \delta_y \le 16\epsilon < \frac{1}{2}$, so $\sum_{y \in G} p(y) > \frac{1}{2}$. Since $|G \setminus G'| \le k$, $\sum_{y \in G \setminus G'} p(y) \le \frac{1}{4}$, hence $\sum_{y \in G'} p(y) > \frac{1}{4}$. For every $y \in G'$, we have $\frac{1}{4k} \le p(y) < \frac{1}{2}$ and $0 \le \delta_y \le \frac{p(y)}{8} < \frac{1}{16}$, so Lemmas 2(e), 1(a), 1(c), and 1(d) give
  $$I(\mathbf{1}[X = y]; \mathbf{1}[Y = y]) \ge h(p(y)) - h(p(y)/8) \ge \frac{7}{8} p(y)\ln\frac{1}{p(y)} \ge \frac{7\ln k}{32 k}.$$
  Summing over $G'$ gives $J \ge \frac{7\ln k}{32 k}\sum_{y \in G'} p(y) > \frac{7\ln k}{128 k}$, so $M \le 1 < \frac{128}{7}\frac{k}{\ln k} J \le \frac{128}{7}\frac{k}{\ln k} J + 32\epsilon$. $\square$

### Lemma 4 (Finite-Horizon Bayesian Upper Bound)
For all $n \ge k \ge 2$, $r \ge 0$, $T \ge 1$, and every prior $\mu \in \Delta(\mathcal{S}_T^{\mathrm{exact}})$, there exists a behavioral learner $\mathcal{B}_\mu$ with
$$\mathbb{E}_{S \sim \mu}[\mathrm{Err}(\mathcal{B}_\mu, S)] \;\le\; \frac{128}{7}\, k \log_k n + 32\, r.$$

**Proof.**
Fix a canonical valid expert $\iota(s) \in [n]$ making at most $r$ mistakes on $s \in \mathcal{S}_T^{\mathrm{exact}}$, and write $I^* := \iota(S)$. Construct $\mathcal{B}_\mu$ inductively for $t = 1, \dots, T$: given $\mathcal{B}_\mu$ on rounds $< t$, form the prefix joint law $\mathbb{P}_t$ on $\mathcal{S}_T^{\mathrm{exact}} \times [k]^{t-1}$; for each $h_t = (h_{t-1}, x_t) \in \mathcal{H}_t$ with positive probability, set $\mathcal{B}_\mu(h_t) := \tilde{p}_{h_t}$ via Lemma 3 applied to the posterior marginal $p_{h_t}(y) = \mathbb{P}_t(x_t(I^*) = y \mid H_{t-1} = h_{t-1}, X_t = x_t)$ (and uniform on zero-probability histories). Under the resulting full joint law $\mathbb{P}$ on $\mathcal{S}_T^{\mathrm{exact}} \times [k]^T$, backward summation confirms that $\mathbb{P}_t$ is the marginal of $\mathbb{P}$, and the product factorization yields $\hat{Y}_t \perp S \mid (H_{t-1}, X_t)$, hence $\hat{Y}_t \perp (I^*, Y_t) \mid (H_{t-1}, X_t)$.

For each positive-probability history $h_t$ and label $y$ with $\mathcal{B}_\mu(h_t)(y) > 0$, conditioning on $\hat{Y}_t = y$ fixes $B_t = \mathbf{1}[Y_t = y]$ without changing the conditional law of $(I^*, Y_t)$; since $\mathbf{1}[x_t(I^*) = y]$ is a function of $I^*$, Lemma 2(d) gives $I(I^*; B_t \mid H_{t-1}, X_t, \hat{Y}_t = y) \ge I(\mathbf{1}[x_t(I^*) = y]; \mathbf{1}[Y_t = y] \mid H_{t-1} = h_{t-1}, X_t = x_t)$. Weighting by $\mathcal{B}_\mu(h_t)(y)$, applying Lemma 3 at each $h_t$, and averaging over $(H_{t-1}, X_t)$ gives
$$\mathbb{P}(\hat{Y}_t \ne Y_t) \le \frac{128}{7}\frac{k}{\ln k}\, I(I^*; B_t \mid H_{t-1}, X_t, \hat{Y}_t) + 32\,\mathbb{P}(X_t(I^*) \ne Y_t).$$
By the entropy chain rule, $H(I^* \mid H_{t-1}) - H(I^* \mid H_t) = I(I^*; X_t \mid H_{t-1}) + I(I^*; \hat{Y}_t \mid H_{t-1}, X_t) + I(I^*; B_t \mid H_{t-1}, X_t, \hat{Y}_t)$, where the first term is $\ge 0$ (Lemma 2(b)) and the second is $0$ (Lemma 2(c)). Summing over $t = 1, \dots, T$ telescopes the information terms to $H(I^*) - H(I^* \mid H_T) \le \ln n$ (Lemma 2(a)), while $\sum_{t=1}^T \mathbb{P}(X_t(I^*) \ne Y_t) \le r$ by definition of $I^*$. Combining yields $\frac{128}{7} k \log_k n + 32 r$. $\square$

### Lemma 5 (Finite-Horizon Minimax Bound via Von Neumann and Kuhn)
For all $n \ge k \ge 2$, $r \ge 0$, and $T \ge 1$, there exists a behavioral learner $\mathcal{A}^{(T)}$ such that $\mathrm{Err}(\mathcal{A}^{(T)}, s) \le B := \frac{128}{7} k \log_k n + 32 r$ for every valid sequence $s \in \bigsqcup_{L=0}^T \mathcal{S}_L^{\mathrm{exact}}$ of length $L \le T$.

**Proof.**
Let $\mathcal{D}_T = \prod_{h \in \mathcal{H}_{\le T}} [k]$ be the finite nonempty set of horizon-$T$ deterministic learners. For any prior $\mu \in \Delta(\mathcal{S}_T^{\mathrm{exact}})$, taking the product measure $\pi_\mu(A) = \prod_{h \in \mathcal{H}_{\le T}} \mathcal{B}_\mu(h)(A(h))$ reproduces $\mathrm{Err}(\mathcal{B}_\mu, s)$ because histories at rounds $1, \dots, T$ are pairwise distinct, so $\min_{A \in \mathcal{D}_T} \mathbb{E}_{S \sim \mu}[L(A, S)] \le B$. By Von Neumann's minimax theorem on the finite payoff matrix $L : \mathcal{D}_T \times \mathcal{S}_T^{\mathrm{exact}} \to \mathbb{R}$, there exists a mixed strategy $\pi^{(T)} \in \Delta(\mathcal{D}_T)$ with $\mathbb{E}_{A \sim \pi^{(T)}}[L(A, s)] \le B$ for all $s \in \mathcal{S}_T^{\mathrm{exact}}$.

For each $h_t \in \mathcal{H}_t$, define the consistency set $E(h_t) := \{A \in \mathcal{D}_T : \forall j < t,\; A(h_t|_j) = \hat{y}_j\}$ and set $\mathcal{A}^{(T)}(h_t)(y) := \pi^{(T)}(\{A \in E(h_t) : A(h_t) = y\}) / \pi^{(T)}(E(h_t))$ when $\pi^{(T)}(E(h_t)) > 0$, else $1/k$. Perfect recall yields $\{A \in E(h_t) : A(h_t) = \hat{y}_t\} = E(h_{t+1})$, so the trajectory product telescopes to $\pi^{(T)}(\{\mathrm{traj}(A, s) = \hat{y}\})$ both when every $\pi^{(T)}(E(h_t)) > 0$ and when some first $t_0 \ge 2$ hits $\pi^{(T)}(E(h_{t_0})) = 0$ (making both sides $0$). Thus $\mathrm{Err}(\mathcal{A}^{(T)}, s) \le B$ for all $s \in \mathcal{S}_T^{\mathrm{exact}}$. For shorter sequences $s \in \mathcal{S}_L^{\mathrm{exact}}$ ($L \le T$), padding with $T - L$ rounds of $x_t = (1, \dots, 1), y_t = 1$ stays in $\mathcal{S}_T^{\mathrm{exact}}$ and preserves the prefix distribution, giving $\mathrm{Err}(\mathcal{A}^{(T)}, s) \le \mathrm{Err}(\mathcal{A}^{(T)}, s_{\mathrm{pad}}) \le B$. $\square$

### Lemma 6 (Extension to Unbounded Finite Horizon via Compactness)
For all $n \ge k \ge 2$ and $r \ge 0$, there exists a single behavioral learner $\mathcal{A}^* : \mathcal{H} \to \Delta([k])$ with $\mathrm{Err}(\mathcal{A}^*, s) \le \frac{128}{7} k \log_k n + 32 r$ for every $s \in \mathcal{S}$. Consequently, $M(n, k, r) \le \frac{128}{7} k \log_k n + 32 r$.

**Proof.**
Extend each $\mathcal{A}^{(T)}$ arbitrarily (e.g., uniformly) to all $h \in \mathcal{H}$. Since $\mathcal{H}$ is countable and $\Delta([k]) \subset \mathbb{R}^k$ is compact, Cantor diagonalization yields a strictly increasing subsequence $T_1 < T_2 < \dots \to \infty$ such that $\mathcal{A}^{(T_m)}(h) \to \mathcal{A}^*(h) \in \Delta([k])$ for every $h \in \mathcal{H}$. For any fixed finite sequence $s \in \mathcal{S}_L^{\mathrm{exact}}$, $\mathrm{Err}(\mathcal{A}, s)$ is a finite polynomial in finitely many coordinates of $\mathcal{A}$, so $\mathrm{Err}(\mathcal{A}^*, s) = \lim_{m \to \infty} \mathrm{Err}(\mathcal{A}^{(T_m)}, s) \le B$ (as $T_m \ge L$ eventually). Realizing $\mathcal{A}^*$ as a `RandLearner` via $\bigotimes_{h \in \mathcal{H}} \mathcal{A}^*(h)$ gives $M(n, k, r) \le B$. $\square$

---

## 5. Matching Lower Bound

### Lemma 7 (Lower Bound)
For all $n \ge k \ge 2$ and $r \ge 0$,
$$M(n, k, r) \;\ge\; \max\!\left\{\frac{k - 1}{2}\lfloor \log_k n \rfloor + \frac{k - 1}{k}\, r,\; r\right\} \;\ge\; \frac{1}{8}\, k \log_k n + \frac{1}{2}\, r.$$

**Proof.**
By Yao's principle (linearity of expectation over the finite support $\mathcal{S}_T^{\mathrm{exact}}$), any general randomized learner $L$ satisfies $\sup_{s \in \mathcal{S}} \mathrm{Err}(L, s) \ge \min_{A \in \mathcal{D}_T} \mathbb{E}_{S \sim \mu}[L(A, S)]$ for any prior $\mu$ on $\mathcal{S}_T^{\mathrm{exact}}$.

- **Bound 1:** Let $d := \lfloor \log_k n \rfloor \ge 1$ ($k^d \le n$) and $T := kd + r$. Identify the first $k^d$ experts with $[k]^d$ and set the remaining experts constantly to $1$. Draw $s^* = (s_1^*, \dots, s_d^*) \sim \mathrm{Unif}([k]^d)$ and $z_1, \dots, z_r \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Unif}([k])$. In phase $m \in [d]$ ($k$ consecutive rounds), expert $s \in [k]^d$ predicts $s_m$, remaining experts predict $1$, and the true label is $s_m^*$; in the last $r$ rounds, all experts predict $1$ and the true labels are $z_1, \dots, z_r$. Expert $s^*$ makes at most $r$ mistakes deterministically. Fix any $A \in \mathcal{D}_T$. Conditioned on $(s_1^*, \dots, s_{m-1}^*)$, the zero-feedback predictions $g_1, \dots, g_k$ of $A$ in phase $m$ are fixed; letting $\tau(y) := \min(\{j \in [k] : g_j = y\} \cup \{k + 1\})$, injectivity on $\{y : \tau(y) \le k\}$ yields $\frac{1}{k}\sum_{y=1}^k (\tau(y) - 1) \ge \frac{1}{k}\sum_{j=1}^k (j - 1) = \frac{k-1}{2}$ expected mistakes per phase. Each final round incurs mistake probability $\frac{k-1}{k}$, giving $\frac{k-1}{2} d + \frac{k-1}{k} r$.
- **Bound 2:** For $r \ge 1$, let $T := 2r$, fix expert $1$ to $1$, expert $2$ to $2$, remaining experts to $1$, and draw $y_1, \dots, y_{2r} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Unif}(\{1, 2\})$. By pigeonhole one of experts $1, 2$ makes at most $r$ mistakes deterministically, while every deterministic learner errs with probability $\ge \frac{1}{2}$ on each round, giving $\ge r$.

Finally, $d \ge 1 \implies \log_k n < d + 1 \le 2d$, and $k \ge 2 \implies k - 1 \ge \frac{1}{2} k$ and $\frac{k-1}{k} \ge \frac{1}{2}$, yielding $\frac{1}{8} k \log_k n + \frac{1}{2} r$. Combining Lemmas 6 and 7 proves Theorem 1. $\square$

---

## 6. Budget-Agnostic Doubling Wrapper (Proof of Corollary 2)

Let $C_1 := \frac{128}{7}$, $C_2 := 32$, $r_0 := \lceil k \log_k n \rceil$, $r_m := 2^m r_0$, $E_m := C_1 k \log_k n + C_2 r_m$, and $\theta_m := \lceil 4 E_m \rceil$. Define $\mathcal{A}_{n, k}$ in stages $m = 0, 1, \dots$: stage $m$ runs a fresh independent copy of $\mathcal{A}^*_{n, k, r_m}$ from Lemma 6 until cumulative mistakes within stage $m$ reach $\theta_m$, then advances to stage $m + 1$.

Fix any finite sequence $s$ of length $T$ with $r^* := r^*(s)$ (trivial for $T = 0$). Whenever $r_m \ge r^*$, conditioned on entering stage $m$ ($F_m$) at round $\tau_m$, the remaining deterministic suffix $s_{>\tau_m}$ has best-expert loss $\le r^* \le r_m$; Lemma 6 and Markov's inequality give $\mathbb{P}(F_{m+1} \mid F_m, \tau_m) \le E_m / \theta_m \le \frac{1}{4}$, so $\mathbb{P}(F_{m+1} \mid F_m) \le \frac{1}{4}$. Using $k \log_k n \ge 2 \implies r_0 \le \frac{3}{2} k \log_k n$ and $1 \le \frac{1}{2} k \log_k n$, together with $\theta_m < 4 E_m + 1$:
- If $r^* \le r_0$, then $\mathbb{P}(F_m) \le 4^{-m}$ for all $m \ge 0$, so $\mathbb{E}[\sum_m M_m] \le \frac{4}{3}(4C_1 k \log_k n + 1) + 8 C_2 r_0 \le \frac{10126}{21} k \log_k n < 483\, k \log_k n$.
- If $r^* > r_0$, pick the smallest $j \ge 1$ with $r_j \ge r^*$ (so $r_j < 2 r^*$). Deterministic summation over $m < j$ contributes at most $(4 C_1 + \frac{1}{2} + 4 C_2) r_j < (8 C_1 + 1 + 8 C_2) r^*$, while geometric decay $\mathbb{P}(F_m) \le 4^{-(m-j)}$ for $m \ge j$ contributes at most $(\frac{16}{3} C_1 + \frac{2}{3}) k \log_k n + 16 C_2 r^*$. Summing gives $\frac{2062}{21} k \log_k n + \frac{6407}{7} r^* < 483\, k \log_k n + 916\, r^*$. $\square$
