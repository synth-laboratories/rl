# Worked Example: Effective-Alphabet Restriction, Multiclass Rollouts, and Sharpness

Fix a finite nonempty state set $S$, an arbitrary measurable alphabet $(\Sigma, \mathcal{A})$, and a nonempty class $\Pi \subseteq S^{S \times \Sigma}$ of measurable deterministic transition rules $\pi : S \times \Sigma \to S$ of finite Natarajan dimension $d := \operatorname{Ndim}(\Pi)$. For any length $T \ge 1$ and any input $x = (s_0, (\sigma_1, \dots, \sigma_T)) \in S \times \Sigma^T$, the terminal state $\pi^{(T)}(x) \in S$ is defined recursively by $\pi^{(0)}(s_0, \emptyset) := s_0$ and $\pi^{(t)}(s_0, w_{1:t}) := \pi(\pi^{(t-1)}(s_0, w_{1:t-1}), \sigma_t)$. Given an unknown target $\pi^* \in \Pi$ and unknown distribution $\rho$ on $S \times \Sigma^T$, proper non-adaptive end-to-end ERM draws $m$ i.i.d. inputs $D = (x_1, \dots, x_m) \sim \rho^{\otimes m}$, queries the terminal state $\pi^{*(T)}(x_i)$ on each ($n_s = n_q = m$), and returns $\hat{\pi}^{(T)}$ for any consistent $\hat{\pi} \in \Pi$.

## Common Mistake

Two standard instincts go wrong when analyzing the sample complexity of length-$T$ finite-state rollouts:

1. **Applying Natarajan's lemma globally to $S \times \Sigma$ instead of to the sample's active alphabet.** Bounding $|\Pi|$ over the full one-step domain $S \times \Sigma$ yields $|\Pi| \le (1 + |S|\cdot|\Sigma|\binom{|S|}{2})^d$, whose logarithm grows as $d \log |\Sigma|$ and diverges whenever $\Sigma$ is infinite (such as $\Sigma = \mathbb{R}$). Restricting $\Pi$ to $X_Z := S \times \Sigma_Z$ for a fixed $n$-tuple $Z \in (S \times \Sigma^T)^n$ replaces $|\Sigma|$ with $|\Sigma_Z| \le n T$, eliminating $|\Sigma|$ completely.
2. **Assuming finite Natarajan dimension implies a finite online mistake bound, or forgetting measurability on uncountable $\Sigma$.** On $S = \{0, 1\}, \Sigma = \mathbb{R}$, threshold-parity rules have $\operatorname{Ndim}(\Pi) = 1$ yet $\operatorname{Ldim}(\Pi) = \infty$, so online-to-batch mistake bounds fail. Conversely, without a standard PAC measurability assumption (such as Suslin parametrization), even a Borel one-step class of Natarajan dimension $1$ at $T = 1$ admits a zero-training-error ERM with population error $1$ under ZFC + CH.

---

## Questions

1. **Effective-Alphabet Restriction on an Infinite Alphabet.**
   Let $S = \{0, 1, 2\}$, $\Sigma = \mathbb{R}$, $T = 5$, and $n = 4$. Suppose $Z = (z_1, z_2, z_3, z_4) \in (S \times \mathbb{R}^5)^4$ is a $4$-tuple of length-$5$ inputs.
   (a) What is the maximum possible cardinality of the effective domain $X_Z := S \times \Sigma_Z$?
   (b) Prove by induction on $t \in \{0, \dots, T\}$ that if $\pi_1, \pi_2 \in \Pi$ satisfy $\pi_1|_{X_Z} = \pi_2|_{X_Z}$, then $\pi_1^{(T)}(z_j) = \pi_2^{(T)}(z_j)$ for every $j \in \{1, \dots, n\}$.
   (c) Deduce an explicit numeric upper bound on $|\Pi^{(5)}(Z)|$ when $\operatorname{Ndim}(\Pi) = 2$, using both the exact Natarajan sum $B(N, K, d) = \sum_{i=0}^d \binom{N}{i}\binom{K}{2}^i$ and the simplified bound $(n T |S|^3)^d$.

2. **Fiber Double-Counting in Natarajan's Lemma.**
   In the inductive step of Natarajan's lemma on a domain $X$ of size $N \ge 1$ with chosen point $x_0 \in X$ and $X' := X \setminus \{x_0\}$:
   (a) Prove the elementary inequality $m - 1 \le \binom{m}{2}$ for every integer $m \ge 1$, and identify all $m \ge 1$ where equality holds.
   (b) Suppose $h' \in \mathcal{F}'$ has $m(h') = 4$ distinct extensions at $x_0$ in $\mathcal{F} \subseteq Y^X$ (with $|Y| = 5$). How many unordered pairs $\{a, b\} \in \binom{Y}{2}$ satisfy $h' \in \mathcal{F}_{\{a, b\}}$, and how does this compare to $m(h') - 1$?
   (c) Why does Natarajan-shattering a set $C \subseteq X'$ by $\mathcal{F}_{\{a,b\}}$ imply that $C \cup \{x_0\}$ is Natarajan-shattered by $\mathcal{F}$?

3. **Pairing-Swap Combinatorics in Realizable Symmetrization.**
   Fix $m = 4$, $\varepsilon = 1/2$ (so $\varepsilon m / 2 = 1$), and consider three double-sample error vectors $v = (a, b) \in \{0, 1\}^4 \times \{0, 1\}^4$:
   - $v^{(1)} = ((1, 0, 0, 0),\, (1, 0, 0, 0))$,
   - $v^{(2)} = ((0, 0, 0, 0),\, (0, 0, 0, 0))$,
   - $v^{(3)} = ((1, 0, 1, 0),\, (0, 1, 0, 0))$.
   For each $v$, compute the exact set $S_v := \{\sigma \in \{0, 1\}^4 : \forall i,\, u_i(v, \sigma) = 0 \text{ and } \sum_{i=1}^4 w_i(v, \sigma) \ge 1\}$ and verify $|S_v| / 2^4 \le 2^{-\varepsilon m / 2} = 1/2$.

4. **Threshold-Parity Sharpness and Infinite Littlestone Dimension.**
   Let $S = \{0, 1\}$, $\Sigma = \mathbb{R}$, and $\pi_\theta(s, \sigma) := s \oplus \mathbf{1}[\sigma < \theta]$ ($\theta \in \mathbb{R}$).
   (a) For $T = 7$, compute $k = \lfloor \log_2(T + 1) \rfloor$, write down the $k$ explicit sharpness words $w^{(0)}, \dots, w^{(k-1)} \in \mathbb{R}^7$ from Proposition 7, and verify directly that $\theta_5 = 5.5$ evaluates $(\pi_{5.5}^{(7)}(0, w^{(0)}), \pi_{5.5}^{(7)}(0, w^{(1)}), \pi_{5.5}^{(7)}(0, w^{(2)}))$ to the binary representation of $5$.
   (b) For depth $L = 3$, write down the $7$ internal threshold values $\sigma(\text{prefix})$ of the dyadic Littlestone tree and verify directly that the path $(b_1, b_2, b_3) = (1, 0, 1)$ is realized by $\theta = \frac{1}{2} + \frac{1}{8} + \frac{1}{16} = \frac{11}{16}$.

5. **Why Measurability Cannot Be Dropped ($T = 1$, $|S| = 2$, $d = 1$ under ZFC + CH).**
   Assume the Continuum Hypothesis, and let $\prec$ be a well-ordering of $[0, 1]$ of order type $\omega_1$. Define $\Pi := \{\pi_\theta : \theta \in [0, 1]\} \cup \{\pi_\infty\}$ on $S = \{0, 1\}$, $\Sigma = [0, 1]$ by $\pi_\theta(s, \sigma) := \mathbf{1}[\sigma \preceq \theta]$ and $\pi_\infty(s, \sigma) := 1$.
   (a) Prove that every $\pi \in \Pi$ is Borel-measurable and that $\operatorname{Ndim}(\Pi) = 1$.
   (b) Show that for $\pi^* = \pi_\infty$ and $\rho = \delta_0 \otimes \operatorname{Leb}([0, 1])$, every nonempty finite sample $D$ admits a consistent rule $\hat{\pi} \in \Pi$ with $L_D(\hat{\pi}) = 0$ and $L_\rho(\hat{\pi}) = 1$.
   (c) Explain where the proof of Lemma 4 breaks down for this class.

---

## Worked answers

1. **Effective-Alphabet Restriction.**
   (a) Across $n = 4$ words of length $T = 5$, at most $n T = 20$ distinct real symbols appear in $\Sigma_Z$, so $|X_Z| = |S| \cdot |\Sigma_Z| \le 3 \cdot 20 = 60$.
   (b) Fix $j \in \{1, \dots, n\}$. At $t = 0$, $\pi_1^{(0)}(s_0^{(j)}, \emptyset) = s_0^{(j)} = \pi_2^{(0)}(s_0^{(j)}, \emptyset)$. Assume equality holds at $t - 1$ ($1 \le t \le T$), with common state $s \in S$. By definition of $\Sigma_Z$, the $t$-th symbol $\sigma_t^{(j)}$ belongs to $\Sigma_Z$, so $(s, \sigma_t^{(j)}) \in S \times \Sigma_Z = X_Z$. Because $\pi_1|_{X_Z} = \pi_2|_{X_Z}$, we obtain $\pi_1^{(t)}(s_0^{(j)}, w^{(j)}_{1:t}) = \pi_1(s, \sigma_t^{(j)}) = \pi_2(s, \sigma_t^{(j)}) = \pi_2^{(t)}(s_0^{(j)}, w^{(j)}_{1:t})$. Evaluating at $t = T$ completes the induction.
   (c) With $N \le 60$, $K = 3$ (so $\binom{K}{2} = 3$), and $d = 2$, Lemma 1 and Lemma 2 give
   $$|\Pi^{(5)}(Z)| \le B(60, 3, 2) = 1 + 60 \cdot 3 + \binom{60}{2} \cdot 3^2 = 1 + 180 + 1770 \cdot 9 = 16{,}111,$$
   while the simplified bound in Corollary 3 gives $(n T |S|^3)^d = (4 \cdot 5 \cdot 27)^2 = 540^2 = 291{,}600$ (and $(1 + n T |S|^3 / 2)^d = 271^2 = 73{,}441$). Notice all bounds are completely independent of $|\mathbb{R}|$.

2. **Fiber Double-Counting.**
   (a) For $m \ge 1$, $\binom{m}{2} - (m - 1) = \frac{m(m-1) - 2(m-1)}{2} = \frac{(m-1)(m-2)}{2} \ge 0$, because $(m - 1)(m - 2)$ is zero for $m \in \{1, 2\}$ and strictly positive for $m \ge 3$. Equality holds precisely when $m = 1$ or $m = 2$.
   (b) If $m(h') = 4$, then $\mathrm{fib}(h')$ contains $\binom{4}{2} = 6$ unordered $2$-element subsets $\{a, b\}$, so $h'$ belongs to $6$ pair classes $\mathcal{F}_{\{a,b\}}$, which strictly exceeds $m(h') - 1 = 3$ (slack $3 = \frac{3 \cdot 2}{2}$).
   (c) Suppose $C \subseteq X'$ is Natarajan-shattered by $\mathcal{F}_{\{a,b\}}$ via $f_0, f_1$. Extend them to $\tilde{f}_0, \tilde{f}_1$ on $C \cup \{x_0\}$ by $\tilde{f}_0(x_0) := a$ and $\tilde{f}_1(x_0) := b$ ($a \ne b$). For any $\tilde{B} \subseteq C \cup \{x_0\}$, pick $h' \in \mathcal{F}_{\{a,b\}}$ matching $f_1$ on $\tilde{B} \cap C$ and $f_0$ on $C \setminus \tilde{B}$. Because $\{a, b\} \subseteq \mathrm{fib}(h')$, there exist $h_a, h_b \in \mathcal{F}$ extending $h'$ with $h_a(x_0) = a$ and $h_b(x_0) = b$. Choosing $h_b$ when $x_0 \in \tilde{B}$ and $h_a$ when $x_0 \notin \tilde{B}$ matches $\tilde{f}_1$ on $\tilde{B}$ and $\tilde{f}_0$ on $(C \cup \{x_0\}) \setminus \tilde{B}$. Thus $C \cup \{x_0\}$ is Natarajan-shattered by $\mathcal{F}$.

3. **Pairing-Swap Combinatorics.**
   - For $v^{(1)}$, coordinate $i = 1$ has $a_1 = b_1 = 1$, so $u_1(v^{(1)}, \sigma) = 1$ for every $\sigma \in \{0, 1\}^4$; hence $S_{v^{(1)}} = \emptyset$ and $|S_{v^{(1)}}| / 16 = 0 \le 1/2$.
   - For $v^{(2)}$, $I_1(v^{(2)}) = \emptyset$ has size $0 < 1$, so $\sum_{i=1}^4 w_i(v^{(2)}, \sigma) = 0 < 1$ for every $\sigma$; hence $S_{v^{(2)}} = \emptyset$ and $|S_{v^{(2)}}| / 16 = 0 \le 1/2$.
   - For $v^{(3)}$, $I_1(v^{(3)}) = \{1, 2, 3\}$ has size $3 \ge 1$. Requiring $u_i = 0$ for $i \in \{1, 2, 3\}$ forces $\sigma_1 = 1$ (swap $(1,0) \mapsto (0,1)$), $\sigma_2 = 0$ (keep $(0,1)$), and $\sigma_3 = 1$ (swap $(1,0) \mapsto (0,1)$), while $\sigma_4 \in \{0, 1\}$ is free; in both cases $\sum w_i = 3 \ge 1$. Thus $S_{v^{(3)}} = \{(1, 0, 1, 0), (1, 0, 1, 1)\}$, giving $|S_{v^{(3)}}| / 16 = 2 / 16 = 1/8 = 2^{-3} \le 1/2$.

4. **Threshold-Parity Sharpness.**
   (a) For $T = 7$, $k = \lfloor \log_2 8 \rfloor = 3$ and the padding value is $2^3 + 1 = 9$:
   - $j = 0$: $2^3 - 1 = 7$ multiples of $1$: $w^{(0)} = (1, 2, 3, 4, 5, 6, 7)$;
   - $j = 1$: $2^2 - 1 = 3$ multiples of $2$: $w^{(1)} = (2, 4, 6, 9, 9, 9, 9)$;
   - $j = 2$: $2^1 - 1 = 1$ multiple of $4$: $w^{(2)} = (4, 9, 9, 9, 9, 9, 9)$.
   At $\theta_5 = 5.5$, the counts of entries strictly below $5.5$ are $5$ (odd $\Rightarrow 1$) for $w^{(0)}$, $2$ (even $\Rightarrow 0$) for $w^{(1)}$, and $1$ (odd $\Rightarrow 1$) for $w^{(2)}$. Starting from $s_0 = 0$, the output vector is $(1, 0, 1)$, matching $5 = 1 \cdot 2^0 + 0 \cdot 2^1 + 1 \cdot 2^2$.
   (b) For $L = 3$, the internal node values are:
   - Depth $0$: $\sigma(\emptyset) = \frac{1}{2}$;
   - Depth $1$: $\sigma(0) = \frac{1}{4}$, $\sigma(1) = \frac{3}{4}$;
   - Depth $2$: $\sigma(0,0) = \frac{1}{8}$, $\sigma(0,1) = \frac{3}{8}$, $\sigma(1,0) = \frac{5}{8}$, $\sigma(1,1) = \frac{7}{8}$.
   Along path $(1, 0, 1)$ with $\theta = \frac{11}{16}$: $\sigma(\emptyset) = \frac{8}{16} < \frac{11}{16}$ gives output $1 = b_1$; $\sigma(1) = \frac{12}{16} \not< \frac{11}{16}$ gives output $0 = b_2$; $\sigma(1,0) = \frac{10}{16} < \frac{11}{16}$ gives output $1 = b_3$.

5. **ZFC + CH Measurability Counterexample.**
   (a) Under CH, every proper initial segment $\{\sigma \in [0, 1] : \sigma \preceq \theta\}$ of an $\omega_1$-well-ordering is countable, hence an $F_\sigma$ Borel set of Lebesgue measure $0$; thus every $\pi_\theta$ (and $\pi_\infty$) is Borel-measurable. For any two points $(s_1, \sigma_1), (s_2, \sigma_2)$, without loss of generality $\sigma_1 \preceq \sigma_2$; then $\pi(s_1, \sigma_1) \ge \pi(s_2, \sigma_2)$ for all $\pi \in \Pi$, so no $2$-element set can be shattered, while $\{(0, \sigma_0)\}$ (for any $\sigma_0$ not equal to the $\prec$-minimum) is shattered by $\pi_{\min_\prec}$ and $\pi_\infty$. Thus $\operatorname{Ndim}(\Pi) = 1$.
   (b) For any nonempty finite sample $D = ((0, \sigma_1), \dots, (0, \sigma_m))$, let $\theta_D := \max_\prec\{\sigma_1, \dots, \sigma_m\} \in [0, 1]$. Then $\sigma_i \preceq \theta_D$ for all $i$, so $\pi_{\theta_D}(0, \sigma_i) = 1 = \pi_\infty(0, \sigma_i)$, giving $L_D(\pi_{\theta_D}) = 0$. Yet $\{\sigma : \pi_{\theta_D}(0, \sigma) = 1\} = \{\sigma : \sigma \preceq \theta_D\}$ is countable and therefore has Lebesgue measure $0$, so $L_\rho(\pi_{\theta_D}) = 1$.
   (c) The double-sample symmetrization event $B$ fails to be $\overline{\rho^{\otimes 2m}}$-measurable: for every fixed $D$, choosing $\pi = \pi_{\max_\prec(D)}$ shows $(D, D') \in B$ for $\rho^{\otimes m}$-almost every $D'$, so $\int (\int \mathbf{1}_B\,dD')\,dD = 1$; conversely, for every fixed $D'$, $L_{D'}(\pi) \ge \varepsilon / 2 > 0$ requires $\pi = \pi_\theta$ with $\theta \prec \max_\prec(D')$, and the union of such initial segments is still countable, so $\mathbf{1}_B(D, D') = 0$ for $\rho^{\otimes m}$-almost every $D$, giving $\int (\int \mathbf{1}_B\,dD)\,dD' = 0 \ne 1$, violating Fubini's theorem.
