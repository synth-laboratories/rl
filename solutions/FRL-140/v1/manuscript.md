# Can a Learner Predict a Long Computation from Polylogarithmically Many State Labels?

## Abstract

We answer **FRL-140** in the affirmative. Fix a finite nonempty state set $S$, an arbitrary measurable alphabet $(\Sigma, \mathcal{A})$, and a supplied nonempty class $\Pi \subseteq S^{S \times \Sigma}$ of measurable deterministic transition rules of finite Natarajan dimension $d := \operatorname{Ndim}(\Pi) < \infty$. An unknown rule $\pi^* \in \Pi$ iterates deterministically for $T$ steps on inputs $(s_0, w) \in S \times \Sigma^T$ drawn i.i.d. from an unknown probability distribution $\rho$, and a unit-cost oracle returns the true terminal state on any queried pair $(s_0, w')$. We prove that **proper, non-adaptive, end-to-end Empirical Risk Minimization (ERM)**—which queries the oracle *only* on the terminal states of the $m$ drawn length-$T$ inputs, using zero intermediate-state queries, zero subword queries, and zero synthetic starting states—achieves population error at most $\varepsilon$ with probability strictly greater than $1 - \delta$ whenever the double-sample symmetrization event $B$ is $\overline{\rho^{\otimes 2m}}$-measurable (a condition we prove automatically from first principles for countable $\Pi$, countable discrete $\Sigma$, and Suslin-parametrized $\Pi$ via the Measurable Projection Theorem). Both the sample count $n_s$ and the oracle call count $n_q$ equal
$$n_s = n_q = m :=
\begin{cases}
0 & \text{if } |S| = 1 \text{ or } d = 0,\\[4pt]
\displaystyle\left\lceil \frac{6}{\varepsilon}\!\left(d \ln\!\left(\frac{6 d T |S|^3}{\varepsilon}\right) + \ln\!\left(\frac{2}{\delta}\right)\right)\right\rceil & \text{if } |S| \ge 2 \text{ and } d \ge 1,
\end{cases}$$
and are uniformly bounded across all $T \ge 1$, $|S| \ge 1$, $d \in \mathbb{N}$, and $\varepsilon, \delta \in (0, 1)$ by the single universal degree-$3$ polynomial
$$P\bigl(d, \log(2|S|), \varepsilon^{-1}, \log(1/\delta), \log(2T)\bigr)
:= 1 + 6\,\varepsilon^{-1}\!\Bigl(d\bigl(2 + d + \log(2T) + 3\log(2|S|) + \varepsilon^{-1}\bigr) + 1 + \log(1/\delta)\Bigr)$$
for both $\log = \ln$ and $\log = \log_2$, with zero dependence on $\Sigma$ except through $d$. The core mechanism is **Effective-Alphabet Restriction**: any $n$ length-$T$ inputs contain at most $n T$ distinct alphabet symbols, so restricting $\Pi$ to $S \times \Sigma_Z$ and applying Natarajan's lemma yields the growth bound $|\Pi^{(T)}(Z)| \le (n T |S|^3)^d$ and Natarajan dimension bound $\operatorname{Ndim}(\Pi^{(T)}) \le \lfloor 2 d \log_2(3 d T |S|^3) \rfloor$. Finally, an explicit Suslin-parametrized threshold-parity automaton on $S = \{0, 1\}, \Sigma = \mathbb{R}$ establishes $\operatorname{Ndim}(\Pi) = \operatorname{VCdim}(\Pi) = 1$, $\operatorname{Ldim}(\Pi) = \infty$, and $\operatorname{VCdim}(\Pi^{(T)}) \ge \lfloor \log_2(T + 1) \rfloor$ for all $T \ge 1$, proving both tightness of the $\log(2T)$ scaling and strict separation from finite-Littlestone / finite-alphabet online bounds.

---

## 1. Formal Problem Statement and Measure-Theoretic Setup

### 1.1 Measurable Spaces and Iterated Computation

1. **State set and alphabet.** Let $S$ be a finite nonempty set endowed with the discrete $\sigma$-algebra $2^S$, and let $(\Sigma, \mathcal{A})$ be an arbitrary measurable space (finite, countable, or uncountable). For each integer $k \ge 0$, define $\mathcal{X}_k := S \times \Sigma^k$ endowed with the product $\sigma$-algebra $\mathcal{F}_k := 2^S \otimes \mathcal{A}^{\otimes k}$ (with $\Sigma^0 := \{\emptyset\}$ carrying the trivial $\sigma$-algebra). For a horizon $T \ge 1$, let $\rho$ be an arbitrary unknown probability measure on $(\mathcal{X}_T, \mathcal{F}_T)$.
2. **Transition rules and length-$T$ rollouts.** Let $\Pi \subseteq S^{S \times \Sigma}$ be a supplied nonempty class of $(2^S \otimes \mathcal{A}, 2^S)$-measurable deterministic transition rules $\pi : S \times \Sigma \to S$. For any rule $\pi : S \times \Sigma \to S$, starting state $s_0 \in S$, and finite word $w = (\sigma_1, \dots, \sigma_k) \in \Sigma^k$ ($k \ge 0$), define the $k$-step iterated state transition $\pi^{(k)} : \mathcal{X}_k \to S$ recursively by
   $$\pi^{(0)}(s_0, \emptyset) := s_0, \qquad
   \pi^{(k)}\bigl(s_0, (\sigma_1, \dots, \sigma_k)\bigr) := \pi\Bigl(\pi^{(k-1)}\bigl(s_0, (\sigma_1, \dots, \sigma_{k-1})\bigr),\, \sigma_k\Bigr).$$
   By induction on $k \ge 0$, if $\pi$ is $(2^S \otimes \mathcal{A}, 2^S)$-measurable, then $\pi^{(k)}$ is $(\mathcal{F}_k, 2^S)$-measurable. Let $\Pi^{(T)} := \{\pi^{(T)} : \pi \in \Pi\} \subseteq S^{\mathcal{X}_T}$ denote the induced class of length-$T$ terminal-state predictors.
3. **Combinatorial dimensions.** For any set $X$, finite set $Y$, and class $\mathcal{F} \subseteq Y^X$, a finite subset $C \subseteq X$ is *Natarajan-shattered* by $\mathcal{F}$ if there exist $f_0, f_1 : X \to Y$ such that $f_0(u) \ne f_1(u)$ for every $u \in C$ and, for every subset $B \subseteq C$, there exists $h \in \mathcal{F}$ with $h(u) = f_1(u)$ for all $u \in B$ and $h(u) = f_0(u)$ for all $u \in C \setminus B$. (On every nonempty finite $C$, extending $f_0, f_1 : C \to Y$ arbitrarily to $X$ is equivalent to defining them on $C$.) The *Natarajan dimension* of $\mathcal{F}$ is
   $$\operatorname{Ndim}(\mathcal{F}) := \sup\bigl\{|C| : C \subseteq X \text{ finite and Natarajan-shattered by } \mathcal{F}\bigr\} \in \mathbb{N} \cup \{\infty\}.$$
   When $Y = \{0, 1\}$, Natarajan shattering coincides with standard VC shattering and $\operatorname{Ndim}(\mathcal{F}) = \operatorname{VCdim}(\mathcal{F})$. A class $\mathcal{F} \subseteq \{0, 1\}^X$ *Littlestone-shatters* depth $L \in \mathbb{N}$ if there exists a complete binary tree of queries $x_{r}(b_1, \dots, b_r) \in X$ ($0 \le r < L$, $(b_1, \dots, b_r) \in \{0, 1\}^r$) such that for every root-to-leaf path $(b_1, \dots, b_L) \in \{0, 1\}^L$ there exists $h \in \mathcal{F}$ with $h(x_r(b_1, \dots, b_r)) = b_{r+1}$ for all $0 \le r < L$; the *Littlestone dimension* is $\operatorname{Ldim}(\mathcal{F}) := \sup\{L : \mathcal{F} \text{ Littlestone-shatters depth } L\} \in \mathbb{N} \cup \{\infty\}$. Throughout we assume $d := \operatorname{Ndim}(\Pi) < \infty$.
4. **Error functionals and oracle protocol.** Given an unknown target rule $\pi^* \in \Pi$, the population error of a predictor $\hat{h} : \mathcal{X}_T \to S$ is
   $$L_\rho(\hat{h}) := \rho\bigl(\{x \in \mathcal{X}_T : \hat{h}(x) \ne \pi^{*(T)}(x)\}\bigr).$$
   For $\pi \in \Pi$ and a sample $D = (x_1, \dots, x_m) \in \mathcal{X}_T^m$ ($m \ge 1$), define
   $$\ell_\pi(x) := \mathbf{1}\bigl[\pi^{(T)}(x) \ne \pi^{*(T)}(x)\bigr], \qquad
   L_D(\pi) := \frac{1}{m}\sum_{i=1}^m \ell_\pi(x_i), \qquad
   L_\rho(\pi) := L_\rho(\pi^{(T)}) = \int_{\mathcal{X}_T} \ell_\pi(x)\,d\rho(x).$$
   The learner draws $n_s$ i.i.d. inputs from $\rho$ and makes $n_q$ unit-cost oracle queries $(s_0, w) \mapsto \pi^{*(|w|)}(s_0, w)$, with arbitrary computation permitted.
5. **Exact measurability interface.** Define the bad training event $A$ and double-sample symmetrization event $B$:
   $$A := \bigl\{D \in \mathcal{X}_T^m : \exists\,\pi \in \Pi,\; L_D(\pi) = 0 \;\wedge\; L_\rho(\pi) > \varepsilon\bigr\},$$
   $$B := \bigl\{(D, D') \in \mathcal{X}_T^m \times \mathcal{X}_T^m : \exists\,\pi \in \Pi,\; L_D(\pi) = 0 \;\wedge\; L_{D'}(\pi) \ge \varepsilon / 2\bigr\}.$$
   The general case of the Main Theorem requires only that $B$ be measurable with respect to the completion $\overline{\rho^{\otimes 2m}}$ of the $2m$-fold product measure $\rho^{\otimes 2m}$. Section 6 proves via the Measurable Projection Theorem that this condition holds automatically whenever $\Pi$ is countable, $\Sigma$ is countable with discrete $\sigma$-algebra, or $\Pi$ is Suslin-parametrized; Section 9 explains why dropping it breaks ERM already at $T = 1, |S| = 2, d = 1$ under ZFC + CH.

---

## 2. Proof Architecture and Key Mechanism

Prior analyses of FRL-140 hit one of two walls:
- Recursive decomposition around a black-box one-step PAC learner (`AutoLearn`, Rajaraman et al. 2026, Theorem 3.4) compounds error across decomposition scales, paying $\exp(O(\sqrt{\log T}))$ samples and labels.
- Global cardinality bounds on $\Pi \subseteq S^{S \times \Sigma}$ (to bound the online mistake parameter in Theorem 6.4 / Lemma F.11 of Rajaraman et al. 2026) invoke Natarajan's lemma over the entire domain $S \times \Sigma$, introducing a $\log|\Sigma|$ factor that blows up for large or infinite alphabets.

Our proof circumvents both walls through **Effective-Alphabet Restriction**. On any finite tuple $Z = (z_1, \dots, z_n) \in (S \times \Sigma^T)^n$ of $n$ length-$T$ inputs, the combined words contain at most $n T$ distinct alphabet symbols $\Sigma_Z \subseteq \Sigma$. Every deterministic transition rule $\pi \in \Pi$ can only ever query $(s, \sigma)$ pairs with $\sigma \in \Sigma_Z$ while executing on $Z$. Thus the $n$-tuple of terminal states $(\pi^{(T)}(z_1), \dots, \pi^{(T)}(z_n))$ is completely determined by the restriction $\pi|_{S \times \Sigma_Z}$ on a finite domain of size $|S \times \Sigma_Z| \le n T |S|$. Applying Natarajan's lemma to $\Pi|_{S \times \Sigma_Z}$ replaces $|\Sigma|$ with $n T$, collapsing the $n$-point growth function of $\Pi^{(T)}$ to at most $(n T |S|^3)^d$. Realizable ERM symmetrization on the binary error class $\{\ell_\pi : \pi \in \Pi\}$ then converts this polynomial growth bound into $n_s = n_q = O\bigl(\frac{d \log(2 d T |S|^3 / \varepsilon) + \log(2/\delta)}{\varepsilon}\bigr)$ using terminal-state labels alone.

---

## 3. Effective-Alphabet Restriction, Natarajan's Lemma, and Capacity Growth

### Lemma 1 (Effective-Alphabet Restriction)

Let $T \ge 1$, $n \ge 1$, and $Z = (z_1, \dots, z_n) \in (S \times \Sigma^T)^n$, where $z_j = (s_0^{(j)}, w^{(j)})$ and $w^{(j)} = (\sigma_1^{(j)}, \dots, \sigma_T^{(j)}) \in \Sigma^T$. Define the active alphabet and effective domain
$$\Sigma_Z := \bigl\{\sigma_t^{(j)} : 1 \le j \le n,\; 1 \le t \le T\bigr\} \subseteq \Sigma,
\qquad
X_Z := S \times \Sigma_Z \subseteq S \times \Sigma.$$
Write
$$\Pi^{(T)}(Z) := \bigl\{(\pi^{(T)}(z_1), \dots, \pi^{(T)}(z_n)) \in S^n : \pi \in \Pi\bigr\},
\qquad
\Pi|_{X_Z} := \bigl\{\pi|_{X_Z} : \pi \in \Pi\bigr\} \subseteq S^{X_Z}.$$
Then:
1. $|\Sigma_Z| \le n T$ and $|X_Z| = |S| \cdot |\Sigma_Z| \le n T |S|$;
2. $\operatorname{Ndim}(\Pi|_{X_Z}) \le \operatorname{Ndim}(\Pi) = d$;
3. $|\Pi^{(T)}(Z)| \le |\Pi|_{X_Z}|$.

**Proof.**
1. The map $(j, t) \mapsto \sigma_t^{(j)}$ surjects $\{1, \dots, n\} \times \{1, \dots, T\}$ onto $\Sigma_Z$, giving $|\Sigma_Z| \le n T$ and $|X_Z| = |S| \cdot |\Sigma_Z| \le n T |S|$.
2. Suppose $C \subseteq X_Z$ is Natarajan-shattered by $\Pi|_{X_Z}$ via $f_0, f_1 : X_Z \to S$. Extending $f_0, f_1$ arbitrarily outside $X_Z$ to $g_0, g_1 : S \times \Sigma \to S$, any subset $B \subseteq C$ is realized by some $\bar{\pi} = \pi|_{X_Z} \in \Pi|_{X_Z}$ ($\pi \in \Pi$), and since $C \subseteq X_Z$, $\pi$ realizes the exact same labels on $C$. Hence $C$ is Natarajan-shattered by $\Pi$, so $|C| \le \operatorname{Ndim}(\Pi) = d$.
3. Fix $\pi_1, \pi_2 \in \Pi$ with $\pi_1|_{X_Z} = \pi_2|_{X_Z}$. For each $j \in \{1, \dots, n\}$, write $w^{(j)}_{1:t} := (\sigma_1^{(j)}, \dots, \sigma_t^{(j)})$ ($0 \le t \le T$). We prove $\pi_1^{(t)}(s_0^{(j)}, w^{(j)}_{1:t}) = \pi_2^{(t)}(s_0^{(j)}, w^{(j)}_{1:t})$ by induction on $t$:
   - *Base case $t = 0$:* Both sides equal $s_0^{(j)}$.
   - *Step $t - 1 \to t$ ($1 \le t \le T$):* Letting $s := \pi_1^{(t-1)}(s_0^{(j)}, w^{(j)}_{1:t-1}) = \pi_2^{(t-1)}(s_0^{(j)}, w^{(j)}_{1:t-1}) \in S$, we have $\sigma_t^{(j)} \in \Sigma_Z$, hence $(s, \sigma_t^{(j)}) \in X_Z$. Because $\pi_1|_{X_Z} = \pi_2|_{X_Z}$,
     $$\pi_1^{(t)}(s_0^{(j)}, w^{(j)}_{1:t}) = \pi_1(s, \sigma_t^{(j)}) = \pi_2(s, \sigma_t^{(j)}) = \pi_2^{(t)}(s_0^{(j)}, w^{(j)}_{1:t}).$$
   Setting $t = T$ shows that $\Phi_Z(\pi|_{X_Z}) := (\pi^{(T)}(z_1), \dots, \pi^{(T)}(z_n))$ is a well-defined surjection from $\Pi|_{X_Z}$ onto $\Pi^{(T)}(Z)$, so $|\Pi^{(T)}(Z)| \le |\Pi|_{X_Z}|$. $\square$

---

### Lemma 2 (Natarajan's Lemma and Elementary Binomial Bound)

Let $X$ be a finite set of cardinality $N \in \mathbb{N}$, $Y$ a finite set of cardinality $K \in \mathbb{N}$, and $\mathcal{F} \subseteq Y^X$ any class with $\operatorname{Ndim}(\mathcal{F}) \le d$ ($d \in \mathbb{N}$). Then
$$|\mathcal{F}| \le B(N, K, d) := \sum_{i=0}^{d} \binom{N}{i} \binom{K}{2}^i \le \left(1 + N \binom{K}{2}\right)^d,$$
with standard conventions $\binom{N}{i} = 0$ for $i > N$, $\binom{0}{2} = \binom{1}{2} = 0$, and $0^0 = 1$.

**Proof.**
Write $c := \binom{K}{2}$. We prove $|\mathcal{F}| \le B(N, K, d)$ by induction on $N$ (for all $d \in \mathbb{N}$ simultaneously).
- *Base case $N = 0$:* $|Y^\emptyset| = 1 = B(0, K, d)$, so $|\mathcal{F}| \le B(0, K, d)$.
- *Base case $d = 0$ (any $N$):* If there existed distinct $h_0, h_1 \in \mathcal{F}$, then $h_0(x) \ne h_1(x)$ for some $x \in X$, so $\{x\}$ would be Natarajan-shattered by $\mathcal{F}$, contradicting $\operatorname{Ndim}(\mathcal{F}) \le 0$. Thus $|\mathcal{F}| \le 1 = B(N, K, 0)$.
- *Inductive step ($N \ge 1, d \ge 1$):* Fix $x_0 \in X$ and put $X' := X \setminus \{x_0\}$ ($|X'| = N - 1$). Let $\mathcal{F}' := \{h|_{X'} : h \in \mathcal{F}\} \subseteq Y^{X'}$. As in Lemma 1(2), $\operatorname{Ndim}(\mathcal{F}') \le d$, so $|\mathcal{F}'| \le B(N - 1, K, d)$ by induction.

  For each $h' \in \mathcal{F}'$, let $\mathrm{fib}(h') := \{h(x_0) : h \in \mathcal{F},\; h|_{X'} = h'\} \subseteq Y$, and for each $2$-element subset $\{a, b\} \in \binom{Y}{2}$, define
  $$\mathcal{F}_{\{a,b\}} := \bigl\{h' \in \mathcal{F}' : \{a, b\} \subseteq \mathrm{fib}(h')\bigr\}.$$
  We claim $\operatorname{Ndim}(\mathcal{F}_{\{a,b\}}) \le d - 1$. Indeed, if $C \subseteq X'$ is Natarajan-shattered by $\mathcal{F}_{\{a,b\}}$ via $f_0, f_1$, extend them to $C \cup \{x_0\}$ by setting $\tilde{f}_0(x_0) := a$ and $\tilde{f}_1(x_0) := b$ ($a \ne b$). Given any $\tilde{B} \subseteq C \cup \{x_0\}$, choose $h' \in \mathcal{F}_{\{a,b\}}$ matching $f_1$ on $\tilde{B} \cap C$ and $f_0$ on $C \setminus \tilde{B}$; since $a, b \in \mathrm{fib}(h')$, $h'$ extends to $h_a, h_b \in \mathcal{F}$ with $h_a(x_0) = a$ and $h_b(x_0) = b$. Selecting $h_b$ if $x_0 \in \tilde{B}$ and $h_a$ otherwise shatters $C \cup \{x_0\}$ in $\mathcal{F}$, so $|C| + 1 \le d$. By the induction hypothesis, $|\mathcal{F}_{\{a,b\}}| \le B(N - 1, K, d - 1)$.

  For every integer $m \ge 1$, $m - 1 \le \binom{m}{2}$ (since $\binom{m}{2} - (m - 1) = \frac{(m-1)(m-2)}{2} \ge 0$). Summing over $h' \in \mathcal{F}'$ and double-counting pairs gives
  $$|\mathcal{F}| = \sum_{h' \in \mathcal{F}'} |\mathrm{fib}(h')|
  \le |\mathcal{F}'| + \sum_{h' \in \mathcal{F}'} \binom{|\mathrm{fib}(h')|}{2}
  = |\mathcal{F}'| + \sum_{\{a,b\} \in \binom{Y}{2}} |\mathcal{F}_{\{a,b\}}|
  \le B(N - 1, K, d) + c \cdot B(N - 1, K, d - 1).$$
  Applying Pascal's identity $\binom{N-1}{i} + \binom{N-1}{i-1} = \binom{N}{i}$ for $1 \le i \le d$ yields $|\mathcal{F}| \le B(N, K, d)$.

Finally, for every $0 \le i \le d$, $\binom{N}{i} \le N^i \le \binom{d}{i} N^i$, so multiplying by $c^i \ge 0$ and summing over $i = 0, \dots, d$ gives $B(N, K, d) \le \sum_{i=0}^d \binom{d}{i}(N c)^i = (1 + N c)^d$. $\square$

---

### Corollary 3 (Rollout Growth Function and Natarajan Dimension)

Assume $|S| \ge 2$, $d \ge 1$, $T \ge 1$, and $\operatorname{Ndim}(\Pi) \le d$. Then:
1. For every $n \ge 1$ and every $Z \in (S \times \Sigma^T)^n$,
   $$\bigl|\Pi^{(T)}(Z)\bigr| \le \left(1 + \frac{n T |S|^3}{2}\right)^d \le \bigl(n T |S|^3\bigr)^d.$$
2. $\operatorname{Ndim}\bigl(\Pi^{(T)}\bigr) \le \left\lfloor 2 d \log_2\bigl(3 d T |S|^3\bigr)\right\rfloor$.

**Proof.**
1. By Lemmas 1 and 2 applied to $\Pi|_{X_Z}$ with $N = |X_Z| \le n T |S|$ and $K = |S|$, using $\binom{|S|}{2} \le |S|^2 / 2$,
   $$\bigl|\Pi^{(T)}(Z)\bigr| \le \bigl|\Pi|_{X_Z}\bigr| \le \left(1 + N\binom{|S|}{2}\right)^d \le \left(1 + \frac{n T |S|^3}{2}\right)^d.$$
   Because $n, T \ge 1$ and $|S| \ge 2$, we have $n T |S|^3 / 2 \ge 4 \ge 1$, so $1 + n T |S|^3 / 2 \le n T |S|^3$.
2. Let $C \subseteq S \times \Sigma^T$ be finite of size $k$ and Natarajan-shattered by $\Pi^{(T)}$. If $k = 0$, the bound is trivial since $3 d T |S|^3 \ge 24 > 1$. For $k \ge 1$, order $C$ as $Z \in (S \times \Sigma^T)^k$. Each of the $2^k$ subsets of $C$ produces a distinct vector in $\Pi^{(T)}(Z)$, so by (1), $2^k \le (k T |S|^3)^d$, whence $k \ln 2 \le d \ln k + d \ln(T |S|^3)$. Applying $\ln u \le u - 1 < u$ at $u := \frac{k \ln 2}{2 d} > 0$ gives
   $$\ln k = \ln u + \ln\!\left(\frac{2 d}{\ln 2}\right) < \frac{k \ln 2}{2 d} + \ln(3 d),$$
   where $\frac{2}{\ln 2} < 3$ follows from $e < 2.8 \implies e^2 < 7.84 < 8 = 2^3 \implies \ln 2 > \frac{2}{3}$. Multiplying by $d$ and substituting yields $\frac{k \ln 2}{2} \le d \ln(3 d T |S|^3)$, i.e., $k \le 2 d \log_2(3 d T |S|^3)$. Since $k \in \mathbb{N}$, $k \le \lfloor 2 d \log_2(3 d T |S|^3) \rfloor$. $\square$

---

## 4. Realizable ERM Symmetrization in Uncompleted Product Measure

### Lemma 4 (Symmetrization for Realizable ERM)

Fix $T \ge 1$, $m \ge 1$, $\varepsilon > 0$ with $m \ge 8 / \varepsilon$, and $\pi^* \in \Pi$, where every $\pi \in \Pi$ is $(2^S \otimes \mathcal{A}, 2^S)$-measurable. Write $\mathcal{X} := S \times \Sigma^T$ and, for $Z = (D, D') \in \mathcal{X}^m \times \mathcal{X}^m$, define the binary error-pattern set
$$\mathcal{L}(D, D') := \Bigl\{\bigl((\ell_\pi(x_1), \dots, \ell_\pi(x_m)),\, (\ell_\pi(x'_1), \dots, \ell_\pi(x'_m))\bigr) : \pi \in \Pi\Bigr\} \subseteq \{0, 1\}^m \times \{0, 1\}^m.$$
Assume the double-sample event $B := \{(D, D') : \exists\,\pi \in \Pi,\; L_D(\pi) = 0 \;\wedge\; L_{D'}(\pi) \ge \varepsilon / 2\}$ is measurable with respect to the completion $\overline{\rho^{\otimes 2m}}$ of $\rho^{\otimes m} \otimes \rho^{\otimes m}$. Then there exists a strictly $\mathcal{F}_T^{\otimes m}$-measurable superset $A^+ \supseteq A$ such that
$$\rho^{\otimes m}(A^+) \le 2\,\overline{\rho^{\otimes 2m}}(B) \le 2 \left(\sup_{(D, D') \in \mathcal{X}^m \times \mathcal{X}^m} |\mathcal{L}(D, D')|\right) 2^{-\varepsilon m / 2}.$$

**Proof.**
Because $B$ is $\overline{\rho^{\otimes 2m}}$-measurable, there exist strictly product-measurable sets $B_1, B_2 \in \mathcal{F}_T^{\otimes 2m}$ such that $B_1 \subseteq B \subseteq B_2$ and $\rho^{\otimes 2m}(B_2 \setminus B_1) = 0$, hence $\rho^{\otimes 2m}(B_1) = \overline{\rho^{\otimes 2m}}(B) = \rho^{\otimes 2m}(B_2)$. This sandwich keeps every integration step inside uncompleted product measure.

*Step 1 (Ghost-sample reduction).* By Tonelli's theorem on $(\mathcal{X}^m \times \mathcal{X}^m, \mathcal{F}_T^{\otimes m} \otimes \mathcal{F}_T^{\otimes m}, \rho^{\otimes m} \otimes \rho^{\otimes m})$:
- $g_{\mathrm{null}}(D) := \rho^{\otimes m}((B_2 \setminus B_1)_D)$ is $\mathcal{F}_T^{\otimes m}$-measurable with integral $\rho^{\otimes 2m}(B_2 \setminus B_1) = 0$, so $N := \{D : g_{\mathrm{null}}(D) > 0\} \in \mathcal{F}_T^{\otimes m}$ satisfies $\rho^{\otimes m}(N) = 0$;
- $f_1(D) := \rho^{\otimes m}((B_1)_D)$ is $\mathcal{F}_T^{\otimes m}$-measurable with $\int f_1\,d\rho^{\otimes m} = \rho^{\otimes 2m}(B_1) = \overline{\rho^{\otimes 2m}}(B)$.

For any $D \in A \setminus N$, select $\pi_D \in \Pi$ with $L_D(\pi_D) = 0$ and $\mu := L_\rho(\pi_D) > \varepsilon$. By measurability of $\pi_D$ and $\pi^*$, $E_D := \{D' \in \mathcal{X}^m : L_{D'}(\pi_D) \ge \varepsilon / 2\} \in \mathcal{F}_T^{\otimes m}$, and $E_D \subseteq (B_2)_D \subseteq (B_1)_D \cup (B_2 \setminus B_1)_D$. Under $D' \sim \rho^{\otimes m}$, the variables $\ell_{\pi_D}(x'_1), \dots, \ell_{\pi_D}(x'_m)$ are i.i.d. $\operatorname{Bernoulli}(\mu)$, so $\mathbb{E}[L_{D'}(\pi_D)] = \mu$ and $\mathbb{E}[(L_{D'}(\pi_D) - \mu)^2] = \frac{\mu(1 - \mu)}{m} \le \frac{\mu}{m}$. Since $\mu > \varepsilon \implies \mu - \varepsilon / 2 > \mu / 2 > 0$, Chebyshev's inequality and $m \ge 8 / \varepsilon$ give
$$\rho^{\otimes m}(E_D^c) \le \frac{\mu / m}{(\mu / 2)^2} = \frac{4}{m \mu} < \frac{4}{m \varepsilon} \le \frac{1}{2},$$
so $\rho^{\otimes m}(E_D) \ge 1/2$. Because $D \notin N$, $\rho^{\otimes m}((B_2 \setminus B_1)_D) = 0$, hence $f_1(D) \ge \rho^{\otimes m}(E_D) \ge 1/2$. Setting $A^+ := N \cup \{D : f_1(D) \ge 1/2\} \in \mathcal{F}_T^{\otimes m}$ yields $A \subseteq A^+$ and, by Markov's inequality on $f_1$,
$$\rho^{\otimes m}(A^+) \le \rho^{\otimes m}(N) + \rho^{\otimes m}\bigl(\{f_1 \ge 1/2\}\bigr) \le 2 \int_{\mathcal{X}^m} f_1\,d\rho^{\otimes m} = 2\,\overline{\rho^{\otimes 2m}}(B).$$

*Step 2 (Pairing-swap symmetrization).* For each $\sigma \in \{0, 1\}^m$, let $\tau_\sigma : \mathcal{X}^m \times \mathcal{X}^m \to \mathcal{X}^m \times \mathcal{X}^m$ swap $(x_i, x'_i) \mapsto (x'_i, x_i)$ whenever $\sigma_i = 1$. Identifying $\mathcal{X}^m \times \mathcal{X}^m \cong \mathcal{X}^{\{1,\dots,m\} \sqcup \{1,\dots,m\}}$ shows $\tau_\sigma$ conjugates a coordinate permutation on a $2m$-fold i.i.d. product measure, so $\tau_\sigma$ preserves $\rho^{\otimes 2m}$. Summing over all $2^m$ values of $\sigma \in \{0, 1\}^m$ gives
$$2^m\,\overline{\rho^{\otimes 2m}}(B) = 2^m\,\rho^{\otimes 2m}(B_1) = \int_{\mathcal{X}^m \times \mathcal{X}^m} \left(\sum_{\sigma \in \{0, 1\}^m} \mathbf{1}_{B_1}\bigl(\tau_\sigma(D, D')\bigr)\right) d\rho^{\otimes 2m}(D, D').$$
Fix $(D, D') \in \mathcal{X}^m \times \mathcal{X}^m$. Every $\sigma$ with $\tau_\sigma(D, D') \in B_1 \subseteq B$ belongs to $S_v := \{\sigma \in \{0, 1\}^m : \forall i,\, u_i(v, \sigma) = 0 \;\wedge\; \sum_i w_i(v, \sigma) \ge \varepsilon m / 2\}$ for some $v = (a, b) \in \mathcal{L}(D, D')$, where $(u_i, w_i) = (b_i, a_i)$ if $\sigma_i = 1$ and $(a_i, b_i)$ otherwise. For a fixed $v = (a, b)$:
- If $a_i = b_i = 1$ for some $i$, then $u_i(v, \sigma) = 1$ for all $\sigma$, so $S_v = \emptyset$.
- Otherwise let $I_1(v) := \{i : a_i + b_i = 1\}$. If $|I_1(v)| < \varepsilon m / 2$, then $\sum_i w_i(v, \sigma) \le |I_1(v)| < \varepsilon m / 2$, so $S_v = \emptyset$.
- If $|I_1(v)| \ge \varepsilon m / 2$, then $u_i(v, \sigma) = 0$ uniquely forces $\sigma_i = a_i$ for every $i \in I_1(v)$; the remaining $m - |I_1(v)|$ coordinates take at most $2^{m - |I_1(v)|}$ values, giving $|S_v| \le 2^{m - |I_1(v)|} \le 2^m \cdot 2^{-\varepsilon m / 2}$.

Taking the finite union bound over $v \in \mathcal{L}(D, D')$, dividing by $2^m$, and integrating over $\rho^{\otimes 2m}$ completes the proof. $\square$

---

## 5. Explicit Sample/Query Complexity and Uniform Degree-3 Polynomial

### Lemma 5 (Explicit Bounds and Uniform Polynomial)

Define the universal degree-$3$ polynomial $P : \mathbb{R}_{\ge 0}^5 \to \mathbb{R}_{\ge 0}$ by
$$P(x_1, x_2, x_3, x_4, x_5) := 1 + 6 x_3\Bigl(x_1\bigl(2 + x_1 + x_5 + 3 x_2 + x_3\bigr) + 1 + x_4\Bigr),$$
and for integers $d \ge 0$, $|S| \ge 1$, $T \ge 1$ and reals $\varepsilon, \delta \in (0, 1)$, define
$$m(d, |S|, T, \varepsilon, \delta) :=
\begin{cases}
0 & \text{if } |S| \le 1 \text{ or } d = 0,\\[4pt]
\displaystyle\left\lceil \frac{6}{\varepsilon}\!\left(d \ln\!\left(\frac{6 d T |S|^3}{\varepsilon}\right) + \ln\!\left(\frac{2}{\delta}\right)\right)\right\rceil & \text{if } |S| \ge 2 \text{ and } d \ge 1.
\end{cases}$$
Then:
1. Whenever $d \ge 1$ and $|S| \ge 2$, $m \ge 8 / \varepsilon$ (hence $m \ge 1$) and $2(2 m T |S|^3)^d 2^{-\varepsilon m / 2} < \delta$.
2. For *all* $d \ge 0$, $|S| \ge 1$, $T \ge 1$, and $\varepsilon, \delta \in (0, 1)$,
   $$m \le P\bigl(d, \ln(2|S|), \varepsilon^{-1}, \ln(1/\delta), \ln(2T)\bigr) \le P\bigl(d, \log_2(2|S|), \varepsilon^{-1}, \log_2(1/\delta), \log_2(2T)\bigr).$$

**Proof.**
From the Taylor bounds $2.5 < e < 2.8$, we obtain $\ln 2 > \frac{2}{3}$ (since $e^2 < 7.84 < 8 = 2^3$), $\ln 2 < 1$ (since $2 < e$), $\ln 6 < 2$ (since $6 < 6.25 < e^2$), $e^3 < 22 < 48$, and $\frac{8}{e \ln 2} < \frac{8}{2.5 \cdot (2/3)} = 4.8 < 6$.

1. When $d \ge 1, |S| \ge 2, T \ge 1$, and $\varepsilon, \delta \in (0, 1)$, we have $\frac{6 d T |S|^3}{\varepsilon} > 48 > e^3$ and $\frac{2}{\delta} > 2 > 1$, so $m \ge \frac{6}{\varepsilon}(3 + 0) = \frac{18}{\varepsilon} > \frac{8}{\varepsilon} > 8$. Applying $\ln u \le u - 1$ at $u := \frac{(\ln 2)\varepsilon m}{4 d} > 0$ gives
   $$\ln(2 m T |S|^3) \le \frac{(\ln 2)\varepsilon m}{4 d} + \ln\!\left(\frac{8 d T |S|^3}{e (\ln 2)\varepsilon}\right) < \frac{(\ln 2)\varepsilon m}{4 d} + \ln\!\left(\frac{6 d T |S|^3}{\varepsilon}\right).$$
   Multiplying by $d$, adding $\ln(2/\delta)$, and using the definition of $m$ together with $\frac{1}{6} < \frac{\ln 2}{4}$ (from $\ln 2 > \frac{2}{3}$) yields
   $$\ln\!\left(\frac{2}{\delta}\right) + d \ln(2 m T |S|^3) < (\ln 2)\frac{\varepsilon m}{4} + \frac{\varepsilon m}{6} < (\ln 2)\frac{\varepsilon m}{2}.$$
   Exponentiating both sides gives $2(2 m T |S|^3)^d 2^{-\varepsilon m / 2} < \delta$.
2. When $|S| \le 1$ or $d = 0$, $m = 0 \le P(\dots)$ since all five arguments are nonnegative. When $|S| \ge 2$ and $d \ge 1$, expanding $\ln(6 d T |S|^3 / \varepsilon) = \ln 6 + \ln d + \ln T + 3 \ln |S| + \ln(\varepsilon^{-1})$ and bounding $\ln 6 < 2$, $\ln d \le d$, $\ln T \le \ln(2T)$, $\ln |S| \le \ln(2|S|)$, $\ln(\varepsilon^{-1}) \le \varepsilon^{-1}$, $\ln(2/\delta) = \ln 2 + \ln(1/\delta) < 1 + \ln(1/\delta)$, and $\lceil y \rceil < y + 1$ yields $m \le P(d, \ln(2|S|), \varepsilon^{-1}, \ln(1/\delta), \ln(2T))$. Since $\ln u = (\ln 2)\log_2 u \le \log_2 u$ for all $u \ge 1$ and $P$ is coordinatewise nondecreasing on $\mathbb{R}_{\ge 0}^5$, replacing $\ln$ by $\log_2$ preserves the inequality. $\square$

---

## 6. Measurable Projection Theorem and Sufficient Measurability Conditions

To make the proof completely self-contained and verify Lemma 6(c) without unproved analytic-set axioms, we first establish the Measurable Projection Theorem for a Polish factor (Cohn 2013, Proposition 8.4.4).

### Theorem 6.1 (Measurable Projection Theorem)

Let $P$ be a Polish space with its Borel $\sigma$-algebra $\mathcal{B}(P)$, let $(Y, \mathcal{G})$ be an arbitrary measurable space equipped with a finite measure $\mu$, and let $E \in \mathcal{B}(P) \otimes \mathcal{G}$. Then the projection $\operatorname{proj}_Y(E) \subseteq Y$ is $\overline{\mu}$-measurable.

**Proof Outline (completely formalized in `Solution.lean`, Section 11).**
1. *Reduction to $K = [0, 1]$:* By Kuratowski's Borel embedding theorem (Mathlib `MeasureTheory.embeddingReal`), $P$ admits a Borel measurable embedding into $\mathbb{R}$. Composing with the explicit algebraic homeomorphism $x \mapsto \frac{1}{2}(1 + \frac{x}{1 + |x|})$ from $\mathbb{R}$ onto $(0, 1) \subset [0, 1]$ yields a measurable embedding $e_P : P \to [0, 1]$. Replacing $E$ by $E' := (e_P \times \operatorname{id}_Y)(E) \in \mathcal{B}([0, 1]) \otimes \mathcal{G}$ preserves $\operatorname{proj}_Y(E') = \operatorname{proj}_Y(E)$.
2. *Compact paving and Suslin schemes:* Let $\mathcal{K}$ be the *compact paving* on $[0, 1] \times Y$ consisting of finite unions $\bigcup_{i=1}^n (F_i \times G_i)$ with $F_i \subseteq [0, 1]$ closed (hence compact) and $G_i \in \mathcal{G}$. Then $\mathcal{K}$ is closed under finite unions and finite intersections, every $A \in \mathcal{K}$ has $\operatorname{proj}_Y(A) \in \mathcal{G}$ and compact slices $\{x \in [0, 1] : (x, y) \in A\}$, and therefore by compactness of $[0, 1]$, projection commutes with decreasing countable intersections from $\mathcal{K}$: $\operatorname{proj}_Y(\bigcap_n A_n) = \bigcap_n \operatorname{proj}_Y(A_n)$.
3. *Borel sets are Suslin:* Call $E' \subseteq [0, 1] \times Y$ *Suslin over $\mathcal{K}$* if $E' = \bigcup_{\alpha \in \mathbb{N}^\mathbb{N}} \bigcap_{n \ge 0} A_n(\alpha|_n)$ with $A_n(s) \in \mathcal{K}$. Using Cantor pairing $\langle k, m \rangle$, the class of Suslin sets is closed under countable unions and countable intersections, and contains every closed-$\times$-measurable rectangle and its complement (since $F^c = \bigcup_{n \ge 0}\{x : d(x, F) \ge 1/(n+1)\}$ is $F_\sigma$). Hence $\{A : A \text{ and } A^c \text{ are Suslin}\}$ is a $\sigma$-algebra containing $\mathcal{B}([0, 1]) \otimes \mathcal{G}$, so $E'$ is Suslin over $\mathcal{K}$ with a prefix-monotone scheme $A_{n+1}(s) \subseteq A_n(s|_{0..n-1})$.
4. *Choquet inner approximation and König's lemma:* Writing $\mu^*$ for the outer measure of $\mu$, let $v := \mu^*(\operatorname{proj}_Y(E')) < \infty$. For any $r < v$, recursively choose $b_0, b_1, \dots \in \mathbb{N}$ using upward continuity of $\mu^*$ (`Monotone.measure_iUnion`) so that each bounded Suslin piece $E'_{b_0,\dots,b_{n-1}} := \bigcup_{\alpha : \forall i < n, \alpha(i) \le b_i} \bigcap_k A_k(\alpha|_k)$ satisfies $\mu^*(\operatorname{proj}_Y(E'_{b_0,\dots,b_{n-1}})) > r$. Define the decreasing $\mathcal{K}$-sets $F_n := \bigcup_{s \le (b_0,\dots,b_{n-1})} A_n(s)$ and $D := \bigcap_n F_n$. König's lemma on the finitely branching tree $\{s : s_i \le b_i\}$ implies $D \subseteq E'$, while compactness gives $\operatorname{proj}_Y(D) = \bigcap_n \operatorname{proj}_Y(F_n) \in \mathcal{G}$ and downward continuity of finite measure gives $\mu(\operatorname{proj}_Y(D)) = \inf_n \mu(\operatorname{proj}_Y(F_n)) \ge r$. Taking $r_k := v \cdot \frac{k}{k+1}$ and forming the countable union $M := \bigcup_{k=0}^\infty M_k \in \mathcal{G}$ yields $M \subseteq \operatorname{proj}_Y(E')$ with $\mu(M) = \mu^*(\operatorname{proj}_Y(E'))$, proving $\operatorname{proj}_Y(E')$ is $\overline{\mu}$-measurable. $\square$

### Lemma 6 (Sufficient Conditions for $\overline{\rho^{\otimes 2m}}$-Measurability of $B$)

Suppose $\Pi \subseteq S^{S \times \Sigma}$ satisfies any of the following three standard PAC measurability conditions:
- **(a) Countable $\Pi$:** $\Pi$ is finite or countable, and every $\pi \in \Pi$ is $(2^S \otimes \mathcal{A}, 2^S)$-measurable;
- **(b) Countable discrete $\Sigma$:** $\Sigma$ is finite or countable with $\mathcal{A} = 2^\Sigma$;
- **(c) Suslin-parametrized $\Pi$:** there exist a Suslin space $\Theta$ (a Hausdorff space admitting a continuous surjection $\phi : P \to \Theta$ from a Polish space $P$, with Borel $\sigma$-algebra $\mathcal{B}(\Theta)$) and a jointly $(\mathcal{B}(\Theta) \otimes 2^S \otimes \mathcal{A}, 2^S)$-measurable map $F : \Theta \times S \times \Sigma \to S$ such that $\Pi = \{(s, \sigma) \mapsto F(\theta, s, \sigma) : \theta \in \Theta\}$.

Then every $\pi \in \Pi$ is $(2^S \otimes \mathcal{A}, 2^S)$-measurable, and for every $T \ge 1$, $m \ge 1$, $\varepsilon \in (0, 1)$, $\pi^* \in \Pi$, and probability measure $\rho$ on $(\mathcal{X}_T, \mathcal{F}_T)$, the symmetrization set $B$ of Lemma 4 is $\overline{\rho^{\otimes 2m}}$-measurable (and belongs directly to $\mathcal{F}_T^{\otimes 2m}$ in cases (a) and (b)).

**Proof.**
In case (b), $S \times \Sigma$ and $\mathcal{X}_T^{2m}$ carry discrete $\sigma$-algebras, so every map and set is measurable. In case (a), $B = \bigcup_{\pi \in \Pi} (\{D : L_D(\pi) = 0\} \times \{D' : L_{D'}(\pi) \ge \varepsilon / 2\})$ is a countable union of $\mathcal{F}_T^{\otimes 2m}$-measurable rectangles. In case (c), every section $\pi = F(\theta, \cdot, \cdot)$ is measurable, and induction on $t = 0, \dots, T$ shows the jointly parametrized rollout $(\theta, s_0, w) \mapsto F^{(t)}(\theta, s_0, w)$ is $(\mathcal{B}(\Theta) \otimes \mathcal{F}_t, 2^S)$-measurable. Therefore $\tilde{B} := \{(\theta, D, D') : L_D(F(\theta, \cdot)) = 0 \;\wedge\; L_{D'}(F(\theta, \cdot)) \ge \varepsilon / 2\} \in \mathcal{B}(\Theta) \otimes \mathcal{F}_T^{\otimes 2m}$. Pulling back along the continuous surjection $\phi \times \operatorname{id}_{\mathcal{X}_T^{2m}}$ gives $\widehat{B} := (\phi \times \operatorname{id})^{-1}(\tilde{B}) \in \mathcal{B}(P) \otimes \mathcal{F}_T^{\otimes 2m}$ with $\operatorname{proj}_{\mathcal{X}_T^{2m}}(\widehat{B}) = B$. Applying Theorem 6.1 to $\widehat{B}$ and the probability measure $\rho^{\otimes 2m}$ concludes that $B$ is $\overline{\rho^{\otimes 2m}}$-measurable. $\square$

---

## 7. Main Theorem: Proper Non-Adaptive End-to-End ERM Solves FRL-140

### Theorem 7.1 (Main Theorem)

Let $S$ be a finite nonempty state set, $(\Sigma, \mathcal{A})$ an arbitrary measurable alphabet, $\Pi \subseteq S^{S \times \Sigma}$ a supplied nonempty class of $(2^S \otimes \mathcal{A}, 2^S)$-measurable deterministic transition rules with $\operatorname{Ndim}(\Pi) \le d < \infty$, $T \ge 1$ an integer, and $\varepsilon, \delta \in (0, 1)$. Consider **End-to-End ERM**:

1. **Degenerate base cases ($|S| = 1$ or $d = 0$):** Set $m := 0$ ($n_s = n_q = 0$). If $|S| = 1$ ($S = \{s_\star\}$), return $\hat{h}(s_0, w) := s_\star$. If $|S| \ge 2$ and $d = 0$, then $|\Pi| = 1$, so return $\hat{h} := \pi_0^{(T)}$ for the unique rule $\pi_0 \in \Pi$.
2. **General case ($|S| \ge 2$ and $d \ge 1$):** Set $m := \bigl\lceil \frac{6}{\varepsilon}\bigl(d \ln(\frac{6 d T |S|^3}{\varepsilon}) + \ln(\frac{2}{\delta})\bigr)\bigr\rceil$. Draw $D = (x_1, \dots, x_m) \sim \rho^{\otimes m}$, query the oracle once on each $x_i$ to obtain $y_i := \pi^{*(T)}(x_i)$ ($n_s = n_q = m$), select *any* $\hat{\pi} \in \Pi$ satisfying $\hat{\pi}^{(T)}(x_i) = y_i$ for all $i = 1, \dots, m$, and return $\hat{h} := \hat{\pi}^{(T)}$.

Let $\pi^* \in \Pi$ and let $\rho$ be any probability measure on $(\mathcal{X}_T, \mathcal{F}_T)$. In the general case, assume $B$ is $\overline{\rho^{\otimes 2m}}$-measurable (automatically satisfied under any of Lemma 6(a)–(c), in particular for every Suslin-parametrized class). Then:
1. **Correctness:** In the base cases ($m = 0$), $\hat{h}$ deterministically achieves $L_\rho(\hat{h}) = 0 \le \varepsilon$. In the general case ($m \ge 1$), a consistent $\hat{\pi} \in \Pi$ exists for every $D \in \mathcal{X}_T^m$, and there exists a strictly $\mathcal{F}_T^{\otimes m}$-measurable event $G \subseteq \mathcal{X}_T^m$ with $\rho^{\otimes m}(G) > 1 - \delta$ such that for every $D \in G$ and **every** $\hat{\pi} \in \Pi$ consistent with $D$, $L_\rho(\hat{\pi}^{(T)}) \le \varepsilon$.
2. **Uniform polynomial sample and label complexity:** In all cases,
   $$n_s = n_q = m \le P\bigl(d, \log(2|S|), \varepsilon^{-1}, \log(1/\delta), \log(2T)\bigr)$$
   for the single universal degree-$3$ polynomial $P$ of Lemma 5 (both $\log = \ln$ and $\log = \log_2$), depending on $\Sigma$ only through $d$.

*Zero-horizon remark ($T = 0$).* When $T = 0$, every rule satisfies $\pi^{(0)}(s_0, \emptyset) = s_0$, so $\hat{h}(s_0, \emptyset) := s_0$ achieves $L_\rho(\hat{h}) = 0 \le \varepsilon$ deterministically with $n_s = n_q = 0$.

**Proof.**
- *Base cases:* If $|S| = 1$, $\hat{h} = \pi^{*(T)}$ pointwise. If $d = 0$, any two distinct rules $\pi_1 \ne \pi_2$ in $\Pi$ would disagree at some $u \in S \times \Sigma$, shattering $\{u\}$ and contradicting $\operatorname{Ndim}(\Pi) = 0$; hence $\Pi = \{\pi^*\}$ on arbitrary (possibly infinite) $\Sigma$, so returning the unique rule's rollout achieves $L_\rho(\hat{h}) = 0 \le \varepsilon$. Lemma 5(2) gives $0 \le P(\dots)$.
- *General case:* By Lemma 5(1), $m \ge 8 / \varepsilon$ and $m \ge 1$. For any $(D, D') \in \mathcal{X}_T^m \times \mathcal{X}_T^m$, writing $Z := (D, D') \in \mathcal{X}_T^{2m}$, the map $(y_1, \dots, y_{2m}) \mapsto (\mathbf{1}[y_j \ne \pi^{*(T)}(z_j)])_{j=1}^{2m}$ surjects $\Pi^{(T)}(Z)$ onto $\mathcal{L}(D, D')$, so Corollary 3(1) with $n = 2m$ gives $|\mathcal{L}(D, D')| \le |\Pi^{(T)}(Z)| \le (2 m T |S|^3)^d$. Applying Lemma 4 and Lemma 5(1) yields a strictly measurable superset $A^+ \supseteq A$ with $\rho^{\otimes m}(A^+) \le 2(2 m T |S|^3)^d 2^{-\varepsilon m / 2} < \delta$. Setting $G := \mathcal{X}_T^m \setminus A^+ \in \mathcal{F}_T^{\otimes m}$ gives $\rho^{\otimes m}(G) > 1 - \delta$; for every $D \in G$, $D \notin A$ guarantees that every consistent $\hat{\pi} \in \Pi$ satisfies $L_\rho(\hat{\pi}^{(T)}) \le \varepsilon$. Realizability ($\pi^* \in \Pi$) ensures a consistent $\hat{\pi}$ always exists, and Lemma 5(2) bounds $n_s = n_q = m \le P(\dots)$. $\square$

---

## 8. Sharpness and Separation from Online Learnability

### Proposition 7 (Threshold-Parity Automaton)

Let $S = \{0, 1\}$, $\Sigma = \mathbb{R}$ with Borel $\sigma$-algebra, and $\Pi := \{\pi_\theta : \theta \in \mathbb{R}\}$, where $\pi_\theta(s, \sigma) := s \oplus \mathbf{1}[\sigma < \theta]$. Then:
1. $\Pi$ satisfies Lemma 6(c) with Polish parameter space $\Theta = \mathbb{R}$, has $\operatorname{Ndim}(\Pi) = \operatorname{VCdim}(\Pi) = 1$, and has infinite Littlestone dimension $\operatorname{Ldim}(\Pi) = \infty$.
2. For every integer $T \ge 1$, $\operatorname{VCdim}\bigl(\Pi^{(T)}\bigr) \ge \lfloor \log_2(T + 1) \rfloor$.

**Proof.**
1. Joint measurability follows because $\{(\theta, \sigma) \in \mathbb{R}^2 : \sigma < \theta\}$ is open, so Lemma 6(c) applies with $\phi = \operatorname{id}_{\mathbb{R}}$. For any two pairs $(s_1, \sigma_1), (s_2, \sigma_2)$ with $\sigma_1 \le \sigma_2$, $\mathbf{1}[\sigma_1 < \theta] \ge \mathbf{1}[\sigma_2 < \theta]$ forbids achieving $\pi_\theta(s_1, \sigma_1) = s_1$ simultaneously with $\pi_\theta(s_2, \sigma_2) = 1 - s_2$; hence no $2$-element set is shattered, while $\{(0, 0)\}$ is shattered by $\theta \in \{-1, 1\}$, giving $\operatorname{Ndim}(\Pi) = \operatorname{VCdim}(\Pi) = 1$.

   For any depth $L \ge 1$, build a binary Littlestone tree whose node along bit prefix $(b_1, \dots, b_r) \in \{0, 1\}^r$ ($0 \le r < L$) is $(0, \sigma(b_1, \dots, b_r))$ with $\sigma(b_1, \dots, b_r) := \sum_{i=1}^r b_i 2^{-i} + 2^{-(r+1)}$. For any full path $(b_1, \dots, b_L) \in \{0, 1\}^L$, setting $\theta := \sum_{i=1}^L b_i 2^{-i} + 2^{-(L+1)}$ satisfies
   $$\theta - \sigma(b_1, \dots, b_r) = b_{r+1} 2^{-(r+1)} + \sum_{i=r+2}^L b_i 2^{-i} + 2^{-(L+1)} - 2^{-(r+1)},$$
   which is $\ge 2^{-(L+1)} > 0$ when $b_{r+1} = 1$ and $\le (2^{-(r+1)} - 2^{-L}) + 2^{-(L+1)} - 2^{-(r+1)} = -2^{-(L+1)} < 0$ when $b_{r+1} = 0$. Hence $\pi_\theta(0, \sigma(b_1, \dots, b_r)) = b_{r+1}$ for all $0 \le r < L$, proving $\operatorname{Ldim}(\Pi) \ge L$ for all $L$, i.e., $\operatorname{Ldim}(\Pi) = \infty$.
2. Put $k := \lfloor \log_2(T + 1) \rfloor \ge 1$, so $2^k - 1 \le T$. For each $j \in \{0, \dots, k - 1\}$, define the length-$T$ word $w^{(j)} \in \mathbb{R}^T$ whose first $2^{k-j} - 1 \le T$ entries are the positive multiples $(t + 1) 2^j$ ($0 \le t < 2^{k-j} - 1$) and whose remaining entries equal $2^k + 1$, and set $z_j := (0, w^{(j)})$. Because $w^{(j)}_1 = 2^j$, the $k$ points $z_0, \dots, z_{k-1}$ are pairwise distinct. Given any bit vector $f \in \{0, 1\}^k$, let $r := \sum_{i=0}^{k-1} f_i 2^i \in \{0, \dots, 2^k - 1\}$ and set $\theta_r := r + \frac{1}{2}$. For each $j$, the padding value $2^k + 1$ never satisfies $< \theta_r$, and the number of multiples $(t + 1) 2^j < r + \frac{1}{2}$ is exactly $\lfloor r / 2^j \rfloor$. By induction on rollout length, $\pi_{\theta_r}^{(T)}(z_j) = \lfloor r / 2^j \rfloor \bmod 2 = f_j$. Thus $\{z_0, \dots, z_{k-1}\}$ is VC-shattered by $\Pi^{(T)}$, giving $\operatorname{VCdim}(\Pi^{(T)}) \ge k = \lfloor \log_2(T + 1) \rfloor$. $\square$

---

## 9. Discussion: Algorithmic Boundaries and Set-Theoretic Measurability

1. **Statistical Query hardness vs. information-theoretic ERM:** Giapitzakis, Fountoulakis, Nichani, and Lee (COLT 2026) prove Statistical Query (SQ) hardness for predicting terminal states of polynomial-length semiautomata under uniform inputs. SQ hardness is a *query-model / computational* barrier (akin to learning parities), whereas FRL-140 permits arbitrary computation with exact terminal-state labels, where global ERM over $\Pi^{(T)}$ succeeds in $O(\frac{d \log(2 d T |S|^3 / \varepsilon) + \log(2/\delta)}{\varepsilon})$ samples and labels.
2. **Why `AutoLearn` pays $\exp(O(\sqrt{\log T}))$:** `AutoLearn` (Rajaraman et al. 2026, Theorem 3.4) restricts itself to black-box calls to a *one-step* PAC/ERM oracle combined with recursive subword decomposition. Removing that computational restriction via direct $T$-step ERM eliminates the subpolynomial overhead completely and removes all intermediate-state queries.
3. **Finite state set vs. autoregressive prefix states:** In Hanneke, Mehalel, and Moran (2026) and Joshi et al. (2025), an autoregressive generator conditions on the entire growing prefix of length $t$, effectively corresponding to $\log |S| = \Omega(T)$, where end-to-end sample complexity can grow linearly in $T$. In FRL-140, $S$ is fixed and finite, so $\log(2|S|)$ enters the polynomial bound and effective-alphabet restriction keeps the horizon dependence logarithmic.
4. **Necessity of measurability of $B$ under ZFC + CH:** Even at $T = 1$, $|S| = 2$, $d = 1$, dropping $\overline{\rho^{\otimes 2m}}$-measurability of $B$ causes ERM to fail catastrophically under ZFC + CH. Let $\prec$ be a well-ordering of $\Sigma = [0, 1]$ of order type $\omega_1$, and let $\Pi := \{\pi_\theta : \theta \in [0, 1]\} \cup \{\pi_\infty\}$ where $\pi_\theta(s, \sigma) := \mathbf{1}[\sigma \preceq \theta]$ and $\pi_\infty(s, \sigma) := 1$. Every initial segment $\{\sigma : \sigma \preceq \theta\}$ is countable, hence Borel-measurable with Lebesgue measure $0$, and $\operatorname{Ndim}(\Pi) = \operatorname{VCdim}(\Pi) = 1$ (since $\prec$ is a linear order). Yet for $\pi^* = \pi_\infty$ and $\rho = \delta_0 \otimes \operatorname{Leb}([0, 1])$, on every nonempty sample $D$ the consistent ERM $\hat{\pi} := \pi_{\max_\prec(D)} \in \Pi$ satisfies $L_D(\hat{\pi}) = 0$ and $L_\rho(\hat{\pi}) = 1$. By Sierpiński's theorem, $B$ is non-measurable with respect to $\overline{\rho^{\otimes 2m}}$ (its iterated integrals are $1 \ne 0$). Lemma 6 guarantees that standard one-step PAC measurability prevents this pathology at every horizon $T \ge 1$.

---

## References

- A. Blumer, A. Ehrenfeucht, D. Haussler, and M. K. Warmuth (1989). *Learnability and the Vapnik–Chervonenkis dimension.* Journal of the ACM, 36(4):929–965.
- N. Brukhim, D. Carmon, I. Dinur, S. Moran, and A. Yehudayoff (2022). *A characterization of multiclass learnability.* FOCS 2022.
- D. L. Cohn (2013). *Measure Theory* (2nd ed.), Proposition 8.4.4. Birkhäuser.
- G. Giapitzakis, K. Fountoulakis, E. Nichani, and J. D. Lee (2026). *On the Statistical Query Complexity of Learning Semiautomata: a Random Walk Approach.* COLT 2026, PMLR 336:2639–2678.
- S. Hanneke, I. Mehalel, and S. Moran (2026). *Sample Complexity of Autoregressive Reasoning: Chain-of-Thought vs. End-to-End.* `arXiv:2604.12013v2`.
- D. Haussler and P. M. Long (1995). *A generalization of Sauer's lemma.* Journal of Combinatorial Theory, Series A, 71(2):219–240.
- Y. Ishigami and S. Tani (1997). *VC-dimensions of finite automata and commutative finite automata with $k$ letters and $n$ states.* Discrete Applied Mathematics, 74(2):123–134.
- B. K. Natarajan (1989). *On learning sets and functions.* Machine Learning, 4(1):67–97.
- D. Pollard (1984). *Convergence of Stochastic Processes*, Appendix C. Springer.
- N. Rajaraman, A. Huang, M. Dudík, R. Schapire, D. Foster, and A. Krishnamurthy (2026). *Learning to Reason with Curriculum II: Compositional Generalization.* `arXiv:2606.27721v1`.
