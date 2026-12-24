# Bloch-Sphere Holonomy and $H^{1/2}$ Cliff Blowup Disprove the Universal $O(T/m)$ Cyclic Forgetting Bound

**No.** There is no universal constant $C > 0$ such that every admissible cyclic linear continual-learning instance $(T, m, d, X_1, \dots, X_T, w_0)$ satisfies the forgetting bound $\frac{1}{T}\sum_{i=1}^{T}\|X_i w_{mT}\|_2^2 \le C\, T/m$ posed in [FRL-501 v1](statement.md) (originally Section 5 of Jeong, Kong, Needell, Swartworth, and Ward, NeurIPS 2023). For every integer $R \ge 13{,}000{,}000$, we construct an explicit admissible real instance with
$$
T = R^3 + 1, \qquad m = R^4, \qquad d = 32 R^7,
$$
real orthogonal projections $X_1, \dots, X_T \in \mathbb{R}^{d \times d}$ ($\|X_i\|_{\mathrm{op}} = 1$, $\ker(X_i) = \operatorname{im}(P_i)$), and a unit initial vector $w_0 \in \mathbb{R}^d$ such that the final iterate $w_{mT} = (P_T \cdots P_1)^m w_0$ incurs forgetting
$$
\frac{1}{T}\sum_{i=1}^{T}\|X_i w_{mT}\|_2^2 \;\ge\; \frac{1}{1{,}874{,}048}\,\frac{T}{m}\ln R \;=\; \Omega\!\left(\frac{T}{m}\ln\frac{m}{T}\right) \;=\; \Omega\!\left(\frac{T}{m}\ln T\right).
$$
In particular, $m = R^4 \ge R^3 + 1 = T \ge 3$, so the counterexample lies strictly inside the canonical multi-cycle regime $m \ge T \ge 3$.

[Solution.lean](Solution.lean) formally verifies every lemma and the full negated universal theorem (`disproof_universal` and `disproof_square`) in Lean 4.24.0 with Mathlib using only standard axioms; see the [scope review](review/scope.md). Section 8 reconciles this lower bound with Jeong et al.'s $O(T^2/m)$ forgetting upper bound, their $O(T/m)$ successive-difference bound, the elementary time-averaged $O(T/m)$ bound, $T=2$ and symmetric cycles, and Reich–Zalas's fixed-subspace $o(1/m)$ rate. The [literature audit](review/literature.md) documents our prior-work search through December 22, 2026.

---

## 1. Mechanism Overview

The disproof couples **non-normal holonomy transport** with **spatial truncation**:

1. **Realification (Section 2):** Any family of complex Hermitian orthogonal projections $P_1^{\mathbb{C}}, \dots, P_T^{\mathbb{C}}$ on $\mathbb{C}^D$ and unit vector $w_0^{\mathbb{C}} \in \mathbb{C}^D$ maps isometrically to real orthogonal projections $P_j$ on $\mathbb{R}^{2D}$ and admissible task matrices $X_j = I_{2D} - P_j$ with $\|X_j\|_{\mathrm{op}} \le 1$, $\ker(X_j) = \operatorname{im}(P_j)$, and identical forgetting.
2. **Bloch-sphere shift and exact $H^{1/2}$ residual (Section 3):** With $K = T - 1 \ge 2$ and $D = 2M$, we decompose $\mathbb{C}^{2M} = \bigoplus_{q=0}^{M-1} \mathbb{C}^2$ across discrete Fourier frequencies $p_q = q/M \in [0, 1)$. On block $q$, the first $K$ projections $P_1^{\mathbb{C}}, \dots, P_K^{\mathbb{C}}$ project onto rank-1 rays tracing a latitude circle on the Bloch sphere. Their cycle product $P_K^{\mathbb{C}} \cdots P_1^{\mathbb{C}}$ restricts on $\operatorname{im}(P_K^{\mathbb{C}}) \cong \mathbb{C}^M$ to a Fourier multiplier $S$ with symbol
   $$
   \lambda(p) = \left(1 - p + p e^{-i 2\pi / K}\right)^K = e^{-i 2\pi p}\,\mu(p)^K,
   $$
   which acts as a cyclic right shift $S_0$ up to $O(1/K)$ perturbation ($\|S - S_0\|_{\mathrm{op}} \le 5/K$). Meanwhile, the final task $P_T^{\mathbb{C}}$ truncates spatial coordinates to $[0, N)$, and on $\operatorname{im}(P_T^{\mathbb{C}})$ the forgetting functional equals the exact discrete $H^{1/2}$ quadratic form
   $$
   F(v) = \frac{2K}{T}\sum_{q=0}^{M-1} p_q(1 - p_q)|\hat{v}[q]|^2.
   $$
3. **Cliff blowup vs. negligible backward leakage (Sections 4–7):** Starting from a smooth unit-norm 3-fold box convolution wave packet $v_0$ of width $L_0 = 152 R$ placed so that $m = R K$ right shifts align its flat top with the cutoff $N$, the unchopped-then-chopped proxy $v_{\mathrm{proxy}} = \Pi_{[0, N)} S^m v_0$ exhibits a jump discontinuity of height $\ge \frac{1}{4\sqrt{L_0}}$ across $N$. An elementary finite Parseval estimate gives $F(v_{\mathrm{proxy}}) \ge \frac{\ln R}{234{,}000\, R}$. Because $S$ shifts right up to $O(1/K)$, telescoping and Parseval's first-difference identity bound the true-vs-proxy discrepancy by $\|v_{\mathrm{proxy}} - v_{\mathrm{true}}\|_2 \le \frac{13{,}000 \ln R}{R^2}$ when $K = R^3$, $m = R^4$, and $M = 8 R^7$. For $R \ge 13{,}000{,}000$, this error is less than half the signal amplitude $\sqrt{F(v_{\mathrm{proxy}})}$, completing the disproof.

Every estimate below is completely elementary and tracks explicit constants.

---

## 2. Complex-to-Real Realization

**Lemma 1 (Complex-to-real realization).** *Let $D \ge 1$ be an integer, let $P_1^{\mathbb{C}}, \dots, P_T^{\mathbb{C}} \in \mathbb{C}^{D \times D}$ be Hermitian orthogonal projections ($(P_j^{\mathbb{C}})^* = P_j^{\mathbb{C}} = (P_j^{\mathbb{C}})^2$), and let $w_0^{\mathbb{C}} \in \mathbb{C}^D$ satisfy $\|w_0^{\mathbb{C}}\|_2 = 1$. Define the real-linear map $\iota : \mathbb{C}^D \to \mathbb{R}^{2D}$ by*
$$
\iota(z)_i := \begin{cases} \operatorname{Re}(z_i) & \text{if } 0 \le i < D, \\ \operatorname{Im}(z_{i-D}) & \text{if } D \le i < 2D. \end{cases}
$$
*Set $d := 2D$, $P_j := \iota \circ P_j^{\mathbb{C}} \circ \iota^{-1} \in \mathbb{R}^{d \times d}$, $X_j := I_d - P_j \in \mathbb{R}^{d \times d}$, and $w_0 := \iota(w_0^{\mathbb{C}}) \in \mathbb{R}^d$. Then:*
1. *Each $P_j$ is a real orthogonal projection ($P_j^\top = P_j = P_j^2$).*
2. *Each $X_j$ is a real $d \times d$ matrix (positive row count $d \ge 1$) with $\|X_j\|_{\mathrm{op}} \le 1$, and $P_j$ is the orthogonal projection onto $\ker(X_j)$.*
3. *$\|w_0\|_2 = 1$, $w_{mT} := (P_T \cdots P_1)^m w_0 = \iota\bigl((P_T^{\mathbb{C}} \cdots P_1^{\mathbb{C}})^m w_0^{\mathbb{C}}\bigr)$, and*
$$
\frac{1}{T}\sum_{j=1}^{T}\|X_j w_{mT}\|_2^2 = \frac{1}{T}\sum_{j=1}^{T}\|(I_D - P_j^{\mathbb{C}})(P_T^{\mathbb{C}} \cdots P_1^{\mathbb{C}})^m w_0^{\mathbb{C}}\|_2^2.
$$

*Proof.* For all $u, v \in \mathbb{C}^D$, direct expansion gives $\langle \iota u, \iota v \rangle_{\mathbb{R}^{2D}} = \operatorname{Re}\langle u, v \rangle_{\mathbb{C}^D}$, so $\|\iota u\|_2 = \|u\|_2$. Since each $P_j^{\mathbb{C}}$ is $\mathbb{C}$-linear, $P_j$ is $\mathbb{R}$-linear, idempotent ($P_j^2 = \iota (P_j^{\mathbb{C}})^2 \iota^{-1} = P_j$), and symmetric:
$$
\langle P_j \iota u, \iota v\rangle_{\mathbb{R}^{2D}} = \operatorname{Re}\langle P_j^{\mathbb{C}} u, v\rangle_{\mathbb{C}^D} = \operatorname{Re}\langle u, P_j^{\mathbb{C}} v\rangle_{\mathbb{C}^D} = \langle \iota u, P_j \iota v\rangle_{\mathbb{R}^{2D}}.
$$
Thus $X_j = I_d - P_j$ is also a real orthogonal projection. For every $x \in \mathbb{R}^d$, $\langle X_j x, P_j x\rangle = 0$ and $x = X_j x + P_j x$, so $\|x\|_2^2 = \|X_j x\|_2^2 + \|P_j x\|_2^2 \ge \|X_j x\|_2^2$, giving $\|X_j\|_{\mathrm{op}} \le 1$. Moreover, $X_j y = 0 \iff P_j y = y$, so $\ker(X_j) = \operatorname{im}(P_j)$ and the orthogonal projection onto $\ker(X_j)$ is $P_j$. Property 3 follows from $\iota \circ P_j^{\mathbb{C}} = P_j \circ \iota$ and norm preservation of $\iota$. $\square$

*Remark (Full row rank).* Replacing each $X_j = I_d - P_j$ by a matrix $\widetilde{X}_j \in \mathbb{R}^{r_j \times d}$ whose $r_j = \operatorname{rank}_{\mathbb{R}}(I_d - P_j) \ge 2M \ge 1$ rows form an orthonormal basis of $\operatorname{im}(P_j)^\perp$ yields full-row-rank matrices with $\ker(\widetilde{X}_j) = \ker(X_j)$, $\|\widetilde{X}_j\|_{\mathrm{op}} = 1$, and $\|\widetilde{X}_j w\|_2 = \|X_j w\|_2$ for all $w \in \mathbb{R}^d$. The frozen statement requires only positive row counts and $\|X_j\|_{\mathrm{op}} \le 1$, so $X_j = I_d - P_j$ is already literally admissible.

---

## 3. The Bloch-Sphere Cyclic Projection Family

Fix integers $K \ge 2$, $M \ge 4$, and $N \in \{1, \dots, M - 1\}$. Set $T := K + 1$ and $D := 2M$ (so $d = 4M$). Identify $\mathbb{C}^{2M} = \bigoplus_{q=0}^{M-1} \mathbb{C}^2$ (indexing upper components $0 \le i < M$ and lower components $M \le i < 2M$). For each $q \in \{0, \dots, M - 1\}$, set $p_q := q/M \in [0, 1)$, and for each $j \in \{1, \dots, K\}$, define the unit vector in $\mathbb{C}^2$
$$
v_j(p_q) := \begin{pmatrix} \sqrt{1 - p_q} \\ \sqrt{p_q}\, e^{i 2\pi j / K} \end{pmatrix}, \qquad \|v_j(p_q)\|_2^2 = 1.
$$
Note that $v_K(p_q) = (\sqrt{1 - p_q}, \sqrt{p_q})^\top$. Define the $K$ Hermitian orthogonal projections on $\mathbb{C}^{2M}$ by
$$
P_j^{\mathbb{C}} := \bigoplus_{q=0}^{M-1} v_j(p_q) v_j(p_q)^*, \qquad j = 1, \dots, K.
$$

For $v \in \mathbb{C}^M$, define its unitary discrete Fourier transform $\hat{v} \in \mathbb{C}^M$ by
$$
\hat{v}[q] := \frac{1}{\sqrt{M}}\sum_{x=0}^{M-1} v[x]\, e^{-i 2\pi q x / M}, \qquad q \in \{0, \dots, M - 1\},
$$
with inverse $v[x] = \frac{1}{\sqrt{M}}\sum_{q=0}^{M-1} \hat{v}[q]\, e^{i 2\pi q x / M}$ and $\|\hat{v}\|_2 = \|v\|_2$. Define the $\mathbb{C}$-linear isometry $\mathcal{F} : \mathbb{C}^M \to \mathbb{C}^{2M}$ placing $\hat{v}[q]\, v_K(p_q)$ in block $q$:
$$
(\mathcal{F} v)_q := \hat{v}[q]\, v_K(p_q), \qquad q = 0, \dots, M - 1.
$$
Then $\|\mathcal{F} v\|_2^2 = \sum_{q=0}^{M-1} |\hat{v}[q]|^2 = \|v\|_2^2$ and $\operatorname{im}(\mathcal{F}) = \operatorname{im}(P_K^{\mathbb{C}})$. Let $\Pi_{[0, N)} : \mathbb{C}^M \to \mathbb{C}^M$ be the spatial truncation
$$
(\Pi_{[0, N)} v)[x] := \begin{cases} v[x] & \text{if } 0 \le x < N, \\ 0 & \text{if } N \le x < M, \end{cases}
$$
and define $P_T^{\mathbb{C}}$ to be the orthogonal projection on $\mathbb{C}^{2M}$ onto the $N$-dimensional subspace $\mathcal{F}(\operatorname{im}(\Pi_{[0, N)})) \subseteq \operatorname{im}(\mathcal{F})$.

Let $S : \mathbb{C}^M \to \mathbb{C}^M$ be the Fourier multiplier $\widehat{S v}[q] := \lambda(p_q)\,\hat{v}[q]$, where
$$
\lambda(p) := \left(1 - p + p\, e^{-i 2\pi / K}\right)^K, \qquad p \in [0, 1].
$$

**Lemma 2 (Exact cycle product and $H^{1/2}$ forgetting formula).**
1. *For every $v \in \mathbb{C}^M$, $P_K^{\mathbb{C}} \cdots P_1^{\mathbb{C}}(\mathcal{F} v) = \mathcal{F}(S v)$ and $P_T^{\mathbb{C}}(\mathcal{F} v) = \mathcal{F}(\Pi_{[0, N)} v)$. Hence, for every $m \ge 1$ and $v_0 \in \mathbb{C}^M$,*
   $$
   (P_T^{\mathbb{C}} P_K^{\mathbb{C}} \cdots P_1^{\mathbb{C}})^m(\mathcal{F} v_0) = \mathcal{F}\!\left((\Pi_{[0, N)} S)^m v_0\right).
   $$
2. *For every $v \in \operatorname{im}(\Pi_{[0, N)})$,*
   $$
   F(v) := \frac{1}{T}\sum_{j=1}^{T}\|(I_{2M} - P_j^{\mathbb{C}})\mathcal{F} v\|_2^2 = \frac{2K}{T}\sum_{q=0}^{M-1} p_q(1 - p_q)|\hat{v}[q]|^2.
   $$
3. *Write $h(v) := \frac{2K}{T}\sum_{q=0}^{M-1} p_q(1 - p_q)|\hat{v}[q]|^2$ on all of $\mathbb{C}^M$. Then $\sqrt{h(\cdot)}$ is a seminorm on $\mathbb{C}^M$ satisfying $\sqrt{h(u)} \le \|u\|_2$ for all $u \in \mathbb{C}^M$, and $h(v) = F(v)$ for all $v \in \operatorname{im}(\Pi_{[0, N)})$.*

*Proof.*
(1) Set $v_0(p) := v_K(p) = (\sqrt{1-p}, \sqrt{p})^\top$. For each $q \in \{0, \dots, M-1\}$ and $j \in \{1, \dots, K\}$,
$$
v_j(p_q)^* v_{j-1}(p_q) = (1 - p_q) + p_q e^{-i 2\pi j / K} e^{i 2\pi (j-1)/K} = 1 - p_q + p_q e^{-i 2\pi / K}.
$$
Applying $P_j^{(q)} = v_j(p_q) v_j(p_q)^*$ in order $j = 1, \dots, K$ to $v_0(p_q)$ gives
$$
(P_K^{(q)} \cdots P_1^{(q)}) v_K(p_q) = \left(\prod_{j=1}^{K} v_j(p_q)^* v_{j-1}(p_q)\right) v_K(p_q) = \lambda(p_q)\, v_K(p_q),
$$
so $P_K^{\mathbb{C}} \cdots P_1^{\mathbb{C}}(\mathcal{F} v) = \mathcal{F}(S v)$. Because $\mathcal{F}$ is a linear isometry, $\mathcal{F}(\Pi_{[0, N)} v) \in \operatorname{im}(P_T^{\mathbb{C}})$ and $\langle \mathcal{F}(v - \Pi_{[0, N)} v), \mathcal{F} u\rangle = \langle v - \Pi_{[0, N)} v, u\rangle = 0$ for all $u \in \operatorname{im}(\Pi_{[0, N)})$, so $P_T^{\mathbb{C}}(\mathcal{F} v) = \mathcal{F}(\Pi_{[0, N)} v)$. Induction on $m$ proves the $m$-cycle identity.

(2) For $v \in \operatorname{im}(\Pi_{[0, N)})$, $\mathcal{F} v \in \operatorname{im}(P_T^{\mathbb{C}})$, so the $j = T$ residual vanishes. For $1 \le j \le K$ and $0 \le q < M$,
$$
|v_j(p_q)^* v_K(p_q)|^2 = \left|(1 - p_q) + p_q e^{-i 2\pi j/K}\right|^2 = 1 - 2 p_q(1 - p_q)\!\left(1 - \cos\frac{2\pi j}{K}\right),
$$
so $\|(I_2 - P_j^{(q)}) v_K(p_q)\|_2^2 = 1 - |v_j(p_q)^* v_K(p_q)|^2 = 2 p_q(1 - p_q)(1 - \cos(2\pi j/K))$. Since $K \ge 2$, $e^{i 2\pi / K} \ne 1$, whence $\sum_{j=1}^K e^{i 2\pi j / K} = 0$ and $\sum_{j=1}^K \cos(2\pi j/K) = 0$. Summing over $j = 1, \dots, K$ and $q = 0, \dots, M - 1$ gives
$$
F(v) = \frac{1}{T}\sum_{q=0}^{M-1} |\hat{v}[q]|^2 \cdot 2K p_q(1 - p_q) = \frac{2K}{T}\sum_{q=0}^{M-1} p_q(1 - p_q)|\hat{v}[q]|^2.
$$

(3) Since $\sqrt{h(u)}$ is the $\ell^2$ norm of the vector $q \mapsto \sqrt{\frac{2K}{T} p_q(1 - p_q)}\,\hat{u}[q]$, it satisfies the triangle inequality. Moreover, $p_q(1 - p_q) \le 1/4$ and $K/T < 1$, so $h(u) \le \frac{K}{2T}\|\hat{u}\|_2^2 \le \|u\|_2^2$. $\square$

---

## 4. Elementary Discrete $H^{1/2}$ Parseval Lower Bound

**Lemma 3 (Discrete $H^{1/2}$ lower bound).**
1. *For every $p \in [0, 1]$ and every integer $H \ge 1$,*
   $$
   \sum_{h=1}^{H} \frac{\sin^2(\pi p h)}{h^2} \le 24\, p(1 - p).
   $$
2. *For every $u \in \operatorname{im}(\Pi_{[0, N)})$ and every integer $H \ge 1$ with $H \le N$ and $N + H \le M$,*
   $$
   h(u) \;\ge\; \frac{K}{48 T}\sum_{h=1}^{H} \frac{1}{h^2}\sum_{x=N-h}^{N-1} |u[x]|^2.
   $$

*Proof.*
(1) Both sides vanish at $p \in \{0, 1\}$, and both are invariant under $p \mapsto 1 - p$ since $\sin^2(\pi(1-p)h) = \sin^2(\pi p h)$. Assume $p \in (0, 1/2]$, so $p \le 2p(1 - p)$. Let $N_p := \lfloor 1/p \rfloor \ge 2$. For $1 \le h \le N_p$, $|\sin t| \le |t|$ yields
$$
\sum_{h=1}^{\min(H, N_p)} \frac{\sin^2(\pi p h)}{h^2} \le \sum_{h=1}^{N_p} \pi^2 p^2 = \pi^2 p^2 N_p \le \pi^2 p.
$$
For $N_p + 1 \le h \le H$, $\sin^2(\pi p h) \le 1$ and $\frac{1}{h^2} \le \frac{1}{h(h-1)} = \frac{1}{h-1} - \frac{1}{h}$ telescope to
$$
\sum_{h = N_p + 1}^{H} \frac{\sin^2(\pi p h)}{h^2} \le \frac{1}{N_p} - \frac{1}{H} < \frac{1}{N_p}.
$$
Since $N_p \ge 2$ implies $2(N_p + 1) \le 3 N_p$ and $N_p + 1 > 1/p$, we have $\frac{1}{N_p} \le \frac{3}{2(N_p + 1)} < \frac{3}{2} p$. Using $\pi < 3.15$ (so $2\pi^2 + 3 < 22.85 < 24$),
$$
\sum_{h=1}^{H}\frac{\sin^2(\pi p h)}{h^2} \le \left(\pi^2 + \frac{3}{2}\right) p \le (2\pi^2 + 3)\, p(1 - p) \le 24\, p(1 - p).
$$

(2) For any $u \in \mathbb{C}^M$ and $h \ge 1$, the unitary DFT of $x \mapsto u[(x + h) \bmod M] - u[x]$ at frequency $q$ is $(e^{i 2\pi p_q h} - 1)\hat{u}[q]$, whose squared modulus is $4\sin^2(\pi p_q h)|\hat{u}[q]|^2$. By Parseval's identity and part (1),
$$
\sum_{h=1}^{H}\frac{1}{h^2}\sum_{x=0}^{M-1} |u[(x + h)\bmod M] - u[x]|^2
= 4\sum_{q=0}^{M-1}\!\left(\sum_{h=1}^{H}\frac{\sin^2(\pi p_q h)}{h^2}\right)\!|\hat{u}[q]|^2
\le 96\sum_{q=0}^{M-1} p_q(1 - p_q)|\hat{u}[q]|^2
= 48\,\frac{T}{K}\,h(u).
$$
When $1 \le h \le H$ and $N - h \le x \le N - 1$, we have $0 \le N - H \le x < N$ and $N \le x + h \le N + H - 1 < M$, so $u[(x + h)\bmod M] = u[x + h] = 0$ because $u \in \operatorname{im}(\Pi_{[0, N)})$. Dropping all other non-negative summands gives (2). $\square$

---

## 5. Elementary Estimates on the Bloch Multiplier

Let $S_0 : \mathbb{C}^M \to \mathbb{C}^M$ be the cyclic right shift $(S_0 v)[x] := v[(x - 1) \bmod M]$, whose Fourier multiplier is $e^{-i 2\pi p_q}$. Set $\phi := 2\pi/K$ and define
$$
\mu(p) := e^{i p \phi}\!\left(1 - p + p e^{-i\phi}\right) = (1 - p)e^{i p \phi} + p e^{-i(1 - p)\phi}, \qquad p \in [0, 1].
$$
Then $\lambda(p) = e^{-i 2\pi p}\,\mu(p)^K$.

**Lemma 4 (Multiplier perturbation and Lipschitz bounds).** *For every $K \ge 1$ and $p \in [0, 1]$:*
1. *$\mu(0) = \mu(1) = 1$ and $|\mu(p)| \le 1$.*
2. *$|1 - \mu(p)| \le \frac{2\pi^2}{K^2} p(1 - p)$.*
3. *For every integer $n \ge 1$, $|1 - \mu(p)^n| \le \frac{2\pi^2 n}{K^2} p(1 - p)$. In particular,*
   $$
   \|S - S_0\|_{\mathrm{op}} \le \frac{\pi^2}{2K} < \frac{5}{K}, \qquad
   \bigl|\lambda(p)^m - e^{-i 2\pi m p}\bigr| \le 2\pi^2 \frac{m}{K} p(1 - p).
   $$
4. *$|\mu'(p)| \le \frac{6\pi^2}{K^2}$ on $[0, 1]$, and hence for every $0 \le k \le m$ and $p_1, p_2 \in [0, 1]$,*
   $$
   \bigl|\mu(p_2)^{kK} - \mu(p_1)^{kK}\bigr| \le 6\pi^2 \frac{m}{K}|p_2 - p_1|.
   $$

*Proof.*
(1) $\mu(0) = \mu(1) = 1$ by inspection, and $|\mu(p)| \le (1 - p) + p = 1$ by the triangle inequality.

(2) For all $t \in \mathbb{R}$, $|e^{it} - 1 - it| \le t^2/2$ (since $|e^{it} - 1 - it|^2 = (\cos t - 1)^2 + (\sin t - t)^2$ and the derivative of $\frac{t^4}{4} - t^2 + 2t\sin t + 2\cos t - 2$ is $t(t^2 - 4\sin^2(t/2)) \ge 0$ for $t \ge 0$). Since $(1 - p)(i p \phi) + p(-i(1 - p)\phi) = 0$,
$$
|1 - \mu(p)| = \bigl|(1 - p)(1 + i p\phi - e^{i p\phi}) + p(1 - i(1 - p)\phi - e^{-i(1 - p)\phi})\bigr|
\le (1 - p)\frac{p^2\phi^2}{2} + p\frac{(1 - p)^2\phi^2}{2} = \frac{2\pi^2}{K^2} p(1 - p).
$$

(3) Since $|\mu(p)| \le 1$, $|1 - \mu(p)^n| = |1 - \mu(p)|\bigl|\sum_{r=0}^{n-1}\mu(p)^r\bigr| \le n|1 - \mu(p)| \le \frac{2\pi^2 n}{K^2} p(1 - p)$. Because the unitary DFT diagonalizes $S$ and $S_0$, $\|S - S_0\|_{\mathrm{op}} = \max_q |1 - \mu(p_q)^K| \le \frac{2\pi^2}{K}\cdot \frac{1}{4} = \frac{\pi^2}{2K} < \frac{5}{K}$ (using $\pi < 3.15$). Taking $n = mK$ gives the second estimate.

(4) Differentiating $\mu(p) = e^{i p \phi}(1 + p(e^{-i\phi} - 1))$ yields
$$
\mu'(p) = e^{i p\phi}\!\left((e^{-i\phi} - 1 + i\phi) + i\phi p(e^{-i\phi} - 1)\right).
$$
Since $|e^{-i\phi} - 1 + i\phi| \le \phi^2/2$ and $|e^{-i\phi} - 1| \le \phi$, we obtain $|\mu'(p)| \le \frac{3}{2}\phi^2 = \frac{6\pi^2}{K^2}$. Thus $g(p) := \mu(p)^{kK}$ satisfies $|g'(p)| = kK|\mu(p)|^{kK - 1}|\mu'(p)| \le 6\pi^2 \frac{k}{K} \le 6\pi^2 \frac{m}{K}$ on $[0, 1]$, and the mean-value inequality gives (4). $\square$

---

## 6. Smooth Wave Packet and Proxy Lower Bound

For integers $L_0 \ge 2$ and $M \ge 8 L_0$, let $b[x] := \mathbf{1}_{0 \le x < L_0}$ on $\mathbb{Z}/M\mathbb{Z}$ and define the 3-fold convolution $a := b * b * b$:
$$
a[x] := \#\bigl\{(x_1, x_2, x_3) \in \{0, \dots, L_0 - 1\}^3 : x_1 + x_2 + x_3 = x\bigr\}.
$$
For an offset $x_0$ with $x_0 + 3 L_0 \le M$, define the unit vector $v_0 \in \mathbb{C}^M$ by $v_0[x] := a[(x - x_0)\bmod M] / \|a\|_2$.

**Lemma 5 (Wave packet properties and proxy cliff blowup).** *Assume $R, K \ge 1$ are integers, $m = R K$, $L_0 = 152 R$, $M \ge 8 L_0$, and $x_0 + m + 3 L_0 \le M$. Put $x_c := x_0 + 2 L_0 - 1$ and $N := x_c + m = x_0 + m + 2 L_0 - 1$. Then:*
1. *$\operatorname{supp}(v_0) \subseteq [x_0, x_0 + 3 L_0 - 3]$, $\|v_0\|_2 = 1$, and $\frac{1}{4} L_0^5 \le \|a\|_2^2 \le L_0^5$.*
2. *For every $x \in [x_0 + L_0 - 1, x_0 + 2 L_0 - 2]$, $v_0[x] \ge \frac{1}{2\sqrt{L_0}}$ (real and non-negative).*
3. *For every $q \in \{1, \dots, M - 1\}$, writing $\tilde{p}_q := \min(p_q, 1 - p_q)$,*
   $$
   |\hat{v}_0[q]| \le \frac{2}{L_0^{5/2}\sqrt{M}}\min\!\left(L_0^3,\;\frac{1}{8\tilde{p}_q^3}\right).
   $$
4. *$\|S^m v_0 - S_0^m v_0\|_\infty \le \frac{15\pi^2}{4}\frac{R}{L_0^{3/2}} < \frac{38 R}{L_0^{3/2}} = \frac{1}{4\sqrt{L_0}}$.*
5. *For $v_{\mathrm{proxy}} := \Pi_{[0, N)} S^m v_0$,*
   $$
   h(v_{\mathrm{proxy}}) \;\ge\; \frac{\ln R}{234{,}000\, R}, \qquad
   \sqrt{h(v_{\mathrm{proxy}})} \;\ge\; \frac{1}{484}\sqrt{\frac{\ln R}{R}}.
   $$

*Proof.*
(1)–(2) Clearly $\operatorname{supp}(a) = [0, 3L_0 - 3]$, $0 \le a[x] \le L_0^2$, and $\sum_x a[x] = L_0^3$, so $\|a\|_2^2 \le L_0^5$. For $0 \le t < L_0$ and $x = L_0 - 1 + t$, counting valid pairs $(x_1, x_2) \in \{0, \dots, L_0 - 1\}^2$ with $t \le x_1 + x_2 \le L_0 - 1 + t$ gives
$$
a[L_0 - 1 + t] = L_0^2 - \frac{t(t + 1)}{2} - \frac{(L_0 - 1 - t)(L_0 - t)}{2} = \frac{L_0(L_0 + 1)}{2} + t(L_0 - 1 - t) \ge \frac{L_0^2}{2}.
$$
Summing $a[x]^2 \ge L_0^4 / 4$ over the $L_0$ middle indices gives $\|a\|_2^2 \ge \frac{1}{4} L_0^5$, and on $[x_0 + L_0 - 1, x_0 + 2L_0 - 2]$, $v_0[x] = a[x - x_0]/\|a\|_2 \ge \frac{L_0^2/2}{L_0^{5/2}} = \frac{1}{2\sqrt{L_0}}$.

(3) Shifting by $x_0$ multiplies the DFT by a unit-modulus phase, so
$$
|\hat{v}_0[q]| = \frac{|\hat{a}[q]|}{\|a\|_2} = \frac{1}{\|a\|_2\sqrt{M}}\left|\sum_{x=0}^{L_0-1} e^{-i 2\pi p_q x}\right|^3.
$$
We have $\|a\|_2 \ge \frac{1}{2} L_0^{5/2}$, $\bigl|\sum_{x=0}^{L_0-1} e^{-i 2\pi p_q x}\bigr| \le L_0$, and by the geometric series formula and $\sin(\pi p) \ge 2\min(p, 1 - p)$ on $[0, 1]$,
$$
\left|\sum_{x=0}^{L_0-1} e^{-i 2\pi p_q x}\right| = \frac{\bigl|e^{-i 2\pi p_q L_0} - 1\bigr|}{\bigl|e^{-i 2\pi p_q} - 1\bigr|} \le \frac{2}{2\sin(\pi p_q)} \le \frac{1}{2\tilde{p}_q}.
$$
Cubing the minimum of the two bounds proves (3).

(4) By Fourier inversion, Lemma 4(3) (with $p_q(1 - p_q) \le \tilde{p}_q$ and vanishing $q = 0$ term), part (3), and symmetry $\tilde{p}_{M - q} = \tilde{p}_q$,
$$
\|S^m v_0 - S_0^m v_0\|_\infty
\le \frac{2}{\sqrt{M}}\sum_{q=1}^{\lfloor M/2 \rfloor} \left(2\pi^2 R\frac{q}{M}\right)\cdot \frac{2}{L_0^{5/2}\sqrt{M}}\min\!\left(L_0^3,\;\frac{M^3}{8 q^3}\right).
$$
Set $Q := \lfloor M / (2 L_0) \rfloor \ge 4$ (as $M \ge 8 L_0$), so $Q + 1 \le \frac{5}{4} Q$:
- For $1 \le q \le Q$ (using $L_0^3$):
  $$
  \frac{8\pi^2 R L_0^{1/2}}{M^2}\sum_{q=1}^{Q} q = \frac{4\pi^2 R L_0^{1/2}}{M^2} Q(Q+1) \le \frac{5\pi^2 R L_0^{1/2}}{M^2} Q^2 \le \frac{5\pi^2}{4}\frac{R}{L_0^{3/2}}.
  $$
- For $Q + 1 \le q \le \lfloor M/2 \rfloor$ (using $M^3/(8q^3)$, $\sum_{q=Q+1}^{\lfloor M/2 \rfloor} q^{-2} \le 1/Q$, and $\frac{1}{Q} \le \frac{5 L_0}{2 M}$):
  $$
  \frac{\pi^2 R M}{L_0^{5/2}}\sum_{q=Q+1}^{\lfloor M/2 \rfloor} \frac{1}{q^2} \le \frac{\pi^2 R M}{L_0^{5/2}}\cdot \frac{5 L_0}{2 M} = \frac{5\pi^2}{2}\frac{R}{L_0^{3/2}}.
  $$
Adding both parts gives $\|S^m v_0 - S_0^m v_0\|_\infty \le \frac{15\pi^2}{4}\frac{R}{L_0^{3/2}} < \frac{38 R}{L_0^{3/2}} = \frac{1}{4\sqrt{L_0}}$ (since $\pi < 3.15 \implies 15\pi^2/4 < 37.21 < 38$ and $L_0 = 152 R$).

(5) Take $H := L_0$, so $H \le N$ and $N + H = x_0 + m + 3 L_0 - 1 < M$. For every $x \in [N - L_0, N - 1] = [x_0 + m + L_0 - 1, x_0 + m + 2 L_0 - 2]$, $(S_0^m v_0)[x] = v_0[x - m] \ge \frac{1}{2\sqrt{L_0}}$ by (2), and hence by (4),
$$
|v_{\mathrm{proxy}}[x]| = |(S^m v_0)[x]| \ge \frac{1}{2\sqrt{L_0}} - \frac{1}{4\sqrt{L_0}} = \frac{1}{4\sqrt{L_0}}.
$$
Applying Lemma 3(2) with $K/T \ge 1/2$, $\sum_{h=1}^{L_0} \frac{1}{h} \ge \ln(L_0 + 1) \ge \ln R$, and $\ln R \ge 0$ gives
$$
h(v_{\mathrm{proxy}}) \ge \frac{K}{48 T}\sum_{h=1}^{L_0} \frac{1}{h^2}\cdot h\cdot \frac{1}{16 L_0}
\ge \frac{\ln R}{2 \cdot 768 \cdot 152 R}
= \frac{\ln R}{233{,}472\, R}
\ge \frac{\ln R}{234{,}000\, R}.
$$
Since $484^2 = 234{,}256 > 234{,}000$, taking square roots gives $\sqrt{h(v_{\mathrm{proxy}})} \ge \frac{1}{484}\sqrt{\frac{\ln R}{R}}$. $\square$

---

## 7. Telescoping Tail Bound and Terminal Disproof

For any integer $R \ge 6$, fix the parameters
$$
K := R^3, \qquad T := R^3 + 1, \qquad m := R^4, \qquad L_0 := 152 R, \qquad M := 8 R^7,
$$
$$
x_0 := 2 R^7, \qquad x_c := 2 R^7 + 304 R - 1, \qquad N := x_c + m = 2 R^7 + R^4 + 304 R - 1.
$$
At $R \ge 6$, $304 R + R^4 < R^7$, so $8 L_0 \le M$, $x_0 + m + 3 L_0 < 3 R^7 < M$, and all hypotheses of Lemma 5 hold.

**Lemma 6 (Truncation perturbation bound).** *Let $v_{\mathrm{true}} := (\Pi_{[0, N)} S)^m v_0$, $v_{\mathrm{proxy}} := \Pi_{[0, N)} S^m v_0$, and $\Delta := v_{\mathrm{proxy}} - v_{\mathrm{true}}$. For every integer $R \ge 6$,*
$$
\|\Delta\|_2 \;\le\; \frac{13{,}000 \ln R}{R^2}.
$$

*Proof.*
First, in any ring, induction on $m \ge 1$ gives the exact telescoping identity
$$
A B^m - (AB)^m = \sum_{k=1}^{m-1} (AB)^{m - 1 - k} A B (1 - A) B^k.
$$
Setting $A = \Pi_{[0, N)}$ and $B = S$ (with $\|\Pi_{[0, N)} S\|_{\mathrm{op}} \le 1$) and applying the triangle inequality gives
$$
\|\Delta\|_2 \le \sum_{k=1}^{m-1} \left\|\Pi_{[0, N)} S (I - \Pi_{[0, N)}) S^k v_0\right\|_2.
$$
For any $z \in \mathbb{C}^M$, writing $S = S_0 + (S - S_0)$: for $1 \le x < N$, $(S_0(I - \Pi_{[0, N)})z)[x] = ((I - \Pi_{[0, N)})z)[x - 1] = 0$, while at $x = 0$ it equals $z[M - 1]$ (since $M - 1 \ge N$). Combining with $\|S - S_0\|_{\mathrm{op}} \le 5/K$ from Lemma 4(3),
$$
\left\|\Pi_{[0, N)} S (I - \Pi_{[0, N)}) z\right\|_2 \le \frac{5}{K}\|(I - \Pi_{[0, N)}) z\|_2 + |z[M - 1]|.
$$

For each $k \in \{1, \dots, m - 1\}$, define the shifted vectors $\tilde{v}_0[y] := v_0[(y + x_c)\bmod M]$ and $\tilde{u}_k[y] := (S^k v_0)[(y + x_c + k)\bmod M]$. Because $e^{i 2\pi k p_q}\lambda(p_q)^k = \mu(p_q)^{kK}$, their unitary DFTs satisfy $\widehat{\tilde{u}_k}[q] = a_q b_q$ with $a_q := \mu(p_q)^{kK}$ and $b_q := \widehat{\tilde{v}_0}[q]$. Since $\mu(0) = \mu(1) = 1$, we have $a_{(q+1)\bmod M} = \mu(p_{q+1})^{kK}$ for *every* $q \in \{0, \dots, M-1\}$ (including the wraparound step $q = M - 1 \to 0$ with $p_M := 1$). Hence Lemma 4(4) gives $|a_{(q+1)\bmod M} - a_q| \le \frac{6\pi^2 R}{M}$ uniformly in $q$, while $|a_q| \le 1$ and $\|b\|_2 = 1$. By the discrete product rule and Minkowski's inequality,
$$
\left(\sum_{q=0}^{M-1} |\widehat{\tilde{u}_k}[(q+1)\bmod M] - \widehat{\tilde{u}_k}[q]|^2\right)^{1/2}
\le \frac{6\pi^2 R}{M} + \left(\sum_{q=0}^{M-1} |b_{(q+1)\bmod M} - b_q|^2\right)^{1/2}.
$$
By Parseval's first-difference identity, the unitary DFT of $y \mapsto (e^{-i 2\pi y / M} - 1) f[y]$ is $q \mapsto \hat{f}[(q+1)\bmod M] - \hat{f}[q]$. Every $y \in \operatorname{supp}(\tilde{v}_0)$ satisfies $\min(y, M - y) \le 2 L_0$, so $|e^{-i 2\pi y/M} - 1| = 2\sin(\pi y / M) \le \frac{4\pi L_0}{M}$, whence the second term is at most $\frac{4\pi L_0}{M}$. Using $L_0 = 152 R$ and $\pi < 3.15$ ($6\pi^2 + 608\pi < 1975 < 2000$), Parseval applied to $\tilde{u}_k$ gives
$$
\left(\sum_{y=0}^{M-1} |e^{-i 2\pi y / M} - 1|^2 |\tilde{u}_k[y]|^2\right)^{1/2} \le \frac{6\pi^2 R + 4\pi L_0}{M} \le \frac{2000 R}{M}.
$$

Now let $D_k := m - k \in \{1, \dots, m - 1\}$:
- For every $x \in [N, M - 1]$, set $y := x - x_c - k$. Then $y \ge N - x_c - k = D_k$ and $M - y > x_0 = 2 R^7 > m > D_k$, so $\min(y, M - y) \ge D_k$. By $\sin(\pi t) \ge 2\min(t, 1 - t)$, $|e^{-i 2\pi y/M} - 1| \ge \frac{4 D_k}{M}$, whence
  $$
  \|(I - \Pi_{[0, N)}) S^k v_0\|_2 \le \frac{M}{4 D_k}\cdot \frac{2000 R}{M} = \frac{500 R}{m - k}.
  $$
- For $x = M - 1$, $y := M - 1 - x_c - k = 6 R^7 - 304 R - k$. Since $304 R + k < R^7$ for $R \ge 6$, both $y \ge 2 R^7$ and $M - y \ge 2 R^7 = M/4$, so $|e^{-i 2\pi y/M} - 1| \ge 1$ and hence
  $$
  |(S^k v_0)[M - 1]| \le \frac{2000 R}{M}.
  $$

Summing over $k = 1, \dots, m - 1$ (using $\sum_{D=1}^{m-1} \frac{1}{D} \le 1 + \ln m = 1 + 4\ln R$, $K = R^3$, $m = R^4$, $M = 8 R^7$, and $\ln R \ge \ln 6 > 1$):
$$
\|\Delta\|_2 \le \frac{2500 R}{K}(1 + \ln m) + \frac{(m - 1)\cdot 2000 R}{M} \le \frac{2500 + 10{,}000\ln R}{R^2} + \frac{250}{R^2} \le \frac{13{,}000 \ln R}{R^2}. \quad \square
$$

**Theorem (Disproof of FRL-501 v1).** *For every integer $R \ge 13{,}000{,}000$, the real instance $(T, m, d, X_1, \dots, X_T, w_0)$ built via Lemmas 1–6 with $T = R^3 + 1$, $m = R^4$, $d = 32 R^7$, and $w_0 = \iota(\mathcal{F} v_0)$ satisfies*
$$
\frac{1}{T}\sum_{j=1}^{T}\|X_j w_{mT}\|_2^2 \;\ge\; \frac{1}{1{,}874{,}048}\,\frac{T}{m}\ln R.
$$
*Consequently, there is no universal constant $C > 0$ satisfying $\frac{1}{T}\sum_{j=1}^T \|X_j w_{mT}\|_2^2 \le C\, T/m$ for all admissible instances.*

*Proof.*
By Lemmas 1 and 2, $\frac{1}{T}\sum_{j=1}^T \|X_j w_{mT}\|_2^2 = h(v_{\mathrm{true}})$. By the reverse triangle inequality for the seminorm $\sqrt{h(\cdot)}$ and Lemma 2(3), together with Lemmas 5(5) and 6,
$$
\sqrt{h(v_{\mathrm{true}})} \ge \sqrt{h(v_{\mathrm{proxy}})} - \sqrt{h(\Delta)} \ge \sqrt{h(v_{\mathrm{proxy}})} - \|\Delta\|_2 \ge \frac{1}{484}\sqrt{\frac{\ln R}{R}} - \frac{13{,}000 \ln R}{R^2}.
$$
For $R \ge 13{,}000{,}000$, $\ln R \le R$ gives $\sqrt{\ln R} \le \sqrt{R}$ and $R \ge 13{,}000 \times 968 = 12{,}584{,}000$, hence
$$
13{,}000 \cdot 968 \ln R \le R\sqrt{R}\sqrt{\ln R}, \qquad \text{i.e.,} \qquad
\frac{13{,}000\ln R}{R^2} \le \frac{1}{968}\sqrt{\frac{\ln R}{R}}.
$$
Therefore $\sqrt{h(v_{\mathrm{true}})} \ge \frac{1}{968}\sqrt{\frac{\ln R}{R}}$, so $h(v_{\mathrm{true}}) \ge \frac{1}{937{,}024}\frac{\ln R}{R}$. Finally, $\frac{T}{m} = \frac{R^3 + 1}{R^4} \le \frac{2}{R}$ yields $\frac{1}{R} \ge \frac{1}{2}\frac{T}{m}$, and thus
$$
\frac{1}{T}\sum_{j=1}^{T}\|X_j w_{mT}\|_2^2 \;\ge\; \frac{1}{1{,}874{,}048}\,\frac{T}{m}\ln R.
$$
Given any candidate $C > 0$, taking $R := \max\bigl(13{,}000{,}000,\; \lceil \exp(1{,}874{,}048\, C)\rceil + 1\bigr)$ gives $\ln R > 1{,}874{,}048\, C$ and hence $\frac{1}{T}\sum_{j=1}^T \|X_j w_{mT}\|_2^2 > C\, T/m$. $\square$

---

## 8. Reconciliation with Known Bounds and Structural Implications

1. **Consistency with the time-averaged $O(T/m)$ bound.** Every cyclic projection trajectory satisfies the elementary telescoping estimate $\frac{1}{m}\sum_{k=0}^{m-1} F(w_{kT}) \le \frac{T+1}{2m}$ (since within each cycle, $\sum_{i=1}^T \|(I - P_i) w\|_2^2 \le \frac{T(T+1)}{2}(\|w\|_2^2 - \|Uw\|_2^2)$). Our construction satisfies this automatically: during cycles $0 \le k \le m - \Theta(R)$, the smooth packet sits well inside $[0, N)$ with tiny forgetting $O(1/L_0) = O(T/m)$ and single-cycle energy drop $O(1/m)$. Only during the $\Theta(R)$-cycle cliff crossing around $k = m$ does forgetting peak at $\Theta(\frac{T}{m}\ln\frac{m}{T})$, contributing $O(\frac{R}{m}\cdot\frac{T}{m}\ln R) = O(\frac{\ln R}{m}) \ll \frac{T}{m}$ to the time average.
2. **Consistency with Jeong et al.'s $O(T^2/m)$ bound and $O(T/m)$ successive-difference bound.** In our regime $m = R^4$ and $T = R^3 + 1$, $\frac{T}{m}\ln R \ll \frac{T^2}{m}$. At fixed $T$, backward attenuation over $m$ cycles dampens the cliff height so that $\frac{m}{T} F$ grows logarithmically only for $1 \ll m/T \lesssim e^{\Theta(T)}$ and saturates within $O(T)$, respecting Jeong et al.'s $O(T^2/m)$ upper bound. Meanwhile, inside $[0, N)$, $w_{mT} - U w_{mT}$ is the discrete spatial derivative of a packet of width $L_0 = \Theta(R)$, so $\|(I - U) w_{mT}\|_2^2 = O(1/L_0^2) = O(T^2/m^2) \ll O(T/m)$, matching Jeong et al.'s Lemma 2.
3. **Why naive single-cycle energy-drop proofs fail.** A natural attempt to prove $O(T/m)$ tries to extend the self-adjoint contraction inequality $\|U^m w_0\|_2^2 - \|U^{m+1} w_0\|_2^2 \le \frac{1}{em}$ to general products $U = P_T \cdots P_1$. Our construction refutes this intermediate heuristic as well: when the wave packet of width $L_0 = \Theta(m/T)$ straddles the cutoff $N$ at cycle $m$, one further right shift pushes a slice of mass $\Theta(1/L_0) = \Theta(T/m)$ off the cliff, so $\|U^m w_0\|_2^2 - \|U^{m+1} w_0\|_2^2 = \Theta(T/m)$, *not* $O(1/m)$!
4. **Consistency with $T = 2$, symmetric cycles, and fixed-subspace asymptotics.** For $T = 2$ or symmetric cycle operators, $U$ is effectively controlled by a self-adjoint contraction (Evron et al., 2022, Theorems 10–11), ruling out Bloch holonomy (which requires $K = T - 1 \ge 2$). For any *fixed* finite family of subspaces and fixed $w_0$, forgetting is $o(1/m)$ as $m \to \infty$ (Reich and Zalas, 2023); in our construction, running past cycle $m$ pushes the entire wave packet past $N$, driving forgetting rapidly to zero.
5. **Open sharpening question.** This disproof leaves open the sharp worst-case rate between our $\Omega\!\left(\frac{T}{m}\ln\frac{m}{T}\right)$ lower bound and Jeong et al.'s $O(T^2/m)$ upper bound—in particular, whether the true uniform worst-case forgetting is polylogarithmic in $T$ times $T/m$ or polynomial $T^{1+\alpha}/m$ for some $\alpha \in (0, 1]$.
