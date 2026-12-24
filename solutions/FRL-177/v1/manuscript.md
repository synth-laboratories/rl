# Complete Characterization of Finite Return Statistics with Exact Bellman Recursions

## Abstract

We give a sharp characterization of all finite-dimensional return statistics $U : \mathcal{F} \to \mathbb{R}^m$ ($m \ge 1$) on finitely supported probability laws on $\mathbb{R}$ that admit exact one-step undiscounted Bellman recursions
$$U\!\left(\sum_{i=1}^n p_i \tau_{r_i} \nu_i\right) = \Phi_{p,r}\bigl(U(\nu_1), \dots, U(\nu_n)\bigr) \tag{$\star$}$$
for all $n \ge 1$, probability vectors $p \in \Delta_n$, real reward vectors $r \in \mathbb{R}^n$, and successor laws $\nu_1, \dots, \nu_n \in \mathcal{F}$.

In the **unrestricted algebraic regime** (Theorem 1), Bellman closure is equivalent to $U$ factoring injectively through a **translation-equivariant affine expectation bundle** over a translation-invariant join-semilattice quotient $\gamma : \mathcal{P}_{\mathrm{fin}}^*(\mathbb{R}) \twoheadrightarrow S$, and dually to its kernel being cut out by a **translation-equivariant presheaf** of linear expected-utility spaces $1_{D_s} \in W_s \subseteq \mathbb{R}^{D_s}$. Every Bellman-closed map admits a canonical bundle unique up to unique bundle isomorphism, and every bundle or presheaf is realized in $\mathbb{R}^m$ for every $m \ge 1$; in particular, even at $m = 1$ there exists an explicit weak-Borel lossless injection $U_{\mathrm{enc}} : \mathcal{F} \hookrightarrow \mathbb{R}$ satisfying $(\star)$ (Proposition 3.3).

Under **finitely-parameterized continuity**—equivalently, **bounded-support weak continuity**—the semilattice collapses completely and the Borsuk–Ulam theorem bounds the affine dimension by $d \le m$: $U(\nu) = \iota\!\left(\int f\,d\nu\right)$ for a $(d+1)$-dimensional translation-invariant subspace $W = \mathrm{span}_{\mathbb{R}}(1, f_1, \dots, f_d) \subset C^\infty(\mathbb{R})$ of real exponential-polynomial Jordan blocks and an injection $\iota : \mathrm{conv}(f(\mathbb{R})) \hookrightarrow \mathbb{R}^m$ continuous on every $\mathrm{conv}(f(K))$ ($K \subset \mathbb{R}$ compact), governed by a unique matrix-exponential affine recursion (Theorem 2). This removes the linearity and expected-utility assumptions of Rowland et al. (2019) and Garivier (2026). Stronger standard topologies sharply filter the allowed blocks: **weak continuity** forces pure trigonometric polynomials of even dimension $d = 2r \le m$ and scalar constancy at $m = 1$ (Theorem 3A, Corollary 3A.1), while **Wasserstein-$p$ continuity** ($1 \le p < \infty$) forces zero real exponential rates ($\alpha_j = 0$), polynomial degree $\le \lfloor p \rfloor$, and scalar rigidity to constants or strictly monotone transforms of the mean for every $1 \le p < \infty$ (Theorem 3B, Corollary 3B.1).

Relaxing continuity to the **open simplex** $\Delta^\circ_k \times \mathbb{R}^k$ preserves support-based statistics while ruling out lossless encodings. For scalar statistics ($m = 1$), we obtain a **complete five-family dichotomy**: constant, mean, entropic risk ($\alpha \ne 0$), worst-case return ($\min\mathrm{supp}$), or best-case return ($\max\mathrm{supp}$), up to a continuous strictly monotone reparameterization (Theorem 4). For vector statistics ($m \ge 2$), this five-family rigidity breaks down even for elementary closed-form, open-simplex-continuous statistics: we construct bottom-$k$ atoms with exact probabilities ($m = 2k$), periodic arc-envelopes ($m = 2$), diameter-truncated ranges ($m = 2$), and a fiber-dropping hybrid moment statistic ($m = 4$) whose canonical fiber dimension genuinely drops from $2$ to $1$ (Section 7). All main theorems, including an axiom-free combinatorial proof of the Borsuk–Ulam theorem for every $m \ge 1$, are formally verified in Lean 4 (`Solution.lean`).

---

## 1. Model, Notation, and MDP Equivalence

Let $m \ge 1$ be a fixed finite dimension. We fix the following notation throughout:

- $E := \mathbb{R}[\mathbb{R}] = \{\mu : \mathbb{R} \to \mathbb{R} \mid \mathrm{supp}(\mu) := \{x \in \mathbb{R} : \mu(x) \ne 0\}\text{ is finite}\}$ is the real vector space of finitely supported signed measures on $\mathbb{R}$, with canonical basis $\{\delta_x : x \in \mathbb{R}\}$ and augmentation functional $\varepsilon(\mu) := \sum_{x \in \mathbb{R}} \mu(x)$, kernel $E_0 := \ker(\varepsilon)$.
- $\mathcal{F} := \{\nu \in E : \nu(x) \ge 0\ \forall x \in \mathbb{R},\ \varepsilon(\nu) = 1\}$ is the convex set of finitely supported probability laws on $\mathbb{R}$.
- For $r \in \mathbb{R}$, $\tau_r : E \to E$ is the linear translation automorphism defined by $\tau_r(\delta_x) := \delta_{x+r}$, which restricts to a bijection $\tau_r : \mathcal{F} \to \mathcal{F}$ matching the pushforward of $x \mapsto x + r$.
- For any function $f : D \to V$ into a real vector or affine space and any $\nu \in \mathcal{F}$ with $\mathrm{supp}(\nu) \subseteq D$, we write $\int f(x)\,d\nu(x) := \sum_{x \in \mathrm{supp}(\nu)} \nu(x)\,f(x)$.
- $\Delta_k := \{p \in \mathbb{R}^k : p_i \ge 0,\ \sum_{i=1}^k p_i = 1\}$ and $\Delta^\circ_k := \{p \in \Delta_k : p_i > 0\ \forall i\}$.
- $\pi_k : \Delta_k \times \mathbb{R}^k \to \mathcal{F}$ is the canonical parameterization $\pi_k(p; x) := \sum_{i=1}^k p_i \delta_{x_i}$ (repeated locations $x_i = x_j$ permitted).
- $\mathcal{P}_{\mathrm{fin}}^*(\mathbb{R})$ denotes the join-semilattice of nonempty finite subsets of $\mathbb{R}$ under union $\cup$, with translation action $A \mapsto A + r := \{a + r : a \in A\}$.

A map $U : \mathcal{F} \to \mathbb{R}^m$ is **Bellman-closed** if for every integer $n \ge 1$, every $p \in \Delta_n$, and every $r \in \mathbb{R}^n$, there exists $\Phi_{p,r} : (\mathbb{R}^m)^n \to \mathbb{R}^m$ such that $(\star)$ holds for all $\nu_1, \dots, \nu_n \in \mathcal{F}$.

**Remark 1.1 (Exact Equivalence with Finite-Horizon Undiscounted MDPs).** In any known undiscounted finite-state finite-action MDP with deterministic transition rewards $r(s, a, s') \in \mathbb{R}$ and fixed Markov policy $\pi$, every horizon-$0$ return law is $\delta_0 \in \mathcal{F}$, and every horizon-$H$ return law is built inductively by one-step mixtures $\sum_{i=1}^n p_i \tau_{r_i} \nu_i \in \mathcal{F}$. Conversely, every $\nu = \sum_{x \in \mathrm{supp}(\nu)} \nu(x)\,\delta_x \in \mathcal{F}$ is realized at horizon $1$ from $\delta_0$ as $\nu = \sum_{i=1}^n p_i \tau_{r_i} \delta_0$ with $n = |\mathrm{supp}(\nu)| \ge 1$, $p_i = \nu(x_i)$, and $r_i = x_i$. Hence exact one-step policy-evaluation recursibility over all finite undiscounted MDPs and finite horizons is literally equivalent to $(\star)$ quantified over all $n \ge 1$, $p \in \Delta_n$, $r \in \mathbb{R}^n$, and $\nu_1, \dots, \nu_n \in \mathcal{F}$.

---

## 2. Preliminary Algebraic Lemmas

For $U : \mathcal{F} \to \mathbb{R}^m$, write $\nu \sim_U \mu \iff U(\nu) = U(\mu)$.

### Lemma 2.1 (Reduction to Binary Mixtures and Translations)
A map $U : \mathcal{F} \to \mathbb{R}^m$ satisfies $(\star)$ if and only if $\sim_U$ is a **translation-invariant convex congruence** on $\mathcal{F}$, meaning:
1. *(Translation invariance)* For all $\nu, \mu \in \mathcal{F}$ and $r \in \mathbb{R}$, $\nu \sim_U \mu \implies \tau_r \nu \sim_U \tau_r \mu$.
2. *(Binary mixture congruence)* For all $\nu, \mu, \eta \in \mathcal{F}$ and $\lambda \in (0, 1)$, $\nu \sim_U \mu \implies (1-\lambda)\nu + \lambda \eta \sim_U (1-\lambda)\mu + \lambda \eta$.

**Proof.**
$(\Rightarrow)$ Taking $n = 1$, $p = (1)$, $r = (t)$ in $(\star)$ gives (1); taking $n = 2$, $p = (1 - \lambda, \lambda)$, $r = (0, 0)$ gives (2).

$(\Leftarrow)$ By symmetry and transitivity of $\sim_U$, (2) yields two-sided mixture congruence for all $\lambda \in [0, 1]$: if $\nu_1 \sim_U \mu_1$ and $\nu_2 \sim_U \mu_2$, then $(1-\lambda)\nu_1 + \lambda\nu_2 \sim_U (1-\lambda)\mu_1 + \lambda\nu_2 \sim_U (1-\lambda)\mu_1 + \lambda\mu_2$. We show by induction on $n \ge 1$ that $\nu_i \sim_U \mu_i$ ($1 \le i \le n$) implies $\sum_{i=1}^n p_i \tau_{r_i}\nu_i \sim_U \sum_{i=1}^n p_i \tau_{r_i}\mu_i$ for all $p \in \Delta_n$, $r \in \mathbb{R}^n$.
- Base $n = 1$: $p_1 = 1$, so this is (1).
- Step $n \to n + 1$: If $p_{n+1} = 1$, then $p_1 = \dots = p_n = 0$ and the sum reduces to $\tau_{r_{n+1}}\nu_{n+1} \sim_U \tau_{r_{n+1}}\mu_{n+1}$ by (1). Otherwise $s := 1 - p_{n+1} \in (0, 1]$ and $q := (p_1/s, \dots, p_n/s) \in \Delta_n$. By the induction hypothesis, $\alpha := \sum_{i=1}^n q_i \tau_{r_i}\nu_i \sim_U \sum_{i=1}^n q_i \tau_{r_i}\mu_i =: \beta$, while $\tau_{r_{n+1}}\nu_{n+1} \sim_U \tau_{r_{n+1}}\mu_{n+1}$ by (1). Two-sided mixture congruence with weight $\lambda = p_{n+1} \in [0, 1)$ gives $s\alpha + p_{n+1}\tau_{r_{n+1}}\nu_{n+1} \sim_U s\beta + p_{n+1}\tau_{r_{n+1}}\mu_{n+1}$.

Given $n \ge 1$, $p \in \Delta_n$, $r \in \mathbb{R}^n$, setting $\Phi_{p,r}(u_1, \dots, u_n) := U\!\left(\sum_{i=1}^n p_i \tau_{r_i}\nu_i\right)$ whenever $u_i = U(\nu_i)$ for some $\nu_i \in \mathcal{F}$ (well-defined by the congruence above) and $0$ otherwise verifies $(\star)$. $\blacksquare$

### Definition 2.2 (Convex Spaces / Barycentric Algebras)
A **convex space** (barycentric algebra) is a set $C$ with operations $(x, y) \mapsto x +_\lambda y$ ($\lambda \in [0, 1]$) satisfying $x +_1 y = x$, $x +_0 y = y$, idempotence ($x +_\lambda x = x$), skew-commutativity ($x +_\lambda y = y +_{1-\lambda} x$), and skew-associativity
$$(x +_\lambda y) +_\mu z = x +_{\lambda\mu}\!\left(y +_{\frac{(1-\lambda)\mu}{1-\lambda\mu}} z\right) \qquad (\lambda\mu < 1).$$
A convex space $C$ is **open** (radially open) if for all $x, y \in C$ there exist $z \in C$ and $\mu \in (0, 1)$ with $y = x +_\mu z$. It is **cancellative** if $a +_\lambda c = b +_\lambda c$ with $\lambda \in (0, 1)$ implies $a = b$.

### Lemma 2.3 (Every Open Convex Space Is Cancellative)
Let $C$ be an open convex space. Then $C$ is cancellative.

**Proof.**
Suppose $a, b, c \in C$ and $\lambda \in (0, 1)$ satisfy $a +_\lambda c = b +_\lambda c$.
1. By openness, pick $d \in C$ and $\mu \in (0, 1)$ with $a = c +_\mu d$.
2. Put $S := 1 - \lambda + \lambda\mu \in (0, 1)$ and $\alpha := \mu / S \in (0, 1)$. Then $\alpha\lambda = \lambda\mu/S \in (0, 1)$ and $\frac{\alpha(1-\lambda)}{1-\alpha\lambda} = \mu$, so skew-associativity yields $(x +_\lambda c) +_\alpha d = x +_{\alpha\lambda} (c +_\mu d) = x +_{\alpha\lambda} a$ for all $x \in C$.
3. Applying this to $x = a$ and $x = b$ with idempotence and $a +_\lambda c = b +_\lambda c$ gives $a = a +_{\alpha\lambda} a = (a +_\lambda c) +_\alpha d = (b +_\lambda c) +_\alpha d = b +_{\alpha\lambda} a$. Let $t := \alpha\lambda \in (0, 1)$, so $a = b +_t a$.
4. Symmetrically, there exists $s \in (0, 1)$ with $b = a +_s b$.
5. For every $r \in (0, t)$, setting $u := r/t \in (0, 1)$ gives $a = a +_u a = (b +_t a) +_u a = b +_{tu}(a +_\gamma a) = b +_r a$; thus $a = b +_r a$ for all $r \in (0, t]$.
6. From $b = a +_s b = b +_{1-s} a$, induction on $k \ge 1$ using skew-associativity and idempotence gives $b = b +_{(1-s)^k} a$ for all $k \ge 1$.
7. Choose $k \ge 1$ large enough that $r := (1-s)^k \in (0, t]$. Then $a = b +_r a = b$. $\blacksquare$

### Lemma 2.4 (Cancellative Quotients of Convex Subsets Are Linear Quotients)
Let $K \subseteq E$ be a nonempty convex subset of a real vector space $E$, and let $\sim$ be a convex congruence on $K$ whose quotient $K/{\sim}$ is cancellative. Set $I := \mathrm{span}_{\mathbb{R}}\{\nu - \mu : \nu, \mu \in K,\ \nu \sim \mu\} \subseteq E$. Then for all $\nu, \mu \in K$,
$$\nu \sim \mu \iff \nu - \mu \in I.$$

**Proof.**
$(\Rightarrow)$ Immediate. $(\Leftarrow)$ Write $\nu - \mu = \sum_{j=1}^k c_j(\alpha_j - \beta_j)$ with $\alpha_j, \beta_j \in K$, $\alpha_j \sim \beta_j$, and (after dropping zeros and swapping pairs when $c_j < 0$) $c_j > 0$. If $k = 0$, $\nu = \mu$. Otherwise set $S_c := \sum_{j=1}^k c_j > 0$, $C := 1 + S_c > 1$, $\alpha := \sum_{j=1}^k (c_j/S_c)\alpha_j \in K$, and $\beta := \sum_{j=1}^k (c_j/S_c)\beta_j \in K$. By induction on $k$ via the congruence property, $\alpha \sim \beta$. Rearranging $\nu - \mu = S_c(\alpha - \beta)$ gives $\frac{1}{C}\nu + \frac{S_c}{C}\beta = \frac{1}{C}\mu + \frac{S_c}{C}\alpha$ in $K$. Passing to $K/{\sim}$ with $\lambda = 1/C \in (0, 1)$ yields $[\nu] +_\lambda [\beta] = [\mu] +_\lambda [\alpha] = [\mu] +_\lambda [\beta]$, and cancellativity forces $[\nu] = [\mu]$. $\blacksquare$

---

## 3. Theorem 1: Unrestricted Algebraic Characterization and Borel Lossless Encoding

### Definition 3.1 (Translation-Equivariant Affine Expectation Bundle)
A **translation-equivariant affine expectation bundle** $\mathcal{B} = (S, \gamma, \{T_r\}, \{A_s\}, \{\varphi_{t,s}\}, \{L_{r,s}\}, p_0)$ consists of:
1. A join-semilattice $(S, \vee)$ (with $t \le s \iff t \vee s = s$), an $(\mathbb{R}, +)$-action $\{T_r\}_{r \in \mathbb{R}}$ by join-semilattice automorphisms, and a surjective $\mathbb{R}$-equivariant join-semilattice homomorphism $\gamma : (\mathcal{P}_{\mathrm{fin}}^*(\mathbb{R}), \cup) \twoheadrightarrow (S, \vee)$.
2. For each $s \in S$, a real affine space $A_s$, and for each $t \le s$, an affine map $\varphi_{t,s} : A_t \to A_s$ with $\varphi_{s,s} = \mathrm{id}_{A_s}$ and $\varphi_{s,u} \circ \varphi_{t,s} = \varphi_{t,u}$ ($t \le s \le u$).
3. For each $r \in \mathbb{R}$ and $s \in S$, an affine isomorphism $L_{r,s} : A_s \xrightarrow{\sim} A_{T_r(s)}$ with $L_{0,s} = \mathrm{id}_{A_s}$, $L_{r_1+r_2, s} = L_{r_1, T_{r_2}(s)} \circ L_{r_2, s}$, and $L_{r,s} \circ \varphi_{t,s} = \varphi_{T_r(t), T_r(s)} \circ L_{r,t}$ ($t \le s$).
4. A basepoint $p_0 \in A_{s_0}$ where $s_0 := \gamma(\{0\})$.

For $s \in S$, set $D_s := \{x \in \mathbb{R} : \gamma(\{x\}) \le s\}$, define the **stratum integrand** $g_s : D_s \to A_s$ by $g_s(x) := \varphi_{\gamma(\{x\}), s}(L_{x, s_0}(p_0))$, and define the **bundle evaluation map**
$$q_{\mathcal{B}} : \mathcal{F} \to \bigsqcup_{s \in S} A_s, \qquad q_{\mathcal{B}}(\nu) := \left(\gamma(\mathrm{supp}(\nu)),\ \int g_{\gamma(\mathrm{supp}(\nu))}(x)\,d\nu(x)\right).$$
We say $\mathcal{B}$ is **canonical** if for every $s \in S$, the fiber image $Q_s := \{v \in A_s : (s, v) \in q_{\mathcal{B}}(\mathcal{F})\}$ is radially open in $A_s$ and satisfies $\mathrm{Aff}(Q_s) = A_s$.

A **bundle isomorphism** $(\alpha, \{\psi_s\}_{s \in S}) : \mathcal{B} \xrightarrow{\sim} \mathcal{B}'$ consists of a join-semilattice isomorphism $\alpha : S \xrightarrow{\sim} S'$ with $\alpha \circ \gamma = \gamma'$ (forcing $\alpha \circ T_r = T'_r \circ \alpha$) and affine isomorphisms $\psi_s : A_s \xrightarrow{\sim} A'_{\alpha(s)}$ satisfying $\psi_s \circ \varphi_{t,s} = \varphi'_{\alpha(t), \alpha(s)} \circ \psi_t$, $\psi_{T_r(s)} \circ L_{r,s} = L'_{r, \alpha(s)} \circ \psi_s$, and $\psi_{s_0}(p_0) = p'_0$.

### Definition 3.2 (Translation-Equivariant Presheaf of Expected-Utility Spaces)
A **translation-equivariant presheaf of expected-utility spaces** $(S, \gamma, \{T_r\}, \{W_s\}_{s \in S})$ consists of $(S, \gamma, \{T_r\})$ as in Definition 3.1(1) together with linear subspaces $W_s \subseteq \mathbb{R}^{D_s}$ ($s \in S$) satisfying:
1. $1_{D_s} \in W_s$ for all $s \in S$;
2. $\{f|_{D_t} : f \in W_s\} \subseteq W_t$ whenever $t \le s$;
3. $f \in W_{T_r(s)} \iff f(\cdot + r) \in W_s$ for all $r \in \mathbb{R}$, $s \in S$, and $f \in \mathbb{R}^{D_{T_r(s)}}$.

### Theorem 1 (Complete Unrestricted Algebraic Characterization)
Let $m \ge 1$ and $U : \mathcal{F} \to \mathbb{R}^m$. The following four statements are equivalent:
- **(I)** $U$ satisfies exact Bellman closure $(\star)$.
- **(II)** $\sim_U$ is a translation-invariant convex congruence on $\mathcal{F}$.
- **(III)** There exist a translation-equivariant affine expectation bundle $\mathcal{B}$ and an injection $\iota : q_{\mathcal{B}}(\mathcal{F}) \hookrightarrow \mathbb{R}^m$ with $U = \iota \circ q_{\mathcal{B}}$.
- **(IV)** There exists a translation-equivariant presheaf $(S, \gamma, \{T_r\}, \{W_s\})$ such that for all $\nu, \mu \in \mathcal{F}$,
  $$U(\nu) = U(\mu) \iff \gamma(\mathrm{supp}(\nu)) = \gamma(\mathrm{supp}(\mu)) =: s \quad \text{and} \quad \forall f \in W_s,\ \int f\,d\nu = \int f\,d\mu.$$

Moreover:
1. *(Universal explicit recursion)* Under (III), writing $q_{\mathcal{B}}(\nu_i) = (s_i, v_i)$ and $I_+ := \{i : p_i > 0\}$,
   $$q_{\mathcal{B}}\!\left(\sum_{i=1}^n p_i \tau_{r_i} \nu_i\right) = \left(s,\ \sum_{i \in I_+} p_i\,\varphi_{T_{r_i}(s_i), s}\bigl(L_{r_i, s_i}(v_i)\bigr)\right), \qquad s := \bigvee_{i \in I_+} T_{r_i}(s_i). \tag{3.1}$$
2. *(Canonical uniqueness)* Every Bellman-closed map $U$ admits a canonical bundle $\mathcal{B}_U$ representing $U$, unique up to unique bundle isomorphism.
3. *(Realizability for every $m \ge 1$)* Every bundle $\mathcal{B}$ (resp. presheaf) represents some Bellman-closed map $U : \mathcal{F} \to \mathbb{R}^m$ in the sense of (III) (resp. (IV)) for every $m \ge 1$; if $\mathcal{B}$ is canonical, then $\mathcal{B} \cong \mathcal{B}_U$.

**Proof.**
**(I) $\iff$ (II)** is Lemma 2.1.

**(II) $\implies$ (III) and (IV).** Let $\sim := \sim_U$. Define the preorder $\nu \preceq \mu \iff \exists \eta \in \mathcal{F},\ \exists \lambda \in (0, 1),\ \mu \sim (1-\lambda)\nu + \lambda\eta$. Direct verification shows $\preceq$ is reflexive, compatible with $\sim$, transitive (mixing weights combine to $\gamma = 1 - (1-\theta)(1-\lambda) \in (0, 1)$), translation-invariant, and mixture-compatible. Let $\nu \approx \mu \iff (\nu \preceq \mu \text{ and } \mu \preceq \nu)$, $S := \mathcal{F}/{\approx}$, and $\sigma : \mathcal{F} \twoheadrightarrow S$. Then $\tau_r$ descends to order-automorphisms $T_r$ of $S$, and for every $\lambda \in (0, 1)$ and $\nu, \mu \in \mathcal{F}$,
$$\sigma((1-\lambda)\nu + \lambda\mu) = \sigma(\nu) \vee \sigma(\mu). \tag{3.2}$$
Inducting on $|\mathrm{supp}(\nu)|$ gives $\sigma(\nu) = \gamma(\mathrm{supp}(\nu))$ where $\gamma(A) := \bigvee_{x \in A} \sigma(\delta_x)$ is a surjective $\mathbb{R}$-equivariant join-semilattice homomorphism.

For each $s \in S$, the stratum $\mathcal{F}_s := \sigma^{-1}(s)$ is a nonempty convex subset of $\mathcal{F}$, and its quotient $Q_s := \mathcal{F}_s/{\sim}$ is an open convex space: given $\nu, \mu \in \mathcal{F}_s$, pick $\eta \in \mathcal{F}$ and $\lambda \in (0, 1)$ with $\mu \sim (1-\lambda)\nu + \lambda\eta$; then $\sigma(\eta) \le s$, so $\eta' := \frac{1-\lambda}{2}\nu + \frac{1+\lambda}{2}\eta \in \mathcal{F}_s$ and $\mu \sim \beta\nu + (1-\beta)\eta'$ with $\beta := \frac{1-\lambda}{1+\lambda} \in (0, 1)$. By Lemma 2.3, $Q_s$ is cancellative.

Set $I_s := \mathrm{span}_{\mathbb{R}}\{\nu - \mu : \nu, \mu \in \mathcal{F}_s,\ \nu \sim \mu\} \subseteq E_0$ and $E_s := \mathrm{span}_{\mathbb{R}}(\mathcal{F}_s)$. By Lemma 2.4, $\nu \sim \mu \iff \nu - \mu \in I_s$ for $\nu, \mu \in \mathcal{F}_s$. Thus $A_s := \mathrm{Aff}(\mathcal{F}_s)/I_s$ is a real affine space containing $Q_s$ as a radially open convex subset with $\mathrm{Aff}(Q_s) = A_s$. If $t \le s$ and $\eta \in \mathcal{F}_s$, then $\nu \in \mathcal{F}_t \implies \frac12\nu + \frac12\eta \in \mathcal{F}_s \implies \nu = 2(\frac12\nu + \frac12\eta) - \eta \in \mathrm{Aff}(\mathcal{F}_s)$, so $E_t \subseteq E_s$ and $I_t \subseteq I_s$, inducing canonical affine maps $\varphi_{t,s}(\mu + I_t) := \mu + I_s$. Similarly $\tau_r$ induces affine isomorphisms $L_{r,s}(\mu + I_s) := \tau_r(\mu) + I_{T_r(s)}$. Taking $p_0 := \delta_0 + I_{s_0}$ yields $g_s(x) = \delta_x + I_s$ for $x \in D_s$, so $q_{\mathcal{B}_U}(\nu) = (\sigma(\nu), \nu + I_{\sigma(\nu)})$, giving a canonical bundle $\mathcal{B}_U$ and unique injection $\iota : q_{\mathcal{B}_U}(\mathcal{F}) \hookrightarrow \mathbb{R}^m$ with $U = \iota \circ q_{\mathcal{B}_U}$.

Moreover, $E_s = \mathbb{R}[D_s]$ (since $\mathcal{F}_s \subseteq \mathbb{R}[D_s]$ and $x \in D_s \implies \delta_x \in \mathcal{F}_{\gamma(\{x\})} \subseteq E_s$). Under $\mathrm{Hom}_{\mathbb{R}}(\mathbb{R}[D_s], \mathbb{R}) \cong \mathbb{R}^{D_s}$, setting $W_s := I_s^\perp \subseteq \mathbb{R}^{D_s}$ yields a translation-equivariant presheaf satisfying (IV) because every vector outside $I_s$ is separated from $I_s$ by a linear functional.

**(III) $\implies$ (I) and (3.1).** For $\nu = \sum_{i=1}^n p_i \tau_{r_i}\nu_i$, $\mathrm{supp}(\nu) = \bigcup_{i \in I_+} (\mathrm{supp}(\nu_i) + r_i)$ gives $s := \gamma(\mathrm{supp}(\nu)) = \bigvee_{i \in I_+} T_{r_i}(s_i)$. For $i \in I_+$ and $x \in \mathrm{supp}(\nu_i)$, functoriality and equivariance of Definition 3.1 give $g_s(x + r_i) = (\varphi_{T_{r_i}(s_i), s} \circ L_{r_i, s_i})(g_{s_i}(x))$. Affinity of $\varphi_{T_{r_i}(s_i), s} \circ L_{r_i, s_i}$ yields (3.1), and injectivity of $\iota$ yields $(\star)$.

**(IV) $\implies$ (II).** Translation invariance follows from $W_{T_r(s)} = \{f : f(\cdot + r) \in W_s\}$; binary mixture congruence follows from $\gamma(\mathrm{supp}((1-\lambda)\nu + \lambda\eta)) = t \vee u$ and presheaf restriction $\{f|_{D_t} : f \in W_{t \vee u}\} \subseteq W_t$.

**Canonical uniqueness (Claim 2).** Let $\mathcal{B}' = (S', \gamma', \{T'_r\}, \{A'_{s'}\}, \{\varphi'_{t',s'}\}, \{L'_{r,s'}\}, p'_0)$ be any canonical bundle representing $\sim_U$, with $q_{\mathcal{B}'}(\nu) = (\gamma'(\mathrm{supp}(\nu)), q_2(\nu))$. We claim $\nu \preceq \mu \iff \gamma'(\mathrm{supp}(\nu)) \le_{S'} \gamma'(\mathrm{supp}(\mu))$. The forward implication is immediate from (3.1). Conversely, if $t := \gamma'(\mathrm{supp}(\nu)) \le_{S'} s := \gamma'(\mathrm{supp}(\mu))$, let $u := \varphi'_{t,s}(q_2(\nu))$ and $v := q_2(\mu) \in Q'_s$. Then $u' := \frac12 u + \frac12 v = q_2(\frac12\nu + \frac12\mu) \in Q'_s$. Radial openness of $Q'_s$ gives $\eta \in \mathcal{F}_s$ with $w := q_2(\eta) \in Q'_s$ and $\lambda \in (0, 1)$ such that $v = (1-\lambda)u' + \lambda w$, which rearranges in $A'_s$ to $v = (1-\theta)u + \theta w$ with $\theta := \frac{2\lambda}{1+\lambda} \in (0, 1)$, so $q_{\mathcal{B}'}((1-\theta)\nu + \theta\eta) = q_{\mathcal{B}'}(\mu)$ and hence $\nu \preceq \mu$.

Thus $\nu \approx \mu \iff \gamma'(\mathrm{supp}(\nu)) = \gamma'(\mathrm{supp}(\mu))$, giving a unique join-semilattice isomorphism $\alpha : S \xrightarrow{\sim} S'$ with $\alpha \circ \gamma = \gamma'$ and $D'_{\alpha(s)} = D_s$. On each stratum $s \in S$, define $\widetilde{q}_2 : \mathrm{Aff}(\mathcal{F}_s) \to A'_{\alpha(s)}$ by $\widetilde{q}_2(\mu) := \sum_{x \in D_s} \mu(x)\,g'_{\alpha(s)}(x)$. Its linear part annihilates $I_s$, yielding an affine map $\psi_s : A_s \to A'_{\alpha(s)}$. Since $\psi_s(Q_s) = Q'_{\alpha(s)}$ and $\mathrm{Aff}(Q'_{\alpha(s)}) = A'_{\alpha(s)}$, $\psi_s$ is surjective. For injectivity, if $\widetilde{q}_2(\mu_1) = \widetilde{q}_2(\mu_2)$ for $\mu_1, \mu_2 \in \mathrm{Aff}(\mathcal{F}_s)$, express $\mu_1 - \mu_2 = \sum c_i\alpha_i - \sum d_j\beta_j$ with $\alpha_i, \beta_j \in \mathcal{F}_s$ and $c_i, d_j > 0$; augmentation gives $C := \sum c_i = \sum d_j \ge 0$. If $C = 0$ then $\mu_1 = \mu_2$; if $C > 0$, normalizing gives $\alpha_0, \beta_0 \in \mathcal{F}_s$ with $\mu_1 - \mu_2 = C(\alpha_0 - \beta_0)$ and $q_2(\alpha_0) = q_2(\beta_0)$, hence $\alpha_0 \sim_U \beta_0$ and $\mu_1 - \mu_2 \in I_s$. Because $\{\delta_x + I_s : x \in D_s\}$ affinely spans $A_s$ and $\psi_s(\delta_x + I_s) = g'_{\alpha(s)}(x)$, $(\alpha, \{\psi_s\})$ satisfies all bundle-isomorphism axioms and is uniquely determined.

**Realizability (Claim 3).** By Proposition 3.3 below, $|\mathcal{F}| \le |\mathbb{R}|$, while $x \mapsto \delta_x$ gives $|\mathbb{R}| \le |\mathcal{F}|$, so every quotient of $\mathcal{F}$ embeds into $\mathbb{R}^m$ for every $m \ge 1$. $\blacksquare$

### Proposition 3.3 (Explicit Weak-Borel Lossless Encoding for $m = 1$)
Even for $m = 1$, there exists an explicit weak-Borel measurable injection $U_{\mathrm{enc}} : \mathcal{F} \hookrightarrow \mathbb{R}$ satisfying $(\star)$.

**Proof.**
Equip $\mathcal{F}$ with the weak topology induced by $C_b(\mathbb{R})$. For each $k \ge 1$, $\mathcal{F}_{\le k} := \{\nu \in \mathcal{F} : |\mathrm{supp}(\nu)| \le k\}$ is weakly closed: if $|\mathrm{supp}(\nu)| \ge k + 1$, choosing $k + 1$ pairwise disjoint tent bump functions $\phi_1, \dots, \phi_{k+1} \in C_b(\mathbb{R})$ around distinct atoms of $\nu$ yields a weak neighborhood of $\nu$ on which every $\int \phi_j\,d\mu > 0$, forcing $|\mathrm{supp}(\mu)| \ge k + 1$. Thus $\mathcal{F}_{=k} := \mathcal{F}_{\le k} \setminus \mathcal{F}_{\le k-1}$ ($k \ge 1$) partitions $\mathcal{F}$ into Borel sets.

On $\mathcal{F}_{=k}$, write $\nu = \sum_{j=1}^k w_j \delta_{x_j}$ uniquely with $x_1 < \dots < x_k$ and $w_j > 0$. Using piecewise-linear tent functions $\phi \in C_b(\mathbb{R})$ around each $x_j$ (for $k \ge 2$, taking radius $\delta < \frac{1}{3}\min_j(x_{j+1}-x_j)$ separates all atoms), the map $\nu \mapsto (x_1, \dots, x_k, w_1, \dots, w_k)$ is weakly continuous on $\mathcal{F}_{=k}$, hence Borel. Set $\sigma(t) := \frac{1}{\pi}\arctan(t) + \frac{1}{2} \in (0, 1)$, $(u_1, \dots, u_{2k}) := (\sigma(x_1), w_1/2, \dots, \sigma(x_k), w_k/2) \in (0, 1)^{2k}$, $b_{j,n} := \lfloor 2^n u_j \rfloor \bmod 2 \in \{0, 1\}$, interleave $c_{2k(n-1)+j} := b_{j,n}$, and define
$$U_{\mathrm{enc}}(\nu) := k + \sum_{r=1}^\infty c_r \cdot 3^{-r} \in \left[k,\, k + \tfrac{1}{2}\right].$$
On each Borel set $\mathcal{F}_{=k}$, every $c_r$ is Borel, so the pointwise limit $U_{\mathrm{enc}}$ is Borel on $\mathcal{F}$. Since $\sum_{r=1}^\infty c_r 3^{-r} \in [0, 1/2]$, $k = \lfloor U_{\mathrm{enc}}(\nu) \rfloor$ is uniquely recovered; since $\sum_{r > N} 3^{-r} = \frac{1}{2}3^{-N} < 3^{-N}$, base-3 digits $c_r \in \{0, 1\}$ are uniquely recovered, hence all $b_{j,n}$, hence all $u_j = \sum_{n=1}^\infty b_{j,n} 2^{-n}$, hence $\nu$. Injectivity makes $\sim_{U_{\mathrm{enc}}}$ equality, so $(\star)$ holds trivially. $\blacksquare$

---

## 4. Theorem 2: Finitely-Parameterized & Bounded-Support Weak Continuity

### Definition 4.1 (Continuity Notions on $\mathcal{F}$)
1. $U$ is **mixture-continuous** if $\lambda \mapsto U((1-\lambda)\nu + \lambda\mu)$ is continuous at $\lambda = 0^+$ for all $\nu, \mu \in \mathcal{F}$.
2. $U$ is **finitely-parameterized continuous** if $U \circ \pi_k : \Delta_k \times \mathbb{R}^k \to \mathbb{R}^m$ is continuous for every $k \ge 1$.
3. $U$ is **bounded-support weakly continuous** if $U(\nu_n) \to U(\nu)$ whenever $\nu_n \Rightarrow \nu$ weakly and $\bigcup_n \mathrm{supp}(\nu_n) \subseteq [-R, R]$ for some $R > 0$.

### Lemma 4.2 (Mixture Continuity Implies Global Cancellativity)
If $U : \mathcal{F} \to \mathbb{R}^m$ is Bellman-closed and mixture-continuous, then $\mathcal{F}/{\sim_U}$ is cancellative, and hence $U = \iota \circ q$ where $q : \mathcal{F} \to \mathrm{Aff}(\mathcal{F})/I \subseteq E/I$ is the linear quotient by the translation-invariant subspace $I := \mathrm{span}_{\mathbb{R}}\{\nu - \mu : U(\nu) = U(\mu)\} \subseteq E_0$ and $\iota : q(\mathcal{F}) \hookrightarrow \mathbb{R}^m$ is injective.

**Proof.**
Let $\mathcal{B}_U$ be the canonical bundle of Theorem 1 with $q_{\mathcal{B}_U}(\nu) = (\sigma(\nu), v(\nu))$. Suppose $U((1-\lambda_0)\nu_1 + \lambda_0\mu) = U((1-\lambda_0)\nu_2 + \lambda_0\mu)$ for some $\lambda_0 \in (0, 1)$. By (3.1), both mixtures share the stratum $s := \sigma(\nu_1) \vee \sigma(\mu) = \sigma(\nu_2) \vee \sigma(\mu)$, and in the affine space $A_s$,
$$(1-\lambda_0)\varphi_{\sigma(\nu_1), s}(v(\nu_1)) + \lambda_0\varphi_{\sigma(\mu), s}(v(\mu)) = (1-\lambda_0)\varphi_{\sigma(\nu_2), s}(v(\nu_2)) + \lambda_0\varphi_{\sigma(\mu), s}(v(\mu)).$$
Since $1 - \lambda_0 > 0$, cancelling gives $\varphi_{\sigma(\nu_1), s}(v(\nu_1)) = \varphi_{\sigma(\nu_2), s}(v(\nu_2))$. Therefore (3.1) yields $U((1-\lambda)\nu_1 + \lambda\mu) = U((1-\lambda)\nu_2 + \lambda\mu)$ for **all** $\lambda \in (0, 1)$. Letting $\lambda \to 0^+$ via mixture continuity gives $U(\nu_1) = U(\nu_2)$. Applying Lemma 2.4 to $K = \mathcal{F}$ finishes the proof. $\blacksquare$

### Lemma 4.3 (Finite-Dimensional Translation-Invariant Subspaces of $C(\mathbb{R})$)
Let $W \subset C(\mathbb{R})$ be a $(d+1)$-dimensional ($d \ge 0$) real vector subspace containing $1$ and invariant under all translations $(T_r g)(x) := g(x + r)$. Then:
1. $W \subset C^\infty(\mathbb{R})$, $W$ is invariant under $D = d/dx$, and $T_r|_W = \exp(r D|_W)$.
2. There exist uniquely a finite set of distinct pairs $(\alpha_1, \omega_1), \dots, (\alpha_s, \omega_s) \in \mathbb{R} \times [0, \infty)$ with multiplicities $k_1, \dots, k_s \ge 1$ — containing $(0, 0)$ with multiplicity $k_0 \ge 1$ — satisfying $\sum_{\omega_j = 0} k_j + 2\sum_{\omega_j > 0} k_j = d + 1$, such that
   $$W = \bigoplus_{\omega_j = 0} \mathrm{span}_{\mathbb{R}}\!\left\{x^\ell e^{\alpha_j x} : 0 \le \ell < k_j\right\} \;\oplus\; \bigoplus_{\omega_j > 0} \mathrm{span}_{\mathbb{R}}\!\left\{x^\ell e^{\alpha_j x}\cos(\omega_j x),\ x^\ell e^{\alpha_j x}\sin(\omega_j x) : 0 \le \ell < k_j\right\}. \tag{4.1}$$
Conversely, every such subspace (with $(0, 0)$ included) is a $(d+1)$-dimensional translation-invariant subspace of $C^\infty(\mathbb{R})$ containing $1$.

**Proof.**
Since $\dim_{\mathbb{R}} W = d + 1$, pick $x_0, \dots, x_d \in \mathbb{R}$ such that $E(g) := (g(x_0), \dots, g(x_d))$ is an isomorphism $W \xrightarrow{\sim} \mathbb{R}^{d+1}$. Continuity of each $g \in W$ makes $r \mapsto T_r|_W \in \mathrm{End}(W)$ continuous. For $\delta > 0$, the Riemann integral $S_\delta := \frac{1}{\delta}\int_0^\delta T_s|_W\,ds$ tends to $I$ as $\delta \to 0^+$, so $S_\delta$ is invertible for some $\delta > 0$. From $T_r|_W S_\delta = \frac{1}{\delta}\int_r^{r+\delta} T_u|_W\,du$ and the Fundamental Theorem of Calculus, $r \mapsto T_r|_W$ is $C^1$, satisfies $\frac{d}{dr} T_r|_W = D T_r|_W$ with $D := \left.\frac{d}{dr}\right|_{r=0} T_r|_W \in \mathrm{End}(W)$, and hence $T_r|_W = \exp(rD)$ (making every $g \in W$ smooth with $g' = Dg$).

Complexifying to $W_{\mathbb{C}} = W + iW \subset C^\infty(\mathbb{R}, \mathbb{C})$ ($\dim_{\mathbb{C}} W_{\mathbb{C}} = d + 1$, closed under conjugation and $D$), let the characteristic polynomial of $D|_{W_{\mathbb{C}}}$ split over $\mathbb{C}$ as $\prod_{j=1}^r (\lambda - \lambda_j)^{k_j}$. Primary decomposition gives $W_{\mathbb{C}} = \bigoplus_{j=1}^r V_{\lambda_j}$ with $V_{\lambda_j} = \ker((D - \lambda_j I)^{k_j}|_{W_{\mathbb{C}}})$ of dimension $k_j$. Since $(D - \lambda I)^k g(x) = e^{\lambda x}(e^{-\lambda x} g(x))^{(k)}$, the full $C^\infty$ kernel of $(D - \lambda_j I)^{k_j}$ is $\{q(x)e^{\lambda_j x} : \deg q < k_j\}$, which also has dimension $k_j$, forcing equality. Conjugate symmetry of $W_{\mathbb{C}}$ pairs non-real eigenvalues $\alpha_j \pm i\omega_j$ ($\omega_j > 0$) with equal multiplicities; taking real parts yields (4.1), with $(0, 0)$ present because $1 \in W$ and $D(1) = 0$. Uniqueness follows from linear independence of the complex exponential-polynomial family $\{x^\ell e^{\lambda x}\}$ (or uniqueness of generalized eigenspaces of $D|_{W_{\mathbb{C}}}$). $\blacksquare$

### Theorem 2 (Complete Characterization under Finitely-Parameterized / Bounded-Support Weak Continuity)
Let $m \ge 1$ and $U : \mathcal{F} \to \mathbb{R}^m$. The following are equivalent:
- **(A)** $U$ is Bellman-closed and finitely-parameterized continuous.
- **(B)** $U$ is Bellman-closed and bounded-support weakly continuous.
- **(C)** There exist $0 \le d \le m$, linearly independent $1, f_1, \dots, f_d \in C^\infty(\mathbb{R})$ spanning a $(d+1)$-dimensional translation-invariant subspace $W \subset C^\infty(\mathbb{R})$ of the form (4.1), and an injection $\iota : Q \hookrightarrow \mathbb{R}^m$ on $Q := \mathrm{conv}(f(\mathbb{R})) \subseteq \mathbb{R}^d$ ($f = (f_1, \dots, f_d)^\top$) such that:
  1. For every compact $K \subset \mathbb{R}$, $\iota|_{\mathrm{conv}(f(K))} : \mathrm{conv}(f(K)) \to \mathbb{R}^m$ is continuous;
  2. $U(\nu) = \iota\!\left(\int f(x)\,d\nu(x)\right)$ for all $\nu \in \mathcal{F}$.

Moreover, under (C), there is a unique $(d+1)\times(d+1)$ real matrix $M$ with first row zero such that $\exp(rM) = \begin{pmatrix} 1 & 0 \\ b(r) & A(r) \end{pmatrix}$ and $q(\nu) := \int f\,d\nu$ satisfies the exact affine recursion
$$q\!\left(\sum_{i=1}^n p_i \tau_{r_i} \nu_i\right) = \sum_{i=1}^n p_i\bigl(A(r_i)\,q(\nu_i) + b(r_i)\bigr). \tag{4.2}$$

**Proof.**
**(B) $\implies$ (A).** Convergent inputs $(p^{(n)}, x^{(n)}) \to (p, x)$ in $\Delta_k \times \mathbb{R}^k$ have uniformly bounded supports and converge weakly against $C_b(\mathbb{R})$.

**(A) $\implies$ (C).**
*Step 1 (Linear quotient).* Since (A) implies mixture continuity, Lemma 4.2 gives $U = \iota \circ q$ for an affine map $q : \mathcal{F} \to A := \mathrm{Aff}(\mathcal{F})/I$ with $\mathrm{Aff}(Q) = A$ ($Q = q(\mathcal{F})$) and injection $\iota : Q \hookrightarrow \mathbb{R}^m$.

*Step 2 (Borsuk–Ulam dimension bound $d \le m$).* Suppose $\dim(A) \ge m + 1$. Pick $\nu_0, \dots, \nu_{m+1} \in \mathcal{F}$ whose images $v_j = q(\nu_j)$ are affinely independent. Writing $k := \sum_{j=0}^{m+1} |\mathrm{supp}(\nu_j)|$, the map $t \mapsto \sum_{j=0}^{m+1} t_j \nu_j$ from $\Delta_{m+2}$ to $\mathcal{F}$ factors continuously through $\Delta_k \times \mathbb{R}^k$, so $F(t) := U\!\left(\sum_{j=0}^{m+1} t_j \nu_j\right) = \iota\!\left(\sum_{j=0}^{m+1} t_j v_j\right)$ is a continuous injection $\Delta_{m+2} \hookrightarrow \mathbb{R}^m$. Embedding the cube boundary $\partial[-1, 1]^{m+1} \cong S^m$ affinely into the interior of $\Delta_{m+2}$ produces a continuous injection $\partial[-1, 1]^{m+1} \hookrightarrow \mathbb{R}^m$, contradicting the **Borsuk–Ulam theorem** (which guarantees $g(x) = g(-x)$ for every continuous $g : \partial[-1, 1]^{m+1} \to \mathbb{R}^m$; in `Solution.lean`, this is proved from first principles for every $m \ge 1$ via Kuhn triangulation of $\partial[-N, N]^{m+1}$, the combinatorial Ky Fan lemma, and a compactness limit as $N \to \infty$). Hence $d := \dim(A) \le m$.

*Step 3 (Integrand $f$ and translation invariance).* Identify $A \cong \mathbb{R}^d$ affinely and set $f(x) := q(\delta_x) \in \mathbb{R}^d$. Affinity gives $q(\nu) = \int f\,d\nu$ and $Q = \mathrm{conv}(f(\mathbb{R}))$. Because $\mathrm{Aff}(Q) = \mathbb{R}^d$, $1, f_1, \dots, f_d$ are linearly independent. Since $\tau_r(I) = I$, $\tau_r$ descends to an affine automorphism $L_r(v) = A(r)v + b(r)$ of $\mathbb{R}^d$, so $f(x + r) = A(r)f(x) + b(r)$ and $W := \mathrm{span}_{\mathbb{R}}(1, f_1, \dots, f_d)$ is translation-invariant.

*Step 4 (Ball-pushout continuity of $f$).* For $d = 0$, $f \equiv 0$. For $d \ge 1$, pick $\nu_0, \dots, \nu_d \in \mathcal{F}$ with affinely independent images $v_j = q(\nu_j)$ and set $K_0 := \mathrm{conv}(v_0, \dots, v_d) \subset Q$. By (A), $\iota|_{K_0}$ is a continuous bijection from compact $K_0$ into Hausdorff $\mathbb{R}^m$, hence a homeomorphism onto $\iota(K_0)$. Let $\bar{\nu} := \frac{1}{d+1}\sum_{j=0}^d \nu_j$ ($N := |\mathrm{supp}(\bar{\nu})|$), $c := q(\bar{\nu}) \in \mathrm{int}(K_0)$, and choose $\rho > 0$ with closed ball $B := \overline{B}(c, \rho) \subset \mathrm{int}(K_0)$. Let $x_n \to x_0$ in $\mathbb{R}$.
- *Local boundedness:* If $\|f(x_n) - c\| \to \infty$ along a subsequence, set $\lambda_n := \rho / \|f(x_n) - c\| \to 0^+$ and $\eta_n := (1-\lambda_n)\bar{\nu} + \lambda_n\delta_{x_n}$. By (A) on $\Delta_{N+1} \times \mathbb{R}^{N+1}$, $U(\eta_n) \to U(\bar{\nu}) = \iota(c)$, yet $q(\eta_n) = c + \lambda_n(f(x_n) - c) \in \partial B$ forces $U(\eta_n) \in \iota(\partial B)$, a compact set disjoint from $\iota(c)$, contradiction.
- *Continuity:* With $\|f(x_n) - c\|, \|f(x_0) - c\| \le M$, choose $\lambda := \min(\frac12, \frac{\rho}{2M}) \in (0, 1)$ so $c + \lambda(f(x_n) - c), c + \lambda(f(x_0) - c) \in B \subset K_0$. Applying (A) to $(1-\lambda)\bar{\nu} + \lambda\delta_{x_n}$ and composing with $(\iota|_{K_0})^{-1}$ gives $f(x_n) \to f(x_0)$.

Thus $W \subset C(\mathbb{R})$, and Lemma 4.3 yields (4.1) and $T_r|_W = \exp(r D|_W)$. Writing $\tilde{f}(x) := (1, f(x))^\top$ and $G(r) := \begin{pmatrix} 1 & 0 \\ b(r) & A(r) \end{pmatrix}$, $G(r)^\top$ represents $T_r|_W$ in the basis $(1, f_1, \dots, f_d)$, so $G(r) = \exp(rM)$ for the unique matrix $M = G'(0)$ (whose first row is zero).

*Step 5 (Compact-hull continuity of $\iota$).* For any compact $K \subset \mathbb{R}$, Carathéodory's theorem in $\mathbb{R}^d$ implies $\psi : \Delta_{d+1} \times K^{d+1} \to C_K := \mathrm{conv}(f(K))$, $\psi(p, x) = \sum_{i=1}^{d+1} p_i f(x_i)$, is a continuous surjection from a compact space onto a Hausdorff space, hence a quotient map. Since $\iota|_{C_K} \circ \psi = U \circ \pi_{d+1}|_{\Delta_{d+1} \times K^{d+1}}$ is continuous by (A), $\iota|_{C_K}$ is continuous.

**(C) $\implies$ (B) and (4.2).** Translation invariance of $W$ yields (4.2), and injectivity of $\iota$ yields $(\star)$. If $\nu_n \Rightarrow \nu$ weakly with $\mathrm{supp}(\nu_n) \subseteq [-R, R]$, then $\mathrm{supp}(\nu) \subseteq [-R, R]$. Clamping $f$ outside $[-R, R]$ gives $\tilde{f} \in C_b(\mathbb{R}, \mathbb{R}^d)$ agreeing with $f$ on $[-R, R]$, so $q(\nu_n) = \int \tilde{f}\,d\nu_n \to \int \tilde{f}\,d\nu = q(\nu)$ inside $\mathrm{conv}(f([-R, R]))$, and (C)(1) gives $U(\nu_n) \to U(\nu)$. $\blacksquare$

**Remark 4.4 (Boundary subtlety on $\partial Q$).** Condition (C)(1) implies Euclidean continuity of $\iota$ on $\mathrm{int}(Q)$ (every interior point lies in a simplex $\mathrm{conv}(v_0, \dots, v_d) \subseteq \mathrm{conv}(f([-R, R]))$) and on all of $Q$ whenever $Q = \mathrm{int}(Q)$ or $f$ is periodic of some period $P > 0$. When $f(\mathbb{R})$ is non-closed (e.g., incommensurable frequencies winding densely on $\mathbb{T}^2 \subset \partial Q$), Euclidean continuity on all of $Q$ is strictly stronger than (C)(1), making (C)(1) exact.

---

## 5. Theorems 3A and 3B: Weak Continuity and Wasserstein-$p$ Continuity

Recall the $p$-Wasserstein distance ($1 \le p < \infty$) on $\mathcal{F}$,
$$W_p(\nu, \mu) := \inf_{\gamma \in \Pi(\nu, \mu)} \left(\iint |x - y|^p\,d\gamma(x, y)\right)^{1/p},$$
where every coupling $\gamma \in \Pi(\nu, \mu)$ of finitely supported laws is automatically finitely supported on $\mathrm{supp}(\nu) \times \mathrm{supp}(\mu)$.

### Theorem 3A (Weakly Continuous Bellman-Closed Maps)
Let $m \ge 1$ and $U : \mathcal{F} \to \mathbb{R}^m$. Then $U$ is Bellman-closed and weakly continuous (against $C_b(\mathbb{R})$) if and only if $U(\nu) = \iota\!\left(\int f\,d\nu\right)$ as in Theorem 2(C), where:
1. $d = 2r \le m$ is **even** ($0 \le r \le \lfloor m/2 \rfloor$), and there exist distinct $\omega_1, \dots, \omega_r > 0$ such that
   $$W = \mathrm{span}_{\mathbb{R}}\{1, f_1, \dots, f_d\} = \mathrm{span}_{\mathbb{R}}\bigl\{1,\ \cos(\omega_1 x),\ \sin(\omega_1 x),\ \dots,\ \cos(\omega_r x),\ \sin(\omega_r x)\bigr\}; \tag{5.1}$$
2. $\iota : Q = \mathrm{conv}(f(\mathbb{R})) \hookrightarrow \mathbb{R}^m$ is injective and continuous in the quotient topology on $Q$ induced by $q : (\mathcal{F}, \text{weak}) \to Q$.

**Corollary 3A.1.** For $m = 1$, every weakly continuous Bellman-closed map $U : \mathcal{F} \to \mathbb{R}$ is **constant**.

**Proof.**
$(\Leftarrow)$ If $W$ has form (5.1), then $f \in C_b(\mathbb{R}, \mathbb{R}^d)$, so $q : \mathcal{F} \to Q$ is weakly continuous and satisfies (4.2); composing with quotient-continuous injective $\iota$ gives weak continuity and $(\star)$.

$(\Rightarrow)$ Theorem 2 gives $U = \iota \circ q$ with $W$ of form (4.1). Suppose $d \ge 1$ and $f(\mathbb{R})$ is unbounded; pick $x_n$ with $\|f(x_n) - c\| \to \infty$ (with $K_0, \bar{\nu}, c, B = \overline{B}(c, \rho)$ from Theorem 2). Put $\lambda_n := \rho / \|f(x_n) - c\| \to 0^+$ and $\eta_n := (1-\lambda_n)\bar{\nu} + \lambda_n \delta_{x_n}$. For every $\phi \in C_b(\mathbb{R})$, $|\int \phi\,d\eta_n - \int \phi\,d\bar{\nu}| \le 2\lambda_n \|\phi\|_\infty \to 0$, so $\eta_n \Rightarrow \bar{\nu}$ weakly and $U(\eta_n) \to \iota(c)$, contradicting $U(\eta_n) \in \iota(\partial B)$. Thus every $g \in W$ is bounded, ruling out all blocks in (4.1) with $\alpha_j \ne 0$ or $k_j \ge 2$ and forcing (5.1) with $d = 2r \le m$. Quotient continuity of $\iota$ follows from weak continuity of $U = \iota \circ q$. At $m = 1$, $2r \le 1 \implies r = d = 0$, so $U$ is constant. $\blacksquare$

### Theorem 3B (Wasserstein-$p$ Continuous Bellman-Closed Maps, $1 \le p < \infty$)
Let $m \ge 1$, $1 \le p < \infty$, and $U : \mathcal{F} \to \mathbb{R}^m$. Then $U$ is Bellman-closed and $W_p$-continuous on $\mathcal{F}$ if and only if $U(\nu) = \iota\!\left(\int f\,d\nu\right)$ as in Theorem 2(C), where:
1. $0 \le d \le m$, and every Jordan block in (4.1) has $\alpha_j = 0$ and multiplicity $k_j \le \lfloor p \rfloor + 1$ (polynomial degree $\le \lfloor p \rfloor$);
2. $\iota : Q = \mathrm{conv}(f(\mathbb{R})) \hookrightarrow \mathbb{R}^m$ is injective and continuous in the quotient topology induced by $q : (\mathcal{F}, W_p) \to Q$ (for which Euclidean continuity on $Q$ is sufficient).

**Corollary 3B.1.** For $m = 1$ and **any** $1 \le p < \infty$, a $W_p$-continuous map $U : \mathcal{F} \to \mathbb{R}$ is Bellman-closed if and only if either $U$ is constant or $U(\nu) = \iota\!\left(\int x\,d\nu(x)\right)$ for a continuous strictly monotone $\iota : \mathbb{R} \to \mathbb{R}$.

**Proof.**
If $(p^{(n)}, x^{(n)}) \to (p, x)$ in $\Delta_k \times \mathbb{R}^k$ with $|x_i^{(n)}| \le R$, matching diagonal mass $\min(p_i^{(n)}, p_i)$ and coupling residual mass within $[-R, R]$ gives $W_p(\pi_k(p^{(n)}, x^{(n)}), \pi_k(p, x))^p \le \sum_i |x_i^{(n)} - x_i|^p + (2R)^p \sum_i |p_i^{(n)} - p_i| \to 0$. Hence $W_p$-continuity implies finitely-parameterized continuity.

$(\Rightarrow)$ Theorem 2 yields $U = \iota \circ q$ and (4.1). If $\|f(x)\| \ne O(1 + |x|^p)$, pick $|x_n| \to \infty$ with $\|f(x_n) - c\| / |x_n|^p \to \infty$, $\lambda_n := \rho / \|f(x_n) - c\|$, and $\eta_n := (1-\lambda_n)\bar{\nu} + \lambda_n \delta_{x_n}$. Then $\lambda_n |x_n|^p \to 0$, so coupling $(1-\lambda_n)\bar{\nu}$ identically and $\lambda_n\delta_{x_n}$ to $\lambda_n\bar{\nu}$ gives $W_p(\eta_n, \bar{\nu})^p \le \lambda_n \cdot 2^p(|x_n|^p + \int |y|^p\,d\bar{\nu}(y)) \to 0$. Thus $U(\eta_n) \to \iota(c)$, contradicting $U(\eta_n) \in \iota(\partial B)$. Hence every $g \in W$ satisfies $|g(x)| = O(1 + |x|^p)$, which rules out $\alpha_j \ne 0$ and $k_j \ge \lfloor p \rfloor + 2$.

$(\Leftarrow)$ If $g \in C(\mathbb{R})$ satisfies $|g(x)| \le C(1 + |x|^p)$ and $\mathrm{supp}(\nu) \subseteq [-R_0, R_0]$, then for any $\varepsilon > 0$, uniform continuity of $g$ on $[-(R_0+1), R_0+1]$ gives $\delta \in (0, 1)$ with $|g(x) - g(y)| \le \varepsilon$ whenever $|y| \le R_0$ and $|x - y| \le \delta$, while for $|x - y| > \delta$ we have $|g(x) - g(y)| \le C' |x - y|^p$. Integrating over nearly optimal couplings $\gamma_n \in \Pi(\nu_n, \nu)$ shows $\int g\,d\nu_n \to \int g\,d\nu$ as $W_p(\nu_n, \nu) \to 0$. Thus $q$ is $W_p$-continuous (yielding sufficiency of Euclidean continuity of $\iota$ on $Q$ as well as quotient continuity).

For Corollary 3B.1, $m = 1$ forces $d \le 1$, no $\omega_j > 0$ block (which would require $\dim W \ge 3$), $\alpha_0 = 0$, and $k_0 \le d + 1 \le 2$ (forbidding $x^2 \in W$ even for $p \ge 2$). Thus $d = 0$ (constant) or $W = \mathrm{span}\{1, x\}$, where $W_p(\delta_{x_n}, \delta_{x_0}) = |x_n - x_0|$ makes $\iota : \mathbb{R} \to \mathbb{R}$ continuous and injective, hence strictly monotone. $\blacksquare$

---

## 6. Theorem 4: Five-Family Scalar Dichotomy under Open-Simplex Continuity

A map $U : \mathcal{F} \to \mathbb{R}^m$ is **open-simplex continuous** if $U \circ \pi_k|_{\Delta^\circ_k \times \mathbb{R}^k} : \Delta^\circ_k \times \mathbb{R}^k \to \mathbb{R}^m$ is continuous for every $k \ge 1$.

### Lemma 6.1 (Dense Positive Combinations of Incommensurable Reals)
If $a, b > 0$ and $a/b \notin \mathbb{Q}$, then $S_+ := \{m a - n b : m, n \in \mathbb{Z}_{\ge 1}\}$ is dense in $\mathbb{R}$.

**Proof.**
Given $\varepsilon \in (0, \min(a, b))$, set $N := \lceil b / \varepsilon \rceil \ge 1$. The $N + 1$ remainders $t_k := k a - \lfloor k a / b \rfloor b \in [0, b)$ ($1 \le k \le N + 1$) are pairwise distinct since $a/b \notin \mathbb{Q}$, so by the Pigeonhole Principle two satisfy $0 < |t_k - t_j| < \varepsilon$ ($j < k$). Setting $m_0 := k - j \ge 1$ and $n_0 := \lfloor k a / b \rfloor - \lfloor j a / b \rfloor$, we have $\delta := t_k - t_j = m_0 a - n_0 b$ with $n_0 b = m_0 a - \delta > a - \varepsilon > 0$, so $n_0 \ge 1$ and $\delta \in S_+$. If $\delta > 0$, take $\delta_+ := \delta$ and $M := \lfloor b/\delta_+ \rfloor \ge 1$, giving $\delta_- := M\delta_+ - b \in S_+ \cap (-\varepsilon, 0)$; symmetrically if $\delta < 0$, take $\delta_- := \delta$ and $M := \lfloor a/(-\delta_-) \rfloor \ge 1$, giving $\delta_+ := a + M\delta_- \in S_+ \cap (0, \varepsilon)$. Positive integer multiples of $\delta_+$ and $\delta_-$ lie in $S_+$ and meet every interval of length $2\varepsilon$. $\blacksquare$

### Theorem 4 (Complete Scalar Open-Simplex-Continuous Classification)
Let $U : \mathcal{F} \to \mathbb{R}$ ($m = 1$) be open-simplex continuous. Then $U$ is Bellman-closed if and only if $U$ belongs to one of the following **five families**:
1. **Constant:** $U(\nu) \equiv c$ ($c \in \mathbb{R}$);
2. **Expected return (mean):** $U(\nu) = \iota\!\left(\int x\,d\nu(x)\right)$;
3. **Entropic risk:** $U(\nu) = \iota\!\left(\frac{1}{\alpha}\log \int e^{\alpha x}\,d\nu(x)\right)$ for some $\alpha \in \mathbb{R} \setminus \{0\}$;
4. **Worst-case return:** $U(\nu) = \iota(\min\mathrm{supp}(\nu))$;
5. **Best-case return:** $U(\nu) = \iota(\max\mathrm{supp}(\nu))$;

where in (2)–(5), $\iota : \mathbb{R} \to \mathbb{R}$ is continuous and strictly monotone.

**Proof.**
$(\Leftarrow)$ Each family has an explicit Bellman update on $U(\mathcal{F})^n$ (taking $\min_{i : p_i > 0}$ and $\max_{i : p_i > 0}$ in (4)–(5)), and on $\Delta^\circ_k \times \mathbb{R}^k$ all weights are strictly positive so $\mathrm{supp}(\pi_k(p, x)) = \{x_1, \dots, x_k\}$, making all five families open-simplex continuous.

$(\Rightarrow)$ Let $\mathcal{B}_U = (S, \gamma, \{T_r\}, \{A_s\}, \{\varphi_{t,s}\}, \{L_{r,s}\}, p_0)$ be the canonical bundle of $U$ (Theorem 1), with $U = \iota \circ q_{\mathcal{B}_U}$.

*Step 1 ($\dim A_s \le 1$ for all $s \in S$).* If $\dim A_s \ge 2$, choose $\nu_0, \nu_1, \nu_2 \in \mathcal{F}_s$ with affinely independent images $v_0, v_1, v_2 \in Q_s$. Then $(t_0, t_1, t_2) \mapsto U(\sum_{j=0}^2 t_j\nu_j)$ embeds $\Delta^\circ_3$ (and hence a circle $S^1 \subset \Delta^\circ_3$) continuously and injectively into $\mathbb{R}$, impossible by the Intermediate Value Theorem.

**Case A: $\exists s \in S$ with $\dim A_s = 1$.**
- *Step A1:* For any $s'$ with $\dim A_{s'} = 1$, identifying $A_{s'} \cong \mathbb{R}$, convexity and radial openness make $Q_{s'}$ a nonempty open interval, and open-simplex continuity along segments in $\mathcal{F}_{s'}$ makes $\iota(s', \cdot) : Q_{s'} \to \mathbb{R}$ continuous and injective, hence a homeomorphism onto an open interval $J_{s'} \subseteq \mathbb{R}$.
- *Step A2:* Because $L_{r,s}$ is an affine isomorphism, every $s'$ in the orbit $\mathrm{Orb}(s) = \{T_r(s) : r \in \mathbb{R}\}$ has $\dim A_{s'} = 1$, and the open intervals $\{J_{s'}\}_{s' \in \mathrm{Orb}(s)}$ are pairwise disjoint. Fixing $\bar{\nu} \in \mathcal{F}_s$ ($N := |\mathrm{supp}(\bar{\nu})|$), $\phi(r) := U(\tau_r\bar{\nu})$ is continuous on $\mathbb{R}$ with $\phi(r) \in J_{T_r(s)}$, so $\{E_{s'} := \phi^{-1}(J_{s'})\}$ is an open partition of connected $\mathbb{R}$ with $0 \in E_s$. Hence $T_r(s) = s$ for all $r \in \mathbb{R}$. Picking $x_0 \in \mathrm{supp}(\bar{\nu})$, every $x \in \mathbb{R}$ satisfies $\gamma(\{x\}) = T_{x-x_0}(\gamma(\{x_0\})) \le T_{x-x_0}(s) = s$, so $D_s = \mathbb{R}$ and $s =: \top$ is the maximum element of $S$.
- *Step A3:* Identifying $A_\top \cong \mathbb{R}$ with $c = q_2(\bar{\nu})$, for every $x \in \mathbb{R}$ we have $\frac12\bar{\nu} + \frac12\delta_x \in \mathcal{F}_\top$ and $x \mapsto U(\frac12\bar{\nu} + \frac12\delta_x) = \iota(\top, \frac12 c + \frac12 g_\top(x))$ is continuous; composing with $\iota(\top, \cdot)^{-1}$ yields $g_\top \in C(\mathbb{R})$. Since $W = \mathrm{span}_{\mathbb{R}}(1, g_\top)$ is $2$-dimensional and translation-invariant, Lemma 4.3 forces (up to affine change of coordinates on $A_\top$) either $g_\top(x) = x$ (with $Q_\top = \mathbb{R}$) or $g_\top(x) = e^{\alpha x}$, $\alpha \ne 0$ (with $Q_\top = (0, \infty)$).
- *Step A4:* Set $O_N := \{(p, x) \in \Delta^\circ_N \times \mathbb{R}^N : \pi_N(p, x) \in \mathcal{F}_\top\} = (U \circ \pi_N|_{\Delta^\circ_N \times \mathbb{R}^N})^{-1}(J_\top)$, which is open and nonempty ($\bar{\nu} \in \mathcal{F}_\top$). If $(p^{(n)}, x^{(n)}) \in O_N \to (p, x) \in \Delta^\circ_N \times \mathbb{R}^N$, then $y_n := \sum_i p_i^{(n)} g_\top(x_i^{(n)}) \to y := \sum_i p_i g_\top(x_i) \in \mathrm{conv}(g_\top(\mathbb{R})) = Q_\top$, so $U(\pi_N(p, x)) = \lim \iota(\top, y_n) = \iota(\top, y) \in J_\top$, showing $O_N$ is closed. Connectedness of $\Delta^\circ_N \times \mathbb{R}^N$ gives $O_N = \Delta^\circ_N \times \mathbb{R}^N$, so $\delta_x = \pi_N((1/N, \dots, 1/N); x, \dots, x) \in \mathcal{F}_\top$ for all $x \in \mathbb{R}$, collapsing $S = \{\top\}$ and yielding family (2) or (3).

**Case B: $\dim A_s = 0$ for every $s \in S$.**
Every fiber $Q_s$ is a singleton, so $U(\nu) = H(\mathrm{supp}(\nu))$ for a translation-invariant join-semilattice congruence $\sim_H$ on $\mathcal{P}_{\mathrm{fin}}^*(\mathbb{R})$, and $h_k(x_1, \dots, x_k) := H(\{x_1, \dots, x_k\}) = U(\frac1k\sum_{i=1}^k \delta_{x_i})$ is continuous on $\mathbb{R}^k$.
- *Step B1:* $G := \{r \in \mathbb{R} : h_1(r) = h_1(0)\}$ is a closed additive subgroup of $\mathbb{R}$, hence $\mathbb{R}$, $c\mathbb{Z}$ ($c > 0$), or $\{0\}$. If $G = \mathbb{R}$, congruence induction gives $H(\{x_1, \dots, x_k\}) = H(\{0\})$ (family (1)). If $G = c\mathbb{Z}$, $h_1$ descends to a continuous injection $\mathbb{R}/c\mathbb{Z} \hookrightarrow \mathbb{R}$, impossible by IVT. Hence $G = \{0\}$ and $h_1$ is strictly monotone; replacing $U$ by $-U$ if needed, assume $h_1$ is strictly increasing with open interval image $J = (L, R)$.
- *Step B2:* The dominance set $P := \{r \in \mathbb{R} : h_2(0, r) = h_1(r)\} = \{r \in \mathbb{R} : \{0\} \le_S \{r\}\}$ is a closed additive subsemigroup containing $0$ with $P \cap (-P) = \{0\}$. If $P$ contained both $a > 0$ and $-b < 0$, then either $a/b = p/q \in \mathbb{Q}_{>0}$ (giving $\pm q a \in P$, contradicting $P \cap (-P) = \{0\}$) or $a/b \notin \mathbb{Q}$ (making $P = \mathbb{R}$ by Lemma 6.1 and closedness, again contradiction). Hence $P \subseteq [0, \infty)$ or $P \subseteq (-\infty, 0]$.
- *Step B3:* Assume $P \subseteq [0, \infty)$. Whenever $a < b$ and $h_2(a, b) = h_1(z)$, we have $z - b \in P \subseteq [0, \infty)$, so $h_2(a, b) \ge h_1(b)$. This forces $h_2(a, b) \ge h_1(b)$ for all $a < b$ (if $h_2(a, b) < h_1(b)$, then $h_2(a, b) \le L < h_1(a) = h_2(a, a)$, so IVT along $t \mapsto h_2(a, t)$ yields $t \in (a, b)$ with $h_2(a, t) \in (L, h_1(a)) \subset J$ and $h_2(a, t) < h_1(t)$, contradiction). If $h_2(a, b) > h_1(b)$ for some $a < b$, pick $\delta > 0$ with $h_1(b + \delta) < h_2(a, b)$; for every $c \in (b, b + \delta)$, IVT on $t \mapsto h_2(t, b)$ over $[a, b]$ yields $t_0 \in (a, b)$ with $h_2(t_0, b) = h_1(c)$, forcing $c - b \in P$. Thus $(0, \delta) \subseteq P$, hence $P = [0, \infty)$ by additivity, giving $h_2(a, b) = h_1(b)$, contradiction. Therefore $h_2(a, b) = h_1(\max(a, b))$, and congruence induction yields $H(A) = h_1(\max A)$ (family (5)). If $P \subseteq (-\infty, 0]$, applying the previous case to $\widetilde{U}(\nu) := -U((-\mathrm{id})_*\nu)$ yields $H(A) = h_1(\min A)$ (family (4)). $\blacksquare$

---

## 7. New Closed-Form Vector Families ($m \ge 2$) and Synthesis with Prior Work

For $m \ge 2$, closed-form and even open-simplex-continuous Bellman-closed statistics strictly escape both exponential polynomials and support extremes, demonstrating why the full non-constant-fiber bundle structure of Theorem 1 is indispensable.

1. **Bottom-$k$ atoms and exact probabilities ($m = 2k$, Example 7.1).** Let $a_1 < \dots < a_r$ ($r = \min(k, |\mathrm{supp}(\nu)|)$) be the $r$ smallest support points of $\nu$ with weights $w_j = \nu(a_j) > 0$, padded to length $k$ by $(a_r, 0)$. For $k = 1$ ($m = 2$), $U_{\mathrm{bot},1}(\nu) = (\min\mathrm{supp}(\nu),\ \nu(\min\mathrm{supp}(\nu)))$ tracks both the worst-case return and the exact probability of hitting it, with closed-form update
   $$a = \min_{i : p_i > 0} (a_i + r_i), \qquad w = \sum_{i : p_i > 0,\ a_i + r_i = a} p_i w_i.$$
   For general $k \ge 1$, aggregating $\sum_{i : p_i > 0} p_i \sum_{j=1}^k w_{i,j} \delta_{a_{i,j} + r_i}$ and retaining its $k$ smallest atoms is exact. Because atom mass jumps when distinct atoms coalesce ($\frac12\delta_0 + \frac12\delta_\varepsilon \to \delta_0$), $U_{\mathrm{bot},1}$ is Bellman-closed yet fails open-simplex continuity.

2. **Periodic arc-envelope ($m = 2$, Example 7.2, open-simplex continuous).** Fix $T > 0$ and $\theta \in (0, T/2]$. For nonempty finite $A \subset \mathbb{R}$, if $A \bmod T$ fits inside a closed arc of length $< \theta$ on $\mathbb{R}/T\mathbb{Z}$, the intersection of all such arcs is a unique minimal closed arc $[a, a + L] \bmod T$ of length $L \in [0, \theta)$ (since $\theta \le T/2$, two such arcs cannot cover the circle); otherwise set $K_{T,\theta}(A) := \mathbb{R}/T\mathbb{Z}$. Define
   $$U_{T,\theta}(\nu) := \begin{cases} \left(1 - \dfrac{L}{\theta}\right)\!\left(\cos\dfrac{2\pi(a + L/2)}{T},\ \sin\dfrac{2\pi(a + L/2)}{T}\right), & K_{T,\theta}(\mathrm{supp}(\nu)) = [a, a + L], \\ (0, 0), & K_{T,\theta}(\mathrm{supp}(\nu)) = \mathbb{R}/T\mathbb{Z}. \end{cases}$$
   Because $K_{T,\theta}$ is a translation-invariant join-semilattice congruence and $U_{T,\theta}$ recovers $[a, a + L] \bmod T$ uniquely whenever $U_{T,\theta} \ne (0, 0)$, $U_{T,\theta}$ is Bellman-closed; as $L \to \theta^-$, the radial factor $1 - L/\theta \to 0$ glues continuously to $(0, 0)$, making $U_{T,\theta}$ **open-simplex continuous** (and $W_\infty$-continuous).

3. **Diameter-truncated range ($m = 2$, Example 7.3(1)) and fiber-dropping hybrid moments ($m = 4$, Example 7.3(2), open-simplex continuous).** Fix $\theta > 0$ and write $a := \min\mathrm{supp}(\nu)$, $b := \max\mathrm{supp}(\nu)$, $L := b - a$, $m_1 := \int x\,d\nu$, $m_2 := \int x^2\,d\nu$. Both
   $$U_\theta(\nu) := \bigl((\theta - L)_+,\ (\theta - L)_+ \arctan(a)\bigr) \in \mathbb{R}^2$$
   and
   $$U_{\mathrm{hyb}}(\nu) := \bigl(m_1,\ (\theta - L)_+,\ (\theta - L)_+ \arctan(a),\ (\theta - L)_+ \arctan(m_2)\bigr) \in \mathbb{R}^4$$
   are Bellman-closed and open-simplex continuous with explicit elementary closed-form updates. In the canonical bundle $\mathcal{B}_{U_{\mathrm{hyb}}}$ of Theorem 1:
   - singleton strata $[a, a]$ have fiber dimension $0$;
   - 2-point boundary strata $\{a, b\}$ ($0 < b - a < \theta$, where $m_2 = (a+b)m_1 - ab$ is forced by $m_1$) have fiber dimension $1$;
   - interior short-range strata ($0 < b - a < \theta$, $|\mathrm{supp}(\nu)| \ge 3$) have fiber dimension **$2$** ($W = \mathrm{span}\{1, x, x^2\}|_{[a,b]}$);
   - the collapsed top stratum $\top$ ($b - a \ge \theta$) has fiber dimension **$1$** ($W_\top = \mathrm{span}\{1, x\}$), with transition map $\varphi(m_1, m_2) = m_1$.
   Thus even an open-simplex-continuous, closed-form Bellman-closed vector statistic genuinely exhibits a canonical fiber-dimension drop $2 \to 1$.

### Synthesis with Prior Progress (E1–E4)
- **Marthe (2026, E1):** Support extremes $\min\mathrm{supp}$ and $\max\mathrm{supp}$ are the pure-semilattice ($\dim A_s = 0$) special cases of Theorem 1 and families (4)–(5) of Theorem 4.
- **Rowland et al. (2019, E2) & Garivier (2026, E3):** Continuous expected-utility vectors correspond to the affine ($\iota = \mathrm{id}$) special case of Theorem 2. Theorem 2 removes the expected-utility assumption entirely via mixture continuity and Borsuk–Ulam.
- **Bringas Miranda, Garivier, and Cappé (2026, E4):** Support endpoints plus normalized moments $(a, b, \tilde{m}_1, \dots, \tilde{m}_K)$ are an undiscounted instance of Theorem 1 with base $S = \{[a, b] : a \le b\}$, $W_{[a,b]} = \mathrm{span}\{1, x, \dots, x^K\}|_{[a,b]}$, and fiberwise normalization $\iota$.
