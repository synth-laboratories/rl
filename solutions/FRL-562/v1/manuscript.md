# Strong NP-Completeness and Inapproximability of the Farthest Compatible Reward Score in Inverse Reinforcement Learning

**No** (assuming $\mathrm{P} \neq \mathrm{NP}$). Deciding whether the farthest compatible reward score
$$s_{\max}(\pi, c) := \max_{\theta \in K(\pi) :\, \|\theta\|_D = 1} \|\theta - c\|_D$$
meets a rational threshold $b \in [0, 2]$ on promised finite tabular discounted Markov decision processes is **strongly $\mathrm{NP}$-complete**. Consequently, a deterministic polynomial-time algorithm deciding $s_{\max}(\pi, c) \ge b$ on every promised input (with feature dimension $d$ part of the input) exists **if and only if $\mathrm{P} = \mathrm{NP}$**. Moreover, unless $\mathrm{P} = \mathrm{NP}$, the optimization problem of computing $s_{\max}(\pi, c)$ admits neither an FPTAS nor a PTAS.

Every finite-dimensional MDP, algebraic, polyhedral, and reduction theorem in Sections 1–6 (Bellman characterization over history-dependent randomized policies, rank-1 reset MDP closed forms, the explicit rational 3-SAT reduction with strong-$\mathrm{NP}$ numerator/denominator bounds, Claims 1–3, completeness, sharp unsatisfiability gaps $1 - \frac{2}{3N}$ and $1 - \frac{2}{N}$, self-contained rational Fourier–Motzkin attainment in $[0, 2] \cap \mathbb{Q}$, real and rational policy-triple LP equivalence, exact LP dimensions and constant-$|\mathcal{S}|$ policy-triple count, and the 3SAT(5) constant-gap inapproximability bound $1 - \frac{\varepsilon_0}{30}$) is formally verified in standalone Lean 4.24.0 (`Solution.lean`, 5 certified targets, standard axioms only); see [the correspondence audit](review/scope.md).

---

## 1. Exact Problem Statement and Main Results

We follow the frozen specification of FRL-562 (Revision 1, Edition 2026.21), derived from Section 6 (discussion of computational complexity, p. 7) and Section 4.3 (pp. 4–5) of Yuhan Chi, *Calibrating What Behavior Can Identify: Conformal Reward Sets for Inverse Reinforcement Learning* (NeurIPS 2026 Workshop on Physical Understanding for Decision-Making, accepted manuscript, September/December 2026; post-acceptance author revision, October 2026, Section 6, p. 8, and Appendix D, pp. 14–16).

### 1.1. Model and Decision Problem

Let a finite tabular discounted Markov Decision Process (MDP) be specified by:
- a finite nonempty state space $\mathcal{S}$ of cardinality $S = |\mathcal{S}| \ge 1$ and a finite nonempty action space $\mathcal{A}$ of cardinality $A = |\mathcal{A}| \ge 1$,
- rational transition probabilities $P(s' \mid s, a) \in \mathbb{Q}_{\ge 0}$ satisfying $\sum_{s' \in \mathcal{S}} P(s' \mid s, a) = 1$ for every $(s, a) \in \mathcal{S} \times \mathcal{A}$,
- a rational initial-state distribution $\mu \in \mathbb{Q}_{\ge 0}^{\mathcal{S}}$ satisfying $\sum_{s \in \mathcal{S}} \mu(s) = 1$,
- a rational discount factor $\beta \in [0, 1) \cap \mathbb{Q}$, and
- a rational feature map $\phi : \mathcal{S} \times \mathcal{A} \to \mathbb{Q}^d$, with feature dimension $d \in \mathbb{Z}_{\ge 1}$ supplied as part of the input.

For any real coefficient vector $\theta \in \mathbb{R}^d$, define the linear reward function $r_\theta(s, a) := \phi(s, a)^\top \theta$. For any policy $\sigma$ (allowing all history-dependent randomized policies $\Sigma_{\mathrm{HR}}$; Lemma 1 proves policy-class invariance with deterministic stationary policies $\Pi_{\det}$), define the expected discounted return from state $s$ and from initial distribution $\mu$ by
$$V_\theta^\sigma(s) := \mathbb{E}_\sigma\!\left[\sum_{t=0}^{\infty} \beta^t\, r_\theta(S_t, A_t) \;\middle|\; S_0 = s\right], \qquad J_\theta(\sigma) := \sum_{s \in \mathcal{S}} \mu(s)\, V_\theta^\sigma(s).$$
Define the **policy-return span seminorm**
$$\|\theta\|_D := \max_{\sigma} J_\theta(\sigma) - \min_{\sigma} J_\theta(\sigma).$$
Notice that the reward directions that add the same value to every policy (for instance constant rewards or potential-based reward shaping with respect to the supplied initial distribution $\mu$) have zero span, and all policy comparisons in the objective share the supplied initial distribution $\mu$.

An input instance additionally specifies:
- a complete deterministic stationary expert policy $\pi : \mathcal{S} \to \mathcal{A}$,
- a rational center $c \in \mathbb{Q}^d$ satisfying $\|c\|_D = 1$ (where $c$ need not make $\pi$ optimal), and
- a rational threshold $b \in [0, 2] \cap \mathbb{Q}$,

with all rational tables, policy, dimension $d$, center $c$, and threshold $b$ encoded in binary. Let
$$K(\pi) := \bigl\{\theta \in \mathbb{R}^d : V_\theta^\pi(s) \ge V_\theta^\sigma(s) \text{ for all } s \in \mathcal{S} \text{ and all policies } \sigma\bigr\}$$
be the **compatible reward cone** of parameter vectors for which $\pi$ is optimal from every state (with ties permitted). Every valid instance is **promised** to satisfy $\|c\|_D = 1$ and the existence of at least one vector $\theta_0 \in K(\pi)$ with $\|\theta_0\|_D > 0$. (Note that $\|c\|_D = 1$ automatically forces $d \ge 1$ and $|\mathcal{A}| \ge 2$.)

**Decision Problem ($\mathrm{FCS}$ — Farthest Compatible Reward Score).**
Given a promised binary input $I = (\mathcal{S}, \mathcal{A}, P, \mu, \beta, d, \phi, \pi, c, b)$, decide deterministically and exactly whether
$$s_{\max}(\pi, c) := \max_{\theta \in K(\pi) :\, \|\theta\|_D = 1} \|\theta - c\|_D \;\ge\; b,$$
where equality counts as **YES**.

---

### 1.2. Main Theorems

**Theorem 1 (Strong $\mathrm{NP}$-Hardness via Explicit Reduction from 3-SAT).**
*Fix any rational discount factor $\beta \in [0, 1) \cap \mathbb{Q}$ (including $\beta = 0$). There exists a deterministic polynomial-time Karp reduction that maps any 3-CNF Boolean formula $\Phi$ with $k \ge 1$ variables and $m \ge 1$ clauses in which every variable occurs in at least one clause (so $k \le 3m$; arbitrary 3-CNF formulas reduce to this standard form in linear time by deleting unused variables) to a valid promised instance $I_\beta(\Phi)$ of $\mathrm{FCS}$ satisfying:*
1. *$|\mathcal{S}| = 2N$ states where $N := 1 + k + 2m \le 6m$, $|\mathcal{A}| = 2$ actions, and feature dimension $d := 2 + k + m \le 4m + 2$;*
2. *strictly positive uniform initial distribution $\mu(s) = \frac{1}{2N}$ and strictly positive i.i.d. uniform transition kernel $P(s' \mid s, a) = \frac{1}{2N}$ for all $s, s' \in \mathcal{S}$ and $a \in \mathcal{A}$ (when $\beta = 0$, deterministic self-loops $P(s' \mid s, a) = \mathbf{1}[s' = s]$ work identically);*
3. *all rational numerators and denominators have magnitude $O(N)$ (and for $\beta = 0$ with standard distinct-variable 3-SAT clauses, every entry of $\phi(s, a)$ lies in $\{-1, 0, +1\}$);*
4. *the span seminorm $\|\cdot\|_D$ is a genuine norm on $\mathbb{R}^d$ (trivial zero-span subspace $\{0\}$);*
5. *the center $c = e_1 \in \mathbb{Q}^d$ satisfies $\|c\|_D = 1$ and lies strictly in the interior of $K(\pi)$ (in particular, $\pi$ is strictly optimal at every state under $c$);*
6. *the threshold is $b = 1 \in [0, 2] \cap \mathbb{Q}$; and*
7. *the farthest compatible reward score satisfies:*
   - *if $\Phi$ is satisfiable, then $s_{\max}(\pi, c) = 1 \ge b$;*
   - *if $\Phi$ is unsatisfiable, then $s_{\max}(\pi, c) \le 1 - \frac{2}{3N} < 1 = b$; moreover, if every clause of $\Phi$ contains three distinct variables, then $s_{\max}(\pi, c) \le 1 - \frac{2}{N}$.*

*In particular, $\mathrm{FCS}$ is **strongly $\mathrm{NP}$-hard** even under every simultaneous restriction above.*

**Theorem 2 (Attainment, Rationality, and Membership in $\mathrm{NP}$).**
*On every promised instance $I$ of $\mathrm{FCS}$, the maximum $s_{\max}(\pi, c)$ is attained at some rational vector $\theta^* \in K(\pi) \cap \mathbb{Q}^d$ with $\|\theta^*\|_D = 1$, and $s_{\max}(\pi, c) \in [0, 2] \cap \mathbb{Q}$. Moreover, $\mathrm{FCS} \in \mathrm{NP}$.*

**Corollary 3 (Exact Complexity Resolution of FRL-562).**
*The promise decision problem $\mathrm{FCS}$ is **strongly $\mathrm{NP}$-complete**. A deterministic algorithm deciding $s_{\max}(\pi, c) \ge b$ on every promised input in time polynomial in its total bit length exists **if and only if $\mathrm{P} = \mathrm{NP}$**. Assuming $\mathrm{P} \neq \mathrm{NP}$, the answer to FRL-562 is **NO**.*

**Corollary 4 (Strong Inapproximability: No FPTAS and No PTAS).**
1. *(No FPTAS, elementary from 3-SAT.)* Unless $\mathrm{P} = \mathrm{NP}$, no deterministic polynomial-time algorithm can approximate the optimization value $s_{\max}(\pi, c)$ to additive or multiplicative error strictly less than $\frac{1}{N} = \Omega(|\mathcal{S}|^{-1})$, even on the restricted instances of Theorem 1.
2. *(No PTAS, from bounded-occurrence 3SAT(5).)* Applying the identical reduction of Theorem 1 to 3SAT(5) instances shows that there exists an absolute constant $\delta_0 > 0$ such that distinguishing $s_{\max}(\pi, c) = 1$ from $s_{\max}(\pi, c) \le 1 - \delta_0$ is $\mathrm{NP}$-hard. Consequently, unless $\mathrm{P} = \mathrm{NP}$, no deterministic polynomial-time algorithm can approximate $s_{\max}(\pi, c)$ to additive or multiplicative error strictly less than $\frac{\delta_0}{2}$, and the optimization problem of computing $s_{\max}(\pi, c)$ admits no PTAS.

**Remark 5 (Contrast with Constant-State Regimes).**
*The polyhedral decomposition in Theorem 2 implies that whenever $|\mathcal{S}| = S$ is bounded by a fixed constant (for instance $S = 1$ in Chi's Appendix D worked example), the number of deterministic stationary policy triples is $|\Pi_{\det}^3| = A^{3S} = \mathrm{poly}(A)$, so solving $A^{3S}$ rational linear programs computes $s_{\max}(\pi, c)$ and decides $s_{\max}(\pi, c) \ge b$ in deterministic polynomial time even with $d$ part of the input. Thus intractability requires the state space $|\mathcal{S}|$ to grow. (In Theorem 1 both $|\mathcal{S}|$ and $d$ grow linearly with the formula size; the complexity for fixed constant $d \ge 2$ with growing $|\mathcal{S}|$ lies outside Remark 5.)*

---

## 2. MDP Preliminaries

Let $\Pi_{\det} := \mathcal{A}^{\mathcal{S}}$ denote the finite set of deterministic stationary policies ($|\Pi_{\det}| = A^S$), and let $\Sigma_{\mathrm{HR}}$ denote the class of all history-dependent randomized policies $\tau = (\tau_t)_{t \ge 0}$, where $\tau_t(\cdot \mid h_t) \in \Delta(\mathcal{A})$ for each $t$-step history $h_t = (s_0, a_0, \dots, s_t) \in \mathcal{H}_t$. For any $\sigma \in \Pi_{\det}$, let $P_\sigma \in \mathbb{R}^{\mathcal{S} \times \mathcal{S}}$ be the row-stochastic transition matrix $(P_\sigma)_{s, s'} := P(s' \mid s, \sigma(s))$ and $\Phi_\sigma \in \mathbb{R}^{\mathcal{S} \times d}$ the feature matrix whose $s$-th row is $\phi(s, \sigma(s))^\top$.

### Lemma 1 (Bellman Characterization and Policy-Class Invariance)
*For any finite tabular discounted MDP $(\mathcal{S}, \mathcal{A}, P, \mu, \beta, \phi)$ with $\beta \in [0, 1)$ and any $\theta \in \mathbb{R}^d$:*
1. *For every $\sigma \in \Pi_{\det}$, the matrix $I - \beta P_\sigma$ is invertible, and $V_\theta^\sigma = (I - \beta P_\sigma)^{-1} \Phi_\sigma \theta$ is the unique vector $v \in \mathbb{R}^{\mathcal{S}}$ satisfying the Bellman evaluation system*
   $$v(s) = \phi(s, \sigma(s))^\top \theta + \beta \sum_{s' \in \mathcal{S}} P(s' \mid s, \sigma(s))\, v(s') \qquad \forall s \in \mathcal{S}. \tag{E}$$
2. *For every $\sigma \in \Pi_{\det}$, the following three statements are equivalent:*
   - *(i) $\sigma$ is optimal from every state over all history-dependent randomized policies: $V_\theta^\sigma(s) \ge V_\theta^\tau(s)$ for all $s \in \mathcal{S}$ and all $\tau \in \Sigma_{\mathrm{HR}}$;*
   - *(ii) $\sigma$ is optimal from every state over deterministic stationary policies: $V_\theta^\sigma(s) \ge V_\theta^{\sigma'}(s)$ for all $s \in \mathcal{S}$ and all $\sigma' \in \Pi_{\det}$;*
   - *(iii) there exists $v \in \mathbb{R}^{\mathcal{S}}$ satisfying (E) and the Bellman optimality inequalities*
     $$v(s) \ge \phi(s, a)^\top \theta + \beta \sum_{s' \in \mathcal{S}} P(s' \mid s, a)\, v(s') \qquad \forall s \in \mathcal{S},\; \forall a \in \mathcal{A}. \tag{O}$$
3. *There exist $\sigma_{\max}, \sigma_{\min} \in \Pi_{\det}$ such that $\theta \in K(\sigma_{\max})$ and $-\theta \in K(\sigma_{\min})$. Consequently,*
   $$\max_{\tau \in \Sigma_{\mathrm{HR}}} J_\theta(\tau) = \max_{\sigma \in \Pi_{\det}} J_\theta(\sigma) = J_\theta(\sigma_{\max}), \qquad \min_{\tau \in \Sigma_{\mathrm{HR}}} J_\theta(\tau) = \min_{\sigma \in \Pi_{\det}} J_\theta(\sigma) = J_\theta(\sigma_{\min}),$$
   *and $\|\theta\|_D = J_\theta(\sigma_{\max}) - J_\theta(\sigma_{\min})$. In particular, $\|\theta\|_D = 0$ if and only if $J_\theta(\tau_1) = J_\theta(\tau_2)$ for all $\tau_1, \tau_2 \in \Sigma_{\mathrm{HR}}$.*

**Proof.**
Because $\mathcal{S}$ and $\mathcal{A}$ are finite, $R_\theta := \max_{s, a} |r_\theta(s, a)| < \infty$. Since $\beta \in [0, 1)$, the series $\sum_{t=0}^\infty \beta^t |r_\theta(S_t, A_t)| \le \frac{R_\theta}{1 - \beta}$ converges absolutely and uniformly, so $V_\theta^\tau(s) = \sum_{t=0}^\infty \beta^t \mathbb{E}_\tau^s[r_\theta(S_t, A_t)]$ is finite and well-defined for every $\tau \in \Sigma_{\mathrm{HR}}$.

*Part 1.* Because $P_\sigma$ is row-stochastic, $P_\sigma^t$ is row-stochastic with nonnegative entries for every $t \ge 0$, so $\|P_\sigma^t u\|_\infty \le \|u\|_\infty$ for every $u \in \mathbb{R}^{\mathcal{S}}$. Since $\beta \in [0, 1)$, the Neumann series $N_\sigma := \sum_{t=0}^\infty \beta^t P_\sigma^t$ converges entrywise and satisfies $(I - \beta P_\sigma) N_\sigma = N_\sigma (I - \beta P_\sigma) = I$. Thus $I - \beta P_\sigma$ is invertible with $(I - \beta P_\sigma)^{-1} = N_\sigma$. For deterministic stationary $\sigma$, induction on $t$ gives $\mathbb{E}_\sigma^s[r_\theta(S_t, A_t)] = (P_\sigma^t \Phi_\sigma \theta)_s$, so $V_\theta^\sigma = N_\sigma \Phi_\sigma \theta = (I - \beta P_\sigma)^{-1} \Phi_\sigma \theta$ is the unique solution of $(I - \beta P_\sigma) v = \Phi_\sigma \theta$, which is (E).

*Part 2.* Clearly (i) $\Rightarrow$ (ii) because $\Pi_{\det} \subseteq \Sigma_{\mathrm{HR}}$.

*(ii) $\Rightarrow$ (iii):* Set $v := V_\theta^\sigma$; by Part 1, $v$ satisfies (E). Suppose for contradiction that for some $(s_0, a_0) \in \mathcal{S} \times \mathcal{A}$,
$$r_\theta(s_0, a_0) + \beta \sum_{s' \in \mathcal{S}} P(s' \mid s_0, a_0)\, v(s') > v(s_0).$$
Define $\sigma' \in \Pi_{\det}$ by $\sigma'(s_0) := a_0$ and $\sigma'(s) := \sigma(s)$ for all $s \neq s_0$, and let $w := \Phi_{\sigma'} \theta + \beta P_{\sigma'} v - v \in \mathbb{R}^{\mathcal{S}}$. Then $w(s) = 0$ for $s \neq s_0$ and $w(s_0) > 0$, so $w \ge 0$ componentwise. Because $(I - \beta P_{\sigma'})(V_\theta^{\sigma'} - v) = \Phi_{\sigma'} \theta - (I - \beta P_{\sigma'}) v = w$, multiplying on the left by $N_{\sigma'} = \sum_{t=0}^\infty \beta^t P_{\sigma'}^t$ (which has nonnegative entries and diagonal $t=0$ term $I$) yields
$$V_\theta^{\sigma'}(s_0) - v(s_0) = (N_{\sigma'} w)(s_0) = w(s_0) + \sum_{t=1}^\infty \beta^t (P_{\sigma'}^t w)(s_0) \ge w(s_0) > 0,$$
contradicting (ii).

*(iii) $\Rightarrow$ (i):* Let $v \in \mathbb{R}^{\mathcal{S}}$ satisfy (E) and (O). By Part 1, $v = V_\theta^\sigma$. Fix any $\tau \in \Sigma_{\mathrm{HR}}$ and any $s \in \mathcal{S}$, and set $E_t := \mathbb{E}_\tau^s[v(S_t)]$. At every step $t \ge 0$, conditioning on the $t$-step history and applying (O) gives
$$\mathbb{E}_\tau^s[r_\theta(S_t, A_t)] + \beta E_{t+1} = \sum_{h_t \in \mathcal{H}_t} \sum_{a \in \mathcal{A}} \Pr_\tau^s(h_t)\, \tau_t(a \mid h_t) \left(r_\theta(s_t, a) + \beta \sum_{s' \in \mathcal{S}} P(s' \mid s_t, a)\, v(s')\right) \le E_t.$$
Multiplying by $\beta^t$ and summing over $t = 0, \dots, T - 1$ telescopes to
$$\sum_{t=0}^{T-1} \beta^t \mathbb{E}_\tau^s[r_\theta(S_t, A_t)] + \beta^T E_T \le E_0 = v(s).$$
Because $|E_T| \le \|v\|_\infty$ and $\beta^T \|v\|_\infty \to 0$ as $T \to \infty$, passing to the limit gives $V_\theta^\tau(s) \le v(s) = V_\theta^\sigma(s)$.

*Part 3.* Define the Bellman optimality operator $T^* : \mathbb{R}^{\mathcal{S}} \to \mathbb{R}^{\mathcal{S}}$ by
$$(T^* u)(s) := \max_{a \in \mathcal{A}} \left(\phi(s, a)^\top \theta + \beta \sum_{s' \in \mathcal{S}} P(s' \mid s, a)\, u(s')\right).$$
For any $u, w \in \mathbb{R}^{\mathcal{S}}$ and $s \in \mathcal{S}$,
$$|(T^* u)(s) - (T^* w)(s)| \le \beta \max_{a \in \mathcal{A}} \sum_{s' \in \mathcal{S}} P(s' \mid s, a)\, |u(s') - w(s')| \le \beta \|u - w\|_\infty,$$
so $T^*$ is a $\beta$-contraction on the complete metric space $(\mathbb{R}^{\mathcal{S}}, \|\cdot\|_\infty)$ and admits a unique fixed point $v^* \in \mathbb{R}^{\mathcal{S}}$ by the Banach fixed-point theorem. Choosing $\sigma_{\max}(s) \in \arg\max_{a \in \mathcal{A}} (\phi(s, a)^\top \theta + \beta \sum_{s'} P(s' \mid s, a)\, v^*(s'))$ for each $s \in \mathcal{S}$ makes $v^*$ satisfy (E) and (O) for $\sigma_{\max}$, so $\theta \in K(\sigma_{\max})$ by Part 2. Applying the same argument to $-\theta$ produces $\sigma_{\min} \in \Pi_{\det}$ with $-\theta \in K(\sigma_{\min})$. Averaging $V_\theta^{\sigma_{\min}}(s) \le V_\theta^\tau(s) \le V_\theta^{\sigma_{\max}}(s)$ against $\mu \ge 0$ gives the claimed equalities for $\max_\tau J_\theta(\tau)$, $\min_\tau J_\theta(\tau)$, $\|\theta\|_D$, and the zero-span characterization. $\square$

---

### Lemma 2 (Closed-Form Value, Span, and Compatible Cone for Rank-1 Reset MDPs)
*Let $\mathcal{S} = \{1, \dots, n\}$ ($n \ge 1$), $\mathcal{A} = \{0, 1\}$, $\mu(s) = \frac{1}{n}$ for all $s \in \mathcal{S}$, $P(s' \mid s, a) = \frac{1}{n}$ for all $s, s' \in \mathcal{S}$ and $a \in \mathcal{A}$, and $\beta \in [0, 1)$. Given vectors $m_1, \dots, m_n \in \mathbb{R}^d$, define $\phi(s, 0) := 0$ and $\phi(s, 1) := (1 - \beta)\, m_s$ for every $s \in \mathcal{S}$, and set $\pi(s) := 1$ for every $s \in \mathcal{S}$. Then for every $\theta \in \mathbb{R}^d$:*
1. *For every $\sigma \in \Pi_{\det}$,*
   $$(I - \beta P_\sigma)^{-1} = I + \frac{\beta}{1 - \beta} \mathbf{1}\mu^\top, \qquad J_\theta(\sigma) = \frac{1}{n} \sum_{s=1}^n \mathbf{1}[\sigma(s) = 1]\, (m_s^\top \theta), \qquad V_\theta^\sigma(s) = r_\theta(s, \sigma(s)) + \beta J_\theta(\sigma).$$
2. *The span seminorm equals*
   $$\|\theta\|_D = \frac{1}{n} \sum_{s=1}^n |m_s^\top \theta|.$$
3. *The compatible cone equals*
   $$K(\pi) = \bigl\{\theta \in \mathbb{R}^d : m_s^\top \theta \ge 0 \text{ for all } s \in \{1, \dots, n\}\bigr\}.$$

*Moreover, when $\beta = 0$, the formulas for $V_\theta^\sigma$, $J_\theta(\sigma)$, $\|\theta\|_D$, and $K(\pi)$ hold verbatim for **every** transition kernel $P$, including deterministic self-loops $P(s' \mid s, a) = \mathbf{1}[s' = s]$.*

**Proof.**
*Part 1.* For every $\sigma \in \Pi_{\det}$, $P_\sigma = \mathbf{1}\mu^\top$ with $\mu^\top \mathbf{1} = 1$, so $(\mathbf{1}\mu^\top)^2 = \mathbf{1}\mu^\top$ and
$$(I - \beta \mathbf{1}\mu^\top)\!\left(I + \frac{\beta}{1 - \beta} \mathbf{1}\mu^\top\right) = I + \left(\frac{\beta}{1 - \beta} - \beta - \frac{\beta^2}{1 - \beta}\right)\mathbf{1}\mu^\top = I.$$
Hence $(I - \beta P_\sigma)^{-1} = I + \frac{\beta}{1 - \beta}\mathbf{1}\mu^\top$. Letting $r^\sigma := \Phi_\sigma \theta$, Lemma 1(1) gives $V_\theta^\sigma = r^\sigma + \frac{\beta}{1 - \beta}(\mu^\top r^\sigma)\mathbf{1}$. Left-multiplying by $\mu^\top$ yields
$$J_\theta(\sigma) = \left(1 + \frac{\beta}{1 - \beta}\right)\mu^\top r^\sigma = \frac{1}{1 - \beta} \sum_{s=1}^n \frac{1}{n}\, r_\theta(s, \sigma(s)) = \frac{1}{n} \sum_{s=1}^n \mathbf{1}[\sigma(s) = 1]\, (m_s^\top \theta),$$
because $r_\theta(s, 0) = 0$ and $r_\theta(s, 1) = (1 - \beta)\, m_s^\top \theta$. Substituting $\frac{\beta}{1 - \beta}(\mu^\top r^\sigma) = \beta J_\theta(\sigma)$ back into $V_\theta^\sigma$ gives $V_\theta^\sigma(s) = r_\theta(s, \sigma(s)) + \beta J_\theta(\sigma)$.

*Part 2.* By Lemma 1(3) and Part 1, because $\sigma(1), \dots, \sigma(n) \in \{0, 1\}$ vary independently,
$$\max_\tau J_\theta(\tau) = \frac{1}{n} \sum_{s=1}^n \max(m_s^\top \theta, 0), \qquad \min_\tau J_\theta(\tau) = \frac{1}{n} \sum_{s=1}^n \min(m_s^\top \theta, 0).$$
Subtracting and using $\max(x, 0) - \min(x, 0) = |x|$ yields $\|\theta\|_D = \frac{1}{n}\sum_{s=1}^n |m_s^\top \theta|$.

*Part 3.* By Lemma 1(2) and Part 1, $\theta \in K(\pi)$ iff $v := V_\theta^\pi$ satisfies $v(s) \ge r_\theta(s, a) + \beta \sum_{s'=1}^n P(s' \mid s, a)\, v(s')$ for all $s \in \mathcal{S}$ and $a \in \{0, 1\}$. Since $P(s' \mid s, a) = \mu(s')$ is independent of $a$, this reads $r_\theta(s, 1) + \beta J_\theta(\pi) \ge r_\theta(s, a) + \beta J_\theta(\pi)$. For $a = 1$ equality holds; for $a = 0$ cancelling $\beta J_\theta(\pi)$ leaves $(1 - \beta)\, m_s^\top \theta \ge 0 \iff m_s^\top \theta \ge 0$ (as $1 - \beta > 0$).

Finally, when $\beta = 0$, $P$ disappears identically from both $I - \beta P_\sigma = I$ (giving $V_\theta^\sigma = r^\sigma$ and $J_\theta(\sigma) = \mu^\top r^\sigma$) and the Bellman optimality inequalities (O) (giving $r_\theta(s, 1) \ge r_\theta(s, 0)$), so every formula holds verbatim for arbitrary $P$. $\square$

---

## 3. Proof of Theorem 1 (Explicit Karp Reduction from 3-SAT)

### 3.1. Specification of the 3-SAT Input

Let $\Phi = \bigwedge_{r=1}^m C_r$ be a 3-CNF Boolean formula over variables $x_1, \dots, x_k$ ($k \ge 1, m \ge 1$) in which every variable occurs in at least one clause (so $k \le 3m$; removing unused variables from an arbitrary 3-CNF formula preserves satisfiability and takes linear time). Each clause $C_r = ((j_{r,1}, \epsilon_{r,1}), (j_{r,2}, \epsilon_{r,2}), (j_{r,3}, \epsilon_{r,3}))$ has variable indices $j_{r,q} \in \{1, \dots, k\}$ and signs $\epsilon_{r,q} \in \{-1, +1\}$ ($+1$ for $x_{j_{r,q}}$, $-1$ for $\neg x_{j_{r,q}}$). A truth assignment $\alpha : \{1, \dots, k\} \to \{\mathrm{False}, \mathrm{True}\}$ satisfies literal $(j, \epsilon)$ iff $(\epsilon = +1 \wedge \alpha(j) = \mathrm{True}) \vee (\epsilon = -1 \wedge \alpha(j) = \mathrm{False})$, and satisfies $\Phi$ iff it satisfies at least one literal in every clause $C_r$.

### 3.2. Construction of the Promised MDP Instance $I_\beta(\Phi)$

Fix any rational discount factor $\beta = p_\beta / q_\beta \in [0, 1) \cap \mathbb{Q}$ ($0 \le p_\beta < q_\beta$ in lowest terms). Set
$$d := 2 + k + m, \qquad N := 1 + k + 2m, \qquad n := 2N,$$
and label the coordinates of $\theta \in \mathbb{R}^d$ as
$$\theta = (z,\; u_0,\; u_1, \dots, u_k,\; w_1, \dots, w_m) \in \mathbb{R}^d,$$
with standard basis vectors $e_1, \dots, e_d \in \mathbb{R}^d$ (so $e_1^\top \theta = z$).

For each clause $r \in \{1, \dots, m\}$, define the clause-balance linear functional
$$t_r(\theta) := -\left(u_0 + \sum_{q=1}^3 \epsilon_{r,q}\, u_{j_{r,q}} + w_r\right).$$
Assemble the $N = 1 + k + 2m$ linear functionals $g_1, \dots, g_N : \mathbb{R}^d \to \mathbb{R}$ by
$$g_p(\theta) := \begin{cases}
u_0 & p = 1, \\
u_j & p = 1 + j \quad (1 \le j \le k), \\
w_r & p = 1 + k + r \quad (1 \le r \le m), \\
t_r(\theta) & p = 1 + k + m + r \quad (1 \le r \le m).
\end{cases}$$
Write $g_p(\theta) = a_p^\top \theta$ with explicit integer coefficient vector $a_p \in \mathbb{Z}^d$. Observe that $(a_p)_1 = 0$ for all $p$, every coordinate of $a_p$ lies in $\{-3, -2, -1, 0, 1, 2, 3\}$, and if every clause of $\Phi$ has three distinct variables then every coordinate of $a_p$ lies in $\{-1, 0, +1\}$.

Define the MDP instance $I_\beta(\Phi) = (\mathcal{S}, \mathcal{A}, P, \mu, \beta, d, \phi, \pi, c, b)$ in the form of Lemma 2:
- **States and actions:** $\mathcal{S} := \{1, \dots, N\} \times \{+, -\}$ ($|\mathcal{S}| = 2N$), $\mathcal{A} := \{0, 1\}$.
- **Initial distribution and transitions:** $\mu(s) := \frac{1}{2N}$ and $P(s' \mid s, a) := \frac{1}{2N}$ for all $s, s' \in \mathcal{S}$, $a \in \mathcal{A}$.
- **Feature map:** For each $p \in \{1, \dots, N\}$, set $m_{(p, +)} := e_1 + a_p \in \mathbb{Z}^d$ and $m_{(p, -)} := e_1 - a_p \in \mathbb{Z}^d$, and define
  $$\phi(s, 0) := 0 \in \mathbb{Q}^d, \qquad \phi(s, 1) := (1 - \beta)\, m_s \in \mathbb{Q}^d \qquad \forall s \in \mathcal{S}.$$
  Hence $m_{(p, +)}^\top \theta = z + g_p(\theta)$ and $m_{(p, -)}^\top \theta = z - g_p(\theta)$.
- **Expert policy, center, and threshold:** $\pi(s) := 1$ for all $s \in \mathcal{S}$, $c := e_1 = (1, 0, \dots, 0)^\top \in \mathbb{Q}^d$, and $b := 1 \in [0, 2] \cap \mathbb{Q}$.

### 3.3. Polynomial Time, Bit Length, and Strong-NP Magnitude Bounds

Since $k \le 3m$ and $m \ge 1$, we have $N = 1 + k + 2m \le 6m$ and $d = 2 + k + m \le 4m + 2$. The explicit tables of $I_\beta(\Phi)$ have:
- $P$: $2(2N)^2 = 8N^2$ entries equal to $\frac{1}{2N}$;
- $\mu$: $2N$ entries equal to $\frac{1}{2N}$;
- $\phi$: $4Nd$ entries, each of the form $\frac{\mathrm{num}}{q_\beta}$ with $|\mathrm{num}| \le 3 q_\beta$ (and $|\mathrm{num}| \le q_\beta$ for distinct-variable 3-SAT; when $\beta = 0$ and clauses have distinct variables, every entry lies in $\{-1, 0, +1\}$ because $(a_p)_1 = 0$);
- $\pi$: $2N$ entries equal to $1$; $c$: $d$ entries in $\{0, 1\}$; $b = 1$.

Thus for any fixed rational $\beta \in [0, 1) \cap \mathbb{Q}$, the total binary encoding length of $I_\beta(\Phi)$ is $O(N^2 \log N + Nd \log(q_\beta + 2)) = O(m^2 \log(m + 2))$, the construction runs in deterministic polynomial time in the size of $\Phi$, and every rational numerator and denominator has magnitude bounded by $\max(2N, 3 q_\beta) = O(m)$, establishing **strong** $\mathrm{NP}$-hardness.

### 3.4. Exact Formulas for $\|\cdot\|_D$, $K(\pi)$, the Promise, and $\|\theta - c\|_D$

By Lemma 2(2), for every $\theta = (z, u_0, u_1, \dots, u_k, w_1, \dots, w_m) \in \mathbb{R}^d$,
$$\|\theta\|_D = \frac{1}{2N} \sum_{p=1}^N \Bigl(|z + g_p(\theta)| + |z - g_p(\theta)|\Bigr). \tag{1}$$

**Claim 1 ($\|\cdot\|_D$ is a genuine norm on $\mathbb{R}^d$).**
If $\|\theta\|_D = 0$, then (1) forces $|z + g_p(\theta)| = |z - g_p(\theta)| = 0$ for all $p \in \{1, \dots, N\}$, hence $z = 0$ and $g_p(\theta) = 0$ for all $p$. Reading off $p = 1, \dots, 1 + k + m$ yields $u_0 = 0$, $u_1 = \dots = u_k = 0$, and $w_1 = \dots = w_m = 0$, so $\theta = 0$.

**Claim 2 (Exact form of $K(\pi)$ and verification of the promise).**
By Lemma 2(3),
$$\theta \in K(\pi) \iff \forall p \in \{1, \dots, N\},\; z + g_p(\theta) \ge 0 \text{ and } z - g_p(\theta) \ge 0 \iff \forall p \in \{1, \dots, N\},\; |g_p(\theta)| \le z. \tag{2}$$
At $c = e_1$, we have $z(c) = 1$ and $g_p(c) = 0$ for every $p \in \{1, \dots, N\}$. Therefore:
- $|g_p(c)| = 0 < 1 = z(c)$ for all $p$; in fact every $\theta$ in the $\ell_\infty$-ball of radius $\frac{1}{10}$ around $c$ satisfies $z > \frac{9}{10}$ and $|g_p(\theta)| < \frac{5}{10} < z$, so $c \in \operatorname{int}(K(\pi))$, and under $c$ the Bellman optimality inequality holds strictly at every state $s \in \mathcal{S}$ for $a = 0 \neq \pi(s)$;
- by (1), $\|c\|_D = \frac{1}{2N}\sum_{p=1}^N (|1| + |1|) = 1$.

Hence both input promises ($\|c\|_D = 1$ and $\exists \theta_0 \in K(\pi)$ with $\|\theta_0\|_D > 0$) are satisfied with $\theta_0 = c$.

**Claim 3 (Normalization and distance identity on $K(\pi)$).**
For every $\theta \in K(\pi)$, both $z + g_p(\theta) \ge 0$ and $z - g_p(\theta) \ge 0$ hold for every $p$, so (1) collapses to
$$\|\theta\|_D = \frac{1}{2N} \sum_{p=1}^N \bigl((z + g_p(\theta)) + (z - g_p(\theta))\bigr) = z.$$
Consequently, the normalized compatible set is the compact convex polytope
$$\{\theta \in K(\pi) : \|\theta\|_D = 1\} = \bigl\{\theta \in \mathbb{R}^d : z = 1 \text{ and } |g_p(\theta)| \le 1 \text{ for all } p \in \{1, \dots, N\}\bigr\}. \tag{3}$$
For every $\theta$ in this set, $\theta - c$ has first coordinate $z(\theta - c) = 0$ and $g_p(\theta - c) = g_p(\theta)$. Substituting $\theta - c$ into (1) gives
$$\|\theta - c\|_D = \frac{1}{2N} \sum_{p=1}^N \Bigl(|g_p(\theta)| + |-g_p(\theta)|\Bigr) = \frac{1}{N} \sum_{p=1}^N |g_p(\theta)| = 1 - \frac{1}{N} \sum_{p=1}^N \bigl(1 - |g_p(\theta)|\bigr) \le 1. \tag{4}$$

### 3.5. Completeness ($\Phi$ Satisfiable $\implies s_{\max}(\pi, c) = 1 \ge b$)

Suppose $\alpha^* : \{1, \dots, k\} \to \{\mathrm{False}, \mathrm{True}\}$ satisfies $\Phi$. Define $\theta^* = (z^*, u_0^*, u_1^*, \dots, u_k^*, w_1^*, \dots, w_m^*) \in \mathbb{R}^d$ by:
- $z^* := 1$ and $u_0^* := -1$;
- for each $j \in \{1, \dots, k\}$, $u_j^* := +1$ if $\alpha^*(j) = \mathrm{True}$ and $u_j^* := -1$ if $\alpha^*(j) = \mathrm{False}$;
- for each clause $r \in \{1, \dots, m\}$, let $S_r^* := \sum_{q=1}^3 \epsilon_{r,q}\, u_{j_{r,q}}^*$ and set
  $$w_r^* := \begin{cases} -1 & \text{if } S_r^* = 3, \\ +1 & \text{otherwise.} \end{cases}$$

For every clause $r$ and position $q \in \{1, 2, 3\}$, $\epsilon_{r,q}\, u_{j_{r,q}}^* \in \{-1, +1\}$ equals $+1$ iff $\alpha^*$ satisfies literal $(j_{r,q}, \epsilon_{r,q})$. Since $\alpha^*$ satisfies at least one literal of $C_r$, $S_r^* \in \{-1, +1, +3\}$:
- if $S_r^* = -1$, then $w_r^* = +1$ and $t_r(\theta^*) = -(-1 - 1 + 1) = +1$;
- if $S_r^* = +1$, then $w_r^* = +1$ and $t_r(\theta^*) = -(-1 + 1 + 1) = -1$;
- if $S_r^* = +3$, then $w_r^* = -1$ and $t_r(\theta^*) = -(-1 + 3 - 1) = -1$.

Hence $|g_p(\theta^*)| = 1$ for every $p \in \{1, \dots, N\}$. By (3) and (4), $\theta^* \in K(\pi)$, $\|\theta^*\|_D = 1$, and $\|\theta^* - c\|_D = 1$. Combined with $\|\theta - c\|_D \le 1$ from (4), this proves $s_{\max}(\pi, c) = 1 \ge b$.

### 3.6. Soundness and Explicit Gap ($\Phi$ Unsatisfiable $\implies s_{\max}(\pi, c) \le 1 - \frac{2}{3N} < b$)

Let $\theta = (1, u_0, u_1, \dots, u_k, w_1, \dots, w_m)$ be **any** vector in $\{\theta \in K(\pi) : \|\theta\|_D = 1\}$. By (3), $|u_0| \le 1$, $|u_j| \le 1$ ($1 \le j \le k$), $|w_r| \le 1$, and $|t_r(\theta)| \le 1$ ($1 \le r \le m$). Define the sign-rounded spins $\hat{u}_0, \dots, \hat{u}_k \in \{-1, +1\}$ by
$$\hat{u}_i := \begin{cases} +1 & \text{if } u_i \ge 0, \\ -1 & \text{if } u_i < 0 \end{cases} \qquad (i \in \{0, 1, \dots, k\}).$$
For every $u \in [-1, 1]$, we have the exact identity
$$|\hat{u} - u| = 1 - |u|. \tag{5}$$
Define the Boolean assignment $\alpha : \{1, \dots, k\} \to \{\mathrm{False}, \mathrm{True}\}$ by $\alpha(j) := (-\hat{u}_0 \hat{u}_j = +1)$. Checking all sign cases confirms that for every literal $(j, \epsilon)$ with $\epsilon \in \{-1, +1\}$,
$$\alpha \text{ falsifies } (j, \epsilon) \iff \epsilon \hat{u}_j = \hat{u}_0. \tag{6}$$

Now suppose clause $C_r$ is falsified by $\alpha$. By (6), $\epsilon_{r,q} \hat{u}_{j_{r,q}} = \hat{u}_0$ for $q = 1, 2, 3$, so
$$\left|\hat{u}_0 + \sum_{q=1}^3 \epsilon_{r,q}\, \hat{u}_{j_{r,q}}\right| = |4 \hat{u}_0| = 4. \tag{7}$$
On the other hand, $|w_r| \le 1$ and $|t_r(\theta)| \le 1$ give
$$\left|u_0 + \sum_{q=1}^3 \epsilon_{r,q}\, u_{j_{r,q}}\right| = |-(w_r + t_r(\theta))| \le |w_r| + |t_r(\theta)| \le 2. \tag{8}$$
Applying the triangle inequality together with (5), (7), (8), and $|\epsilon_{r,q}| = 1$:
$$4 \le \left|u_0 + \sum_{q=1}^3 \epsilon_{r,q}\, u_{j_{r,q}}\right| + |\hat{u}_0 - u_0| + \sum_{q=1}^3 |\hat{u}_{j_{r,q}} - u_{j_{r,q}}| \le 2 + (1 - |u_0|) + \sum_{q=1}^3 \bigl(1 - |u_{j_{r,q}}|\bigr).$$
Rearranging yields the **clause-violation inequality**: for every clause $C_r$ falsified by $\alpha$,
$$(1 - |u_0|) + \sum_{q=1}^3 \bigl(1 - |u_{j_{r,q}}|\bigr) \;\ge\; 2. \tag{9}$$

Now assume $\Phi$ is unsatisfiable, so $\alpha$ falsifies at least one clause $C_{r^*}$. Because $1 - |g_p(\theta)| \ge 0$ for all $p$ and $\{u_0, u_1, \dots, u_k\} \subseteq \{g_1(\theta), \dots, g_N(\theta)\}$:
- **Distinct-variable 3-SAT** ($j_{r^*,1}, j_{r^*,2}, j_{r^*,3}$ pairwise distinct):
  $$\sum_{p=1}^N \bigl(1 - |g_p(\theta)|\bigr) \ge (1 - |u_0|) + \sum_{q=1}^3 \bigl(1 - |u_{j_{r^*,q}}|\bigr) \ge 2 \implies \|\theta - c\|_D \le 1 - \frac{2}{N}.$$
- **General 3-SAT** (allowing repeated variables within a clause): any variable $j$ occurs at most $3$ times in $C_{r^*}$, so
  $$3 \sum_{p=1}^N \bigl(1 - |g_p(\theta)|\bigr) \ge 3(1 - |u_0|) + 3 \sum_{j=1}^k (1 - |u_j|) \ge (1 - |u_0|) + \sum_{q=1}^3 \bigl(1 - |u_{j_{r^*,q}}|\bigr) \ge 2 \implies \|\theta - c\|_D \le 1 - \frac{2}{3N}.$$

Taking the maximum over all normalized $\theta \in K(\pi)$ yields $s_{\max}(\pi, c) \le 1 - \frac{2}{3N} < 1 = b$ (and $\le 1 - \frac{2}{N}$ for distinct-variable 3-SAT). Note also that setting $b = 1 - \frac{1}{3N}$ yields the exact same Karp equivalence even under strict inequality $s_{\max}(\pi, c) > b$, showing that hardness is not an artifact of boundary equality. $\square$

---

## 4. Proof of Theorem 2 (Attainment, Rationality, and Membership in $\mathrm{NP}$)

Let $I = (\mathcal{S}, \mathcal{A}, P, \mu, \beta, d, \phi, \pi, c, b)$ be an arbitrary promised instance of $\mathrm{FCS}$ with total binary input length $L$. Because the explicit tables $P$, $\phi$, $\mu$, $\pi$, and $c$ appear in the input, we have $S, A, d, SA, S^2 A, SAd \le L$.

### 4.1. Exact Policy-Triple Polyhedral Decomposition

For each triple of deterministic stationary policies $(\sigma_0, \sigma_+, \sigma_-) \in \Pi_{\det}^3$, define the rational linear system $\mathcal{L}(\sigma_0, \sigma_+, \sigma_-)$ in the $2d + 4S$ real variables $x = (\theta, \eta, v^\pi, v^{\sigma_0}, v^{\sigma_+}, v^{\sigma_-}) \in \mathbb{R}^d \times \mathbb{R}^d \times (\mathbb{R}^{\mathcal{S}})^4$:
$$\begin{aligned}
\text{(L0)} \quad & \eta_j - \theta_j = -c_j && \forall j \in \{1, \dots, d\}, \\
\text{(L1)} \quad & v^\pi(s) - \phi(s, \pi(s))^\top \theta - \beta \sum_{s' \in \mathcal{S}} P(s' \mid s, \pi(s))\, v^\pi(s') = 0 && \forall s \in \mathcal{S}, \\
\text{(L2)} \quad & \phi(s, a)^\top \theta + \beta \sum_{s' \in \mathcal{S}} P(s' \mid s, a)\, v^\pi(s') - v^\pi(s) \le 0 && \forall s \in \mathcal{S},\; \forall a \in \mathcal{A}, \\
\text{(L3)} \quad & v^{\sigma_0}(s) + \phi(s, \sigma_0(s))^\top \theta - \beta \sum_{s' \in \mathcal{S}} P(s' \mid s, \sigma_0(s))\, v^{\sigma_0}(s') = 0 && \forall s \in \mathcal{S}, \\
\text{(L4)} \quad & -\phi(s, a)^\top \theta + \beta \sum_{s' \in \mathcal{S}} P(s' \mid s, a)\, v^{\sigma_0}(s') - v^{\sigma_0}(s) \le 0 && \forall s \in \mathcal{S},\; \forall a \in \mathcal{A}, \\
\text{(L5)} \quad & \sum_{s \in \mathcal{S}} \mu(s)\, \bigl(v^\pi(s) + v^{\sigma_0}(s)\bigr) = 1, && \\
\text{(L6)} \quad & v^{\sigma_+}(s) - \phi(s, \sigma_+(s))^\top \eta - \beta \sum_{s' \in \mathcal{S}} P(s' \mid s, \sigma_+(s))\, v^{\sigma_+}(s') = 0 && \forall s \in \mathcal{S}, \\
\text{(L7)} \quad & v^{\sigma_-}(s) - \phi(s, \sigma_-(s))^\top \eta - \beta \sum_{s' \in \mathcal{S}} P(s' \mid s, \sigma_-(s))\, v^{\sigma_-}(s') = 0 && \forall s \in \mathcal{S}.
\end{aligned}$$
Let $Q(\sigma_0, \sigma_+, \sigma_-) \subseteq \mathbb{R}^{2d + 4S}$ denote the solution polyhedron of (L0)–(L7), and define the rational linear objective
$$f(x) := \sum_{s \in \mathcal{S}} \mu(s)\, \bigl(v^{\sigma_+}(s) - v^{\sigma_-}(s)\bigr).$$

**Claim 4 (Exact equivalence with $s_{\max}(\pi, c)$).**
1. *For every $x = (\theta, \eta, v^\pi, v^{\sigma_0}, v^{\sigma_+}, v^{\sigma_-}) \in Q(\sigma_0, \sigma_+, \sigma_-)$, we have $\theta \in K(\pi)$, $\|\theta\|_D = 1$, and $f(x) = J_{\theta - c}(\sigma_+) - J_{\theta - c}(\sigma_-) \le \|\theta - c\|_D \le 2$.*
2. *Conversely, for every $\theta \in K(\pi)$ with $\|\theta\|_D = 1$, there exist $(\sigma_0, \sigma_+, \sigma_-) \in \Pi_{\det}^3$ and $x = (\theta, \eta, v^\pi, v^{\sigma_0}, v^{\sigma_+}, v^{\sigma_-}) \in Q(\sigma_0, \sigma_+, \sigma_-)$ such that $f(x) = \|\theta - c\|_D$.*

**Proof of Claim 4.**
*Part 1.* By Lemma 1(1)–(2), (L1)–(L2) force $v^\pi = V_\theta^\pi$ and $\theta \in K(\pi)$, so $\max_\tau J_\theta(\tau) = J_\theta(\pi) = \mu^\top v^\pi$. Similarly, (L3)–(L4) are the Bellman conditions for $-\theta$ and $\sigma_0$, forcing $v^{\sigma_0} = V_{-\theta}^{\sigma_0} = -V_\theta^{\sigma_0}$ and $-\theta \in K(\sigma_0)$, so $\min_\tau J_\theta(\tau) = J_\theta(\sigma_0) = -\mu^\top v^{\sigma_0}$. Hence $\|\theta\|_D = \mu^\top(v^\pi + v^{\sigma_0}) = 1$ by (L5). By (L0), $\eta = \theta - c$, and by Lemma 1(1), (L6)–(L7) give $v^{\sigma_+} = V_{\theta - c}^{\sigma_+}$ and $v^{\sigma_-} = V_{\theta - c}^{\sigma_-}$. Thus $f(x) = J_{\theta - c}(\sigma_+) - J_{\theta - c}(\sigma_-) \le \|\theta - c\|_D$. Finally, by subadditivity of $\|\cdot\|_D$,
$$\|\theta - c\|_D \le \|\theta\|_D + \|-c\|_D = \|\theta\|_D + \|c\|_D = 1 + 1 = 2.$$

*Part 2.* Given $\theta \in K(\pi)$ with $\|\theta\|_D = 1$, Lemma 1(3) yields $\sigma_0, \sigma_+, \sigma_- \in \Pi_{\det}$ with $-\theta \in K(\sigma_0)$, $\theta - c \in K(\sigma_+)$, and $-(\theta - c) \in K(\sigma_-)$. Setting $\eta := \theta - c$, $v^\pi := V_\theta^\pi$, $v^{\sigma_0} := V_{-\theta}^{\sigma_0}$, $v^{\sigma_+} := V_{\theta - c}^{\sigma_+}$, and $v^{\sigma_-} := V_{\theta - c}^{\sigma_-}$ satisfies (L0)–(L7) with $f(x) = J_{\theta - c}(\sigma_+) - J_{\theta - c}(\sigma_-) = \|\theta - c\|_D$. $\square$

### 4.2. Attainment and Rationality of $s_{\max}(\pi, c)$

By the input promise, there exists $\theta_0 \in K(\pi)$ with $\|\theta_0\|_D > 0$. By positive homogeneity of $K(\pi)$ and $\|\cdot\|_D$, $\hat{\theta} := \theta_0 / \|\theta_0\|_D \in K(\pi)$ satisfies $\|\hat{\theta}\|_D = 1$, so by Claim 4(2) the finite set
$$\mathcal{F} := \bigl\{(\sigma_0, \sigma_+, \sigma_-) \in \Pi_{\det}^3 : Q(\sigma_0, \sigma_+, \sigma_-) \neq \emptyset\bigr\}$$
is nonempty. For each $(\sigma_0, \sigma_+, \sigma_-) \in \mathcal{F}$, the rational linear program $\sup_{x \in Q(\sigma_0, \sigma_+, \sigma_-)} f(x)$ is feasible and bounded above by $2$ (Claim 4(1)). Even when $Q(\sigma_0, \sigma_+, \sigma_-)$ is unbounded (for instance when the zero-span subspace $\ker(\|\cdot\|_D)$ is nontrivial), rational Fourier–Motzkin elimination on the augmented system $\{(t, x) : x \in Q(\sigma_0, \sigma_+, \sigma_-),\; t \le f(x)\}$ eliminates the $2d + 4S$ coordinates of $x$ into a finite list of rational single-variable inequalities $a_i t \le b_i$; because the projection onto $t$ is nonempty and bounded above by $2$, the finite set of positive-coefficient upper bounds $\{b_i / a_i : a_i > 0\}$ is nonempty and its rational minimum $t^*(\sigma_0, \sigma_+, \sigma_-) \in \mathbb{Q}$ is attained by back-substitution at a rational vector $x^*(\sigma_0, \sigma_+, \sigma_-) \in Q(\sigma_0, \sigma_+, \sigma_-) \cap \mathbb{Q}^{2d + 4S}$ (equivalently via LP strong duality and Schrijver 1986, Cor. 7.1g and Thm. 10.1).

Selecting a maximizing triple $(\sigma_0^*, \sigma_+^*, \sigma_-^*) \in \arg\max_{\mathcal{F}} f(x^*(\sigma_0, \sigma_+, \sigma_-))$, writing $x^* := x^*(\sigma_0^*, \sigma_+^*, \sigma_-^*)$, and taking its rational $\theta$-component $\theta^* \in \mathbb{Q}^d$, Claim 4(1)–(2) gives the squeeze
$$0 \le \|\theta^* - c\|_D \le \sup_{\theta \in K(\pi) :\, \|\theta\|_D = 1} \|\theta - c\|_D \le \max_{(\sigma_0, \sigma_+, \sigma_-) \in \mathcal{F}} \max_{x \in Q(\sigma_0, \sigma_+, \sigma_-)} f(x) = f(x^*) \le \|\theta^* - c\|_D \le 2.$$
Hence all middle inequalities are equalities: $s_{\max}(\pi, c)$ is attained at the rational vector $\theta^* \in K(\pi) \cap \mathbb{Q}^d$ with $\|\theta^*\|_D = 1$, equals $f(x^*)$, and lies in $[0, 2] \cap \mathbb{Q}$.

### 4.3. Membership in $\mathrm{NP}$

By Claim 4 and Section 4.2, $s_{\max}(\pi, c) \ge b$ holds **if and only if** there exists a triple $(\sigma_0, \sigma_+, \sigma_-) \in \Pi_{\det}^3$ for which the rational linear system $\mathcal{L}_b(\sigma_0, \sigma_+, \sigma_-)$ obtained by adjoining
$$\text{(L8)} \qquad \sum_{s \in \mathcal{S}} \mu(s)\, \bigl(v^{\sigma_+}(s) - v^{\sigma_-}(s)\bigr) \ge b$$
to (L0)–(L7) has a solution $x \in \mathbb{R}^{2d + 4S}$ (equivalently, a rational solution $x \in \mathbb{Q}^{2d + 4S}$).

Let us verify polynomial certificate size and polynomial-time verification:
- The number of variables is $n_{\mathrm{var}} = 2d + 4S \le 6L$, and the number of linear equations/inequalities is $m_{\mathrm{con}} = d + 4S + 2SA + 2 \le 9L$.
- Every nonzero rational coefficient or right-hand side entry in (L0)–(L8) has one of three forms:
  1. $\pm 1$, or a single input rational ($\pm \phi_j(s, a)$, $\pm \mu(s)$, $-c_j$, or $b$);
  2. an off-diagonal transition product $\pm \beta P(s' \mid s, a)$ ($s' \neq s$), with numerator and denominator bit lengths at most $\mathrm{len}(\beta) + \mathrm{len}(P(s' \mid s, a))$; or
  3. a diagonal transition entry $1 - \beta P(s \mid s, a)$ (in (L1), (L3), (L6), (L7)) or $\beta P(s \mid s, a) - 1$ (in (L2), (L4)), with numerator and denominator bit lengths at most $\mathrm{len}(\beta) + \mathrm{len}(P(s \mid s, a)) + O(1)$.

  Summing over the at most $d$ feature entries and $S$ transition entries in any single row bounds every constraint row bit length by
  $$\varphi \le O\bigl(S \cdot \mathrm{len}(\beta) + L\bigr) = O(L^{3/2}) \subseteq \mathrm{poly}(L),$$
  using $S^2 A \le L \implies S \le \sqrt{L}$ and $\mathrm{len}(\beta) \le L$. Thus the full system $\mathcal{L}_b(\sigma_0, \sigma_+, \sigma_-)$ has total bit length $O(m_{\mathrm{con}} \cdot \varphi) = O(L^{5/2}) = \mathrm{poly}(L)$.
- **Policy-triple + LP verifier:** The certificate is $(\sigma_0, \sigma_+, \sigma_-)$ ($3S\lceil \log_2(A + 1)\rceil = O(L)$ bits), and testing feasibility of $\mathcal{L}_b(\sigma_0, \sigma_+, \sigma_-)$ via Khachiyan's ellipsoid algorithm (Khachiyan 1979; Schrijver 1986, Ch. 13) takes deterministic time $\mathrm{poly}(L)$.
- **Elementary rational-substitution verifier:** By Schrijver (1986, Thm. 10.1, via Cramer's rule and Hadamard's inequality), any feasible rational system in $n_{\mathrm{var}}$ variables with maximum row bit length $\varphi$ admits a rational solution $x^* \in \mathbb{Q}^{n_{\mathrm{var}}}$ of total bit length $\mathrm{poly}(n_{\mathrm{var}}, \varphi) = \mathrm{poly}(L)$. Checking (L0)–(L8) on the certificate $(\sigma_0, \sigma_+, \sigma_-, x^*)$ in exact rational arithmetic takes deterministic time $\mathrm{poly}(L)$.

Therefore $\mathrm{FCS} \in \mathrm{NP}$. $\square$

---

## 5. Proofs of Corollaries 3 & 4 and Remark 5

### Proof of Corollary 3
Theorem 1 establishes strong $\mathrm{NP}$-hardness of $\mathrm{FCS}$ and Theorem 2 establishes $\mathrm{FCS} \in \mathrm{NP}$, so $\mathrm{FCS}$ is strongly $\mathrm{NP}$-complete. By definition of $\mathrm{NP}$-completeness, a deterministic polynomial-time algorithm for $\mathrm{FCS}$ exists if and only if $\mathrm{P} = \mathrm{NP}$. $\square$

### Proof of Corollary 4 (No FPTAS and No PTAS)

We first note an elementary separation lemma: for any $\delta > 0$, any true value $s \in [0, 1]$, and any estimate $\hat{s} \in \mathbb{R}$,
- if $|\hat{s} - s| < \frac{\delta}{2}$, then $s = 1 \implies \hat{s} > 1 - \frac{\delta}{2}$ and $s \le 1 - \delta \implies \hat{s} < 1 - \frac{\delta}{2}$;
- if $(1 - \varepsilon) s \le \hat{s} \le (1 + \varepsilon) s$ for some $\varepsilon \in [0, \frac{\delta}{2})$, then $s = 1 \implies \hat{s} > 1 - \frac{\delta}{2}$ and $s \le 1 - \delta \implies \hat{s} \le (1 + \frac{\delta}{2})(1 - \delta) = 1 - \frac{\delta}{2} - \frac{\delta^2}{2} < 1 - \frac{\delta}{2}$.

1. *(No FPTAS):* On the reduction $I_\beta(\Phi)$ from distinct-variable 3-SAT (Theorem 1), $s_{\max}(\pi, c) = 1$ if $\Phi$ is satisfiable and $s_{\max}(\pi, c) \le 1 - \frac{2}{N}$ if $\Phi$ is unsatisfiable. Applying the separation lemma with $\delta = \frac{2}{N}$ shows that any deterministic polynomial-time algorithm approximating $s_{\max}(\pi, c)$ to additive or multiplicative error strictly below $\frac{1}{N} = \Omega(|\mathcal{S}|^{-1})$ decides 3-SAT in polynomial time by comparing $\hat{s}$ against $1 - \frac{1}{N}$. Thus no FPTAS exists unless $\mathrm{P} = \mathrm{NP}$.
2. *(No PTAS):* Let $\Phi$ be a 3SAT(5) instance with $k$ variables and $m \ge 1$ clauses in which every clause has three distinct variables and every variable occurs at least once ($k \le 3m$) and in at most $B = 5$ clauses. Apply the exact reduction $I_\beta(\Phi)$ of Theorem 1 (note $N = 1 + k + 2m \le 6m$). For any $\theta \in K(\pi)$ with $\|\theta\|_D = 1$, define $\hat{u}_0, \dots, \hat{u}_k$ and $\alpha$ as in Section 3.6, and let $V \subseteq \{1, \dots, m\}$ be the set of clauses falsified by $\alpha$. For every $r \in V$, inequality (9) and $|u_0| \ge 0$ give
   $$\sum_{q=1}^3 \bigl(1 - |u_{j_{r,q}}|\bigr) \ge 2 - (1 - |u_0|) = 1 + |u_0| \ge 1.$$
   Summing over $r \in V$ and using that each variable appears at most once per clause and in at most $B$ clauses total yields
   $$|V| \le \sum_{r \in V} \sum_{q=1}^3 \bigl(1 - |u_{j_{r,q}}|\bigr) \le B \sum_{j=1}^k \bigl(1 - |u_j|\bigr) \le B \sum_{p=1}^N \bigl(1 - |g_p(\theta)|\bigr),$$
   and substituting into (4) gives
   $$\|\theta - c\|_D = 1 - \frac{1}{N}\sum_{p=1}^N \bigl(1 - |g_p(\theta)|\bigr) \le 1 - \frac{|V|}{B N}.$$
   By the PCP theorem for 3SAT(5) (Arora, Lund, Motwani, Sudan, and Szegedy 1998; Feige 1998, Prop. 2.1.2), there exists an absolute constant $\varepsilon_0 \in (0, 1]$ such that distinguishing satisfiable 3SAT(5) formulas from those in which every truth assignment falsifies at least $\varepsilon_0 m$ clauses is $\mathrm{NP}$-hard. Set $\delta_0 := \frac{\varepsilon_0}{30} \in (0, \frac{1}{30}]$. On the latter instances, using $B = 5$ and $N \le 6m$, every normalized $\theta \in K(\pi)$ satisfies
   $$\|\theta - c\|_D \le 1 - \frac{\varepsilon_0 m}{5 \cdot 6m} = 1 - \delta_0,$$
   so $s_{\max}(\pi, c) \le 1 - \delta_0$. Applying the separation lemma with $\delta = \delta_0$ shows that approximating $s_{\max}(\pi, c)$ to additive or multiplicative error strictly below $\frac{\delta_0}{2}$ decides an $\mathrm{NP}$-hard gap problem; hence no PTAS exists unless $\mathrm{P} = \mathrm{NP}$. $\square$

### Proof of Remark 5 (Constant-State Polynomial-Time Regime)
If $|\mathcal{S}| = S$ is bounded by a fixed constant, then $|\Pi_{\det}^3| = A^{3S} = \mathrm{poly}(A) \le \mathrm{poly}(L)$. Enumerating all triples $(\sigma_0, \sigma_+, \sigma_-) \in \Pi_{\det}^3$ and solving the rational LP $\max_{x \in Q(\sigma_0, \sigma_+, \sigma_-)} f(x)$ (or testing feasibility of $\mathcal{L}_b(\sigma_0, \sigma_+, \sigma_-)$) via Khachiyan's algorithm takes deterministic time $A^{3S} \cdot \mathrm{poly}(L) = \mathrm{poly}(L)$, even with $d$ part of the input. $\square$

---

## References

- Arora, S., Lund, C., Motwani, R., Sudan, M., and Szegedy, M. (1998). Proof verification and the hardness of approximation problems. *Journal of the ACM*, 45(3):501–555.
- Bodlaender, H. L., Gritzmann, P., Klee, V., and van Leeuwen, J. (1990). Computational complexity of norm-maximization. *Combinatorica*, 10(2):203–225.
- Brieden, A., Gritzmann, P., Kannan, R., Klee, V., Lovász, L., and Simonovits, M. (2001). Deterministic and randomized polynomial-time approximation of radii. *Mathematika*, 48(1–2):63–105.
- Chan, T. C. Y., Delage, E., and Lin, B. (2026). Conformal inverse optimization for adherence-aware prescriptive analytics. *Operations Research*, 74(6):3402–3420.
- Chi, Y. (2026). Calibrating what behavior can identify: Conformal reward sets for inverse reinforcement learning. *NeurIPS 2026 Workshop on Physical Understanding for Decision-Making (PUDM)* (accepted manuscript, 13 pp.; post-acceptance author revision, 16 pp., October 2026).
- Feige, U. (1998). A threshold of $\ln n$ for approximating set cover. *Journal of the ACM*, 45(4):634–652.
- Khachiyan, L. G. (1979). A polynomial algorithm in linear programming. *Doklady Akademii Nauk SSSR*, 244(5):1093–1096.
- Lin, B., Delage, E., and Chan, T. C. Y. (2024). Conformal inverse optimization. *Advances in Neural Information Processing Systems (NeurIPS)*, 37.
- Mangasarian, O. L., and Shiau, T.-H. (1986). A variable-complexity norm maximization problem. *SIAM Journal on Algebraic and Discrete Methods*, 7(3):455–461.
- Schrijver, A. (1986). *Theory of Linear and Integer Programming*. John Wiley & Sons.
