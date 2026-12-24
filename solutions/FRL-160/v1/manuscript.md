# Burn-in-Free Minimax-Optimal Reward-Agnostic Exploration in Episodic Tabular MDPs

## 1. Problem Formulation and Main Theorem

### 1.1 Episodic Tabular Reward-Agnostic Model

Consider an episodic tabular Markov decision process (MDP) $\mathcal{M} = (\mathcal{S}, \mathcal{A}, H, P, \mu)$ with finite state space $\mathcal{S}$ of cardinality $S = |\mathcal{S}| \ge 1$, finite action space $\mathcal{A}$ of cardinality $A = |\mathcal{A}| \ge 1$, horizon $H \ge 1$, unknown stage-dependent transition kernels $P = (P_1, \dots, P_{H-1})$ with $P_h(\cdot \mid s, a) \in \Delta(\mathcal{S})$ for every $(h, s, a) \in [H-1] \times \mathcal{S} \times \mathcal{A}$, and a fixed unknown initial state distribution $\mu \in \Delta(\mathcal{S})$. Throughout, $[n] := \{1, \dots, n\}$ for $n \in \mathbb{N}$.

The interaction proceeds in two strictly separated stages:

1. **Reward-agnostic exploration ($N$ episodes):** In each episode $k = 1, \dots, N$, an initial state $s_1^k \sim \mu$ is drawn independently of all prior episodes. At each step $h = 1, \dots, H$, the learner observes $s_h^k$, selects an action $a_h^k \in \mathcal{A}$ (possibly adaptively and with internal randomization depending only on prior episodes and the current episode prefix $(s_1^k, a_1^k, \dots, s_h^k)$), and—if $h \le H - 1$—observes the next state $s_{h+1}^k \sim P_h(\cdot \mid s_h^k, a_h^k)$. No reward information is revealed during these $N$ episodes.
2. **Post-exploration planning ($0$ episodes):** A list $\mathcal{R} = \{r^{(1)}, \dots, r^{(M)}\}$ of $M \ge 1$ deterministic stage-dependent reward functions $r = (r_1, \dots, r_H)$ with $r_h : \mathcal{S} \times \mathcal{A} \to [0, 1]$ is fixed independently of the exploration phase (in particular, with $M \le \mathrm{poly}(S, A, H)$ in FRL-160). Only **after** collecting all $N$ exploratory episodes does the learner receive $\mathcal{R}$, after which it outputs a policy $\widehat{\pi}_r$ for every $r \in \mathcal{R}$ using those $N$ episodes alone. Computation is unrestricted.

For any (possibly history-dependent and randomized) policy $\pi$ and any reward function $r$, write
$$V_r^\pi := \mathbb{E}_{\mu, P, \pi}\!\left[\sum_{h=1}^H r_h(s_h, a_h)\right], \qquad V_r^* := \sup_{\pi} V_r^\pi, \qquad d_h^\pi(s, a) := \mathbb{P}_{\mu, P, \pi}(s_h = s, a_h = a).$$
For any $V : \mathcal{S} \to \mathbb{R}$ and kernel $P_h$, let $(P_h V)(s, a) := \sum_{s' \in \mathcal{S}} P_h(s' \mid s, a) V(s')$ and $\mathrm{Var}_{P_h}(V)(s, a) := (P_h V^2)(s, a) - ((P_h V)(s, a))^2$.

### 1.2 Main Theorem

**Theorem 1.1 (Burn-in-Free Minimax-Optimal Reward-Agnostic Exploration).**
*There exists an explicit reward-agnostic exploration and planning algorithm (Algorithm 2 below) that, for every $S, A, H, M \ge 1$, every $\varepsilon \in (0, 1)$, every $\delta \in (0, 1)$, every episodic tabular MDP $(\mathcal{S}, \mathcal{A}, H, P, \mu)$, and every fixed list $\mathcal{R}$ of $M$ deterministic stage-dependent reward functions $r_h : \mathcal{S} \times \mathcal{A} \to [0, 1]$ revealed only after exploration, collects a total budget of*
$$N \le 1.5 \times 10^{12} \cdot \frac{S A H^3}{\varepsilon^2} \cdot \ln^2(e H) \cdot \ln^2\!\left(\frac{S A H M}{\varepsilon \delta}\right)$$
*episodes (including all preliminary exploration; with $N = 0$ whenever $H = 1$ or $A = 1$) and returns a deterministic Markov policy $\widehat{\pi}_r$ for every $r \in \mathcal{R}$ using those $N$ episodes alone such that*
$$\mathbb{P}\!\left(\max_{r \in \mathcal{R}} \left(V_r^* - V_r^{\widehat{\pi}_r}\right) \le \varepsilon\right) \ge 1 - \delta.$$
*In particular, whenever $M \le \mathrm{poly}(S, A, H)$, we have $N \le \widetilde{O}(S A H^3 / \varepsilon^2)$ uniformly for all $\varepsilon, \delta \in (0, 1)$ with zero additive burn-in cost.*

*Remark (unknown $M$ with polynomial upper bound).* Theorem 1.1 holds for every integer $M \ge 1$ with purely polylogarithmic dependence on $M$. If the learner does not know $|\mathcal{R}|$ during exploration but is given a polynomial bound $|\mathcal{R}| \le (SAH)^c$, substituting $M' = (SAH)^c$ into Algorithm 2's episode budget (and padding any revealed list of size $\le M'$ with dummy zero rewards) attains the identical $\widetilde{O}(SAH^3/\varepsilon^2)$ bound without knowing $|\mathcal{R}|$ beforehand.

*Remark (computational efficiency).* Although FRL-160 places no computational constraints on the learner, Algorithm 2 runs in time polynomial in $(S, A, H, M, \varepsilon^{-1}, \log(1/\delta))$: Phase 1 executes $O(\log H)$ tabular Q-learning loops, Phase 2 counts and trims empirical transitions, and Phase 3 runs $M$ tabular backward dynamic programs.

### 1.3 Proof Strategy and Resolution of the Two Burn-In Barriers

Why did previous reward-agnostic algorithms incur a burn-in cost of $\widetilde{O}(S^2 A H^4 / \varepsilon)$?

1. **Eliminating the $S^2$ factor.** Model-based policy-cover constructions that solve optimistic planning on adaptive exploration rewards (or run $\widetilde{O}(S)$ Frank-Wolfe rounds against an offline empirical model) create statistical dependence between empirical transition kernels $\widehat{P}_h$ and data-dependent value functions $V_{h+1}$, forcing either $\ell_1$-concentration / covering numbers over $[0, H]^{\mathcal{S}}$ or $S$ fresh dataset restarts. Replacing model-based exploration with **Monotone Bernstein Q-Learning (Algorithm 1)** eliminates $S^2$ completely because every Q-update uses fresh martingale transitions with scalar value backups $V_{h+1}^{(k)}(s_{h+1}^k)$, never requiring a uniform bound over $[0, H]^{\mathcal{S}}$. Likewise, Phase 2 employs **two-fold subsampling** with a **Stack-of-Tapes coupling**, rendering the empirical kernels $\widetilde{P}_h(\cdot \mid s, a)$ conditionally independent across layers so that empirical Bernstein bounds apply per revealed reward $r \in \mathcal{R}$ without an $S$-dimensional covering number.
2. **Eliminating the $H^4 / \varepsilon$ burn-in factor.** Even without $S^2$, a single Q-learning run with learning rate $\alpha_t = \frac{H+1}{H+t}$ incurs a lower-order term $SAH^2 \iota \log K_0$ instead of $SAH \iota \log K_0$. Bounding the under-explored set $\{\bar{N} < \lambda_2\}$ (at threshold $\lambda_2 = \widetilde{\Theta}(H^2)$) via an unclipped inverse-count reward alone still yields $H \cdot \sum_{\mathcal{U}} d_h^{\pi^*} \lesssim H \cdot \frac{\lambda_2 SAH \log K_0}{K_0} = \widetilde{O}(SAH^4 / K_0)$, which forces $K_0 = \widetilde{\Omega}(SAH^4/\varepsilon)$ whenever $\varepsilon > 1/H$. We eliminate this $H^4/\varepsilon$ barrier by running $J + 1 = O(\log H)$ additional copies of Algorithm 1 with **clipped $0$–$1$ indicator rewards** $\tilde{r}_h^{(k)}(s, a) = \mathbb{I}(n_h^{(k)}(s, a) < 6 \cdot 2^j \Lambda_0)$ ($\Lambda_0 = 100 H \iota / \varepsilon$), whose clipped Bellman value upper-bounds the exact maximum trajectory hitting probability $\max_\pi \mathbb{P}_\pi(\exists h : n_h < 6 \cdot 2^j \Lambda_0)$. On the bottom tail $\mathcal{U}_0 = \{\bar{N} < \Lambda_0\}$, multiplying by $H$ gives $H \cdot \mathbb{P}_{\pi^*}(\text{hit } \mathcal{U}_0) = \widetilde{O}(SAH^3 / (\varepsilon K_0))$, saving a full factor of $H$. On each intermediate dyadic shell $\mathcal{M}_j = \{2^j \Lambda_0 \le \bar{N} < 2^{j+1} \Lambda_0\}$, pairing the hitting-probability stopping-time variance bound ($\le 2 H^2 p_j \propto 2^j \Lambda_0$) with the unclipped occupancy bound ($\sum_{\mathcal{M}_j} d_h^{\pi^*} \lesssim SAH^3 \iota / K_0$) and $m_h \gtrsim 2^j \Lambda_0$ via Cauchy–Schwarz cancels the scale $2^j \Lambda_0$ **identically**, leaving $\widetilde{O}(SAH^3 \iota / K_0) = O(\varepsilon^2 / \log H)$ per shell.

---

## 2. Preliminaries and Elementary Lemmas

When $H = 1$ or $A = 1$, transition dynamics do not influence optimal action selection (at $H = 1$ there are no transitions, and at $A = 1$ only one policy exists). Returning the deterministic greedy Markov policy $\widehat{\pi}_{r, h}(s) \in \arg\max_{a \in \mathcal{A}} r_h(s, a)$ for every $h \in [H]$ and $s \in \mathcal{S}$ after $N = 0$ episodes achieves $V_r^* - V_r^{\widehat{\pi}_r} = 0$ deterministically (while the displayed upper bound on $N$ is strictly positive since $S, A, H, M \ge 1$ and $\varepsilon, \delta \in (0, 1)$ imply $\ln(e H) \ge 1$ and $\ln(SAHM/(\varepsilon\delta)) > 0$). Henceforth we assume $H \ge 2$, $A \ge 2$, and $S, M \ge 1$.

### Lemma 2.1 (Q-Learning Weights)
*Fix $H \ge 1$ and define $\alpha_t := \frac{H + 1}{H + t}$ for every integer $t \ge 1$. For integers $1 \le i \le t$, define*
$$\alpha_t^i := \alpha_i \prod_{j=i+1}^{t} (1 - \alpha_j),$$
*with the empty product equal to $1$. Then for all integers $t \ge 1$ and $i \ge 1$:*
1. $\alpha_t^i > 0$ *for all* $1 \le i \le t$, *and* $\sum_{i=1}^t \alpha_t^i = 1$.
2. $\max_{1 \le i \le t} \alpha_t^i = \alpha_t = \frac{H+1}{H+t} \le \frac{2 H}{t}$, *and* $\sum_{i=1}^t (\alpha_t^i)^2 \le \frac{2 H}{t}$.
3. *For every integer* $N \ge i$, $\sum_{t=i}^N \alpha_t^i \le 1 + \frac{1}{H}$.

**Proof.**
(1) Since $\alpha_1 = 1$ and $\alpha_j \in (0, 1)$ for every $j \ge 2$, every $\alpha_t^i > 0$. By induction on $t$: at $t = 1$, $\alpha_1^1 = 1$; for $t \ge 2$, $\sum_{i=1}^t \alpha_t^i = \alpha_t + (1 - \alpha_t) \sum_{i=1}^{t-1} \alpha_{t-1}^i = \alpha_t + (1 - \alpha_t) = 1$.

(2) For $2 \le i \le t$,
$$\frac{\alpha_t^i}{\alpha_t^{i-1}} = \frac{\alpha_i}{\alpha_{i-1}(1 - \alpha_i)} = \frac{H + i - 1}{H + i} \cdot \frac{H + i}{i - 1} = \frac{H + i - 1}{i - 1} > 1.$$
Hence $\alpha_t^i$ is strictly increasing in $i$, so $\max_{1 \le i \le t} \alpha_t^i = \alpha_t^t = \alpha_t = \frac{H + 1}{H + t}$. Since $H \ge 1$ and $t \ge 1$, $(H + 1) t = H t + t \le 2 H t \le 2 H (H + t)$, giving $\alpha_t \le \frac{2 H}{t}$. Therefore $\sum_{i=1}^t (\alpha_t^i)^2 \le (\max_{1 \le i \le t} \alpha_t^i) \sum_{i=1}^t \alpha_t^i = \alpha_t \le \frac{2 H}{t}$.

(3) Fix $i \ge 1$ and define $c_t := \prod_{j=i+1}^t (1 - \alpha_j) = \prod_{j=i+1}^t \frac{j - 1}{H + j}$ for $t \ge i$ (so $c_i = 1$ and $\alpha_t^i = \alpha_i c_t$). For every $t \ge i$, $(H + t + 1) c_{t+1} = t c_t$, which rearranges to $H c_{t+1} = t c_t - (t + 1) c_{t+1}$. Summing from $t = i$ to $N - 1$ telescopes to
$$\sum_{t=i+1}^N c_t = \frac{1}{H}\bigl(i c_i - N c_N\bigr) \le \frac{i}{H}.$$
Adding $c_i = 1$ and multiplying by $\alpha_i = \frac{H + 1}{H + i}$ yields
$$\sum_{t=i}^N \alpha_t^i = \alpha_i \sum_{t=i}^N c_t \le \frac{H + 1}{H + i} \cdot \left(1 + \frac{i}{H}\right) = \frac{H + 1}{H} = 1 + \frac{1}{H}. \qquad \square$$

### Lemma 2.2 (Peeled Freedman Inequality)
*Let $(Z_1, \dots, Z_n)$ be a martingale difference sequence with respect to any finite filtration $(\mathcal{G}_j)_{j=0}^n$ (where $\mathcal{G}_0$ need not be trivial) such that $Z_j$ is $\mathcal{G}_j$-measurable, $\mathbb{E}[Z_j \mid \mathcal{G}_{j-1}] = 0$, and $|Z_j| \le b$ almost surely for all $j \in [n]$, with $b > 0$. Let $U := \sum_{j=1}^n \mathbb{E}[Z_j^2 \mid \mathcal{G}_{j-1}]$ and suppose $U \le U_{\max}$ almost surely for a deterministic constant $U_{\max} > 0$. Fix any $v_{\min} > 0$ and $\eta \ge 1$, and define*
$$L_{\mathrm{peel}} := \begin{cases} 1 & \text{if } U_{\max} \le v_{\min}, \\ \lceil \log_2(U_{\max} / v_{\min}) \rceil + 1 & \text{if } U_{\max} > v_{\min}. \end{cases}$$
*Then*
$$\mathbb{P}\!\left(\left|\sum_{j=1}^n Z_j\right| \ge \sqrt{4 \max(U, v_{\min})\,\eta} + \frac{b \eta}{3}\right) \le 2 L_{\mathrm{peel}}\, e^{-\eta}.$$

**Proof.**
For any deterministic $v > 0$, $\eta > 0$, and $\theta \in (0, 3/b)$, setting $\psi_b(\theta) := \frac{e^{\theta b} - 1 - \theta b}{b^2} \le \frac{\theta^2 / 2}{1 - \theta b / 3}$ and $M_m := \exp\!\left(\theta \sum_{j=1}^m Z_j - \psi_b(\theta) \sum_{j=1}^m \mathbb{E}[Z_j^2 \mid \mathcal{G}_{j-1}]\right)$ gives a non-negative supermartingale starting at $M_0 = 1$, hence $\mathbb{E}[M_n] \le 1$ regardless of whether $\mathcal{G}_0$ is trivial. Markov's inequality and optimizing $\theta = \frac{\sqrt{2 v \eta}}{v + \frac{b}{3}\sqrt{2 v \eta}} \in (0, 3/b)$ yield the two-sided Freedman bound
$$\mathbb{P}\!\left(\left|\sum_{j=1}^n Z_j\right| \ge \sqrt{2 v \eta} + \frac{b \eta}{3} \text{ and } U \le v\right) \le 2 e^{-\eta}.$$
If $U_{\max} \le v_{\min}$, applying this once with $v_0 = v_{\min}$ proves the claim since $U \le v_0 = \max(U, v_{\min})$ and $\sqrt{2 v_0 \eta} \le \sqrt{4 \max(U, v_{\min}) \eta}$. If $U_{\max} > v_{\min}$, define $v_\ell := 2^\ell v_{\min}$ for $\ell = 0, 1, \dots, L_{\mathrm{peel}} - 1$. Since $v_{L_{\mathrm{peel}} - 1} = 2^{\lceil \log_2(U_{\max}/v_{\min})\rceil} v_{\min} \ge U_{\max} \ge U$ almost surely, every sample path satisfies $U \le v_\ell \le 2 \max(U, v_{\min})$ for some $\ell \in \{0, \dots, L_{\mathrm{peel}} - 1\}$ (taking $\ell = 0$ if $U \le v_{\min}$ and the unique $\ell \ge 1$ with $v_{\ell - 1} < U \le v_\ell$ otherwise), whence $\sqrt{2 v_\ell \eta} \le \sqrt{4 \max(U, v_{\min}) \eta}$. A union bound over the $L_{\mathrm{peel}}$ deterministic levels $v_0, \dots, v_{L_{\mathrm{peel}} - 1}$ completes the proof. $\square$

### Lemma 2.3 (Multiplicative Martingale Bounds)
*Let $(Y_1, \dots, Y_n)$ be adapted to a filtration $(\mathcal{G}_j)_{j=0}^n$ with $Y_j \in [0, 1]$ almost surely, and set $\nu_j := \mathbb{E}[Y_j \mid \mathcal{G}_{j-1}]$. Then for any $\eta > 0$:*
1. $\mathbb{P}\!\left(\sum_{j=1}^n Y_j \ge 2 \sum_{j=1}^n \nu_j + 2 \eta\right) \le e^{-\eta}$.
2. $\mathbb{P}\!\left(\sum_{j=1}^n \nu_j \ge 2 \sum_{j=1}^n Y_j + 2 \eta\right) \le e^{-\eta}$.

**Proof.**
(1) For $y \in [0, 1]$, convexity of $y \mapsto e^{(\ln 2) y}$ gives $e^{(\ln 2) y} \le 1 + y$, so $\mathbb{E}[e^{(\ln 2) Y_j} \mid \mathcal{G}_{j-1}] \le 1 + \nu_j \le e^{\nu_j}$. Hence $Z_k := \exp\!\left(\sum_{j=1}^k ((\ln 2) Y_j - \nu_j)\right)$ is a non-negative supermartingale with $\mathbb{E}[Z_n] \le 1$. By Markov's inequality, $\mathbb{P}((\ln 2)\sum_{j=1}^n Y_j - \sum_{j=1}^n \nu_j \ge \eta) \le e^{-\eta}$. Since $1/\ln 2 < 2$, this implies (1).

(2) Similarly, convexity of $y \mapsto e^{-(\ln 2) y}$ on $[0, 1]$ gives $e^{-(\ln 2) y} \le 1 - \frac{1}{2} y$, so $\mathbb{E}[e^{-(\ln 2) Y_j} \mid \mathcal{G}_{j-1}] \le 1 - \frac{1}{2}\nu_j \le e^{-\nu_j/2}$, and $W_k := \exp\!\left(\sum_{j=1}^k (\frac{1}{2}\nu_j - (\ln 2) Y_j)\right)$ is a non-negative supermartingale with $\mathbb{E}[W_n] \le 1$. Markov's inequality yields $\mathbb{P}(\frac{1}{2}\sum_{j=1}^n \nu_j - (\ln 2)\sum_{j=1}^n Y_j \ge \eta) \le e^{-\eta}$, which implies (2) since $2 \ln 2 < 2$. $\square$

### Lemma 2.4 (Monotone Bernstein Pessimistic Operator and Empirical Bernstein Equivalence)
*Fix $H \ge 1$, $p \in \Delta(\mathcal{S})$, and $a > 0$. Define $g_a(p, \cdot) : [0, H]^{\mathcal{S}} \to \mathbb{R}$ by*
$$g_a(p, V) := p^\top V - \sqrt{a \, \mathrm{Var}_p(V) + a^2 H^2},$$
*where $\mathrm{Var}_p(V) := \sum_{s \in \mathcal{S}} p(s) (V(s) - p^\top V)^2$. Then:*
1. *(Exact Monotonicity)* *For all $V, W \in [0, H]^{\mathcal{S}}$ with $V(s) \le W(s)$ for every $s \in \mathcal{S}$, we have $g_a(p, V) \le g_a(p, W)$.*
2. *(Empirical Bernstein Equivalence)* *Let $Y_1, \dots, Y_m \stackrel{\mathrm{i.i.d.}}{\sim} q \in \Delta(\mathcal{S})$ ($m \ge 1$), let $\widetilde{q}(s) := \frac{1}{m}\sum_{i=1}^m \mathbb{I}(Y_i = s)$ be the empirical distribution, and fix any deterministic $V \in [0, H]^{\mathcal{S}}$ and $\eta \ge 1$. Set $a := \frac{8 \eta}{m}$ and define the bonus*
   $$b(V; \widetilde{q}, m, \eta) := \sqrt{a \, \mathrm{Var}_{\widetilde{q}}(V) + a^2 H^2} + 2 a H.$$
   *Then with probability at least $1 - 4 e^{-\eta}$, both inequalities hold simultaneously:*
   $$\left|\widetilde{q}^\top V - q^\top V\right| \le b(V; \widetilde{q}, m, \eta) \le \sqrt{\frac{12 \eta}{m}\,\mathrm{Var}_q(V)} + \frac{25 H \eta}{m}.$$

**Proof.**
(1) Let $\Delta(s) := W(s) - V(s) \ge 0$, $V_t := V + t \Delta \in [0, H]^{\mathcal{S}}$ for $t \in [0, 1]$, and $\varphi(t) := g_a(p, V_t)$. Since $D(t) := \sqrt{a\,\mathrm{Var}_p(V_t) + a^2 H^2} \ge a H > 0$, $\varphi$ is differentiable on $\mathbb{R}$ with
$$\frac{d}{dt}\mathrm{Var}_p(V_t) = 2 \sum_{s \in \mathcal{S}} p(s) (V_t(s) - p^\top V_t)(\Delta(s) - p^\top \Delta) = 2 \sum_{s \in \mathcal{S}} p(s) (V_t(s) - p^\top V_t)\Delta(s),$$
and therefore
$$\varphi'(t) = \sum_{s \in \mathcal{S}} p(s) \Delta(s) \left(1 - \frac{a (V_t(s) - p^\top V_t)}{\sqrt{a\,\mathrm{Var}_p(V_t) + a^2 H^2}}\right).$$
For every $t \in [0, 1]$ and $s \in \mathcal{S}$, $V_t \in [0, H]^{\mathcal{S}}$ implies $V_t(s) - p^\top V_t \le H$, hence $a (V_t(s) - p^\top V_t) \le a H \le D(t)$, so $\varphi'(t) \ge 0$ on $[0, 1]$. Thus $g_a(p, V) = \varphi(0) \le \varphi(1) = g_a(p, W)$.

(2) Write $X_i := V(Y_i) \in [0, H]$, $\mu_V := q^\top V$, $\sigma^2 := \mathrm{Var}_q(V)$, $\bar{X} := \widetilde{q}^\top V$, $Z_i := (X_i - \mu_V)^2 \in [0, H^2]$, and $\bar{Z} := \frac{1}{m}\sum_{i=1}^m Z_i$. Observe that $\mathbb{E}[Z_i] = \sigma^2$, $\mathrm{Var}(Z_i) \le \mathbb{E}[Z_i^2] \le H^2 \sigma^2$, and $\mathrm{Var}_{\widetilde{q}}(V) = \bar{Z} - (\bar{X} - \mu_V)^2$. Applying the two-sided Bernstein inequality to $\bar{X} - \mu_V$ and $\bar{Z} - \sigma^2$, with probability at least $1 - 4 e^{-\eta}$ both
$$|\bar{X} - \mu_V| \le \sqrt{\frac{2 \sigma^2 \eta}{m}} + \frac{H \eta}{3 m}, \qquad |\bar{Z} - \sigma^2| \le \sqrt{\frac{2 H^2 \sigma^2 \eta}{m}} + \frac{H^2 \eta}{3 m}$$
hold. Condition on this event. By AM–GM, $\sqrt{\frac{2 H^2 \sigma^2 \eta}{m}} \le \frac{1}{2}\sigma^2 + \frac{H^2 \eta}{m}$, so $|\bar{Z} - \sigma^2| \le \frac{1}{2}\sigma^2 + \frac{4 H^2 \eta}{3 m}$.

- *Upper bound on $b$:* Since $\mathrm{Var}_{\widetilde{q}}(V) \le \bar{Z} \le \frac{3}{2}\sigma^2 + \frac{4 H^2 \eta}{3 m}$ and $a = \frac{8 \eta}{m}$, subadditivity of $\sqrt{\cdot}$ gives
  $$b(V; \widetilde{q}, m, \eta) \le \sqrt{\frac{12 \eta}{m}\sigma^2 + \frac{32 H^2 \eta^2}{3 m^2} + \frac{64 H^2 \eta^2}{m^2}} + \frac{16 H \eta}{m} \le \sqrt{\frac{12 \eta}{m}\sigma^2} + \left(\sqrt{\frac{224}{3}} + 16\right)\frac{H \eta}{m} \le \sqrt{\frac{12 \eta}{m}\sigma^2} + \frac{25 H \eta}{m},$$
  since $\sqrt{224/3} + 16 < 25$.
- *Lower bound on $b$:* If $m < 16 \eta$, then $2 a H = \frac{16 H \eta}{m} > H \ge |\bar{X} - \mu_V|$, so $|\bar{X} - \mu_V| \le b$ trivially. If $m \ge 16 \eta$, then $(u + v)^2 \le 2 u^2 + 2 v^2$ yields
  $$(\bar{X} - \mu_V)^2 \le \frac{4 \sigma^2 \eta}{m} + \frac{2 H^2 \eta^2}{9 m^2} \le \frac{1}{4}\sigma^2 + \frac{H^2 \eta}{72 m}.$$
  Consequently, $\mathrm{Var}_{\widetilde{q}}(V) = \bar{Z} - (\bar{X} - \mu_V)^2 \ge \frac{1}{4}\sigma^2 - \frac{3 H^2 \eta}{2 m}$, so $\sigma^2 \le 4\,\mathrm{Var}_{\widetilde{q}}(V) + \frac{6 H^2 \eta}{m}$. Substituting into the Bernstein bound on $|\bar{X} - \mu_V|$ yields
  $$|\bar{X} - \mu_V| \le \sqrt{\frac{8 \eta}{m}\mathrm{Var}_{\widetilde{q}}(V) + \frac{12 H^2 \eta^2}{m^2}} + \frac{H \eta}{3 m} \le \sqrt{a\,\mathrm{Var}_{\widetilde{q}}(V) + a^2 H^2} + 2 a H = b(V; \widetilde{q}, m, \eta),$$
  since $12 < 64$ and $1/3 < 16$. $\square$

### Lemma 2.5 (Stopping-Time Variance Bound for Pessimistic Value Functions)
*Fix $H \ge 2$, a deterministic Markov policy $\pi$, a reward function $r$ with $r_h : \mathcal{S} \times \mathcal{A} \to [0, 1]$, and functions $W_1, \dots, W_H : \mathcal{S} \to [0, H]$ satisfying*
$$W_H(s) \le 1, \qquad W_h(s) \le r_h(s, \pi_h(s)) + (P_h W_{h+1})(s, \pi_h(s)) \qquad \forall h \in [H-1], \; \forall s \in \mathcal{S}.$$
*Let $\mathcal{B} \subseteq [H-1] \times \mathcal{S} \times \mathcal{A}$ be any subset, and on a trajectory $(s_1, a_1, \dots, s_H, a_H)$ generated by $\pi$, define the stopping time $\tau := \min(\{h \in [H-1] : (h, s_h, a_h) \in \mathcal{B}\} \cup \{H\})$. Then*
$$\sum_{(h, s, a) \in \mathcal{B}} d_h^\pi(s, a)\,\mathrm{Var}_{P_h}(W_{h+1})(s, a) \le 2 H^2\,\mathbb{P}_\pi(\tau \le H - 1).$$
*In particular, taking $\mathcal{B} = [H-1] \times \mathcal{S} \times \mathcal{A}$ gives $\sum_{h=1}^{H-1}\sum_{s, a} d_h^\pi(s, a)\,\mathrm{Var}_{P_h}(W_{h+1})(s, a) \le 2 H^2$.*

**Proof.**
Whenever $(h, s_h, a_h) \in \mathcal{B}$, we have $\tau \le h \le H - 1$, so
$$\sum_{(h, s, a) \in \mathcal{B}} d_h^\pi(s, a)\,\mathrm{Var}_{P_h}(W_{h+1})(s, a) \le \sum_{t=1}^{H-1} \mathbb{E}_\pi\!\left[\mathbb{I}(\tau = t) \sum_{h=t}^{H-1} \mathrm{Var}_{P_h}(W_{h+1})(s_h, a_h)\right].$$
For any $1 \le t \le h \le H - 1$, the event $\{\tau = t\}$ lies in $\mathcal{G}_t := \sigma(s_1, a_1, \dots, s_t, a_t) \subseteq \mathcal{G}_h$. By the tower and Markov properties, $\mathbb{E}_\pi[\mathbb{I}(\tau = t)\,\mathrm{Var}_{P_h}(W_{h+1})(s_h, a_h)] = \mathbb{E}_\pi[\mathbb{I}(\tau = t)(W_{h+1}(s_{h+1})^2 - (P_h W_{h+1}(s_h, a_h))^2)]$. Summing over $h = t, \dots, H - 1$ telescopes to
$$\sum_{h=t}^{H-1} \left(W_{h+1}(s_{h+1})^2 - (P_h W_{h+1}(s_h, a_h))^2\right) = W_H(s_H)^2 - W_t(s_t)^2 + \sum_{h=t}^{H-1} \left(W_h(s_h)^2 - (P_h W_{h+1}(s_h, a_h))^2\right).$$
For every $h \in \{t, \dots, H - 1\}$, since $W_h(s_h), (P_h W_{h+1})(s_h, a_h) \in [0, H]$ and $W_h(s_h) - (P_h W_{h+1})(s_h, a_h) \le r_h(s_h, a_h) \le 1$, we have
$$W_h(s_h)^2 - (P_h W_{h+1}(s_h, a_h))^2 = (W_h(s_h) + P_h W_{h+1}(s_h, a_h))(W_h(s_h) - P_h W_{h+1}(s_h, a_h)) \le 2 H.$$
Since $W_H(s_H)^2 \le 1$ and $-W_t(s_t)^2 \le 0$, the sum is bounded pointwise by $1 + 2 H(H - t) \le 1 + 2 H(H - 1) \le 2 H^2$. Multiplying by $\mathbb{I}(\tau = t)$, taking expectations, and summing over $t = 1, \dots, H - 1$ proves the bound. $\square$

---

## 3. Phase 1: Unified Monotone Bernstein Q-Learning for Decreasing Intrinsic Rewards

### 3.1 Algorithm 1: Monotone Bernstein Q-Learning (`MBQ`)

**Inputs:** Horizon $H \ge 2$, episode count $K_0 \ge 1$, confidence parameter $\iota_1 \ge 1$, and a deterministic count-dependent reward rule assigning stage-$h$ rewards $r_h^{(k)}(s, a) \in [0, 1]$ ($h \in [H-1]$, with $r_H^{(k)} \equiv 0$) as a non-increasing function of the prior visit count $n_h^{(k)}(s, a)$.

**Initialization:** Set $n_h^{(1)}(s, a) \leftarrow 0$, $Q_h^{(1)}(s, a) \leftarrow 1$, $V_h^{(1)}(s) \leftarrow 1$ for all $(h, s, a) \in [H-1] \times \mathcal{S} \times \mathcal{A}$, and $V_H^{(k)}(s) \leftarrow 0$ for all $k \ge 1$. Maintain empty visit histories $\mathcal{H}_{h,s,a} = []$.

**For episode $k = 1, \dots, K_0$:**
1. Set the deterministic Markov policy $\pi^{(k)}$ by $\pi_h^{(k)}(s) := \arg\max_{a \in \mathcal{A}} Q_h^{(k)}(s, a)$ for $h \in [H-1]$ (breaking ties deterministically) and a fixed action at $h = H$.
2. Observe $s_1^k \sim \mu$. For $h = 1, \dots, H - 1$, execute $a_h^k = \pi_h^{(k)}(s_h^k)$, observe $s_{h+1}^k \sim P_h(\cdot \mid s_h^k, a_h^k)$, and record $r_h^{(k)}(s_h^k, a_h^k)$ and $y_h^k := V_{h+1}^{(k)}(s_{h+1}^k)$.
3. **End-of-episode update:** Copy $n^{(k+1)} \leftarrow n^{(k)}$, $Q^{(k+1)} \leftarrow Q^{(k)}$. For each $h \in [H-1]$, with $(s, a) = (s_h^k, a_h^k)$:
   - Set $n_h^{(k+1)}(s, a) \leftarrow n_h^{(k)}(s, a) + 1$, let $t := n_h^{(k+1)}(s, a)$, and append $(r_h^{(k)}(s, a), y_h^k)$ to $\mathcal{H}_{h,s,a}$ as entry $(r_i, y_i)$ for $i = t$.
   - Using the weights $\alpha_t^i$ from Lemma 2.1 on $\mathcal{H}_{h,s,a} = [(r_1, y_1), \dots, (r_t, y_t)]$, compute
     $$\bar{y}_t := \sum_{i=1}^t \alpha_t^i y_i, \qquad \widehat{W}_t := \sum_{i=1}^t \alpha_t^i y_i^2 - \bar{y}_t^2 \ge 0, \qquad \beta_t(h, s, a) := 4\sqrt{\frac{H \iota_1}{t}\widehat{W}_t} + \frac{39 H \iota_1}{t},$$
     $$Q_h^{(k+1)}(s, a) \leftarrow \min\!\left\{1, \; \sum_{i=1}^t \alpha_t^i (r_i + y_i) + \beta_t(h, s, a)\right\}.$$
4. **Monotone value update:** For all $h \in [H-1]$ and $s \in \mathcal{S}$, set
   $$V_h^{(k+1)}(s) \leftarrow \min\!\left\{V_h^{(k)}(s), \; \max_{a \in \mathcal{A}} Q_h^{(k+1)}(s, a)\right\}.$$

**Output:** The uniform mixture policy $\pi_{\exp} := \mathrm{Unif}(\{\pi^{(1)}, \dots, \pi^{(K_0)}\})$.

### 3.2 Clipped Bellman Target and Martingale Notation

For each $k \in \{1, \dots, K_0 + 1\}$, define the **clipped optimal value function** $W^{(k)*}$ of $r^{(k)}$ by backward induction:
$$W_H^{(k)*}(s) := 0, \qquad W_h^{(k)*}(s) := \max_{a \in \mathcal{A}} \min\!\left\{1, \; r_h^{(k)}(s, a) + (P_h W_{h+1}^{(k)*})(s, a)\right\} \quad (h = H - 1, \dots, 1).$$
Since $r^{(k)}$ is non-increasing in $k$, $W_h^{(1)*}(s) \ge W_h^{(2)*}(s) \ge \dots \ge W_h^{(K_0+1)*}(s) \ge 0$ for every $(h, s)$.

Let $\mathcal{F}_{k-1}$ be the $\sigma$-algebra generated by episodes $1, \dots, k - 1$, and $\mathcal{F}_{k, h}$ the $\sigma$-algebra generated by $\mathcal{F}_{k-1}$ and $(s_1^k, a_1^k, \dots, s_h^k, a_h^k)$. For any $(h, s, a)$ and $t \in [K_0]$ with $n_h^{(K_0+1)}(s, a) \ge t$, let $1 \le k_1 < \dots < k_t \le K_0$ be the first $t$ episodes visiting $(h, s, a)$, and set
$$y_i := V_{h+1}^{(k_i)}(s_{h+1}^{k_i}), \quad \mu_i := (P_h V_{h+1}^{(k_i)})(s, a), \quad \sigma_i^2 := \mathrm{Var}_{P_h}(V_{h+1}^{(k_i)})(s, a),$$
$$\bar{y}_t := \sum_{i=1}^t \alpha_t^i y_i, \quad \bar{\mu}_t := \sum_{i=1}^t \alpha_t^i \mu_i, \quad M_t := \bar{y}_t - \bar{\mu}_t, \quad M_t^{(2)} := \sum_{i=1}^t \alpha_t^i \left(y_i^2 - P_h (V_{h+1}^{(k_i)})^2(s, a)\right),$$
$$W_t := \sum_{i=1}^t \alpha_t^i \sigma_i^2, \qquad D_t := \sum_{i=1}^t \alpha_t^i (\mu_i - \bar{\mu}_t)^2 = \sum_{i=1}^t \alpha_t^i \mu_i^2 - \bar{\mu}_t^2 \ge 0.$$
Define also
$$\Phi_h := \sum_{k=1}^{K_0} V_h^{(k)}(s_h^k), \qquad X := \max_{h \in [H-1]} \Phi_h, \qquad \mathcal{V} := \sum_{k=1}^{K_0}\sum_{h=1}^{H-1} \mathrm{Var}_{P_h}(V_{h+1}^{(k)})(s_h^k, a_h^k),$$
$$M_{\mathrm{lin}} := \sum_{k=1}^{K_0}\sum_{h=1}^{H-1} \left(V_{h+1}^{(k)}(s_{h+1}^k) - P_h V_{h+1}^{(k)}(s_h^k, a_h^k)\right), \qquad M_{\mathrm{quad}} := \sum_{k=1}^{K_0}\sum_{h=1}^{H-1} \left((V_{h+1}^{(k)}(s_{h+1}^k))^2 - P_h (V_{h+1}^{(k)})^2(s_h^k, a_h^k)\right).$$

### Lemma 3.1 (Phase 1 Concentration Event)
*Fix $\delta_1 \in (0, 1)$ and set $\iota_1 := \ln\!\left(\frac{10 S A H K_0 \log_2(16 K_0 H)}{\delta_1}\right) \ge 1$. Define $\mathcal{E}_{\mathrm{MBQ}}$ to be the event that all of the following hold:*
1. *For every $(h, s, a) \in [H-1] \times \mathcal{S} \times \mathcal{A}$ and every $t \in [K_0]$ with $n_h^{(K_0+1)}(s, a) \ge t$:*
   $$|M_t(h, s, a)| \le \sqrt{\frac{8 H \iota_1}{t} W_t(h, s, a)} + \frac{3 H \iota_1}{t}, \qquad |M_t^{(2)}(h, s, a)| \le \sqrt{\frac{32 H \iota_1}{t} W_t(h, s, a)} + \frac{3 H \iota_1}{t}.$$
2. $|M_{\mathrm{lin}}| \le \sqrt{4 \mathcal{V} \iota_1} + 3 \iota_1$ *and* $|M_{\mathrm{quad}}| \le \sqrt{16 \mathcal{V} \iota_1} + 3 \iota_1$.
3. $\sum_{k=1}^{K_0} \mathbb{E}_{s_1 \sim \mu}[V_1^{(k)}(s_1)] \le 2 \Phi_1 + 2 \iota_1$.
4. *For every $(h, s, a) \in [H-1] \times \mathcal{S} \times \mathcal{A}$, $n_h^{(K_0+1)}(s, a) \le 2 K_0 d_h^{\pi_{\exp}}(s, a) + 2 \iota_1$.*

*Then $\mathbb{P}(\mathcal{E}_{\mathrm{MBQ}}) \ge 1 - \delta_1$.*

**Proof.**
- *Part (1):* Fix $(h, s, a)$ and $t \in [K_0]$. Define the filtration $\mathcal{G}_{k-1} := \mathcal{F}_{k, h}$ ($k \in [K_0]$), $\mathcal{G}_{K_0} := \mathcal{F}_{K_0}$, and set $w_k := \mathbb{I}(s_h^k = s, a_h^k = a, n_h^{(k)}(s, a) < t) \cdot \alpha_t^{n_h^{(k)}(s, a) + 1}$. Then $Z_k := w_k (V_{h+1}^{(k)}(s_{h+1}^k) - P_h V_{h+1}^{(k)}(s, a))$ is $\mathcal{G}_k$-measurable ($\mathcal{F}_k \subseteq \mathcal{F}_{k+1, h}$ for $k < K_0$), $w_k$ and $V_{h+1}^{(k)}$ are $\mathcal{G}_{k-1}$-measurable, $\mathbb{E}[Z_k \mid \mathcal{G}_{k-1}] = 0$, $|Z_k| \le \frac{2 H}{t} =: b$ by Lemma 2.1(2), and $U := \sum_{k=1}^{K_0} \mathbb{E}[Z_k^2 \mid \mathcal{G}_{k-1}] = \sum_{k=1}^{K_0} w_k^2 \mathrm{Var}_{P_h}(V_{h+1}^{(k)})(s, a) \le \frac{2 H}{t} \sum_k w_k \mathrm{Var}_{P_h}(V_{h+1}^{(k)})(s, a) \le \frac{2 H}{t} =: U_{\max}$. Applying Lemma 2.2 with $v_{\min} = H^2 / t^2$ and $\eta = \iota_1 \ge 1$ gives $U_{\max}/v_{\min} = 2 t / H \le 2 K_0$, $L_{\mathrm{peel}} \le \log_2(8 K_0)$, and (whenever $n_h^{(K_0+1)}(s, a) \ge t$) $|M_t| \le \sqrt{\frac{8 H \iota_1}{t} W_t} + \frac{2 H \sqrt{\iota_1}}{t} + \frac{2 H \iota_1}{3 t} \le \sqrt{\frac{8 H \iota_1}{t} W_t} + \frac{3 H \iota_1}{t}$ with failure probability at most $2 \log_2(8 K_0) e^{-\iota_1}$. For $M_t^{(2)}$, using $\mathrm{Var}(Y^2) \le 4 \mathrm{Var}(Y)$ for $Y \in [0, 1]$, we get $U^{(2)} \le \frac{8 H}{t} W_t \le \frac{8 H}{t}$ and $L_{\mathrm{peel}} \le \log_2(32 K_0)$, yielding $|M_t^{(2)}| \le \sqrt{\frac{32 H \iota_1}{t} W_t} + \frac{3 H \iota_1}{t}$ with failure probability at most $2 \log_2(32 K_0) e^{-\iota_1}$. Summing over $(h, s, a, t)$ contributes at most $4 S A H K_0 \log_2(16 K_0 H) e^{-\iota_1}$.
- *Part (2):* Indexing pairs $(k, h) \in [K_0] \times [H-1]$ lexicographically by $j = (k - 1)(H - 1) + h$ with $\mathcal{G}_{j-1} := \mathcal{F}_{k, h}$ and $\mathcal{G}_{K_0(H-1)} := \mathcal{F}_{K_0}$, both $M_{\mathrm{lin}}$ and $M_{\mathrm{quad}}$ are sums of martingale differences bounded by $b = 1$ with conditional variance sums $\mathcal{V} \le K_0 H$ and $\le 4 \mathcal{V} \le 4 K_0 H$. Lemma 2.2 with $v_{\min} = 1$ yields failure probability at most $4 \log_2(16 K_0 H) e^{-\iota_1}$.
- *Part (3):* Lemma 2.3(2) on $Y_k := V_1^{(k)}(s_1^k) \in [0, 1]$ with $\nu_k = \mathbb{E}_{s_1 \sim \mu}[V_1^{(k)}(s_1)]$ gives failure probability at most $e^{-\iota_1}$.
- *Part (4):* Lemma 2.3(1) on $Y_k := \mathbb{I}(s_h^k = s, a_h^k = a)$ with $\sum_{k=1}^{K_0} \nu_k = K_0 d_h^{\pi_{\exp}}(s, a)$ and a union bound over $(h, s, a)$ gives failure probability at most $S A H e^{-\iota_1}$.

Summing all four terms yields at most $(4 S A H K_0 + 4 + 1 + S A H)\log_2(16 K_0 H) e^{-\iota_1} \le 10 S A H K_0 \log_2(16 K_0 H) e^{-\iota_1} = \delta_1$. $\square$

### Lemma 3.2 (Empirical Variance Coupling, Optimism, and Pointwise Bellman Dominance)
*On the event $\mathcal{E}_{\mathrm{MBQ}}$:*
1. *For every $(h, s, a) \in [H-1] \times \mathcal{S} \times \mathcal{A}$ and $t \in [K_0]$ with $n_h^{(K_0+1)}(s, a) \ge t$:*
   $$|M_t(h, s, a)| \le \beta_t(h, s, a) \le 4\sqrt{\frac{H \iota_1}{t}\left(\frac{3}{2} W_t(h, s, a) + D_t(h, s, a)\right)} + \frac{75 H \iota_1}{t}.$$
2. *(Monotone Optimism)* *For all $k \in [K_0]$, $h \in [H]$, and $s \in \mathcal{S}$, $V_h^{(k)}(s) \ge W_h^{(k)*}(s)$.*
3. *(Pointwise Bellman Dominance)* *For all $k \in [K_0]$ and $h \in [H-1]$, $V_h^{(k)}(s_h^k) \ge (P_h V_{h+1}^{(k)})(s_h^k, a_h^k)$.*

**Proof.**
(1) From $\widehat{W}_t - (W_t + D_t) = M_t^{(2)} - (\bar{y}_t + \bar{\mu}_t) M_t$ and $\bar{y}_t, \bar{\mu}_t \in [0, 1]$, on $\mathcal{E}_{\mathrm{MBQ}}$ we obtain
$$|\widehat{W}_t - (W_t + D_t)| \le (\sqrt{32} + 2\sqrt{8})\sqrt{\frac{H \iota_1}{t} W_t} + \frac{9 H \iota_1}{t} \le 12\sqrt{\frac{H \iota_1}{t} W_t} + \frac{9 H \iota_1}{t} \le \frac{1}{2} W_t + \frac{81 H \iota_1}{t}.$$
Since $D_t \ge 0$, this gives $W_t \le 2 \widehat{W}_t + \frac{162 H \iota_1}{t}$ and $\widehat{W}_t \le \frac{3}{2} W_t + D_t + \frac{81 H \iota_1}{t}$. Plugging the former into $|M_t|$ yields $|M_t| \le \sqrt{\frac{16 H \iota_1}{t}\widehat{W}_t + \frac{1296 H^2 \iota_1^2}{t^2}} + \frac{3 H \iota_1}{t} \le 4\sqrt{\frac{H \iota_1}{t}\widehat{W}_t} + \frac{39 H \iota_1}{t} = \beta_t$; plugging the latter into $\beta_t$ gives $\beta_t \le 4\sqrt{\frac{H \iota_1}{t}(\frac{3}{2}W_t + D_t)} + (39 + 36)\frac{H \iota_1}{t}$.

(2) By induction on $k$: at $k = 1$, $V_h^{(1)} = 1 \ge W_h^{(1)*}$ ($h < H$) and $V_H^{(1)} = 0 = W_H^{(1)*}$. For $k \ge 2$ and $h < H$, if $t = n_h^{(k)}(s, a) = 0$ then $Q_h^{(k)}(s, a) = 1 \ge \min\{1, r_h^{(k)} + P_h W_{h+1}^{(k)*}\}$. If $t \ge 1$, then Part (1), monotonicity of $r^{(\cdot)}$ and $W^{(\cdot)*}$, and the induction hypothesis give
$$\sum_{i=1}^t \alpha_t^i (r_h^{(k_i)}(s, a) + y_i) + \beta_t \ge \sum_{i=1}^t \alpha_t^i (r_h^{(k_i)}(s, a) + P_h V_{h+1}^{(k_i)}(s, a)) \ge r_h^{(k)}(s, a) + P_h W_{h+1}^{(k)*}(s, a).$$
Applying $\min\{1, \cdot\}$, maximizing over $a$, and intersecting with $V_h^{(k-1)}(s) \ge W_h^{(k-1)*}(s) \ge W_h^{(k)*}(s)$ yields $V_h^{(k)}(s) \ge W_h^{(k)*}(s)$.

(3) Fix $k, h$ and let $(s, a) = (s_h^k, a_h^k)$. Since $V_h^{(k)}(s) = \min_{1 \le j \le k} \max_{a'} Q_h^{(j)}(s, a')$, pick $j^* \in [k]$ attaining the minimum; then $V_h^{(k)}(s) \ge Q_h^{(j^*)}(s, a)$. If $t^* = n_h^{(j^*)}(s, a) = 0$, $Q_h^{(j^*)}(s, a) = 1 \ge P_h V_{h+1}^{(k)}(s, a)$. If $t^* \ge 1$, Part (1), $r \ge 0$, and monotonicity $V_{h+1}^{(k_i)} \ge V_{h+1}^{(k)}$ (as $k_i < j^* \le k$) give $Q_h^{(j^*)}(s, a) \ge \min\{1, \sum_{i=1}^{t^*} \alpha_{t^*}^i P_h V_{h+1}^{(k_i)}(s, a)\} \ge (P_h V_{h+1}^{(k)})(s, a)$. $\square$

### Lemma 3.3 (Drift Variance Bound for Monotone Value Sequences)
*On the event $\mathcal{E}_{\mathrm{MBQ}}$:*
$$\sum_{h=1}^{H-1} \sum_{s, a} \sum_{t=1}^{n_h^{(K_0+1)}(s, a) - 1} D_t(h, s, a) \le X, \qquad \sum_{h=1}^{H-1} \sum_{s, a} \sum_{t=1}^{n_h^{(K_0+1)}(s, a) - 1} W_t(h, s, a) \le 2 \mathcal{V}.$$

**Proof.**
Fix $(h, s, a)$ with total visit count $n := n_h^{(K_0+1)}(s, a)$. Since $V_{h+1}^{(k)}$ is non-increasing in $k$, $1 \ge \mu_1 \ge \dots \ge \mu_n \ge 0$. Because $\bar{\mu}_t$ minimizes $c \mapsto \sum_{i=1}^t \alpha_t^i (\mu_i - c)^2$ and $0 \le \mu_i - \mu_t \le 1$ for $i \le t$,
$$D_t \le \sum_{i=1}^t \alpha_t^i (\mu_i - \mu_t)^2 \le \sum_{i=1}^t \alpha_t^i \mu_i - \mu_t.$$
Summing over $t = 1, \dots, n - 1$ and applying Lemma 2.1(3) gives $\sum_{t=1}^{n-1} D_t \le \sum_{i=1}^{n-1} \mu_i (\sum_{t=i}^{n-1} \alpha_t^i - 1) \le \frac{1}{H}\sum_{i=1}^n \mu_i$. Summing over $(h, s, a)$ and applying Lemma 3.2(3) yields $\sum D_t \le \frac{1}{H}\sum_{h=1}^{H-1} \Phi_h \le X$. Likewise, swapping sums and applying Lemma 2.1(3) gives $\sum_{t=1}^{n-1} W_t = \sum_{i=1}^{n-1} \sigma_i^2 \sum_{t=i}^{n-1} \alpha_t^i \le 2 \sum_{i=1}^n \sigma_i^2$, which sums over $(h, s, a)$ to at most $2 \mathcal{V}$. $\square$

### Theorem 3.4 (Unified Phase 1 Guarantee for Algorithm 1)
*Define $R_{\mathrm{tot}} := \sum_{k=1}^{K_0} \sum_{h=1}^{H-1} r_h^{(k)}(s_h^k, a_h^k)$ and $L := S A H^2 \iota_1 (1 + \ln(1 + K_0))$. On the event $\mathcal{E}_{\mathrm{MBQ}}$:*
$$\sum_{k=1}^{K_0} \mathbb{E}_{s_1 \sim \mu}\!\left[W_1^{(k)*}(s_1)\right] \le 5924\, L + 180\, R_{\mathrm{tot}}.$$

**Proof.**
Condition on $\mathcal{E}_{\mathrm{MBQ}}$. Set $R_h := \sum_{k=1}^{K_0} r_h^{(k)}(s_h^k, a_h^k)$, $B_h := \sum_{k=1}^{K_0} \mathbb{I}(t_h^k \ge 1) \beta_{t_h^k}(h, s_h^k, a_h^k)$ where $t_h^k := n_h^{(k)}(s_h^k, a_h^k)$, and $B_{\mathrm{tot}} := \sum_{h=1}^{H-1} B_h$. Note $S A H \le L$ and $\iota_1 \le L$.

*Step 1 (Unrolling $\Phi_h$).* For each $h \in [H-1]$, $V_h^{(k)}(s_h^k) \le Q_h^{(k)}(s_h^k, a_h^k)$. First visits ($t_h^k = 0$) contribute at most $S A$; summing over $t_h^k \ge 1$ and applying Lemma 2.1(3) yields
$$\Phi_h \le S A + \left(1 + \frac{1}{H}\right) R_h + B_h + \left(1 + \frac{1}{H}\right) \Phi_{h+1}. \tag{3.1}$$
Unrolling (3.1) from any $h_0 \in [H-1]$ (using $\Phi_H = 0$ and $(1 + \frac{1}{H})^{H-1} < e$) gives
$$X = \max_{h_0 \in [H-1]} \Phi_{h_0} \le e\bigl(S A H + R_{\mathrm{tot}} + B_{\mathrm{tot}}\bigr) \le e\bigl(L + R_{\mathrm{tot}} + B_{\mathrm{tot}}\bigr). \tag{3.2}$$

*Step 2 (Variance telescoping).* Re-indexing $\mathcal{V} = -M_{\mathrm{quad}} - \sum_{k=1}^{K_0} V_1^{(k)}(s_1^k)^2 + \sum_{k=1}^{K_0}\sum_{h=1}^{H-1}(V_h^{(k)}(s_h^k)^2 - (P_h V_{h+1}^{(k)}(s_h^k, a_h^k))^2)$ and applying Lemma 3.2(3) ($0 \le V_h^{(k)} - P_h V_{h+1}^{(k)}$ and $V_h^{(k)} + P_h V_{h+1}^{(k)} \le 2$) together with (3.1) yields
$$\mathcal{V} \le |M_{\mathrm{quad}}| + 2 \sum_{h=1}^{H-1} \left(\Phi_h - \sum_{k=1}^{K_0} P_h V_{h+1}^{(k)}(s_h^k, a_h^k)\right) \le |M_{\mathrm{quad}}| + 2\bigl(S A H + 2 R_{\mathrm{tot}} + B_{\mathrm{tot}} + X + |M_{\mathrm{lin}}|\bigr).$$
By Lemma 3.1(2) and AM–GM ($8\sqrt{\mathcal{V}\iota_1} \le \frac{1}{2}\mathcal{V} + 32\iota_1$),
$$\mathcal{V} \le 86\, L + 8\, R_{\mathrm{tot}} + 4\, B_{\mathrm{tot}} + 4\, X. \tag{3.3}$$

*Step 3 (Self-bounding fixed point).* By Lemma 3.2(1), Cauchy–Schwarz, $\sum_{t=1}^{K_0} \frac{1}{t} \le 1 + \ln(1 + K_0)$, and Lemma 3.3,
$$B_{\mathrm{tot}} \le 4\sqrt{L \cdot (3 \mathcal{V} + X)} + 75\, L. \tag{3.4}$$
Substituting (3.2) and (3.3) gives $3\mathcal{V} + X \le 258 L + 24 R_{\mathrm{tot}} + 12 B_{\mathrm{tot}} + 13 X \le 294 L + 60 R_{\mathrm{tot}} + 48 B_{\mathrm{tot}}$. Plugging into (3.4) and applying $\sqrt{u+v+w} \le \sqrt{u}+\sqrt{v}+\sqrt{w}$, $4\sqrt{294} < 69$, $4\sqrt{60 L R_{\mathrm{tot}}} \le 16 L + 16 R_{\mathrm{tot}}$, and $4\sqrt{48 L B_{\mathrm{tot}}} \le \frac{1}{2} B_{\mathrm{tot}} + 384 L$ yields $\frac{1}{2} B_{\mathrm{tot}} \le 544 L + 16 R_{\mathrm{tot}}$, hence $B_{\mathrm{tot}} \le 1088 L + 32 R_{\mathrm{tot}}$. Substituting back into (3.2) gives $X \le e(1089 L + 33 R_{\mathrm{tot}}) \le 2961 L + 90 R_{\mathrm{tot}}$. Finally, Lemmas 3.2(2) and 3.1(3) yield
$$\sum_{k=1}^{K_0} \mathbb{E}_\mu[W_1^{(k)*}] \le \sum_{k=1}^{K_0} \mathbb{E}_\mu[V_1^{(k)}] \le 2 \Phi_1 + 2 \iota_1 \le 2 X + 2 L \le 5924\, L + 180\, R_{\mathrm{tot}}. \qquad \square$$

### Corollary 3.5 (Unclipped Inverse-Count Coverage)
*Fix any $\iota \ge \iota_1$ and run Algorithm 1 with $r_h^{(k)}(s, a) := \frac{1}{H}\frac{\lambda_2}{n_h^{(k)}(s, a) + \lambda_2}$ ($h \in [H-1]$), where $\lambda_2 := 100 H^2 \iota$, producing $\pi_{\exp}^{(\star)}$. Then on $\mathcal{E}_{\mathrm{MBQ}}$, for every policy $\pi$:*
$$\sum_{h=1}^{H-1} \sum_{s, a} \frac{d_h^\pi(s, a)}{K_0 d_h^{\pi_{\exp}^{(\star)}}(s, a) + \lambda_2} \le \frac{479\, S A H\,(1 + \ln(1 + K_0))}{K_0}.$$

**Proof.**
Since $\sum_{h=1}^{H-1} r_h^{(k)}(s_h, a_h) < 1$, clipping never activates, so $\mathbb{E}_\mu[W_1^{(k)*}] = V_{r^{(k)}}^* \ge V_{r^{(k)}}^\pi \ge V_{r^{(K_0+1)}}^\pi$. Deterministically, writing $\mathrm{LogK} := 1 + \ln(1 + K_0)$,
$$R_{\mathrm{tot}} \le \frac{S A (H - 1)}{H}\left(1 + \lambda_2 \ln\!\left(1 + \frac{K_0}{\lambda_2}\right)\right) \le S A \lambda_2 \mathrm{LogK} = 100\, S A H^2 \iota\,\mathrm{LogK}.$$
Theorem 3.4 gives $\sum_{k=1}^{K_0} V_{r^{(k)}}^\pi \le 23{,}924\, S A H^2 \iota\,\mathrm{LogK}$. By Lemma 3.1(4) and $\lambda_2 \ge 2 \iota_1$, $n_h^{(K_0+1)}(s, a) + \lambda_2 \le 2(K_0 d_h^{\pi_{\exp}^{(\star)}}(s, a) + \lambda_2)$. Thus $K_0 \frac{\lambda_2}{2 H} \sum_{h,s,a} \frac{d_h^\pi(s,a)}{K_0 d_h^{\pi_{\exp}^{(\star)}}(s,a) + \lambda_2} \le 23{,}924\, S A H^2 \iota\,\mathrm{LogK}$; multiplying by $\frac{2 H}{K_0 \lambda_2}$ yields $\frac{47848}{100}\frac{S A H\,\mathrm{LogK}}{K_0} \le \frac{479\, S A H\,\mathrm{LogK}}{K_0}$. $\square$

### Corollary 3.6 (Clipped $0$–$1$ Indicator Hitting-Probability Control)
*Fix any $\iota \ge \iota_1$ and $\Lambda \ge 100 H \iota$, set $\Lambda' := 6 \Lambda$, and run Algorithm 1 with $\tilde{r}_h^{(k)}(s, a) := \mathbb{I}(n_h^{(k)}(s, a) < \Lambda')$ ($h \in [H-1]$), producing $\pi_{\exp}'$. Let $\mathcal{B}(\Lambda) := \{(h, s, a) \in [H-1] \times \mathcal{S} \times \mathcal{A} : K_0 d_h^{\pi_{\exp}'}(s, a) < 2 \Lambda\}$. Then on $\mathcal{E}_{\mathrm{MBQ}}$, for every policy $\pi$:*
$$\mathbb{P}_\pi\!\left(\exists h \in [H-1] : (h, s_h, a_h) \in \mathcal{B}(\Lambda)\right) \le \frac{1140\,\Lambda\, S A H\,(1 + \ln(1 + K_0))}{K_0}.$$

**Proof.**
Let $\mathcal{S}_{K_0+1} := \{(h, s, a) : n_h^{(K_0+1)}(s, a) < \Lambda'\}$. On $\mathcal{E}_{\mathrm{MBQ}}$, Lemma 3.1(4) gives $n_h^{(K_0+1)}(s, a) < 4 \Lambda + 2 \iota_1 < 6 \Lambda = \Lambda'$ on $\mathcal{B}(\Lambda)$, so $\mathcal{B}(\Lambda) \subseteq \mathcal{S}_{K_0+1}$. Backward induction on $h = H, \dots, 1$ shows that for any (even history-dependent) policy $\pi$, the tail hitting probability satisfies $\mathbb{P}_\pi(\exists h \in [H-1] : (h, s_h, a_h) \in \mathcal{S}_{K_0+1}) \le \mathbb{E}_\mu[W_1^{(K_0+1)*}]$. Deterministically, each $(h, s, a)$ receives reward $1$ at most $\lceil \Lambda' \rceil \le \Lambda' + 1$ times, and since $\Lambda' \ge 600 H \iota > H - 1$, $R_{\mathrm{tot}} \le S A (H - 1)(\Lambda' + 1) \le S A H \Lambda' = 6 \Lambda S A H$. Since $5924 H \iota_1 \le 60 \Lambda$, Theorem 3.4 gives
$$K_0\,\mathbb{P}_\pi(\exists h : (h, s_h, a_h) \in \mathcal{B}(\Lambda)) \le \sum_{k=1}^{K_0} \mathbb{E}_\mu[W_1^{(k)*}] \le (60 + 1080)\,\Lambda\, S A H\,\mathrm{LogK} = 1140\,\Lambda\, S A H\,\mathrm{LogK}. \qquad \square$$

---

## 4. Full Algorithm, Two-Fold Subsampling, and Monotone VI-LCB

### 4.1 Algorithm 2: Burn-in-Free Reward-Agnostic Exploration and Planning

**Inputs:** $S, A, H, M \ge 1$, $\varepsilon \in (0, 1)$, $\delta \in (0, 1)$.
- If $H = 1$ or $A = 1$: collect $N = 0$ episodes; upon receiving $\mathcal{R}$, return $\widehat{\pi}_{r, h}(s) \in \arg\max_{a \in \mathcal{A}} r_h(s, a)$ for all $r \in \mathcal{R}$, $h \in [H]$, $s \in \mathcal{S}$.
- Otherwise ($H \ge 2, A \ge 2$), set the explicit closed-form parameters:
  $$J := \max\!\left\{0, \; \lceil \log_2(\varepsilon H) \rceil\right\}, \qquad L_0 := J + 2, \qquad C_{\mathrm{alg}} := 4 \times 10^6,$$
  $$P_{\mathrm{param}} := C_{\mathrm{alg}}\,\frac{S A H^3}{\varepsilon^2}\,L_0, \qquad Q_{\mathrm{param}} := \max\!\left\{\frac{20 L_0 S A H}{\delta}, \; \frac{24 S A H M}{\delta}\right\}, \qquad R_{\mathrm{param}} := P_{\mathrm{param}} Q_{\mathrm{param}} H,$$
  $$K_0 := \left\lceil 16\, P_{\mathrm{param}} (\ln R_{\mathrm{param}})^2 \right\rceil, \qquad K := L_0 K_0,$$
  $$\iota_1 := \ln\!\left(\frac{20 L_0 S A H K_0 \log_2(16 K_0 H)}{\delta}\right), \qquad \iota_2 := \ln\!\left(\frac{24 S A H M}{\delta}\right), \qquad \iota := \max\{\iota_1, \iota_2\},$$
  $$\lambda_2 := 100 H^2 \iota, \qquad \Lambda_0 := \frac{100 H \iota}{\varepsilon}.$$

**Phase 1 ($N_1 = L_0 K_0 = K$ episodes):** Execute $L_0 = J + 2$ independent $K_0$-episode runs of Algorithm 1 with confidence parameter $\iota_1$: Run $\star$ with smooth reward $\frac{1}{H}\frac{\lambda_2}{n + \lambda_2}$ producing $\pi_{\exp}^{(\star)}$, and Runs $j = 0, \dots, J$ with $0$–$1$ indicator rewards $\mathbb{I}(n < 6 \cdot 2^j \Lambda_0)$ producing $\pi_{\exp}^{(j)}$. Define the uniform combined mixture
$$\pi_{\exp} := \frac{1}{L_0}\pi_{\exp}^{(\star)} + \frac{1}{L_0}\sum_{j=0}^J \pi_{\exp}^{(j)}.$$

**Phase 2 ($N_2 = 2 K$ episodes):**
1. Draw $K$ i.i.d. episodes from $\pi_{\exp}$ to form $\mathcal{D}_{\mathrm{aux}}$ with empirical visit counts $N_h^{\mathrm{aux}}(s, a)$.
2. Compute trimmed counts from $\mathcal{D}_{\mathrm{aux}}$ alone:
   $$m_h^{\mathrm{aux}}(s, a) := \max\!\left\{0, \; \left\lfloor N_h^{\mathrm{aux}}(s, a) - 3\sqrt{N_h^{\mathrm{aux}}(s, a)\,\iota_2} - 7 \iota_2 \right\rfloor\right\}.$$
3. Draw $K$ fresh i.i.d. episodes from $\pi_{\exp}$ to form $\mathcal{D}_{\mathrm{main}}$ with counts $N_h^{\mathrm{main}}(s, a)$.
4. Set $m_h(s, a) := m_h^{\mathrm{aux}}(s, a)\,\mathbb{I}(N_h^{\mathrm{main}}(s, a) \ge m_h^{\mathrm{aux}}(s, a))$. Whenever $m_h(s, a) \ge 1$, form $\widetilde{P}_h(\cdot \mid s, a) \in \Delta(\mathcal{S})$ using **only the first $m_h(s, a)$ transitions** out of $(h, s, a)$ observed in $\mathcal{D}_{\mathrm{main}}$.

**Phase 3 ($0$ episodes):** Upon receiving $\mathcal{R}$, for each $r \in \mathcal{R}$ run **Monotone Bernstein VI-LCB**:
- Set $\widehat{Q}_H(s, a) := r_H(s, a)$, $\widehat{V}_H(s) := \max_a r_H(s, a)$, and $\widehat{\pi}_{r, H}(s) := \arg\max_a r_H(s, a)$.
- For $h = H - 1, \dots, 1$ and $(s, a) \in \mathcal{S} \times \mathcal{A}$: set $\widehat{Q}_h(s, a) := 0$ if $m_h(s, a) = 0$; otherwise set $a_h(s, a) := \frac{8 \iota_2}{m_h(s, a)}$, $b_h(V; s, a) := \sqrt{a_h(s, a)\,\mathrm{Var}_{\widetilde{P}_h}(V)(s, a) + a_h(s, a)^2 H^2} + 2 a_h(s, a) H$, and
  $$\widehat{Q}_h(s, a) := \min\!\left\{H, \; \max\!\left\{0, \; r_h(s, a) + (\widetilde{P}_h \widehat{V}_{h+1})(s, a) - b_h(\widehat{V}_{h+1}; s, a)\right\}\right\}.$$
  Set $\widehat{V}_h(s) := \max_a \widehat{Q}_h(s, a)$ and $\widehat{\pi}_{r, h}(s) := \arg\max_a \widehat{Q}_h(s, a)$.
- Return $\{\widehat{\pi}_r : r \in \mathcal{R}\}$.

Total episodes collected: $N = N_1 + N_2 = 3 K = 3 L_0 K_0$.

### Lemma 4.1 (Two-Fold Subsampling and Stack-of-Tapes Decoupling)
*Condition on Phase 1 (fixing $\pi_{\exp}$) and set $\bar{N}_h(s, a) := K d_h^{\pi_{\exp}}(s, a)$. For each $r \in \mathcal{R}$, fix a Bellman-optimal deterministic Markov policy $\pi_r^*$ (satisfying $\pi_{r, h}^*(s) \in \arg\max_a Q_{r, h}^*(s, a)$ for all $h, s$). Define the pessimistic evaluation $\underline{V}_r^{\pi_r^*}$ by $\underline{V}_{r, H}^{\pi_r^*}(s) := r_H(s, \pi_{r, H}^*(s))$ and backward recursion using the same VI-LCB operator at $a^* = \pi_{r, h}^*(s)$. Then there is an event $\mathcal{E}_2$ with $\mathbb{P}(\mathcal{E}_2 \mid \text{Phase 1}) \ge 1 - \frac{\delta}{2}$ on which:*
1. *For every $(h, s, a) \in [H-1] \times \mathcal{S} \times \mathcal{A}$, $m_h^{\mathrm{aux}}(s, a) \le N_h^{\mathrm{main}}(s, a)$, so $m_h(s, a) = m_h^{\mathrm{aux}}(s, a)$.*
2. *For every $(h, s, a)$ with $\bar{N}_h(s, a) \ge 100 \iota_2$, we have $m_h(s, a) \ge \frac{1}{4}\bar{N}_h(s, a) \ge 1$.*
3. *For every $r \in \mathcal{R}$, every $(h, s, a)$ with $m_h(s, a) \ge 1$, and both $V \in \{\widehat{V}_{r, h+1}, \underline{V}_{r, h+1}^{\pi_r^*}\}$:*
   $$\left|\widetilde{P}_h V(s, a) - P_h V(s, a)\right| \le b_h(V; s, a) \le \sqrt{\frac{12 \iota_2}{m_h(s, a)}\,\mathrm{Var}_{P_h}(V)(s, a)} + \frac{25 H \iota_2}{m_h(s, a)}.$$

**Proof.**
Since $N_h^{\mathrm{aux}}(s, a), N_h^{\mathrm{main}}(s, a) \sim \mathrm{Bin}(K, d_h^{\pi_{\exp}}(s, a))$, two-sided Bernstein inequalities and a union bound show that the event $\mathcal{E}_{2, \mathrm{cnt}}$ on which both $|N_h^{\mathrm{aux}} - \bar{N}_h|$ and $|N_h^{\mathrm{main}} - \bar{N}_h|$ are bounded by $\sqrt{2 \bar{N}_h \iota_2} + \iota_2 / 3$ holds with conditional probability at least $1 - 4 S A H e^{-\iota_2}$. On $\mathcal{E}_{2, \mathrm{cnt}}$, completing the square gives $\sqrt{\bar{N}} \le \sqrt{N^{\mathrm{aux}}} + 2\sqrt{\iota_2}$, whence $N^{\mathrm{aux}} - N^{\mathrm{main}} \le 3\sqrt{N^{\mathrm{aux}} \iota_2} + 7 \iota_2$ and $m^{\mathrm{aux}} \le N^{\mathrm{main}}$, proving (1). Moreover, if $\bar{N} \ge 100 \iota_2$, then $0.855 \bar{N} \le N^{\mathrm{aux}} \le 1.145 \bar{N}$ and $3\sqrt{N^{\mathrm{aux}} \iota_2} + 7 \iota_2 + 1 < 0.402 \bar{N}$, so $m = m^{\mathrm{aux}} \ge 0.45 \bar{N} \ge \frac{1}{4}\bar{N} \ge 1$, proving (2).

Condition next on $(\text{Phase 1}, \mathcal{D}_{\mathrm{aux}})$, fixing all counts $m_h^{\mathrm{aux}}(s, a)$. Pre-sample mutually independent transition tapes $Y_{h,s,a}^{(1)}, \dots, Y_{h,s,a}^{(K)} \stackrel{\mathrm{i.i.d.}}{\sim} P_h(\cdot \mid s, a)$, initial states $s_1^{(\ell)} \stackrel{\mathrm{i.i.d.}}{\sim} \mu$, and mixture indices $I^{(\ell)} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Unif}(\{\star, 0, \dots, J\} \times [K_0])$, popping $Y_{h,s,a}^{(i)}$ on the $i$-th visit to $(h, s, a)$. Because $(\ell, h) \mapsto (h, \bar{s}_h^{(\ell)}, \bar{a}_h^{(\ell)}, i(\ell, h))$ is a bijection from $[K] \times [H-1]$ onto $\{(h, s, a, i) : i \in [n_h(s, a)]\}$ and unused tape entries sum to $1$, the finite discrete joint PMF factorizes identically:
$$\mathbb{P}_{\mathrm{tape}}(\tau = \bar{\tau}) = \prod_{\ell=1}^K \left(\frac{1}{L_0 K_0}\mu(\bar{s}_1^{(\ell)})\right) \prod_{h, s, a}\prod_{i=1}^{n_h(s,a)} P_h(\bar{y}_{h,s,a}^{(i)} \mid s, a) = \prod_{\ell=1}^K \left(\frac{1}{L_0 K_0}\mu(\bar{s}_1^{(\ell)})\prod_{h=1}^{H-1} P_h(\bar{s}_{h+1}^{(\ell)} \mid \bar{s}_h^{(\ell)}, \bar{a}_h^{(\ell)})\right),$$
reproducing the exact i.i.d. law of $\mathcal{D}_{\mathrm{main}}$. Under this coupling, the idealized kernels $\widetilde{P}_h^{\mathrm{ideal}}(\cdot \mid s, a)$ formed from the first $m_h^{\mathrm{aux}}(s, a)$ tape entries are mutually independent across all $(h, s, a)$. Because $\mathcal{R}$ is fixed independently of exploration, for each $r \in \mathcal{R}$ the idealized vectors $\widehat{V}_{r, h+1}^{\mathrm{ideal}}$ and $\underline{V}_{r, h+1}^{\pi_r^*, \mathrm{ideal}}$ depend only on layers $h' \ge h + 1$, hence are conditionally independent of $\widetilde{P}_h^{\mathrm{ideal}}(\cdot \mid s, a)$. Applying Lemma 2.4(2) conditionally and union-bounding over all $r \in \mathcal{R}$, $(h, s, a)$, and both value functions yields an event $\mathcal{E}_{2, \mathrm{plan}}$ of conditional probability at least $1 - 8 S A H M e^{-\iota_2}$. Setting $\mathcal{E}_2 := \mathcal{E}_{2, \mathrm{cnt}} \cap \mathcal{E}_{2, \mathrm{plan}}$ gives $\mathbb{P}(\mathcal{E}_2 \mid \text{Phase 1}) \ge 1 - 12 S A H M e^{-\iota_2} = 1 - \frac{\delta}{2}$, and on $\mathcal{E}_2$ Part (1) equates $\widetilde{P}_h = \widetilde{P}_h^{\mathrm{ideal}}$ wherever $m_h \ge 1$, giving (3). $\square$

### Lemma 4.2 (Monotonicity, Pessimism, and Stopping-Time Error Telescoping)
*On $\mathcal{E}_2$, for every $r \in \mathcal{R}$ (writing $\pi^* := \pi_r^*$, $\widehat{\pi} := \widehat{\pi}_r$, and $\underline{b}_h(s, a) := b_h(\underline{V}_{h+1}^{\pi^*}; s, a)$):*
1. *(Sandwich)* *For all $h \in [H]$ and $s \in \mathcal{S}$, $0 \le \underline{V}_h^{\pi^*}(s) \le \widehat{V}_h(s) \le V_h^{\widehat{\pi}}(s) \le V_h^*(s)$.*
2. *(Pointwise Pessimism)* *For all $h \in [H-1]$ and $s \in \mathcal{S}$, $\underline{V}_h^{\pi^*}(s) \le r_h(s, \pi_h^*(s)) + (P_h \underline{V}_{h+1}^{\pi^*})(s, \pi_h^*(s))$, and $\underline{V}_H^{\pi^*}(s) \le 1$.*
3. *(Stopping-Time Suboptimality)* *For any $\mathcal{U} \subseteq [H-1] \times \mathcal{S} \times \mathcal{A}$ such that $m_h(s, a) \ge 1$ for all $(h, s, a) \notin \mathcal{U}$, letting $\tau_{\mathcal{U}} := \min(\{h \in [H-1] : (h, s_h, a_h) \in \mathcal{U}\} \cup \{H\})$:*
   $$V_r^* - V_r^{\widehat{\pi}} \le H \cdot \mathbb{P}_{\pi^*}(\tau_{\mathcal{U}} \le H - 1) + \sum_{(h, s, a) \notin \mathcal{U}} 2\, d_h^{\pi^*}(s, a)\,\underline{b}_h(s, a).$$

**Proof.**
(1)–(2) Backward induction on $h = H, \dots, 1$: at $h = H$, Bellman optimality of $\pi^*$ gives $\underline{V}_H^{\pi^*}(s) = r_H(s, \pi_H^*(s)) = \max_a r_H(s, a) = \widehat{V}_H(s) = V_H^{\widehat{\pi}}(s) \in [0, 1]$. For $h \in [H-1]$, monotonicity of $g_{a_h}$ (Lemma 2.4(1)) together with the induction hypothesis $\underline{V}_{h+1}^{\pi^*} \le \widehat{V}_{h+1}$ gives $\underline{V}_h^{\pi^*}(s) \le \widehat{Q}_h(s, \pi_h^*(s)) \le \widehat{V}_h(s)$; Lemma 4.1(3) gives both $\widehat{V}_h(s) \le r_h(s, \widehat{\pi}_h(s)) + P_h \widehat{V}_{h+1}(s, \widehat{\pi}_h(s)) \le V_h^{\widehat{\pi}}(s)$ and $\underline{V}_h^{\pi^*}(s) \le r_h(s, \pi_h^*(s)) + P_h \underline{V}_{h+1}^{\pi^*}(s, \pi_h^*(s))$.

(3) By (1), $V_r^* - V_r^{\widehat{\pi}} \le \mathbb{E}_\mu[V_1^{\pi^*} - \underline{V}_1^{\pi^*}]$. Whenever $(h, s, a^*) \notin \mathcal{U}$ ($a^* = \pi_h^*(s)$), we have $m_h(s, a^*) \ge 1$ and $r_h(s, a^*) + (\widetilde{P}_h \underline{V}_{h+1}^{\pi^*})(s, a^*) - \underline{b}_h(s, a^*) \le r_h(s, a^*) + (P_h \underline{V}_{h+1}^{\pi^*})(s, a^*) \le V_h^{\pi^*}(s) \le H$, so the upper clip $\min\{H, \cdot\}$ never activates, whence $V_h^{\pi^*}(s) - \underline{V}_h^{\pi^*}(s) \le P_h(V_{h+1}^{\pi^*} - \underline{V}_{h+1}^{\pi^*})(s, a^*) + 2 \underline{b}_h(s, a^*)$. Telescoping $Z_h := V_h^{\pi^*}(s_h) - \underline{V}_h^{\pi^*}(s_h) \in [0, H]$ ($Z_H = 0$) along $\{\tau_{\mathcal{U}} > h\}$ from $h = 1$ to $H - 1$ yields the bound. $\square$

---

## 5. Proof of Theorem 1.1

Assume $H \ge 2$ and $A \ge 2$ (as $H = 1$ or $A = 1$ achieves zero error with $N = 0$ episodes).

### Step 1: Non-Circular Verification of Closed-Form Parameters

Since $L_0 \ge 2$, $S, M \ge 1$, $H, A \ge 2$, and $\varepsilon, \delta \in (0, 1)$, we have $P_{\mathrm{param}} \ge 6.4 \times 10^7$, $Q_{\mathrm{param}} \ge 80$, and $R_{\mathrm{param}} = P_{\mathrm{param}} Q_{\mathrm{param}} H \ge 1.024 \times 10^{10} > e^{23}$. Because $e^x > 17 x^2$ for all $x \ge 23$ (at $x = 23$, $e^{23} > 9.7 \times 10^9 > 8993 = 17 \cdot 23^2$, and $\frac{d}{dx}(e^x - 17 x^2) = e^x - 34 x > 0$ for all $x \ge 6$ since $e^6 > 403 > 204$ and $e^x > 34$ for $x \ge 4$), it follows that $17 (\ln R_{\mathrm{param}})^2 < R_{\mathrm{param}}$ and
$$K_0 \le 17 P_{\mathrm{param}} (\ln R_{\mathrm{param}})^2 \le P_{\mathrm{param}} R_{\mathrm{param}} \le R_{\mathrm{param}}^2.$$
Hence $1 + \ln(1 + K_0) \le \ln(2 e R_{\mathrm{param}}^2) < 3 \ln R_{\mathrm{param}}$, $\iota_1 \le \ln(R_{\mathrm{param}}^4) = 4 \ln R_{\mathrm{param}}$ (using $\log_2(16 K_0 H) < \log_2(R_{\mathrm{param}}^4) \le 8 \ln R_{\mathrm{param}} < R_{\mathrm{param}}$), and $\iota_2 \le \ln Q_{\mathrm{param}} \le \ln R_{\mathrm{param}} < 4 \ln R_{\mathrm{param}}$, so $\iota \le 4 \ln R_{\mathrm{param}}$ and
$$P_{\mathrm{param}} \cdot \iota \cdot (1 + \ln(1 + K_0)) \le 12 P_{\mathrm{param}} (\ln R_{\mathrm{param}})^2 \le K_0. \tag{5.1}$$
Writing $\mathrm{LogK} := 1 + \ln(1 + K_0)$ and $Z := \frac{S A H^3 \iota\,\mathrm{LogK}}{K_0}$, inequality (5.1) rearranges to
$$Z \le \frac{\varepsilon^2}{4 \times 10^6 \, L_0}. \tag{5.2}$$

### Step 2: Joint High-Probability Event and Expected Count Dominance

Applying Lemma 3.1 with $\delta_1 = \frac{\delta}{2 L_0}$ to each of the $L_0$ independent Phase 1 runs gives $\mathbb{P}(\mathcal{E}_1) \ge 1 - \frac{\delta}{2}$, where $\mathcal{E}_1 := \bigcap_{m \in \{\star, 0, \dots, J\}} \mathcal{E}_{\mathrm{MBQ}}^{(m)}$. By Lemma 4.1, $\mathbb{P}(\mathcal{E}_2 \mid \text{Phase 1}) \ge 1 - \frac{\delta}{2}$. Hence $\mathcal{E} := \mathcal{E}_1 \cap \mathcal{E}_2$ satisfies $\mathbb{P}(\mathcal{E}) \ge (1 - \delta/2)^2 \ge 1 - \delta$.

Condition on $\mathcal{E}$. Since $K = L_0 K_0$, every $(h, s, a) \in [H-1] \times \mathcal{S} \times \mathcal{A}$ satisfies
$$\bar{N}_h(s, a) = K_0 d_h^{\pi_{\exp}^{(\star)}}(s, a) + \sum_{j=0}^J K_0 d_h^{\pi_{\exp}^{(j)}}(s, a) \ge \max\!\left\{K_0 d_h^{\pi_{\exp}^{(\star)}}(s, a), \; \max_{0 \le j \le J} K_0 d_h^{\pi_{\exp}^{(j)}}(s, a)\right\}. \tag{5.3}$$
Fix any $r \in \mathcal{R}$ (writing $\pi^* := \pi_r^*$, $\widehat{\pi} := \widehat{\pi}_r$, $\underline{V} := \underline{V}_r^{\pi_r^*}$, $\underline{b}_h := b_h(\underline{V}_{h+1}; \cdot)$). By Lemma 4.1(3), whenever $m_h(s, a) \ge 1$,
$$2 \underline{b}_h(s, a) \le \sqrt{\frac{48 \iota}{m_h(s, a)}\,\mathrm{Var}_{P_h}(\underline{V}_{h+1})(s, a)} + \frac{50 H \iota}{m_h(s, a)}. \tag{5.4}$$

### Step 3: Case 1 ($\varepsilon \le 1/H$)

Here $J = 0$, $L_0 = 2$, and $\lambda_2 = 100 H^2 \iota \ge 100 \iota_2$. Partition $[H-1] \times \mathcal{S} \times \mathcal{A}$ into $\mathcal{U} := \{\bar{N}_h(s, a) < \lambda_2\}$ and $\mathcal{G} := \{\bar{N}_h(s, a) \ge \lambda_2\}$. On $\mathcal{G}$, Lemma 4.1(2) gives $m_h \ge \frac{1}{4}\bar{N}_h \ge 1$. Applying Lemma 4.2(3):
1. *Tail $\mathcal{U}$:* By (5.3), $K_0 d_h^{\pi_{\exp}^{(\star)}} + \lambda_2 < 2 \lambda_2$ on $\mathcal{U}$. Corollary 3.5 and $H \le 1/\varepsilon$ yield
   $$H \cdot \mathbb{P}_{\pi^*}(\tau_{\mathcal{U}} \le H - 1) \le H \cdot 2 \lambda_2 \cdot \frac{479\, S A H\,\mathrm{LogK}}{K_0} = 95{,}800\, H Z \le \frac{95{,}800\, Z}{\varepsilon}.$$
2. *Good set $\mathcal{G}$:* On $\mathcal{G}$, $m_h \ge \frac{1}{4}\bar{N}_h \ge \frac{1}{8}(K_0 d_h^{\pi_{\exp}^{(\star)}} + \lambda_2)$, so Corollary 3.5 gives
   $$\sum_{(h, s, a) \in \mathcal{G}} \frac{d_h^{\pi^*}(s, a)}{m_h(s, a)} \le \frac{3832\, S A H\,\mathrm{LogK}}{K_0} = \frac{3832\, Z}{H^2 \iota}. \tag{5.5}$$
   By (5.4), Cauchy–Schwarz, and Lemma 2.5 (applicable via Lemma 4.2(2)),
   $$\sum_{(h, s, a) \in \mathcal{G}} 2 d_h^{\pi^*}(s, a)\,\underline{b}_h(s, a) \le \sqrt{48 \iota \cdot \frac{3832\, Z}{H^2 \iota} \cdot 2 H^2} + 50 H \iota \cdot \frac{3832\, Z}{H^2 \iota} \le 607\sqrt{Z} + \frac{191{,}600\, Z}{H}. \tag{5.6}$$

Using (5.2) ($Z \le \frac{\varepsilon^2}{8 \times 10^6}$, $H \ge 2$, $\varepsilon < 1$), we obtain $V_r^* - V_r^{\widehat{\pi}} \le (\frac{95800}{8\times 10^6} + \frac{607}{\sqrt{8\times 10^6}} + \frac{191600}{1.6\times 10^7})\varepsilon < 0.24\,\varepsilon < \varepsilon$.

### Step 4: Case 2 ($\varepsilon > 1/H$) — Dyadic Bucketing and Scale Cancellation

Here $J = \lceil \log_2(\varepsilon H) \rceil \ge 1$, $L_0 = J + 2 \ge 3$, $\Lambda_0 = \frac{100 H \iota}{\varepsilon} > 100 H \iota \ge 100 \iota_2$, and $\lambda_2 \le 2^J \Lambda_0 < 2 \lambda_2$. Partition $[H-1] \times \mathcal{S} \times \mathcal{A}$ into $\mathcal{U}_0 := \{\bar{N}_h < \Lambda_0\}$, $\mathcal{M}_j := \{2^j \Lambda_0 \le \bar{N}_h < 2^{j+1} \Lambda_0\}$ ($0 \le j \le J - 1$), and $\mathcal{G} := \{\bar{N}_h \ge 2^J \Lambda_0\}$. Lemma 4.1(2) gives $m_h \ge \frac{1}{4}\bar{N}_h \ge 1$ outside $\mathcal{U}_0$; apply Lemma 4.2(3) with $\mathcal{U} = \mathcal{U}_0$:

1. *Bottom tail $\mathcal{U}_0$:* By (5.3), $\mathcal{U}_0 \subseteq \mathcal{B}^{(0)}(\Lambda_0)$, so Corollary 3.6 applied to Run $0$ gives
   $$H \cdot \mathbb{P}_{\pi^*}(\tau_{\mathcal{U}_0} \le H - 1) \le H \cdot \frac{1140\,\Lambda_0\, S A H\,\mathrm{LogK}}{K_0} = \frac{114{,}000\, Z}{\varepsilon}.$$
2. *Intermediate shell $\mathcal{M}_j$ ($0 \le j \le J - 1$):* Write $\Lambda_j := 2^j \Lambda_0$. On $\mathcal{M}_j$, $m_h \ge \frac{1}{4}\Lambda_j$ and $\mathcal{M}_j \subseteq \mathcal{B}^{(j)}(\Lambda_j)$. By Corollary 3.6 (Run $j$) and the stopping-time variance bound of Lemma 2.5,
   $$\sum_{(h, s, a) \in \mathcal{M}_j} d_h^{\pi^*}(s, a)\,\mathrm{Var}_{P_h}(\underline{V}_{h+1})(s, a) \le 2 H^2\,\mathbb{P}_{\pi^*}(\text{hit } \mathcal{M}_j) \le \frac{2280\,\Lambda_j\, S A H^3\,\mathrm{LogK}}{K_0}.$$
   Meanwhile, since $2 \Lambda_j \le 2^J \Lambda_0 < 2 \lambda_2$, we have $K_0 d_h^{\pi_{\exp}^{(\star)}} + \lambda_2 < 3 \lambda_2$ on $\mathcal{M}_j$, so Corollary 3.5 (Run $\star$) yields
   $$\sum_{(h, s, a) \in \mathcal{M}_j} d_h^{\pi^*}(s, a) \le 3 \lambda_2 \cdot \frac{479\, S A H\,\mathrm{LogK}}{K_0} = 143{,}700\, Z.$$
   Applying Cauchy–Schwarz to the variance term in (5.4), the dyadic scale $\Lambda_j$ cancels identically:
   $$\sum_{\mathcal{M}_j} d_h^{\pi^*}\sqrt{\frac{48 \iota}{m_h}\mathrm{Var}_{P_h}(\underline{V}_{h+1})} \le \sqrt{\frac{192 \iota}{\Lambda_j}\cdot 143{,}700\,\frac{SAH^3 \iota\,\mathrm{LogK}}{K_0}} \cdot \sqrt{\frac{2280\,\Lambda_j\,SAH^3\,\mathrm{LogK}}{K_0}} \le 250{,}811\, Z.$$
   For the lower-order term, $m_h \ge \frac{1}{4}\Lambda_0 = \frac{25 H \iota}{\varepsilon}$ gives $\sum_{\mathcal{M}_j} d_h^{\pi^*} \frac{50 H \iota}{m_h} \le 287{,}400\,\varepsilon Z$. Summing over $j = 0, \dots, J - 1$ yields at most $538{,}211\, J Z$.
3. *Good set $\mathcal{G}$:* Since $2^J \Lambda_0 \ge \lambda_2$, inequalities (5.5)–(5.6) hold verbatim, contributing at most $607\sqrt{Z} + \frac{191{,}600\, Z}{H}$.

Combining all three terms with (5.2) ($Z \le \frac{\varepsilon^2}{4\times 10^6 L_0}$, $L_0 \ge 3$, $J/L_0 < 1$, $H \ge 2$, $\varepsilon < 1$) yields
$$V_r^* - V_r^{\widehat{\pi}} \le \left(\frac{114{,}000}{1.2\times 10^7} + \frac{538{,}211}{4\times 10^6} + \frac{607}{\sqrt{1.2\times 10^7}} + \frac{191{,}600}{2.4\times 10^7}\right)\varepsilon < 0.33\,\varepsilon < \varepsilon.$$

### Step 5: Total Episode Budget

Since $\mathcal{E}$ is independent of $r \in \mathcal{R}$, $\mathbb{P}(\max_{r \in \mathcal{R}}(V_r^* - V_r^{\widehat{\pi}_r}) \le \varepsilon) \ge 1 - \delta$. Finally, let $X_{\mathrm{log}} := \frac{SAHM}{\varepsilon \delta} > 4$ (so $\ln X_{\mathrm{log}} > 1$). Then $L_0 \le \log_2 H + 3 \le 3 \ln(e H) \le 3 H$, $P_{\mathrm{param}} \le 1.2 \times 10^7 X_{\mathrm{log}}^4$, $Q_{\mathrm{param}} \le 60 X_{\mathrm{log}}^2$, and $R_{\mathrm{param}} \le 7.2 \times 10^8 X_{\mathrm{log}}^7$, whence $\ln R_{\mathrm{param}} < 21 + 7 \ln X_{\mathrm{log}} < 28 \ln X_{\mathrm{log}}$. Therefore
$$N = 3 L_0 K_0 \le 51\, C_{\mathrm{alg}}\, L_0^2\,\frac{SAH^3}{\varepsilon^2}\,(\ln R_{\mathrm{param}})^2 \le 51 \cdot (4\times 10^6) \cdot 9 \cdot 784 \cdot \frac{SAH^3}{\varepsilon^2}\ln^2(e H)\ln^2 X_{\mathrm{log}}$$
$$\le 1.5 \times 10^{12} \cdot \frac{S A H^3}{\varepsilon^2} \cdot \ln^2(e H) \cdot \ln^2\!\left(\frac{S A H M}{\varepsilon \delta}\right),$$
completing the proof of Theorem 1.1. $\blacksquare$
