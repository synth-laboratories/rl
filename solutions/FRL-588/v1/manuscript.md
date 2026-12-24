# Quadratic-Horizon Gap-Dependent Hidden-Reward Exploration

**Yes.** There exist a single deterministic two-phase exploration-and-planning algorithm (**Algorithm 1**) and universal constants $C = 10^6 > 0$ and $b = 3 \ge 0$ such that for every valid choice of parameters $(S, A, H, x_1, \rho, \varepsilon, \delta)$ and every admissible time-homogeneous transition kernel $P$ and deterministic $[0, 1]$-valued reward table $r$ fixed before exploration, Algorithm 1 collects
$$K = \left\lceil 10^6\,\frac{H^2 S A}{\rho \varepsilon}\left[\log\!\left(\frac{e S A H}{\rho \varepsilon \delta}\right)\right]^3 \right\rceil$$
complete episodes of purely reward-free interaction and outputs a deterministic non-stationary Markov policy $\widehat{\pi}$ without further interaction satisfying
$$\Pr\!\left(V_1^*(x_1) - V_1^{\widehat{\pi}}(x_1) \le \varepsilon\right) \ge 1 - \delta.$$

Every lemma, proposition, and theorem in Sections 1–6 (including random-tape coupling, MGF Bernstein and exponential supermartingale concentration, Phase 1 damped-coverage exploration, Phase 2 dual-bound empirical-Bernstein planning, the policy-independent cumulative variance identity, gap-dependent backward induction, and verified rational arithmetic closure) is completely formalized and machine-checked in standalone Lean 4.24.0 (`Solution.lean`, 7 certified targets, standard axioms only); see [the correspondence audit](review/scope.md).

---

## 1. Exact Problem Formulation and Main Theorem

We follow the frozen specification of FRL-588 (Revision 1, Edition 2026.24), derived from Section 5 (*The $H$ Dependence*, PMLR p. 4116, PDF p. 8) and Section 2 (equations (2.1)–(2.3) and footnotes 4–5) of Jingfeng Wu, Vladimir Braverman, and Lin F. Yang, *Gap-Dependent Unsupervised Exploration for Reinforcement Learning* (AISTATS 2022, PMLR 151, `arXiv:2108.05439`; see also ICML 2021 RL Theory Workshop, Remark 2, p. 4).

Consider an episodic tabular Markov decision process (MDP) specified by:
- a finite state space $\mathcal{S}$ of cardinality $S \ge 5$ and a finite action space $\mathcal{A}$ of cardinality $A \ge 2$ (endowed with a fixed deterministic maximizer tie-breaking rule, e.g., the smallest maximizer under a fixed total order on $\mathcal{A}$),
- a fixed known initial state $x_1 \in \mathcal{S}$,
- a horizon $H \ge 2 + \lceil \log_A S \rceil$ (since $S \ge 5 > 1$ and $A \ge 2$, $\log_A S > 0$ implies $\lceil \log_A S \rceil \ge 1$ and hence $H \ge 3$),
- an unknown **time-homogeneous** transition kernel $P : \mathcal{S} \times \mathcal{A} \to \Delta(\mathcal{S})$,
- one deterministic, possibly stage-dependent reward table $r = \{r_h(s, a)\}_{h \in [H],\, s \in \mathcal{S},\, a \in \mathcal{A}}$ with $r_h(s, a) \in [0, 1]$, fixed before exploration,
- a known gap lower bound $\rho \in (0, 1/(HS)]$ such that under $(P, r)$, for every stage $h \in [H]$, every state $s \in \mathcal{S}$ (including states unreachable at stage $h$ from $x_1$), and every action $a \in \mathcal{A}$, the optimal suboptimality gap $\Delta_h(s, a) := V_h^*(s) - Q_h^*(s, a)$ satisfies
  $$\Delta_h(s, a) = 0 \qquad \text{or} \qquad \Delta_h(s, a) \ge \rho,$$
- an accuracy parameter $\varepsilon \in (0, \rho)$ and a failure probability $\delta \in (0, 1/4]$.

In **Phase 1 (Exploration)**, the learner receives only the public parameters $(S, A, H, x_1, \rho, \varepsilon, \delta)$, observes states and transitions over $K$ complete episodes starting from $x_1$, and receives no rewards or reward information beyond $\rho$. In **Phase 2 (Planning)**, the full reward table $r$ is revealed and the learner returns a (possibly randomized; here deterministic) policy $\widehat{\pi}$ without further interaction. Its value $V_1^{\widehat{\pi}}(x_1) := \mathbb{E}_{\widehat{\pi}}\!\left[\sum_{h=1}^H r_h(s_h, a_h) \mid s_1 = x_1\right]$ averages the $H$-step cumulative reward over transitions (and any execution randomness). Each fixed reward table $r$ has its own success event.

**Theorem 1 (Quadratic-Horizon Gap-Dependent Exploration).**
Let $C := 10^6$ and $b := 3$. There exists a single deterministic two-phase algorithm (**Algorithm 1** below) such that for every valid tuple $(S, A, H, x_1, \rho, \varepsilon, \delta)$ and every admissible pair $(P, r)$ fixed before exploration, the episode budget satisfies
$$K \le \left\lceil C \frac{H^2 S A}{\rho \varepsilon} \left[\log\!\left(\frac{e S A H}{\rho \varepsilon \delta}\right)\right]^b \right\rceil$$
and the returned deterministic non-stationary Markov policy $\widehat{\pi}$ satisfies
$$\Pr\!\left(V_1^*(x_1) - V_1^{\widehat{\pi}}(x_1) \le \varepsilon\right) \ge 1 - \delta.$$

*(Remark on stage-$H$ transitions.)* Algorithm 1 only records transitions from stages $h = 1, \dots, H - 1$ and never inspects any post-stage-$H$ transition $s_{H+1}^k$; thus Theorem 1 holds identically whether or not a transition after $(s_H^k, a_H^k)$ is observed. Throughout the paper, $\log$ denotes the natural logarithm.

---

## 2. Notation and Algorithm 1

### 2.1 Bellman Operators and Occupancy Measures

Set $H' := H - 1 \ge 2$. For any function $f : \mathcal{S} \to \mathbb{R}$ and any transition kernel $Q : \mathcal{S} \times \mathcal{A} \to \Delta(\mathcal{S})$, write
$$(Q f)(s, a) := \sum_{s' \in \mathcal{S}} Q(s' \mid s, a) f(s'), \qquad \mathrm{Var}_Q(f)(s, a) := \sum_{s' \in \mathcal{S}} Q(s' \mid s, a)\big(f(s') - (Q f)(s, a)\big)^2.$$

For any deterministic non-stationary Markov policy $\pi = (\pi_1, \dots, \pi_H)$ (with $\pi_h : \mathcal{S} \to \mathcal{A}$), its value and action-value functions under $(P, r)$ are defined recursively by $V_{H+1}^\pi(s) := 0$ and, for $h = H, H - 1, \dots, 1$,
$$Q_h^\pi(s, a) := r_h(s, a) + (P V_{h+1}^\pi)(s, a), \qquad V_h^\pi(s) := Q_h^\pi(s, \pi_h(s)).$$
By finite backward unrolling, $V_1^\pi(x_1)$ equals the exact trajectory expectation $\mathbb{E}_\pi\!\left[\sum_{h=1}^H r_h(s_h, a_h) \mid s_1 = x_1\right]$. The optimal value functions are defined by $V_{H+1}^*(s) := 0$ and, for $h = H, H - 1, \dots, 1$,
$$Q_h^*(s, a) := r_h(s, a) + (P V_{h+1}^*)(s, a), \qquad V_h^*(s) := \max_{a \in \mathcal{A}} Q_h^*(s, a),$$
with action gap $\Delta_h(s, a) := V_h^*(s) - Q_h^*(s, a) \ge 0$. Clearly $0 \le V_h^\pi(s) \le V_h^*(s) \le H - h + 1 \le H$ for all $h \in [H]$ and $s \in \mathcal{S}$, and at the final stage $Q_H^*(s, a) = r_H(s, a)$.

For any policy $\pi$, stage $h \in [H']$, state $s \in \mathcal{S}$, and stage $t \in \{h, \dots, H'\}$, let
$$d_{h \to t}^\pi(s', a' \mid s) := \Pr_\pi\!\big(s_t = s',\, a_t = a' \mid s_h = s\big)$$
denote the conditional stage-$t$ state-action occupancy starting from $s_h = s$. When $h = 1$ and $s = x_1$, write $d_t^\pi(s', a') := d_{1 \to t}^\pi(s', a' \mid x_1)$ and define the $(H - 1)$-step aggregate occupancy
$$d^\pi(s', a') := \sum_{t=1}^{H'} d_t^\pi(s', a').$$
Note that $\sum_{s', a'} d^\pi(s', a') = H'$ and $0 \le d^\pi(s', a') \le H'$.

### 2.2 Algorithm 1: Damped-Coverage Exploration + Dual-Bound Bernstein Planning

**Public parameters and constants.** Given $(S, A, H, x_1, \rho, \varepsilon, \delta)$, set:
$$\Lambda := \log\!\left(\frac{e S A H}{\rho \varepsilon \delta}\right), \qquad K := \left\lceil 10^6 \frac{H^2 S A}{\rho \varepsilon} \Lambda^3 \right\rceil, \qquad \ell := \log\!\left(\frac{16 S^2 A H^2 K}{\delta}\right),$$
$$N_0 := 8 H S \ell, \qquad N_{\mathrm{thr}} := 32 H^2 S \ell\big(1 + \log(K + 1)\big), \qquad V_{\max} := \frac{H'}{N_{\mathrm{thr}}}.$$

**Phase 1 (Reward-Free Exploration, $K$ episodes).**
Initialize visit counters $N_1(s, a) := 0$ and transition counters $N_1(s, a, s') := 0$ for all $(s, a, s') \in \mathcal{S} \times \mathcal{A} \times \mathcal{S}$. For each episode $k = 1, 2, \dots, K$:
1. Define the empirical transition kernel $\widehat{P}_k(\cdot \mid s, a) \in \Delta(\mathcal{S})$ by
   $$\widehat{P}_k(s' \mid s, a) := \begin{cases} \dfrac{N_k(s, a, s')}{N_k(s, a)} & \text{if } N_k(s, a) \ge 1, \\[8pt] \dfrac{1}{S} & \text{if } N_k(s, a) = 0. \end{cases}$$
2. Define the damped time-homogeneous exploration reward and optimistic bonus:
   $$\tilde{r}_k(s, a) := \frac{1}{N_k(s, a) + N_{\mathrm{thr}}}, \qquad \tilde{b}_k(s, a) := \min\!\left(V_{\max},\; \frac{N_0 V_{\max}}{\max(N_k(s, a), 1)}\right).$$
3. Compute optimistic value functions $\widetilde{V}_{k, h}, \widetilde{Q}_{k, h}$ and Markov policy $\pi_k$ by backward dynamic programming from $h = H'$ down to $1$, with $\widetilde{V}_{k, H}(s) := 0$:
   $$\widetilde{Q}_{k, h}(s, a) := \min\!\left(V_{\max},\; \tilde{r}_k(s, a) + \left(1 + \frac{1}{2H}\right)(\widehat{P}_k \widetilde{V}_{k, h+1})(s, a) + \tilde{b}_k(s, a)\right),$$
   $$\widetilde{V}_{k, h}(s) := \max_{a \in \mathcal{A}} \widetilde{Q}_{k, h}(s, a), \qquad \pi_{k, h}(s) := \arg\max_{a \in \mathcal{A}} \widetilde{Q}_{k, h}(s, a).$$
   At stage $H$, let $\pi_{k, H}(s)$ be a fixed default action in $\mathcal{A}$.
4. Execute $\pi_k$ from $s_1^k = x_1$ for one complete episode $(s_1^k, a_1^k, \dots, s_H^k, a_H^k)$.
5. Update counters using transitions at stages $h = 1, \dots, H'$:
   $$n_k(s, a) := \sum_{h=1}^{H'} \mathbf{1}\!\big[(s_h^k, a_h^k) = (s, a)\big], \qquad N_{k+1}(s, a) := N_k(s, a) + n_k(s, a),$$
   $$N_{k+1}(s, a, s') := N_k(s, a, s') + \sum_{h=1}^{H'} \mathbf{1}\!\big[(s_h^k, a_h^k, s_{h+1}^k) = (s, a, s')\big].$$

**Phase 2 (Post-Reward Dual-Bound Empirical-Bernstein Planning).**
Set $N(s, a) := N_{K+1}(s, a)$ and $\widehat{P}(\cdot \mid s, a) := \widehat{P}_{K+1}(\cdot \mid s, a)$. Receive the revealed reward table $r = \{r_h(s, a)\}_{h, s, a}$.
1. At stage $h = H$, set for all $(s, a) \in \mathcal{S} \times \mathcal{A}$:
   $$\overline{Q}_H(s, a) := \underline{Q}_H(s, a) := r_H(s, a), \qquad \overline{V}_H(s) := \underline{V}_H(s) := \max_{a \in \mathcal{A}} r_H(s, a),$$
   $$\widehat{\pi}_H(s) := \overline{\pi}_H(s) := \arg\max_{a \in \mathcal{A}} r_H(s, a).$$
2. For $h = H - 1, H - 2, \dots, 1$, set $W_{h+1}(s) := \overline{V}_{h+1}(s) - \underline{V}_{h+1}(s)$, and for each $(s, a) \in \mathcal{S} \times \mathcal{A}$ define
   $$\widehat{b}_h(s, a) := \begin{cases} \sqrt{\dfrac{2\,\mathrm{Var}_{\widehat{P}}(\underline{V}_{h+1})(s, a)\,\ell}{N(s, a)}} + \dfrac{1}{2H}(\widehat{P} W_{h+1})(s, a) + \dfrac{15 H^2 S \ell}{N(s, a)} & \text{if } N(s, a) \ge 1, \\[12pt] H & \text{if } N(s, a) = 0. \end{cases}$$
   Update optimistic and pessimistic action-value bounds:
   $$\overline{Q}_h(s, a) := \min\!\Big(H - h + 1,\; r_h(s, a) + (\widehat{P} \overline{V}_{h+1})(s, a) + \widehat{b}_h(s, a)\Big),$$
   $$\underline{Q}_h(s, a) := \max\!\Big(0,\; r_h(s, a) + (\widehat{P} \underline{V}_{h+1})(s, a) - \widehat{b}_h(s, a)\Big),$$
   $$\overline{V}_h(s) := \max_{a \in \mathcal{A}} \overline{Q}_h(s, a), \qquad \underline{V}_h(s) := \max_{a \in \mathcal{A}} \underline{Q}_h(s, a),$$
   $$\overline{\pi}_h(s) := \arg\max_{a \in \mathcal{A}} \overline{Q}_h(s, a), \qquad \widehat{\pi}_h(s) := \arg\max_{a \in \mathcal{A}} \underline{Q}_h(s, a).$$
3. **Return** the pessimistic greedy policy $\widehat{\pi} = (\widehat{\pi}_1, \dots, \widehat{\pi}_H)$.

*(Well-definedness off the good event.)* By an immediate backward induction from $h = H$ down to $1$ (valid for every realization, even outside any concentration event), $\widehat{P}(\cdot \mid s, a) \in \Delta(\mathcal{S})$ satisfies $\mathrm{Var}_{\widehat{P}}(\underline{V}_{h+1}) \ge 0$, $W_{h+1} \ge 0$, $\widehat{b}_h \ge 0$, and $0 \le \underline{V}_h(s) \le \overline{V}_h(s) \le H - h + 1$. Thus Phase 2 is unconditionally well-defined. Moreover, Phase 1 never accesses $r$ or $P$, and Phase 2 never accesses $P$ or interacts with the environment.

---

## 3. Probability Space, Tape Coupling, and Concentration Events

### 3.1 Random-Tape Coupling

Let $\mathcal{T} := \big(\mathcal{S}^H \times \mathcal{A}^H\big)^K$ denote the finite space of $K$-episode trajectories $\tau = \big((s_1^k, \dots, s_H^k), (a_1^k, \dots, a_H^k)\big)_{k=1}^K$. Under the causal multi-episode interaction law $\mathbb{P}_{\mathrm{env}}$ of Phase 1, each realizable trajectory $\tau$ (satisfying $s_1^k = x_1$ and $a_h^k = \pi_{k, h}(\tau_{< k})(s_h^k)$ for all $k \in [K]$ and $h \in [H]$) has probability $\mathbb{P}_{\mathrm{env}}(\tau) = \prod_{k=1}^K \prod_{h=1}^{H'} P(s_{h+1}^k \mid s_h^k, a_h^k)$, and non-realizable trajectories have probability $0$.

**Lemma 1 (Random-Tape Realization).**
Let $\Omega := \mathcal{S}^{\mathcal{S} \times \mathcal{A} \times [K H']}$ carry the product probability measure $\mathbb{P}_{\mathrm{tape}}$ under which the coordinate random variables $Y_{s, a}^{(j)} \sim P(\cdot \mid s, a)$ ($(s, a) \in \mathcal{S} \times \mathcal{A}$, $j \in [K H']$) are mutually independent. Define $\Phi : \Omega \to \mathcal{T}$ by simulating Phase 1 sequentially over $(k, h) \in [K] \times [H']$ in lexicographic order: maintain counters $c(s, a)$ (initially $0$); at the start of episode $k$, compute $\pi_k$ from episodes $1, \dots, k - 1$ and set $s_1^k := x_1$; at step $(k, h)$, set $a_h^k := \pi_{k, h}(s_h^k)$, increment $c(s_h^k, a_h^k) \leftarrow c(s_h^k, a_h^k) + 1$, and set $s_{h+1}^k := Y_{s_h^k, a_h^k}^{(c(s_h^k, a_h^k))}$; at $h = H$, set $a_H^k := \pi_{k, H}(s_H^k)$.

Then the pushforward law $\Phi_* \mathbb{P}_{\mathrm{tape}}$ equals $\mathbb{P}_{\mathrm{env}}$ identically: for every event $G \subseteq \mathcal{T}$, $\mathbb{P}_{\mathrm{env}}(G) = \mathbb{P}_{\mathrm{tape}}(\Phi^{-1}(G))$. Moreover, for every $k \in \{1, \dots, K + 1\}$ and $(s, a) \in \mathcal{S} \times \mathcal{A}$ with $N_k(s, a) = n \ge 1$, the empirical distribution $\widehat{P}_k(\cdot \mid s, a)$ equals the prefix empirical distribution
$$\widehat{P}^{(n)}(s' \mid s, a) := \frac{1}{n} \sum_{j=1}^n \mathbf{1}\!\big[Y_{s, a}^{(j)} = s'\big].$$

*Proof.* Every image $\Phi(\omega)$ is realizable, so for non-realizable $\tau$ both $\mathbb{P}_{\mathrm{tape}}(\Phi(\omega) = \tau)$ and $\mathbb{P}_{\mathrm{env}}(\tau)$ vanish. Fix any realizable $\tau \in \mathcal{T}$ and define for each $(k, h) \in [K] \times [H']$ the deterministic counter value
$$m_{k, h}(\tau) := 1 + \Big|\big\{(k', h') \prec (k, h) : (s_{h'}^{k'}, a_{h'}^{k'}) = (s_h^k, a_h^k)\big\}\Big| \in [K H'].$$
By induction in lexicographic order on $(k, h)$, $\Phi(\omega) = \tau$ holds if and only if $Y_{s_h^k, a_h^k}^{(m_{k, h}(\tau))} = s_{h+1}^k$ for all $(k, h) \in [K] \times [H']$. Because each visit to $(s, a)$ strictly increments $m_{k, h}(\tau)$, the map $(k, h) \mapsto (s_h^k, a_h^k, m_{k, h}(\tau))$ is injective, so these $K H'$ tape coordinates are pairwise distinct. By mutual independence under $\mathbb{P}_{\mathrm{tape}}$,
$$\mathbb{P}_{\mathrm{tape}}\big(\Phi(\omega) = \tau\big) = \prod_{k=1}^K \prod_{h=1}^{H'} \mathbb{P}_{\mathrm{tape}}\!\left(Y_{s_h^k, a_h^k}^{(m_{k, h}(\tau))} = s_{h+1}^k\right) = \prod_{k=1}^K \prod_{h=1}^{H'} P(s_{h+1}^k \mid s_h^k, a_h^k) = \mathbb{P}_{\mathrm{env}}(\tau).$$
Summing over $\tau \in G$ yields $\mathbb{P}_{\mathrm{env}}(G) = \mathbb{P}_{\mathrm{tape}}(\Phi^{-1}(G))$. Finally, induction on $k$ shows that after $k - 1$ episodes the transitions observed from $(s, a)$ are precisely $Y_{s, a}^{(1)}, \dots, Y_{s, a}^{(N_k(s, a))}$, giving $\widehat{P}_k(\cdot \mid s, a) = \widehat{P}^{(N_k(s, a))}(\cdot \mid s, a)$ whenever $N_k(s, a) \ge 1$. $\square$

### 3.2 Elementary Concentration Inequalities

**Lemma 2 (Bernstein's Inequality).**
Let $Z_1, \dots, Z_n$ be i.i.d. real-valued random variables with mean $\mu = \mathbb{E}[Z_1]$, variance $\mathrm{Var}(Z_1) \le \sigma^2$, and $|Z_1 - \mu| \le M$ almost surely ($M > 0$). Then for every $\ell > 0$,
$$\Pr\!\left(\left|\frac{1}{n}\sum_{j=1}^n Z_j - \mu\right| \ge \sqrt{\frac{2 \sigma^2 \ell}{n}} + \frac{2 M \ell}{3 n}\right) \le 2 e^{-\ell}.$$

*Proof.* Set $Y_j := Z_j - \mu$, so $\mathbb{E}[Y_j] = 0$, $\mathbb{E}[Y_j^2] \le \sigma^2$, and $|Y_j| \le M$. If $\sigma^2 = 0$, then $Y_j = 0$ almost surely and the probability is $0 \le 2 e^{-\ell}$. Assume $\sigma^2 > 0$. By induction on $m \ge 2$, $m! \ge 2 \cdot 3^{m-2}$ (equality at $m = 2, 3$, and $(m + 1)! \ge 4 \cdot 2 \cdot 3^{m-2} > 2 \cdot 3^{m-1}$ for $m \ge 3$). Hence for any $\lambda \in (0, 3/M)$,
$$\mathbb{E}\big[e^{\lambda Y_1}\big] = 1 + \sum_{m=2}^\infty \frac{\lambda^m \mathbb{E}[Y_1^m]}{m!} \le 1 + \frac{\lambda^2 \sigma^2}{2}\sum_{m=2}^\infty \left(\frac{\lambda M}{3}\right)^{m-2} = 1 + \frac{\lambda^2 \sigma^2 / 2}{1 - \lambda M / 3} \le \exp\!\left(\frac{\lambda^2 \sigma^2 / 2}{1 - \lambda M / 3}\right).$$
For any $t > 0$, setting $\lambda := \frac{t}{\sigma^2 + M t / 3} \in (0, 3/M)$ gives $1 - \frac{\lambda M}{3} = \frac{\sigma^2}{\sigma^2 + M t / 3}$, so Markov's inequality and independence yield
$$\Pr\!\left(\frac{1}{n}\sum_{j=1}^n Y_j \ge t\right) \le \exp\!\left(-n \lambda t + n \frac{\lambda^2 \sigma^2 / 2}{1 - \lambda M / 3}\right) = \exp\!\left(-\frac{n t^2}{2 \sigma^2 + \frac{2}{3} M t}\right).$$
Applying the identical bound to $-Y_j$ yields $\Pr\!\big(|\frac{1}{n}\sum_{j=1}^n Y_j| \ge t\big) \le 2 \exp\!\big(-\frac{n t^2}{2 \sigma^2 + \frac{2}{3} M t}\big)$. Setting $t := \sqrt{\frac{2 \sigma^2 \ell}{n}} + \frac{2 M \ell}{3 n}$,
$$n t^2 = 2 \sigma^2 \ell + \frac{4}{3} M \ell \sqrt{\frac{2 \sigma^2 \ell}{n}} + \frac{4 M^2 \ell^2}{9 n} \ge 2 \sigma^2 \ell + \frac{2}{3} M \ell \left(\sqrt{\frac{2 \sigma^2 \ell}{n}} + \frac{2 M \ell}{3 n}\right) = \left(2 \sigma^2 + \frac{2}{3} M t\right)\ell,$$
so $\frac{n t^2}{2 \sigma^2 + \frac{2}{3} M t} \ge \ell$, completing the proof. $\square$

**Lemma 3 (Supermartingale Lower-Tail Bound for Visit Counts).**
Fix $(s, a) \in \mathcal{S} \times \mathcal{A}$ and $m \in \{1, \dots, K\}$. Recall $n_j(s, a) = \sum_{h=1}^{H'} \mathbf{1}[(s_h^j, a_h^j) = (s, a)] \in [0, H']$, $N_{m+1}(s, a) = \sum_{j=1}^m n_j(s, a)$, and $D_m(s, a) := \sum_{j=1}^m d^{\pi_j}(s, a)$. Then for every $\ell > 0$,
$$\Pr\!\Big(D_m(s, a) > 2 N_{m+1}(s, a) + 2 H' \ell\Big) \le e^{-\ell}.$$

*Proof.* Let $\mathcal{F}_j$ be the $\sigma$-algebra generated by episodes $1, \dots, j$ ($\mathcal{F}_0$ trivial), and set $X_j := n_j(s, a)/H' \in [0, 1]$ and $\mu_j := d^{\pi_j}(s, a)/H' = \mathbb{E}[X_j \mid \mathcal{F}_{j-1}] \in [0, 1]$. By convexity of $x \mapsto e^{-(\log 2)x} = 2^{-x}$ on $[0, 1]$, we have $2^{-x} \le 1 - \frac{1}{2} x$ for all $x \in [0, 1]$. Taking conditional expectation given $\mathcal{F}_{j-1}$ and using $1 - u \le e^{-u}$,
$$\mathbb{E}\big[e^{-(\log 2) X_j} \mid \mathcal{F}_{j-1}\big] \le 1 - \frac{1}{2}\mu_j \le e^{-\mu_j / 2}.$$
Because $\mu_j$ is $\mathcal{F}_{j-1}$-measurable, $U_j := \exp\!\big(\frac{1}{2}\mu_j - (\log 2) X_j\big) > 0$ satisfies $\mathbb{E}[U_j \mid \mathcal{F}_{j-1}] \le 1$. By induction on $m$, $M_m := \prod_{j=1}^m U_j$ satisfies $\mathbb{E}[M_m] \le 1$. By Markov's inequality, $\Pr(M_m \ge e^\ell) \le e^{-\ell}$. Whenever $D_m(s, a) > 2 N_{m+1}(s, a) + 2 H' \ell$, using $2 \log 2 < 2$ (as $2 < e$) gives
$$\sum_{j=1}^m \mu_j > 2 \sum_{j=1}^m X_j + 2 \ell \ge (2 \log 2)\sum_{j=1}^m X_j + 2 \ell \implies \frac{1}{2}\sum_{j=1}^m \mu_j - (\log 2)\sum_{j=1}^m X_j > \ell \implies M_m \ge e^\ell.$$
Hence $\Pr(D_m(s, a) > 2 N_{m+1}(s, a) + 2 H' \ell) \le \Pr(M_m \ge e^\ell) \le e^{-\ell}$. $\square$

### 3.3 The Good Event $\mathcal{E}$

Define four events on the probability space $(\Omega, \mathbb{P}_{\mathrm{tape}})$ of Lemma 1:

- **$\mathcal{E}_1$ (Componentwise transition concentration):** For all $(s, a) \in \mathcal{S} \times \mathcal{A}$, $s' \in \mathcal{S}$, and $n \in [K H']$,
  $$\left|\widehat{P}^{(n)}(s' \mid s, a) - P(s' \mid s, a)\right| \le \sqrt{\frac{2 P(s' \mid s, a)\,\ell}{n}} + \frac{2 \ell}{3 n}.$$
- **$\mathcal{E}_2$ (Value concentration on the fixed $V_{h+1}^*$):** For all $h \in [H']$, $(s, a) \in \mathcal{S} \times \mathcal{A}$, and $n \in [K H']$,
  $$\left|(\widehat{P}^{(n)} - P) V_{h+1}^*(s, a)\right| \le \sqrt{\frac{2\,\mathrm{Var}_P(V_{h+1}^*)(s, a)\,\ell}{n}} + \frac{2 H \ell}{3 n}.$$
- **$\mathcal{E}_3$ (Squared-deviation concentration on the fixed $V_{h+1}^*$):** For all $h \in [H']$, $(s, a) \in \mathcal{S} \times \mathcal{A}$, and $n \in [K H']$, setting $g_{h, s, a}(s') := \big(V_{h+1}^*(s') - (P V_{h+1}^*)(s, a)\big)^2$,
  $$\left|(\widehat{P}^{(n)} g_{h, s, a})(s, a) - \mathrm{Var}_P(V_{h+1}^*)(s, a)\right| \le \sqrt{\frac{2 H^2\,\mathrm{Var}_P(V_{h+1}^*)(s, a)\,\ell}{n}} + \frac{2 H^2 \ell}{3 n}.$$
- **$\mathcal{E}_4$ (Expected-to-empirical count dominance):** For all $(s, a) \in \mathcal{S} \times \mathcal{A}$ and all $k \in \{1, \dots, K + 1\}$ (with $D_0(s, a) := 0$),
  $$D_{k-1}(s, a) \le 2 N_k(s, a) + 2 H' \ell.$$

Let $\mathcal{E} := \mathcal{E}_1 \cap \mathcal{E}_2 \cap \mathcal{E}_3 \cap \mathcal{E}_4$.

**Lemma 4 (High Probability of $\mathcal{E}$).**
For every fixed admissible pair $(P, r)$, $\mathbb{P}_{\mathrm{tape}}(\mathcal{E}^c) \le \frac{67}{720}\delta$ and hence $\mathbb{P}_{\mathrm{tape}}(\mathcal{E}) \ge 1 - \delta$.

*Proof.* By definition of $\ell = \log\!\big(\frac{16 S^2 A H^2 K}{\delta}\big)$, we have $e^{-\ell} = \frac{\delta}{16 S^2 A H^2 K}$.
1. For $\mathcal{E}_1$: for each fixed $(s, a, s', n)$, $\mathbf{1}[Y_{s, a}^{(j)} = s']$ has mean $p = P(s' \mid s, a)$, variance $p(1 - p) \le p$, and range deviation $\le 1$. Lemma 2 and a union bound over $S^2 A K H'$ tuples give $\mathbb{P}_{\mathrm{tape}}(\mathcal{E}_1^c) \le 2 S^2 A K H' e^{-\ell}$.
2. For $\mathcal{E}_2$: because $r$ is fixed before exploration, each $V_{h+1}^* : \mathcal{S} \to [0, H]$ is deterministic (independent of the tapes), with $|V_{h+1}^*(Y_{s, a}^{(j)}) - (P V_{h+1}^*)(s, a)| \le H$. Lemma 2 and a union bound over $(H')^2 S A K$ tuples give $\mathbb{P}_{\mathrm{tape}}(\mathcal{E}_2^c) \le 2 (H')^2 S A K e^{-\ell}$.
3. For $\mathcal{E}_3$: each $g_{h, s, a} : \mathcal{S} \to [0, H^2]$ is deterministic with mean $\sigma^2 = \mathrm{Var}_P(V_{h+1}^*)(s, a)$, range deviation $\le H^2$, and variance $\mathrm{Var}_P(g_{h, s, a}) \le \mathbb{E}_P[g_{h, s, a}^2] \le H^2 \sigma^2$. Lemma 2 and a union bound over $(H')^2 S A K$ tuples give $\mathbb{P}_{\mathrm{tape}}(\mathcal{E}_3^c) \le 2 (H')^2 S A K e^{-\ell}$.
4. For $\mathcal{E}_4$: the $k = 1$ bound $0 \le 2 H' \ell$ holds identically. By Lemma 1 (pulling back from $\mathbb{P}_{\mathrm{env}}$ to $\mathbb{P}_{\mathrm{tape}}$), Lemma 3, and a union bound over $S A K$ tuples $(s, a, m)$ ($m = k - 1 \in [K]$), $\mathbb{P}_{\mathrm{tape}}(\mathcal{E}_4^c) \le S A K e^{-\ell}$.

Using $H' < H$, $H \ge 3$, and $S \ge 5$,
$$\mathbb{P}_{\mathrm{tape}}(\mathcal{E}^c) \le \frac{2 S^2 A K H + 4 H^2 S A K + S A K}{16 S^2 A H^2 K}\,\delta = \left(\frac{1}{8 H} + \frac{1}{4 S} + \frac{1}{16 S H^2}\right)\delta \le \left(\frac{1}{24} + \frac{1}{20} + \frac{1}{720}\right)\delta = \frac{67}{720}\delta < \delta,$$
so $\mathbb{P}_{\mathrm{tape}}(\mathcal{E}) \ge 1 - \delta$. $\square$

### 3.4 Deterministic Consequences of $\mathcal{E}_1 \cap \mathcal{E}_2 \cap \mathcal{E}_3$

**Lemma 5 (Empirical Componentwise and Standard-Deviation Bounds).**
On $\mathcal{E}_1 \cap \mathcal{E}_2 \cap \mathcal{E}_3$, for every $(s, a) \in \mathcal{S} \times \mathcal{A}$ and every $n \in [K H']$:
1. For every $s' \in \mathcal{S}$,
   $$\left|\widehat{P}^{(n)}(s' \mid s, a) - P(s' \mid s, a)\right| \le 2 \sqrt{\frac{2 \widehat{P}^{(n)}(s' \mid s, a)\,\ell}{n}} + \frac{10 \ell}{3 n}.$$
2. For every $h \in [H']$, writing $\sigma := \sqrt{\mathrm{Var}_P(V_{h+1}^*)(s, a)}$ and $\widehat{\sigma}_n := \sqrt{\mathrm{Var}_{\widehat{P}^{(n)}}(V_{h+1}^*)(s, a)}$,
   $$\widehat{\sigma}_n \le \sigma + H \sqrt{\frac{\ell}{n}} \qquad \text{and} \qquad \sigma \le \widehat{\sigma}_n + \frac{7}{2} H \sqrt{\frac{\ell}{n}}.$$

*Proof.*
1. Set $x := |\widehat{P}^{(n)}(s' \mid s, a) - P(s' \mid s, a)| \ge 0$, $\widehat{p} := \widehat{P}^{(n)}(s' \mid s, a)$, $p := P(s' \mid s, a) \le \widehat{p} + x$, and $\alpha := \sqrt{2 \ell / n}$. On $\mathcal{E}_1$, using $\sqrt{\widehat{p} + x} \le \sqrt{\widehat{p}} + \sqrt{x}$ and $\alpha \sqrt{x} \le \frac{1}{2} x + \frac{1}{2}\alpha^2 = \frac{1}{2} x + \frac{\ell}{n}$,
   $$x \le \alpha \sqrt{\widehat{p} + x} + \frac{2 \ell}{3 n} \le \alpha \sqrt{\widehat{p}} + \frac{1}{2} x + \frac{\ell}{n} + \frac{2 \ell}{3 n},$$
   so $\frac{1}{2} x \le \alpha \sqrt{\widehat{p}} + \frac{5 \ell}{3 n}$, giving $x \le 2 \alpha \sqrt{\widehat{p}} + \frac{10 \ell}{3 n}$.
2. By the algebraic variance-shift identity,
   $$\widehat{\sigma}_n^2 = (\widehat{P}^{(n)} g_{h, s, a})(s, a) - \Big((\widehat{P}^{(n)} - P) V_{h+1}^*(s, a)\Big)^2.$$
   Dropping the subtracted square and applying $\mathcal{E}_3$ gives
   $$\widehat{\sigma}_n^2 \le \sigma^2 + \sqrt{2}\,H \sigma \sqrt{\frac{\ell}{n}} + \frac{2 H^2 \ell}{3 n} \le \left(\sigma + H \sqrt{\frac{\ell}{n}}\right)^2,$$
   since $\sqrt{2} < 2$ and $\frac{2}{3} < 1$; taking square roots yields the first inequality.

   For the second inequality, set $v := H \sqrt{\ell / n}$. Since $|(\widehat{P}^{(n)} - P) V_{h+1}^*(s, a)| \le H$, event $\mathcal{E}_2$ gives
   $$\Big((\widehat{P}^{(n)} - P) V_{h+1}^*(s, a)\Big)^2 \le H \left|(\widehat{P}^{(n)} - P) V_{h+1}^*(s, a)\right| \le \sqrt{2}\,\sigma v + \frac{2}{3} v^2.$$
   Combining this with $\mathcal{E}_3$ and the variance-shift identity yields
   $$\sigma^2 \le (\widehat{P}^{(n)} g_{h, s, a})(s, a) + \sqrt{2}\,\sigma v + \frac{2}{3} v^2 \le \widehat{\sigma}_n^2 + 2\sqrt{2}\,\sigma v + \frac{4}{3} v^2.$$
   Completing the square gives
   $$\big(\sigma - \sqrt{2}\,v\big)^2 = \sigma^2 - 2\sqrt{2}\,\sigma v + 2 v^2 \le \widehat{\sigma}_n^2 + \frac{10}{3} v^2 \le \big(\widehat{\sigma}_n + 2 v\big)^2,$$
   whence $\sigma - \sqrt{2}\,v \le \widehat{\sigma}_n + 2 v$. Since $\sqrt{2} < \frac{3}{2}$, we obtain $\sigma \le \widehat{\sigma}_n + \frac{7}{2} v$. $\square$

**Lemma 6 (Multiplicative Transition Error Bounds).**
On $\mathcal{E}_1$, for every $(s, a) \in \mathcal{S} \times \mathcal{A}$, every $n \in [K H']$, every $B > 0$, every $\eta > 0$, and every function $f : \mathcal{S} \to [0, B]$:
1. $\displaystyle\sum_{s' \in \mathcal{S}} \big|P(s' \mid s, a) - \widehat{P}^{(n)}(s' \mid s, a)\big|\,f(s') \le \eta (\widehat{P}^{(n)} f)(s, a) + \left(\frac{2}{\eta} + \frac{10}{3}\right)\frac{S B \ell}{n}.$
2. $\displaystyle\sum_{s' \in \mathcal{S}} \big|\widehat{P}^{(n)}(s' \mid s, a) - P(s' \mid s, a)\big|\,f(s') \le \eta (P f)(s, a) + \left(\frac{1}{2 \eta} + \frac{2}{3}\right)\frac{S B \ell}{n}.$

*Proof.*
1. By Lemma 5(1) and AM-GM ($2\sqrt{\frac{2 \widehat{p} \ell}{n}} = 2\sqrt{\eta \widehat{p}}\sqrt{\frac{2 \ell}{\eta n}} \le \eta \widehat{p} + \frac{2 \ell}{\eta n}$),
   $$\sum_{s'} \big|P(s' \mid s, a) - \widehat{P}^{(n)}(s' \mid s, a)\big|\,f(s') \le \sum_{s'} \left(\eta \widehat{P}^{(n)}(s' \mid s, a) + \frac{2 \ell}{\eta n} + \frac{10 \ell}{3 n}\right) f(s') \le \eta(\widehat{P}^{(n)} f)(s, a) + \left(\frac{2}{\eta} + \frac{10}{3}\right)\frac{S B \ell}{n}.$$
2. By $\mathcal{E}_1$ and AM-GM ($\sqrt{\frac{2 p \ell}{n}} = \sqrt{2 \eta p}\sqrt{\frac{\ell}{\eta n}} \le \eta p + \frac{\ell}{2 \eta n}$),
   $$\sum_{s'} \big|\widehat{P}^{(n)}(s' \mid s, a) - P(s' \mid s, a)\big|\,f(s') \le \sum_{s'} \left(\eta P(s' \mid s, a) + \frac{\ell}{2 \eta n} + \frac{2 \ell}{3 n}\right) f(s') \le \eta(P f)(s, a) + \left(\frac{1}{2 \eta} + \frac{2}{3}\right)\frac{S B \ell}{n}. \quad \square$$

---

## 4. Phase 1 Analysis: Damped Maximum-Coverage Guarantee

Define the post-exploration damped inverse-count reward
$$g(s, a) := \frac{1}{N(s, a) + N_{\mathrm{thr}}},$$
where $N(s, a) = N_{K+1}(s, a)$. For any stationary reward function $\tilde{r} : \mathcal{S} \times \mathcal{A} \to \mathbb{R}_{\ge 0}$, define the $(H - 1)$-step auxiliary MDP value functions (with terminal condition $J_H^{\pi}(\cdot; \tilde{r}) = J_H^*(\cdot; \tilde{r}) \equiv 0$) for $h = H', H' - 1, \dots, 1$:
$$J_h^\pi(s; \tilde{r}) := \tilde{r}(s, \pi_h(s)) + (P J_{h+1}^\pi(\cdot; \tilde{r}))(s, \pi_h(s)),$$
$$Q_h^*(s, a; \tilde{r}) := \tilde{r}(s, a) + (P J_{h+1}^*(\cdot; \tilde{r}))(s, a), \qquad J_h^*(s; \tilde{r}) := \max_{a \in \mathcal{A}} Q_h^*(s, a; \tilde{r}).$$
Write $J_h^\pi(s) := J_h^\pi(s; g)$ and $J_h^*(s) := J_h^*(s; g)$ for the post-exploration reward $g$, and write $V_{k, h}^*(s) := J_h^*(s; \tilde{r}_k)$ and $Q_{k, h}^*(s, a) := Q_h^*(s, a; \tilde{r}_k)$ for episode $k$'s exploration reward $\tilde{r}_k$.

**Lemma 7 (Phase 1 Optimism and Upper Bound).**
On $\mathcal{E}_1$, for every episode $k \in [K]$, every stage $h \in [H']$, and every state $s \in \mathcal{S}$:
1. $V_{k, h}^*(s) \le \widetilde{V}_{k, h}(s) \le V_{\max}$.
2. Letting $a = \pi_{k, h}(s)$,
   $$\widetilde{V}_{k, h}(s) \le \tilde{r}_k(s, a) + 2 \tilde{b}_k(s, a) + \left(1 + \frac{1}{H}\right)(P \widetilde{V}_{k, h+1})(s, a).$$
3. Consequently,
   $$V_{k, 1}^*(x_1) \le \widetilde{V}_{k, 1}(x_1) \le e \sum_{s, a} d^{\pi_k}(s, a)\,\tilde{r}_k(s, a) + 2 e \sum_{s, a} d^{\pi_k}(s, a)\,\tilde{b}_k(s, a).$$

*Proof.*
1. Clearly $0 \le \widetilde{V}_{k, h}(s) \le V_{\max}$ and $0 \le Q_{k, h}^*(s, a) \le (H - h)/N_{\mathrm{thr}} \le V_{\max}$. We prove $V_{k, h}^*(s) \le \widetilde{V}_{k, h}(s)$ by backward induction from $h = H$ (where both are $0$) down to $1$. Assume $V_{k, h+1}^* \le \widetilde{V}_{k, h+1}$, and fix $(s, a)$.
   - If $N_k(s, a) < N_0$, then $\max(N_k(s, a), 1) \le N_0$ (since $N_0 \ge 1$), so $\tilde{b}_k(s, a) = V_{\max}$ and $\widetilde{Q}_{k, h}(s, a) = V_{\max} \ge Q_{k, h}^*(s, a)$.
   - If $N_k(s, a) \ge N_0 \ge 1$, apply Lemma 6(1) to $f = \widetilde{V}_{k, h+1} \in [0, V_{\max}]$ with $B = V_{\max}$ and $\eta = \frac{1}{2H}$:
     $$(P - \widehat{P}_k)\widetilde{V}_{k, h+1}(s, a) \le \frac{1}{2H}(\widehat{P}_k \widetilde{V}_{k, h+1})(s, a) + \left(4 H + \frac{10}{3}\right)\frac{S V_{\max} \ell}{N_k(s, a)}.$$
     Since $H \ge 3$, $4 H + \frac{10}{3} \le 8 H$, so the last term is at most $\frac{8 H S \ell V_{\max}}{N_k(s, a)} = \frac{N_0 V_{\max}}{N_k(s, a)} = \tilde{b}_k(s, a)$. Thus
     $$\left(1 + \frac{1}{2H}\right)(\widehat{P}_k \widetilde{V}_{k, h+1})(s, a) + \tilde{b}_k(s, a) \ge (P \widetilde{V}_{k, h+1})(s, a) \ge (P V_{k, h+1}^*)(s, a),$$
     yielding $\widetilde{Q}_{k, h}(s, a) \ge \min\!\big(V_{\max},\; \tilde{r}_k(s, a) + (P V_{k, h+1}^*)(s, a)\big) = Q_{k, h}^*(s, a)$.
   Taking $\max_{a \in \mathcal{A}}$ gives $V_{k, h}^*(s) \le \widetilde{V}_{k, h}(s)$.

2. Fix $(h, s)$ and let $a = \pi_{k, h}(s)$.
   - If $N_k(s, a) < N_0$, then $\tilde{b}_k(s, a) = V_{\max} \ge \widetilde{V}_{k, h}(s)$, so the inequality holds trivially by nonnegativity of $\tilde{r}_k, \tilde{b}_k, P \widetilde{V}_{k, h+1}$.
   - If $N_k(s, a) \ge N_0 \ge 1$, apply Lemma 6(2) to $f = \widetilde{V}_{k, h+1}$ with $B = V_{\max}$ and $\eta = \frac{1}{4H}$:
     $$(\widehat{P}_k \widetilde{V}_{k, h+1})(s, a) \le \left(1 + \frac{1}{4H}\right)(P \widetilde{V}_{k, h+1})(s, a) + \left(2 H + \frac{2}{3}\right)\frac{S V_{\max} \ell}{N_k(s, a)}.$$
     For $H \ge 3$, $2 H + \frac{2}{3} \le 3 H$, $(1 + \frac{1}{2H})(1 + \frac{1}{4H}) = 1 + \frac{3}{4H} + \frac{1}{8H^2} \le 1 + \frac{1}{H}$, and $(1 + \frac{1}{2H}) \cdot 3 \le \frac{7}{2} \le 8$. Hence
     $$\left(1 + \frac{1}{2H}\right)(\widehat{P}_k \widetilde{V}_{k, h+1})(s, a) \le \left(1 + \frac{1}{H}\right)(P \widetilde{V}_{k, h+1})(s, a) + \frac{8 H S \ell V_{\max}}{N_k(s, a)} = \left(1 + \frac{1}{H}\right)(P \widetilde{V}_{k, h+1})(s, a) + \tilde{b}_k(s, a).$$
     Substituting into $\widetilde{V}_{k, h}(s) \le \tilde{r}_k(s, a) + (1 + \frac{1}{2H})(\widehat{P}_k \widetilde{V}_{k, h+1})(s, a) + \tilde{b}_k(s, a)$ establishes Part 2.

3. Unrolling Part 2 from $h = 1$ to $H'$ (with $\widetilde{V}_{k, H} \equiv 0$) gives
   $$\widetilde{V}_{k, 1}(x_1) \le \sum_{h=1}^{H'} \left(1 + \frac{1}{H}\right)^{h-1} \sum_{s, a} d_h^{\pi_k}(s, a)\big(\tilde{r}_k(s, a) + 2 \tilde{b}_k(s, a)\big).$$
   Using $(1 + \frac{1}{H})^{h-1} \le (1 + \frac{1}{H})^H \le e$ for $h - 1 < H$ and summing over $h \in [H']$ proves Part 3. $\square$

**Proposition 1 (Phase 1 Coverage Bound).**
On $\mathcal{E}_1 \cap \mathcal{E}_4$,
$$J_1^*(x_1) \le \frac{2 e S A\big(\log(K + 1) + 1\big)}{K}.$$

*Proof.* Since $N_k(s, a) \le N_{K+1}(s, a) = N(s, a)$ for all $k \in [K]$, we have $g(s, a) \le \tilde{r}_k(s, a)$ pointwise and therefore $J_1^*(x_1) \le V_{k, 1}^*(x_1)$ for every $k \in [K]$. Averaging over $k \in [K]$ and applying Lemma 7(3),
$$J_1^*(x_1) \le \frac{1}{K}\sum_{k=1}^K V_{k, 1}^*(x_1) \le \frac{e}{K}\sum_{s, a}\sum_{k=1}^K d^{\pi_k}(s, a)\,\tilde{r}_k(s, a) + \frac{2 e}{K}\sum_{s, a}\sum_{k=1}^K d^{\pi_k}(s, a)\,\tilde{b}_k(s, a).$$
Fix $(s, a) \in \mathcal{S} \times \mathcal{A}$. Note that $\ell > 1$, $d^{\pi_k}(s, a) = D_k(s, a) - D_{k-1}(s, a) \le H'$, and $\frac{v - u}{v} = 1 - \frac{u}{v} \le \log\!\big(\frac{v}{u}\big)$ for all $0 < u \le v$.

1. **Reward sum:** By $\mathcal{E}_4$, $D_{k-1}(s, a) \le 2 N_k(s, a) + 2 H' \ell$. Since $S \ge 5$, $H \ge 3$, and $\ell > 1$, we have $2 H' \ell + H' \le 3 H \ell < 32 H^2 S \ell(1 + \log(K + 1)) = N_{\mathrm{thr}}$, whence $D_k(s, a) + N_{\mathrm{thr}} \le 2(N_k(s, a) + N_{\mathrm{thr}})$. Thus
   $$\sum_{k=1}^K \frac{d^{\pi_k}(s, a)}{N_k(s, a) + N_{\mathrm{thr}}} \le 2 \sum_{k=1}^K \frac{D_k(s, a) - D_{k-1}(s, a)}{D_k(s, a) + N_{\mathrm{thr}}} \le 2 \sum_{k=1}^K \log\!\left(\frac{D_k(s, a) + N_{\mathrm{thr}}}{D_{k-1}(s, a) + N_{\mathrm{thr}}}\right) = 2 \log\!\left(1 + \frac{D_K(s, a)}{N_{\mathrm{thr}}}\right) \le 2 \log(K + 1),$$
   because $D_K(s, a) \le K H' \le K N_{\mathrm{thr}}$.

2. **Bonus sum:** Partition $[K]$ into $I_< := \{k \in [K] : N_k(s, a) < N_0\}$ and $I_\ge := \{k \in [K] : N_k(s, a) \ge N_0\}$.
   - *On $I_<$:* If $I_<$ is empty, the sum is $0 \le 3 N_0 V_{\max}$. Otherwise let $k_0 := \max I_<$. By $\tilde{b}_k(s, a) \le V_{\max}$, $\mathcal{E}_4$, $N_{k_0}(s, a) < N_0$, and $2 H' \ell + H' \le 3 H \ell \le 8 H S \ell = N_0$,
     $$\sum_{k \in I_<} d^{\pi_k}(s, a)\,\tilde{b}_k(s, a) \le V_{\max} D_{k_0}(s, a) \le V_{\max}\big(2 N_{k_0}(s, a) + 2 H' \ell + H'\big) \le 3 N_0 V_{\max}.$$
   - *On $I_\ge$:* For every $k \in I_\ge$, $N_k(s, a) \ge N_0 \ge 1$. Using $\mathcal{E}_4$ and $2 H' \ell + 2 H' \le 4 H \ell \le 8 H S \ell = N_0 \le N_k(s, a)$,
     $$D_k(s, a) + H' = D_{k-1}(s, a) + d^{\pi_k}(s, a) + H' \le 2 N_k(s, a) + 2 H' \ell + 2 H' \le 3 N_k(s, a).$$
     Therefore $\frac{1}{N_k(s, a)} \le \frac{3}{D_k(s, a) + H'}$, and extending the nonnegative sum to all $k \in [K]$ gives
     $$\sum_{k \in I_\ge} d^{\pi_k}(s, a)\,\tilde{b}_k(s, a) \le 3 N_0 V_{\max} \sum_{k=1}^K \frac{D_k(s, a) - D_{k-1}(s, a)}{D_k(s, a) + H'} \le 3 N_0 V_{\max} \log\!\left(\frac{D_K(s, a) + H'}{H'}\right) \le 3 N_0 V_{\max} \log(K + 1).$$
   - *Combining $I_<$ and $I_\ge$:* Substituting $N_0 = 8 H S \ell$ and $V_{\max} = \frac{H'}{32 H^2 S \ell (1 + \log(K+1))}$,
     $$\sum_{k=1}^K d^{\pi_k}(s, a)\,\tilde{b}_k(s, a) \le 3 N_0 V_{\max}\big(1 + \log(K + 1)\big) = \frac{3 \cdot 8 H S \ell \cdot H'}{32 H^2 S \ell} = \frac{3 H'}{4 H} < \frac{3}{4}.$$

Summing both bounds over all $(s, a) \in \mathcal{S} \times \mathcal{A}$ gives
$$J_1^*(x_1) \le \frac{e}{K}\left(2 S A \log(K + 1) + 2 \cdot \frac{3}{4} S A\right) \le \frac{2 e S A\big(\log(K + 1) + 1\big)}{K}. \quad \square$$

---

## 5. Phase 2 Analysis: Dual-Bound Empirical-Bernstein Planning with Gap Induction

### 5.1 Validity of the Optimistic and Pessimistic Bounds

**Lemma 8 (Minkowski Inequality for Standard Deviation).**
For any kernel $Q : \mathcal{S} \times \mathcal{A} \to \Delta(\mathcal{S})$, any $(s, a) \in \mathcal{S} \times \mathcal{A}$, and any $f_1, f_2 : \mathcal{S} \to \mathbb{R}$,
$$\sqrt{\mathrm{Var}_Q(f_1 + f_2)(s, a)} \le \sqrt{\mathrm{Var}_Q(f_1)(s, a)} + \sqrt{\mathrm{Var}_Q(f_2)(s, a)}, \qquad \mathrm{Var}_Q(f_2)(s, a) \le (Q f_2^2)(s, a).$$

*Proof.* Setting $\tilde{f}_i(s') := f_i(s') - (Q f_i)(s, a)$, Cauchy–Schwarz gives
$$\mathrm{Var}_Q(f_1 + f_2)(s, a) = \sum_{s'} Q(s' \mid s, a)\big(\tilde{f}_1(s') + \tilde{f}_2(s')\big)^2 \le \left(\sqrt{\mathrm{Var}_Q(f_1)(s, a)} + \sqrt{\mathrm{Var}_Q(f_2)(s, a)}\right)^2,$$
and $\mathrm{Var}_Q(f_2)(s, a) = (Q f_2^2)(s, a) - ((Q f_2)(s, a))^2 \le (Q f_2^2)(s, a)$. $\square$

**Lemma 9 (Optimism and Pessimism of Phase 2).**
On $\mathcal{E}_1 \cap \mathcal{E}_2 \cap \mathcal{E}_3$, for every stage $h \in [H]$ and every state $s \in \mathcal{S}$,
$$0 \le \underline{V}_h(s) \le V_h^{\widehat{\pi}}(s) \le V_h^*(s) \le \overline{V}_h(s) \le H - h + 1.$$

*Proof.* We proceed by backward induction from $h = H$ down to $1$.
- *Base case $h = H$:* By definition, $\underline{V}_H(s) = V_H^{\widehat{\pi}}(s) = V_H^*(s) = \overline{V}_H(s) = \max_a r_H(s, a) \in [0, 1]$.
- *Inductive step ($h \in [H']$):* Assume $0 \le \underline{V}_{h+1} \le V_{h+1}^{\widehat{\pi}} \le V_{h+1}^* \le \overline{V}_{h+1} \le H - h$. Then $0 \le W_{h+1}(s') \le H - h < H$, and any $f \in \{\underline{V}_{h+1}, \overline{V}_{h+1}\}$ satisfies $|f(s') - V_{h+1}^*(s')| \le W_{h+1}(s')$ for all $s' \in \mathcal{S}$.

  We first show that for every $(s, a)$ with $n := N(s, a) \ge 1$ and every $f \in \{\underline{V}_{h+1}, \overline{V}_{h+1}\}$, $|(\widehat{P} - P) f(s, a)| \le \widehat{b}_h(s, a)$. Write
  $$\big|(\widehat{P} - P) f(s, a)\big| \le \big|(\widehat{P} - P) V_{h+1}^*(s, a)\big| + \big|(\widehat{P} - P)(f - V_{h+1}^*)(s, a)\big|.$$
  For the first term, let $\sigma := \sqrt{\mathrm{Var}_P(V_{h+1}^*)(s, a)}$ and $\widehat{\sigma}_n := \sqrt{\mathrm{Var}_{\widehat{P}}(V_{h+1}^*)(s, a)}$. By $\mathcal{E}_2$ and Lemma 5(2) ($\sigma \le \widehat{\sigma}_n + \frac{7}{2} H\sqrt{\ell/n}$),
  $$\big|(\widehat{P} - P) V_{h+1}^*(s, a)\big| \le \sqrt{\frac{2 \ell}{n}}\,\sigma + \frac{2 H \ell}{3 n} \le \sqrt{\frac{2 \ell}{n}}\,\widehat{\sigma}_n + \left(\frac{7\sqrt{2}}{2} + \frac{2}{3}\right)\frac{H \ell}{n} \le \sqrt{\frac{2 \ell}{n}}\,\widehat{\sigma}_n + \frac{2 H^2 \ell}{n},$$
  since $\frac{7\sqrt{2}}{2} + \frac{2}{3} < \frac{7 \cdot (3/2)}{2} + \frac{2}{3} = \frac{71}{12} < 6 \le 2 H$ for $H \ge 3$. Applying Lemma 8 to $V_{h+1}^* = \underline{V}_{h+1} + (V_{h+1}^* - \underline{V}_{h+1})$ with $(V_{h+1}^* - \underline{V}_{h+1})^2 \le H W_{h+1}$ gives
  $$\widehat{\sigma}_n \le \sqrt{\mathrm{Var}_{\widehat{P}}(\underline{V}_{h+1})(s, a)} + \sqrt{H\,(\widehat{P} W_{h+1})(s, a)},$$
  and AM-GM gives $\sqrt{\frac{2 H \ell\,(\widehat{P} W_{h+1})(s, a)}{n}} \le \frac{1}{4H}(\widehat{P} W_{h+1})(s, a) + \frac{2 H^2 \ell}{n}$, whence
  $$\big|(\widehat{P} - P) V_{h+1}^*(s, a)\big| \le \sqrt{\frac{2\,\mathrm{Var}_{\widehat{P}}(\underline{V}_{h+1})(s, a)\,\ell}{n}} + \frac{1}{4H}(\widehat{P} W_{h+1})(s, a) + \frac{4 H^2 \ell}{n}.$$
  For the second term, Lemma 6(1) applied to $W_{h+1} \in [0, H]$ with $\eta = \frac{1}{4H}$ and $B = H$ (using $8 H + \frac{10}{3} \le 10 H$ for $H \ge 3$) yields
  $$\big|(\widehat{P} - P)(f - V_{h+1}^*)(s, a)\big| \le \sum_{s'} \big|P(s' \mid s, a) - \widehat{P}(s' \mid s, a)\big|\,W_{h+1}(s') \le \frac{1}{4H}(\widehat{P} W_{h+1})(s, a) + \frac{10 H^2 S \ell}{n}.$$
  Adding both terms and using $4 + 10 S \le 15 S$ proves $|(\widehat{P} - P) f(s, a)| \le \widehat{b}_h(s, a)$.

  Now verify the value sandwich at stage $h$:
  - For every $(s, a)$ with $N(s, a) = 0$, $\widehat{b}_h(s, a) = H$ and $r_h(s, a) + (\widehat{P} \underline{V}_{h+1})(s, a) \le H - h + 1 \le H$, so $\underline{Q}_h(s, a) = 0 \le Q_h^*(s, a)$ and $\overline{Q}_h(s, a) = H - h + 1 \ge Q_h^*(s, a)$.
  - For every $(s, a)$ with $N(s, a) \ge 1$, $|(\widehat{P} - P) f(s, a)| \le \widehat{b}_h(s, a)$ and the induction hypothesis give
    $$\underline{Q}_h(s, a) \le \max\!\big(0,\; r_h(s, a) + (P \underline{V}_{h+1})(s, a)\big) \le Q_h^*(s, a) \le \min\!\big(H - h + 1,\; r_h(s, a) + (P \overline{V}_{h+1})(s, a)\big) \le \overline{Q}_h(s, a).$$
  Taking $\max_a$ gives $V_h^*(s) \le \overline{V}_h(s) \le H - h + 1$. Finally, for $a = \widehat{\pi}_h(s)$: if $\underline{Q}_h(s, a) \le 0$, then $\underline{V}_h(s) = 0 \le V_h^{\widehat{\pi}}(s)$; if $\underline{Q}_h(s, a) > 0$, then necessarily $N(s, a) \ge 1$, so
  $$\underline{V}_h(s) = \underline{Q}_h(s, a) \le r_h(s, a) + (P \underline{V}_{h+1})(s, a) \le r_h(s, a) + (P V_{h+1}^{\widehat{\pi}})(s, a) = V_h^{\widehat{\pi}}(s).$$
  Since $V_h^{\widehat{\pi}}(s) \le V_h^*(s)$ holds for every policy, this completes the induction. $\square$

### 5.2 Policy-Independent Universal Cumulative Variance Identity

**Lemma 10 (Universal Cumulative Variance Identity for $V^*$).**
For **any** deterministic Markov policy $\pi$, any stage $h \in [H']$, and any state $s \in \mathcal{S}$,
$$\sum_{t=h}^{H'} \sum_{s', a'} d_{h \to t}^\pi(s', a' \mid s)\,\mathrm{Var}_P(V_{t+1}^*)(s', a') \le H^2.$$

*Proof.* Define the potential $\Phi_t(s') := V_t^*(s')^2 - 2 H V_t^*(s')$. Fix $t \in \{h, \dots, H'\}$ and $(s', a') \in \mathcal{S} \times \mathcal{A}$. Because $r_t(s', a') \ge 0$, we have $0 \le (P V_{t+1}^*)(s', a') \le Q_t^*(s', a') \le V_t^*(s') \le H$, so $V_t^*(s') - (P V_{t+1}^*)(s', a') \ge 0$ and $V_t^*(s') + (P V_{t+1}^*)(s', a') \le 2 H$. Therefore,
$$\begin{aligned}
\mathrm{Var}_P(V_{t+1}^*)(s', a')
&= \big(P (V_{t+1}^*)^2\big)(s', a') - V_t^*(s')^2 + \Big(V_t^*(s') + (P V_{t+1}^*)(s', a')\Big)\Big(V_t^*(s') - (P V_{t+1}^*)(s', a')\Big) \\
&\le \big(P (V_{t+1}^*)^2\big)(s', a') - V_t^*(s')^2 + 2 H\Big(V_t^*(s') - (P V_{t+1}^*)(s', a')\Big) \\
&= (P \Phi_{t+1})(s', a') - \Phi_t(s').
\end{aligned}$$
Taking expectation over $(s_t, a_t) \sim d_{h \to t}^\pi(\cdot \mid s)$, summing from $t = h$ to $H'$, and using $\mathbb{E}_\pi[(P \Phi_{t+1})(s_t, a_t) \mid s_h = s] = \mathbb{E}_\pi[\Phi_{t+1}(s_{t+1}) \mid s_h = s]$, the right-hand side telescopes exactly:
$$\sum_{t=h}^{H'} \mathbb{E}_\pi\!\big[\mathrm{Var}_P(V_{t+1}^*)(s_t, a_t) \mid s_h = s\big] \le \mathbb{E}_\pi\!\big[\Phi_H(s_H) \mid s_h = s\big] - \Phi_h(s).$$
Since $0 \le V_H^*(s_H) \le 1 < 2 H$, we have $\Phi_H(s_H) = V_H^*(s_H)(V_H^*(s_H) - 2 H) \le 0$. Meanwhile, $-\Phi_h(s) = 2 H V_h^*(s) - V_h^*(s)^2 = H^2 - (H - V_h^*(s))^2 \le H^2$. Combining both bounds yields the claim. $\square$

### 5.3 Width Recursion and Gap-Dependent Backward Induction

Partition $\mathcal{S} \times \mathcal{A}$ at the Phase 1 damping threshold $N_{\mathrm{thr}}$:
$$\mathcal{G} := \big\{(s, a) \in \mathcal{S} \times \mathcal{A} : N(s, a) \ge N_{\mathrm{thr}}\big\}, \qquad \mathcal{B} := \big\{(s, a) \in \mathcal{S} \times \mathcal{A} : N(s, a) < N_{\mathrm{thr}}\big\}.$$

**Lemma 11 (Width Bound Along $\overline{\pi}$).**
On $\mathcal{E}_1 \cap \mathcal{E}_2 \cap \mathcal{E}_3$, for every stage $h \in [H']$ and every state $s \in \mathcal{S}$,
$$W_h(s) \le A_h(s) + B_h(s) + C_h(s),$$
where (writing $\sigma_t(s', a') := \sqrt{\mathrm{Var}_P(V_{t+1}^*)(s', a')}$):
$$A_h(s) := 2 e^2 \sum_{t=h}^{H'} \sum_{(s', a') \in \mathcal{G}} d_{h \to t}^{\overline{\pi}}(s', a' \mid s)\sqrt{\frac{2\,\sigma_t(s', a')^2\,\ell}{N(s', a')}},$$
$$B_h(s) := 40 e^2 H^2 S \ell \sum_{t=h}^{H'} \sum_{(s', a') \in \mathcal{G}} \frac{d_{h \to t}^{\overline{\pi}}(s', a' \mid s)}{N(s', a')}, \qquad C_h(s) := e^2 H \sum_{t=h}^{H'} \sum_{(s', a') \in \mathcal{B}} d_{h \to t}^{\overline{\pi}}(s', a' \mid s).$$

*Proof.* Fix $h \in [H']$, $s \in \mathcal{S}$, and let $a := \overline{\pi}_h(s)$. We first verify the one-step recursion
$$W_h(s) \le \left(1 + \frac{2}{H}\right)(P W_{h+1})(s, a) + \mathbf{1}[(s, a) \in \mathcal{G}]\left(2\sqrt{\frac{2\,\sigma_h(s, a)^2\,\ell}{N(s, a)}} + \frac{40 H^2 S \ell}{N(s, a)}\right) + H\,\mathbf{1}[(s, a) \in \mathcal{B}]. \tag{$\star$}$$
- *If $(s, a) \in \mathcal{B}$:* By Lemma 9, $W_h(s) \le H - h + 1 \le H$ and $P W_{h+1} \ge 0$, so $(\star)$ holds trivially.
- *If $(s, a) \in \mathcal{G}$:* Then $n := N(s, a) \ge N_{\mathrm{thr}} \ge 1$. Using $\underline{V}_h(s) \ge \underline{Q}_h(s, a)$ and $\min(H - h + 1, u) - \max(0, v) \le u - v$,
  $$W_h(s) \le \overline{Q}_h(s, a) - \underline{Q}_h(s, a) \le (\widehat{P} W_{h+1})(s, a) + 2 \widehat{b}_h(s, a) = \left(1 + \frac{1}{H}\right)(\widehat{P} W_{h+1})(s, a) + 2\sqrt{\frac{2\,\mathrm{Var}_{\widehat{P}}(\underline{V}_{h+1})(s, a)\,\ell}{n}} + \frac{30 H^2 S \ell}{n}.$$
  Applying Lemma 8 to $\underline{V}_{h+1} = V_{h+1}^* + (\underline{V}_{h+1} - V_{h+1}^*)$ and Lemma 5(2) ($\widehat{\sigma}_n \le \sigma_h + H\sqrt{\ell/n}$),
  $$\sqrt{\mathrm{Var}_{\widehat{P}}(\underline{V}_{h+1})(s, a)} \le \sigma_h(s, a) + H\sqrt{\frac{\ell}{n}} + \sqrt{H\,(\widehat{P} W_{h+1})(s, a)}.$$
  Multiplying by $2\sqrt{2 \ell / n}$, applying AM-GM ($2\sqrt{\frac{2 H \ell\,(\widehat{P} W_{h+1})}{n}} \le \frac{1}{2H}(\widehat{P} W_{h+1}) + \frac{4 H^2 \ell}{n}$), and using $2\sqrt{2}\,H \le H^2$ (for $H \ge 3$) and $1 \le S$ yields
  $$W_h(s) \le \left(1 + \frac{3}{2H}\right)(\widehat{P} W_{h+1})(s, a) + 2\sqrt{\frac{2\,\sigma_h(s, a)^2\,\ell}{n}} + \frac{35 H^2 S \ell}{n}.$$
  Applying Lemma 6(2) to $W_{h+1} \in [0, H]$ with $\eta = \frac{1}{4H}$ and $B = H$ (using $2H + \frac{2}{3} \le 3H$, $(1 + \frac{3}{2H})(1 + \frac{1}{4H}) \le 1 + \frac{2}{H}$, and $(1 + \frac{3}{2H}) \cdot 3 \le 5$ for $H \ge 3$),
  $$\left(1 + \frac{3}{2H}\right)(\widehat{P} W_{h+1})(s, a) \le \left(1 + \frac{2}{H}\right)(P W_{h+1})(s, a) + \frac{5 H^2 S \ell}{n}.$$
  Substituting proves $(\star)$.

Unrolling $(\star)$ from $t = h$ to $H'$ (with $W_H \equiv 0$) and using $(1 + \frac{2}{H})^{t-h} \le (1 + \frac{2}{H})^H \le e^2$ yields $W_h(s) \le A_h(s) + B_h(s) + C_h(s)$. $\square$

**Proposition 2 (Gap-Dependent Planning Reduction).**
Define
$$M := \frac{64 e^4 H^2 \ell}{\rho} + 160 e^2 H^2 S \ell + 4 e^2 H N_{\mathrm{thr}}.$$
On $\mathcal{E}_1 \cap \mathcal{E}_2 \cap \mathcal{E}_3$, for every stage $h \in [H]$ and every state $s \in \mathcal{S}$,
$$V_h^*(s) - V_h^{\widehat{\pi}}(s) \le M \cdot J_h^*(s).$$

*Proof.* We proceed by backward induction from $h = H$ down to $1$.
- *Base case $h = H$:* Since $\widehat{\pi}_H(s) \in \arg\max_a r_H(s, a)$, $V_H^*(s) - V_H^{\widehat{\pi}}(s) = 0 = M \cdot J_H^*(s)$.
- *Inductive step ($h \in [H']$):* Assume $V_{h+1}^* - V_{h+1}^{\widehat{\pi}} \le M \cdot J_{h+1}^*$ pointwise. Fix $s \in \mathcal{S}$ and set $a := \widehat{\pi}_h(s)$. By the gap condition, two exhaustive cases arise:

  **Case 1 ($\Delta_h(s, a) = 0$).** Then $V_h^*(s) = Q_h^*(s, a) = r_h(s, a) + (P V_{h+1}^*)(s, a)$. Subtracting $V_h^{\widehat{\pi}}(s) = r_h(s, a) + (P V_{h+1}^{\widehat{\pi}})(s, a)$, applying the induction hypothesis, and using $g(s, a) > 0$,
  $$V_h^*(s) - V_h^{\widehat{\pi}}(s) = \big(P(V_{h+1}^* - V_{h+1}^{\widehat{\pi}})\big)(s, a) \le M\,(P J_{h+1}^*)(s, a) \le M\big(g(s, a) + (P J_{h+1}^*)(s, a)\big) \le M \cdot J_h^*(s).$$

  **Case 2 ($\Delta_h(s, a) \ge \rho$).** Since $V_{h+1}^* \ge V_{h+1}^{\widehat{\pi}}$, we have $V_h^*(s) - V_h^{\widehat{\pi}}(s) = \Delta_h(s, a) + (P(V_{h+1}^* - V_{h+1}^{\widehat{\pi}}))(s, a) \ge \rho$. By Lemmas 9 and 11,
  $$\rho \le V_h^*(s) - V_h^{\widehat{\pi}}(s) \le W_h(s) \le A_h(s) + B_h(s) + C_h(s).$$
  For any $x, y \ge 0$ with $x + y \ge \rho > 0$, we have $x + y \le \frac{4 x^2}{\rho} + 2 y$ (if $x \ge y$, then $x \ge \rho/2$ so $x + y \le 2 x \le \frac{4 x^2}{\rho}$; if $y > x$, then $x + y < 2 y$). Setting $x = A_h(s)$ and $y = B_h(s) + C_h(s)$ gives
  $$V_h^*(s) - V_h^{\widehat{\pi}}(s) \le \frac{4 A_h(s)^2}{\rho} + 2 B_h(s) + 2 C_h(s).$$
  Now use the pointwise bounds $\frac{1}{N(s', a')} \le 2 g(s', a')$ on $\mathcal{G}$ and $1 \le 2 N_{\mathrm{thr}}\,g(s', a')$ on $\mathcal{B}$ together with $J_h^{\overline{\pi}}(s) = \sum_{t=h}^{H'} \sum_{s', a'} d_{h \to t}^{\overline{\pi}}(s', a' \mid s)\,g(s', a')$:
  1. By Cauchy–Schwarz on $A_h(s)^2$, followed by **Lemma 10 applied to $\pi = \overline{\pi}$** and the $\mathcal{G}$-inequality:
     $$A_h(s)^2 \le 8 e^4 \ell \left(\sum_{t=h}^{H'}\sum_{(s', a') \in \mathcal{G}} d_{h \to t}^{\overline{\pi}}\,\mathrm{Var}_P(V_{t+1}^*)\right)\left(\sum_{t=h}^{H'}\sum_{(s', a') \in \mathcal{G}} \frac{d_{h \to t}^{\overline{\pi}}}{N(s', a')}\right) \le 8 e^4 \ell \cdot H^2 \cdot 2 J_h^{\overline{\pi}}(s) = 16 e^4 H^2 \ell \cdot J_h^{\overline{\pi}}(s).$$
  2. By the $\mathcal{G}$-inequality: $B_h(s) \le 80 e^2 H^2 S \ell \cdot J_h^{\overline{\pi}}(s)$.
  3. By the $\mathcal{B}$-inequality: $C_h(s) \le 2 e^2 H N_{\mathrm{thr}} \cdot J_h^{\overline{\pi}}(s)$.

  Substituting (1)–(3) and using $J_h^{\overline{\pi}}(s) \le J_h^*(s)$ gives
  $$V_h^*(s) - V_h^{\widehat{\pi}}(s) \le \left(\frac{64 e^4 H^2 \ell}{\rho} + 160 e^2 H^2 S \ell + 4 e^2 H N_{\mathrm{thr}}\right) J_h^{\overline{\pi}}(s) = M \cdot J_h^{\overline{\pi}}(s) \le M \cdot J_h^*(s). \quad \square$$

---

## 6. Proof of Theorem 1 (Explicit Constants and Numerical Closure)

*Proof of Theorem 1.* By Lemma 1 and Lemma 4, the event $\mathcal{E} = \mathcal{E}_1 \cap \mathcal{E}_2 \cap \mathcal{E}_3 \cap \mathcal{E}_4$ satisfies $\mathbb{P}_{\mathrm{tape}}(\mathcal{E}) \ge 1 - \delta$, and it suffices to prove that $V_1^*(x_1) - V_1^{\widehat{\pi}}(x_1) \le \varepsilon$ on $\mathcal{E}$.

Assume $\mathcal{E}$ holds. By Proposition 2 (at $h = 1, s = x_1$) and Proposition 1,
$$V_1^*(x_1) - V_1^{\widehat{\pi}}(x_1) \le M \cdot J_1^*(x_1) \le M \cdot \frac{2 e S A\big(1 + \log(K + 1)\big)}{K}.$$
Using the small-gap hypothesis $\rho \le \frac{1}{H S}$ and $H \ge 3$, we have $H^2 S \le \frac{H^2}{3 \rho}$ and $H N_{\mathrm{thr}} = 32 H^3 S \ell(1 + \log(K + 1)) \le \frac{32 H^2 \ell (1 + \log(K + 1))}{\rho}$, so
$$M \le \frac{H^2}{\rho}\left[\left(64 e^4 + \frac{160 e^2}{3}\right)\ell + 128 e^2 \ell\big(1 + \log(K + 1)\big)\right].$$
Using Taylor bounds $2.718 < e < 2.72$, we verify $2 e (64 e^4 + \frac{160 e^2}{3}) < 2(2.72)(64 \cdot 2.72^4 + \frac{160}{3}\cdot 2.72^2) < 22000$ and $256 e^3 < 256 \cdot 2.72^3 < 5200$. Writing $L_1 := 1 + \log(K + 1)$,
$$V_1^*(x_1) - V_1^{\widehat{\pi}}(x_1) \le \frac{H^2 S A}{\rho K}\Big(22000\,\ell L_1 + 5200\,\ell L_1^2\Big). \tag{$\dagger$}$$

Let $X := \frac{e S A H}{\rho \varepsilon \delta}$ so $\Lambda = \log X$.
1. **Lower bound $\Lambda > 11$:** Since $S \ge 5$, $A \ge 2$, $H \ge 3$, $\rho \le \frac{1}{15}$, $\varepsilon < \frac{1}{15}$, and $\delta \le \frac{1}{4}$,
   $$X > \frac{e \cdot 5 \cdot 2 \cdot 3}{(1/15)(1/15)(1/4)} = 27000\,e > e^{11}$$
   (because $e^{10} < 2.72^{10} < 27000$), giving $\Lambda > 11$.
2. **Upper bounds in terms of $X$:** With $C = 10^6$ and $M_0 := \frac{H^2 S A}{\rho \varepsilon}\Lambda^3 > 1$, we have $K < (C + 1) M_0$ and $K + 1 < (C + 2) M_0$. Since $e, S, A, H \ge 1$ and $\rho, \varepsilon, \delta \in (0, 1)$,
   $$\frac{H^2 S A}{\rho \varepsilon} \le X^2, \qquad \frac{S^3 A^2 H^4}{\rho \varepsilon \delta} \le X^4,$$
   hence $\frac{16 S^2 A H^2 K}{\delta} \le 16(C + 1) X^4 \Lambda^3$ and $K + 1 \le (C + 2) X^2 \Lambda^3$.
3. **Linear bounds in $\Lambda$:** Taking logarithms gives
   $$\ell \le 4 \Lambda + 3 \log \Lambda + \log\big(16(C + 1)\big), \qquad L_1 \le 2 \Lambda + 3 \log \Lambda + 1 + \log(C + 2).$$
   For all $t \ge 11$, $\log t = \log 11 + \log(t/11) \le \log 11 + \frac{t}{11} - 1 < \frac{t}{4}$ (since $11^4 = 14641 < 2.718^{11} < e^{11} \implies \log 11 < \frac{11}{4}$). Likewise $16(10^6 + 1) < 2.718^{17} < e^{17}$ gives $\log(16(C + 1)) < 17$ and $10^6 + 2 < 2.718^{14} < e^{14}$ gives $1 + \log(C + 2) < 15$. With $\Lambda > 11$,
   $$\ell < \left(4 + \frac{3}{4} + \frac{17}{11}\right)\Lambda = \frac{277}{44}\Lambda < 7 \Lambda, \qquad L_1 < \left(2 + \frac{3}{4} + \frac{15}{11}\right)\Lambda = \frac{181}{44}\Lambda < 5 \Lambda.$$

Substituting $\ell < 7 \Lambda$, $L_1 < 5 \Lambda$, $\Lambda > 11$, and $K \ge C \frac{H^2 S A}{\rho \varepsilon}\Lambda^3$ into $(\dagger)$ yields
$$V_1^*(x_1) - V_1^{\widehat{\pi}}(x_1) \le \frac{\varepsilon}{10^6 \Lambda^3}\Big(22000 \cdot 35 \Lambda^2 + 5200 \cdot 175 \Lambda^3\Big) \le \frac{\varepsilon}{10^6}\left(\frac{770000}{11} + 910000\right) = 0.98\,\varepsilon < \varepsilon.$$
Pulling back via Lemma 1 gives
$$\mathbb{P}_{\mathrm{env}}\!\left(V_1^*(x_1) - V_1^{\widehat{\pi}}(x_1) \le \varepsilon\right) = \mathbb{P}_{\mathrm{tape}}\!\left(\Phi^{-1}\big\{V_1^*(x_1) - V_1^{\widehat{\pi}}(x_1) \le \varepsilon\big\}\right) \ge \mathbb{P}_{\mathrm{tape}}(\mathcal{E}) \ge 1 - \delta. \quad \square$$
