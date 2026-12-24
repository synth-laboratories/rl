# What Does a Learner Lose When It Sees Only the Exact Episode Total?

**Abstract.** We resolve the open question posed by Jia, Rakhlin, and Xie (ICML 2025, Appendix C) and singled out in Remark 1 of Ren and Xie (arXiv:2606.18531v2, 2026) on the sharp horizon gap between step-labeled feedback and exact episode-total feedback in offline reinforcement learning with deterministic step rewards in $[0, 1]$, a realizable finite model class $\mathcal{M}$, and finite single-policy state-action coverage $C$. First, we **disprove** the universal linear-$H$ rate $\widetilde{O}\bigl(H\sqrt{\frac{C\log(|\mathcal{M}|/\delta)}{n}}\bigr)$: via an explicit two-model, known-transition construction—the **Two-Highway Parity-Switching Bridge** of horizon $H = 6 K^2 + 6 K + 12$—we show that a step-labeled learner achieves $0$ suboptimality from $n = 1$ trajectory with probability $1$, whereas every exact-total-reward learner suffers suboptimality at least $\frac{1}{6} H$ with probability strictly exceeding $\frac{1}{8}$ at $n = \Theta(\sqrt{H})$ (with $|\mathcal{M}| = 2$ and $C \le 5$), violating the linear-$H$ bound by $\Omega(H^{1/4})$ and refuting every uniform $\sqrt{1/n}$ horizon exponent $\alpha < 5/4$. Second, extending the construction to an $m$-copy parallel product with $|\mathcal{M}| = 2^m$ and pairing it with a **Pessimistic Exact-Reward-Consistent Transition-MLE** learner analyzed via an elementary **Dyadic Stopping Square-Function Inequality**, a **Finite Discrete Fourier Exact-Zero Transfer**, and variance-aware stopped telescoping, we establish the sharp two-regime minimax suboptimality up to a single logarithmic factor:
$$\widetilde{\Theta}\!\left(\min\!\left(H,\; H\sqrt{\frac{C\log(|\mathcal{M}|/\delta)}{n}} + \frac{H^{3/2} C\log(|\mathcal{M}|/\delta)}{n}\right)\right).$$
This reveals an exact phase transition at $n \asymp H C \log(|\mathcal{M}|/\delta)$: exact episode-total feedback recovers the linear-$H$ step-labeled rate in the large-sample regime $n \ge H C \log(4|\mathcal{M}|/\delta)$, decays at the fast $1/n$ rate $\widetilde{\Theta}\bigl(\min(H, H^{3/2} C\log(|\mathcal{M}|/\delta)/n)\bigr)$ under known transitions, and has sharp uniform $\sqrt{1/n}$ horizon exponent **$\alpha^* = \frac{5}{4}$**—strictly between the step-labeled benchmark ($\alpha = 1$) and the noisy-outcome minimax exponent ($\alpha = 2$). On finite discrete layered MDPs, every theorem and lemma is formally verified in Lean 4 (`Solution.lean`, standard axioms only).

---

## 1. Formal Setup and Main Results

Fix a horizon $H \in \mathbb{N}_{\ge 1}$. A **layered $H$-step MDP model** $M = (P^M, r^M)$ on pairwise-disjoint standard Borel (in particular, finite discrete) layer state spaces $\mathcal{S}_1, \dots, \mathcal{S}_H$ and action space $\mathcal{A}$ consists of:
- a fixed initial state $s_1 \in \mathcal{S}_1$ (so $\mathcal{S}_1 = \{s_1\}$ without loss of generality);
- Markov transition kernels $P^M = (P_1^M, \dots, P_{H-1}^M)$ with $P_h^M(\cdot \mid s, a) \in \Delta(\mathcal{S}_{h+1})$ for $(s, a) \in \mathcal{S}_h \times \mathcal{A}$;
- deterministic measurable step reward functions $r^M = (r_1^M, \dots, r_H^M)$ with $r_h^M : \mathcal{S}_h \times \mathcal{A} \to [0, 1]$.

For a trajectory $\tau = (s_1, a_1, s_2, a_2, \dots, s_H, a_H) \in \mathcal{T} := \prod_{h=1}^H (\mathcal{S}_h \times \mathcal{A})$, write its **exact episode total reward** under model $M$ as
$$R^M(\tau) := \sum_{h=1}^H r_h^M(s_h, a_h) \in [0, H].$$
A **Markov policy** $\pi = (\pi_1, \dots, \pi_H)$ specifies kernels $\pi_h(\cdot \mid s) \in \Delta(\mathcal{A})$ for $s \in \mathcal{S}_h$; denote the set of Markov policies by $\Pi_{\mathrm{Markov}}$ and the set of all (possibly history-dependent and randomized) policies by $\Pi_{\mathrm{all}}$. For any model $M$ and policy $\pi \in \Pi_{\mathrm{all}}$, let $\mathbb{P}_{M, \pi}$ be the induced trajectory distribution on $\mathcal{T}$ starting from $s_1$, let $\mathbb{E}_{M, \pi}$ be the corresponding expectation, and define
$$J_M(\pi) := \mathbb{E}_{M, \pi}\bigl[R^M(\tau)\bigr], \qquad V_h^{M, \pi}(s) := \mathbb{E}_{M, \pi}\!\left[\sum_{t=h}^H r_t^M(s_t, a_t) \,\middle|\, s_h = s\right], \qquad Q_h^{M, \pi}(s, a) := r_h^M(s, a) + \mathbb{E}_{s' \sim P_h^M(\cdot \mid s, a)}\bigl[V_{h+1}^{M, \pi}(s')\bigr]$$
(with $V_{H+1}^{M, \pi} \equiv 0$ and $Q_H^{M, \pi} = r_H^M$). Let $d_h^{M, \pi} \in \Delta(\mathcal{S}_h \times \mathcal{A})$ denote the stage-$h$ state-action occupancy measure under $(M, \pi)$, and $d_h^{M, \pi}(s) := d_h^{M, \pi}(\{s\} \times \mathcal{A})$ its state marginal.

A **realizable instance** consists of a known finite model class $\mathcal{M}$ containing the true model $M^* = (P^*, r^*)$, a fixed Markov behavior policy $\mu \in \Pi_{\mathrm{Markov}}$, and an optimal Markov policy $\pi^* \in \Pi_{\mathrm{Markov}}$ (meaning $J_{M^*}(\pi^*) = \sup_{\pi \in \Pi_{\mathrm{all}}} J_{M^*}(\pi)$) with finite single-policy state-action coverage ratio
$$C := \max_{h \in [H]} \left\| \frac{\mathrm{d}(d_h^{M^*, \pi^*})}{\mathrm{d}(d_h^{M^*, \mu})} \right\|_{L^\infty(d_h^{M^*, \mu})} < \infty$$
(where $d_h^{M^*, \pi^*} \ll d_h^{M^*, \mu}$; on discrete spaces this is $\max_{h \in [H]} \sup_{s, a} \frac{d_h^{M^*, \pi^*}(s, a)}{d_h^{M^*, \mu}(s, a)}$ with $0/0 = 0$). Note that $C \ge 1$ automatically because $\sum_{s,a} d_h^{M^*, \pi^*}(s, a) = \sum_{s,a} d_h^{M^*, \mu}(s, a) = 1$.

The learner receives a dataset $\mathcal{D}_n = \bigl\{(\tau^{(i)}, R^{(i)})\bigr\}_{i=1}^n$ where $\tau^{(1)}, \dots, \tau^{(n)} \stackrel{\text{i.i.d.}}{\sim} \mathbb{P}_{M^*, \mu}$ and $R^{(i)} := R^*(\tau^{(i)}) := R^{M^*}(\tau^{(i)})$ is observed noiselessly. A **learner** $\mathsf{Alg}$ maps $(\mathcal{M}, \mathcal{D}_n)$ (possibly using internal randomness) to a policy $\widehat{\pi} \in \Pi_{\mathrm{all}}$. Our upper bound (Theorem 3) returns $\widehat{\pi} \in \Pi_{\mathrm{Markov}}$ using only $(\mathcal{M}, \mathcal{D}_n, \delta)$; our lower bounds (Theorems 1 and 2) hold against arbitrary randomized history-dependent learners $\widehat{\pi} \in \Pi_{\mathrm{all}}$, even if $\mathsf{Alg}$ is additionally given $\mu$, $P^*$, and $C$.

Throughout, $\log$ denotes the natural logarithm, $\log_2$ denotes base-2 logarithm, and $D_H^2(P \| Q) := 1 - \int \sqrt{\mathrm{d}P \, \mathrm{d}Q} = \frac{1}{2} \int (\sqrt{\mathrm{d}P} - \sqrt{\mathrm{d}Q})^2 \in [0, 1]$ denotes the squared Hellinger distance.

---

## 2. Disproof: The Two-Highway Parity-Switching Bridge

We construct an explicit two-model family with **known transitions** (both models share the exact same kernel $P^*$) and deterministic step rewards in $[0, 1]$ that refutes the universal $\widetilde{O}\bigl(H \sqrt{\frac{C \log(|\mathcal{M}|/\delta)}{n}}\bigr)$ bound.

### 2.1 Explicit Construction $\mathcal{I}(K, \lambda, C_{\mathrm{scale}})$

Fix an integer $K \ge 4$, a real scaling parameter $\lambda \ge 1$, and a coverage scaling parameter $C_{\mathrm{scale}} \ge 1$. Define:
$$H_{\mathrm{act}} := 2 K^2, \qquad H_{\mathrm{buf}} := 2 K + 4, \qquad T := H_{\mathrm{act}} + H_{\mathrm{buf}} = 2 K^2 + 2 K + 4 \;\; (\text{even}), \qquad H := 3 T = 6 K^2 + 6 K + 12.$$
Set
$$r := \frac{1}{2 K^2 \lambda}, \qquad r_{\mathrm{top}} := \frac{r}{1 - K r}, \qquad r_{\mathrm{bot}} := \frac{r}{1 - K r + r}, \qquad \gamma := \frac{1}{100 H \lambda}.$$
Since $K \ge 4$ and $\lambda \ge 1$, these parameters satisfy:
$$K r = \frac{1}{2 K \lambda} \le \frac{1}{8}, \qquad r \le \frac{1}{32}, \qquad r < r_{\mathrm{bot}} < r_{\mathrm{top}} \le \frac{8}{7} r \le \frac{1}{28}, \qquad 2 r_{\mathrm{top}} \le \frac{1}{14} < 1, \qquad T \gamma = \frac{1}{300 \lambda} \le \frac{1}{300}.$$

**State and action spaces.** Let the base state set be
$$\mathcal{S}_{\mathrm{base}} := \bigl\{\mathsf{init}, \; \mathsf{top}, \; \mathsf{bot}, \; 1, 2, \dots, K - 1, \; K_a, \; K_b, \; \mathsf{stuck}, \; \mathsf{dummy}\bigr\} \qquad (|\mathcal{S}_{\mathrm{base}}| = K + 6).$$
Form the layered state spaces $\mathcal{S}_1 := \{(1, \mathsf{init})\}$ and $\mathcal{S}_h := \{h\} \times \mathcal{S}_{\mathrm{base}}$ for $h = 2, \dots, H$ (for brevity we write state $s$ at stage $h$ in place of $(h, s)$). Let the action space be $\mathcal{A} := \{0, 1, 2\}$ (when $C_{\mathrm{scale}} = 1$, action $2$ receives zero probability from $\mu$ and may be omitted so $|\mathcal{A}| = 2$).

**Shared transition kernel $P^*$.** The $H = 3 T$ stages are partitioned into Stage $1$ (branching), **Phase 0** ($h \in \{2, \dots, T\}$), **Phase 1** ($h \in \{T + 1, \dots, 2 T\}$, split into the **active window** $h \in \{T + 1, \dots, T + H_{\mathrm{act}}\}$, the **buffer window** $h \in \{T + H_{\mathrm{act}} + 1, \dots, 2 T - 1\}$, and the **Phase 1 exit** $h = 2 T$), and **Phase 2** ($h \in \{2 T + 1, \dots, 3 T\}$):

1. **Stage $h = 1$ (initial split):** From $\mathsf{init}$:
   $$P_1^*(\mathsf{top} \mid \mathsf{init}, 0) = 1, \qquad P_1^*(\mathsf{bot} \mid \mathsf{init}, 1) = 1, \qquad P_1^*(\mathsf{dummy} \mid \mathsf{init}, 2) = 1.$$
2. **Phase 0 ($h = 2, \dots, T - 1$):** Deterministic persistence: $P_h^*(s \mid s, a) = 1$ for all $s \in \mathcal{S}_{\mathrm{base}}, a \in \mathcal{A}$.
3. **Phase 0 $\to$ Phase 1 boundary ($h = T$, independent of action $a \in \mathcal{A}$):**
   - From $\mathsf{top}$: stay at $\mathsf{top}$ w.p. $1 - K r$; transition to walk state $k \in \{1, \dots, K - 1\}$ w.p. $r$ each; transition to $K_a$ w.p. $r / 2$; transition to $K_b$ w.p. $r / 2$.
   - From $\mathsf{bot}$: stay at $\mathsf{bot}$ w.p. $1 - K r$; transition to walk state $k \in \{1, \dots, K - 1\}$ w.p. $r$ each; transition to $K_a$ w.p. $r / 2$; transition to $K_b$ w.p. $r / 2$.
   - From all other $s \notin \{\mathsf{top}, \mathsf{bot}\}$: persist at $s$ w.p. $1$.
   *(Total outgoing mass is $(1 - K r) + (K - 1) r + \frac{r}{2} + \frac{r}{2} = 1$.)*
4. **Phase 1 interior ($h = T + 1, \dots, 2 T - 1$):** For $s \in \{\mathsf{init}, \mathsf{stuck}, \mathsf{dummy}\}$, persist deterministically at $s$ for all $a$. For $s \in \{K_a, K_b\}$, transitions are deterministic and action-independent:
   $$K_a \longrightarrow K_b, \qquad K_b \longrightarrow K - 1.$$
   For walk states $k \in \{1, \dots, K - 1\}$, action $0$ (and action $2$) steps **left** deterministically and action $1$ steps **right** deterministically:
   $$\text{left}(h, k) := \begin{cases} k - 1 & \text{if } k \ge 2, \\ \mathsf{top} & \text{if } k = 1 \text{ and } h + 1 \text{ is odd (i.e., } h \text{ even)}, \\ \mathsf{bot} & \text{if } k = 1 \text{ and } h + 1 \text{ is even (i.e., } h \text{ odd)}, \end{cases}
   \qquad
   \text{right}(h, k) := \begin{cases} k + 1 & \text{if } k \le K - 2, \\ K_a & \text{if } k = K - 1. \end{cases}$$
   For highway states $\mathsf{top}, \mathsf{bot}$:
   - **Active window ($T + 1 \le h \le T + H_{\mathrm{act}}$):**
     - If $h$ is **odd**: from $\mathsf{top}$, action $0$ (and $2$) stays at $\mathsf{top}$ w.p. $1$, while action $1$ transitions to walk state $1$ w.p. $2 r_{\mathrm{top}}$ and stays at $\mathsf{top}$ w.p. $1 - 2 r_{\mathrm{top}}$. From $\mathsf{bot}$, all actions stay at $\mathsf{bot}$ w.p. $1$.
     - If $h$ is **even**: from $\mathsf{bot}$, action $0$ (and $2$) stays at $\mathsf{bot}$ w.p. $1$, while action $1$ transitions to walk state $1$ w.p. $2 r_{\mathrm{bot}}$ and stays at $\mathsf{bot}$ w.p. $1 - 2 r_{\mathrm{bot}}$. From $\mathsf{top}$, all actions stay at $\mathsf{top}$ w.p. $1$.
   - **Buffer window ($T + H_{\mathrm{act}} + 1 \le h \le 2 T - 1$):** Transitions from $\mathsf{top}, \mathsf{bot}$ are action-independent:
     - If $h$ is **odd**: $\mathsf{top}$ transitions to walk state $1$ w.p. $r_{\mathrm{top}}$ and stays at $\mathsf{top}$ w.p. $1 - r_{\mathrm{top}}$; $\mathsf{bot}$ stays at $\mathsf{bot}$ w.p. $1$.
     - If $h$ is **even**: $\mathsf{bot}$ transitions to walk state $1$ w.p. $r_{\mathrm{bot}}$ and stays at $\mathsf{bot}$ w.p. $1 - r_{\mathrm{bot}}$; $\mathsf{top}$ stays at $\mathsf{top}$ w.p. $1$.
5. **Phase 1 exit ($h = 2 T$, action-independent):** $\mathsf{init} \to \mathsf{init}$, $\mathsf{top} \to \mathsf{top}$, $\mathsf{bot} \to \mathsf{bot}$, $\mathsf{dummy} \to \mathsf{dummy}$, and every walk state $s \in \{1, \dots, K - 1, K_a, K_b, \mathsf{stuck}\}$ transitions deterministically to $\mathsf{stuck}$.
6. **Phase 2 ($h = 2 T + 1, \dots, 3 T - 1$):** Deterministic persistence $P_h^*(s \mid s, a) = 1$ for all $s, a$.

**Two deterministic reward models $r^{(1)}, r^{(2)}$ in $[0, 1]$.** Both reward functions are independent of action $a \in \mathcal{A}$:
- **Stage $h = 1$ and Stage $h = 3 T$:** $r_1^{(1)} \equiv r_1^{(2)} \equiv 0$, $r_{3T}^{(1)} \equiv r_{3T}^{(2)} \equiv 0$.
- **Phase 0 ($h = 2, \dots, T$; exactly $T - 1$ stages):**
  $$r_h^{(1)}(\mathsf{top}) = 1, \quad r_h^{(1)}(\mathsf{bot}) = 0; \qquad r_h^{(2)}(\mathsf{top}) = 0, \quad r_h^{(2)}(\mathsf{bot}) = 1$$
  (and $0$ on all other states).
- **Phase 1 ($h = T + 1, \dots, 2 T$; $T$ stages):** Identical in both models:
  $$r_h^{(1)}(s) = r_h^{(2)}(s) = \begin{cases} \gamma & \text{if } s \in \{\mathsf{top}, \mathsf{bot}\}, \\ 0 & \text{otherwise.} \end{cases}$$
- **Phase 2 ($h = 2 T + 1, \dots, 3 T - 1$; exactly $T - 1$ stages):**
  $$r_h^{(1)}(\mathsf{bot}) = 1, \quad r_h^{(1)}(\mathsf{top}) = 0; \qquad r_h^{(2)}(\mathsf{top}) = 1, \quad r_h^{(2)}(\mathsf{bot}) = 0$$
  (and $0$ on $\mathsf{stuck}, \mathsf{dummy}$, and all other states).

Let $\mathcal{M} := \{M_1, M_2\}$ with $M_1 := (P^*, r^{(1)})$ and $M_2 := (P^*, r^{(2)})$.

**Fixed Markov behavior policy $\mu$.**
- At stage $h = 1$: $\mu_1(0 \mid \mathsf{init}) = \frac{1}{2 C_{\mathrm{scale}}}$, $\mu_1(1 \mid \mathsf{init}) = \frac{1}{2 C_{\mathrm{scale}}}$, $\mu_1(2 \mid \mathsf{init}) = 1 - \frac{1}{C_{\mathrm{scale}}}$.
- At every stage $h \in \{2, \dots, H\}$ and every state $s \in \mathcal{S}_h$: $\mu_h(0 \mid s) = \mu_h(1 \mid s) = \frac{1}{2}$, $\mu_h(2 \mid s) = 0$.

Under $\mu$, at odd active stages $\mathsf{top}$ takes action $0$ w.p. $1/2$ and action $1$ w.p. $1/2$, inducing the exact effective injection probability $\frac{1}{2} \cdot 2 r_{\mathrm{top}} = r_{\mathrm{top}}$ into walk state $1$—matching the buffer window. Symmetrically, $\mathsf{bot}$ has effective injection rate $r_{\mathrm{bot}}$ at every even Phase 1 stage.

---

### 2.2 Exact Analysis of $\mathcal{I}(K, \lambda, C_{\mathrm{scale}})$

**Lemma 2.1 (Exact 2-Periodic Stationary Occupancy of $\mu$).**
*For every $h \in \{T + 1, \dots, 2 T\}$, the stage-$h$ state occupancy $d_h^\mu := d_h^{P^*, \mu}$ satisfies:*
$$d_h^\mu(k) = \frac{r}{C_{\mathrm{scale}}} \quad (k = 1, \dots, K - 1), \qquad d_h^\mu(K_a) = d_h^\mu(K_b) = \frac{r}{2 C_{\mathrm{scale}}}, \qquad d_h^\mu(\mathsf{dummy}) = 1 - \frac{1}{C_{\mathrm{scale}}},$$
*and for the highways:*
$$\begin{aligned}
\text{if } h \text{ is odd:}\quad & d_h^\mu(\mathsf{top}) = \frac{1 - K r}{2 C_{\mathrm{scale}}}, & d_h^\mu(\mathsf{bot}) = \frac{1 - K r}{2 C_{\mathrm{scale}}}; \\
\text{if } h \text{ is even:}\quad & d_h^\mu(\mathsf{top}) = \frac{1 - K r - r}{2 C_{\mathrm{scale}}}, & d_h^\mu(\mathsf{bot}) = \frac{1 - K r + r}{2 C_{\mathrm{scale}}}.
\end{aligned}$$

*Proof.* We proceed by induction on $h \in \{T + 1, \dots, 2 T\}$. Write $\alpha := 1 / C_{\mathrm{scale}}$.

*Base case ($h = T + 1$, which is odd since $T$ is even):* At stage $T$, $d_T^\mu(\mathsf{top}) = d_T^\mu(\mathsf{bot}) = \alpha / 2$ and $d_T^\mu(\mathsf{dummy}) = 1 - \alpha$. Applying the stage-$T$ boundary kernel gives $d_{T+1}^\mu(\mathsf{top}) = d_{T+1}^\mu(\mathsf{bot}) = \frac{\alpha(1 - K r)}{2}$, $d_{T+1}^\mu(k) = \frac{\alpha}{2} r + \frac{\alpha}{2} r = \alpha r$ for each $k \in \{1, \dots, K - 1\}$, and $d_{T+1}^\mu(K_a) = d_{T+1}^\mu(K_b) = \frac{\alpha r}{2}$.

*Inductive step ($h \to h + 1$, $T + 1 \le h \le 2 T - 1$):* Under $\mu$, every walk state $k \in \{1, \dots, K - 1\}$ steps left w.p. $1/2$ and right w.p. $1/2$, sending mass $\frac{1}{2} \alpha r$ in each direction.
- For $h$ **odd**: $\mathsf{top}$ injects mass $r_{\mathrm{top}} \cdot \frac{\alpha(1 - K r)}{2} = \frac{\alpha r}{2}$ into walk state $1$, while $\mathsf{bot}$ injects $0$. Walk state $1$ exits left (since $h + 1$ is even) to $\mathsf{bot}$ with mass $\frac{\alpha r}{2}$. Thus:
  - $d_{h+1}^\mu(\mathsf{top}) = \frac{\alpha(1 - K r)}{2} - \frac{\alpha r}{2} = \frac{\alpha(1 - K r - r)}{2}$,
  - $d_{h+1}^\mu(\mathsf{bot}) = \frac{\alpha(1 - K r)}{2} + \frac{\alpha r}{2} = \frac{\alpha(1 - K r + r)}{2}$,
  - $d_{h+1}^\mu(1) = \frac{\alpha r}{2} (\text{from } \mathsf{top}) + \frac{\alpha r}{2} (\text{from } 2) = \alpha r$,
  - $d_{h+1}^\mu(k) = \frac{\alpha r}{2} (\text{from } k - 1) + \frac{\alpha r}{2} (\text{from } k + 1) = \alpha r$ for $2 \le k \le K - 2$,
  - $d_{h+1}^\mu(K - 1) = \frac{\alpha r}{2} (\text{from } K - 2) + \frac{\alpha r}{2} (\text{from } K_b) = \alpha r$,
  - $d_{h+1}^\mu(K_a) = \frac{\alpha r}{2} (\text{from } K - 1)$ and $d_{h+1}^\mu(K_b) = \frac{\alpha r}{2} (\text{from } K_a)$.
- For $h$ **even**: $\mathsf{bot}$ injects mass $r_{\mathrm{bot}} \cdot \frac{\alpha(1 - K r + r)}{2} = \frac{\alpha r}{2}$ into walk state $1$, while $\mathsf{top}$ injects $0$. Walk state $1$ exits left (since $h + 1$ is odd) to $\mathsf{top}$ with mass $\frac{\alpha r}{2}$. Hence $d_{h+1}^\mu(\mathsf{top}) = \frac{\alpha(1 - K r - r)}{2} + \frac{\alpha r}{2} = \frac{\alpha(1 - K r)}{2}$, $d_{h+1}^\mu(\mathsf{bot}) = \frac{\alpha(1 - K r + r)}{2} - \frac{\alpha r}{2} = \frac{\alpha(1 - K r)}{2}$, and every walk state occupancy is preserved identically. $\square$

---

**Lemma 2.2 (Exact Disagreement Probability Under $\mu$).**
*Let $\varepsilon := \mathbb{P}_{P^*, \mu}\bigl(R^{(1)}(\tau) \ne R^{(2)}(\tau)\bigr)$. Then*
$$\varepsilon \le \frac{1}{C_{\mathrm{scale}}} \left(2 K + \frac{T}{2 K}\right) r \le \frac{2}{K \lambda C_{\mathrm{scale}}}.$$

*Proof.* Observe the **parity-preservation invariant**: on the walk $\{1, \dots, K - 1\}$, any transition $(h, k) \to (h + 1, k \pm 1)$ changes $h + k$ by $0$ or $2$, preserving $(h + k) \bmod 2$.
- Leaving $\mathsf{top}$ at an **odd** stage $h$ enters $(h + 1, 1)$ with parity $(h + 1) + 1 \equiv 1 \pmod 2$ (**odd**). If the trajectory exits left from walk state $1$ at some stage $h'$ without visiting $K_a$, then $h' + 1$ is still odd, so $\text{left}(h', 1) = \mathsf{top}$—it returns to $\mathsf{top}$.
- Symmetrically, leaving $\mathsf{bot}$ at an **even** stage $h$ enters $(h + 1, 1)$ with even parity; exiting left from walk state $1$ without visiting $K_a$ returns to $\mathsf{bot}$.

Now compare $R^{(1)}(\tau)$ and $R^{(2)}(\tau)$:
- If $s_2 = \mathsf{dummy}$, then $s_h = \mathsf{dummy}$ for all $h \ge 2$ and $R^{(1)}(\tau) = R^{(2)}(\tau) = 0$.
- Because $r_h^{(1)} = r_h^{(2)}$ on all Phase 1 stages $h \in \{T + 1, \dots, 2 T\}$, whenever $s_2 = s_{2 T + 1} \in \{\mathsf{top}, \mathsf{bot}\}$, Phase 0 plus Phase 2 earns $(T - 1) + 0 = T - 1$ in one model and $0 + (T - 1) = T - 1$ in the other, giving $R^{(1)}(\tau) = R^{(2)}(\tau)$.

Hence $\{R^{(1)}(\tau) \ne R^{(2)}(\tau)\} \subseteq A_1 \cup A_2 \cup A_3$, where:
- $A_1 := \{s_{T+1} \notin \{\mathsf{top}, \mathsf{bot}, \mathsf{dummy}\}\}$, with $\mathbb{P}_\mu(A_1) = \frac{K r}{C_{\mathrm{scale}}}$ by Lemma 2.1;
- $A_2 := \{s_{2 T} \notin \{\mathsf{top}, \mathsf{bot}, \mathsf{dummy}\}\}$, with $\mathbb{P}_\mu(A_2) = \frac{K r}{C_{\mathrm{scale}}}$ by Lemma 2.1;
- $A_3 := \bigcup_{h = T + 1}^{2 T - 1} E_h$, where $E_h$ is the event that $s_h \in \{\mathsf{top}, \mathsf{bot}\}$, $s_{h+1} = 1$, and starting from $(h + 1, 1)$ the walk hits $K_a$ before exiting to $\{\mathsf{top}, \mathsf{bot}\}$ or reaching stage $2 T$.

For each $h \in \{T + 1, \dots, 2 T - 1\}$, Lemma 2.1 gives $\mathbb{P}_\mu(s_h \in \{\mathsf{top}, \mathsf{bot}\}, \, s_{h+1} = 1) = \frac{r}{2 C_{\mathrm{scale}}}$. Conditional on entering $(h + 1, 1)$, let $X_t \in \{0, 1, \dots, K\}$ track the walk coordinate at stage $h + 1 + t$ (identifying exit to $\{\mathsf{top}, \mathsf{bot}\}$ with $0$ and $K_a$ with $K$), stopped at $\sigma := \min\{t \ge 0 : X_t \in \{0, K\}\} \wedge (2 T - h - 1)$. Under $\mu$, $(X_{t \wedge \sigma})_{t \ge 0}$ is a nonnegative martingale starting at $X_0 = 1$, so optional stopping gives
$$1 = \mathbb{E}_\mu[X_\sigma] \ge K \cdot \mathbb{P}_\mu(X_\sigma = K) \implies \mathbb{P}_\mu(E_h \mid s_h \in \{\mathsf{top}, \mathsf{bot}\}, \, s_{h+1} = 1) \le \frac{1}{K}.$$
Therefore $\mathbb{P}_\mu(A_3) \le \sum_{h = T + 1}^{2 T - 1} \frac{r}{2 C_{\mathrm{scale}}} \cdot \frac{1}{K} < \frac{T r}{2 K C_{\mathrm{scale}}}$. Summing all three bounds and substituting $T = 2 K^2 + 2 K + 4$ and $r = \frac{1}{2 K^2 \lambda}$ yields (for all $K \ge 4$):
$$\varepsilon \le \frac{1}{C_{\mathrm{scale}}} \left(2 K + \frac{T}{2 K}\right) r = \frac{3 K + 1 + 2/K}{2 K^2 \lambda C_{\mathrm{scale}}} \le \frac{4 K}{2 K^2 \lambda C_{\mathrm{scale}}} = \frac{2}{K \lambda C_{\mathrm{scale}}}. \qquad \square$$

---

**Lemma 2.3 (Exact Optimal Policies $\pi_1^*, \pi_2^*$ and Optimal Values).**
*In $M_1$, the following Markov policy $\pi_1^*$ is globally optimal ($J_{M_1}(\pi_1^*) = \sup_{\pi \in \Pi_{\mathrm{all}}} J_{M_1}(\pi)$):*
- *Stage $h = 1$:* $\pi_1^*(0 \mid \mathsf{init}) = 1$ (enter $\mathsf{top}$).
- *Phase 1 active window ($T + 1 \le h \le T + H_{\mathrm{act}}$):* at odd $h$, $\pi_1^*(1 \mid \mathsf{top}) = 1$; at even $h$, $\pi_1^*(0 \mid \mathsf{bot}) = 1$.
- *Phase 1 walk states ($T + 1 \le h \le 2 T - 1$, $k \in \{1, \dots, K - 1\}$):*
  - *If $h + k$ is even and $h + k \le 2 T$:* $\pi_1^*(0 \mid k) = 1$ (march left to $\mathsf{bot}$).
  - *If $h + k$ is odd and $h + (2 K - k + 1) \le 2 T$:* $\pi_1^*(1 \mid k) = 1$ (march right to $K_a \to K_b \to K - 1$, flipping parity to even, then left to $\mathsf{bot}$).
  - *If $h + k$ is odd, $h + (2 K - k + 1) > 2 T$, and $h + k \le 2 T$:* $\pi_1^*(0 \mid k) = 1$ (march left to $\mathsf{top}$ to collect $\gamma$).
  - *Otherwise ($h + k > 2 T$):* $\pi_1^*(0 \mid k) = \pi_1^*(1 \mid k) = \frac{1}{2}$.
- *All other stages and states:* $\pi_1^*(0 \mid s) = \pi_1^*(1 \mid s) = \frac{1}{2}$.

*Symmetrically, the optimal Markov policy $\pi_2^*$ for $M_2$ starts with $\pi_2^*(1 \mid \mathsf{init}) = 1$, plays action $1$ at even active stages on $\mathsf{bot}$ and action $0$ at odd active stages on $\mathsf{top}$, and on walk states $k \in \{1, \dots, K - 1\}$ plays:*
- *if $h + k$ is odd and $h + k \le 2 T - 1$: $\pi_2^*(0 \mid k) = 1$ (march left to $\mathsf{top}$);*
- *if $h + k$ is even and $h + (2 K - k + 1) \le 2 T - 1$: $\pi_2^*(1 \mid k) = 1$ (march right via $K_a \to K_b \to K - 1$ to flip parity to odd, then left to $\mathsf{top}$);*
- *if $h + k$ is even, $h + (2 K - k + 1) > 2 T - 1$, and $h + k \le 2 T$: $\pi_2^*(0 \mid k) = 1$ (march left to $\mathsf{bot}$ to collect $\gamma$);*
- *otherwise ($h + k > 2 T$): $\pi_2^*(0 \mid k) = \pi_2^*(1 \mid k) = \frac{1}{2}$, and $\frac{1}{2}$ on all other tied states.*

*Both satisfy:*
$$\min\bigl(J_{M_1}(\pi_1^*), \; J_{M_2}(\pi_2^*)\bigr) \ge (T - 1)\!\left(1 + (1 - r_{\mathrm{top}})\frac{1 - e^{-1}}{\lambda}\right).$$

*Proof.* We verify Bellman optimality $V_h^*(s) = \max_{a \in \mathcal{A}} Q_h^*(s, a)$ by backward induction from $h = 3 T$ to $h = 1$.

**Part A: Model $M_1$.**
- **Phase 2 ($h = 2 T + 1, \dots, 3 T$):** Deterministic persistence with action-independent rewards gives $V_{2 T + 1}^*(\mathsf{bot}) = T - 1$ and $V_{2 T + 1}^*(s) = 0$ for all $s \ne \mathsf{bot}$.
- **Phase 1 exit ($h = 2 T$):** $V_{2 T}^*(\mathsf{bot}) = (T - 1) + \gamma$, $V_{2 T}^*(\mathsf{top}) = \gamma$, and $V_{2 T}^*(s) = 0$ for all other states $s \in \{1, \dots, K - 1, K_a, K_b, \mathsf{init}, \mathsf{stuck}, \mathsf{dummy}\}$.
- **Phase 1 ($h = T + 1, \dots, 2 T - 1$):** First establish a uniform upper bound on $V_t^*(\mathsf{top})$ for every $t \in [T + 1, 2 T]$: starting from $(t, \mathsf{top})$, there are at most $\frac{T}{2} = K^2 + K + 2$ odd stages in $\{t, \dots, 2 T - 1\}$, and at each odd stage the probability of leaving $\mathsf{top}$ under any policy is at most $2 r_{\mathrm{top}}$. Hence the probability of remaining at $\mathsf{top}$ through stage $2 T$ (earning $0$ in Phase 2) is at least
  $$(1 - 2 r_{\mathrm{top}})^{K^2 + K + 2} \ge \exp\!\left(-2.2 r_{\mathrm{top}} (K^2 + K + 2)\right) \ge e^{-11/5} > 0.11$$
  (using $1 - x \ge e^{-1.1 x}$ on $[0, 1/14]$, $r_{\mathrm{top}} \le \frac{8}{7} r = \frac{4}{7 K^2 \lambda}$, and $\frac{K^2 + K + 2}{K^2} \le \frac{11}{8}$ for $K \ge 4$). Consequently, for every $t \in [T + 1, 2 T]$,
  $$V_t^*(\mathsf{top}) \le 0.89 (T - 1) + T \gamma = (T - 1) - 0.11(T - 1) + T \gamma.$$
  Since $T \ge 44$ and $T \gamma = \frac{1}{300 \lambda} \le \frac{1}{300}$, we have $0.11(T - 1) - T \gamma > 4.7 > T \gamma$.

  Now verify simultaneously by backward induction from $h = 2 T$ down to $T + 1$ that: (i) $V_h^*(\mathsf{bot}) = (T - 1) + G_h$ with $G_h$ strictly decreasing on $h \in \{T + 1, \dots, 2 T\}$; (ii) on the late buffer tail $t \in \{2 T - 2 K + 1, \dots, 2 T\}$ (where any departure from $\mathsf{top}$ occurs at an odd stage $t' \ge 2 T - 2 K + 1$, so the shortest path to $\mathsf{bot}$ arrives at stage $t' + 2 K + 1 \ge 2 T + 2 > 2 T$, making $\mathsf{bot}$ unreachable and Phase 2 reward identically $0$), $V_t^*(\mathsf{top})$ is strictly positive and strictly decreasing; and (iii) $\pi_1^*$ is Bellman-optimal at every state:
  1. **Base ($h = 2 T$):** $G_{2 T} = \gamma$, $V_{2 T}^*(\mathsf{top}) = \gamma > 0$, and $V_{2 T}^*(s) = 0$ on all other states.
  2. **Walk state $k$ with $h + k$ even ($h \le 2 T - 1$):**
     - If $h + k \le 2 T$: marching straight left reaches $\mathsf{bot}$ at the earliest possible stage $h + k \le 2 T$, earning $V_{h+k}^*(\mathsf{bot}) = (T - 1) + G_{h+k}$. For stepping right:
       - if $k \le K - 2$, it arrives at $(h + 1, k + 1)$ (even parity), from which reaching $\mathsf{bot}$ arrives at stage $t \ge h + k + 2$ with value at most $V_{h+k+2}^*(\mathsf{bot}) < V_{h+k}^*(\mathsf{bot})$, reaching $\mathsf{top}$ via $K_a$ earns at most $V_t^*(\mathsf{top}) < (T - 1) - 4.7 < V_{h+k}^*(\mathsf{bot})$, and ending in $\mathsf{stuck}$ earns $0$;
       - if $k = K - 1$, it traverses $K_a \to K_b \to K - 1$ to $(h + 3, K - 1)$ with odd parity (or ends in $\mathsf{stuck}$ with value $0$ if $h + 3 > 2 T$), from which exiting to $\mathsf{top}$ earns at most $V_t^*(\mathsf{top}) < (T - 1) - 4.7 < V_{h+k}^*(\mathsf{bot})$ while reaching $\mathsf{bot}$ requires a second reflection through $K_a$ (arriving at stage $\ge h + K + 5 > h + k + 2$, earning at most $V_{h+k+2}^*(\mathsf{bot}) < V_{h+k}^*(\mathsf{bot})$ or $0$).
       Hence $a = 0$ is strictly optimal and $V_h^*(k) = (T - 1) + G_{h+k}$.
     - If $h + k > 2 T$: neither highway is reachable by stage $2 T$, so every action yields $0$.
  3. **State $\mathsf{bot}$ ($h \le 2 T - 1$):**
     - If $h$ is odd: deterministic stay gives $G_h = \gamma + G_{h+1} > G_{h+1}$.
     - If $h$ is even in the active window: action $0$ earns $(T - 1) + 2\gamma + G_{h+2}$, while action $1$ enters $(h + 1, 1)$ w.p. $2 r_{\mathrm{bot}}$ with $V_{h+1}^*(1) = (T - 1) + G_{h+2}$ (strictly smaller by $\gamma$). Thus $a = 0$ is strictly optimal and $G_h = \gamma + G_{h+1} > G_{h+1}$.
     - If $h$ is even in the buffer window ($h \le 2 T - 2$): forced injection moves to $(h + 1, 1)$ (which steps left to $(h + 2, \mathsf{bot})$ with value $(T - 1) + G_{h+2}$) w.p. $r_{\mathrm{bot}}$, and stays at $(h + 1, \mathsf{bot})$ (value $(T - 1) + \gamma + G_{h+2}$) w.p. $1 - r_{\mathrm{bot}}$. Thus $G_h = (1 - r_{\mathrm{bot}})\gamma + G_{h+1} > G_{h+1}$.
  4. **Walk state $k$ with $h + k$ odd ($h \le 2 T - 1$):**
     - If $h + (2 K - k + 1) \le 2 T$: marching straight right through $K_a \to K_b \to K - 1$ and straight left to $\mathsf{bot}$ takes the minimum $2 K - k + 1$ steps, achieving $V_{h + 2 K - k + 1}^*(\mathsf{bot}) \ge T - 1$. Stepping left either reaches $\mathsf{bot}$ at a strictly later stage $t \ge h + 2 K - k + 3$, exits to $\mathsf{top}$ obtaining at most $V_t^*(\mathsf{top}) < (T - 1) - 4.7$, or ends in $\mathsf{stuck}$ with value $0$. Hence $a = 1$ is strictly optimal.
     - If $h + (2 K - k + 1) > 2 T$ and $h + k \le 2 T$: since $h + 2 K - k + 1$ is even, $h + 2 K - k + 1 \ge 2 T + 2$, so $h + k \ge 2 T - 2 K + 3 > 2 T - 2 K + 1$. Thus $\mathsf{bot}$ is unreachable by stage $2 T$ (Phase 2 reward is $0$ under every policy). Marching straight left reaches $(h + k, \mathsf{top})$ in the minimum $k$ steps and earns $V_{h+k}^*(\mathsf{top}) > 0$. By contrast, stepping right: (a) if $k \le K - 2$, moves to $(h + 1, k + 1)$ (odd parity, unreachable from $\mathsf{bot}$), reaching $\mathsf{top}$ no earlier than stage $h + k + 2$ with value at most $V_{h+k+2}^*(\mathsf{top}) < V_{h+k}^*(\mathsf{top})$ (or $0$); (b) if $k = K - 1$, moves through $K_a \to K_b \to K - 1$ to $(h + 3, K - 1)$ with $(h + 3) + (K - 1) = h + K + 2 > 2 T$, ending in $\mathsf{stuck}$ with value $0 < V_{h+k}^*(\mathsf{top})$. Hence $a = 0$ is strictly optimal and $V_h^*(k) = V_{h+k}^*(\mathsf{top})$.
     - If $h + k > 2 T$: neither highway is reachable by stage $2 T$, so actions tie at $0$.
  5. **State $\mathsf{top}$ in the late buffer tail ($h \in \{2 T - 2 K + 1, \dots, 2 T - 1\}$):**
     - At $h = 2 T - 1$ (odd): forced injection to $(2 T, 1)$ (value $0$) w.p. $r_{\mathrm{top}}$ and stay at $(2 T, \mathsf{top})$ (value $\gamma$) w.p. $1 - r_{\mathrm{top}}$ yields $V_{2 T - 1}^*(\mathsf{top}) = (2 - r_{\mathrm{top}})\gamma > \gamma = V_{2 T}^*(\mathsf{top}) > 0$.
     - At even $h \le 2 T - 2$: deterministic stay yields $V_h^*(\mathsf{top}) = \gamma + V_{h+1}^*(\mathsf{top}) > V_{h+1}^*(\mathsf{top})$.
     - At odd $h \le 2 T - 3$: forced injection to $(h + 1, 1)$ (which satisfies $(h + 1) + 2 K \ge 2 T + 2 > 2 T$ and $(h + 1) + 1 \le 2 T - 1$, so $V_{h+1}^*(1) = V_{h+2}^*(\mathsf{top})$ by item 4) w.p. $r_{\mathrm{top}}$ and stay at $(h + 1, \mathsf{top})$ (value $\gamma + V_{h+2}^*(\mathsf{top})$) w.p. $1 - r_{\mathrm{top}}$ gives
       $$V_h^*(\mathsf{top}) = \gamma + (1 - r_{\mathrm{top}})(\gamma + V_{h+2}^*(\mathsf{top})) + r_{\mathrm{top}} V_{h+2}^*(\mathsf{top}) = (1 - r_{\mathrm{top}})\gamma + V_{h+1}^*(\mathsf{top}) > V_{h+1}^*(\mathsf{top}).$$
  6. **State $\mathsf{top}$ in active window (odd $h \le T + H_{\mathrm{act}} - 1 = 2 T - 2 K - 5$):** Entering $(h + 1, 1)$ satisfies $(h + 1) + 2 K \le 2 T - 4 \le 2 T$, so $V_{h+1}^*(1) \ge T - 1 > V_{h+1}^*(\mathsf{top})$. Thus action $1$ strictly dominates action $0$.

- **Stage $h = 1$:** Action $0$ ($\mathsf{top}$) earns $(T - 1) + V_{T+1}^*(\mathsf{top}) \ge (T - 1)(1 + p_{\mathrm{cross}})$, whereas action $1$ ($\mathsf{bot}$) earns $V_{T+1}^*(\mathsf{bot}) \le (T - 1) + T \gamma$ and action $2$ earns $0$. As shown in Part C, $(T - 1) p_{\mathrm{cross}} \ge (T - 1)\frac{1 - e^{-1}}{\lambda} > \frac{27}{\lambda} > \frac{1}{300\lambda} = T \gamma$, so $a = 0$ is strictly optimal.

**Part B: Model $M_2$ (exact $h = 2 T - 1$ boundary check).**
In $M_2$, the target highway is $\mathsf{top}$ ($V_{2 T}^{M_2, *}(\mathsf{top}) = (T - 1) + \gamma$). Because $2 T$ is even, walk state $1$ can only exit left to $\mathsf{top}$ at odd arrival stages $t \le 2 T - 1$. At the final odd buffer stage $h = 2 T - 1$, forced injection sends $\mathsf{top}$ to $(2 T, 1) \to \mathsf{stuck}$ w.p. $r_{\mathrm{top}}$, yielding
$$V_{2 T - 1}^{M_2, *}(\mathsf{top}) = (1 - r_{\mathrm{top}})(T - 1) + (2 - r_{\mathrm{top}})\gamma.$$
By the identical backward induction on $h \in \{T + 1, \dots, 2 T - 1\}$, every earlier forced buffer injection from $\mathsf{top}$ (odd $h \le 2 T - 3$) enters $(h + 1, 1)$ and steps left back to $(h + 2, \mathsf{top})$ before $2 T - 1$, giving $V_h^{M_2, *}(\mathsf{top}) = (1 - r_{\mathrm{top}})(T - 1) + G_h^{(2)}$ with $G_h^{(2)}$ strictly decreasing (step drops in $\{\gamma, (1 - r_{\mathrm{top}})\gamma\}$). Meanwhile, staying on $\mathsf{bot}$ from stage $t$ until $2 T$ has probability at least $(1 - 2 r_{\mathrm{bot}})^{T/2} > (1 - 2 r_{\mathrm{top}})^{T/2} > 0.11$, so $V_t^{M_2, *}(\mathsf{bot}) \le 0.89(T - 1) + T \gamma$. Since $r_{\mathrm{top}} \le \frac{1}{28}$,
$$V_h^{M_2, *}(\mathsf{top}) - V_t^{M_2, *}(\mathsf{bot}) \ge \left(\frac{27}{28} - 0.89\right)(T - 1) - T \gamma > 0.074 \cdot 43 - \frac{1}{300} > 3.1 > 0.$$
On the late buffer tail $t \in \{2 T - 2 K, \dots, 2 T\}$ (where $\mathsf{top}$ is unreachable by $2 T - 1$), $V_t^{M_2, *}(\mathsf{bot})$ satisfies $V_{2 T}^{M_2, *}(\mathsf{bot}) = \gamma > 0$ and step drops in $\{\gamma, (1 - r_{\mathrm{bot}})\gamma\}$, hence is strictly positive and strictly decreasing (covering all even-parity late buffer walk states with $h + (2 K - k + 1) > 2 T - 1$ and $h + k \le 2 T$, which satisfy $h + k \ge 2 T - 2 K + 2$). Every active even stage $h \le T + H_{\mathrm{act}} = 2 T - 2 K - 4$ satisfies $(h + 1) + 2 K \le 2 T - 3 \le 2 T - 1$, and at stage $1$, $(T - 1)(1 - r_{\mathrm{top}})\frac{1 - e^{-1}}{\lambda} > \frac{26}{\lambda} > T \gamma$. Thus $\pi_2^*$ is strictly Bellman-optimal throughout.

**Part C: Lower bound on optimal values.**
Under $\pi_1^*$ starting from $(2, \mathsf{top})$, every trajectory seeded onto the walk at stage $T \to T + 1$ (total prob $K r$) and every trajectory entering walk state $1$ at any of the $K^2$ active odd stages reaches $\mathsf{bot}$ by stage $2 T$ with probability $1$. Symmetrically, under $\pi_2^*$ starting from $(2, \mathsf{bot})$, every stage-$T$ seeded walk trajectory and every trajectory entering walk state $1$ at any of the $K^2$ active even stages reaches $\mathsf{top}$ by stage $2 T - 3 \le 2 T - 1$ with probability $1$, and then survives the final odd buffer stage $2 T - 1$ to $(2 T, \mathsf{top})$ with probability $1 - r_{\mathrm{top}}$. Since $r_{\mathrm{top}} > r_{\mathrm{bot}} > r = \frac{1}{2 K^2 \lambda}$ and $1 - x \le e^{-x}$:
$$p_{\mathrm{cross}} := 1 - (1 - K r)(1 - 2 r)^{K^2} \ge 1 - (1 - 2 r)^{K^2} \ge 1 - e^{-2 r K^2} = 1 - e^{-1/\lambda} \ge \frac{1 - e^{-1}}{\lambda}$$
(by concavity of $u \mapsto 1 - e^{-u}$ on $[0, 1]$). Hence $J_{M_1}(\pi_1^*) \ge (T - 1)(1 + p_{\mathrm{cross}})$ and $J_{M_2}(\pi_2^*) \ge (T - 1)(1 + (1 - r_{\mathrm{top}}) p_{\mathrm{cross}})$. $\square$

---

**Lemma 2.4 (Exact State-Action Coverage Bound).**
*For every $K \ge 4$, $\lambda \ge 1$, and $C_{\mathrm{scale}} \ge 1$, the optimal Markov policies $\pi_1^*$ (of $M_1$) and $\pi_2^*$ (of $M_2$) satisfy*
$$C(\pi_1^*) := \max_{h \in [H]} \max_{s, a} \frac{d_h^{P^*, \pi_1^*}(s, a)}{d_h^{P^*, \mu}(s, a)} \le \frac{32}{7} C_{\mathrm{scale}} < 5 C_{\mathrm{scale}}, \qquad C(\pi_2^*) \le \frac{32}{7} C_{\mathrm{scale}} < 5 C_{\mathrm{scale}}.$$

*Proof.* We give the proof for $\pi_1^*$; the proof for $\pi_2^*$ is symmetric upon exchanging $(\mathsf{top}, r_{\mathrm{top}}, \text{odd})$ with $(\mathsf{bot}, r_{\mathrm{bot}}, \text{even})$. Write $d_h := d_h^{P^*, \pi_1^*}$.

- **Stage $h = 1$:** $d_1(\mathsf{init}, 0) = 1$, $d_1^\mu(\mathsf{init}, 0) = \frac{1}{2 C_{\mathrm{scale}}}$, ratio $= 2 C_{\mathrm{scale}}$.
- **Phase 0 ($h = 2, \dots, T$):** $d_h(\mathsf{top}) = 1$, $d_h^\mu(\mathsf{top}) = \frac{1}{2 C_{\mathrm{scale}}}$, and $\pi_1^*(a \mid \mathsf{top}) = \frac{1}{2} = \mu_h(a \mid \mathsf{top})$ for $a \in \{0, 1\}$, ratio $= 2 C_{\mathrm{scale}}$.
- **Phase 1 walk states ($h = T + 1, \dots, 2 T$):** We prove by induction on $h$ that for every walk state $s \in \{1, \dots, K - 1, K_a, K_b\}$,
  $$d_h(s) \le 2 r_{\mathrm{top}} \le \frac{16}{7} r. \tag{$\star$}$$
  *Base case ($h = T + 1$):* From $(T, \mathsf{top})$ (mass $1$), $d_{T+1}(k) = r < 2 r_{\mathrm{top}}$ for $k = 1, \dots, K - 1$, and $d_{T+1}(K_a) = d_{T+1}(K_b) = \frac{r}{2} < 2 r_{\mathrm{top}}$.
  *Inductive step ($h \to h + 1$, $T + 1 \le h \le 2 T - 1$):* At every odd-parity walk state $(h, k)$, the switch threshold from `right` to `left` is $h \le t_{\mathrm{crit}}(k) := 2 T - 2 K + k - 1$. Because $t_{\mathrm{crit}}(k) - k = 2 T - 2 K - 1$ is constant in $k$, along any rightward trajectory ($h \to h + 1, k \to k + 1$), $h - k$ is invariant:
  - mass entering walk state $1$ with odd parity and $h \le 2 T - 2 K$ marches straight right to $K_a$ without ever switching left;
  - mass entering walk state $1$ with odd parity and $h > 2 T - 2 K$ immediately steps left back to $\mathsf{top}$ and never reaches $k \ge 2$;
  - all stage-$(T + 1)$ seeded walk mass exits to $\mathsf{bot}$ by stage $T + 2 K + 1 < 2 T - 2 K$;
  - every reflected even-parity wave left $\mathsf{top}$ at $h_{\mathrm{start}} \le 2 T - 2 K$, so upon returning to $K - 1$ it satisfies $h + k = h_{\mathrm{start}} + 2 K \le 2 T$, and stepping left preserves $h + k$.

  Thus at every interior Phase 1 stage $h \in \{T + 1, \dots, 2 T - 1\}$, no walk state $(h, k)$ with $k \ge 2$, $h + k$ odd, and $h > t_{\mathrm{crit}}(k)$, and no unreachable state with $h + k > 2 T$, carries positive mass under $\pi_1^*$ (at $h = 2 T$, only $(2 T, 1)$ receives forced buffer mass $r_{\mathrm{top}} d_{2 T - 1}(\mathsf{top}) \le r_{\mathrm{top}} < 2 r_{\mathrm{top}}$). Checking each walk state at $h + 1$:
  1. **$K_a$ and $K_b$:** $d_{h+1}(K_a) \le d_h(K - 1) \le 2 r_{\mathrm{top}}$ and $d_{h+1}(K_b) = d_h(K_a) \le 2 r_{\mathrm{top}}$.
  2. **$k \in \{2, \dots, K - 2\}$:** If $(h + 1) + k$ is odd, $(h, k + 1)$ carries zero mass if it steps left, so only $(h, k - 1)$ enters $(h + 1, k)$ ($d_{h+1}(k) \le d_h(k - 1) \le 2 r_{\mathrm{top}}$). If $(h + 1) + k$ is even, all even-parity states step left, so only $(h, k + 1)$ enters ($d_{h+1}(k) \le d_h(k + 1) \le 2 r_{\mathrm{top}}$).
  3. **$k = K - 1$:** For $h = T + 1$ and $h = T + 2$, direct evaluation from seeded mass gives $d_{h+1}(K - 1) \le \frac{3}{2} r < 2 r_{\mathrm{top}}$. For $h \ge T + 3$, $(h, K - 2)$ steps right only if $h + K$ is odd, while $(h, K_b)$ carries positive mass only if $(h - 2, K - 1)$ stepped right, requiring $h + K$ even—mutually exclusive! Hence at most one predecessor contributes, giving $d_{h+1}(K - 1) \le 2 r_{\mathrm{top}}$.
  4. **$k = 1$:** If $h$ is odd, only $\mathsf{top}$ injects into $(h + 1, 1)$, injecting at most $2 r_{\mathrm{top}} d_h(\mathsf{top}) \le 2 r_{\mathrm{top}}$. If $h$ is even in the active window, $\mathsf{bot}$ stays, so only $(h, 2)$ steps left ($d_{h+1}(1) \le d_h(2) \le 2 r_{\mathrm{top}}$). If $h$ is even in the buffer window, $\mathsf{bot}$ injects $r_{\mathrm{bot}} d_h(\mathsf{bot})$ while $(h, 2)$ carries the returning wave from $(h_0, \mathsf{top})$ with $h_0 := h - (2 K - 1)$ (mass $\le 2 r_{\mathrm{top}} d_{h_0}(\mathsf{top})$). Because leaving $\mathsf{top}$ at $h_0$ requires at least $2 K + 1$ steps to reach $\mathsf{bot}$ (arriving at stage $\ge h + 2 > h$), the events $\{s_{h_0} = \mathsf{top}\}$ and $\{s_h = \mathsf{bot}\}$ are disjoint, so $d_{h_0}(\mathsf{top}) + d_h(\mathsf{bot}) \le 1$, giving
     $$d_{h+1}(1) \le 2 r_{\mathrm{top}}\, d_{h_0}(\mathsf{top}) + r_{\mathrm{bot}}\, d_h(\mathsf{bot}) \le 2 r_{\mathrm{top}}\bigl(d_{h_0}(\mathsf{top}) + d_h(\mathsf{bot})\bigr) \le 2 r_{\mathrm{top}}.$$
  This proves $(\star)$. Dividing by Lemma 2.1 gives, for every walk state $k \in \{1, \dots, K - 1\}$ and $a \in \{0, 1\}$, $\frac{d_h(k, a)}{d_h^\mu(k, a)} \le \frac{2 r_{\mathrm{top}}}{r / (2 C_{\mathrm{scale}})} = \frac{4 C_{\mathrm{scale}}}{1 - K r} \le \frac{32}{7} C_{\mathrm{scale}}$, and the same bound at $K_a, K_b$ (where $\pi_1^* = \mu = \frac{1}{2}$).
- **Phase 1 highways ($h = T + 1, \dots, 2 T$):**
  - $\mathsf{top}$ (odd $h$): $d_h(\mathsf{top}) \le 1 - K r$ and $d_h^\mu(\mathsf{top}, a) = \frac{1 - K r}{4 C_{\mathrm{scale}}} \implies$ ratio $\le 4 C_{\mathrm{scale}}$.
  - $\mathsf{top}$ (even $h$): $\pi_1^* = \frac{1}{2}$, so ratio $\le \frac{2(1 - K r)}{1 - K r - r} C_{\mathrm{scale}} \le \frac{56}{27} C_{\mathrm{scale}} < 3 C_{\mathrm{scale}}$.
  - $\mathsf{bot}$ (even $h$): $d_h(\mathsf{bot}) \le 1$ and $d_h^\mu(\mathsf{bot}, a) = \frac{1 - K r + r}{4 C_{\mathrm{scale}}} > \frac{1 - K r}{4 C_{\mathrm{scale}}} \implies$ ratio $\le \frac{32}{7} C_{\mathrm{scale}}$.
  - $\mathsf{bot}$ (odd $h$): $\pi_1^* = \frac{1}{2} \implies$ ratio $\le \frac{16}{7} C_{\mathrm{scale}}$.
- **Phase 2 ($h = 2 T + 1, \dots, 3 T$):** All actions in $\{0, 1\}$ tie ($\pi_1^* = \mu = \frac{1}{2}$). For $s \in \{\mathsf{top}, \mathsf{bot}\}$, ratio $\le \frac{2 C_{\mathrm{scale}}}{1 - K r - r} \le \frac{64}{27} C_{\mathrm{scale}} < 3 C_{\mathrm{scale}}$; for $s = \mathsf{stuck}$, $d_h(\mathsf{stuck}) = \sum_{s \in \text{walk}} d_{2 T}(s) \le (K + 1) \cdot \frac{16}{7} r \le \frac{20}{7} K r$ while $d_h^\mu(\mathsf{stuck}) = \frac{K r}{C_{\mathrm{scale}}}$, giving ratio $\le \frac{20}{7} C_{\mathrm{scale}}$; for $s = \mathsf{dummy}$, $d_h(\mathsf{dummy}) = 0$.

For $\pi_2^*$, the exact same walk induction (with switch threshold $t_{\mathrm{crit}}^{(2)}(k) = 2 T - 2 K + k - 2$, $t_{\mathrm{crit}}^{(2)}(k) - k$ constant, and $(2 T - 1, 2)$ carrying zero mass so $d_{2 T}^{\pi_2^*}(1) = r_{\mathrm{top}} d_{2 T - 1}^{\pi_2^*}(\mathsf{top}) < 2 r_{\mathrm{top}}$) yields $d_h^{\pi_2^*}(s) \le 2 r_{\mathrm{top}}$ and highway ratios at most $\frac{32}{7} C_{\mathrm{scale}}$. Hence $C(\pi_1^*), C(\pi_2^*) \le \frac{32}{7} C_{\mathrm{scale}} < 5 C_{\mathrm{scale}}$. $\square$

---

**Lemma 2.5 (Pointwise Sum Identity and Minimax Separation).**
*For every trajectory $\tau \in \mathcal{T}$,*
$$R^{(1)}(\tau) + R^{(2)}(\tau) \le 2(T - 1) + 2 T \gamma.$$
*Consequently, for every policy $\widehat{\pi} \in \Pi_{\mathrm{all}}$,*
$$\bigl(J_{M_1}(\pi_1^*) - J_{M_1}(\widehat{\pi})\bigr) + \bigl(J_{M_2}(\pi_2^*) - J_{M_2}(\widehat{\pi})\bigr) \ge 2 \Delta, \qquad \Delta := (T - 1)(1 - r_{\mathrm{top}})\frac{1 - e^{-1}}{\lambda} - T \gamma \ge \frac{H}{6 \lambda}.$$

*Proof.* Summing $r_h^{(1)}(s) + r_h^{(2)}(s) \le 1$ over Phase 0 ($T - 1$ stages) and Phase 2 ($T - 1$ stages), $r_h^{(1)}(s) + r_h^{(2)}(s) \le 2\gamma$ over Phase 1 ($T$ stages), and $0$ at $h \in \{1, 3 T\}$ gives $R^{(1)}(\tau) + R^{(2)}(\tau) \le 2(T - 1) + 2 T \gamma$ pointwise. Taking $\mathbb{E}_{P^*, \widehat{\pi}}[\cdot]$ and subtracting from Lemma 2.3 gives separation $2\Delta$. Since $K \ge 4$ implies $T \ge 44$, $H = 3 T \ge 132$, $T - 1 \ge \frac{43}{44}\frac{H}{3}$, $1 - r_{\mathrm{top}} \ge \frac{27}{28}$, $1 - e^{-1} > 0.632$, and $T \gamma = \frac{1}{300\lambda} \le \frac{H}{39600\lambda}$,
$$\Delta \ge \left(\frac{43}{44} \cdot \frac{27}{28} \cdot \frac{0.632}{3} - \frac{1}{39600}\right)\frac{H}{\lambda} > 0.198 \frac{H}{\lambda} > \frac{H}{6\lambda}. \qquad \square$$

---

### 2.3 Proof of Theorem 1 (Disproof of FRL-139)

**Theorem 1 (Disproof of the Linear-$H$ Bound for Exact-Total-Reward Offline RL).**
*For every integer $K \ge 4$ (horizon $H = 6 K^2 + 6 K + 12$), every $C_0 \ge 5$, every $\delta \in (0, 1/4)$, and every $n \ge 1$, there is a realizable known-transition instance $(\mathcal{M} = \{M_1, M_2\}, \mu)$ with $|\mathcal{M}| = 2$, deterministic step rewards in $[0, 1]$, and optimal Markov policies $\pi_1^*, \pi_2^*$ having coverage $C(\pi_1^*), C(\pi_2^*) \le C_0$, such that for **every** learner $\mathsf{Alg}$:*
$$\max_{M \in \{M_1, M_2\}} \mathbb{P}_{M, \mu}^{\otimes n}\!\left( J_M(\pi_M^*) - J_M(\widehat{\pi}) \ge \frac{1}{6} \min\!\left(H, \; \frac{H^{3/2} C_0 \log(1 / (4 \delta))}{60 \, n}\right) \right) > \delta.$$
*In particular, taking $C_0 = 5$, $\delta = \frac{1}{8}$, and $n = \lfloor \frac{\ln 2}{4} K \rfloor = \Theta(\sqrt{H})$ (for $K \ge 6$):*
- *Every exact-total-reward learner fails with probability strictly greater than $\frac{1}{8}$ to achieve suboptimality smaller than $\frac{1}{6} H$, refuting every bound of the form $A H^\alpha \sqrt{\frac{C\log(|\mathcal{M}|/\delta)}{n}} \log^\beta(2 + H C n / \delta)$ for every $\alpha < 5/4$, $A > 0$, and $\beta \ge 0$ (and in particular refuting $\alpha = 1$ by $\Omega(H^{1/4})$).*
- *On the exact same instance, a **step-labeled** learner achieves **$0$ suboptimality from $n = 1$ trajectory** with probability $1$.*

*Proof.* Set $C_{\mathrm{scale}} := C_0 / 5 \ge 1$ and $\lambda := \max\bigl(1, \frac{4 n}{K C_{\mathrm{scale}} \log(1 / (4 \delta))}\bigr) \ge 1$, and instantiate $\mathcal{I}(K, \lambda, C_{\mathrm{scale}})$. By Lemma 2.4, $C(\pi_1^*), C(\pi_2^*) \le 5 C_{\mathrm{scale}} = C_0$.

Let $E_{\mathrm{eq}} := \bigl\{\forall i \in [n], \; R^{(1)}(\tau^{(i)}) = R^{(2)}(\tau^{(i)})\bigr\}$. Because $M_1$ and $M_2$ share $P^*$, for every trajectory sequence $\tau^{(1:n)} \in E_{\mathrm{eq}}$ the observed dataset $\mathcal{D}_n$ is identical under $M_1$ and $M_2$. Set $\Delta := \frac{H}{6\lambda}$. By Lemma 2.5, for every policy $\pi \in \Pi_{\mathrm{all}}$, at least one of $J_{M_1}(\pi_1^*) - J_{M_1}(\pi) \ge \Delta$ or $J_{M_2}(\pi_2^*) - J_{M_2}(\pi) \ge \Delta$ holds. Taking expectation over $\tau^{(1:n)} \sim \mathbb{P}_{P^*, \mu}^{\otimes n}$ and any internal randomness of $\mathsf{Alg}$:
$$\mathbb{P}_{M_1, \mu}^{\otimes n}\bigl(J_{M_1}(\pi_1^*) - J_{M_1}(\widehat{\pi}) \ge \Delta\bigr) + \mathbb{P}_{M_2, \mu}^{\otimes n}\bigl(J_{M_2}(\pi_2^*) - J_{M_2}(\widehat{\pi}) \ge \Delta\bigr) \ge \mathbb{P}_{P^*, \mu}^{\otimes n}(E_{\mathrm{eq}}) = (1 - \varepsilon)^n.$$
By Lemma 2.2, $\varepsilon \le \frac{2}{K \lambda C_{\mathrm{scale}}} \le \frac{1}{2}$. Using $1 - x \ge e^{-2 x}$ on $[0, 1/2]$ and $2 n \varepsilon \le \frac{4 n}{K \lambda C_{\mathrm{scale}}} \le \log(1 / (4 \delta))$:
$$\frac{1}{2}(1 - \varepsilon)^n \ge \frac{1}{2} e^{-2 n \varepsilon} \ge \frac{1}{2} e^{-\log(1/(4\delta))} = 2\delta > \delta.$$
Hence at least one $M \in \{M_1, M_2\}$ has failure probability strictly greater than $\delta$ at error $\Delta = \frac{H}{6\lambda}$. Since $H = 6 K^2 + 6 K + 12 \le 8.25 K^2$ for $K \ge 4$, we have $K > \frac{1}{3}\sqrt{H}$ and $C_{\mathrm{scale}} = C_0 / 5$, so
$$\frac{H}{\lambda} = \min\!\left(H, \; \frac{H K C_{\mathrm{scale}} \log(1 / (4\delta))}{4 n}\right) \ge \min\!\left(H, \; \frac{H^{3/2} C_0 \log(1 / (4\delta))}{60 \, n}\right).$$
For $C_0 = 5$ ($C_{\mathrm{scale}} = 1$), $\delta = \frac{1}{8}$, and $n = \lfloor \frac{\ln 2}{4} K \rfloor \ge 1$ ($K \ge 6$), we get $\lambda = 1$, $\Delta = \frac{H}{6}$, and $H^\alpha \sqrt{\frac{5 \log 16}{n}} \log^\beta(2 + 40 H n) = O(H^{\alpha - 1/4} \log^\beta H) = o(H)$ for every $\alpha < 5/4$. Meanwhile, under $C_{\mathrm{scale}} = 1$, $s_2 \in \{\mathsf{top}, \mathsf{bot}\}$ w.p. $1$, and inspecting $(s_2, r_2)$ on a single step-labeled trajectory identifies $M^*$ w.p. $1$ (since $r_2^{(1)}(\mathsf{top}) = 1 \ne 0 = r_2^{(2)}(\mathsf{top})$ and $r_2^{(1)}(\mathsf{bot}) = 0 \ne 1 = r_2^{(2)}(\mathsf{bot})$), yielding $0$ error from $n = 1$ trajectory. $\square$

---

## 3. Full Minimax Lower Bound Including $|\mathcal{M}|$ Scaling

**Theorem 2 (Sharp Minimax Lower Bound for Exact-Total-Reward Offline RL).**
*For $c_0 = 10^{-6}$, every integer $K \ge 4$ (horizon $H = 6 K^2 + 6 K + 13$), every $C_0 \ge 5$, every integer $m \ge 1$ ($|\mathcal{M}| = 2^m$), every $\delta \in (0, 1/8]$, and every $n \ge 1$, there exists a realizable known-transition model class $\mathcal{M}$ of cardinality $2^m$ and behavior policy $\mu$ (with every $M \in \mathcal{M}$ admitting an optimal Markov policy $\pi_M^*$ of coverage $C(\pi_M^*) \le C_0$) such that for every learner $\mathsf{Alg}$:*
$$\max_{M \in \mathcal{M}} \mathbb{P}_{M, \mu}^{\otimes n}\!\left( J_M(\pi_M^*) - J_M(\widehat{\pi}) \ge c_0 \min\!\left(H, \; \frac{H^{3/2} C_0 \log(|\mathcal{M}|/\delta)}{n}\right) \right) > \delta.$$

*Proof.* Write $\log(|\mathcal{M}|/\delta) = m \log 2 + \log(1/\delta)$.
- **Case 1 ($m \log 2 \le 300 \log(1/\delta)$):** For $\delta \in (0, 1/8]$, $\log(1/(4\delta)) \ge \frac{1}{3}\log(1/\delta)$, so $\log(|\mathcal{M}|/\delta) \le 301 \log(1/\delta) \le 903 \log(1/(4\delta))$. Prepend one dummy zero-reward stage transitioning deterministically to $\mathsf{init}$ before the horizon-$(H - 1)$ bridge of Theorem 1 to obtain $\{M_1, M_2\}$ on horizon $H$. When $m \ge 2$, adjoin $2^m - 2$ pairwise distinct models $M_j = (P^*, r^{(j)})$ ($j = 3, \dots, 2^m$) with constant reward $\frac{j}{2^{m+1}} \in (0, 1/2)$ at $h = 1$ and $0$ for $h \ge 2$ (each has optimal policy $\pi_{M_j}^* := \mu$ with $C = 1 \le C_0$). Since $(H - 1)/H \ge 132/133$, Theorem 1 yields error at least $\frac{1}{6}\cdot\frac{132}{133}\min\bigl(H, \frac{132}{133}\cdot\frac{H^{3/2} C_0 \log(|\mathcal{M}|/\delta)}{60 \cdot 903\, n}\bigr) > 10^{-6}\min\bigl(H, \frac{H^{3/2} C_0 \log(|\mathcal{M}|/\delta)}{n}\bigr)$ with probability $> \delta$.
- **Case 2 ($m \log 2 > 300 \log(1/\delta)$):** Form a layered MDP of horizon $H = 3 T + 1$: at stage $h = 1$, every action transitions uniformly at random to $(2, j, \mathsf{init})$ for $j \in \{1, \dots, m\}$ (reward $0$); inside each copy $j \in [m]$ (stages $2, \dots, 3 T + 1$), run an independent copy of $\mathcal{I}(K, \lambda, C_{\mathrm{scale}})$ with $C_{\mathrm{scale}} = C_0 / 5$ and $\lambda := \max\bigl(1, \frac{16 n}{m K C_{\mathrm{scale}}}\bigr)$. For each $\sigma \in \{1, 2\}^m$, define $M_\sigma = (P^*, r^\sigma)$ using $r^{(\sigma_j)}$ in copy $j$, and set $\mathcal{M} := \{M_\sigma : \sigma \in \{1, 2\}^m\}$ ($|\mathcal{M}| = 2^m$). Applying $\mu$ in each copy gives optimal policy $\pi_\sigma^*$ applying $\pi_{\sigma_j}^*$ in copy $j$ with exact coverage $C(\pi_\sigma^*) \le 5 C_{\mathrm{scale}} = C_0$.

  Draw $\sigma \sim \mathrm{Unif}(\{1, 2\}^m)$ independently of $\tau^{(1:n)} \stackrel{\text{i.i.d.}}{\sim} \mathbb{P}_{P^*, \mu}$ and internal randomness $\xi$. Let $J_i \in [m]$ be the copy visited by trajectory $i$ and $I_i := \mathbf{1}\{R_{J_i}^{(1)}(\tau^{(i)}) \ne R_{J_i}^{(2)}(\tau^{(i)})\}$. By Lemma 2.2, $I_1, \dots, I_n \stackrel{\text{i.i.d.}}{\sim} \mathrm{Ber}(\varepsilon)$ with $\varepsilon \le \frac{2}{K \lambda C_{\mathrm{scale}}}$. Thus $D := \sum_{i=1}^n I_i$ has $\mathbb{E}[D] = n \varepsilon \le \frac{m}{8} =: \mu_0$. Applying Markov's inequality to $e^{t D}$ at $t = \log 4$ (with $e^3 / 256 < e^{-2}$) gives $\mathbb{P}(D > m / 2) \le (e^3 / 256)^{m / 8} \le e^{-m / 4}$.

  Let $U \subseteq [m]$ be the set of copies with no distinguishing trajectory ($|U| \ge m - D$). Because $U$ depends only on $\tau^{(1:n)}$ and $\mathcal{D}_n$ depends only on $(\tau^{(1:n)}, \{\sigma_j : j \notin U\})$, conditional on $(\mathcal{D}_n, \xi)$ the bits $\{\sigma_j : j \in U\}$ remain i.i.d. $\mathrm{Unif}(\{1, 2\})$. Write $\ell_j(b) := J_{M_b}^{\text{copy } j}(\pi_b^*) - J_{M_b}^{\text{copy } j}(\widehat{\pi}) \ge 0$ and $\widetilde{\ell}_j(b) := \min(2\Delta, \ell_j(b)) \in [0, 2\Delta]$ with $\Delta := \frac{H - 1}{6\lambda}$. By Lemma 2.5, $\widetilde{\ell}_j(1) + \widetilde{\ell}_j(2) \ge 2\Delta$, so for each $j \in U$, $\mathbb{E}_{\sigma_j}[\widetilde{\ell}_j(\sigma_j) \mid \mathcal{D}_n, \xi] \ge \Delta$. On $\{D \le m / 2\}$ ($|U| \ge m / 2$), set $Z := \frac{1}{m}\sum_{j \in U} \widetilde{\ell}_j(\sigma_j) \le J_{M_\sigma}(\pi_\sigma^*) - J_{M_\sigma}(\widehat{\pi})$. Then $\mathbb{E}_\sigma[Z \mid \mathcal{D}_n, \xi] \ge \Delta / 2$, and Hoeffding's inequality over the $|U| \le m$ conditionally independent summands in $[0, 2\Delta / m]$ yields
  $$\mathbb{P}_\sigma\!\left(Z < \frac{\Delta}{4} \,\middle|\, \mathcal{D}_n, \xi\right) \le \exp\!\left(-\frac{2(\Delta / 4)^2}{|U|(2\Delta / m)^2}\right) \le e^{-m / 32}.$$
  Since $m > \frac{300}{\log 2}\log 8 > 898$, $e^{-m/4} + e^{-m/32} < 10^{-10} < \frac{1}{2}$, so there exists $\sigma^* \in \{1, 2\}^m$ whose failure probability exceeds $\frac{1}{2} > \delta$ at error
  $$\frac{\Delta}{4} = \frac{H - 1}{24\lambda} \ge \frac{132}{133 \cdot 24}\min\!\left(H, \; \frac{H m K C_{\mathrm{scale}}}{16 n}\right) > 10^{-6}\min\!\left(H, \; \frac{H^{3/2} C_0 \log(|\mathcal{M}|/\delta)}{n}\right),$$
  using $\log(|\mathcal{M}|/\delta) < (1 + 1/300) m \log 2 < m$ and $K > \frac{1}{3}\sqrt{H - 1}$. $\square$

**Remark 3.1 (Correlated Whole Trajectories vs. Per-Layer Samples Under Unknown Transitions).**
*Modifying $\mathcal{I}(K, 1, 1)$ by giving both models identical known rewards ($r_h(\mathsf{top}) = 1$ in Phase 0, $r_h(\mathsf{bot}) = 1$ and $r_h(\mathsf{top}) = 1/2$ in Phase 2) and letting $P^{(1)}, P^{(2)}$ differ only at $K_a$ (where $P^{(1)}$ reflects $K_a \to K_b \to K - 1$ while $P^{(2)}$ absorbs into a zero-reward trap) yields a 2-model unknown-transition, known-reward instance with $C \le 5$ where $\mathbb{P}_\mu(\text{visit } K_a) = \Theta(H^{-1/2})$ even though $\sum_h d_h^\mu(K_a) = \Theta(1)$ (due to $\Theta(\sqrt{H})$ local-time revisits per visiting trajectory), while $\mathbb{P}_{\pi_1^*}(\text{visit } K_a) = \Theta(1)$. Hence even step-labeled learners restricted to $n$ correlated whole trajectories—as opposed to $n$ independent per-layer tuples $(s_h, a_h, r_h, s_{h+1}) \sim d_h^\mu$, where Eq. (21) of Jia–Rakhlin–Xie (2025) attains $\widetilde{O}(H\sqrt{C\log(|\mathcal{M}|/\delta)/n})$—cannot bypass the $H^{3/2} C\log(|\mathcal{M}|/\delta)/n$ burn-in when transitions are unknown. Keeping $P^*$ **known** in Theorems 1 and 2 eliminates this confound completely and isolates the pure reward-feedback separation.*

---

## 4. Matching Sharp Upper Bound

### 4.1 Algorithm: Pessimistic Exact-Reward-Consistent Transition-MLE

Given $\mathcal{M}$, dataset $\mathcal{D}_n = \{(\tau^{(i)}, R^{(i)})\}_{i=1}^n$, and $\delta \in (0, 1)$:
1. **Dominating transition density:** For each $h \in [H - 1]$ and $(s, a) \in \mathcal{S}_h \times \mathcal{A}$, set $\bar{P}_h(\cdot \mid s, a) := \frac{1}{|\mathcal{M}|}\sum_{M \in \mathcal{M}} P_h^M(\cdot \mid s, a)$ and $p_h^M(\cdot \mid s, a) := \frac{\mathrm{d}P_h^M(\cdot \mid s, a)}{\mathrm{d}\bar{P}_h(\cdot \mid s, a)}$ (on finite discrete spaces, likelihood ratios simplify directly to transition probability products $\prod_{i=1}^n \prod_{h=1}^{H-1} P_h^M(s_{h+1}^{(i)} \mid s_h^{(i)}, a_h^{(i)})$).
2. **Exact reward filtering:** $\mathcal{M}_{\mathrm{rew}} := \{M \in \mathcal{M} : \forall i \in [n],\; R^M(\tau^{(i)}) = R^{(i)}\}$.
3. **Transition log-likelihood confidence set:** Define $\mathcal{L}_n(M) := \sum_{i=1}^n \sum_{h=1}^{H-1} \log p_h^M(s_{h+1}^{(i)} \mid s_h^{(i)}, a_h^{(i)})$ ($\log 0 = -\infty$; $\mathcal{L}_n \equiv 0$ if $H = 1$), set $\beta := \log(4|\mathcal{M}|/\delta)$, and form
   $$\widehat{\mathcal{M}} := \Bigl\{ M \in \mathcal{M}_{\mathrm{rew}} : \mathcal{L}_n(M) \ge \max_{M' \in \mathcal{M}_{\mathrm{rew}}} \mathcal{L}_n(M') - \beta \Bigr\}.$$
4. **Pessimistic Markov policy selection:** Return any $\frac{1}{n}$-approximate maximin Markov policy $\widehat{\pi} \in \Pi_{\mathrm{Markov}}$ satisfying
   $$\min_{M \in \widehat{\mathcal{M}}} J_M(\widehat{\pi}) \ge \sup_{\pi \in \Pi_{\mathrm{Markov}}} \min_{M \in \widehat{\mathcal{M}}} J_M(\pi) - \frac{1}{n}.$$

---

### 4.2 Dyadic Stopping Square-Function Inequality

**Lemma 4.1 (Dyadic Stopping Square-Function Inequality).**
*Let $N \ge 1$, and let $(Y_t)_{t=0}^N$ be a real or complex martingale with respect to $(\mathcal{F}_t)_{t=0}^N$, with increments $D_t := Y_t - Y_{t-1}$ ($t = 1, \dots, N$), satisfying $Y_0 = 0$, $|Y_t| \le M$ a.s. for all $t$, and $\mathbb{E}[|Y_N|] \le \eta$ for constants $0 < \eta \le M$. Then*
$$\mathbb{E}\!\left[\sqrt{\sum_{t=1}^N |D_t|^2}\right] \le 4 \eta \left(\log_2\!\left(\frac{M}{\eta}\right) + 3\right).$$

*Proof.* Set $L := \lceil \log_2(M / \eta) \rceil + 1 \ge 1$, so $2^L \eta \ge 2 M > M$. For $k \in \{0, \dots, L\}$, define $\tau_k := \min\bigl(\{t \in \{0, \dots, N\} : |Y_t| > 2^k \eta\} \cup \{N + 1\}\bigr)$ and $\tau_{-1} := 0$. Then $0 = \tau_{-1} < \tau_0 \le \tau_1 \le \dots \le \tau_L = N + 1$.

Every $t \in \{1, \dots, N\}$ lies in a unique interval $(\tau_{k-1}, \tau_k]$ ($0 \le k \le L$), with either $t \le \min(\tau_k - 1, N)$ (forcing $\tau_{k-1} \le N$) or $t = \tau_k \le N$ ($k \le L - 1$). Subadditivity of $\sqrt{\cdot}$ gives
$$\sqrt{\sum_{t=1}^N |D_t|^2} \le \sum_{k=0}^L \mathbf{1}\{\tau_{k-1} \le N\} \sqrt{\sum_{t=1}^{\min(\tau_k - 1, N)} |D_t|^2} + \sum_{k=0}^{L-1} \mathbf{1}\{\tau_k \le N\} |D_{\tau_k}|. \tag{1}$$

For each $k \in \{0, \dots, L\}$, let $\sigma_k := \min(\tau_k, N)$. By $L^2$ orthogonality of stopped martingale differences, $\mathbb{E}\bigl[\sum_{t=1}^{\sigma_k} |D_t|^2\bigr] = \mathbb{E}[|Y_{\sigma_k}|^2]$. Using $|a|^2 - |a - b|^2 = 2\operatorname{Re}(\bar{a} b) - |b|^2 \le 2|a||b|$ when $\tau_k \le N$ (where $|Y_{\tau_k - 1}| \le 2^k \eta$) and $|Y_N| \le 2^k \eta$ when $\tau_k = N + 1$, we obtain pointwise $|Y_{\sigma_k}|^2 - \mathbf{1}\{\tau_k \le N\}|D_{\tau_k}|^2 \le 2^{k+1}\eta |Y_{\sigma_k}|$. Since $|Y_t|$ is a submartingale ($\mathbb{E}[|Y_{\sigma_k}|] \le \mathbb{E}[|Y_N|] \le \eta$),
$$\mathbb{E}\!\left[\sum_{t=1}^{\min(\tau_k - 1, N)} |D_t|^2\right] \le 2^{k+1}\eta\,\mathbb{E}[|Y_{\sigma_k}|] \le 2^{k+1}\eta^2. \tag{2}$$
Similarly, for every $j \in \{0, \dots, L - 1\}$, $\{\tau_j \le N\} \in \mathcal{F}_{\sigma_j}$ and $|Y_{\sigma_j}| > 2^j \eta$ on $\{\tau_j \le N\}$, so submartingale optional stopping yields Doob's weak maximal bound
$$2^j \eta\,\mathbb{P}(\tau_j \le N) \le \mathbb{E}\bigl[|Y_{\sigma_j}|\mathbf{1}\{\tau_j \le N\}\bigr] \le \mathbb{E}\bigl[|Y_N|\mathbf{1}\{\tau_j \le N\}\bigr] \le \eta \implies \mathbb{P}(\tau_j \le N) \le 2^{-j}. \tag{3}$$

Taking expectations in $(1)$:
- For $k = 0$ in the first sum: Jensen and $(2)$ give $\le \sqrt{2}\eta$.
- For $k \in \{1, \dots, L\}$ in the first sum: Cauchy–Schwarz, $(2)$, and $(3)$ at $j = k - 1$ give $\le \sqrt{2^{-(k-1)}\cdot 2^{k+1}}\,\eta = 2\eta$.
- For $k \in \{0, \dots, L - 1\}$ in the second sum: $|D_{\tau_k}| \le |Y_{\sigma_k}| + 2^k\eta$ on $\{\tau_k \le N\}$, so $(3)$ gives $\le \eta + \eta = 2\eta$.

Summing gives $\mathbb{E}\bigl[\sqrt{\sum_{t=1}^N |D_t|^2}\bigr] \le (4 L + \sqrt{2})\eta \le 4\eta\bigl(\log_2(M/\eta) + 3\bigr)$ since $L \le \log_2(M/\eta) + 2$ and $8 + \sqrt{2} < 12$. $\square$

---

### 4.3 Concentration of $\widehat{\mathcal{M}}$ and Exact-Reward Transfer

Write $d_h^M(s, a) := D_H^2(P_h^M(\cdot \mid s, a) \| P_h^*(\cdot \mid s, a)) \in [0, 1]$, $W^M(\tau) := \sum_{h=1}^{H-1} d_h^M(s_h, a_h)$ ($0$ if $H = 1$), $\beta := \log(4|\mathcal{M}|/\delta)$, and $\varepsilon_n := \beta / n$.

**Lemma 4.2 (High-Probability Concentration of $\widehat{\mathcal{M}}$).**
*With probability at least $1 - \delta$ over $\mathcal{D}_n \sim \mathbb{P}_{M^*, \mu}^{\otimes n}$, the following hold simultaneously:*
1. *$M^* \in \widehat{\mathcal{M}}$;*
2. *for every $M \in \widehat{\mathcal{M}}$, $\mathbb{P}_{P^*, \mu}\bigl(R^M(\tau) \ne R^*(\tau)\bigr) \le \varepsilon_n$;*
3. *for every $M \in \widehat{\mathcal{M}}$, $\mathbb{E}_{P^*, \mu}\bigl[\min(1, W^M(\tau))\bigr] \le 5\varepsilon_n$.*

*Proof.* Bound the complements of four events $\mathcal{E}_1, \mathcal{E}_2, \mathcal{E}_3, \mathcal{E}_4$ by $\delta / 4$ each:
- **$\mathcal{E}_1$ ($M^* \in \widehat{\mathcal{M}}$):** For each $M \in \mathcal{M}$, iterating the tower property gives $\mathbb{E}_{M^*, \mu}\bigl[\prod_{h=1}^{H-1} \frac{p_h^M}{p_h^*}\bigr] \le 1$, hence $\mathbb{E}[e^{\mathcal{L}_n(M) - \mathcal{L}_n(M^*)}] \le 1$. Markov's inequality and a union bound give $\mathbb{P}(\exists M : \mathcal{L}_n(M) - \mathcal{L}_n(M^*) > \beta) \le |\mathcal{M}| e^{-\beta} = \delta / 4$.
- **$\mathcal{E}_2$ (Reward consistency):** For each $M \in \mathcal{M}$ with $\varepsilon_r(M) := \mathbb{P}_{P^*, \mu}(R^M \ne R^*) > \varepsilon_n$, $\mathbb{P}(M \in \mathcal{M}_{\mathrm{rew}}) = (1 - \varepsilon_r(M))^n \le e^{-n \varepsilon_r(M)} < \frac{\delta}{4|\mathcal{M}|}$; union bound over $\mathcal{M}$.
- **$\mathcal{E}_3$ (Empirical Hellinger sum):** For each $M \in \mathcal{M}$, setting $X_{i, h} := \sqrt{\frac{p_h^M(s_{h+1}^{(i)} \mid s_h^{(i)}, a_h^{(i)})}{p_h^*(s_{h+1}^{(i)} \mid s_h^{(i)}, a_h^{(i)})}} e^{d_h^M(s_h^{(i)}, a_h^{(i)})}$ gives $\mathbb{E}[X_{i, h} \mid \mathcal{F}_{i, h}] = e^{d_h^M}(1 - d_h^M) \le 1$, so $\mathbb{E}[\prod_{i, h} X_{i, h}] \le 1$. By Markov and a union bound, w.p. $\ge 1 - \delta / 4$, every $M \in \mathcal{M}$ satisfies $\sum_{i=1}^n W^M(\tau^{(i)}) \le \frac{1}{2}(\mathcal{L}_n(M^*) - \mathcal{L}_n(M)) + \beta$. On $\mathcal{E}_1 \cap \mathcal{E}_3$, every $M \in \widehat{\mathcal{M}}$ has $\sum_{i=1}^n \min(1, W^M(\tau^{(i)})) \le \frac{3}{2}\beta$.
- **$\mathcal{E}_4$ (Population truncated Hellinger):** For each $M \in \mathcal{M}$ and $Z_i := \min(1, W^M(\tau^{(i)})) \in [0, 1]$ with mean $\mu_Z$, convexity of $z \mapsto e^{-z/2}$ gives $e^{-z/2} \le 1 - (1 - e^{-1/2}) z \le 1 - \frac{3}{8} z$, hence $\mathbb{E}[e^{-Z_1/2}] \le e^{-\frac{3}{8}\mu_Z}$ and $\mathbb{E}[\exp(\frac{3}{8} n \mu_Z - \frac{1}{2}\sum_{i=1}^n Z_i)] \le 1$. Markov and a union bound give $\frac{3}{8} n \mu_Z \le \frac{1}{2}\sum_{i=1}^n Z_i + \beta$ w.p. $\ge 1 - \delta / 4$.

On $\bigcap_{j=1}^4 \mathcal{E}_j$ (prob $\ge 1 - \delta$), every $M \in \widehat{\mathcal{M}}$ satisfies $\frac{3}{8} n \mu_Z \le \frac{7}{4}\beta$, so $\mu_Z \le \frac{14}{3}\varepsilon_n < 5\varepsilon_n$. $\square$

---

**Lemma 4.3 (Exact-Reward Transfer Bound).**
*Suppose $M = (P^M, r^M)$ satisfies $\mathbb{P}_{P^*, \mu}\bigl(R^M(\tau) \ne R^*(\tau)\bigr) \le \varepsilon_n$ with $\varepsilon_n \in (0, 1)$. Then*
$$\bigl|J_{P^*, r^*}(\pi^*) - J_{P^*, r^M}(\pi^*)\bigr| \le 9 H^{3/2} C \varepsilon_n \left(\log_2\!\left(\frac{1}{\varepsilon_n}\right) + 3\right).$$

*Proof.* Set $g_h := r_h^* - r_h^M \in [-1, 1]$ and $f(\tau) := \sum_{h=1}^H g_h(s_h, a_h) \in [-H, H]$. Let $V_h^\mu, Q_h^\mu, A_h^\mu = Q_h^\mu - V_h^\mu$ be the value, $Q$-value, and advantage functions of $g$ under $(P^*, \mu)$. On $(\mathcal{T}, \mathbb{P}_{P^*, \mu})$ with filtration $\mathcal{F}_0 = \{\emptyset, \mathcal{T}\}$, $\mathcal{F}_{2h-1} = \sigma(s_1, a_1, \dots, s_h)$, $\mathcal{F}_{2h} = \sigma(s_1, a_1, \dots, s_h, a_h)$, define the Doob martingale $Y_t := \mathbb{E}_{P^*, \mu}[f(\tau) \mid \mathcal{F}_t] - \mathbb{E}_{P^*, \mu}[f(\tau)]$ ($t = 0, \dots, 2 H$). Then $Y_0 = 0$, $|Y_t| \le 2 H =: M$, $\mathbb{E}[|Y_{2 H}|] \le 2 H \varepsilon_n =: \eta < M$, and the even increment equals $D_{2h} = Y_{2h} - Y_{2h-1} = A_h^\mu(s_h, a_h)$. Applying Lemma 4.1 ($M/\eta = 1/\varepsilon_n$) and Cauchy–Schwarz over $h = 1, \dots, H$ yields
$$\sum_{h=1}^H \mathbb{E}_{d_h^{P^*, \mu}}\bigl[|A_h^\mu(s_h, a_h)|\bigr] \le \sqrt{H}\,\mathbb{E}_{P^*, \mu}\!\left[\sqrt{\sum_{h=1}^H (A_h^\mu)^2}\right] \le 8 H^{3/2} \varepsilon_n\left(\log_2\!\left(\frac{1}{\varepsilon_n}\right) + 3\right).$$
By the Performance Difference Lemma under shared $P^*$, single-policy coverage $d_h^{P^*, \pi^*} \le C d_h^{P^*, \mu}$, and $|V_1^\mu(s_1)| \le H\varepsilon_n$:
$$\bigl|J_{P^*, r^*}(\pi^*) - J_{P^*, r^M}(\pi^*)\bigr| = \left|V_1^\mu(s_1) + \sum_{h=1}^H \mathbb{E}_{d_h^{P^*, \pi^*}}[A_h^\mu]\right| \le H\varepsilon_n + C \sum_{h=1}^H \mathbb{E}_{d_h^{P^*, \mu}}[|A_h^\mu|] \le 9 H^{3/2} C\varepsilon_n\left(\log_2\!\left(\frac{1}{\varepsilon_n}\right) + 3\right). \qquad \square$$

---

### 4.4 Finite Discrete Fourier Exact-Zero Transfer and Variance-Aware Transition Error

**Lemma 4.4 (Finite Discrete Fourier Exact-Zero Transfer).**
*Assume $H \ge 2$. Let $b_h : \mathcal{S}_h \times \mathcal{A} \to \{0, 1\}$ ($h = 1, \dots, H - 1$) be measurable indicators and $B(\tau) := \sum_{h=1}^{H-1} b_h(s_h, a_h) \in \{0, \dots, H - 1\}$. If $\mathbb{P}_{P^*, \mu}(B(\tau) \ne 0) \le p$ with $p \in (0, 1/2)$, then*
$$\mathbb{P}_{P^*, \pi^*}\bigl(B(\tau) \ne 0\bigr) \le 18 \sqrt{H}\, C p \left(\log_2\!\left(\frac{1}{2 p}\right) + 3\right).$$

*Proof.* Set $\omega := e^{2\pi i / H}$. Since $B(\tau) \in \{0, \dots, H - 1\}$, $\mathbf{1}\{B(\tau) \ne 0\} = \frac{1}{H}\sum_{m=0}^{H-1}(1 - \omega^{m B(\tau)})$ pointwise. Fix $m \in \{0, \dots, H - 1\}$ and define $W_h^\mu(s; m) := \mathbb{E}_{P^*, \mu}[\omega^{m B_{\ge h}} \mid s_h = s]$ ($W_H^\mu \equiv 1$) and $Q_h^\mu(s, a; m) := \omega^{m b_h(s, a)}\mathbb{E}_{P_h^*(\cdot \mid s, a)}[W_{h+1}^\mu(\cdot; m)]$. The complex Doob martingale $Y_t := \mathbb{E}_{P^*, \mu}[\omega^{m B(\tau)} \mid \mathcal{F}_t] - \mathbb{E}_{P^*, \mu}[\omega^{m B(\tau)}]$ ($t = 0, \dots, 2 H - 2$) has $Y_0 = 0$, $|Y_t| \le 2 =: M$, $\mathbb{E}[|Y_{2H-2}|] \le 4 p =: \eta < M$, and $|Y_{2h} - Y_{2h-1}| = |\omega^{m B_{<h}}(Q_h^\mu - W_h^\mu)| = |Q_h^\mu - W_h^\mu|$. Applying Lemma 4.1 ($M/\eta = 1/(2 p)$) and Cauchy–Schwarz over $h \in [H - 1]$ gives
$$\sum_{h=1}^{H-1} \mathbb{E}_{d_h^{P^*, \mu}}\bigl[|Q_h^\mu - W_h^\mu|\bigr] \le 16 \sqrt{H}\, p\left(\log_2\!\left(\frac{1}{2 p}\right) + 3\right).$$
By multiplicative telescoping under $(P^*, \pi^*)$ with $|1 - W_1^\mu(s_1; m)| \le 2 p$ and coverage $C$,
$$\bigl|\mathbb{E}_{P^*, \pi^*}[1 - \omega^{m B(\tau)}]\bigr| \le 2 p + C \sum_{h=1}^{H-1} \mathbb{E}_{d_h^{P^*, \mu}}\bigl[|Q_h^\mu - W_h^\mu|\bigr] \le 18 \sqrt{H}\, C p \left(\log_2\!\left(\frac{1}{2 p}\right) + 3\right).$$
Averaging over $m = 0, \dots, H - 1$ finishes the proof. $\square$

---

**Lemma 4.5 (Variance-Aware Transition-Error Bound).**
*Suppose $M = (P^M, r^M)$ satisfies $\mathbb{E}_{P^*, \mu}[\min(1, W^M(\tau))] \le 5\varepsilon_n$ with $\varepsilon_n \in (0, 1/20)$. Then*
$$\bigl|J_{P^*, r^M}(\pi^*) - J_{P^M, r^M}(\pi^*)\bigr| \le 62 H \sqrt{C \varepsilon_n} + 800 H C \varepsilon_n + 180 H^{3/2} C \varepsilon_n \left(\log_2\!\left(\frac{1}{\varepsilon_n}\right) + 3\right).$$

*Proof.* The case $H = 1$ is trivial; assume $H \ge 2$, write $\tilde{\varepsilon}_n := 5\varepsilon_n < 1/4$, and drop superscript $M$ on $d_h := d_h^M$ and $W := W^M$.

1. **Exponential survival potential:** Set $U_h^\mu(s) := \mathbb{E}_{P^*, \mu}[\exp(-\sum_{t=h}^{H-1} d_t(s_t, a_t)) \mid s_h = s]$ ($U_H^\mu \equiv 1$). Since $1 - e^{-x} \le \min(1, x)$ and $1 - e^{-d_h} \ge \frac{1}{2} d_h$ on $[0, 1]$, telescoping $U_h^\mu$ gives
   $$\frac{1}{2}\sum_{h=1}^{H-1}\mathbb{E}_{P^*, \mu}[d_h(s_h, a_h) U_{h+1}^\mu(s_{h+1})] \le 1 - U_1^\mu(s_1) \le \tilde{\varepsilon}_n.$$
   Define $\mathcal{G}_h^{\mathrm{sa}} := \{(s, a) : \mathbb{E}_{P_h^*(\cdot \mid s, a)}[U_{h+1}^\mu] \ge \frac{1}{4}\}$ and $\mathcal{B}_h^{\mathrm{sa}} := (\mathcal{S}_h \times \mathcal{A}) \setminus \mathcal{G}_h^{\mathrm{sa}}$. By coverage $C$,
   $$\sum_{h=1}^{H-1}\mathbb{E}_{d_h^{P^*, \pi^*}}[d_h(s_h, a_h)\,\mathbf{1}\{(s_h, a_h) \in \mathcal{G}_h^{\mathrm{sa}}\}] \le 4 C \sum_{h=1}^{H-1}\mathbb{E}_{P^*, \mu}[d_h U_{h+1}^\mu] \le 8 C \tilde{\varepsilon}_n = 40 C \varepsilon_n. \tag{4}$$

2. **Stopping time $\tau_{\mathrm{sa}}$:** Set $\tau_{\mathrm{sa}} := \min(\{h \in [H - 1] : (s_h, a_h) \in \mathcal{B}_h^{\mathrm{sa}}\} \cup \{H\})$. Conditioning on $\mathcal{F}_{2h}$ on $\{\tau_{\mathrm{sa}} = h\}$ yields $\tilde{\varepsilon}_n \ge \frac{3}{4}\mathbb{P}_{P^*, \mu}(\tau_{\mathrm{sa}} < H)$, so $\mathbb{P}_{P^*, \mu}(\tau_{\mathrm{sa}} < H) \le \frac{4}{3}\tilde{\varepsilon}_n \le 10\varepsilon_n < \frac{1}{2}$. Applying Lemma 4.4 with $p = 10\varepsilon_n$ gives
   $$\mathbb{P}_{P^*, \pi^*}(\tau_{\mathrm{sa}} < H) \le 180 \sqrt{H}\, C \varepsilon_n\left(\log_2\!\left(\frac{1}{\varepsilon_n}\right) + 3\right). \tag{5}$$

3. **Stopped telescoping:** Writing $V_h^M := V_h^{P^M, r^M, \pi^*}$, $Q_h^M := Q_h^{P^M, r^M, \pi^*}$, and $\Delta_h(s, a) := \mathbb{E}_{P_h^*}[V_{h+1}^M] - \mathbb{E}_{P_h^M}[V_{h+1}^M]$, the exact pointwise identity
   $$\sum_{h=1}^H r_h^M - V_1^M(s_1) = \sum_{h=1}^{\tau_{\mathrm{sa}}}(Q_h^M - V_h^M) + \sum_{h=1}^{\tau_{\mathrm{sa}} - 1}(r_h^M + V_{h+1}^M - Q_h^M) + \mathbf{1}\{\tau_{\mathrm{sa}} < H\}\!\left(\sum_{h=\tau_{\mathrm{sa}}}^H r_h^M - Q_{\tau_{\mathrm{sa}}}^M\right)$$
   has first sum of expectation $0$ (as $\mathbf{1}\{h \le \tau_{\mathrm{sa}}\} \in \mathcal{F}_{2h-1}$), second sum of expectation $\mathbb{E}_{P^*, \pi^*}[\sum_{h=1}^{\tau_{\mathrm{sa}} - 1} \Delta_h]$, and third term bounded in magnitude by $H\,\mathbb{P}_{P^*, \pi^*}(\tau_{\mathrm{sa}} < H)$. With $S := \mathbb{E}_{P^*, \pi^*}[\sum_{h=1}^{\tau_{\mathrm{sa}} - 1} |\Delta_h|]$,
   $$\bigl|J_{P^*, r^M}(\pi^*) - J_{P^M, r^M}(\pi^*)\bigr| \le S + H\,\mathbb{P}_{P^*, \pi^*}(\tau_{\mathrm{sa}} < H). \tag{6}$$

4. **Hellinger-to-variance and self-bounding Law of Total Variance:** Writing $P - Q = 2\sqrt{P}(\sqrt{P} - \sqrt{Q}) - (\sqrt{P} - \sqrt{Q})^2$ yields $|\Delta_h| \le 2\sqrt{2}\sqrt{\operatorname{Var}_{P_h^*}(V_{h+1}^M)}\sqrt{d_h} + 2 H d_h$. Moreover,
   $$\operatorname{Var}_{P_h^*}(V_{h+1}^M) = \mathbb{E}_{P_h^*}[(V_{h+1}^M)^2] - (Q_h^M - r_h^M + \Delta_h)^2 \le \mathbb{E}_{P_h^*}[(V_{h+1}^M)^2] - (Q_h^M)^2 + 2 H r_h^M + 2 H |\Delta_h|.$$
   Summing over $h = 1, \dots, \tau_{\mathrm{sa}} - 1$ and taking $\mathbb{E}_{P^*, \pi^*}[\cdot]$ (using Jensen $\mathbb{E}_{a_h \sim \pi_h^*}[(V_h^M)^2 - (Q_h^M)^2 \mid \mathcal{F}_{2h-1}] \le 0$ and $(Q_{\tau_{\mathrm{sa}}}^M)^2 \le H^2$) gives $\Sigma := \mathbb{E}_{P^*, \pi^*}[\sum_{h=1}^{\tau_{\mathrm{sa}} - 1}\operatorname{Var}_{P_h^*}(V_{h+1}^M)] \le 3 H^2 + 2 H S$. Combining with $(4)$, Cauchy–Schwarz, $\sqrt{a + b} \le \sqrt{a} + \sqrt{b}$, and AM–GM:
   $$S \le 2\sqrt{2}\sqrt{(3 H^2 + 2 H S)\cdot 40 C \varepsilon_n} + 80 H C\varepsilon_n \le 8\sqrt{15}\, H\sqrt{C\varepsilon_n} + \frac{1}{2} S + 400 H C\varepsilon_n,$$
   hence $S \le 16\sqrt{15}\, H\sqrt{C\varepsilon_n} + 800 H C\varepsilon_n \le 62 H\sqrt{C\varepsilon_n} + 800 H C\varepsilon_n$. Substituting into $(6)$ with $(5)$ completes the proof. $\square$

---

### 4.5 Proof of Theorem 3 and Corollary 4

**Theorem 3 (Sharp Upper Bound for Exact-Total-Reward Offline RL).**
*For every realizable layered $H$-step MDP instance $(\mathcal{M}, M^*, \mu, \pi^*)$ with deterministic step rewards in $[0, 1]$ and single-policy state-action coverage $C < \infty$, every $n \ge 1$, and every $\delta \in (0, 1)$, the Pessimistic Exact-Reward-Consistent Transition-MLE learner returns $\widehat{\pi} \in \Pi_{\mathrm{Markov}}$ satisfying, with probability at least $1 - \delta$,*
$$J_{M^*}(\pi^*) - J_{M^*}(\widehat{\pi}) \le \min\!\left(H, \;\; 63 H \sqrt{C \varepsilon_n} + 350 H^{3/2} C \varepsilon_n \left(\log_2\!\left(\frac{1}{\min(\varepsilon_n, 1/2)}\right) + 3\right)\right), \qquad \varepsilon_n := \frac{\log(4 |\mathcal{M}| / \delta)}{n}.$$
*In particular, writing $L := \log_2(1 / \min(\varepsilon_n, 1/2)) + 3$:*
1. *(Uniform $\sqrt{1/n}$ rate for all $n \ge 1$):* $J_{M^*}(\pi^*) - J_{M^*}(\widehat{\pi}) \le \bigl(63 H + 19 H^{5/4}\sqrt{L}\bigr)\sqrt{C\varepsilon_n} = \widetilde{O}\bigl(H^{5/4}\sqrt{\frac{C\log(4|\mathcal{M}|/\delta)}{n}}\bigr)$.
2. *(Large-sample linear-$H$ regime $n \ge H C\log(4|\mathcal{M}|/\delta)$):* $J_{M^*}(\pi^*) - J_{M^*}(\widehat{\pi}) \le (63 + 350 L)\, H\sqrt{C\varepsilon_n}$. *(Whenever $|\mathcal{M}| \ge 2$ or $\delta \in (0, 1/2]$, $\log(4|\mathcal{M}|/\delta) \le 3\log(|\mathcal{M}|/\delta)$.)*
3. *(Known-transition fast $1/n$ rate):* If all $M \in \mathcal{M}$ share transitions $P^*$, then $J_{M^*}(\pi^*) - J_{M^*}(\widehat{\pi}) \le \min\bigl(H,\; 10 H^{3/2} C \varepsilon_n L\bigr)$.

*Proof.* Because $J_{M^*}(\pi^*) - J_{M^*}(\widehat{\pi}) \le H$, if $\varepsilon_n \ge 1/20$ then $63 H\sqrt{C\varepsilon_n} > H$ and $10 H^{3/2} C\varepsilon_n L \ge 2 H > H$, so all claims hold trivially. Assume $\varepsilon_n < 1/20$ and condition on the event of Lemma 4.2 (prob $\ge 1 - \delta$). Since $M^* \in \widehat{\mathcal{M}}$ and $\widehat{\pi}$ is a $\frac{1}{n}$-approximate maximin Markov policy over $\widehat{\mathcal{M}}$,
$$J_{M^*}(\pi^*) - J_{M^*}(\widehat{\pi}) \le \max_{M \in \widehat{\mathcal{M}}}\bigl(J_{M^*}(\pi^*) - J_M(\pi^*)\bigr) + \frac{1}{n}.$$
Splitting $J_{M^*}(\pi^*) - J_M(\pi^*) = (J_{P^*, r^*}(\pi^*) - J_{P^*, r^M}(\pi^*)) + (J_{P^*, r^M}(\pi^*) - J_{P^M, r^M}(\pi^*))$ and applying Lemmas 4.3 and 4.5 (noting $\frac{1}{n} \le H\sqrt{C\varepsilon_n}$, $L > 7$, hence $800 H C\varepsilon_n < 115 H^{3/2} C\varepsilon_n L$, and $9 + 180 + 115 = 304 < 350$) yields the main bound. Consequence (1) uses $\min(H, a + b) \le a + \sqrt{H b}$ with $\sqrt{350} < 19$; Consequence (2) uses $C\varepsilon_n \le 1/H \implies H^{3/2} C\varepsilon_n \le H\sqrt{C\varepsilon_n}$; Consequence (3) drops the transition term and uses $\frac{1}{n} \le H^{3/2} C\varepsilon_n$. $\square$

---

**Corollary 4 (Complete Feedback Hierarchy under Single-Policy Coverage $C$).**
Combining Theorems 1, 2, and 3 with the standard $\Omega\bigl(H\sqrt{\frac{C\log(|\mathcal{M}|/\delta)}{n}}\bigr)$ unknown-transition lower bound yields the exact comparison across feedback types with step rewards in $[0, 1]$:

| Feedback Type | Sharp Minimax Suboptimality Rate | Sharp Uniform $\sqrt{1/n}$ Exponent $\alpha^*$ | Sample Complexity for Accuracy $\epsilon \in (0, H]$ |
| :--- | :--- | :---: | :--- |
| **Step-labeled** (per-layer / asymptotic) | $\widetilde{\Theta}\!\left(H\sqrt{\frac{C\log(|\mathcal{M}|/\delta)}{n}}\right)$ | $1$ | $\widetilde{\Theta}\!\left(\frac{H^2 C\log(|\mathcal{M}|/\delta)}{\epsilon^2}\right)$ |
| **Exact episode total** (FRL-139, this work) | $\widetilde{\Theta}\!\left(\min\!\left(H,\; H\sqrt{\frac{C\log(|\mathcal{M}|/\delta)}{n}} + \frac{H^{3/2} C\log(|\mathcal{M}|/\delta)}{n}\right)\right)$ | **$\mathbf{5/4}$** | $\widetilde{\Theta}\!\left(\frac{H^2 C\log(|\mathcal{M}|/\delta)}{\epsilon^2} + \frac{H^{3/2} C\log(|\mathcal{M}|/\delta)}{\epsilon}\right)$ |
| **Bounded unbiased noisy total** (Ren–Xie, 2026) | $\widetilde{\Theta}\!\left(H^2\sqrt{\frac{C\log(|\mathcal{M}|/\delta)}{n}}\right)$ | $2$ | $\widetilde{\Theta}\!\left(\frac{H^4 C\log(|\mathcal{M}|/\delta)}{\epsilon^2}\right)$ |

---

## References

1. Zeyu Jia, Alexander Rakhlin, and Tengyang Xie (2025). *Do We Need to Verify Step by Step? Rethinking Process Supervision from a Theoretical Perspective.* ICML 2025 (PMLR 267); arXiv:2502.10581.
2. Yurun Yuan, Fan Chen, Zeyu Jia, Alexander Rakhlin, and Tengyang Xie (2025). *Trajectory Bellman Residual Minimization: A Simple Value-Based Method for LLM Reasoning.* NeurIPS 2025.
3. Xuanfei Ren and Tengyang Xie (2026). *When Does Trajectory-Level Supervision Permit Efficient Offline Reinforcement Learning?* ICLR 2027; arXiv:2606.18531v2.
4. Fan Chen, Zeyu Jia, Alexander Rakhlin, and Tengyang Xie (2025). *Outcome-Based Online Reinforcement Learning: Algorithms and Fundamental Limits.* NeurIPS 2025.
5. Yonathan Efroni, Nadav Merlis, and Shie Mannor (2021). *Reinforcement Learning with Trajectory Feedback.* AAAI 2021; arXiv:2008.06036.
6. Zihan Zhang, Yuxin Chen, Jason D. Lee, Simon S. Du, and Ruosong Wang (2025). *Minimax Optimal Regret Bound for Reinforcement Learning with Trajectory Feedback.* ICML 2025 (PMLR 267).
7. Tengyang Xie, Mohak Bhardwaj, Nan Jiang, and Ching-An Cheng (2023). *ARMOR: A Model-Based Framework for Improving Arbitrary Baseline Policies with Offline Data.* NeurIPS 2023.
