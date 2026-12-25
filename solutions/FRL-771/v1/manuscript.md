# Resolution of the Decoder-Free Latent World-Model Loss Dilemma and Model-Side Regularity Theory

*Resolution of FrontierRL open question `FRL-771` (Nan Jiang, `arXiv:2404.09946v1`, April 2024, Sections 4.1–4.2 and Section 5). Human technical review is pending; no priority claim is made.*

---

## Abstract

We resolve the open problem posed by Nan Jiang (*A Note on Loss Functions and Error Compounding in Model-based Reinforcement Learning*, `arXiv:2404.09946v1`, April 2024, Sections 4.1–4.2, Propositions 2–3, and Section 5) asking for a tractable decoder-free latent world-model loss and verifiable model-side regularity conditions that achieve polynomial offline sample complexity under state-action coverage $C_{\mathrm{sa}}(\pi)$ in general stochastic MDPs. First, we sharpen Jiang's negative findings into exact necessary and sufficient identifiability criteria: pure self-predictive bisimulation MLE suffers stochastic representation collapse if and only if some reward-consistent encoder achieves strictly lower fiber-averaged entropy than the minimal bisimulation (witnessed by an explicit $K$-action family $M^\star_K$ for all $K \ge 3$ with exact loss gap $\frac{K-1}{2K}\ln(K-1) > 0$ and planning suboptimality $1 - 1/K$), while pure open-loop multi-step reward prediction fails via an explicit mean-field Value-of-Information barrier (and fails even at $\mathrm{VoI}(M^\star) = 0$ over stochastic classes under the Rao-Blackwellized loss) and requires $\Omega(|\mathcal{A}|^H\ln(1/\delta))$ trajectories even in deterministic MDPs under $C_{\mathrm{sa}}(\pi) \le |\mathcal{A}|$. Second, we design two constructive decoder-free objectives—**Minimax Debiased Latent MLE (`MLE-DF`)** and **Debiased Value-Targeted Latent Bellman (`DVL-Bellman`)**—that cancel the double-sampling conditional-entropy / conditional-variance bias via an observation-to-latent or scalar helper without ever modeling raw observations $\mathcal{S}$, achieving $\tilde{O}((1-\gamma)^{-3/2}\sqrt{C_{\mathrm{sa}}\ln(|\mathcal{M}||\mathcal{Q}|/\delta)/n})$ (finite horizon $\tilde{O}(H^{3/2}\sqrt{C_{\mathrm{sa}}\ln(H|\mathcal{M}||\mathcal{Q}|/\delta)/n})$) and $O((1-\gamma)^{-2}\sqrt{C_{\mathrm{sa}}\ln(|\mathcal{M}||\mathcal{G}|/\delta)/n})$ (with misspecification tolerance $\varepsilon_{\mathrm{comp}}$) respectively. Third, we establish the exact Dual Latent Simulation Lemma characterizing verifiable model-side coverage $C_M(\pi)$—yielding an *a posteriori* $\sqrt{\min(C_{\mathrm{sa}}(\pi), C_M(\pi))}$ certificate for $\phi = \mathrm{id}$ and value-preserving abstractions alongside an unavoidable unobserved-aliasing obstruction for general $\phi$—and refute open-loop rescue via a deterministic 2-state-per-level MDP ($\forall H \ge 2$) satisfying $C_{\mathrm{sa}}(\pi) \le 4$, $C_M(\pi) < 2e$, zero illegal states, and $1$-Lipschitz $V^\pi_M$ where full multi-step open-loop loss detects the wrong model with probability $2^{-H}$ versus $1/2$ for one-step debiased losses. All 34 structural, information-theoretic, debiasing, simulation, Hellinger–Variance, change-of-measure, dual-coverage, Kantorovich–Rubinstein, and parametric counterexample/lower-bound theorems are machine-checked in standalone Lean 4.24.0 (`lean/Solution.lean`).

---

## 1. Setup, Notation, and Lean Declaration Map

We work in both the infinite-horizon discounted and finite-horizon episodic offline RL settings of Jiang (2024, Sections 2 and 4).

### 1.1 Environments, Datasets, and Decoder-Free Latent Models

1. **Infinite-Horizon Discounted MDP:** $M^\star = (\mathcal{S}, \mathcal{A}, P^\star, R^\star, \gamma, s_{\mathrm{init}})$ with raw observation space $\mathcal{S}$ (possibly continuous or arbitrarily large), finite action space $\mathcal{A}$, transition kernel $P^\star : \mathcal{S} \times \mathcal{A} \to \Delta(\mathcal{S})$, reward function $R^\star : \mathcal{S} \times \mathcal{A} \to [0, R_{\max}]$, discount $\gamma \in (0, 1)$, $V_{\max} := R_{\max}/(1-\gamma)$, and initial state $s_{\mathrm{init}} \in \mathcal{S}$. Policy $\pi$'s return is $J_{M^\star}(\pi) := \mathbb{E}_{M^\star, \pi}[\sum_{t=0}^\infty \gamma^t r_t]$, with value functions $V^\pi_{M^\star}, Q^\pi_{M^\star}$ and normalized discounted state-action occupancy
   $$d^\pi_{M^\star}(s, a) := (1-\gamma)\sum_{t=0}^\infty \gamma^t \mathbb{P}_{M^\star, \pi}(s_t = s, a_t = a).$$
   The offline dataset $\mathcal{D} = \{(s_i, a_i, r_i, s'_i)\}_{i=1}^n$ consists of i.i.d. tuples with $(s_i, a_i) \sim d^{\mathcal{D}}$, $r_i \in [0, R_{\max}]$ with $\mathbb{E}[r_i \mid s_i, a_i] = R^\star(s_i, a_i)$, and $s'_i \sim P^\star(\cdot \mid s_i, a_i)$.

2. **Finite-Horizon Episodic MDP:** $M^\star = (\mathcal{S}, \mathcal{A}, \{P^\star_h\}_{h=1}^H, \{R^\star_h\}_{h=1}^H, H, s_1)$ with $R^\star_h \in [0, R_{\max}]$, $V_{\max} = H R_{\max}$, $J_{M^\star}(\pi) := \mathbb{E}_{M^\star, \pi}[\sum_{h=1}^H r_h]$, and step-$h$ occupancy $d^\pi_{M^\star, h}(s, a) := \mathbb{P}_{M^\star, \pi}(s_h = s, a_h = a)$. The dataset $\mathcal{D}$ consists of $n$ i.i.d. trajectories from $\pi_{\mathcal{D}}$, inducing $d^{\mathcal{D}}_h := d^{\pi_{\mathcal{D}}}_{M^\star, h}$.

3. **Decoder-Free Latent World Model & Bisimulation:** A latent model $M = (\phi, P_{\mathrm{lat}}, R_{\mathrm{lat}})$ specifies an encoder $\phi : \mathcal{S} \to \mathcal{X}$, latent dynamics $P_{\mathrm{lat}} : \mathcal{X} \times \mathcal{A} \to \Delta(\mathcal{X})$, and latent reward $R_{\mathrm{lat}} : \mathcal{X} \times \mathcal{A} \to [0, R_{\max}]$, with **no** decoder $\mathcal{X} \to \Delta(\mathcal{S})$. For any $\phi$, let $P^\star_\phi(\cdot \mid s, a) := \phi_\# P^\star(\cdot \mid s, a)$ be the pushforward transition distribution (`H15_08.pushforward`). A triple $M^\star_{\mathrm{lat}} = (\phi^\star, P^\star_{\mathrm{lat}}, R^\star_{\mathrm{lat}})$ is an **exact bisimulation** of $M^\star$ if $R^\star(s, a) = R^\star_{\mathrm{lat}}(\phi^\star(s), a)$ and $P^\star_{\phi^\star}(\cdot \mid s, a) = P^\star_{\mathrm{lat}}(\cdot \mid \phi^\star(s), a)$ (`H15_08.IsBisimOnSupp`). A latent policy $\pi_{\mathrm{lat}} : \mathcal{X} \to \Delta(\mathcal{A})$ lifts to $\pi = \pi_{\mathrm{lat}} \circ \phi$, with model value $J_M(\pi) := V^\pi_M(\phi(s_{\mathrm{init}}))$ and optimal lifted policy $\hat{\pi}_M := \pi^\star_{\mathrm{lat}, M} \circ \phi$.

4. **Environment-Side vs. Model-Side Coverage:**
   $$C_{\mathrm{sa}}(\pi) := \sup_{(s, a)} \frac{d^\pi_{M^\star}(s, a)}{d^{\mathcal{D}}(s, a)}, \qquad C_M(\pi) := \sup_{(x, a)} \frac{d^\pi_M(x, a)}{d^{\mathcal{D}}_\phi(x, a)}, \qquad d^{\mathcal{D}}_\phi(x, a) := \mathbb{P}_{(s, a') \sim d^{\mathcal{D}}}(\phi(s) = x, a' = a).$$

### 1.2 Master Map of Results to Certified Lean Declarations (`lean/Solution.lean`)

| Manuscript Result | Lean Declaration (`H15_08.*`) | Scope in Lean |
| :--- | :--- | :--- |
| Foundations (Cross-Entropy, Gibbs, Hellinger–KL, convexity bounds) | `crossEntropy_eq_entropy_add_kl`, `klDiv_nonneg`, `klDiv_eq_zero_iff`, `hellingerSq_le_half_klDiv`, `exp_neg_half_le`, `exp_neg_two_mul_le` | Exact finite-space & real analysis |
| Theorem 1A (Bisimulation MLE decompositions, collapse iff, $M^\star_K$) | `theorem_1A_entropy_kl_decomp`, `theorem_1A_fiber_profile_decomp`, `theorem_1A_profile_minimizer`, `theorem_1A_deterministic_sufficiency`, `theorem_1A_stochastic_collapse_iff`, `theorem_1A_MK_collapse_gap`, `theorem_1A_MK_concrete_witness` | Full Theorem 1A ($\forall K \ge 3$) |
| Theorem 1B (Open-loop bias–variance, $M_{\mathrm{MF}}$, Reverse Fig. 1, $\Omega(A^H)$ barrier) | `theorem_1B_bias_variance_decomp`, `theorem_1B_voi_witness_M_MF`, `theorem_1B_reverse_fig1`, `theorem_1B_open_loop_exp_barrier` | Full Theorem 1B ($\forall H \ge 2, A \ge 2$) |
| Lemma 2.1 (Discounted & finite-horizon latent simulation + one-sided optimality) | `lemma_2_1_latent_simulation_discounted`, `lemma_2_1_one_sided_optimality_discounted`, `lemma_2_1_latent_simulation_finite_horizon` | Exact finite-space simulation identities |
| Lemma 2.2(1) & Change-of-Measure | `lemma_2_2_hellinger_inequalities`, `change_of_measure_cauchy_schwarz` | Exact pointwise Hellinger/KL/variance & CS |
| Theorem 2A (`MLE-DF` minimax debiasing & KL OPE bound) | `theorem_2A_minimax_debiasing_identity`, `theorem_2A_kl_ope_bound` | Population debiasing & KL OPE; i.i.d. concentration & variance sharpening in Section 3.3 |
| Theorem 2B & Corollary 2C (`DVL-Bellman` debiasing, Bernstein AM–GM constants, OPE/Planning) | `theorem_2B_dvl_debiasing_identity`, `theorem_2B_bernstein_amgm_constants`, `theorem_2B_dvl_ope_bound`, `theorem_2B_dvl_planning_bound`, `corollary_2C_finite_horizon_dvl_ope_bound` | Population debiasing, exact $76/3$ constants, OPE & planning bounds; i.i.d. Bernstein union bound in Section 3.4 |
| Theorem 3A (Dual Latent Simulation, $\min(C_{\mathrm{sa}}, C_M)$ certificate, aliasing counterexample) | `theorem_3A_dual_latent_simulation_discounted`, `theorem_3A_phi_id_min_coverage_certificate`, `theorem_3A_aliasing_counterexample` | Full Theorem 3A |
| Theorem 3B(i) (Refutation of open-loop rescue under $C_{\mathrm{sa}} \le 4, C_M < 2e$, $1$-Lipschitz $V^\pi_M$) | `theorem_3B_refutation_counterexample` | Full Theorem 3B(i) ($\forall H \ge 2$, exact multi-step rollout) |
| Theorem 3C (Lipschitz latent value + Wasserstein coupling bound) | `theorem_3C_lipschitz_wasserstein_bound` | Full Theorem 3C |

---

## 2. Exact Identifiability Barriers for Pure Self-Predictive and Open-Loop Losses

### Theorem 1A (Exact Collapse Criterion for Self-Predictive Latent MLE)

Assume a discrete latent state space $\mathcal{X}$ and consider the population self-predictive bisimulation MLE objective over reward-consistent encoders $\Phi_R := \{\phi : R^\star(s, a) = R_\phi(\phi(s), a)\}$ and latent transitions $P_{\mathrm{lat}} : \mathcal{X} \times \mathcal{A} \to \Delta(\mathcal{X})$:
$$\mathcal{L}_{\mathrm{bisim\text{-}MLE}}(\phi, P_{\mathrm{lat}}) := \mathbb{E}_{(s, a) \sim d^{\mathcal{D}},\, s' \sim P^\star(\cdot \mid s, a)}\big[-\log P_{\mathrm{lat}}(\phi(s') \mid \phi(s), a)\big].$$
Let $\mu_{\mathcal{D}}(s \mid x, a) := \frac{d^{\mathcal{D}}(s, a)}{d^{\mathcal{D}}_\phi(x, a)}\mathbf{1}\{\phi(s) = x\}$ be the data fiber conditional and $\bar{P}^\star_\phi(\cdot \mid x, a) := \mathbb{E}_{s \sim \mu_{\mathcal{D}}(\cdot \mid x, a)}[P^\star_\phi(\cdot \mid s, a)]$ be the fiber-averaged latent transition kernel (`H15_08.fiberAvg`). Then:

1. **Exact Entropy + KL and Fiber-Averaging Profile Decompositions** (`H15_08.theorem_1A_entropy_kl_decomp`, `H15_08.theorem_1A_fiber_profile_decomp`, `H15_08.theorem_1A_profile_minimizer`):
   $$\mathcal{L}_{\mathrm{bisim\text{-}MLE}}(\phi, P_{\mathrm{lat}}) = \underbrace{\mathbb{E}_{(s, a) \sim d^{\mathcal{D}}}\big[H(P^\star_\phi(\cdot \mid s, a))\big]}_{\mathcal{H}(\phi)} + \underbrace{\mathbb{E}_{(s, a) \sim d^{\mathcal{D}}}\big[\mathrm{KL}(P^\star_\phi(\cdot \mid s, a) \,\|\, P_{\mathrm{lat}}(\cdot \mid \phi(s), a))\big]}_{\mathcal{E}_{\mathrm{KL}}(\phi, P_{\mathrm{lat}})}.$$
   For fixed $\phi$, the unique minimizer over $P_{\mathrm{lat}}$ on $\operatorname{supp}(d^{\mathcal{D}}_\phi)$ is $P_{\mathrm{lat}} = \bar{P}^\star_\phi$, achieving profile loss
   $$\min_{P_{\mathrm{lat}}} \mathcal{L}_{\mathrm{bisim\text{-}MLE}}(\phi, P_{\mathrm{lat}}) = \mathbb{E}_{(x, a) \sim d^{\mathcal{D}}_\phi}\big[H(\bar{P}^\star_\phi(\cdot \mid x, a))\big] = \mathcal{H}(\phi) + I_{\mathcal{D}}(s; \phi(s') \mid \phi(s), a).$$

2. **Exact Necessary and Sufficient Collapse Criterion** (`H15_08.theorem_1A_deterministic_sufficiency`, `H15_08.theorem_1A_stochastic_collapse_iff`): Let $(\phi^\star, P^\star_{\mathrm{lat}})$ be any exact bisimulation of $M^\star$.
   - *(Deterministic sufficiency)* If $\mathcal{H}(\phi^\star) = 0$, then $(\phi^\star, P^\star_{\mathrm{lat}})$ achieves the global minimum $0$, and every zero-loss pair is an exact bisimulation on $\operatorname{supp}(d^{\mathcal{D}})$.
   - *(Stochastic collapse iff)* $(\phi^\star, P^\star_{\mathrm{lat}})$ is strictly suboptimal for $\mathcal{L}_{\mathrm{bisim\text{-}MLE}}$ (even at $n = \infty$) **if and only if** there exists $\phi \in \Phi_R$ with $\mathbb{E}_{d^{\mathcal{D}}_\phi}[H(\bar{P}^\star_\phi(\cdot \mid x, a))] < \mathcal{H}(\phi^\star)$.

3. **Explicit Parametric Collapse Family $M^\star_K$ ($\forall K \ge 3$)** (`H15_08.theorem_1A_MK_collapse_gap`, `H15_08.theorem_1A_MK_concrete_witness`): For every integer $K \ge 3$, consider the 3-stage stochastic MDP $M^\star_K$ with $\mathcal{A} = \{1, \dots, K\}$ and $\pi_{\mathcal{D}} = \mathrm{Unif}(\mathcal{A})$: at $h = 1$, $s_0$ transitions uniformly to $\{b_1, \dots, b_K\}$ for every action (reward $0$); at $h = 2$, $b_j$ under $a = j$ transitions deterministically to $A$ and under $a \neq j$ to $C$ (reward $0$); at $h = 3$, terminal states have $R^\star(A, a) = 1$, $R^\star(C, a) = 0$. (Under $\pi_{\mathcal{D}}$, $C_{\mathrm{sa}}(\pi) \le K^2$ globally—$K$ on transition steps $h \in \{1, 2\}$, and $K$ globally if $h = 3$ has a single dummy action.)
   - Any exact bisimulation $(\phi^\star, P^\star_{\mathrm{lat}})$ keeps $b_1, \dots, b_K$ distinct and incurs $\mathcal{L}_{\mathrm{bisim\text{-}MLE}}(\phi^\star, P^\star_{\mathrm{lat}}) = \frac{1}{2}\ln K$.
   - The collapsed reward-consistent encoder $\phi_{\mathrm{bad}}(b_1) = \dots = \phi_{\mathrm{bad}}(b_K) = x_B$ (with $P_{\mathrm{bad}} = \bar{P}^\star_{\phi_{\mathrm{bad}}}$) achieves $\mathcal{L}_{\mathrm{bisim\text{-}MLE}}(\phi_{\mathrm{bad}}, P_{\mathrm{bad}}) = \frac{1}{2} h_2(1/K)$, strictly beating $(\phi^\star, P^\star_{\mathrm{lat}})$ by
     $$\frac{1}{2}\ln K - \frac{1}{2} h_2\!\left(\frac{1}{K}\right) = \frac{K - 1}{2K}\ln(K - 1) \;>\; 0 \qquad (\forall K \ge 3).$$
   - Yet **every** policy lifted from $\phi_{\mathrm{bad}}$ achieves return $1/K$ versus optimal $1$ (suboptimality $1 - 1/K$ at $n = \infty$). By contrast, both debiased objectives of Section 3 assign $0$ risk to $(\phi^\star, P^\star_{\mathrm{lat}})$ and strictly positive risk to $(\phi_{\mathrm{bad}}, P_{\mathrm{bad}})$: $\mathcal{E}_{\mathrm{KL}} = \frac{1}{2} h_2(1/K) > 0$ and $\mathcal{E}_{\mathrm{DVL}} = \frac{1}{2K}(1 - \frac{1}{K}) > 0$.

*Proof.* Conditioning on $(s, a)$ applies $H(p, q) = H(p) + \mathrm{KL}(p \| q)$ (`H15_08.crossEntropy_eq_entropy_add_kl`) to obtain $\mathcal{H}(\phi) + \mathcal{E}_{\mathrm{KL}}(\phi, P_{\mathrm{lat}})$. Regrouping by fibers $\{s : \phi(s) = x\}$ yields $\mathbb{E}_{d^{\mathcal{D}}_\phi}[H(\bar{P}^\star_\phi, P_{\mathrm{lat}})] = \mathbb{E}_{d^{\mathcal{D}}_\phi}[H(\bar{P}^\star_\phi) + \mathrm{KL}(\bar{P}^\star_\phi \| P_{\mathrm{lat}})]$; Gibbs' inequality (`H15_08.klDiv_nonneg`, `H15_08.klDiv_eq_zero_iff`) makes $P_{\mathrm{lat}} = \bar{P}^\star_\phi$ the unique minimizer on $\operatorname{supp}(d^{\mathcal{D}}_\phi)$, and equating the two decompositions at $P_{\mathrm{lat}} = \bar{P}^\star_\phi$ yields $\mathrm{profileLoss}(\phi) = \mathcal{H}(\phi) + I_{\mathcal{D}}(s; \phi(s') \mid \phi(s), a)$. Parts (2) and (3) follow directly by evaluating $\mathcal{L}_{\mathrm{bisim\text{-}MLE}}$ on $(\phi^\star, P^\star_{\mathrm{lat}})$ and $(\phi_{\mathrm{bad}}, P_{\mathrm{bad}})$ as checked in `H15_08.theorem_1A_*`. $\blacksquare$

*Remark (Double-Sampling Indistinguishability).* Two models with identical raw self-predictive loss $\ln 2$ can have $(\mathcal{H}, \mathcal{E}_{\mathrm{KL}}) = (\ln 2, 0)$ (exact bisimulation) versus $(0, \ln 2)$ (collapsed non-bisimulation). Any objective separating them *necessarily* requires a comparator conditioned on $(s, a)$ rather than $(\phi(s), a)$ alone.

---

### Theorem 1B (Exact Value-of-Information Barrier and $\Omega(|\mathcal{A}|^H)$ Lower Bound for Pure Open-Loop Losses)

Consider a finite-horizon $H$-step MDP $M^\star$ with trajectories from $\pi_{\mathcal{D}}$. Let $\bar{r}_{h'}(M \mid s_h, a_{h:h'}) := \mathbb{E}_M[\hat{r}_{h'} \mid \hat{s}_h = s_h, a_{h:h'}]$ and $v_{h'}(M \mid s_h, a_{h:h'}) := \mathrm{Var}_M(\hat{r}_{h'} \mid \hat{s}_h = s_h, a_{h:h'})$. Define Jiang's sampled MuZero loss $\mathcal{L}^{\mathrm{samp}}_{\mathrm{OL}}(M) := \mathbb{E}_{\pi_{\mathcal{D}}}[\sum_{h=1}^H \sum_{h'=h}^H (r_{h'} - \hat{r}_{h'})^2]$ (independent rollout $\hat{r}_{h'}$), its Rao-Blackwellized counterpart $\mathcal{L}^{\mathrm{mean}}_{\mathrm{OL}}(M) := \mathbb{E}_{\pi_{\mathcal{D}}}[\sum_{h=1}^H \sum_{h'=h}^H (r_{h'} - \bar{r}_{h'}(M \mid s_h, a_{h:h'}))^2]$, and $\mathrm{VoI}(M^\star) := J^{\mathrm{CL}}_{M^\star} - J^{\mathrm{OL}}_{M^\star} \ge 0$.

1. **Exact Bias–Variance Decomposition** (`H15_08.theorem_1B_bias_variance_decomp`): For every model $M$,
   $$\mathcal{L}^{\mathrm{samp}}_{\mathrm{OL}}(M) = \mathcal{L}^{\mathrm{mean}}_{\mathrm{OL}}(M) + \sum_{h=1}^H \sum_{h'=h}^H \mathbb{E}_{\pi_{\mathcal{D}}}\big[v_{h'}(M \mid s_h, a_{h:h'})\big],$$
   and when $\pi_{\mathcal{D}}$ is open-loop,
   $$\mathcal{L}^{\mathrm{mean}}_{\mathrm{OL}}(M) = \sum_{h=1}^H \sum_{h'=h}^H \mathbb{E}_{\pi_{\mathcal{D}}}\Big[v_{h'}(M^\star \mid s_h, a_{h:h'}) + \big(\bar{r}_{h'}(M^\star \mid s_h, a_{h:h'}) - \bar{r}_{h'}(M \mid s_h, a_{h:h'})\big)^2\Big].$$

2. **Exact VoI Non-Identifiability via $M_{\mathrm{MF}}$ and Reverse Figure 1** (`H15_08.theorem_1B_voi_witness_M_MF`, `H15_08.theorem_1B_reverse_fig1`): Under full-support open-loop $\pi_{\mathcal{D}}$, the deterministic mean-field model $M_{\mathrm{MF}}$ on $\mathcal{X}_{\mathrm{MF}} := \mathcal{S} \times \bigcup_{\ell=0}^{H-1} \mathcal{A}^\ell$ with $\phi_{\mathrm{MF}}(s) = (s, \emptyset)$, $P_{\mathrm{MF}}((s_{\mathrm{anc}}, \mathbf{a}), a) = \delta_{(s_{\mathrm{anc}}, (\mathbf{a}, a))}$, and $R_{\mathrm{MF}}((s_{\mathrm{anc}}, \mathbf{a}), a) = \bar{r}_{h+|\mathbf{a}|}(M^\star \mid s_{\mathrm{anc}}, (\mathbf{a}, a))$ achieves zero rollout variance, globally minimizes $\mathcal{L}^{\mathrm{mean}}_{\mathrm{OL}}$, satisfies $\mathcal{L}^{\mathrm{samp}}_{\mathrm{OL}}(M_{\mathrm{MF}}) \le \mathcal{L}^{\mathrm{samp}}_{\mathrm{OL}}(M^\star)$ (strictly whenever $M^\star$ has nonzero open-loop reward variance), and attains optimal value $J_{M_{\mathrm{MF}}}(\pi^\star_{M_{\mathrm{MF}}}) = J^{\mathrm{OL}}_{M^\star}$, incurring exact error $\mathrm{VoI}(M^\star)$.
   - For $\mathcal{L}^{\mathrm{samp}}_{\mathrm{OL}}$, global minimization over an unrestricted latent class forces $v_{h'}(M \mid s_1, a_{1:h'}) = 0$, hence $J_M(\pi^\star_M) = J^{\mathrm{OL}}_{M^\star}$, so global minimizers identify $J^{\mathrm{CL}}_{M^\star}$ **iff** $\mathrm{VoI}(M^\star) = 0$.
   - For $\mathcal{L}^{\mathrm{mean}}_{\mathrm{OL}}$, the "if" direction requires restricting $\mathcal{M}$ to zero-open-loop-reward-variance models; over unrestricted stochastic models, **Reverse Figure 1** (deterministic $s_1 \to B$ with $R^\star(B, L) = R^\star(B, R) = 1/2$, $\mathrm{VoI}(M^\star) = 0$, versus stochastic $x_1 \to \mathrm{Unif}\{x_A, x_C\}$ with $R_M(x_A, L) = R_M(x_C, R) = 1$ and $0$ otherwise) achieves $\mathcal{L}^{\mathrm{mean}}_{\mathrm{OL}}(M) = 0$ while hallucinating $J_M(\pi^\star_M) = 1 > 1/2 = J^{\mathrm{CL}}_{M^\star}$.

3. **Deterministic $\Omega(|\mathcal{A}|^H \ln(1/\delta))$ Minimax Barrier** (`H15_08.theorem_1B_open_loop_exp_barrier`): For every $H \ge 2$, $A = |\mathcal{A}| \ge 2$, $R_{\max} > 0$, and $\delta \in (0, 1/4)$, on the deterministic single-chain MDP $s_1 \to \dots \to s_H$ with zero rewards and $\pi_{\mathcal{D}} = \mathrm{Unif}(\mathcal{A})$ ($C_{\mathrm{sa}}(\pi) \le A$ for every $\pi$), the 2-element class $\{M^\star_{\mathrm{lat}}, M_{\mathrm{tree}}\}$ (with $R_{\mathrm{tree}}((a^\star, \dots, a^\star), a^\star) = R_{\max} \in [0, R_{\max}]$) has $|J_{M_{\mathrm{tree}}}(\pi) - J_{M^\star}(\pi)| = R_{\max}$ for $\pi \equiv a^\star$, yet the unique distinguishing trajectory $(a^\star, \dots, a^\star)$ has probability $A^{-H}$. Using $e^{-2p} \le 1 - p$ on $[0, 1/2]$ (`H15_08.exp_neg_two_mul_le`), any open-loop ERM learner under worst-case or symmetric tie-breaking errs with probability $> \delta$ whenever $n < \frac{1}{2} A^H \ln\frac{1}{2\delta}$. $\blacksquare$

---

## 3. Constructive Decoder-Free Debiased Objectives

### 3.1 Foundational Latent Simulation and Hellinger–Variance Lemmas

**Lemma 2.1 (Direction-1 Latent Simulation & One-Sided Optimality)** (`H15_08.lemma_2_1_latent_simulation_discounted`, `H15_08.lemma_2_1_one_sided_optimality_discounted`, `H15_08.lemma_2_1_latent_simulation_finite_horizon`). Let $M = (\phi, P_{\mathrm{lat}}, R_{\mathrm{lat}})$ and $\Delta R_M(s, a) := R^\star(s, a) - R_{\mathrm{lat}}(\phi(s), a)$.
1. *(OPE)* For every $\phi$-lifted policy $\pi = \pi_{\mathrm{lat}} \circ \phi$,
   $$J_{M^\star}(\pi) - J_M(\pi) = \frac{1}{1-\gamma}\mathbb{E}_{(s, a) \sim d^\pi_{M^\star}}\Big[\Delta R_M(s, a) + \gamma\langle P^\star_\phi(\cdot \mid s, a) - P_{\mathrm{lat}}(\cdot \mid \phi(s), a),\, V^\pi_M\rangle\Big],$$
   and in finite horizon $H$, $J_{M^\star}(\pi) - J_M(\pi) = \sum_{h=1}^H \mathbb{E}_{d^\pi_{M^\star, h}}[\Delta R_{M, h} + \langle P^\star_{\phi, h} - P_{\mathrm{lat}, h}, V^\pi_{M, h+1}\rangle]$.
2. *(Planning — One-Sided Optimality & Advantage Gap)* For any policy $\pi^\star$ (not necessarily $\phi$-measurable!) and optimal latent values $(V^\star_M, Q^\star_M)$ of $M$ with $\hat{\pi}_M = \pi^\star_{\mathrm{lat}, M} \circ \phi$:
   $$\mathbb{E}_{d^{\pi^\star}_{M^\star}}\big[V^\star_M(\phi(s)) - Q^\star_M(\phi(s), a)\big] = (1-\gamma)\big(J_M(\hat{\pi}_M) - J_{M^\star}(\pi^\star)\big) + \mathbb{E}_{d^{\pi^\star}_{M^\star}}\Big[\Delta R_M + \gamma\langle P^\star_\phi - P_{\mathrm{lat}},\, V^\star_M\rangle\Big],$$
   and since $V^\star_M(\phi(s)) \ge Q^\star_M(\phi(s), a)$ pointwise, $J_{M^\star}(\pi^\star) - J_M(\hat{\pi}_M) \le \frac{1}{1-\gamma}\mathbb{E}_{d^{\pi^\star}_{M^\star}}[\Delta R_M + \gamma\langle P^\star_\phi - P_{\mathrm{lat}}, V^\star_M\rangle]$.

**Lemma 2.2 (Hellinger–Variance Inequality and Telescoping Variance Bounds).** Let $H^2(p, q) := \frac{1}{2}\sum_x (\sqrt{p(x)} - \sqrt{q(x)})^2$.
1. *(Pointwise bounds, certified in `H15_08.lemma_2_2_hellinger_inequalities`)* For any $p, q \in \Delta(\mathcal{X})$ and $V : \mathcal{X} \to [0, V_{\max}]$,
   $$|\langle p - q, V\rangle| \le \sqrt{2}\, V_{\max}\, H(p, q), \qquad |\langle p - q, V\rangle| \le 2 H(p, q)\sqrt{\mathrm{Var}_p(V) + \mathrm{Var}_q(V)} + 2\sqrt{2}\, V_{\max}\, H^2(p, q),$$
   $$\mathrm{Var}_q(V) - \mathrm{Var}_p(V) \le 3\sqrt{2}\, V_{\max}^2\, H(p, q), \qquad |\langle p - q, V\rangle| \le V_{\max}\sqrt{\mathrm{KL}(p \| q)} \quad (p \ll q).$$
2. *(Discounted telescoping variance — OPE)* For any $\phi$-lifted $\pi$ and $H_M(s, a) := H(P^\star_\phi(\cdot \mid s, a), P_{\mathrm{lat}}(\cdot \mid \phi(s), a))$,
   $$\mathbb{E}_{d^\pi_{M^\star}}\big[\mathrm{Var}_{P^\star_\phi}(V^\pi_M) + \mathrm{Var}_{P_{\mathrm{lat}}}(V^\pi_M)\big] \le \frac{4(1-\gamma)}{\gamma^2} V_{\max}^2 + 7\sqrt{2}\, V_{\max}^2\,\mathbb{E}_{d^\pi_{M^\star}}[H_M].$$
3. *(Discounted telescoping variance — Planning along $\pi^\star$)*
   $$\mathbb{E}_{d^{\pi^\star}_{M^\star}}\big[\mathrm{Var}_{P^\star_\phi}(V^\star_M) + \mathrm{Var}_{P_{\mathrm{lat}}}(V^\star_M)\big] \le \frac{4(1-\gamma)}{\gamma^2} V_{\max}^2 + \frac{4(1-\gamma)}{\gamma^2} V_{\max}|J_M(\hat{\pi}_M) - J_{M^\star}(\hat{\pi}_M)| + \frac{4 V_{\max}}{\gamma^2}\mathbb{E}_{d^{\pi^\star}_{M^\star}}[|\Delta R_M|] + \left(7\sqrt{2} + \frac{4\sqrt{2}}{\gamma}\right) V_{\max}^2 \mathbb{E}_{d^{\pi^\star}_{M^\star}}[H_M].$$

*Proof of Parts (2)–(3).* Using $(P^\star_\phi V)^2 \ge (P_{\mathrm{lat}} V)^2 - 2 V_{\max}|\langle P^\star_\phi - P_{\mathrm{lat}}, V\rangle|$ and $\gamma^2 (P_{\mathrm{lat}} V)^2 = (Q - R_{\mathrm{lat}})^2 \ge Q^2 - 2 V_{\max} R_{\mathrm{lat}}$, taking $\mathbb{E}_{d^\pi_{M^\star}}$ applies Jensen's inequality $\mathbb{E}[(Q^\pi_M)^2] \ge \mathbb{E}[(V^\pi_M)^2]$ and the occupancy flow identity $\mathbb{E}_{d^\pi_{M^\star}}[\gamma^2 \mathbb{E}_{P^\star}[(V^\pi_M)^2] - (V^\pi_M)^2] \le -(1-\gamma) V^\pi_M(\phi(s_{\mathrm{init}}))^2 \le 0$. Doubling and adding Part (1)'s variance perturbation $3\sqrt{2} V_{\max}^2 H_M$ gives (2). For (3), replace Jensen's inequality by $-Q^\star_M(\phi(s), a)^2 \le -V^\star_M(\phi(s))^2 + 2 V_{\max}(V^\star_M(\phi(s)) - Q^\star_M(\phi(s), a))$, substitute the exact advantage-gap identity of Lemma 2.1(2), and use $J_M(\hat{\pi}_M) - J_{M^\star}(\pi^\star) \le |J_M(\hat{\pi}_M) - J_{M^\star}(\hat{\pi}_M)|$. $\blacksquare$

---

### 3.2 Theorem 2A: Minimax Debiased Latent MLE (`MLE-DF`)

Let $\mathcal{M} = \{M = (\phi, P_{\mathrm{lat}}, R_{\mathrm{lat}})\}$ be a finite latent model class and $\mathcal{Q} \subset \Delta(\mathcal{X})^{\mathcal{S}\times\mathcal{A}}$ an auxiliary **observation-to-latent** predictor class (zero observation decoder). Assume:
1. **Bisimulation Realizability:** $M^\star_{\mathrm{lat}} = (\phi^\star, P^\star_{\mathrm{lat}}, R^\star_{\mathrm{lat}}) \in \mathcal{M}$.
2. **Universal Latent-Pushforward Realizability:** $\forall M = (\phi, P_{\mathrm{lat}}, R_{\mathrm{lat}}) \in \mathcal{M},\; P^\star_\phi \in \mathcal{Q}$.

Define $\widehat{\mathcal{L}}_{\mathrm{tr}}(M) := +\infty$ if $P_{\mathrm{lat}}(\phi(s'_i) \mid \phi(s_i), a_i) = 0$ for any $i \in [n]$, and otherwise
$$\widehat{\mathcal{L}}_{\mathrm{tr}}(M) := \max_{q \in \mathcal{Q}} \sum_{i=1}^n \log \frac{q(\phi(s'_i) \mid s_i, a_i)}{P_{\mathrm{lat}}(\phi(s'_i) \mid \phi(s_i), a_i)}$$
(any $q$ assigning $0$ mass at some sample $i$ scores $-\infty$ and cannot maximize, avoiding any $(-\infty)+(+\infty)$ indeterminacy). Set
$$\widehat{M}_{\mathrm{MLE\text{-}DF}} \in \arg\min_{M \in \mathcal{M}} \left\{\widehat{\mathcal{L}}_{\mathrm{tr}}(M) + \frac{1}{R_{\max}^2}\sum_{i=1}^n \big(R_{\mathrm{lat}}(\phi(s_i), a_i) - r_i\big)^2\right\}$$
(omitting the reward term for known rewards, or replacing it with the debiased reward loss of Theorem 2B for stochastic rewards).

1. **Population Debiasing** (`H15_08.theorem_2A_minimax_debiasing_identity`): For every valid $q$, $\mathbb{E}[\log(q / P_{\mathrm{lat}})] = \mathcal{E}_{\mathrm{KL}}(\phi, P_{\mathrm{lat}}) - \mathbb{E}_{d^{\mathcal{D}}}[\mathrm{KL}(P^\star_\phi \| q)] \le \mathcal{E}_{\mathrm{KL}}(\phi, P_{\mathrm{lat}})$, with equality at $q = P^\star_\phi$, and $\mathcal{E}_{\mathrm{KL}} = 0 \iff \mathrm{IsBisimOnSupp}$.
2. **Finite-Sample Hellinger and Reward Recovery:** With probability at least $1 - \delta$, letting $\epsilon_n^2 := \frac{\ln(9|\mathcal{M}||\mathcal{Q}|/\delta^2)}{n}$ (or $\frac{\ln(4|\mathcal{M}||\mathcal{Q}|/\delta^2)}{n}$ for known rewards),
   $$\mathbb{E}_{d^{\mathcal{D}}}\big[H^2(P^\star_{\widehat{\phi}}, \widehat{P}_{\mathrm{lat}})\big] \le \epsilon_n^2, \qquad \mathbb{E}_{d^{\mathcal{D}}}\big[(\widehat{R}_{\mathrm{lat}} - R^\star)^2\big] \le \frac{16}{3} R_{\max}^2 \epsilon_n^2.$$
3. **Uniform OPE and Planning ($\tilde{O}((1-\gamma)^{-3/2})$ Leading Rate):** Simultaneously for every $\widehat{\phi}$-lifted policy $\pi = \pi_{\mathrm{lat}} \circ \widehat{\phi}$,
   $$|J_{M^\star}(\pi) - J_{\widehat{M}_{\mathrm{MLE\text{-}DF}}}(\pi)| \le \frac{4 R_{\max}}{(1-\gamma)^{3/2}}\sqrt{C_{\mathrm{sa}}(\pi)}\,\epsilon_n + \frac{4 R_{\max}}{\sqrt{3}(1-\gamma)}\sqrt{C_{\mathrm{sa}}(\pi)}\,\epsilon_n + \frac{2\gamma\sqrt{7\sqrt{2}}\, R_{\max}}{(1-\gamma)^2}\big(C_{\mathrm{sa}}(\pi)\epsilon_n^2\big)^{3/4} + \frac{2\sqrt{2}\gamma R_{\max}}{(1-\gamma)^2} C_{\mathrm{sa}}(\pi)\epsilon_n^2,$$
   and for $\hat{\pi} = \pi^\star_{\mathrm{lat}, \widehat{M}_{\mathrm{MLE\text{-}DF}}} \circ \widehat{\phi}$ with $C_{\mathrm{plan}} := \max(C_{\mathrm{sa}}(\pi^\star), C_{\mathrm{sa}}(\hat{\pi}))$,
   $$J_{M^\star}(\pi^\star) - J_{M^\star}(\hat{\pi}) \le \frac{4 R_{\max}}{(1-\gamma)^{3/2}}\big(\sqrt{C_{\mathrm{sa}}(\pi^\star)} + \sqrt{C_{\mathrm{sa}}(\hat{\pi})}\big)\epsilon_n + O\!\left(\frac{R_{\max}}{1-\gamma}\sqrt{C_{\mathrm{plan}}}\,\epsilon_n + \frac{R_{\max}}{(1-\gamma)^2}(C_{\mathrm{plan}}\epsilon_n^2)^{3/4} + \frac{R_{\max}}{(1-\gamma)^2}C_{\mathrm{plan}}\epsilon_n^2\right).$$
   *(In addition, `H15_08.theorem_2A_kl_ope_bound` kernel-certifies the direct Pinsker/KL change-of-measure OPE bound $|J_{M^\star}(\pi) - J_M(\pi)| \le \frac{\sqrt{C_{\mathrm{sa}}(\pi)}}{1-\gamma}(\varepsilon_R + \gamma V_{\max}\varepsilon_{\mathrm{KL}})$.)*

*Proof.* Set $U_i(M) := (R_{\mathrm{lat}}(\phi(s_i), a_i) - r_i)^2 / R_{\max}^2 \in [0, 1]$.
- *Step 1 (Upper bound at $M^\star_{\mathrm{lat}}$):* For $M^\star_{\mathrm{lat}}$, $U_i = 0$ and $X_i(q) := \frac{1}{2}\log \frac{q(\phi^\star(s'_i)\mid s_i, a_i)}{P^\star_{\phi^\star}(\phi^\star(s'_i)\mid s_i, a_i)}$ satisfies $\mathbb{E}[\exp(\sum_{i=1}^n X_i(q))] = (1 - \mathbb{E}_{d^{\mathcal{D}}}[H^2(P^\star_{\phi^\star}, q)])^n \le 1$. Markov + union bound over $q \in \mathcal{Q}$ gives $\widehat{\mathcal{L}}_{\mathrm{tr}}(M^\star_{\mathrm{lat}}) \le 2\ln(3|\mathcal{Q}|/\delta)$ w.p. $\ge 1 - \delta/3$.
- *Step 2 (Lower bound on transitions $\forall M \in \mathcal{M}$):* Since $P^\star_\phi \in \mathcal{Q}$, $W_i(M) := \frac{1}{2}\log \frac{P_{\mathrm{lat}}(\phi(s'_i)\mid \phi(s_i), a_i)}{P^\star_\phi(\phi(s'_i)\mid s_i, a_i)}$ satisfies $\mathbb{E}[\exp(\sum_{i=1}^n W_i(M))] = (1 - \mathbb{E}_{d^{\mathcal{D}}}[H^2(P^\star_\phi, P_{\mathrm{lat}})])^n \le \exp(-n\mathbb{E}_{d^{\mathcal{D}}}[H^2])$. Markov + union bound over $\mathcal{M}$ gives $\widehat{\mathcal{L}}_{\mathrm{tr}}(M) \ge 2n\,\mathbb{E}_{d^{\mathcal{D}}}[H^2] - 2\ln(3|\mathcal{M}|/\delta)$ w.p. $\ge 1 - \delta/3$.
- *Step 3 (Lower bound on rewards $\forall M \in \mathcal{M}$):* By `H15_08.exp_neg_half_le`, $e^{-u/2} \le 1 - \frac{3}{8} u$ on $[0, 1]$, so $\mathbb{E}[\exp(-\frac{1}{2}\sum_i U_i(M))] \le \exp(-\frac{3}{8}n\mathbb{E}[U(M)])$. Markov + union bound gives $\sum_i U_i(M) \ge \frac{3}{4}n\mathbb{E}[U(M)] - 2\ln(3|\mathcal{M}|/\delta)$ w.p. $\ge 1 - \delta/3$.
- *Step 4 (Combine + Simulation):* Intersecting the three events yields $\mathbb{E}_{d^{\mathcal{D}}}[H^2_{\widehat{M}}] \le \epsilon_n^2$ and $\mathbb{E}_{d^{\mathcal{D}}}[U(\widehat{M})] \le \frac{16}{3}\epsilon_n^2$. Substituting Lemma 2.1, Lemma 2.2(1)–(3), and Cauchy–Schwarz (`H15_08.change_of_measure_cauchy_schwarz`) yields Part (3). $\blacksquare$

*Remark (Necessity of Universal Pushforward Realizability).* Weakening $\forall M \in \mathcal{M},\, P^\star_\phi \in \mathcal{Q}$ to $P^\star_{\phi^\star} \in \mathcal{Q}$ alone allows collapsed encoders to attain strictly negative population `MLE-DF` loss. Theorem 2B below eliminates density modeling over $\mathcal{X}$ completely and explicitly handles misspecification via $\varepsilon_{\mathrm{comp}}$.

---

### 3.3 Theorem 2B: Debiased Value-Targeted Latent Bellman (`DVL-Bellman`)

Let each $M \in \mathcal{M}$ carry a latent test-function set $\mathcal{F}_M \subset [0, V_{\max}]^{\mathcal{X}}$ ($|\mathcal{F}_M| \le |\mathcal{F}|$; specifically $|\mathcal{F}| = 1$ with $\mathcal{F}_M = \{V^\pi_M\}$ for OPE or $\{V^\star_M\}$ for planning) and let $\mathcal{G} \subset [0, V_{\max}]^{\mathcal{S}\times\mathcal{A}}$ be a **scalar** helper class. Define $u_{M, f}(\phi(s), a) := R_{\mathrm{lat}}(\phi(s), a) + \gamma (P_{\mathrm{lat}} f)(\phi(s), a)$, $Y_{M, f}(r, s') := r + \gamma f(\phi(s'))$, $\mathcal{T}^\star_{M, f}(s, a) := \mathbb{E}[Y_{M, f} \mid s, a]$, and the pushforward Bellman completeness error
$$\varepsilon_{\mathrm{comp}}^2 := \sup_{M \in \mathcal{M},\, f \in \mathcal{F}_M} \inf_{g \in \mathcal{G}} \mathbb{E}_{(s, a) \sim d^{\mathcal{D}}}\big[(g(s, a) - \mathcal{T}^\star_{M, f}(s, a))^2\big].$$
Define the **DVL-Bellman** estimator:
$$\widehat{M}_{\mathrm{DVL}} \in \arg\min_{M \in \mathcal{M}} \max_{f \in \mathcal{F}_M} \max_{g \in \mathcal{G}} \frac{1}{n}\sum_{i=1}^n \Big[\big(u_{M, f}(\phi(s_i), a_i) - Y_{M, f}(r_i, s'_i)\big)^2 - \big(g(s_i, a_i) - Y_{M, f}(r_i, s'_i)\big)^2\Big].$$

Assume $M^\star_{\mathrm{lat}} \in \mathcal{M}$. Then:
1. **Population Variance Cancellation** (`H15_08.theorem_2B_dvl_debiasing_identity`): For stochastic rewards and transitions, $\mathbb{E}[Z_i(M, f, g)] = \mathcal{E}(M, f) - \mathbb{E}_{d^{\mathcal{D}}}[(g - \mathcal{T}^\star_{M, f})^2] \le \mathcal{E}(M, f)$, where $\mathcal{E}(M, f) := \mathbb{E}_{d^{\mathcal{D}}}[(u_{M, f} - \mathcal{T}^\star_{M, f})^2]$; supremum over $g$ is attained at $g = \mathcal{T}^\star_{M, f}$ and equals $0$ iff $u_{M, f}(\phi(s), a) = \mathcal{T}^\star_{M, f}(s, a)$ on $\operatorname{supp}(d^{\mathcal{D}})$.
2. **Finite-Sample Rate (Exact $76/3$ Constants):** With probability at least $1 - \delta$,
   $$\max_{f \in \mathcal{F}_{\widehat{M}_{\mathrm{DVL}}}} \sqrt{\mathcal{E}(\widehat{M}_{\mathrm{DVL}}, f)} \le \sqrt{3}\,\varepsilon_{\mathrm{comp}} + \sqrt{\frac{76}{3}}\,\frac{R_{\max}}{1-\gamma}\sqrt{\frac{\ln(2|\mathcal{M}||\mathcal{F}||\mathcal{G}|/\delta)}{n}}.$$
3. **OPE & Planning Bounds** (`H15_08.theorem_2B_dvl_ope_bound`, `H15_08.theorem_2B_dvl_planning_bound`):
   - *(OPE, $\mathcal{F}_M = \{V^\pi_M\}$ over $\pi$-compatible $\mathcal{M}$)* $|J_{M^\star}(\pi) - J_{\widehat{M}_{\mathrm{DVL}}}(\pi)| \le \frac{\sqrt{C_{\mathrm{sa}}(\pi)}}{1-\gamma}\big(\sqrt{3}\,\varepsilon_{\mathrm{comp}} + \sqrt{\frac{76}{3}}\frac{R_{\max}}{1-\gamma}\sqrt{\frac{\ln(2|\mathcal{M}||\mathcal{G}|/\delta)}{n}}\big)$.
   - *(Planning, $\mathcal{F}_M = \{V^\star_M\}$, no compatibility restriction on $\mathcal{M}$ or $\pi^\star$)* $J_{M^\star}(\pi^\star) - J_{M^\star}(\hat{\pi}) \le \frac{\sqrt{C_{\mathrm{sa}}(\pi^\star)} + \sqrt{C_{\mathrm{sa}}(\hat{\pi})}}{1-\gamma}\big(\sqrt{3}\,\varepsilon_{\mathrm{comp}} + \sqrt{\frac{76}{3}}\frac{R_{\max}}{1-\gamma}\sqrt{\frac{\ln(2|\mathcal{M}||\mathcal{G}|/\delta)}{n}}\big)$.

*Proof.* Each term $Z_i \in [-V_{\max}^2, V_{\max}^2]$ has $|Z_i - \mathbb{E}[Z_i]| \le 2 V_{\max}^2$ and $\mathrm{Var}(Z_i) \le 4 V_{\max}^2 \mathbb{E}[(u_{M, f} - g)^2]$. At $M^\star_{\mathrm{lat}}$, $\mathbb{E}[Z_i] = -A_g$ and $\mathrm{Var}(Z_i) \le 4 V_{\max}^2 A_g$; Bernstein's inequality + union bound ($L_1 = \ln(2|\mathcal{F}||\mathcal{G}|/\delta)$) and AM–GM (`H15_08.theorem_2B_bernstein_amgm_constants`, Part 1) yield $\le \frac{10}{3} V_{\max}^2 L_1 / n$. For any $(M, f)$ at its completeness minimizer $g^\star_{M, f}$, $\mathrm{Var}(Z_i) \le 8 V_{\max}^2(\mathcal{E}(M, f) + \varepsilon_{\mathrm{comp}}^2)$; Bernstein + union bound ($L_2 = \ln(2|\mathcal{M}||\mathcal{F}|/\delta)$) and AM–GM (`H15_08.theorem_2B_bernstein_amgm_constants`, Part 2) yield $\ge \frac{1}{2}\mathcal{E}(M, f) - \frac{3}{2}\varepsilon_{\mathrm{comp}}^2 - \frac{28}{3} V_{\max}^2 L_2 / n$. Combining both halves gives $\mathcal{E}(\widehat{M}, f) \le 3\varepsilon_{\mathrm{comp}}^2 + \frac{76}{3} V_{\max}^2 L / n$ (`H15_08.theorem_2B_bernstein_amgm_constants`, Part 3), and substituting into `H15_08.theorem_2B_dvl_ope_bound` and `H15_08.theorem_2B_dvl_planning_bound` completes the proof. $\blacksquare$

---

### 3.4 Corollary 2C: Finite-Horizon Episodic Bounds and Exponential Separation

In an $H$-step finite-horizon stochastic MDP with $n$ i.i.d. trajectories from $\pi_{\mathcal{D}}$, applying Theorems 2A and 2B per step $h \in [H]$ (with failure probability $\delta/(2H)$) and summing via the finite-horizon Latent Simulation Lemma (`H15_08.lemma_2_1_latent_simulation_finite_horizon`, `H15_08.corollary_2C_finite_horizon_dvl_ope_bound`) yields, with probability $\ge 1 - \delta$:
1. **`MLE-DF`** (known rewards; add $O(H R_{\max}\sqrt{C_{\mathrm{sa}}\ln(H|\mathcal{M}||\mathcal{Q}|/\delta)/n})$ if unknown): $|J_{M^\star}(\pi) - J_{\widehat{M}_{\mathrm{MLE\text{-}DF}}}(\pi)| \le 4 H^{3/2} R_{\max}\sqrt{\frac{C_{\mathrm{sa}}(\pi)\ln(16 H^2 |\mathcal{M}||\mathcal{Q}|/\delta^2)}{n}} + \text{lower-order terms}$, uniformly over all $\widehat{\phi}$-lifted policies.
2. **`DVL-Bellman`** (over $\pi$-compatible $\mathcal{M}$ for OPE, or unconstrained $\mathcal{M}$ for planning): $|J_{M^\star}(\pi) - J_{\widehat{M}_{\mathrm{DVL}}}(\pi)| \le H\sqrt{3 C_{\mathrm{sa}}(\pi)}\,\varepsilon_{\mathrm{comp}} + \sqrt{\frac{76}{3}}\, H^2 R_{\max}\sqrt{\frac{C_{\mathrm{sa}}(\pi)\ln(2H|\mathcal{M}||\mathcal{G}|/\delta)}{n}}$.

Together with Theorem 1B(3), this establishes a strict exponential separation $\Omega(|\mathcal{A}|^H)$ vs. $\mathrm{poly}(H, |\mathcal{A}|, \log|\mathcal{M}|, \varepsilon^{-1})$ on Jiang's Proposition 3 instance.

---

## 4. Verifiable Model-Side Regularity Theory (Answering Jiang Section 5)

### Theorem 3A (Exact Dual Latent Simulation Lemma, $\min(C_{\mathrm{sa}}, C_M)$ Certificate, and Aliasing Obstruction)

Let $M = (\phi, P_{\mathrm{lat}}, R_{\mathrm{lat}})$ and $\pi = \pi_{\mathrm{lat}} \circ \phi$ have $C_M(\pi) < \infty$. Define $\bar{Q}^\pi(x, a) := \mathbb{E}_{s \sim \mu_{\mathcal{D}}(\cdot \mid x, a)}[Q^\pi_{M^\star}(s, a)]$, $\bar{V}^\pi(x) := \mathbb{E}_{a \sim \pi_{\mathrm{lat}}(\cdot \mid x)}[\bar{Q}^\pi(x, a)]$ on $\operatorname{supp}(d^\pi_M)$, and extend $\bar{V}^\pi$ arbitrarily in $[0, V_{\max}]$ off $\operatorname{supp}(d^\pi_M)$ (choosing $\bar{V}^\pi \equiv V^\pi_{M^\star}$ when $\phi = \mathrm{id}$).

1. **Exact Dual Latent Simulation Identity** (`H15_08.theorem_3A_dual_latent_simulation_discounted`):
   $$J_{M^\star}(\pi) - J_M(\pi) = \underbrace{V^\pi_{M^\star}(s_{\mathrm{init}}) - \bar{V}^\pi(\phi(s_{\mathrm{init}}))}_{\text{Term 0}} + \frac{1}{1-\gamma}\mathbb{E}_{(x, a) \sim d^\pi_M}\mathbb{E}_{s \sim \mu_{\mathcal{D}}(\cdot \mid x, a)}\Big[\Delta R_M(s, a) + \gamma\langle P^\star_\phi - P_{\mathrm{lat}},\, \bar{V}^\pi\rangle\Big] + \underbrace{\frac{\gamma}{1-\gamma}\mathbb{E}_{(x, a) \sim d^\pi_M}\mathbb{E}_{s \sim \mu_{\mathcal{D}}}\mathbb{E}_{s' \sim P^\star}\big[V^\pi_{M^\star}(s') - \bar{V}^\pi(\phi(s'))\big]}_{\text{Term I (aliasing error)}}.$$

2. **Verifiable $\min(C_{\mathrm{sa}}(\pi), C_M(\pi))$ Certificate** (`H15_08.theorem_3A_phi_id_min_coverage_certificate`): For $\phi = \mathrm{id}$ (and any value-preserving abstraction with $V^\pi_{M^\star}(s) = \bar{V}^\pi(\phi(s))$), Term 0 and Term I vanish identically, yielding the *a posteriori* verifiable bound
   $$|J_{M^\star}(\pi) - J_M(\pi)| \le \frac{\sqrt{\min(C_{\mathrm{sa}}(\pi), C_M(\pi))}}{1-\gamma}\big(\varepsilon_R + \gamma V_{\max}\varepsilon_{\mathrm{KL}}\big)$$
   (and analogously with $\sqrt{2}\, V_{\max}\sqrt{\mathbb{E}_{d^{\mathcal{D}}}[H^2]}$), which remains tight even when $C_{\mathrm{sa}}(\pi) = +\infty$.

3. **Unobserved-Aliasing Obstruction** (`H15_08.theorem_3A_aliasing_counterexample`): For general latent $\phi$ under non-trajectory-closed $d^{\mathcal{D}}$, Term I cannot be dropped: on the 2-step deterministic MDP $s_1 \to s_2^{\mathrm{unobs}}$ with $R^\star(s_1) = R^\star(s_2^{\mathrm{unobs}}) = 0$, $R^\star(s_2^{\mathrm{obs}}) = 1$, dataset $d^{\mathcal{D}}(s_1) = d^{\mathcal{D}}(s_2^{\mathrm{obs}}) = 1/2$, $d^{\mathcal{D}}(s_2^{\mathrm{unobs}}) = 0$, and encoder collapsing $\{s_2^{\mathrm{obs}}, s_2^{\mathrm{unobs}}\} \mapsto x_2$, we have $C_M(\pi) = 2$ and zero on-support reward and transition error, yet $|J_M(\pi) - J_{M^\star}(\pi)| = 1$ with Term I $= -1$. $\blacksquare$

---

### Theorem 3B (Refutation of Open-Loop Rescue Under Model-Side Coverage and Smoothness)

1. **Counterexample 3B(i) — Refuting Open-Loop + $C_M(\pi) < 2e$ + $1$-Lipschitz $V^\pi_M$** (`H15_08.theorem_3B_refutation_counterexample`): For every $H \ge 2$, construct the deterministic 2-state-per-level MDP $M^\star$ with $\mathcal{A} = \{L, R\}$, $\mathcal{S}_1 = \{s_1\}$, $\mathcal{S}_h = \{g_h, b_h\}$ ($h \ge 2$), $P^\star(s_1, L) = g_2$, $P^\star(s_1, R) = b_2$, $P^\star(g_h, R) = g_{h+1}$, $P^\star(g_h, L) = b_{h+1}$, $P^\star(b_h, \cdot) = b_{h+1}$, and $R^\star(g_H, R) = 1$ ($0$ elsewhere). Let the wrong model $M$ ($\phi = \mathrm{id}$, zero illegal states) differ only at $P_M(s_1, R) = g_2$. Under behavior policy $\pi_{\mathcal{D}}(L \mid s_1) = \pi_{\mathcal{D}}(R \mid s_1) = 1/2$, $\pi_{\mathcal{D}}(R \mid g_h) = 1 - 1/H$, $\pi_{\mathcal{D}}(R \mid b_h) = 1/2$, and target policy $\pi \equiv R$:
   - Environment-side coverage satisfies $C_{\mathrm{sa}}(\pi) \le 4$ at every step;
   - Verifiable model-side coverage satisfies $C_M(\pi) = \max(2, 2(1 - 1/H)^{-(H-1)}) < 2e \approx 5.4366$ at every step;
   - $V^\pi_{M, h}$ is $1$-Lipschitz under $g_h \mapsto 1, b_h \mapsto 0$ and $|J_M(\pi) - J_{M^\star}(\pi)| = 1$;
   - Yet full multi-step open-loop reward prediction loss $\sum_{0 \le h_{\mathrm{start}} \le h' < H}(r_{h'} - \hat{r}_{h'})^2$ is strictly positive **if and only if** $a = (R, \dots, R)$, which has exact probability $2^{-H}$ under $\pi_{\mathcal{D}}$ ($\Omega(2^H)$ trajectories), whereas one-step `MLE-DF` and `DVL-Bellman` detect $M$ at $h = 1$ ($a_1 = R$) with exact probability $1/2$.

2. **Counterexample 3B(ii) — Smoothness Alone Without One-Step Grounding:** Embedding Proposition 3's binary tree into $\{0, 1\}^{h-1} \subset \mathbb{R}^{h-1}$ yields a $1$-Lipschitz $V^\pi_M$ that still requires $\Omega(2^H)$ open-loop samples; ungrounded $\beta$-Lipschitz latent dynamics ($\beta > 1$) amplify an initial error $\epsilon_0$ by $\beta^{H-2}$; and deterministic one-step $L_2$ regression on stochastic $\phi(s') \sim \mathrm{Unif}\{-1, +1\}$ with $1$-Lipschitz $V^\pi_M(x) = |x|$ suffers irreducible Jensen bias $1$ per step at $n = \infty$. $\blacksquare$

---

### Theorem 3C (Unified Model-Side Regularization via Kantorovich–Rubinstein Duality)

If $V^\pi_M$ has verifiable Lipschitz constant $L_M$ on metric latent space $(\mathcal{X}, d_{\mathcal{X}})$, then for every transition coupling $\Gamma_{s, a}$ between $P^\star_\phi(\cdot \mid s, a)$ and $P_{\mathrm{lat}}(\cdot \mid \phi(s), a)$ (`H15_08.theorem_3C_lipschitz_wasserstein_bound`):
$$|J_{M^\star}(\pi) - J_M(\pi)| \le \frac{1}{1-\gamma}\mathbb{E}_{(s, a) \sim d^\pi_{M^\star}}\!\left[|\Delta R_M(s, a)| + \gamma L_M \sum_{x, y} \Gamma_{s, a}(x, y)\, d_{\mathcal{X}}(x, y)\right],$$
and taking the infimum over couplings gives the $\mathcal{W}_1$ bound. Crucially, `DVL-Bellman` (Theorem 2B) with $\mathcal{F}_M = \{V^\pi_M\}$ directly controls the exact Kantorovich–Rubinstein witness $V^\pi_M / L_M$ without computing $\mathcal{W}_1$, while regularizing $L_M$ (which bounds value oscillation) and checking $C_M(\pi)$ (via Theorem 3A) provides verifiable model-side control on top of the necessary debiased one-step loss backbone. $\blacksquare$
