# Observation-predictive estimation can beat scalar value-targeted feedback

## Abstract

Consider episodic model-based learning in which a successor state's identity is used to evaluate a value target and subsequent planning uses the resulting regression statistics. We exhibit realizable families of finite MDPs on which transition estimation from full observations has strictly smaller minimax regret than this scalar-feedback protocol. In a horizon-four rank-two block MDP, optimistic maximum likelihood (OMLE) incurs at most $1/4$ regret with a deterministic observation and $O((d+\ln K)/(1-2p)^2)$ with binary symmetric noise, whereas the scalar protocol incurs $\Omega(\min\{K,\sqrt{2^dK}\})$. In a fixed $(d+1)$-basis linear mixture, observation moments on the simplex and full-trajectory OMLE on its one-sparse subclass give $O(\sqrt{K\ln(dK)})$ regret versus $\Omega(\min\{K,\sqrt{dK}\})$ for scalar value targets. For one adaptive $m$-valued observation per episode, the sparse linear-mixture lower bound extends to $\Omega(\min\{K,\sqrt{dK/\ln m}\})$.

A forced transition after the observation leads to a singleton decision state. This yields a pathwise correspondence with the value-regression statistics in Ayoub et al.'s Algorithms 1 and 3 when planning and tie breaking use those statistics and the current state. It also puts the separating regression queries at a decision state reachable in every model. The comparison refutes the no-advantage claim under the information-discarding interpretation in FRL-773. [Verification scope](review/scope.md)

## 1. Setup and information protocols

Fix a known family of finite, layered MDPs with known deterministic rewards in $[0,1]$, a common start state, and horizon $H$. A single transition model $P^*$ from the family governs every episode. Expected regret is the sum of the optimal start-state values minus expected realized rewards. In these examples it is a sum of expected arm gaps. A layered model is time-homogeneous on stage-labeled states. Forced moves have singleton feasible action sets.

Write $V^*_{P,h}$ for the optimal value under candidate model $P$ at stage $h$, with $V^*_{P,H+1}=0$. A predictor for a scalar next-state target $v$ is $\langle P_h(\cdot\mid s,a),v\rangle$ and its response is $v(s')$. The VTR regression class consists of these predictors over candidate models with queries $(s,a,v)$ for $v\in\mathcal V_{h+1}=\{V^*_{P',h+1}:P'\in\mathcal P\}$. A query is $\eta$-independent of its predecessors if two predictors differ there by more than $\eta$ but the Euclidean norm of their differences on the predecessors is at most $\eta$. We test independence at **every** position, including the first, against the empty prefix. The $\varepsilon$-Eluder dimension in this convention is the maximum such sequence length at a common scale $\eta\ge\varepsilon$. The literal printed convention in Ayoub et al. tests only positions $t\ge2$. We give both values below.

- **Observation-predictive learners** fit transition laws or moments from raw successor states and choose policies by planning in candidate models or maximizing estimated arm means.
- **Scalar value-targeted feedback** permits optimal value targets, their linear combinations, and optimistic value targets from planning over eligible models. The learner receives the scalar response and can evaluate the predictor for every candidate using the observed current state. Targets and model selection, including model ties, are chosen from the resulting regression data, prior actions and rewards, and independent randomization. Target choice may use the past reduced record, even within an episode. The learner may use the current state to evaluate the preselected regression predictor and execute its current-state policy, including action ties. In the witnesses, the informative raw state occurs as current state only at a forced move, where every candidate's predictor is independent of its identity.
- **Adaptive $m$-valued feedback** permits one map $v_k$ from the first random observation to at most $m$ labels. It is chosen before the observation in episode $k$ from earlier eligible feedback and the learner's randomness. The decision may depend on the label. The alphabet bound applies to the joint output if there are multiple queries of the same observation. A real-valued scalar can be injective on a finite cube and thereby transmit the entire observation.

### 1.1 The forced transition and the transcript

Both families have a three-stage description $s_0\to X\to B$, where the first move is forced, an arm $A$ is chosen at $X$, and $B\in\{0,1\}$ is the terminal state and its known reward. Given $A=a$, $B$ has law $\mathrm{Ber}(q_P(a))$ independently of $X$. The horizon-four version used for the separation is
$$
 s_0 \;\xrightarrow{\;\mathrm{forced}\;}\; X
 \;\xrightarrow{\;\mathrm{forced}\;}\; z
 \;\xrightarrow{\;A\;}\; B .
$$
Here all nonterminal rewards vanish and the second kernel is $\delta_z$ under every model. Thus $V^*_{P,2}(x)=V^*_{P,3}(z)=\max_a q_P(a)$ for all $x$. In fact, evaluating any fixed Markov policy in any candidate also gives a constant at the observation layer. The same constancy holds for the optimistic value targets specified above. In the linear mixture, put $\delta_z$ in every basis kernel. Realizability and arm gaps are preserved.

Fix the past eligible data and the random seed. At the first transition the target is constant across $X$, so every candidate's predicted value and the scalar response coincide. At the forced transition the predictor and response both equal the chosen target at $z$. At the arm transition the input is $(z,A)$ and the response is a function of $B$. The final transition, if included, has zero continuation value. Thus the per-model squared losses in Algorithm 1 are determined by the reduced history. This also holds for the candidate-versus-fitted-model prediction differences used in its confidence set. In Algorithm 3 each coordinate of the feature is one candidate basis kernel's expected value. The first two feature vectors are constant multiples of the all-ones vector, and the responses are the corresponding constants. The arm feature and response only depend on $(z,A,B)$. The matrix, vector and planning scores are therefore determined by the reduced history. With tie rules based on these data and the current state, induction over episodes gives arm choices depending only on the past reduced history and any permitted current label.

In the adaptive-probe case the conditional law of each record, given the seed and reduced history, has the form
$$
 (v_k)_\#P_1(y)\,\kappa_k(a\mid y,\text{history})\,\mathrm{Ber}_{q_P(a)}(b).
$$
For constant value targets the channel has one label. The action kernel at a matched history is common across models and contributes zero conditional KL. This compares reduced records, including when two keys have disjoint raw supports. For every seed the lower bounds below apply to the mean regret over the same finite list of alternatives. Integrating over the seed preserves that mean lower bound, and therefore the worst-case lower bound for a randomized learner.

### 1.2 Relationship to the original conjecture

The June 2020 preprint, §4, conjectures a small or zero worst-case regret advantage from predicting future observations. It leaves the competing algorithm classes implicit. Algorithm 1 describes a scalar regression objective and executes a greedy action on the observed current state. A rule using raw history for model selection or tie breaking, or allowing raw-state-dependent target selection outside the eligible data, has an additional information channel. For instance, in the three-stage deterministic lock a policy using the current state as context can play $A=X$ and incur zero regret. In the reset version a history-dependent policy can still remember $X$ and play it. The forced transition establishes the reduction for current-state policies based on the regression statistics, including UCRL-VTR with ties resolved from eligible data. For the greedy implementations with un-clipped action scores and a common action set, the forced moves can equivalently use identical transition rows and a known immediate reward bonus for the designated move. Optimal and greedy returns then all receive the same bonus. [Ayoub et al., arXiv v1, §§2–4 and Appendix C](https://arxiv.org/pdf/2006.01107v1)

### 1.3 Full-trajectory likelihood with adaptive actions

Write $D_P$ for the law of $X$ under $P$ and define the cumulative environmental log-likelihood
$$
 \ell_n(P)=\sum_{k\le n}\left[\ln D_P(X_k)+\ln\mathrm{Ber}_{q_P(A_k)}(B_k)\right].
$$
The reset contributes a factor of one. The action factors cancel in the likelihood ratio, even for arms selected using $X_k$. Given the past and $X_k,A_k$, the outcome factor of the square-root likelihood ratio has conditional expectation equal to the Bernoulli affinity, at most one. Integrating over the arm and $X_k$ then bounds the conditional expectation of the full episode factor by $1-H^2(D_P,D_{P^*})$, where $H^2(p,q)=1-\sum_x\sqrt{p(x)q(x)}$. Iteration shows that the expectation of the exponential of
$$
 \tfrac12(\ell_n(P)-\ell_n(P^*))+nH^2(D_P,D_{P^*})
$$
is at most one for each fixed $P$ with finite log-likelihood ratio on the realized support. The noisy-lock and sparse-mixture uses below have strictly positive probabilities on their random transitions. A union bound makes this expression at most $\ln(K|\mathcal N|/\delta)$ simultaneously over $P\in\mathcal N$ and $1\le n\le K$, with probability at least $1-\delta$, for any finite $\mathcal N$. Each application below extends the event from a finite grid to all candidates before substituting the data-selected models.

## 2. Elementary Information-Theoretic and Walsh–Fourier Lemmas

We derive the auxiliary information and Fourier inequalities used in the lower bounds.

### Lemma 1 (Exact Binary KL Bounds)
Let $\mathrm{KL}(Q \| P) = \sum_x Q(x) \ln \frac{Q(x)}{P(x)}$ denote the natural-logarithm Kullback–Leibler divergence.
1. For all $\mu \in (-1, 1)$,
   $$
   \frac{\mu^2}{2} \;\le\; \mathrm{KL}\!\left(\mathrm{Ber}\!\left(\frac{1+\mu}{2}\right) \,\Big\|\, \mathrm{Ber}\!\left(\frac{1}{2}\right)\right) \;\le\; \mu^2.
   $$
2. For all $\varepsilon \in [0, 1/2]$,
   $$
   \mathrm{KL}\!\left(\mathrm{Ber}\!\left(\frac{1}{2}\right) \,\Big\|\, \mathrm{Ber}\!\left(\frac{1+\varepsilon}{2}\right)\right) \;=\; -\frac{1}{2}\ln(1 - \varepsilon^2) \;\le\; \frac{2}{3}\varepsilon^2.
   $$
   Consequently, for all $\Delta \in [0, 1/4]$, $\mathrm{KL}\bigl(\mathrm{Ber}(\frac{1}{2}) \,\|\, \mathrm{Ber}(\frac{1}{2} + \Delta)\bigr) = -\frac{1}{2}\ln(1 - 4\Delta^2) \le \frac{8}{3}\Delta^2$.
3. For all $p \in (0, 1/2)$,
   $$
   \mathrm{KL}\!\left(\mathrm{Ber}(1 - p) \,\|\, \mathrm{Ber}(p)\right) \;=\; (1 - 2p)\ln\frac{1 - p}{p} \;\ge\; 2(1 - 2p)^2.
   $$

*Proof.*
1. Set $\mathrm{kl}(\mu) := \frac{1+\mu}{2}\ln(1+\mu) + \frac{1-\mu}{2}\ln(1-\mu)$ and $g(\mu) := \mathrm{kl}(\mu) - \frac{\mu^2}{2}$. Direct differentiation gives
   $$
   g'(\mu) = \frac{1}{2}\ln\frac{1+\mu}{1-\mu} - \mu, \qquad g''(\mu) = \frac{1}{1-\mu^2} - 1 = \frac{\mu^2}{1-\mu^2} \ge 0 \quad \forall \mu \in (-1, 1).
   $$
   Since $g(0) = g'(0) = 0$ and $g$ is convex on $(-1, 1)$, $g(\mu) \ge 0$, proving the lower bound (equivalently by binary Pinsker). For the upper bound, since $\ln u \le u - 1$ for all $u > 0$, we have $\mathrm{KL}(Q \| P) \le \chi^2(Q \| P) := \sum_x \frac{(Q(x) - P(x))^2}{P(x)}$, and
   $$
   \chi^2\!\left(\mathrm{Ber}\!\left(\frac{1+\mu}{2}\right) \,\Big\|\, \mathrm{Ber}\!\left(\frac{1}{2}\right)\right) = \frac{(\mu/2)^2}{1/2} + \frac{(-\mu/2)^2}{1/2} = \mu^2.
   $$
2. Direct computation gives
   $$
   \mathrm{KL}\!\left(\mathrm{Ber}\!\left(\frac{1}{2}\right) \,\Big\|\, \mathrm{Ber}\!\left(\frac{1+\varepsilon}{2}\right)\right) = \frac{1}{2}\ln\frac{1}{1+\varepsilon} + \frac{1}{2}\ln\frac{1}{1-\varepsilon} = -\frac{1}{2}\ln(1 - \varepsilon^2).
   $$
   Define $\psi(\varepsilon) := \frac{2}{3}\varepsilon^2 + \frac{1}{2}\ln(1 - \varepsilon^2)$ on $[0, 1/2]$. Then $\psi(0) = 0$ and
   $$
   \psi'(\varepsilon) = \varepsilon\!\left(\frac{4}{3} - \frac{1}{1 - \varepsilon^2}\right) \ge 0 \quad \forall \varepsilon \in [0, 1/2],
   $$
   because $1 - \varepsilon^2 \ge 3/4 \implies (1-\varepsilon^2)^{-1} \le 4/3$. Hence $\psi(\varepsilon) \ge 0$. Substituting $\varepsilon = 2\Delta$ yields the bound for $\Delta \in [0, 1/4]$.
3. Let $u := 1 - 2p \in (0, 1)$, so $1 - p = \frac{1+u}{2}$ and $p = \frac{1-u}{2}$. Define $\varphi(t) := \ln(1+t) - \ln(1-t) - 2t$ on $[0, u]$; then $\varphi(0) = 0$ and $\varphi'(t) = \frac{2t^2}{1-t^2} \ge 0$, so $\ln\frac{1+u}{1-u} \ge 2u$ and $(1 - 2p)\ln\frac{1 - p}{p} = u \ln\frac{1+u}{1-u} \ge 2u^2 = 2(1 - 2p)^2$. $\blacksquare$

---

### Lemma 2. The level-one inequality on $\{-1,+1\}^d$
The following is Chang's inequality. Let $P_0 = \mathrm{Unif}(\{-1,+1\}^d)$. For any function $f : \{-1,+1\}^d \to \mathbb{R}$, denote its degree-1 Walsh–Fourier coefficients by $\widehat{f}(\{j\}) := \mathbb{E}_{X \sim P_0}[f(X) X_j]$ for $j = 1, \dots, d$. Then for every nonempty subset $A \subseteq \{-1,+1\}^d$ with $p := P_0(A) = |A|/2^d \in (0, 1]$,
$$
\sum_{j=1}^d \widehat{\mathbf{1}_A}(\{j\})^2 \;\le\; 2 p^2 \ln\!\left(\frac{1}{p}\right).
$$

*Proof.* Let $Q_A$ be the uniform probability measure on $A$, so $\frac{dQ_A}{dP_0}(x) = \frac{\mathbf{1}_A(x)}{p}$ and $\mathrm{KL}(Q_A \| P_0) = \sum_{x \in A} \frac{1}{|A|}\ln\frac{2^d}{|A|} = \ln(1/p)$. Fix any vector $w \in \mathbb{R}^d$ and set $Z(X) := \sum_{j=1}^d w_j X_j$.

For any $\lambda > 0$, by the Donsker–Varadhan variational inequality (equivalently applying $t + 1 \le e^t$ pointwise to $t = \lambda Z(x) - \ln(\mathbb{E}_{P_0}[e^{\lambda Z}]/p)$ on $x \in A$):
$$
\lambda \mathbb{E}_{Q_A}[Z] - \mathrm{KL}(Q_A \| P_0) \le \ln \mathbb{E}_{P_0}[e^{\lambda Z(X)}].
$$
Because $X_1, \dots, X_d$ are independent Rademacher ($\pm 1$) variables under $P_0$, and $\cosh(t) \le e^{t^2/2}$ for all $t \in \mathbb{R}$ (since $t \mapsto e^{-t^2/2}\cosh(t)$ has derivative $e^{-t^2/2}(\sinh t - t\cosh t) \le 0$ for $t \ge 0$),
$$
\mathbb{E}_{P_0}[e^{\lambda Z(X)}] = \prod_{j=1}^d \cosh(\lambda w_j) \le \exp\!\left(\frac{\lambda^2 \|w\|_2^2}{2}\right).
$$
Substituting this into the variational bound yields, for every $\lambda > 0$,
$$
\mathbb{E}_{Q_A}[Z] \le \frac{\ln(1/p)}{\lambda} + \frac{\lambda \|w\|_2^2}{2}.
$$
Setting $w_j := \widehat{\mathbf{1}_A}(\{j\})$ gives $\mathbb{E}_{Q_A}[Z] = \frac{1}{p}\sum_{j=1}^d w_j \mathbb{E}_{P_0}[\mathbf{1}_A(X) X_j] = \frac{1}{p}\|w\|_2^2$. If $\|w\|_2 = 0$ the claim is trivial; otherwise $p < 1$, $\ln(1/p) > 0$, and optimizing at $\lambda = \frac{\sqrt{2\ln(1/p)}}{\|w\|_2} > 0$ gives
$$
\frac{1}{p}\|w\|_2^2 \le \|w\|_2 \sqrt{2\ln(1/p)} \implies \|w\|_2^2 = \sum_{j=1}^d \widehat{\mathbf{1}_A}(\{j\})^2 \le 2 p^2 \ln(1/p). \qquad \blacksquare
$$

---

### Lemma 3 (Information Bottleneck for Arbitrary $m$-Valued Scalar Probes)
Let $\varepsilon \in (0, 1)$, let $P_0 = \mathrm{Unif}(\{-1,+1\}^d)$, and for each $j \in \{1, \dots, d\}$ define the 1-sparse tilted distribution $P_{\theta^{(j)}}(x) := 2^{-d}(1 + \varepsilon x_j)$ on $\{-1,+1\}^d$. Let $v : \{-1,+1\}^d \to \{1, \dots, m\}$ be **any** measurable $m$-valued function, and denote by $p = (p_1, \dots, p_m)$ and $q_j = (q_{j,1}, \dots, q_{j,m})$ the pushforward laws of $v(X)$ under $P_0$ and $P_{\theta^{(j)}}$, respectively. Then:
1. *(Forward KL)* $\displaystyle \sum_{j=1}^d \mathrm{KL}(q_j \| p) \;\le\; 2\varepsilon^2 H(v(X)_{P_0}) \;\le\; 2\varepsilon^2 \ln m$.
2. *(Reverse KL)* $\displaystyle \sum_{j=1}^d \mathrm{KL}(p \| q_j) \;\le\; \frac{2\varepsilon^2}{1 - \varepsilon} H(v(X)_{P_0}) \;\le\; \frac{2\varepsilon^2}{1 - \varepsilon}\ln m$, and whenever $\varepsilon \in (0, 1/2]$, $\displaystyle \sum_{j=1}^d \mathrm{KL}(p \| q_j) \;\le\; 4\varepsilon^2 \ln m$.
3. *(Full-Observation Contrast)* $\displaystyle \sum_{j=1}^d \mathrm{KL}(P_{\theta^{(j)}} \| P_0) \;=\; d \cdot \mathrm{KL}\!\left(\mathrm{Ber}\!\left(\frac{1+\varepsilon}{2}\right) \,\Big\|\, \mathrm{Ber}\!\left(\frac{1}{2}\right)\right) \;\ge\; \frac{d \varepsilon^2}{2}$.

*Proof.* Let $A_r := v^{-1}(r)$ for $r \in \{1, \dots, m\}$, so $p_r = P_0(A_r)$ and
$$
q_{j, r} = \sum_{x \in A_r} 2^{-d}(1 + \varepsilon x_j) = p_r + \varepsilon \widehat{\mathbf{1}_{A_r}}(\{j\}).
$$
Furthermore, because $1 - \varepsilon \le 1 + \varepsilon x_j \le 1 + \varepsilon$ for every $x \in \{-1,+1\}^d$, summing over $x \in A_r$ yields
$$
(1 - \varepsilon) p_r \;\le\; q_{j, r} \;\le\; (1 + \varepsilon) p_r \qquad \forall r \in \{1, \dots, m\},\; \forall j \in \{1, \dots, d\}.
$$
In particular, $q_{j, r} = 0 \iff p_r = 0$. Using $\mathrm{KL}(Q \| P) \le \chi^2(Q \| P)$ and Lemma 2:
1. For the forward KL:
   $$
   \sum_{j=1}^d \mathrm{KL}(q_j \| p) \le \sum_{j=1}^d \sum_{r : p_r > 0} \frac{(q_{j,r} - p_r)^2}{p_r} = \varepsilon^2 \sum_{r : p_r > 0} \frac{1}{p_r}\sum_{j=1}^d \widehat{\mathbf{1}_{A_r}}(\{j\})^2 \le 2\varepsilon^2 \sum_{r : p_r > 0} p_r \ln\!\left(\frac{1}{p_r}\right) = 2\varepsilon^2 H(v(X)_{P_0}) \le 2\varepsilon^2 \ln m.
   $$
2. For the reverse KL, using $q_{j, r} \ge (1 - \varepsilon) p_r$:
   $$
   \sum_{j=1}^d \mathrm{KL}(p \| q_j) \le \sum_{j=1}^d \sum_{r : p_r > 0} \frac{(p_r - q_{j,r})^2}{q_{j,r}} \le \frac{\varepsilon^2}{1 - \varepsilon} \sum_{r : p_r > 0} \frac{1}{p_r}\sum_{j=1}^d \widehat{\mathbf{1}_{A_r}}(\{j\})^2 \le \frac{2\varepsilon^2}{1 - \varepsilon} H(v(X)_{P_0}) \le \frac{2\varepsilon^2}{1 - \varepsilon}\ln m.
   $$
   When $\varepsilon \le 1/2$, $(1-\varepsilon)^{-1} \le 2$, giving $\le 4\varepsilon^2 \ln m$.
3. Under $P_{\theta^{(j)}}$, coordinates $X_1, \dots, X_d$ are independent with $X_j \sim \mathrm{Rad}(\frac{1+\varepsilon}{2})$ and $X_i \sim \mathrm{Rad}(\frac{1}{2})$ for $i \neq j$. By additivity of KL across independent coordinates and Lemma 1(1), $\mathrm{KL}(P_{\theta^{(j)}} \| P_0) = \mathrm{KL}(\mathrm{Ber}(\frac{1+\varepsilon}{2}) \| \mathrm{Ber}(\frac{1}{2})) \ge \varepsilon^2/2$; summing over $j = 1, \dots, d$ yields $\ge d\varepsilon^2/2$. $\blacksquare$

---

## 3. The rank-two block lock

### 3.1 Construction 1: The Key-Lock Family $\mathcal{P}_{\mathrm{lock}}(d)$

Fix an integer dimension $d \ge 1$ and write $M := 2^d$. The formulas below use the three-stage numbering. Insert the forced transition of §1.1 to move the arm and terminal layers to stages three and four, respectively.
- **States:** $\mathcal{S}_1 = \{s_0\}$, $\mathcal{S}_2 = \{0, 1\}^d$, $\mathcal{S}_3 = \{s_{\mathrm{good}}, s_{\mathrm{bad}}\}$.
- **Actions:** $\mathcal{A}_1 = \{a_0\}$ (trivial single action), $\mathcal{A}_2 = \{0, 1\}^d$, $\mathcal{A}_3 = \{a_0\}$.
- **Known Deterministic Rewards:** $r_1(s_0, a_0) = 0$, $r_2(x, a) = 0$ for all $x, a \in \{0,1\}^d$, $r_3(s_{\mathrm{good}}, a_0) = 1$, and $r_3(s_{\mathrm{bad}}, a_0) = 0$.
- **Transition Kernels:** Indexed by a secret key $\theta \in \{0, 1\}^d$ and a gap $\Delta \in [0, 1/4]$:
  - *Stage 1 ($s_0 \to \mathcal{S}_2$):*
    - **Deterministic-reveal variant $P_{\theta, \Delta}$:** $P_{\theta, \Delta}(s_2 = x \mid s_0, a_0) = \mathbf{1}(x = \theta) = \prod_{j=1}^d \mathbf{1}(x_j = \theta_j)$.
    - **Noisy full-support $\mathrm{BSC}(p)$ variant $P^{\mathrm{BSC}(p)}_{\theta, \Delta}$** (for fixed $p \in (0, 1/2)$):
      $$
      P^{\mathrm{BSC}(p)}_{\theta, \Delta}(s_2 = x \mid s_0, a_0) = \prod_{j=1}^d (1 - p)^{\mathbf{1}(x_j = \theta_j)} p^{\mathbf{1}(x_j \neq \theta_j)}.
      $$
  - *Stage 2 ($\mathcal{S}_2 \times \mathcal{A}_2 \to \mathcal{S}_3$):* Independent of $x \in \mathcal{S}_2$,
    $$
    P_{\theta, \Delta}(s_{\mathrm{good}} \mid x, a) = P^{\mathrm{BSC}(p)}_{\theta, \Delta}(s_{\mathrm{good}} \mid x, a) = \frac{1}{2} + \Delta \cdot \mathbf{1}(a = \theta), \qquad P(s_{\mathrm{bad}} \mid x, a) = 1 - P(s_{\mathrm{good}} \mid x, a).
    $$

Define the fixed-gap classes $\mathcal{P}_{\mathrm{lock}}(d, \Delta) := \{P_{\theta, \Delta} : \theta \in \{0,1\}^d\}$ and $\mathcal{P}_{\mathrm{lock}}^{\mathrm{BSC}}(d, \Delta, p) := \{P^{\mathrm{BSC}(p)}_{\theta, \Delta} : \theta \in \{0,1\}^d\}$, and the **$K$-independent** union classes
$$
\mathcal{P}_{\mathrm{lock}}^{\mathrm{all}}(d) := \bigcup_{\Delta \in [0, 1/4]} \mathcal{P}_{\mathrm{lock}}(d, \Delta), \qquad \mathcal{P}_{\mathrm{lock}}^{\mathrm{BSC,all}}(d, p) := \bigcup_{\Delta \in [0, 1/4]} \mathcal{P}_{\mathrm{lock}}^{\mathrm{BSC}}(d, \Delta, p).
$$

### Proposition 1.1 (Structural Classification of $\mathcal{P}_{\mathrm{lock}}$)
Every model $P$ in $\mathcal{P}_{\mathrm{lock}}^{\mathrm{all}}(d)$ or $\mathcal{P}_{\mathrm{lock}}^{\mathrm{BSC,all}}(d, p)$ has stage-2 action cardinality $|\mathcal{A}_2| = 2^d$ (equivalently, $d$ binary action variables $a = (a_1, \dots, a_d) \in \{0,1\}^d$) and is simultaneously:
1. A **factored MDP at stage 1** with $d$ independent binary state variables $X_1, \dots, X_d$ and parent-scope size $1$ ($\{s_0\}$); at stage 2, $S_3$ depends on the $d$-bit action $a \in \{0, 1\}^d$ (scope size $d$ if factored into $d$ action bits);
2. A **low-rank MDP** of rank at most $2$. The emission and reset layers have rank $1$, and the decision layer has two columns.
3. A **block MDP** whose horizon-four latent layers have sizes $1,1,1,2$. The observation layer is the emission of a single latent state whose emission law depends on the unknown parameter. The other latent states have singleton emission blocks. The same block partition works across the class.
4. For fixed $\Delta$, $\log |\mathcal{P}_{\mathrm{lock}}(d, \Delta)| = \log |\mathcal{P}_{\mathrm{lock}}^{\mathrm{BSC}}(d, \Delta, p)| = d \log 2$. $\blacksquare$

**Remark 1.1 (Binary decision actions).** Replace the $2^d$-arm decision after the reset by $d$ successive binary decisions. The first $d-1$ actions deterministically append bits to an observable prefix. The last action completes the string and samples $B$ from the same lock kernel. This gives horizon $d+3$. The prefix states are determined by the learner's choices. For a fixed seed and reduced history, the reply to the complete string is the only new random observation after the reset. Consequently the same bandit reduction and upper bounds apply. The prefix layers may have exponential width.

### Proposition 1.2 (Value Invariance and Exact VTR Eluder Dimension)
For every $(\theta, \Delta) \in \{0,1\}^d \times [0, 1/4]$ (in either the deterministic or $\mathrm{BSC}(p)$ family):
1. **Constant Stage-2 Optimal Value:** $V^*_{\theta, \Delta, 3}(s_{\mathrm{good}}) = 1$, $V^*_{\theta, \Delta, 3}(s_{\mathrm{bad}}) = 0$, $Q^*_{\theta, \Delta, 2}(x, a) = \frac{1}{2} + \Delta \mathbf{1}(a = \theta)$, and
   $$
   V^*_{\theta, \Delta, 2}(x) = \frac{1}{2} + \Delta \qquad \forall x \in \{0, 1\}^d,
   $$
   which is constant across all $x \in \mathcal{S}_2$. Moreover, for *any* nonempty confidence set $\mathcal{B}_k \subseteq \mathcal{P}$, both global optimistic planning ($V_{k,2} = V^*_{P_k, 2}$ for $P_k \in \mathcal{B}_k$) and layer-wise extended value iteration ($Q_{k,2}(x, a) = \max_{P \in \mathcal{B}_k} P_2(s_{\mathrm{good}} \mid x, a)$, $V_{k,2}(x) = \max_a Q_{k,2}(x, a)$) produce a constant function $V_{k,2}(x) \equiv c_k$ independent of $x$.
2. **Zero Stage-1 VTR Residual:** For every $P \in \mathcal{P}$, every constant $v \in \mathrm{span}(\mathcal{V}_2)$ ($v \equiv c$), and every realized $s_2 \in \mathcal{S}_2$,
   $$
   \langle P_1(\cdot \mid s_0, a_0), v \rangle - v(s_2) = c \sum_{x \in \mathcal{S}_2} P_1(x \mid s_0, a_0) - c = 0.
   $$
3. **Exact Exponential Eluder Dimension:** For fixed $\Delta \in (0, 1/4]$, the VTR regression class $\mathcal{F}_{\mathrm{VTR}}$ of $\mathcal{P}_{\mathrm{lock}}(d, \Delta)$ (and of $\mathcal{P}_{\mathrm{lock}}^{\mathrm{BSC}}(d, \Delta, p)$) satisfies
   $$
   \dim_E(\mathcal{F}_{\mathrm{VTR}}, \varepsilon) = \begin{cases} 2^d - 1 & \text{if } \varepsilon \in (0, \Delta), \\ 0 & \text{if } \varepsilon \ge \Delta. \end{cases}
   $$

**First-position convention.** With the literal indexing of [Ayoub et al., Definition 2](https://arxiv.org/pdf/2006.01107v1#page=8), the full query domain gives $M=2^d$ at $0<\varepsilon<\Delta$, and $1$ at $\varepsilon\ge\Delta$. For the first case prepend one constant start query to the $M-1$ independent arm queries below. Discarding the untested first position can only reduce the preceding squared differences, so the remaining subsequence has length at most $M-1$. At high scale no tested query can distinguish two models, while a singleton is always legal. The difference of one does not enter the regret separation.

*Proof.* Parts (1) and (2) follow directly by backward induction since $P_2(s_{\mathrm{good}} \mid x, a)$ does not depend on $x$. For Part (3), at stage 1 every $f_\theta(s_0, a_0, v) = \frac{1}{2} + \Delta$ agrees across all $\theta \in \{0,1\}^d$, so no stage-1 triple can ever be $\varepsilon'$-independent for any $\varepsilon' > 0$. At stage 2, $\mathcal{V}_3 = \{V^*_3\}$ is a singleton, and $f_\theta(x, a, V^*_3) = \frac{1}{2} + \Delta \mathbf{1}(a = \theta)$ depends only on $a \in \{0,1\}^d$. If $\varepsilon \ge \Delta$, then $|f_\theta - f_{\theta'}| \le \Delta \le \varepsilon$ everywhere, so $\dim_E(\mathcal{F}_{\mathrm{VTR}}, \varepsilon) = 0$.

Now fix $\varepsilon \in (0, \Delta)$ and enumerate $\{0,1\}^d = \{a^{(1)}, \dots, a^{(M)}\}$ where $M = 2^d$.
- *Lower bound ($\ge M - 1$):* In the reset witness use the common decision state and terminal value, writing $z_t := (z,a^{(t)},V^*_4)$ for $t=1,\ldots,M-1$. These queries are jointly reachable across episodes under every model by choosing the displayed actions. Both terminal outcomes have positive probability. The added reset queries predict the same number for every candidate model. For each $t \in \{1, \dots, M-1\}$, choose $\theta = a^{(t)}$ and $\theta' = a^{(M)}$. For every predecessor $i < t$, neither $\theta$ nor $\theta'$ equals $a^{(i)}$, so $f_\theta(z_i) = f_{\theta'}(z_i) = \frac{1}{2}$ and $\sqrt{\sum_{i<t} (f_\theta(z_i) - f_{\theta'}(z_i))^2} = 0 \le \varepsilon$, whereas $|f_\theta(z_t) - f_{\theta'}(z_t)| = \Delta > \varepsilon$. Thus each $z_t$ is $\varepsilon$-independent of $(z_1, \dots, z_{t-1})$, proving $\dim_E(\mathcal{F}_{\mathrm{VTR}}, \varepsilon) \ge M - 1$.
- *Upper bound ($\le M - 1$):* Let $(z_1, \dots, z_L)$ be $\varepsilon'$-independent for some $\varepsilon' \ge \varepsilon > 0$. Every $z_t$ must lie in the arm-decision layer with the terminal target, and $\varepsilon' < \Delta$. No action can repeat: if $a_t = a_s$ for some $s < t$, then $|f_\theta(z_t) - f_{\theta'}(z_t)| = |f_\theta(z_s) - f_{\theta'}(z_s)| \le \sqrt{\sum_{i<t} (f_\theta(z_i) - f_{\theta'}(z_i))^2}$, so $z_t$ would be $\varepsilon'$-dependent on its predecessors. Hence $L \le M$. If $L = M$, then $\{a_1, \dots, a_M\} = \{0,1\}^d$. For any $\theta, \theta'$ with $|f_\theta(z_M) - f_{\theta'}(z_M)| > \varepsilon' > 0$, one of $\theta, \theta'$ must equal $a_M$ and the other must equal $a_s$ for some $s \in \{1, \dots, M-1\}$. Then $|f_\theta(z_s) - f_{\theta'}(z_s)| = \Delta > \varepsilon'$, forcing $\sqrt{\sum_{i=1}^{M-1} (f_\theta(z_i) - f_{\theta'}(z_i))^2} \ge \Delta > \varepsilon'$. Hence $z_M$ is $\varepsilon'$-dependent on $(z_1, \dots, z_{M-1})$, a contradiction. Therefore $L \le M - 1 = 2^d - 1$. $\blacksquare$

---

### Theorem 1. Minimax separation on the lock families

For $d\ge1$ and $K\ge1$, the deterministic lock admits full-trajectory OMLE with expected regret at most $1/4$. In the noisy lock with $p\in(0,1/2)$, marginal MLE on first-transition data incurs $O((1+\ln d)/(1-2p)^2)$ and full-trajectory OMLE incurs $O((d+\ln K)/(1-2p)^2)$. On each family every scalar value-targeted learner incurs
$$
 \sup_{P^*\in\mathcal P}\mathbb E_{P^*}[\mathrm{Reg}_K]
 \;\ge\;\min\!\left\{\frac K{16},\frac{\sqrt3}{32}\sqrt{2^dK}\right\}.
$$
The deterministic lock gives a gap of at least order $\sqrt K$ even at fixed $d$.

*Observation-predictive bounds.*

- **Deterministic reveal.** Use the likelihood confidence set of finite radius around the maximum and plan at the beginning of each episode. The first episode costs at most $\Delta^*\le1/4$. Its first observation is the true key. From then on every candidate of finite likelihood has that key. Select an exact optimistic model and resolve any zero-gap arm tie in favor of its key. The correct key and any admissible gap give positive likelihood for the realized history, so the likelihood maximum is finite.
- **Noisy reveal, marginal MLE.** The maximizer of the first-transition likelihood takes the empirical majority for each bit. Set $c=(1-2p)^2/2$. Hoeffding's inequality and the union bound give $\Pr(\widehat\theta_n\ne\theta^*)\le\min(1,d e^{-cn})$ after $n$ episodes. Play the estimated key in episode $n+1$. Splitting the geometric sum at $\lceil(\ln d)/c\rceil$ bounds regret by $\frac14[1+(\ln d)/c+(1-e^{-c})^{-1}]$.
- **Noisy reveal, full-trajectory OMLE.** Set $\delta=1/(2K)$ and put a uniform grid of $K+1$ points on $[0,1/4]$ for the gap of each of the $2^d$ keys. Write $h=\|\theta-\theta^*\|_1$. The first-transition affinity is $(2\sqrt{p(1-p)})^h\le e^{-h(1-2p)^2/2}$. The conditional trajectory argument of §1.3 and a grid union bound yield, with probability at least $1-\delta$, simultaneously for all $n\le K$ and all candidates,
  $$
  \tfrac12\bigl(\ell_n(\theta,\Delta)-\ell_n(\theta^*,\Delta^*)\bigr)
   + n h(1-2p)^2/2 \;\le\; \beta,\qquad
   \beta=\ln(K\,2^d(K+1)/\delta)+1.
  $$
  To extend the inequality off the grid, choose the closest gap grid point within $1/(8K)$. The first-transition likelihood and affinity are independent of the candidate gap, and each Bernoulli log probability is $4$-Lipschitz in the gap since both outcomes have probability at least $1/4$. The half-log-likelihood error is at most $n/(4K)\le1/4$, covered by the added one in $\beta$.

  Use the confidence set whose full log-likelihood is within $2\beta$ of its maximum. The inequality applied to a maximizer shows the true model belongs to the set. Every eligible model has log-likelihood at least $\ell_n(\theta^*,\Delta^*)-2\beta$, so a false key requires $nh(1-2p)^2/2\le2\beta$. Beyond $n>4\beta/(1-2p)^2$ all eligible models have the true key. Use the same optimistic planning and tie rule as above. Summing $1/4$ per early episode and adding the failure-event cost $\delta K/4$ gives the rate.

*Scalar-protocol minimax lower bound.*
Fix $\Delta := \min\bigl(\frac{1}{4},\, \frac{\sqrt{3}}{8}\sqrt{\frac{M}{K}}\bigr) \in (0, 1/4]$ where $M = 2^d \ge 2$. By §1.1, conditional on the matched reduced history and random seed, the first observation contributes the same constant scalar under all models. Its unconditional value may depend on previous rewards and actions.

Let $\mathbb{P}_\theta$ denote the probability law of the $\mathcal{A}_{\mathrm{VTR}}$ interaction transcript $\mathcal{H}_K = (A_1,B_1,\ldots,A_K,B_K)$ under $P_{\theta, \Delta}$ (or $P^{\mathrm{BSC}(p)}_{\theta, \Delta}$), and let $\mathbb{P}_0$ denote the auxiliary reference law under the null model $(\theta_0, \Delta = 0)$ where $P_0(s_{\mathrm{good}} \mid x, a) = \frac{1}{2}$ for all $a \in \{0,1\}^d$ (and stage-1 VTR feedback is the exact same deterministic constant $c_k$). Let $N_\theta := \sum_{k=1}^K \mathbf{1}(A_k = \theta)$, so $\sum_{\theta \in \{0,1\}^d} N_\theta = K$ deterministically.

By the chain rule of KL divergence and Lemma 1(2), since $\mathbb{P}_0$ and $\mathbb{P}_\theta$ differ only in the conditional reward law when $A_k = \theta$:
$$
\mathrm{KL}(\mathbb{P}_0 \| \mathbb{P}_\theta) = \mathbb{E}_0[N_\theta] \cdot \mathrm{KL}\!\left(\mathrm{Ber}\!\left(\frac{1}{2}\right) \,\Big\|\, \mathrm{Ber}\!\left(\frac{1}{2} + \Delta\right)\right) \le \frac{8}{3} \Delta^2 \, \mathbb{E}_0[N_\theta].
$$
Summing over all $\theta \in \{0,1\}^d$ gives $\frac{1}{M}\sum_{\theta} \mathrm{KL}(\mathbb{P}_0 \| \mathbb{P}_\theta) \le \frac{8 K \Delta^2}{3 M}$. Since $N_\theta / K \in [0, 1]$, Pinsker's inequality yields
$$
\mathbb{E}_\theta[N_\theta] - \mathbb{E}_0[N_\theta] \le K \cdot \mathrm{TV}(\mathbb{P}_0, \mathbb{P}_\theta) \le K \sqrt{\frac{1}{2}\mathrm{KL}(\mathbb{P}_0 \| \mathbb{P}_\theta)}.
$$
Averaging over $\theta \in \{0,1\}^d$ and applying Jensen's inequality (concavity of $\sqrt{\cdot}$):
$$
\frac{1}{M}\sum_{\theta \in \{0,1\}^d} \mathbb{E}_\theta[N_\theta] \le \frac{K}{M} + K \sqrt{\frac{1}{2M}\sum_{\theta} \mathrm{KL}(\mathbb{P}_0 \| \mathbb{P}_\theta)} \le \frac{K}{M} + K \sqrt{\frac{4 K \Delta^2}{3 M}}.
$$
Since $M = 2^d \ge 2$ implies $1 - \frac{1}{M} \ge \frac{1}{2}$, and our choice of $\Delta$ ensures $\Delta \sqrt{\frac{4K}{3M}} \le \frac{1}{4}$, the average (hence worst-case) expected regret satisfies
$$
\sup_{P^* \in \mathcal{P}} \mathbb{E}_{P^*}[\mathrm{Reg}_K(\mathcal{A}_{\mathrm{VTR}}, P^*)] \ge \frac{1}{M}\sum_{\theta} \Delta (K - \mathbb{E}_\theta[N_\theta]) \ge \Delta K\!\left(\frac{1}{2} - \Delta\sqrt{\frac{4K}{3M}}\right) \ge \frac{\Delta K}{4} = \min\!\left(\frac{K}{16},\; \frac{\sqrt{3}}{32}\sqrt{2^d K}\right). \qquad \blacksquare
$$

---

## 4. A fixed linear-mixture basis

We next keep the transition basis fixed and compare the protocols on a single simplex and its one-sparse subclass. The asymptotic dimension advantage is obtained along a sequence of these fixed-basis classes. For example, at $d=K\to\infty$, full-trajectory OMLE on the sparse subclass incurs $O(\sqrt{K\ln K})$, while the scalar value-targeted lower bound is $\Omega(K)$ and the one-probe lower bound for $m=d$ is $\Omega(K/\sqrt{\ln K})$.

### 4.1 Construction 2: The Linear Mixture Family $\mathcal{P}_{\mathrm{lin}}(d)$

Fix $d \ge 2$. The following three-stage description uses the same known basis for every mixture. Insert the forced transition of §1.1 in each basis model to obtain the horizon-four family.
- **States:** $\mathcal{S}_1 = \{s_0\}$, $\mathcal{S}_2 = \{-1, +1\}^d$, $\mathcal{S}_3 = \{s_{\mathrm{good}}, s_{\mathrm{bad}}\}$.
- **Actions:** $\mathcal{A}_1 = \{a_0\}$, $\mathcal{A}_2 = \{1, \dots, d\}$, $\mathcal{A}_3 = \{a_0\}$.
- **Known Deterministic Rewards:** $r_1 = r_2 = 0$, $r_3(s_{\mathrm{good}}, a_0) = 1$, $r_3(s_{\mathrm{bad}}, a_0) = 0$.
- **Basis Transition Kernels $P_0, P_1, \dots, P_d$:**
  - *Stage 1 ($s_0 \to \{-1,+1\}^d$):*
    $$
    P_0(x \mid s_0, a_0) := 2^{-d}, \qquad P_j(x \mid s_0, a_0) := 2^{-d}(1 + x_j) \quad (j = 1, \dots, d).
    $$
  - *Stage 2 ($\{-1,+1\}^d \times \{1,\dots,d\} \to \{s_{\mathrm{good}}, s_{\mathrm{bad}}\}$):* Independent of $x \in \{-1,+1\}^d$,
    $$
    P_0(s_{\mathrm{good}} \mid x, a) := \frac{1}{2}, \qquad P_j(s_{\mathrm{good}} \mid x, a) := \frac{1}{2} + \frac{1}{2}\mathbf{1}(a = j) \quad (j = 1, \dots, d),
    $$
    with $P_j(s_{\mathrm{bad}} \mid x, a) = 1 - P_j(s_{\mathrm{good}} \mid x, a)$.
- **Model Classes:** For any $\theta = (\theta_0, \theta_1, \dots, \theta_d) \in \Delta_{d+1} := \{\theta \in \mathbb{R}_{\ge 0}^{d+1} : \sum_{j=0}^d \theta_j = 1\}$, set $P_\theta := \sum_{j=0}^d \theta_j P_j$. Define the **full convex simplex linear mixture class** and its **1-sparse subclass**:
  $$
  \mathcal{P}_{\mathrm{lin}}(d) := \{P_\theta : \theta \in \Delta_{d+1}\}, \qquad \mathcal{P}_{\mathrm{lin}}^{(1)}(d) := \bigl\{P_\theta : \theta = (1 - \alpha)e_0 + \alpha e_j,\; j \in \{1,\dots,d\},\; \alpha \in [0, 1/2]\bigr\} \subset \mathcal{P}_{\mathrm{lin}}(d).
  $$

### Proposition 2.1 (Linear Mixture Validity, Moments, and Hellinger / TV Equivalences)
1. Each $P_0, P_1, \dots, P_d$ is a valid nonnegative probability kernel summing to $1$ at every state-action pair; hence $\mathcal{P}_{\mathrm{lin}}(d)$ is a valid $(d+1)$-dimensional simplicial linear mixture MDP.
2. For every $\theta \in \Delta_{d+1}$ and $x \in \{-1,+1\}^d$,
   $$
   P_\theta(x \mid s_0, a_0) = 2^{-d}\!\left(1 + \sum_{j=1}^d \theta_j x_j\right), \qquad \mathbb{E}_{P_\theta}[X_j] = \theta_j, \qquad \mathbb{E}_{P_\theta}[X_i X_j] = 0 \;\; (i \neq j).
   $$
   *(Note that $\mathrm{Cov}_{P_\theta}(X_i, X_j) = -\theta_i \theta_j$ for $i \neq j$, while the raw second cross-moment $\mathbb{E}_{P_\theta}[X_i X_j]$ vanishes identically.)*
3. In the three-stage notation, $P_\theta(s_{\mathrm{good}} \mid x, a) = \frac{1}{2} + \frac{1}{2}\theta_a$ is independent of $x$, so $V^*_{\theta, 2}(x) = \frac{1}{2} + \frac{1}{2}\max_{a \in [d]} \theta_a$ is constant across all $x \in \{-1,+1\}^d$.
4. On the half-simplex $\Delta_{d+1}^{(1/2)} := \{\theta \in \Delta_{d+1} : \theta_0 \ge 1/2\}$ (which contains $\mathcal{P}_{\mathrm{lin}}^{(1)}(d)$), the squared Hellinger distance $H^2(P, Q) := \frac{1}{2}\sum_x (\sqrt{P(x)} - \sqrt{Q(x)})^2$ satisfies
   $$
   \frac{1}{12}\|\theta_{1:d} - \theta'_{1:d}\|_2^2 \;\le\; H^2\!\left(P_\theta(\cdot \mid s_0, a_0),\, P_{\theta'}(\cdot \mid s_0, a_0)\right) \;\le\; \frac{1}{4}\|\theta_{1:d} - \theta'_{1:d}\|_2^2,
   $$
   and for all $\theta, \theta' \in \Delta_{d+1}$, Khintchine's inequality (Haagerup, 1981) yields $\frac{1}{2\sqrt{2}}\|\theta_{1:d} - \theta'_{1:d}\|_2 \le \mathrm{TV}(P_\theta(\cdot|s_0), P_{\theta'}(\cdot|s_0)) \le \frac{1}{2}\|\theta_{1:d} - \theta'_{1:d}\|_2$.

*Proof.*
1. For each $j \ge 1$, $1 + x_j \in \{0, 2\} \ge 0$ and $\sum_{x \in \{-1,+1\}^d} 2^{-d}(1 + x_j) = 1 + \mathbb{E}_{P_0}[X_j] = 1$. At stage 2, $P_j(s_{\mathrm{good}} \mid x, a) \in \{1/2, 1\} \subset [0, 1]$.
2. Using $\theta_0 = 1 - \sum_{j=1}^d \theta_j$:
   $$
   P_\theta(x \mid s_0, a_0) = 2^{-d}\theta_0 + 2^{-d}\sum_{j=1}^d \theta_j(1 + x_j) = 2^{-d}\!\left(1 + \sum_{j=1}^d \theta_j x_j\right).
   $$
   Since $\{1, X_1, \dots, X_d, X_i X_j\}_{i < j}$ are orthonormal under $P_0$, $\mathbb{E}_{P_\theta}[X_j] = \sum_{i=1}^d \theta_i \mathbb{E}_{P_0}[X_i X_j] = \theta_j$ and $\mathbb{E}_{P_\theta}[X_i X_j] = \mathbb{E}_{P_0}[X_i X_j] + \sum_{l=1}^d \theta_l \mathbb{E}_{P_0}[X_l X_i X_j] = 0$ for $i \neq j$.
3. Immediate: $\theta_0 \cdot \frac{1}{2} + \sum_{j=1}^d \theta_j (\frac{1}{2} + \frac{1}{2}\mathbf{1}(a = j)) = \frac{1}{2} + \frac{1}{2}\theta_a$.
4. For $\theta, \theta' \in \Delta_{d+1}^{(1/2)}$, $|\sum_{j=1}^d \theta_j x_j| \le \sum_{j=1}^d \theta_j = 1 - \theta_0 \le \frac{1}{2}$, so $1 + \langle \theta_{1:d}, x\rangle \in [\frac{1}{2}, \frac{3}{2}]$. Hence $2 = (2\sqrt{1/2})^2 \le (\sqrt{1+\langle \theta_{1:d}, x\rangle} + \sqrt{1+\langle \theta'_{1:d}, x\rangle})^2 \le (2\sqrt{3/2})^2 = 6$. Writing $\sqrt{a} - \sqrt{b} = \frac{a-b}{\sqrt{a}+\sqrt{b}}$ gives
   $$
   H^2(P_\theta, P_{\theta'}) = \frac{1}{2}\mathbb{E}_{P_0}\!\left[\frac{\langle \theta_{1:d} - \theta'_{1:d}, X\rangle^2}{\bigl(\sqrt{1 + \langle \theta_{1:d}, X\rangle} + \sqrt{1 + \langle \theta'_{1:d}, X\rangle}\bigr)^2}\right] \in \left[\frac{1}{12},\; \frac{1}{4}\right] \cdot \mathbb{E}_{P_0}\!\left[\langle \theta_{1:d} - \theta'_{1:d}, X\rangle^2\right],
   $$
   and $\mathbb{E}_{P_0}[\langle u, X\rangle^2] = \|u\|_2^2$ by Parseval's identity on $\{-1,+1\}^d$. Finally, $\mathrm{TV}(P_\theta, P_{\theta'}) = \frac{1}{2}\mathbb{E}_{P_0}[|\langle u, X\rangle|]$ satisfies $\frac{1}{2\sqrt{2}}\|u\|_2 \le \frac{1}{2}\mathbb{E}_{P_0}[|\langle u, X\rangle|] \le \frac{1}{2}\|u\|_2$ by Cauchy–Schwarz and Khintchine's inequality (Haagerup's optimal constant $1/\sqrt{2}$). $\blacksquare$

### Proposition 2.2. Algorithm 3 regression statistics
Write $\mathbf1=\mathbf1_{d+1}$. A first-transition target $V_{k,2}(x)\equiv c_k$ yields the feature $c_k\mathbf1$ and response $c_k$. In the reset version, the transition out of $x$ has feature $b_k\mathbf1$ and response $b_k=V_{k,3}(z)$, since each basis kernel takes it to $z$. Matched arm and terminal-outcome records and matched randomness therefore produce the same matrices and regression vectors by induction. In the three-stage description the same conclusion requires that the arm be chosen from eligible data. Through a policy using raw $x$, varying $x$ can vary the arm and thereby the matrix.

For the fixed realized data and fixed targets, write $M_k^-$ for the ridge Gram matrix with the first-transition updates removed. Then
$$
 M_k=M_k^-+\left(\sum_{t<k}c_t^2\right)\mathbf1\mathbf1^\top,\qquad
 u^\top M_k u=u^\top M_k^-u\quad\text{if }\mathbf1^\top u=0.
$$
Removing the reset updates too gives the same identity because they also add multiples of $\mathbf1\mathbf1^\top$. This is a primal quadratic form statement. The inverse form can change with unequal arm counts, and removing the updates in a new run can change the resulting trajectory through changes in the score or confidence radius. The lower bound uses the transcript argument in §1.1.

### Theorem 2 (Observation-Predictive Upper Bounds on $\mathcal{P}_{\mathrm{lin}}(d)$ and $\mathcal{P}_{\mathrm{lin}}^{(1)}(d)$)
Fix any $d \ge 2$ and $K \ge 1$.
1. **(Full Convex Simplex $\mathcal{P}_{\mathrm{lin}}(d)$ — Observation-Predictive Moment Estimation):** Consider the estimator $\mathcal{A}_{\mathrm{obs}}$ that observes $X_t := s_{t, 2} \in \{-1, +1\}^d$ at stage 1 of each episode $t$, forms the empirical stage-1 moment estimate $\hat\theta_{k, j} := \frac{1}{k-1}\sum_{t=1}^{k-1} X_{t, j}$ for $k \ge 2$ ($j \in [d]$), and plays $a_k := \arg\max_{j \in [d]} \hat\theta_{k, j}$ at the arm-decision layer (arbitrary $a_1 \in [d]$). Then
   $$
   \sup_{P^* \in \mathcal{P}_{\mathrm{lin}}(d)} \mathbb{E}_{P^*}[\mathrm{Reg}_K(\mathcal{A}_{\mathrm{obs}}, P^*)] \;\le\; 1 + 2\sqrt{2 K \ln(2 d K^2)} \;=\; O\!\left(\sqrt{K \ln(d K)}\right).
   $$
2. **One-sparse mixture, full-trajectory OMLE.** Maximize the candidate model's optimal start value over the compact set
   $$
    \mathcal B_{n+1}=\{P\in\mathcal P_{\mathrm{lin}}^{(1)}(d):
     \max_{Q\in\mathcal P_{\mathrm{lin}}^{(1)}(d)}\ell_n(Q)-\ell_n(P)\le\beta\},
     \qquad \beta=2\ln(2dK^3)+4
   $$
   at $n=k-1$ and play its greedy arm, using its optimistic ray index if there is a zero-gap tie. Here $\ell_n$ is the full-trajectory log-likelihood in §1.3. The expected regret is at most $1+2\sqrt{3\beta K}$.

*Proof.*

*Part 1 (Full simplex).* If $K=1$, the regret is at most $1/2$. For $K\ge2$, fix any $\theta^* \in \Delta_{d+1}$ and let $a^* \in \arg\max_{j \in [d]} \theta^*_j$. By Proposition 2.1(2), for each fixed $j \in [d]$, $X_{1, j}, \dots, X_{k-1, j}$ are i.i.d. in $[-1, +1]$ with mean $\theta^*_j$. By Hoeffding's inequality (range $b - a = 2$), for any $k \ge 2$ and $\delta \in (0, 1)$,
$$
\Pr\!\left(|\hat\theta_{k, j} - \theta^*_j| > \sqrt{\frac{2\ln(2 d K / \delta)}{k - 1}}\right) \le \frac{\delta}{d K}.
$$
By a union bound over all $j \in [d]$ and $k \in \{2, \dots, K\}$, the event $\mathcal{E} := \bigl\{\forall k \in \{2,\dots,K\},\; \forall j \in [d] : |\hat\theta_{k,j} - \theta^*_j| \le r_k\bigr\}$ where $r_k := \sqrt{\frac{2\ln(2 d K / \delta)}{k - 1}}$ holds with probability at least $1 - \delta$. On $\mathcal{E}$, since $\hat\theta_{k, a^*} \le \hat\theta_{k, a_k}$,
$$
\theta^*_{a^*} - \theta^*_{a_k} = (\theta^*_{a^*} - \hat\theta_{k, a^*}) + (\hat\theta_{k, a^*} - \hat\theta_{k, a_k}) + (\hat\theta_{k, a_k} - \theta^*_{a_k}) \le 2 r_k.
$$
By Proposition 2.1(3), the instantaneous regret at episode $k$ is $\frac{1}{2}(\theta^*_{a^*} - \theta^*_{a_k}) \le r_k$ (and at most $\frac{1}{2}$ at $k = 1$). Using $\sum_{k=2}^K \frac{1}{\sqrt{k-1}} \le 2\sqrt{K}$ and setting $\delta = 1/K$ (contributing at most $\frac{1}{2} K \cdot \frac{1}{K} = \frac{1}{2}$ on $\mathcal{E}^c$):
$$
\mathbb{E}_{P_{\theta^*}}[\mathrm{Reg}_K] \le \frac{1}{2} + \frac{1}{2} + \sum_{k=2}^K r_k \le 1 + 2\sqrt{2 K \ln(2 d K^2)}.
$$

*Part 2 (Full-trajectory OMLE on the one-sparse class).* Fix the true ray parameter $(j^*,\alpha^*)$. On each of the $d$ rays, use the grid $\alpha\in\{i/(2K):i=0,\ldots,K\}$ and $\delta=1/(2K)$. There are at most $2dK$ grid models. The conditional argument in §1.3 then yields the inequality
$$
 \tfrac12(\ell_n(\widetilde P)-\ell_n(P^*))
    + nH^2(D_{\widetilde P},D_{P^*}) \le \ln(4dK^3)
$$
simultaneously over all grid points and times with probability at least $1-\delta$. For any candidate $P$ choose the nearest grid point $\widetilde P$ on its ray, with $|\alpha-\widetilde\alpha|\le1/(4K)$. Each first-transition or outcome log term is $2$-Lipschitz in $\alpha$ along a ray. For the first factor this follows from $1+\alpha x_j\ge1/2$. For the Bernoulli factor the derivative of each probability has magnitude at most $1/2$ and both probabilities are at least $1/4$. Hence
$$
 \tfrac12|\ell_n(P)-\ell_n(\widetilde P)|\le n/(2K)\le1/2.
$$
By the Hellinger upper bound of Proposition 2.1, $H^2(D_P,D_{\widetilde P})\le1/(64K^2)$. The triangle inequality gives
$$
 \tfrac n2 H^2(D_P,D_{P^*})
 \le n H^2(D_{\widetilde P},D_{P^*})+\tfrac n{64K^2}.
$$
Consequently the event implies
$$
 \tfrac12(\ell_n(P)-\ell_n(P^*))+\tfrac n2 H^2(D_P,D_{P^*})
 \le \ln(4dK^3)+\tfrac12+\tfrac1{64}
 \le \tfrac{\beta}{2}
$$
for every candidate $P$ and $1\le n\le K$. The last inequality uses $\ln 2+\tfrac12+\tfrac1{64}<2$. Apply this to a likelihood maximizer to see that $P^*\in\mathcal B_{n+1}$. For any $P\in\mathcal B_{n+1}$, $\ell_n(P)\ge\ell_n(P^*)-\beta$, so the same inequality gives $H^2(D_P,D_{P^*})\le 2\beta/n$. These consequences also hold for the data-selected optimistic model. Continuity and compactness give existence of the stated maximizers. At $n=0$ every model belongs to the confidence set.

Let $P_{\theta_k}\in\mathcal B_k$, with $\theta_k=(1-\alpha_k)e_0+\alpha_k e_{j_k}$, be the optimistic model at episode $k = n + 1 \ge 2$. Since $P_{\theta^*}\in\mathcal B_k$ and $V^*_{\theta, 1}(s_0) = \frac{1}{2} + \frac{1}{2}\alpha$, optimism forces $\alpha_k \ge \alpha^*$. Whenever $j_k \neq j^*$, we have $\|\theta_{k, 1:d} - \theta^*_{1:d}\|_2^2 = \alpha_k^2 + (\alpha^*)^2 \ge 2(\alpha^*)^2$. Applying Proposition 2.1(4) ($H^2 \ge \frac{1}{12}\|\theta_{1:d} - \theta^*_{1:d}\|_2^2$) yields
   $$
   \frac{1}{6}(\alpha^*)^2 \le H^2(D_{P_{\theta_k}}, D_{P_{\theta^*}}) \le \frac{2\beta}{k - 1} \implies \frac{\alpha^*}{2} \le \sqrt{\frac{3\beta}{k - 1}}.
   $$
Thus at every episode $k \ge 2$, the instantaneous regret $\frac{\alpha^*}{2}\mathbf{1}(j_k \neq j^*)$ is bounded by $\sqrt{\frac{3\beta}{k-1}}$. Summing over $k = 1, \dots, K$ (at most $\frac{1}{2}$ at $k=1$ and at most $\frac12$ in expectation on the complement of the simultaneous event) gives
$$
\mathbb{E}_{P_{\theta^*}}[\mathrm{Reg}_K(\mathrm{OMLE}, P_{\theta^*})] \le 1 + \sum_{k=2}^K \sqrt{\frac{3\beta}{k - 1}} \le 1 + 2\sqrt{3 \beta K}. \qquad \blacksquare
$$

---

### Theorem 3. Minimax lower bounds under scalar feedback
Fix any $d \ge 2$ and $K \ge 1$.
1. **Value targets.** For every learner in the scalar value-targeted protocol of §1,
   $$
   \sup_{P^* \in \mathcal{P}_{\mathrm{lin}}^{(1)}(d)} \mathbb{E}_{P^*}[\mathrm{Reg}_K(\mathcal{A}_{\mathrm{VTR}}, P^*)] \;\ge\; \min\!\left(\frac{K}{16},\; \frac{\sqrt{3}}{32}\sqrt{d K}\right).
   $$
2. **Adaptive probes.** For every integer $m\ge2$ and every learner receiving one adaptive $m$-valued probe as in §1,
   $$
   \sup_{P^* \in \mathcal{P}_{\mathrm{lin}}^{(1)}(d)} \mathbb{E}_{P^*}[\mathrm{Reg}_K(\mathcal{A}_{\mathrm{probe}(m)}, P^*)] \;\ge\; \min\!\left(\frac{K}{16},\; \frac{1}{32}\sqrt{\frac{2 d K}{5\ln m}}\right).
   $$
In particular, since $\mathcal{P}_{\mathrm{lin}}^{(1)}(d) \subset \mathcal{P}_{\mathrm{lin}}(d)$, both lower bounds hold *a fortiori* on the full simplex class $\mathcal{P}_{\mathrm{lin}}(d)$.

*Proof.* We prove both parts simultaneously by setting $m = 1$ for any $\mathcal{A}_{\mathrm{VTR}}$ (since every $v_{k,2} \in \mathrm{span}(\mathcal{V}_2)$ is constant on $\mathcal{S}_2$ by Proposition 2.1(3), taking $m = 1$ distinct value) and $m \ge 2$ for $\mathcal{A}_{\mathrm{probe}(m)}$.

Fix $\varepsilon \in (0, 1/2]$ to be chosen below, and consider the $d+1$ hypotheses inside $\mathcal{P}_{\mathrm{lin}}^{(1)}(d)$: the null model $P_0 = P_{e_0}$ ($\alpha = 0$) and the $d$ 1-sparse alternatives $P_{\theta^{(j)}}$ where $\theta^{(j)} := (1 - \varepsilon)e_0 + \varepsilon e_j$ ($j = 1, \dots, d$). Let $\mathbb{P}_0$ and $\mathbb{P}_j$ denote the probability laws of the $K$-episode interaction transcript $\mathcal{H}_K=(Y_{1,1},A_1,B_1,\ldots,Y_{1,K},A_K,B_K)$ under $P_0$ and $P_{\theta^{(j)}}$, respectively, where $Y_{1,k} = v_k(X_k)$ is the $m$-valued probe output at stage 1 of episode $k$.

At each episode $k$, conditioned on $\mathcal{H}_{k-1}$:
- The learner's adaptive probe $v_k : \{-1,+1\}^d \to \{1, \dots, m\}$ is $\mathcal{H}_{k-1}$-measurable (with the independent random seed conditioned on as in §1.1), inducing pushforward laws $p_k$ under $P_0$ and $q_{j, k}$ under $P_{\theta^{(j)}}$.
- The arm $A_k \in \{1, \dots, d\}$ is $(\mathcal{H}_{k-1}, Y_{1,k})$-measurable, and conditioned on $A_k = a$, the law of $B_k$ differs between $\mathbb{P}_0$ and $\mathbb{P}_j$ *only* when $a = j$, where it is $\mathrm{Ber}(\frac{1}{2})$ vs. $\mathrm{Ber}(\frac{1+\varepsilon}{2})$.

Let $N_j := \sum_{k=1}^K \mathbf{1}(A_k = j)$, so $\sum_{j=1}^d N_j = K$. By the chain rule of KL divergence and Lemma 1(2):
$$
\mathrm{KL}(\mathbb{P}_0 \| \mathbb{P}_j) = \sum_{k=1}^K \mathbb{E}_0\!\left[\mathrm{KL}(p_k \| q_{j, k})\right] + \mathbb{E}_0[N_j] \cdot \mathrm{KL}\!\left(\mathrm{Ber}\!\left(\frac{1}{2}\right) \,\Big\|\, \mathrm{Ber}\!\left(\frac{1+\varepsilon}{2}\right)\right) \le \sum_{k=1}^K \mathbb{E}_0\!\left[\mathrm{KL}(p_k \| q_{j, k})\right] + \frac{2}{3}\varepsilon^2 \mathbb{E}_0[N_j].
$$
Summing over $j = 1, \dots, d$ and applying Lemma 3(2) pointwise to every realized $v_k$ (noting $\sum_{j=1}^d \mathrm{KL}(p_k \| q_{j, k}) \le 4\varepsilon^2 \ln m$, which equals $0$ when $m = 1$):
$$
\sum_{j=1}^d \mathrm{KL}(\mathbb{P}_0 \| \mathbb{P}_j) \le \sum_{k=1}^K 4\varepsilon^2 \ln m + \frac{2}{3}\varepsilon^2 K = K \varepsilon^2 \!\left(4\ln m + \frac{2}{3}\right).
$$
Applying Pinsker's inequality to $N_j / K \in [0, 1]$ and then Cauchy–Schwarz / Jensen over $j \in \{1, \dots, d\}$:
$$
\frac{1}{d}\sum_{j=1}^d \mathbb{E}_j[N_j] \le \frac{1}{d}\sum_{j=1}^d \mathbb{E}_0[N_j] + K \sqrt{\frac{1}{2d}\sum_{j=1}^d \mathrm{KL}(\mathbb{P}_0 \| \mathbb{P}_j)} \le \frac{K}{d} + K \varepsilon \sqrt{\frac{K(4\ln m + \frac{2}{3})}{2 d}}.
$$
Under $\mathbb{P}_j$, every action $a \neq j$ incurs instantaneous regret $\frac{\varepsilon}{2}$, so $\mathbb{E}_j[\mathrm{Reg}_K] = \frac{\varepsilon}{2}(K - \mathbb{E}_j[N_j])$. Since $d \ge 2$ implies $1 - \frac{1}{d} \ge \frac{1}{2}$,
$$
\sup_{P^* \in \mathcal{P}_{\mathrm{lin}}^{(1)}(d)} \mathbb{E}_{P^*}[\mathrm{Reg}_K] \ge \frac{1}{d}\sum_{j=1}^d \mathbb{E}_j[\mathrm{Reg}_K] \ge \frac{\varepsilon K}{2}\!\left(\frac{1}{2} - \varepsilon \sqrt{\frac{K(4\ln m + \frac{2}{3})}{2 d}}\right).
$$
Set $\varepsilon := \min\!\left(\frac{1}{2},\; \frac{1}{4}\sqrt{\frac{2 d}{K(4\ln m + \frac{2}{3})}}\right) \in (0, 1/2]$. Then the parenthesis is at least $\frac{1}{4}$, yielding
$$
\sup_{P^* \in \mathcal{P}_{\mathrm{lin}}^{(1)}(d)} \mathbb{E}_{P^*}[\mathrm{Reg}_K] \ge \frac{\varepsilon K}{8} = \min\!\left(\frac{K}{16},\; \frac{1}{32}\sqrt{\frac{2 d K}{4\ln m + \frac{2}{3}}}\right).
$$
- For $m = 1$ (all $\mathcal{A}_{\mathrm{VTR}}$): $4\ln 1 + \frac{2}{3} = \frac{2}{3}$, giving $\min\bigl(\frac{K}{16},\, \frac{\sqrt{3}}{32}\sqrt{d K}\bigr)$.
- For $m \ge 2$ (all $\mathcal{A}_{\mathrm{probe}(m)}$): since $\ln 2 \ge \frac{2}{3}$ (from Lemma 1(3) at $p = 1/3$), we have $4\ln m + \frac{2}{3} \le 5\ln m$, giving $\min\bigl(\frac{K}{16},\, \frac{1}{32}\sqrt{\frac{2 d K}{5\ln m}}\bigr)$. $\blacksquare$

**Remark 3.1 (Policy evaluation targets).** In the three-stage description, evaluating a fixed deterministic Markov policy in the linear mixture gives $x\mapsto \frac12+\frac12\theta_{\pi_2(x)}$, with at most $d$ values, or at most two on a one-sparse candidate. Theorem 3 therefore applies to one such target per episode if it is preselected from eligible data. In the reset witness, the evaluation of every fixed Markov policy is already constant at the observation layer. For a target chosen using raw $X$, the effective probe is the composite map from $X$ to the complete message. The finite-alphabet result applies if that map can be fixed, conditional on the seed and preceding eligible data, and takes at most $m$ values.

## 5. Theorem 4: Reconciliation with Linear-Mixture Minimax Optimality and Structural Characterization

How can the $\widetilde\Theta(d\sqrt{K})$ unrestricted minimax benchmark for broad linear-mixture classes at constant horizon, attained up to logarithms by variance-aware VTR in the usual large-$K$ regime, coexist with the separation in Theorems 2–3 on one fixed basis? The upper bounds for the observation-predictive learners here apply to the particular classes we construct. A lower bound against unrestricted learners on the broad class does not supply an upper bound for a specified observation-predictive protocol.

The hypercube construction shows how a different basis determines the global worst case. A separate information identity describes when an individual target retains the likelihood information.

### Theorem 4A (Universal Linear-Mixture Assouad Lower Bound)
For every $d \ge 1$ and $K \ge 1$, there exists a horizon-$H = 2$ linear mixture family $\mathcal{P}_{\mathrm{hc}}(d)$ with $2d+1$ basis kernels on which **every** learning algorithm $\mathcal{A}$ (including observation-predictive OMLE) incurs worst-case regret
$$
\inf_{\mathcal{A}} \sup_{P^* \in \mathcal{P}_{\mathrm{hc}}(d)} \mathbb{E}_{P^*}[\mathrm{Reg}_K(\mathcal{A}, P^*)] \;\ge\; \min\!\left(\frac{K}{8},\; \frac{\sqrt{6}}{32} d \sqrt{K}\right).
$$

*Proof.* Define $\mathcal{S}_1 = \{s_0\}$, $\mathcal{A}_1 = \{-1, +1\}^d$, $\mathcal{S}_2 = \{s_{\mathrm{good}}, s_{\mathrm{bad}}\}$, $r_1 = 0$, $r_2(s_{\mathrm{good}}) = 1$, $r_2(s_{\mathrm{bad}}) = 0$. Define the $2d + 1$ valid basis kernels
$$
P_0(s_{\mathrm{good}} \mid s_0, a) = \frac{1}{2}, \qquad P_j^+(s_{\mathrm{good}} \mid s_0, a) = \frac{1 + a_j}{2}, \qquad P_j^-(s_{\mathrm{good}} \mid s_0, a) = \frac{1 - a_j}{2} \quad (j = 1, \dots, d).
$$
Take $\mathcal{P}_{\mathrm{hc}}(d)$ to be the convex hull of the given kernels, independent of $K$. For the lower bound fix $\varepsilon := \min\bigl(\frac{1}{4\sqrt{d}},\, \frac{1}{2}\sqrt{\frac{3 d}{32 K}}\bigr)$. For each $\sigma \in \{-1, +1\}^d$ (representing $\theta = \varepsilon \sigma$), set simplex weights $w_j^+ := \frac{2\varepsilon}{\sqrt{d}}\mathbf{1}(\sigma_j = +1)$, $w_j^- := \frac{2\varepsilon}{\sqrt{d}}\mathbf{1}(\sigma_j = -1)$, and $w_0 := 1 - 2\varepsilon\sqrt{d} \ge \frac{1}{2}$ (since $\varepsilon\sqrt{d} \le \frac{1}{4}$). Then $w(\sigma) \in \Delta_{2d+1}$ and the mixture kernel is
$$
P_\sigma(s_{\mathrm{good}} \mid s_0, a) = \frac{1}{2} + \frac{\varepsilon}{\sqrt{d}}\sum_{j=1}^d \sigma_j a_j \in \left[\frac{1}{4},\; \frac{3}{4}\right].
$$
The unique optimal action under $P_\sigma$ is $a^*(\sigma) = \sigma$, and any action $a \in \{-1,+1\}^d$ incurs instantaneous regret $\frac{2\varepsilon}{\sqrt{d}}\sum_{j=1}^d \mathbf{1}(a_j \neq \sigma_j)$.

For any $\sigma \in \{-1, +1\}^d$ and coordinate $j \in \{1, \dots, d\}$, let $\sigma^{\oplus j}$ denote $\sigma$ with coordinate $j$ negated. For every action $a$, flipping $\sigma_j$ shifts $P_\sigma(s_{\mathrm{good}} \mid s_0, a)$ by $\frac{2\varepsilon}{\sqrt{d}}$ while keeping both probabilities in $[\frac{1}{4}, \frac{3}{4}]$, where $q(1-q) \ge \frac{3}{16}$. Hence by $\mathrm{KL}(\mathrm{Ber}(p) \| \mathrm{Ber}(q)) \le \chi^2(\mathrm{Ber}(p) \| \mathrm{Ber}(q)) = \frac{(p-q)^2}{q(1-q)}$,
$$
\mathrm{KL}\!\left(P_\sigma(\cdot \mid s_0, a) \,\|\, P_{\sigma^{\oplus j}}(\cdot \mid s_0, a)\right) \le \frac{4\varepsilon^2 / d}{3/16} = \frac{64}{3}\frac{\varepsilon^2}{d} \qquad \forall a \in \{-1, +1\}^d.
$$
By the chain rule of KL divergence over $K$ episodes, $\mathrm{KL}(\mathbb{P}_\sigma \| \mathbb{P}_{\sigma^{\oplus j}}) \le \frac{64 K \varepsilon^2}{3 d}$ for *every* learner $\mathcal{A}$ (even observing the full state $s_2$). Let $M_j^+ := \sum_{k=1}^K \mathbf{1}(A_{k, j} = +1)$ and $M_j^- := K - M_j^+$. For any pair $(\sigma, \sigma^{\oplus j})$ with $\sigma_j = +1$, Pinsker's inequality applied to $M_j^+ / K \in [0, 1]$ gives
$$
\mathbb{E}_\sigma[M_j^-] + \mathbb{E}_{\sigma^{\oplus j}}[M_j^+] = K - \left(\mathbb{E}_\sigma[M_j^+] - \mathbb{E}_{\sigma^{\oplus j}}[M_j^+]\right) \ge K\!\left(1 - \sqrt{\frac{1}{2}\mathrm{KL}(\mathbb{P}_\sigma \| \mathbb{P}_{\sigma^{\oplus j}})}\right) \ge K\!\left(1 - \varepsilon\sqrt{\frac{32 K}{3 d}}\right).
$$
Averaging over $\sigma \sim \mathrm{Unif}(\{-1, +1\}^d)$ (Assouad's method) and summing over $j = 1, \dots, d$:
$$
\frac{1}{2^d}\sum_\sigma \mathbb{E}_\sigma[\mathrm{Reg}_K] = \frac{2\varepsilon}{\sqrt{d}}\sum_{j=1}^d \frac{1}{2^d}\sum_\sigma \mathbb{E}_\sigma[\text{mistakes}_j] \ge \frac{2\varepsilon}{\sqrt{d}} \cdot d \cdot \frac{K}{2}\!\left(1 - \varepsilon\sqrt{\frac{32 K}{3 d}}\right) = \varepsilon K \sqrt{d}\!\left(1 - \varepsilon\sqrt{\frac{32 K}{3 d}}\right).
$$
By our choice of $\varepsilon$, $\varepsilon\sqrt{\frac{32 K}{3 d}} \le \frac{1}{2}$, so the parenthesis is $\ge \frac{1}{2}$, yielding
$$
\sup_{P^* \in \mathcal{P}_{\mathrm{hc}}(d)} \mathbb{E}_{P^*}[\mathrm{Reg}_K(\mathcal{A}, P^*)] \ge \frac{\varepsilon K \sqrt{d}}{2} = \min\!\left(\frac{K}{8},\; \frac{\sqrt{6}}{32} d \sqrt{K}\right). \qquad \blacksquare
$$

**Quantifier comparison.** The hypercube is a fixed-basis worst case for all algorithms at horizon two and forces $\Omega(\min\{K,d\sqrt K\})$ minimax regret. Its inclusion in larger linear-mixture classes explains how their global worst-case rate can agree with variance-aware VTR rates. A fixed basis where raw observation moments reveal every arm mean can still have the strict protocol separation of Theorems 2–3. The dimension here counts known basis components, while the simplex itself has smaller affine dimension.

### Theorem 4B (Value-Identifying Binary-Support Equivalence and Sufficiency Criterion)
Let $P, P' \in \mathcal{P}$ be transition kernels at $(s, a, h)$, and let $v : \mathcal{S}_{h+1} \to \mathbb{R}$ be any scalar value target.
1. **(Information-Theoretic Sufficiency Criterion):** Assume $P(\cdot \mid s, a) \ll P'(\cdot \mid s, a)$ with $\mathrm{KL}(P(\cdot \mid s, a) \| P'(\cdot \mid s, a)) < \infty$ (on finite spaces with $P'(x \mid s, a) > 0$ for all $x$). By the Data Processing Inequality,
   $$
   \mathrm{KL}\!\left(v(S')_P \,\|\, v(S')_{P'}\right) \;\le\; \mathrm{KL}\!\left(P(\cdot \mid s, a) \,\|\, P'(\cdot \mid s, a)\right),
   $$
   with equality if and only if the likelihood ratio $s' \mapsto \frac{dP(\cdot \mid s, a)}{dP'(\cdot \mid s, a)}(s')$ is measurable with respect to $\sigma(v)$ (equivalently on finite spaces, $P(x \mid s, a) / P'(x \mid s, a) = P(y \mid s, a) / P'(y \mid s, a)$ whenever $v(x) = v(y)$).
2. **(Exact Binary-Support Equivalence):** Suppose $P(\cdot \mid s, a)$ and $P'(\cdot \mid s, a)$ are both supported on a binary set $\{s_+, s_-\} \subseteq \mathcal{S}_{h+1}$ with value separation $\gamma := |v(s_+) - v(s_-)| > 0$ (as in $\mathcal{P}_{\mathrm{hc}}(d)$ of Theorem 4A, where $\gamma = 1$). Then:
   - *(Exact TV Identity)* $\langle P(\cdot \mid s, a) - P'(\cdot \mid s, a),\, v \rangle = \bigl(v(s_+) - v(s_-)\bigr)\bigl(P(s_+ \mid s, a) - P'(s_+ \mid s, a)\bigr)$, hence
     $$
     \left|\langle P(\cdot \mid s, a) - P'(\cdot \mid s, a),\, v \rangle\right| = \gamma \cdot \mathrm{TV}\!\left(P(\cdot \mid s, a),\, P'(\cdot \mid s, a)\right);
     $$
   - *(Zero Information Loss)* $v$ is bijective on $\{s_+, s_-\}$, so $\sigma(v) = 2^{\{s_+, s_-\}}$ and $\mathrm{KL}(v(S')_P \| v(S')_{P'}) = \mathrm{KL}(P(\cdot \mid s, a) \| P'(\cdot \mid s, a))$.

*Proof.* Part (1) follows on finite spaces from the fiberwise log-sum inequality: writing $P_r := \sum_{x : v(x) = r} P(x)$, $Q_r := \sum_{x : v(x) = r} P'(x)$, and $c_r := P_r / Q_r$ on each fiber $v^{-1}(r)$ with $P_r > 0$, the nonnegative gap $\sum_{x \in v^{-1}(r)} P(x)\bigl(\frac{c_r P'(x)}{P(x)} - 1 - \ln\frac{c_r P'(x)}{P(x)}\bigr)$ (extended by $c_r P'(x)$ where $P(x) = 0$) vanishes if and only if $P(x) / P'(x) = c_r$ for every $x \in v^{-1}(r)$ (equivalently, the Fisher–Neyman sufficiency condition for $\sigma(v)$). For Part (2), writing $p_1 = P(s_+ \mid s, a)$, $p_2 = P'(s_+ \mid s, a)$, $P(s_- \mid s, a) = 1 - p_1$, and $P'(s_- \mid s, a) = 1 - p_2$:
$$
\langle P - P', v \rangle = (p_1 v(s_+) + (1 - p_1) v(s_-)) - (p_2 v(s_+) + (1 - p_2) v(s_-)) = (p_1 - p_2)(v(s_+) - v(s_-)).
$$
Since $\mathrm{TV}(P, P') = |p_1 - p_2|$ on a 2-point support, taking absolute values gives $|\langle P - P', v \rangle| = \gamma \cdot \mathrm{TV}(P, P')$. Because $v(s_+) \neq v(s_-)$, $s' \mapsto v(s')$ is invertible on $\{s_+, s_-\}$, proving exact KL preservation. $\blacksquare$

If a target takes one common value on the union of the two supports, its pushforward carries zero KL. The lock and linear-mixture examples connect the information thereby discarded to the optimal arm via a shared unknown parameter. The data processing identity is a statement about a fixed experiment and target. The regret comparison follows from the trajectory lower bounds and constructive upper bounds above.

## References

- A. Ayoub, Z. Jia, C. Szepesvári, M. Wang, and L. F. Yang (2020). *Model-Based Reinforcement Learning with Value-Targeted Regression*. ICML 2020 (*PMLR* 119:463–474; `arXiv:2006.01107v1`).
- U. Haagerup (1981). *The Best Constants in the Khintchine Inequality*. *Studia Mathematica* 70(3):231–283.
- Q. Liu, P. Netrapalli, C. Szepesvári, and C. Jin (2022/2023). *Optimistic MLE: A Generic Model-based Algorithm for Partially Observable Sequential Decision Making*. STOC 2023 (`arXiv:2209.14997v3`).
- D. Russo and B. Van Roy (2013). *Eluder Dimension and the Sample Complexity of Optimistic Exploration*. NeurIPS 2013.
- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal, and J. Langford (2019). *Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*. COLT 2019 (`arXiv:1811.08540v3`).
- D. Zhou, Q. Gu, and C. Szepesvári (2021). *Nearly Minimax Optimal Reinforcement Learning for Linear Mixture Markov Decision Processes*. COLT 2021 (`arXiv:2012.08507`).
- D. Zhou and Q. Gu (2022). *Computationally Efficient Horizon-Free Reinforcement Learning for Linear Mixture MDPs*. NeurIPS 2022 (`arXiv:2205.11507v1`).
- R. Impagliazzo, C. Moore, and A. Russell. [An Entropic Proof of Chang’s Inequality](https://www.ias.edu/sites/default/files/math/csdm/11-12/rimpagliazzo_an_entropic_proof_of_changs_inequality.pdf).
