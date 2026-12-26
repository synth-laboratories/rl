# Finite-memory POMDP control with support-preserving quantization and single-stage converses

*Partial result for FrontierRL open question FRL-787, posed from Section 6 of Kutay, Eryilmaz, and Shroff, arXiv:2611.03414v1 (2 November 2026). Human technical review is pending. No priority claim is made.*

---

## Abstract

We construct a predictive finite-state controller whose error bound uses Hilbert's projective metric on each common support. It permits expansion in the total-variation bound used to analyze RECAP and permits a projective contraction coefficient of one. The construction requires a support-closed codebook within the memory budget. Strictly positive transitions give an explicit $O(2^{-B/(|\mathcal S|-1)})$ upper bound for the stated initial-belief class. A Bellman residual gives an alternative certificate for finite summaries that merge supports.

A cardinality converse sharpens a decision witness to the exact single-stage top-mass error, and a facility-location relaxation handles unequal Bellman losses. We compute exact curves for an exogenous-reveal model and a controlled active-probe model at high probe cost. For noisy beacon–odometry, we derive a new interval, explicitly evaluate two quotient controllers, and show a strict three-stage obstruction in a five-position noiseless example. The general exact curve, the low-cost active-probe optimum in all parameter regimes, and a universally matching construction remain open. The formal and analytical portions are identified in [the scope review](review/scope.md).

---

## 1. Setup, notation, and the primary results

Let $e=(P,O,r,\xi,\gamma)$ be a finite time-homogeneous POMDP with $0<\gamma<1$ and $0\le r(s,a)\le R_{\max}$. The pre-action history consists of observations and preceding actions as in the primary paper. A realized reward is outside this observation history unless included through the observation model. Write $\bar b_0=\xi$, $b_t=C_{Y_t}(\bar b_t)$, and $\bar b_{t+1}=P_{A_t}^{\mathsf T}b_t$, with $C_y(\bar b)(s)=O(y\mid s)\bar b(s)/p(y\mid\bar b)$ on feasible observations. For a $B$-bit FSC, $Z_0$ may depend on $Y_0$, the decision uses $(Z_t,Y_t)$, and $Z_{t+1}$ depends on $(Z_t,Y_t,A_t)$. Time-dependent randomized kernels are allowed. Put $J=2^B$ and $D_e(B)=V_e^\star-\sup_{\kappa\in\Pi_B}V_e^\kappa$.

Let $\ell(b,a)=V^\star(b)-Q^\star(b,a)$. The belief Bellman equation gives the difference of discounted returns as
$$
V_e^\star-V_e^\kappa=\sum_{t\ge0}\gamma^t\mathbb E_e^\kappa[\ell(b_t,A_t)] .
$$
Indeed, substitute $Q^\star(b_t,A_t)=r(b_t,A_t)+\gamma\mathbb E[V^\star(b_{t+1})\mid H_t,A_t]$, telescope through a finite horizon, and send the horizon to infinity using $|V^\star|\le R_{\max}/(1-\gamma)$. The controller uses private kernel randomization independent of the environment. Conditional on $H_t$, learning the current memory state induces no further information about the hidden state.

The primary paper's Theorem 1, equation (1), has both a fixed-controller law and an inner infimum over all $J$-ary history summaries. Appendix B, Corollary 1, justifies adding stagewise bounds before the outer infimum over FSCs. The public question displays a summed witness expression. We interpret its summary term with the source's inner infimum. In particular, for a selected witness at each time, its discounted contribution under controller $\kappa$ is $\gamma^t c_t^\kappa$, where
$$
c_t^\kappa = \eta\,\Pr^\kappa(E_t)\inf_{\substack{P_{\tilde Z_t\mid H_t}\\|\mathrm{supp}(\tilde Z_t)|\le J}}
\left(\frac{H(\Theta_t\mid Y_t,E_t)-I(\Theta_t;\tilde Z_t\mid Y_t,E_t)-1}{\log_2 N}\right)_+ .
$$
A witness of zero event probability contributes zero. For a family of valid witnesses, its sum under $\kappa$ precedes the controller infimum. One can then take the supremum over the selected families. For each observation $y$ an injective witness maps label $i$ to an optimal action $a^\star(i,y)$, and on the witness event every other action loses at least $\eta>0$. The paper's Proposition 1, equations (2)–(3), already uses cardinality counting for its uniform tracking example. Its Theorem 2, equation (7), studies an explicit TV correction estimate. [Primary paper, pp. 3–7, 10 and Appendix B](https://arxiv.org/pdf/2611.03414v1).

As a baseline, an arbitrary finite POMDP admits a horizon-truncated optimal policy with loss at most $\gamma^T R_{\max}/(1-\gamma)$. During the prefix the FSC stores the preceding observations and derives its preceding actions from its deterministic policy. Time-dependent maps reuse memory labels across times. At most $|\mathcal Y|^{T-1}$ memory states suffice for $T\ge1$, since the current observation is free. This baseline can establish decay, while the tight rate and recursion-specific achievability require additional arguments.

## 2. Predictive finite-memory upper bounds

### 2.1 What the regularized TV certificate requires

For a full-support anchor $\nu$ let $M$ count feasible observation symbols. The paper's equation (5) defines
$$
\Lambda_\delta=\max_{y:p(y\mid\nu)>0}\frac{2(1-\delta)}{\delta p(y\mid\nu)} .
$$
The feasible coordinates of $p(\cdot\mid\nu)$ sum to one, so the smallest is at most $1/M$. Thus $\Lambda_\delta\ge 2M(1-\delta)/\delta$, and $\gamma\Lambda_\delta<1$ implies $\delta>2\gamma M/(1+2\gamma M)$. At $\delta=0.02$ this certificate has $\Lambda_\delta\ge 98M$. In the exact-correction tube condition of Definition 5, a representative with $M_z\ge2$ feasible symbols similarly forces $\Lambda\ge2M_z$ because its tube radius is nonnegative.

If some feasible observation has positive likelihood constant across the states and $|\mathcal S|\ge2$, then the bias $\beta_\delta$ in equation (7) is at least $\delta(1-1/|\mathcal S|)$. To see this, correct the point mass at a least-mass anchor state. The observation leaves the point mass and its smoothed version unchanged. For $R_{\max}>0$ and $\gamma\Lambda_\delta<1$, the bias term alone exceeds $R_{\max}/(1-\gamma)$ whenever
$$
\gamma>\frac{\sqrt{4M^2+12M+1}-(2M+1)}{4M}.
$$
This follows by substituting $\beta_\delta\ge\delta/2$ and simplifying the quadratic $2M\gamma^2+(2M+1)\gamma-1>0$. For $M=2$ the threshold is $(\sqrt{41}-5)/8\simeq0.17539$. These restrictions concern the specified sufficient certificate of RECAP. For example, the observation map $O(y\mid 0)=1,\ O(y\mid 1)=0$ makes the feasible exact correction constant despite arbitrarily small positive observation probability. If $y$ has two positive-likelihood states $i,j$ and a zero-likelihood state $k$, the priors $(1-\epsilon)\delta_k+\epsilon\delta_i$ and $(1-\epsilon)\delta_k+\epsilon\delta_j$ instead have TV distance $\epsilon$ and corrections at distance one. [Primary paper, eqs. (5), (7), and Appendix E](https://arxiv.org/pdf/2611.03414v1).

### 2.2 A support-preserving predictive controller

For two distributions with the same nonempty support $U$, set
$$
h(b,b')=\max_{s\in U}\log\frac{b(s)}{b'(s)}
              -\min_{s\in U}\log\frac{b(s)}{b'(s)} .
$$
On each support this is a metric, with the triangle inequality following from subadditivity of the oscillation. Set $h=+\infty$ across different supports. The following facts give the filter estimate.

1. The feasible observations agree for equal-support priors. For any feasible $y$, the posterior support is $U\cap\{s:O(y\mid s)>0\}$. The likelihood terms cancel in the log-ratio oscillation, normalization adds a common constant, and restriction to the smaller support cannot increase oscillation.
2. If the prior likelihood ratios lie between $m>0$ and $M$, a nonnegative prediction matrix sends the two inputs to the same output support, with ratios still between $m$ and $M$. Hence prediction is nonexpansive. For a strictly positive $P_a$, Birkhoff's coefficient is $\tau_a=\tanh(\Delta(P_a)/4)$, where $\Delta(P_a)=\max_{i,j,u,v}\log [P_a(u\mid i)P_a(v\mid j)/(P_a(v\mid i)P_a(u\mid j))]$. We use $\tau_a=1$ in the general nonnegative case. The positive-matrix result extends to equal-support boundary inputs by adding the same positive vanishing mass to both and taking limits. [Birkhoff, 1957](https://doi.org/10.2307/1992971), [Bushell, 1973](https://doi.org/10.1007/BF00247467).
3. For $h=\log(M/m)$, total variation satisfies $\|b-b'\|_{\rm TV}\le\tanh(h/4)\le h/4$. For a direct calculation let $p=b'(\{b\ge b'\})$. TV is at most $\min((M-1)p,(1-m)(1-p))$, bounded by $(M-1)(1-m)/(M-m)$ away from $M=m=1$. For fixed $R=M/m$, this last quantity equals $(R+1-Rm-1/m)/(R-1)$. The AM–GM inequality bounds it by $(\sqrt R-1)/(\sqrt R+1)=\tanh(h/4)$. The bound is attained on the pair of reversed binary distributions with probabilities $\sqrt R/(1+\sqrt R)$ and $1/(1+\sqrt R)$. The sharp inequality is known for general probability measures. [Cohen and Fausti, 2023](https://arxiv.org/abs/2309.02413).
4. With first action fixed, $Q^\star(b,a)$ is the supremum of affine continuation-policy returns $\sum_s b(s)q(s)$ with $0\le q(s)\le R_{\max}/(1-\gamma)$. Each affine return is Lipschitz in TV with constant bounded by the span of $q$. Thus a common TV Lipschitz constant $L_Q\le R_{\max}/(1-\gamma)$ holds for all $Q^\star(\cdot,a)$ and their maximum. A planner having action-value error at most $\varepsilon_H$ yields $\ell(b,a)\le2\varepsilon_H+2L_Q\|b-\hat b\|_{\rm TV}$ when its action is greedy at $\hat b$. The truncated planner of the primary paper permits $\varepsilon_H=\gamma^H R_{\max}/(1-\gamma)$. [Primary paper, Appendix E, Proposition 11](https://arxiv.org/pdf/2611.03414v1).

**Predictive bound.** Take a codebook $\{\bar c_z\}_{z\in[J]}$, allowing fewer than $J$ entries, with the following support closure. Some representative shares the support of $\xi$. After every feasible exact correction of any representative followed by its chosen action's prediction, some representative shares the resulting support. The encoder chooses a nearest representative in $h$ on that support. Initialize with the encoder of $\xi$. At $(z,y)$, correct $\bar c_z$, apply the planner, and update the register by encoding the prediction. Arbitrary actions and updates complete the controller tables on infeasible inputs.

Denote the initial Hilbert error by $e_0$, the maximum one-step reprojection error of these representative updates by $\eta_h$, and $\tau=\max_a\tau_a$. The construction yields
$$
D_e(B)\le
  \frac{2\varepsilon_H}{1-\gamma}
  +\frac{2L_Q}{1-\gamma}\tanh\left(\frac{1-\gamma}{4}H_{\mathcal C}\right)
\le
  \frac{2\varepsilon_H}{1-\gamma}+\frac{L_Q}{2}H_{\mathcal C},
\qquad
H_{\mathcal C}=\frac{e_0+\gamma\eta_h/(1-\gamma)}{1-\gamma\tau}.
$$

Indeed, the true predictive prior and stored representative share support at initialization. For every observed $y$, correction preserves matching supports and bounds the posterior Hilbert distance $d_t$ by the predictive error $h_t$. Prediction compares the two posteriors under the same executed action. Reprojection and the triangle inequality give $h_{t+1}\le\tau h_t+\eta_h$. This proves the support invariant and recurrence by induction. The errors are nonnegative and at most $e_0+t\eta_h$. The discounted sums converge, and summing the recurrence gives $\sum_t\gamma^t d_t\le H_{\mathcal C}$, since $\gamma\tau\le\gamma<1$. Concavity of $\tanh(u/4)$ on $u\ge0$ allows Jensen with weights $(1-\gamma)\gamma^t$. Substituting in the performance-difference identity proves the bound. This includes $\tau=1$, provided the codebook satisfies the support condition. Its existence with small errors at a specified budget is a separate requirement.

### 2.3 A grid bound using positive transitions

Assume every transition row is strictly positive and $\xi$ lies in the convex hull of the rows over all actions. Set $d=|\mathcal S|-1\ge1$, and let $\Delta_{\rm all}$ be the maximum $h$ over any pair of such rows. The log coordinates $u_i=\ln(b_i/b_{|\mathcal S|})$, $i=1,\dots,d$, constrain all predictive priors and $\xi$ to a box of width at most $\Delta_{\rm all}$ in each coordinate. The underlying ratios of a mixture of rows are convex combinations of the row ratios, weighted by their reference-coordinate probabilities.

With $m=\lfloor 2^{B/d}\rfloor$ midpoint cells per dimension, softmax representatives use $m^d\le 2^B$ states. Every coordinate error is at most $\Delta_{\rm all}/(2m)$, so its oscillation after appending the reference error zero is at most $\Delta_{\rm all}/m$, or $\Delta_{\rm all}/(2m)$ if $d=1$. All representative updates have full predictive support. Choosing the exact greedy table and inserting these bounds for $e_0,\eta_h$ proves
$$
D_e(B)\le
\begin{cases}
L_Q\Delta_{\rm all}/[4(1-\gamma)(1-\gamma\tau)\,2^B], &d=1,\\
L_Q\Delta_{\rm all}/[2(1-\gamma)(1-\gamma\tau)\lfloor2^{B/d}\rfloor], &d\ge2 .
\end{cases}
$$
A one-state hidden model has zero gap. For a fixed positive model this is an explicit upper rate, with no matching lower rate implied.

The joint diameter cannot generally be replaced by the maximum within-action diameter. For example, let state and action both be binary, let $r(s,a)=\mathbf1\{s\ne a\}$, and take the two action kernels to reset the state laws to $(0.9,0.1)$ and $(0.1,0.9)$, respectively. Each observation reveals the state with probability $1/2$ and otherwise gives an erasure. The initial state is uniform. Each action matrix has diameter zero and their joint diameter is $2\ln 9$. Full history gives $3/4+\gamma(19/20)/(1-\gamma)$ because knowing the previous action gives the same optimized next-stage payoff under either action. Thus exact Bellman action gaps equal immediate reward gaps.

For a zero-bit controller let $u$ and $v$ be the probabilities of the correct initial action conditional on a revealed $0$ or $1$, respectively. Stage zero regret is at least $(2-u-v)/4$. At the next erasure, the two previous actions imply distinct optimal decisions with margin $4/5$. The current decision cannot condition on the previous action. Since $\Pr(A_0=1)\ge u/4$ and $\Pr(A_0=0)\ge v/4$, the unconditional stage-one regret is at least $\min(u,v)/10$. Consequently $D_e(0)\ge\gamma/10$ by $\min(u,v)\ge(u+v-1)_+$ and minimization over $u+v\in[0,2]$. For $\gamma=0.9$, a specific zero-bit policy gives $D_e(0)\le63/160$. On reveals it guesses optimally and on erasures it plays action zero at even times and action one at odd times. Its state-zero probabilities obey $d_{t+1}=0.9-0.4d_t-0.4\mathbf1\{t\text{ odd}\}$, $d_0=1/2$. Summing its rewards gives $8.90625$ against the full-history value $9.30$. This comparison only needs the strict positivity of $D_e(0)$.

### 2.4 Bellman residuals for summaries that can merge supports

Fix a deterministic FSC update $\varphi$, an initial memory kernel, and a finite surrogate on $(z,y)$ with reward $\hat r(z,y,a)$ and next-observation law $\hat p(y'\mid z,y,a)$. Its next memory is $z'=\varphi(z,y,a)$. Let $\hat V^\star$ be its optimum and $\hat\kappa$ its greedy controller. Define
$$
\Delta(b,z,y,a)=|r(b,a)-\hat r(z,y,a)|+
 \gamma\left|\sum_{y'}(p(y'\mid P_a^{\mathsf T}b)-\hat p(y'\mid z,y,a))\,\hat V^\star(z',y')\right|.
$$
Under the true optimal policy, drive the same memory update with the true actions. Since $\hat V^\star\ge\hat Q^\star(\cdot,A_t^\star)$, subtract the surrogate Bellman equation from the true optimum's equation. After taking expectations, each difference at time $t$ is at most the expected $\Delta_t$ plus $\gamma$ times the difference at time $t+1$. Under $\hat\kappa$, subtract the true policy-value equation from the greedy surrogate equation to obtain the opposite difference recursion, with the residual measured on this second trajectory. Bounded values allow telescoping and the two expected initial surrogate values agree. Therefore
$$
D_e(B)\le V_e^\star-V_e^{\hat\kappa}
 \le \mathbb E_{\pi^\star}\sum_t\gamma^t\Delta_t
      +\mathbb E_{\hat\kappa}\sum_t\gamma^t\Delta_t .
$$
The transition pairing is bounded by the span of $\hat V^\star(z',\cdot)$ times the TV distance between the two next-observation laws, by subtracting the midpoint of that function. If a predictive-belief partition is forward invariant under all actions, a common bound $M_\Delta$ on feasible cell residuals yields $2M_\Delta/(1-\gamma)$.

One application is a persistent mode $\theta$ revealed only initially, followed by operations on a finite hidden state $X$ with mode-dependent rewards. A one-step flag in the hidden state implements the initial reveal in a homogeneous POMDP. Use slots for a set $S$ of known modes and one slot for the pooled set $U$, together with $K_X$ operational states per slot. The total number of states is $K_X(|S|+\mathbf1_{U\ne\varnothing})$. On a nonempty $U$ of positive prior mass, require a common conditional initial law of $X_0$, common operational transition and observation kernels, and a fallback policy that ignores the exact mode even at time zero. An operational policy then induces the same $(X_t,Y_t^{\rm op},A_t)$ law in all pooled modes. Replace their rewards by the prior-weighted average. If $\bar\pi_U$ is the exact optimal operational policy for this pooled model, its loss against mode-aware control is $\sum_{\theta\in U}\mu_0(\theta)(V^\star_\theta-V_\theta^{\bar\pi_U})$. Each slot's conditional Hilbert approximation bound adds to this with its prior weight. In particular, the sum of quantization errors is at most the largest of the individual bounds. When the pooled conditional initial laws or kernels vary, an executable common fallback still gives the direct bound obtained by charging its actual conditional losses. The averaged-reward identity requires the common conditional law.


## 3. Single-stage converses

### 3.1 Decision witnesses and an exact cardinality error

For a law $p$ on $N$ labels and an integer $J\ge1$, let
$$
E_J(p)=\sum_{i>J}p_{(i)}
     =\max_{\lambda\ge0}\left(\sum_i\min(p_i,\lambda)-J\lambda\right),
$$
with decreasing order statistics. For any set $S$ of size at most $J$, the dual objective is at most $\sum_{i\notin S}p_i$, since the contributions from $S$ are at most $J\lambda$. Choose $S$ to be the top $J$, and $\lambda=p_{(J)}$ when $J\le N$, or zero when $J>N$, to attain equality.

At a fixed time, condition on $Y_t=y$ and a witness event of positive conditional probability. Let $p_i$ be the resulting label law. If $\pi(i\mid z,y)$ is the probability of selecting the optimal action for label $i$, then $\sum_i\pi(i\mid z,y)\le1$ by injectivity. For any randomized encoder the conditional success is at most $\sum_i p_i\,\min(1,\sum_z\pi(i\mid z,y))$. These coefficients are in $[0,1]$ and sum to at most $J$, so this is at most the top $J$ mass. A free single-stage encoder attains it by encoding those $J$ labels distinctly and pooling the remaining labels in any used cell. Multiplying by $\eta$, the event frequency, and $\gamma^t$ gives a discounted witness lower bound. It also bounds the paper's conditional Bellman gap using its stagewise optimal action selector on $(z,y)$. Summing over time and taking the infimum over FSCs yields a bound on $D_e(B)$. The conditional laws used in the bound remain controller-dependent in a controlled POMDP.

Define $L_{\rm F}^{\rm MI}(p,B)=[(H(p)-B-1)/\log_2N]_+$, $L_{\rm F}(p,B)$ as the corresponding Fano expression minimized over $J$-ary summary channels, and $D_{\rm RD}(p,B)$ as the least Hamming error over channels with $I(\Theta;\hat\Theta)\le B$. Then
$$
 L_{\rm F}^{\rm MI}\le D_{\rm RD}\le E_J,\qquad
 L_{\rm F}^{\rm MI}\le L_{\rm F}\le E_J .
$$
For the first lower bound use Fano on an arbitrary mutual-information-constrained channel. The second lower bound uses $I(\Theta;Z)\le\log_2J$. The top-$J$ encoder, followed by decoding, is feasible for $D_{\rm RD}$. Applying Fano to that encoder and its decoder gives
$$
L_{\rm F}\le E_J(p)\,\frac{\log_2(N-1)}{\log_2 N}\quad(N\ge2).
$$
In the conditional version the encoder can use $y$, since it is a relaxed history summary. Fano conditioned on $(y,E_t)$, followed by averaging and using $h_2(u)\le1$, gives the same coefficient times the mean error. Thus the gap is strict for a fixed witness and controller when that mean is positive. Here $D_{\rm RD}$ refers to the Shannon test-channel optimum, which can be computed by Blahut–Arimoto methods.

The two relaxations $L_{\rm F}$ and $D_{\rm RD}$ are incomparable. A uniform law on four labels at $B=1$ has $L_{\rm F}=0$ and $D_{\rm RD}>0$. In the other direction use $N=1023$, $J=8$ and $p=(0.85,0.15/1022,\ldots)$. Its entropy is $h_2(0.15)+0.15\log_2(1022)<3$, so perfect decoding is admissible for $D_{\rm RD}$. The maximum mutual information into an eight-symbol output is attained by a deterministic map, since mutual information is convex in the channel at fixed input law. For any such map one output has mass at least $0.85$, so its entropy is at most $h_2(0.15)+0.15\log_2 7$. The remaining Fano numerator is at least $0.15\log_2(1022/7)-1>0$.

### 3.2 A facility-location lower bound for general action losses

For fixed $t,y$, replace the actual action by an action minimizing expected Bellman loss given $(Z_t,y)$. This replacement evaluates actions using the original controller's trajectory law and can only lower the conditional loss. It selects at most $J$ distinct actions across memory states. Allow a relaxed encoder to choose the best action from those actions at each belief. Then
$$
V_e^\star-V_e^\kappa \ \ge\
\sum_t\gamma^t\sum_y\mathbb P^\kappa(Y_t=y)\,
 \min_{\substack{\varnothing\ne A_y\subseteq\mathcal A\\|A_y|\le J}}
 \mathbb E^\kappa\big[\min_{a\in A_y}\ell(b_t,a)\mid Y_t=y\big].
$$
Zero-probability terms have value zero. For a finite conditional belief law with probabilities $q_i$ and losses $L_{ij}$, write $x_{ij}$ for row-to-action assignments and $v_j$ for chosen actions. The objective is $\sum_{ij}q_iL_{ij}x_{ij}$ with $\sum_jx_{ij}=1,\ 0\le x_{ij}\le v_j,\ \sum_jv_j\le J$. Relaxing $v_j\in\{0,1\}$ to $v_j\in[0,1]$ gives a finite feasible bounded LP. By strong LP duality its value is
$$
 \max_{\substack{\alpha_i\in\mathbb R,\ \lambda,\mu_j\ge0\\
           \sum_i(\alpha_i-q_iL_{ij})_+\le\lambda+\mu_j\ \forall j}}
        \left(\sum_i\alpha_i-J\lambda-\sum_j\mu_j\right).
$$
The expression eliminates the nonnegative multipliers for $x_{ij}\le v_j$ by taking their smallest feasible values $(\alpha_i-q_iL_{ij})_+$. This relaxation gives a lower bound on the action-set optimum. For $L_{ij}=\eta_i\mathbf1\{j\ne i\}$, one can put $x_{ii}=v_i$ and distribute the remaining row mass over other available capacities whenever $\sum_jv_j\ge1$. The objective becomes $\sum_i q_i\eta_i(1-v_i)$, minimized by allocating the top $J$ weights integrally. This yields the same threshold formula as in §3.1 with weights $q_i\eta_i$. In general the integer optimum is a single-stage relaxation of the recursive control problem. The $J$ actions can be picked afresh for each conditional law without exhibiting an FSC that realizes all such choices.

### 3.3 Exact exogenous-reveal curves and Fano examples

Initialize a hidden label $\Theta$ from a law $w$ and reveal it at time zero. At each later time, with probability $p$, draw a fresh independent label from $w$ and reveal it. Otherwise retain the label and give a common blank. The current reveal flag is part of the hidden state. Correct guesses earn one and actions are otherwise irrelevant. With $\beta=\gamma(1-p)$, full history knows the label, and at each blank the policy-independent label law is $w$. The cardinality bound and a controller that stores the top $J$ labels on reveals give
$$
 D_e(B)=\frac{\beta}{1-\gamma}E_J(w).
$$
On a reveal the action can be correct even when its label has no dedicated persistent state. For each omitted label the controller encodes a retained fallback label.

For a two-tier example take $N/J$ integral, $N>J$, and a prior of $(1-\epsilon)/J$ on each of the first $J$ labels and $\epsilon/(N-J)$ on each of the rest, with $0<\epsilon\le1-J/N$. The exact gap equals $\beta\epsilon/(1-\gamma)$. For the witness on all labels at a blank, a partition with one heavy label plus $N/J-1$ light labels per cell yields $J$ equiprobable codes, attaining mutual information $B$. Thus the exact Fano relaxation for this witness is zero exactly when $h_2(\epsilon)+\epsilon\log_2(N/J-1)\le1$. For example $N=16,J=4,\epsilon=0.18$ gives a zero bound for the all-label witness. The witness on its 12 tail labels instead has a positive Fano contribution, since its smallest possible residual entropy is $\log_2(12/4)=\log_2 3>1$. The choice of witness matters when comparing optimized converses.

The primary paper's noiseless divisible beacon model also has a uniform witness. If $N=2^m$ and $B=m-1$, its normalized exact loss and top-mass tail are both $1/2$, while the Fano expression for the uniform witness is zero. The Shannon Hamming optimum is $\Theta(1/m)$. The symmetric channel makes $h_2(D)+D\log_2(N-1)=1$ sharp on the small-error branch. The Fano lower bound holds for every channel, and choosing a uniform error over the other $N-1$ letters makes the output uniform and attains equality. At $B=m-2$, the normalized true loss is $3/4$, and the full uniform-witness Fano bound is $1/m$. The ratio for this witness is $3m/4$. The normalization is $\gamma(1-q)/(1-\gamma)$ with beacon probability $q$. [Primary paper, Proposition 1 and Appendix C](https://arxiv.org/pdf/2611.03414v1).

## 4. A controlled active-probe family

A persistent rule $\Theta$ is sampled from decreasing positive weights $w_1,\dots,w_M$. At each transition, independently, with probability $p\in[0,1)$ it resets to a fresh sample from $w$ and the observation is a reset flag with blank readout. At time zero the observation is also a reset flag with blank readout. With probability $1-p$ the rule persists, the reset flag is off, and the next readout is the rule if the last action was probe or blank otherwise. This is a homogeneous finite POMDP with hidden state consisting of the rule, current readout, and reset flag. Probe earns $R_{\max}-c$ for $c>0$. A guess earns $R_{\max}$ if correct and $R_{\max}-1$ otherwise, where $R_{\max}=\max(1,c)$. The action controls the readout and the ability to retain a currently known rule in future observations.

Let $\beta=\gamma(1-p)$, $K=\min(J,M)$, $W_k=\sum_{i=1}^k w_i$ with $W_0=0$, and $g=c-(1-w_1)/(1-\beta)$. Put $\Delta_0=(-g)_+$. Inside an epoch that starts at a reset, using $\beta$ discounts both time and survival. The unconditional discount weight of all epoch starts is
$$
1+\sum_{t\ge1}\gamma^t p=\frac{1-\beta}{1-\gamma}.
$$
This formula includes the no-reset case $p=0$.

Before the first probe the rule is independent of the controller's observations, memory and action choices in the epoch. Conditional on the epoch start and initial memory, its law is $w$. Work with the virtual within-epoch run in which no reset occurs and weight step $k$ by $\beta^k$. If the first probe occurs after $T$ steps, the upper bound is a convex combination of the never-probe benchmark and the best feasible probe-first continuation, with second weight $\beta^T$. This remains valid at $T=\infty$ with weight zero. With full memory the best probe-first continuation pays $c$ and thereafter is correct throughout the epoch. So the full-history value is
$$
V_e^\star=\frac{1-\beta}{1-\gamma}
  \left[\frac{R_{\max}}{1-\beta}-\min\left(c,\frac{1-w_1}{1-\beta}\right)\right].
$$

For the memory constraint, start the no-reset clock with the first probe at step zero. For each label $\theta$, let $q_k(\theta)$ be the probe probability at $k$, $s_k(\theta)$ the correct-guess probability, and $m_k(\theta)$ the probability of a correct guess preceded by a nonprobe. At $k\ge2$, the latter uses a common blank. Summing its conditional success probabilities across labels gives $\sum_\theta m_k(\theta)\le J$, since $m_k(\theta)\le\sum_z\pi_k(\theta\mid z,\mathrm{blank})$ for each label. Also $s_k\le q_{k-1}+m_k$ and $q_k+s_k\le1$. The regret $\ell_k=1-q_k-s_k+cq_k$ therefore satisfies, for $0\le\lambda\le1$,
$$
\ell_k\ge \lambda(1-m_k)+(c-\lambda)q_k-\lambda q_{k-1}\quad(k\ge2),\qquad
\ell_1\ge c q_1.
$$
With weights $\beta^k$, the coefficients left over for $q_1$ and $q_k$ ($k\ge2$) are $\beta(c-\beta\lambda)$ and $\beta^k(c-(1+\beta)\lambda)$. Choosing $\lambda=\min(1,c/(1+\beta))$ makes them nonnegative. Since $\sum_\theta w_\theta m_k(\theta)\le W_K$, the extra per-epoch loss after initiating a probe is bounded below by $\lambda\beta^2(1-W_K)/(1-\beta)$. The argument is uniform over time-dependent randomized controllers.

### 4.1 Exact high-cost curve

When $c\ge1+\beta$, the lower bound has $\lambda=1$. After a probe, guess correctly using the free observation, then retain the top $K$ rules, pooling other rules into one of the used states. This loses one per step starting at stage two on the omitted tail, attaining the lower bound relative to the full-memory probe plan. Comparing with the never-probe policy gives
$$
D_e(B)=\frac{1-\beta}{1-\gamma}
  \min\!\left(\left(\frac{1-w_1}{1-\beta}-c\right)_+,\,
                \frac{\beta^2}{1-\beta}(1-W_K)\right).
$$
When the full-memory optimum strictly prefers to probe, the budgeted controller uses a best-guess policy below the first $B$ for which the second term reaches or falls below the first. At and above that budget the single-probe policy is optimal, with both policies optimal at a tie. The discrete slope of $1-W_K$ in $K$ on the probing branch is $-w_{K+1}$.

### 4.2 Bounds at low probe cost

For $0<c<1+\beta$ the same proof gives
$$
\frac{1-\beta}{1-\gamma}\min(\Delta_0,\Delta_L)
\le D_e(B)\le
\frac{1-\beta}{1-\gamma}\min(\Delta_0,\Delta_A,\Delta_B,\Delta_C),
$$
where
$$
\Delta_L=\frac{\beta^2c}{1-\beta^2}(1-W_K),\qquad
\Delta_A=\frac{\beta^2}{1-\beta}(1-W_K),\qquad
\Delta_B=\frac{\beta^2c}{1-\beta^2}(1-W_{K-1}),\qquad
\Delta_C=\frac{\beta c}{1-\beta}(1-W_K).
$$
The policies for $\Delta_0$ and $\Delta_A$ are the no-probe and single-probe policies. For $\Delta_B$, retain $K-1$ rules and dedicate the last slot to re-probing on each blank for the remaining rules. It guesses correctly on their readout steps and pays $c$ at stages $2,4,\dots$. For $\Delta_C$, retain all $K$ top rules. When a tail rule arrives on the first readout, immediately probe to keep the readout available at the next stage, and repeat during that epoch. This pays $c$ from stage one on tail rules. The reset observation makes these policies executable without an extra register for phase or time.

When $\min(\Delta_0,\Delta_L)>0$ the ratio between the displayed upper and lower bounds is at most
$$
\min\left(\frac{1+\beta}{c},\frac{1-W_{K-1}}{1-W_K},\frac{1+\beta}{\beta}\right).
$$
If the lower bound vanishes, a matching upper bound also vanishes. For positive tail mass, policy C beats A exactly when $c<\beta$, and beats B exactly when $(1-W_K)/(1-W_{K-1})<\beta/(1+\beta)$. For example $\beta=0.8$, $w=(0.45,0.45,0.10)$, $c=0.1$, $K=2$ meets both strict inequalities. These are comparisons of achievable values and a converse, with exact optimality at high probe cost and wherever the low-cost bounds agree.



## 5. Noisy beacon–odometry and a nondivisible obstruction

The model is Kutay et al.'s Appendix C. In $\mathbb Z_n$, $X_0$ is uniform and observed by a clean beacon. At $t\ge1$, an independent uniform increment on $D=\{-m,\ldots,m\}$, $m\ge1,\ n\ge2m+1$, moves the position. A beacon is selected with probability $q\in(0,1)$, otherwise an odometry reading. Either reading is erased with probability $p\in[0,1)$, independently. A clean beacon reveals $X_t$. Clean odometry reveals the increment. Reward is one for a correct position guess. Dynamics and observations are independent of the action. [Primary paper, Appendix C](https://arxiv.org/pdf/2611.03414v1).

### 5.1 Multi-erasure bounds

On a step $t$ without a clean beacon, let $\alpha_t^{(r)}$ be the probability of exactly $r$ erasures since the last clean beacon, counting a current erasure. With clean odometry probability $\rho=(1-q)(1-p)$, the generating polynomial for these weights is
$$
\sum_r \alpha_t^{(r)} z^r=(\rho+pz)^t+q(1-p)\sum_{\ell=1}^{t-1}(\rho+pz)^\ell .
$$
The power $t$ accounts for the initial clean beacon. Each other summand accounts for the most recent clean beacon at $t-\ell$, followed by $\ell$ steps without a clean beacon. Let $U_r$ be the $r$-fold circular convolution of the uniform step law, with $U_0=\delta_0$, and $M_r=\max_x U_r(x)$. The full history identifies $X_{\rm cl}$, the last clean beacon position plus all subsequent observed increments, and gives $X_t=X_{\rm cl}+W_r$ with $W_r\sim U_r$. Hidden increments after the last clean beacon are independent of the clean history even given the readout pattern. This follows from independent increments and readout modes, since the only post-beacon observations are increment values at disjoint indices and position-independent mode and erasure symbols. Since actions and memory depend only on observations and private randomization, they supply no extra evidence about those erased increments. The full-history optimum guesses a posterior mode at every step, giving
$$
V_e^\star=1+\sum_{t\ge1}\gamma^t\left[q(1-p)+\sum_{r=0}^t\alpha_t^{(r)} M_r\right].
$$

Conditional on the erasure-count event and the current observation $y$, $X_{\rm cl}$ is uniform on $\mathbb Z_n$ by translation equivariance. Let $P(z\mid x)$ be the conditional memory channel given $X_{\rm cl}=x$, with this event and observation fixed. The conditional success probability is
$$
\frac1n\sum_{x,z,a}P(z\mid x)\pi_t(a\mid z,y)U_r(a-x)
 \ \le\ \frac1n\sum_{z,a}\pi_t(a\mid z,y)\sum_x U_r(a-x)
 \ \le\ J/n .
$$
It is also at most $M_r$. Summing the resulting regret gives
$$
D_e(B)\ge\sum_{t\ge1}\gamma^t\sum_{r=0}^t\alpha_t^{(r)}(M_r-J/n)_+ .
$$
The $r=0$ part is the primary paper's Proposition 3. The extension is strict for $p>0$ and $J/n<1/(2m+1)$, since already $t=r=1$ has positive weight and $M_1=1/(2m+1)$.

### 5.2 Quotient controllers and the maximizing erasure shift

Suppose $J\mid n$. Let $G=J\mathbb Z_n$, the subgroup of size $n/J$. The fixed quotient controller in Definition 4 stores the current position coset at each clean beacon, adds each clean increment, and leaves the register unchanged on an erasure. Its guesses use the current clean beacon directly, or a fixed representative of the updated coset elsewhere. On the erasure-count event, its success is $J/n$ times $\mathbb P(W_r\in G)$. Conditional on its coset, the clean position is uniform there and independent of $W_r$. Thus its exact gap is
$$
 \sum_{t\ge1}\gamma^t\sum_{r=0}^t\alpha_t^{(r)}
           \left(M_r-\frac{J}{n}\mathbb P(W_r\in G)\right).
$$

At no extra memory cost, add $c$ modulo $J$ before guessing and updating on every erasure. The position of the guessed coset relative to the clean position coset is then $rc$, with success $J/n$ times $\mathbb P(W_r\in rc+G)$. The same constant $c$ attains a maximum over cosets for every $r$. Take $c=0$ for $J=1$ or $m\bmod J<J/2$, and $c=J/2$ otherwise. To verify this, project the one-step law to $\mathbb Z_J$. For even $J$, a centered interval of $2m+1$ integers contributes full periods and a remainder from $-u$ to $u$ for $u=m\bmod J$. If $u<J/2$, its extra mass is uniform on the centered interval of radius $u$. If $u\ge J/2$, it contributes one more uniform period plus mass uniformly distributed on the interval of radius $u-J/2$ around $J/2$. Hence the projected step is a mixture of the uniform law and an interval law shifted by $c$.

The uniform law absorbs convolution with a probability law. Convolution also preserves symmetric unimodality of the unshifted interval laws. To check the latter, decompose a symmetric unimodal nonnegative function into a constant plus nonnegative multiples of indicators of centered intervals. For interval radii $a,b<J/2$, the difference between the convolution of their indicators at $x$ and $x+1$, for $0\le x<J/2$, is $\mathbf 1_{[-a,a]}(x-b)-\mathbf 1_{[-a,a]}(x+b+1)$ on the group. The circular distance to zero of the first argument is at most that of the second, since $J-1-x-b\ge|x-b|$. The difference is nonnegative, and symmetry follows from symmetry of the factors. Induction yields a maximum at $rc$ for the projected $r$-step law. The $J=1$ case is immediate. Consequently
$$
D_e(B)\le
 \sum_{t\ge1}\gamma^t\sum_{r=0}^t\alpha_t^{(r)}
        \left(M_r-\frac{J}{n}\max_y\mathbb P(W_r\in y+G)\right).
$$
When $p>0$, $J\ge2$, and $c=J/2$, the one-erasure term improves strictly on the fixed quotient controller. When $c=0$ the two controllers agree. These are exact evaluations of specific controllers. The general noisy optimum can fall between the lower and upper bounds.

For $n=16,m=1,p=0.2,q=0.1,\gamma=0.9,J=2$, the computed interval is approximately $[3.7062,3.9631]$, compared with $[2.7706,7.8842]$ from Propositions 3–4 of the primary paper. The fixed quotient gap is approximately $4.0703$. The endpoints can be evaluated by finite sums with a geometric discounted remainder. The verification suite also evaluates the two controller gaps via linear systems on the finite closed-loop chain.

### 5.3 The five-position example

Take $n=5,m=1,p=0,J=2$. Condition on there being only clean odometry readings at times $1,\dots,t$, of probability $(1-q)^t$, for $t=1,2,3$. The current increment is independent of $(Z_t,X_{t-1})$ under this event. The best success at time $t$ is
$\operatorname{acc}_t=\sum_{z\in\{0,1\}}\max_x\Pr(Z_t=z,X_{t-1}=x\mid\text{odometry only})$.
Let the initial memory channel encode $X_0$ at the end of the clean beacon step. At each later stage, absorb the action kernel into the memory update. Both operations are allowed for randomized time-dependent FSCs.

The truncated weighted sum of success is convex in each stochastic kernel separately, because each joint law depends affinely on one kernel with the others fixed, and a maximum of coordinates is convex. Replacing kernels in order by maximizing vertices therefore reduces the bound to deterministic encoders and updates. For exact enumeration define integer counts $C_1(z,x)=\mathbf1\{z=\nu(x)\}$, and for each deterministic transition $f_t$ on the two memory states and three increments set
$$
 C_{t+1}(z',x')=\sum_{z,d:\,f_t(z,d)=z'}C_t(z,x'-d).
$$
The success is $\sum_z\max_x C_t(z,x)/(5\cdot3^{t-1})$. The check loops over all $32$ initial binary maps and all $64$ maps at each of the next two steps. A blank-cell encoder has $\operatorname{acc}_1=1/5$. After relabeling the memory cells and rotating the cycle, the other initial partitions have smaller cell $\{0\}$, $\{0,1\}$, or $\{0,2\}$. Their largest relevant successes are $1/3$ at stage two for the singleton and $1/3$, $17/45$ at stage three for the two pairs when stage two attains $2/5$. If stage two is below $2/5$, integer counts imply it is at most $1/3$. This proves a lower bound on the weighted deficit, which extends by separate convexity. The five-position Lean target checks this weighted inequality.

There is also a sharp single-stage argument. For a deterministic pair of updates, stage-three success could equal $2/5=18/45$ only if the two final memory cells each identified a different position perfectly, with all nine increment pairs for each of these two positions. If their positions are $x$ and $x'$, fix increments $d_1,d_2$. The initial bits at $x-d_1-d_2$ and $x'-d_1-d_2$ must differ, since both see exactly the same two subsequent inputs. The possible sums exhaust $\mathbb Z_5$. Translation by the nonzero $x'-x$ generates an odd cycle of length five, which cannot be two-colored by opposite bits on every edge. Thus $\operatorname{acc}_3\le17/45$ by integer counting. Maximizing stage-three success alone is separately convex in each channel, so this bound also holds under randomization.

For attainment, store one on $\{0,2\}$ and zero elsewhere. Flip the bit on a zero increment at the first update and on a nonzero increment at the second. The final count rows in position order $0,\ldots,4$ are $(8,0,8,3,3)$ and $(1,9,1,6,6)$. The successes are $(2/5,2/5,17/45)$. Hence the least possible maximum deficit among the three stages is $1/45$, including randomized controllers. This extra equality is an analytic consequence of the odd-cycle argument.

Every nonbeacon stage already has the primary counting regret $1-2/5$. The odometry-only events refine the lower bound at the first three times by at least $\gamma^3(1-q)^3/45$ in total, since all three event-discount weights are at least $\gamma^3(1-q)^3$. It follows that
$$
D_e(1)\ge \frac{\gamma(1-q)}{1-\gamma}\left(1-\frac25\right)
                +\frac{\gamma^3(1-q)^3}{45}.
$$
This gives a strict nondivisible example. It leaves a necessity theorem for every nondivisible cycle parameter and an exact optimal curve on this example open.

## 6. Scope of the answer and verification

The constructions and converses above use the observation and persistent-memory semantics of Definition 1 in the primary paper. The positive-transition rate concerns an explicit codebook and class of initial beliefs. The high-cost active-probe and exogenous-reveal families have exact rates at every budget. For noisy tracking the lower bound and the quotient upper bound can differ. In a general controlled POMDP the converse depends on the FSC's induced law and optimizing the single-stage encoder can violate the recursive memory constraint. A general tight rate-distortion law or matching construction remains open.

The [scope review](review/scope.md) records the Lean theorem targets and the boundary between their formal statements and the POMDP derivations above. The [literature review](review/literature.md) records source correspondence and prior art. [Worked examples](exercise.md) give small calculations for the main bounds.
