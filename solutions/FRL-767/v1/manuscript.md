# How much can a factored planning oracle buy?

**Main results.** There are two different readings of the proposed rate. Keeping them separate changes the answer. Write $K$ for the episode count, $H$ for horizon, $T=HK$, $d$ for the number of next-state factors and

$$
J_i=|X[Z_i]|,\qquad D=\sum_{i=1}^d J_i,\qquad w_i=|S_i|,\qquad W=\max_i w_i .
$$

For simplicity this overview takes rewards as known. We give the following results for stationary transition tables.

* **Yes to oracle efficiency.** With an exact finite-horizon factored planner, one can achieve the variance-based leading order $H\sqrt{DK}$ up to logarithms **including the flat state and action cardinalities**. We give a polynomial-space implementation and a direct reduction to binary-action, bounded-fan-in planning queries. The learner can commit to a Markov policy for the episode. There is no table of flat states and no loop over them in the learner or in the construction of its queries.
* **No to dropping the extra dimension cost in general.** On a family with binary actions, one known binary reward and an acyclic dependency graph, the lower bound is
  $$
  c H\min\{K,\sqrt{D\min(W,d)K}\}.
  $$
  This holds for every learner, even with unlimited computation. It matches the better of two oracle bounds in leading order, up to logs of the compact parameters on this family. In particular for $W$ proportional to $d$, a factor of order $\sqrt W$ really is needed if the allowed logs are only of compact parameters. The source of the extra cost is a decision **before** observing the draw that tests many directions of one unknown distribution.
* **Arbitrary graphs.** We give an exact graph-dependent minimax characterization by a sequence of computable lower bounds with explicit errors tending to zero, and a polynomial planning-oracle reduction to within any additive tolerance for history-dependent learning. We also give direct lower bounds from paths, a zero versus square-root dichotomy at fixed dimensions, and the quantitative acyclic family above. The characterization is a finite experiment calculation, not a simple formula in the scope sizes.
* **Unknown scopes.** With no separation assumptions the number of candidate scopes can enter under a square root. A different optimistic algorithm charges the prediction errors to the scope and cell actually used. It achieves an upper bound with $\sum_i w_i\sum_{Z\in\mathcal C_i}|X[Z]|$ in place of $D$, up to logs of the explicit dimensions, where $\mathcal C_i$ is the candidate list for row factor $i$. We give matching dependence on the number of scopes in a one-unknown-binary-output family, prove an obstruction to adapting to the smallest scope size, and give the general sharp variational bound for unions of graphs. We make no claim of a matching monomial in all the size parameters of every union.

## 1. Models, sources and the logarithm

There are finite product states and actions, with the state and action coordinates together denoted by $x$. Conditional on $x$, next-state components are independent, each sampled from the row indexed by its parent word. Each step has expected reward in $[0,1]$. The basic setting has a known reward computable in polynomial space from compact data, for example the average of local tables. For unknown rewards with known scopes we allow an average of individually observed $[0,1]$ components, as in [Chen et al., Definition 2](https://arxiv.org/pdf/2008.13319v3#page=3). Statistical arguments need their stated conditional means. For finite rational implementations, known rewards may be given by local rational tables or by a polynomial-space evaluation algorithm returning polynomial-bit rationals. Unknown reward observations can be independent Bernoulli components. For the regret upper bounds a bounded observed component may also be converted to a bit with that conditional mean. We specify the experiment for exact minimax calculations in §7.

Regret is the expected loss relative to an optimal policy of the true MDP from each episode's initial state. Reset distributions are fixed independently of the past, including a point mass. For the upper bounds by optimism we may start planning after seeing the current initial state. We use the normal factorization into state and action coordinates for the path examples. A graph specifies allowed dependencies, with no requirement that every edge be used. The question does not prescribe reward scopes, feedback, starting laws or a fixed graph that must be preserved by oracle queries. These details affect the answer. Throughout, the planner is allowed auxiliary factored instances of polynomial description size and polynomial horizon and need only return an optimal first action. We distinguish exact and approximate oracle use below.

[Rosenberg and Mansour, Theorem 3 and §6](https://proceedings.neurips.cc/paper_files/paper/2021/file/5c936263f3428a40227908d5a3847c0b-Paper.pdf#page=9) study **continuing average reward**, use enlarged planning instances and give a worst-case construction. Their scope bound in that theorem is $1+\max(m,\log d)$ and they count ordinary actions separately. In episodic notation the factor $H$ in $H\sqrt{DK}=\sqrt{HDT}$ cannot silently be discarded. An action coordinate included in a parent word is already counted in $J_i$. [Tian, Qian and Sra, Theorems 4–7](https://arxiv.org/pdf/2006.13405v1#page=10) identify degenerate structures and give lower bounds using influence loops.

For the statistical target, [Chen et al., Algorithm 1 and Theorem 2](https://arxiv.org/pdf/2008.13319v3#page=7) use a logarithm containing $|\mathcal S||\mathcal A|$. The state contribution alone is $\sum_i\log w_i$. Calling this a logarithmic loss while excluding powers of $d$ in the very same comparison can be misleading. We give a separate proof with explicit additive terms and an independent lower bound. We use no inference that a policy or value function for every factored instance has a short explicit table.

## 2. A planning query for a space-bounded computation

We first prove the computational ingredient. A deterministic computation of one output bit that halts and uses $s$ bits of configuration, with a polynomial-size one-step circuit, can be answered by **one** exact factored planning query of size and horizon polynomial in $s$ and the circuit size. Increase $s$ to include program control and head positions. Make acceptance a unique configuration, clean up before entering it, and make both halting states stationary. Pad the step budget to $2^s$ by the configuration count. The initial and accepting configurations are known.

At the root the agent chooses a sure comparison experiment or a verification experiment. In verification the current claim is reachability from $u$ to $v$ in $2^j$ steps. For $j>0$ the agent writes a midpoint configuration, one bit per step. **After** the midpoint is fixed, a fair coin retains one of the two halves and decreases $j$. At $j=0$ the deterministic local transition test pays one for success. Invalid encodings can be interpreted by a total transition circuit sending them to rejection. A true claim pays one under optimal play. From a false claim at least one half must be false, so even optimal success is at most $1-2^{-j}$ by induction. The comparison choice pays a known $1-2^{-s-1}$, or uses $s+1$ fair coins and fails only on all tails. Hence the initial optimal action identifies the bit strictly.

This is an ordinary fully observed factored MDP. Unroll the polynomial-length verifier, replacing every Boolean operation by a fan-in-two gate on earlier registers. A fresh state bit at the next layer copies a wire, reads the current binary action, draws a fresh fair coin or evaluates one gate. Align predecessors by copy chains. Only the designated bit of an action at a writing step matters. Wires for later coins are generated only when needed, and each coin is drawn once and then copied. The layered circuit has polynomially many gates and delays. It can use stationary tables by giving every wire its own factor whose useful value occurs at its prescribed depth. Gate the terminal reward by a pulse delayed from the initial state. No within-layer conditional dependence is required. The construction and each verification path are polynomial. An oracle's own implementation may of course be expensive. The gap separating the two actions can be exponentially small, so this reduction need not work for an inverse-polynomial-accuracy planner. This is a direct application of the configuration argument underlying polynomial-space hardness of succinct planning. See also [Liberatore, introduction](https://cdn.aaai.org/AAAI/2002/AAAI02-041.pdf#page=1).

We use this reduction in two ways. The leading variance rate in §3 uses space polynomial in the compact description, $H$ and $\log(T/\delta)$. Section 7 gives a minimax reduction using polynomial space in **$T$ itself** and inverse tolerance. In either case the number of planning queries per episode is at most $H$ times the bits in an action. The stronger dependence of the latter query size on $T$ is relevant for a learner with a small per-episode computation budget.

## 3. A variance-rate Markov learner

Assume $d\ge1$ and $0<\delta<1$. We first give a high-probability bound on the sum of conditional episode regrets. Write $J^r_j$ for the number of cells of unknown reward component $j$, with $m_r$ components averaged. Omit all reward terms for known rewards. Use natural logarithms except for bit counts. Let $L\ge1$ be an integer of order

$$
1+\log\!\left(\frac{100 H (T+1)^2
  (1+D W+\sum_j J^r_j+d|\mathcal S||\mathcal A|)}{\delta}\right)
$$

at least the displayed quantity. A binary bit-length upper bound suffices. Let $L_r$ be the analogous bound using only $100(T+1)^2(1+\sum_j J^r_j)/\delta$ inside the log. With absolute constants the bound is

$$
O\!\left(
 H\sqrt{KDL\log(2T)}
 + H^2 d W D L\log(2T)
 + \frac{1}{m_r}\sum_j\left[
 \sqrt{J^r_j T L_r}+H J^r_j\right]
 + H^2\log(2/\delta)+1
 \right).
$$

The bound can always be capped at $HK$. In particular this is a **leading-order** result. It displays the burn-in and the full size in the logarithm.

### 3.1. Row estimates and a fixed target

At episode start form all empirical factors, with any fixed distribution for a zero count. Denote the true and empirical product laws at $x$ by $P,Q$. Use $n_i=1\vee N_i(x[Z_i])$ from previous episodes and $Z=\sum_i L/n_i$. For rewards let $\widehat r$ be the empirical average and let $b$ be the average of the local radii $\min(1,2\sqrt{L_r/(1\vee N^r_j)})$. All these symbols may depend on the episode and $x$.

On one event of probability at least $1-\delta/2$, simultaneously at every state-action pair, stage and episode,

$$
|\widehat r-r|\le b,\quad
h(P,Q)\le4\sqrt{W Z},\qquad
|(Q-P)V^*_{h+1}|\le
2\sqrt{Z}\,\sigma_P(V^*_{h+1})+24H d W Z .
\tag{1}
$$

Here $h(P,Q)^2=\sum_y(\sqrt{P(y)}-\sqrt{Q(y)})^2$ and $\sigma_P$ is standard deviation. The use of $h$ as a stage index is distinguished by its argument. For the remainder of a one-step calculation put $V=V^*_{h+1}$.

To see (1), apply the scalar Bernstein bound at each possible positive prefix length of the observations of a cell, both to outcome indicators and to the **fixed** functions $f_i(y)=\mathbb E_P[V\mid S'_i=y]$ defined by averaging the other true rows, including at null outcomes. One may expose an independent tape of draws per transition cell, or use the conditional moment bound at its successive visit times. The latter also handles reward components with conditional means, using Hoeffding's bound. A stopped tape can be continued with extra draws of the specified law for the prefix argument. The two-sided bounds use $\sqrt{2\,\operatorname{Var}(f_i)L/n_i}+2HL/(3n_i)$, with the range in place of $H$ for indicators. For $N_i=0$ use the trivial range bound, increasing the linear coefficient to $2$. Union bounding over factors, cells, tests, stages and prefixes gives the stated event. In particular only the test of $f_i$ uses the full pair count.

If $p$ is one true probability, the indicator bound implies $|\sqrt p-\sqrt q|\le4\sqrt{L/n_i}$ for its estimate $q$. For $p\ge L/n_i$ divide the absolute error by $\sqrt p$, and otherwise bound both square roots directly. Affinities multiply, hence squared Hellinger distances subadd for products. This proves the second estimate. For the third use the first-order expansion around the **true** factors. The first-order terms are $(Q_i-P_i) f_i$. The centered one-coordinate projections are orthogonal by independence and each has inner product with $V-PV$ equal to its squared norm. Thus $\sum_i\operatorname{Var}_{P_i}(f_i)\le\operatorname{Var}_P(V)$. Cauchy-Schwarz controls the sum of square-root terms. In the telescoping expansion, replacing previous empirical factors by true ones in each term costs in total at most

$$
H\sum_{i<j}\|Q_i-P_i\|_1\|Q_j-P_j\|_1 .
$$

For this last bound, at positive counts the previous square-root argument in fact gives $3\sqrt{L/n_i}$, since $\sqrt2+2/3<3$ and $1+\sqrt2+2/3<9$. At zero counts use one. Thus $\|Q_i-P_i\|_1\le6\sqrt{W L/n_i}$ by Cauchy-Schwarz. The pair sum including $H$ is at most $18 H d W Z$.

### 3.2. The computable bonus

Take terminal upper and lower functions $U,L_0$ equal to zero. For the next-stage arrays let $w=U-L_0$ and use

$$
B=b+2\sqrt{Z}\bigl(\sigma_Q U+\sqrt{Q w^2}\bigr)+64 H d W Z.
$$

Use clipped upper and lower action values $\widehat r+Q U+B$ and $\widehat r+Q L_0-B$, clipped to $[0,H]$. Round upper values outwards and lower values downwards on a dyadic mesh, with total numerical slack at most $\epsilon=(T+1)^{-2}$ per side. Take the maximum of each separately and act by a fixed tie rule at the upper maximum.

For any fixed function $0\le f\le H$,

$$
|\sigma_P f-\sigma_Q f|\le H h(P,Q),\qquad
|\sqrt{P f^2}-\sqrt{Q f^2}|\le H h(P,Q).
$$

Use the triangle inequality on square-root-weighted vectors, taking for standard deviation the minimum over centers in $[0,H]$. Given $L_0\le V\le U$, we have $\sigma_P V\le \sigma_Q U+\sqrt{Qw^2}+Hh(P,Q)$. Thus $|\widehat r-r+(Q-P)V|\le B$ by (1). Backward induction proves that the next-stage inequalities hold at every stage, including clipping and rounding.

For the opposite estimate,

$$
B\le b+2\sqrt Z\,\sigma_P V+4\sqrt{Z P w^2}+96H d W Z .
$$

Indeed use $\sigma_Q U\le \sigma_P V+Hh(P,Q)+\sqrt{Qw^2}$ and transfer the last norm. For either $f=w$ or $f=U-V$ the identity $Q-P=2\sqrt P(\sqrt Q-\sqrt P)+(\sqrt Q-\sqrt P)^2$ gives

$$
|(Q-P)f|\le 8\sqrt{W Z P w^2}+16 H W Z .
$$

For the actual upper-greedy action write $e_h=U_h-V_h^\pi$ and $w_h=U_h-L_{0,h}$. Before taking the minimum with any trivial range bound, the width is at most $2B+Qw+2\epsilon$, and the policy error is at most $2B+P e_{h+1}+|(Q-P)(U-V)|+\epsilon$. The lower action estimate used here is no greater than the lower maximum. Combining and using $w^2\le H w$ and $2uv\le u^2+v^2$ yields, for an absolute $C$,

$$
e_h+w_h\le (1+1/H)P(e_{h+1}+w_{h+1})+
 C\left[b+\sqrt Z\,\sigma_P V+ H^2 d W Z+\epsilon\right].
\tag{2}
$$

The coefficient of $P w$ contributed by the mixed terms is bounded by $1/H$ by choosing the other coefficient sufficiently large. For example $32\sqrt{WZH P w}\le P w/H+256H^2 W Z$. One can cap the additive term in (2) by $2H$ since the left side is bounded by $2H$ and the next-stage term is nonnegative.

### 3.3. Accounting and oracle implementation

Unrolling (2) costs a factor at most $\mathrm e$. We record a useful elementary martingale fact. For adapted $0\le Y_k\le B_0$ and predictable means $\mu_k$, except with probability $\rho$,

$$
\sum_k\mu_k\le2\sum_kY_k+2B_0\log(1/\rho).
\tag{3}
$$

For the reverse inequality interchange $Y,\mu$ on the left and right with the same constants. Apply the secant bounds on $[0,1]$ for $\exp(-x)$ and $\exp(x)$ respectively, multiply conditional moment bounds and use Markov's inequality, since $1-e^{-1}\ge1/2$ and $e-1\le2$. Each direction gets its own failure budget. Apply (3) to the episode sum of capped additive terms in (2), bounded by $2H^2$. They are defined as functions of the starting history and the path even on exceptional histories. The good estimation event is used only afterwards.

On each path at most $2HD$ steps have any pertinent transition count below $H$ at episode start. Charge such steps at $2H$. For every other visit the start count is at least half the live count, and summing reciprocals gives $\sum Z\le C D L\log(2T)$ on those steps. The analogous sum of $b$ over visits is at most $C\sum_j(H J^r_j+\sqrt{J^r_j T L_r})/m_r$ by summing inverse square roots and applying Cauchy-Schwarz across cells.

For any chosen policy the conditional expected sum of $\sigma_P^2(V^*_{h+1})$ in one episode is at most $2H^2$. Indeed set $a_h=V^*_h(s_h)$ and $m_h=P V^*_{h+1}(x_h)$. Then $0\le m_h\le a_h\le H$ and

$$
\sigma_P^2(V^*_{h+1})\le P(V^*_{h+1})^2-a_h^2+2H(a_h-m_h).
$$

Here $P(V^*_{h+1})^2$ means the expectation of the square. Both sums telescope in expectation. The actual episode sum is at most $H^3$, so the reverse of (3) bounds its total by $4KH^2+2H^3\log(4/\delta)$. Use failure budgets $\delta/4$ each way. Applying Cauchy-Schwarz to $\sum\sqrt Z\,\sigma_P V$ gives the claimed leading term. The contribution from $H^3\log(4/\delta)$ fits in the displayed additive bound since $L$ dominates $\log(4/\delta)$ and $D\ge1$.

For the oracle implementation store only the cell counts, outcome counts and reward counts. To compute one bit of the greedy action, define a space-bounded calculation by backward recursion, with deterministic ties. Expectations of rounded successor values and their squares can be evaluated by branching on successive coordinate draws and summing the weighted continuations, reusing space. For a fixed $x$ the product denominator has bit length $O(d\log(2T))$ before the dyadic value denominator. Thus sums of any intermediate subtree use polynomial bits at that level, with another polynomial factor in stack space for the recursion depth $H$. Action maxima use the same space by branching on the action coordinates. Only the value at the requested argument need be returned. Compute the two square-root contributions to a safe absolute error by rational bisection, add the error bound to the bonus, and round to a sufficiently fine dyadic mesh. For example approximate **each entire** radical contribution (including reward averaging) to within $\epsilon/(16(m_r+2))$, increase by that tolerance and round the final action bounds outwards with mesh at most $\epsilon/4$. These conventions define one exact deterministic bit program. Section 2 compiles it into polynomial-size queries without executing the full recursion. This point matters because running the space-bounded program directly could still take exponential time.

## 4. An alternative with unknown parent sets

Here is a separate algorithm, useful even when the graph is known. It does not use a uniform concentration bound indexed by flat state-action pairs. We give the proof for known rewards, and describe the extension to reward factors below.

Allow any explicit nonempty candidate family $\mathcal C_i$ containing a true scope for each unknown factor. Each **cell** $c=(i,Z,u)$ specifies a candidate scope and a word in $X[Z]$. Define

$$
C=\sum_i\sum_{Z\in\mathcal C_i}|X[Z]|,\qquad
F=\sum_i w_i\sum_{Z\in\mathcal C_i}|X[Z]|.
$$

Only unknown factors are included. With probability at least $1-\delta$ the sum of conditional episode regrets is at most

$$
O\!\left(H\min\{K,\,1+\sqrt{KF}\,\log(2(T+1)(F+1)/\delta)\}\right).
\tag{4}
$$

In particular the number of candidate sets can enter **inside** the square root even without any identifiable gap. A full list of size-$m$ supersets suffices for unknown scopes of size at most $m$. No bound here presumes that the learner discovers the true graph. The time for this implementation may depend polynomially on the length of the explicit list.

### 4.1. Global prediction and disjoint local tests

For each factor $i$ use as a reference predictor $p'_t$ a uniform mixture of the candidate-scope sequence predictors. The latter use Laplace probabilities $(N_y+1)/(N+w_i)$ separately for each cell, on **all** observations of the factor at that scope. Update the mixture weights by predictive likelihood. The contexts may be adaptive. The reference is positive and known before each draw. Write $p_t$ for the true conditional law of that factor and $Y_t$ for its observed output. For every realized sequence, almost surely,

$$
\sum_{t=1}^T\log\frac{p_t(Y_t)}{p'_t(Y_t)}
 \le \log|\mathcal C_i|+w_i J_i^*\log(T+w_i),
\tag{5}
$$

where $J_i^*$ counts the cells of one true scope. Indeed the product of mixture probabilities is the average of the component products. For a cell with counts $(n_y)$ summing to $n$, the Laplace product is $(w_i-1)!\prod_y n_y!/(n+w_i-1)!$. The multinomial probability of these counts is at most one, so the ratio of the true product to the Laplace product is at most $\binom{n+w_i-1}{w_i-1}$. Multiplication proves (5), without independence of selected contexts.

Use a common dyadic denominator $M$ between $16(F+1)(T+1)^4$ and twice that. Each proposed categorical row $q$ is on this grid with entries at least $1/M$. A true row has a representative with $q(y)\ge(1-w_i/M)p(y)$ for all $y$, by rounding down $(M-w_i)p(y)$, adding one and distributing any leftover units. For known factors we use their given rows unchanged.

At the beginning of an episode choose an optimistic model, one scope per unknown factor and a table of grid rows. For the whole episode, the **selected** cell for that factor at $x$ is the cell of the chosen scope evaluated at $x$. This partitions the sample times of each factor into predictable bins. At each potential cell only the previously **selected** observations at that cell are used to test a proposal. If their indices are $I_c$, the statistic is

$$
S_c(q)=\sum_{t\in I_c}\log\frac{p'_t(Y_t)}{q(Y_t)}.
$$

Require $S_c(q)\le B_0+1$, with $B_0=\log(10(C+1)(T+1)^2/\delta)$, allowing an extra unit for conservative numerical evaluation. The oracle maximizes the episode value over the admissible models and their policies. Specify a default if the set is empty. Play an optimal Markov policy for the chosen model, recording the cells it uses. The reference predictors keep using **all** data, including data assigned to other cells in this partition.

For each true-scope cell the product of $p'_t(Y_t)/p_t(Y_t)$ over its selected times is a nonnegative supermartingale. This follows by conditioning just before a draw, with zero-probability outcomes omitted. Thus by a union bound over cells and prefixes it stays below $\exp B_0$ with high probability. Replacing $p$ by its grid representative adds at most $2T w_i/M\le1$ to the log. The true model's representative is therefore always admissible on this event. The total variation change at a step is at most $\sum_i w_i/M\le F/M$ by coupling. Its total optimism shortfall over the run is at most $KH^2 F/M\le1$.

### 4.2. A single prediction budget pays for all selected bins

For a prefix of selected visits let $A_c=\sum_{t\in I_c}\log(p_t(Y_t)/p'_t(Y_t))$, and let $A_c^{\rm end}$ denote the terminal sum. With high probability every prefix satisfies

$$
A_c\le A_c^{\rm end}+B_0.
\tag{6}
$$

For each deterministic starting time use the same predictive-ratio supermartingale on the **suffix**, now for every selected bin, and union bound over starting times. The true conditional laws can vary arbitrarily inside a wrong bin. The suffix inequality still holds. This permits a different last useful prefix in every bin without paying a global model-selection penalty in each.

For any particular grid $q$ and selected cell $c$, the square-root likelihood identity is

$$
\mathbb E_t\sqrt{q(Y_t)/p_t(Y_t)}
 =1-h^2(p_t,q)/2.
$$

Consequently multiplying these ratios with compensators $\exp(h^2(p_t,q)/2)$ over the selected visits yields another nonnegative supermartingale. Markov and a union bound over prefixes, cells and the at most $(M+1)^{w_i}$ choices per cell give

$$
\sum_{t\in I_c}h^2(p_t,q)
 \le \sum_{t\in I_c}\log\frac{p_t(Y_t)}{q(Y_t)}+2B_i,
\quad B_i=B_0+w_i\log(M+1).
\tag{7}
$$

Together the three union bounds so far cost at most $3\delta/10$. Every accepted row at an episode start satisfies

$$
\sum_{t\in I_c}h^2(p_t,q)\le R_c,\qquad
R_c=A_c^{\rm end}+2B_0+2+2B_i .
$$

The $R_c$ are nonnegative by (6) at the empty prefix. Crucially, summing them uses (5) **once per factor** because the bins partition the visits. With $\Lambda=\log(2(T+1)(F+1)/\delta)$ we obtain $\sum_c R_c=O(F\Lambda)$.

### 4.3. From old samples to the actual transitions

Let $q_k$ denote the selected grid row at a cell in an episode using it. For each cell ignore its last episode with positive visits and any episode where its new count exceeds its entire previous selected count $n$. Charge such episodes at one each. This costs $O(C\log(2T))$ since such a count more than doubles after the first positive one. The last episode's row $q_f$ fits **all** selected observations up to its start within $R_c$. For every remaining positive batch, the triangle inequality for square-root vectors, squared and summed over the $n$ previous visits, gives

$$
n h^2(q_k,q_f)\le4R_c .
$$

Thus on an observation in that batch,

$$
h^2(p_t,q_k)\le 2h^2(p_t,q_f)+8R_c/n .
$$

The first term sums to at most $2R_c$ and the second costs $O(R_c\log(2T))$ since the selected batch size is at most $n$. This is an inequality for actual observations' **conditional distributions**. There is no assumption that a wrong scope was homogeneous. Summing over cells proves the pathwise estimate

$$
\sum_k \min\left(1,\sum_{t\in k}\sum_i h^2(p_{ti},q_{ki}(x_t))\right)
 \le C_1 F\Lambda^2 .
\tag{8}
$$

Here $C_1$ is an absolute constant. Empty bins need no last row. An ignored bin-episode pays for the full cap of that episode.

### 4.4. Why a capped conditional sum suffices

Fix the episode history at the start, the optimistic model and its policy. Write $d_k$ for the expectation under the true process of the capped quantity in (8), conditional on that history. By (3) with bound one, $\sum d_k\le 2C_1 F\Lambda^2+2\log(2/\delta)$ outside an additional probability $\delta/2$.

Stop the path just **before** the first draw that would make the running sum inside (8) reach one. This stopping rule uses the true conditional laws for analysis only. Use the identical function of the history in both experiments, and keep a stop flag. The stopped KL divergence from true to optimistic is at most $C_2\log(2M)d_k$ by the chain rule. Indeed for each row with $q\ge1/M$ entrywise,

$$
{\rm KL}(p\Vert q)\le C_2\log(2M)\,h^2(p,q).
$$

To check this, divide $x\log x-x+1$ by $(\sqrt x-1)^2$ on $[0,M]$. Up to $x=4$, use $\log x\le x-1$ to bound the quotient by nine with the limits at zero and one. Above four use $(\sqrt x-1)^2\ge x/4$. Divergences add for independent factors. The stopped accumulated cost is bounded by the cap pathwise. Exact known rows need no lower probability cutoff.

Total variation of the stopped histories is at most the square root of half this KL by Pinsker's inequality. A maximal coupling can lose the full episode on a mismatch or on a matched stopped history. Under the true process the stop probability is at most $d_k$. Therefore the value difference in absolute value is bounded by

$$
H\left(\sqrt{C_2\log(2M)d_k/2}+d_k\right).
$$

This controls the original unstopped experiments. Cauchy-Schwarz and the optimism shortfall already give a version of (4) with $\Lambda^{3/2}$ instead of $\Lambda$. To get the stated single logarithm we give a direct comparison.

**Capped Hellinger lemma.** For arbitrary finite trajectory laws $P,Q$ on the same tree with next-symbol kernels $p_t,q_t$ at a common history, write $a_t=h^2(p_t,q_t)$. Then

$$
h^2(P,Q)\le 7\,\mathbb E_P\min\left(1,\sum_t a_t\right).
$$

Without the cap one can use constant four in this argument. For the uncapped chain rule with constant seven see [Foster, Han, Qian and Rakhlin, Lemma F.2](https://papers.neurips.cc/paper_files/paper/2024/file/4b6908c6695009dd84846e273d6c2607-Paper-Conference.pdf#page=28). We include the proof to exhibit the pathwise cap and constants. We do not assert optimality of the constants.

At a node with masses $x,y$ under $P,Q$ define

$$
G(x,y)=y-2x+(2\sqrt x-\sqrt y)_+^2 .
$$

This equals $2(\sqrt x-\sqrt y)^2$ for $y\le4x$ and $y-2x$ otherwise. It lies between one and two times $(\sqrt x-\sqrt y)^2$ and $x+y\le G(x,y)+3x$. For a split with respective probabilities $p_i,q_i$,

$$
\sum_i G(xp_i,yq_i)\le G(x,y)+4x h^2(p,q).
$$

Indeed for $y\le4x$ bound each child potential by twice its square-root difference squared. Summing gives $G(x,y)+2\sqrt{xy}\,h^2(p,q)$, as required. For $y\ge4x$ the linear parts add exactly and $(2\sqrt{xp_i}-\sqrt{yq_i})_+\le 2\sqrt x\,|\sqrt{p_i}-\sqrt{q_i}|$. This also covers a zero mass.

The potential starts at zero. Summing the split inequality to the leaves proves the uncapped assertion. For the capped version stop **before** a split that would take the sum to one or higher. The cost of retained splits on a path is at most $\min(1,\sum_t a_t)$. At a stopped node all descendant leaves together contribute at most $x+y$ to the full squared Hellinger distance, so the additional charge over its potential is at most $3x$. The $P$-mass of stopped nodes is at most the expected cap since each such path reaches the cap. This proves the lemma. Kernels at null histories may be specified arbitrarily.

Apply this to an episode, using product subadditivity for each step. Total variation is at most $h(P,Q)$ by Cauchy-Schwarz applied to the difference of the squared square roots. Thus the value difference is at most $H\sqrt{7d_k}$. Sum by Cauchy-Schwarz and use (8) with (3) and the total optimism shortfall to get (4). There is no horizon loss for stale counts or minimum-probability requirement for this path comparison.

### 4.5. Implementation

It is enough to use thresholds with a rational safety band. For example approximate the statistic and $B_0$ to absolute error $1/8$ each, and accept when the estimated difference is at most $3/2$. This accepts every statistic at most $B_0+1$ and rejects those above $B_0+2$. Store exact rational predictive likelihoods and products if computation polynomial in $T$ is allowed. Each likelihood is a product of at most $T$ ratios of counts. The mixture can be formed by summing over scopes, and the bin statistic is a log of a rational of polynomial bit size. Integer range reduction and the series for $\log x=2\sum_{j\ge0}y^{2j+1}/(2j+1)$, $y=(x-1)/(x+1)$ on $[1,2]$, suffice. Grid models have polynomial-length descriptions. Use explicitly given rational tables for disclosed transition factors. Known table rewards and grid probabilities have a common denominator of polynomial bit length, using the product of input denominators and the grid denominator. For a known reward given by an evaluation algorithm with no such common scale, first round every value down to a common dyadic mesh of width at most $(T+1)^{-2}$. This changes any expected episode return, including the comparator, by at most $H/(T+1)^2$, so the regret bound increases by at most $2T/(T+1)^2$. The policy then uses these rounded values for planning. Searching these descriptions, comparing their finite-horizon optima and recovering fixed-tie decisions is a polynomial-space bit task, so §2 applies.

There is also a direct planning construction. Write a candidate model description with actions before simulation, validate the bits by a polynomial-time circuit as above and keep the table in state registers. Run a padded simulation of $H$ steps with each action written before its next-state draws. Generate independent grid draws from fresh bits and use table lookup and cumulative comparison circuits, allowing a stage for a known rational transition using its explicitly specified probabilities. For such a transition one may generate one categorical sample per local row independently in parallel and select the required one by a circuit. Only samples for the current step are drawn. Known rewards given as local tables can be paid at designated steps with a constant positive affine rescaling so invalid descriptions pay strictly less over the horizon than all valid descriptions. For instance use $(1+r)/2$ when valid and zero otherwise. The agent can observe extra simulation wires. Conditional on the simulated state and model they give no information about future draws, so backward induction bounds its return by the ordinary planning value for that model. With deterministic writing steps, a polynomial number of initial-action queries with fixed prefixes recovers a maximizing description. Use the resulting ordinary model for subsequent real decisions. This version uses polynomial time in $T$ outside the oracle and dispenses with the small comparison gap of the general space reduction for model selection when suitably accurate value queries are available.

For unknown individual rewards, one can treat a Bernoulli observation of each mean as another output in (5)–(8), using the corresponding candidate list and $w_i=2$. The policy ignores prior within-episode outcomes when acting. For the value comparison one may attach independent fictitious reward bits with the same means in both planning laws, independent also of next state, and evaluate the sum of their averages. The distribution of states and expected value of this fixed policy are unchanged. The concentration arguments only use the individual conditional laws before the simultaneous draws, so actual cross-component correlations at a step do not require independent tapes here. Known local components can be retained exactly.

## 5. A sharp dimension obstruction on acyclic graphs

This construction uses the ordinary action set $\{-1,+1\}$ and a single known reward bit. Fix an integer $m\ge2$. Let $q=2^k\ge2$, $W=2^w\ge4$, $b=\min(q,W/4)$ and

$$
N=q(W-1)^m,\qquad H=16(b+k+6).
$$

There is a **known acyclic** stationary graph with $d=\Theta_m(q)$ factors of size at most $W$, all scopes of size at most $m$, and $D=\Theta_m(qW^m)$. Its expected minimax regret satisfies

$$
\mathcal R_K\ \ge\ c H\min\{K,\sqrt{NbK}\}.
\tag{9}
$$

In particular $Nb=\Theta_m(D\min(W,d))$. The ambient alphabet size can be much larger or much smaller than the number of factors. Combined with (4) for singleton scope lists and §3 for $W>d$, this gives matching leading powers up to ordinary logs in the compact parameters once the additive term in §3 is dominated. When $W\le d$ the bound (4) needs no polynomial burn-in. For example $q=W$ already rules out a dimension-free version of the proposed log convention. One can take $K$ a sufficiently large polynomial in $W$ so that any fixed polynomial additive term is negligible and $\log T=O(\log W)$.

### 5.1. One observation and many decisions

The core experiment has one independent uniform context $u\in[N]$ each episode, visible before the decisions. Unknown parameters are $Nb$ signs $\theta_{uj}$. The agent writes a vector of $b$ signs $B$. Only afterwards it sees $(J,Y)$ with law

$$
\Pr(J=j,Y=y\mid u)=\frac{1+\epsilon\,y\theta_{uj}}{2b},
\qquad j\in[b],\quad y\in\{-1,1\}.
$$

The total reward is $M_0\,1_{\{B_J=Y\}}$ with $M_0\ge H/8$. Additional observations are simulable from the context, past observations, actions, this draw at its specified time and independent randomness. Knowing the parameters, the optimal prediction vector is the vector of signs in the current context. The conditional regret is $M_0\epsilon/b$ times its Hamming distance from $B$.

Give the signs independent fair priors. Flip just $\theta_{uj}$ with all other signs fixed. Before writing the present vector, conditional on the current context being $u$, the KL between the two data laws is at most

$$
\frac{K\epsilon}{Nb}\log\frac{1+\epsilon}{1-\epsilon}\le\frac{4K\epsilon^2}{Nb}
\qquad(0<\epsilon\le1/2).
$$

Indeed the past expected number of relevant draws is at most $K/(Nb)$, and a fresh context and the agent's actions conditional on its observations add no KL. This remains true even if past parameter-independent random variables are included. Put $\epsilon=\min(1,\sqrt{Nb/K})/8$. Pinsker and the two-point testing inequality give error probability at least $1/4$ on the bit averaged over its sign. Sum over $j$ and episodes and lower bound the worst case by the average. This proves (9) for the experiment.

### 5.2. Implementation as an actual acyclic FMDP

Time zero is the fixed reset state. A distinguished pulse is one at reset and zero thereafter. All other factors start at zero unless specified. Delay by $s$ means a chain of $s$ one-parent copies. All gates below have stationary tables and use only the preceding state. Independent source factors with no parents draw fresh independent symbols each time. Except for the specified uncertain output factors all rules can be disclosed to the learner.

1. At time one obtain an address in $[q]$ and $m$ symbols in $[W-1]$, independently uniform. Together they form $u$. Encode the address by $p=\lceil k/w\rceil$ independent digits of radix at most $W$ with product $q$, taking full radix except possibly the last. Relabel address digit alphabets to include zero. The symbol sources use $\{0,\ldots,W-1\}$ with zero reserved for initialization.
2. Put $L=b+2$. Delay the pulse to time $L$, and decode the time-one address in $p$ levels of a prefix tree. Each child bit is the AND of its parent's bit and a comparison of the corresponding delayed digit to its branch label. At time $L+p$ exactly the addressed leaf is one, and at all other times all leaves are zero. Delay the first symbol to time $L+p$. At time $f=L+p+1$ form one gate per leaf, equal to that symbol when its leaf was active and zero otherwise. Delay the other $m-1$ symbols to time $f$.
3. For each leaf $i$ create one output factor with the gate for $i$ and the $m-1$ common symbol wires as its only parents. With a zero gate return zero deterministically. With all parents nonzero, use the categorical law of §5.1 for the addressed row, coding $(j,y)$ by the integers $1,\ldots,2b$. Use zero for any other unused pattern. Each output has enough room for the sentinel since $2b+1\le W$. **Exactly one** parameter-dependent sample is taken per episode, at time $f+1$. In particular observing all output factors does not expose parallel extra samples.
4. Reduce the $q$ outputs by a balanced binary maximum tree to obtain the selected code at time $r=f+1+k$, zero at every other time. Independently run an action shift register of length $r$. The bits written at times $1,\ldots,b$ are at fixed taps at time $r$. These are the $b$ commitments. Agents may act after seeing the sample but cannot overwrite those taps at the relevant time. For each $j$ compare the code and its bit at a two-input gate, returning one exactly on the matching pair and zero on the sentinel. Reduce by a balanced binary OR tree. There is a possible single hit at time $r+1+\log_2 b$.
5. Let $M_0$ be the largest power of two at most $H/4$. Take delays $0,\ldots,M_0-1$ of the hit via one shared shift register and OR these taps in a balanced tree. Pay the resulting single bit as the known state reward. A hit pays on $M_0$ successive steps. The last is at time $r+1+\log_2 b+\log_2 M_0+M_0-1<H$, since $p\le k$, $\log_2 b\le k$ and $H=16(b+k+6)$. No other payment is possible.

All random outputs at a step are conditionally independent. The graph runs from sources, initial pulse and actions through delays, gates and output to reward. No state depends on itself, directly or indirectly. The copies and address wires use $O(m(b+p)+p(b+p))$ factors besides the $O(q+b+H)$ tree and register factors. The decoder itself has $O(q)$ nodes since every radix is at least two. Also $p^2=O(q)$ and $pb=O(q)$, since $p=1$ or $q>W^{p-1}$ and $b\le W/4$. Hence the count and scope claims hold. Each of the $q$ output tables has $W^m$ possible parent words, including unused ones. This verifies the asserted size of $D$. Acyclicity is literal even in the clock and reward storage.

## 6. Unknown scopes with no gap and unknown scope size

Choose $n_0$ designated possible parents, $2\le m\le n_0$, and alphabet size $W\ge2$. All but **one** binary output mechanism are known. There are $\binom{n_0}m$ possible scopes of that output. Put

$$
N=\binom{n_0}m (W-1)^m .
$$

For $N\ge2$ we construct a family with regret at least $c H\min(K,\sqrt{NK})$. The bound (4) for a single unknown binary output has $F=2\binom{n_0}m W^m$, so the candidate-count exponent matches. For $W\ge m+1$ their ratio is bounded by $2\mathrm e$. For fixed $m$ this is a constant-factor comparison in $n_0,W$ up to the displayed logs. The counts are for the specified candidate wires. Known circuitry adds other state coordinates. We do not equate the number of designated wires with the total size of the augmented state.

### 6.1. The instance

Use a word of $n_0$ letters from $\{0,\ldots,W-1\}$ written with ordinary actions before observing the informative output. An admissible word has precisely $m$ nonzero letters. A hidden index $j$ specifies an $m$-set and a nonzero assignment on it. For that output the parent function is Bernoulli with mean $1/2+\epsilon$ if its $m$ inputs equal the assignment, and $1/2$ otherwise. The mechanism must prevent the learner from testing whether an arbitrary superset contains the target.

As in §5, reset to a pulse and zero registers. Store $n_0$ successive actions in a shift register, read its taps at a prescribed time, and compute whether exactly $m$ are nonzero with a binary counter circuit, using an extra initial action to choose between a trial and a benchmark if desired. A ripple counter with $\lceil\log_2(n_0+1)\rceil$ bits, updating once per input, and comparison to $m$ has polynomial depth and size. Use fan-in-two gates and copy delays. A synchronized pulse permits the trial-valid bit to be one only at the intended time. Delay each letter to this time and gate it by that bit, returning zero otherwise. These $n_0$ gated outputs are the possible parents. Thus only at the trial pulse can a nonzero assignment match, and at most one can match. All other samples of the binary output are fair bits, including every sample on a benchmark episode. All gates besides the hidden table have scope size at most two. The counter can be implemented with binary-state factors even for $W=2$.

At the predetermined evaluation step retain the sampled bit, masking with a delayed pulse, and pay it repeatedly by the delay and OR construction. Use the same construction for a benchmark flag, if present, and a known two-bit reward table. For specificity, if the masked hit and flag are available by depth $s$, pad both to depth $s$, use $H=16(s+2)$ and the largest power of two $M_0\le H/4$ for repeated payments. A benchmark pays a deterministic prescribed rate on these $M_0$ steps, a trial pays the observed bit, and outside the window the reward is zero. No later action changes the chosen word or this outcome. All factors are stationary and the state graph is acyclic. An invalid trial has the baseline distribution. This realizes the stated experiment with no feedback channel to test another arm.

Without a benchmark, let $P_0$ be the all-fair transcript law and $P_j$ the alternative with the single improved assignment. Let $N_j$ count submissions of that assignment. For $0<\epsilon\le1/4$, the chain rule gives $\mathrm{KL}(P_0\Vert P_j)\le4\epsilon^2\mathbb E_0 N_j$ by $-\log(1-4\epsilon^2)/2\le4\epsilon^2$. The total of the counts is at most $K$. Thus

$$
\frac1N\sum_j \frac{\mathbb E_j N_j}K
 \le \frac1N+\sqrt2\,\epsilon\sqrt{K/N}.
$$

Take $\epsilon=\min(1,\sqrt{N/K})/8$. The right side is at most $3/4$. Each missed assignment loses $M_0\epsilon$ in expectation. This proves the lower bound. If a scope is supplied, the same argument on just its nonzero assignments gives the corresponding fixed-scope obstruction for at least two assignments. If an unknown size is bounded by $m$, all these experiments are still possible. The hard gap tends to zero at large $K$.

### 6.2. The cost on a simpler model

Give the benchmark rate $1/2+\Delta$, and use $\epsilon=2\Delta$ with $0<\Delta\le1/8$. On the all-fair model the unknown row requires **no** parents. The known circuitry still has arity at most two. If expected regret on every alternative is at most $M_0 K\Delta/4$, then $\mathbb E_j N_j\ge3K/4$ for every $j$. On the all-fair model at most three assignments have $\mathbb E_0 N_j>K/4$. For every other assignment, Pinsker and the same KL calculation imply

$$
\tfrac12\le\sqrt{8\Delta^2\mathbb E_0 N_j},\qquad
\mathcal R_0\ge M_0\Delta\sum_j\mathbb E_0N_j
 \ge \frac{M_0 (N-3)}{32\Delta}.
$$

In particular, for $N\ge6$, a worst-case guarantee $C_0 M_0\sqrt{NK}$ on the alternatives forces at least $M_0\sqrt{NK}/(256 C_0)$ on a scope-zero instance by setting $\Delta=4 C_0\sqrt{N/K}$ when this is at most $1/8$. The benchmark is known in advance in every model. A worst-case guarantee on the large class can therefore exclude a guarantee on the simple class with a dimension-free square-root constant. This is an adaptation obstruction. It does not preclude useful guarantees under identifiability or exploration assumptions.

## 7. A sharp lower bound for any specified graph or union

Here is an alternative to guessing a graph statistic. It gives an **exact characterization with an additive convergence guarantee**, at the cost of a large computation. It also gives an oracle-efficiency result that does not depend on the guess of a statistical rate. We spell out the two policy conventions separately.

Fix the allowed graph or finite union of graphs, alphabet sizes, horizon, episode count and reset law. Use known deterministic reward tables, or include unknown local means with independent, individually observed Bernoulli outputs independent of the state transition. In the latter case this also gives the minimax answer for independent bounded reward components in the same feedback model. Bernoulli outputs form a subclass, and randomized rounding of observations realizes that subclass exactly for the upper bound. We do not assume equality of minimax values for different feedback conventions. For computation take the known transition probabilities to be explicit rational tables. Use rational known rewards and a deterministic or compactly specified rational reset law, for instance a product of local tables. Evaluation of one reward or one reset point probability must return a polynomial-bit rational in polynomial space. The minimax calculation conditions on known data. If the graph permits arbitrary known reward tables given to the learner, one can additionally take the outer supremum over those tables.

### 7.1. The lower-bound program

For dyadic $M$ enumerate the allowed models $\theta$ whose unknown rows have entries in $\{0,1/M,\ldots,1\}$. Include the unknown reward rows if any. Known rows are unchanged. Let $W_0$ bound the sum of output alphabet sizes of unknown factors in a step including reward factors. For model $\theta$ write $b_\theta$ for $K$ times the optimal single-episode expected return, computable by ordinary backward induction. Use a probability vector $w$ on this finite model list. At a history $h$ let $p_\theta(h)$ be the likelihood of its observations given the recorded actions, multiplying the transition, reward and reset factors without including any probabilities of choosing the actions. Known deterministic observations are treated as point masses.

Compute a function $F_h(w)$ from terminal histories back to the root. At a terminal history with total realized reward $R(h)$ put

$$
F_h(w)=R(h)\sum_\theta w_\theta p_\theta(h).
$$

At observation branches sum the child functions. At decision branches take the maximum over legal actions of the corresponding child. This is a calculation on observations and action choices, with no division by zero on null histories. Form

$$
B_M=\max_{w\ge0,\,\sum w=1}
 \left(\sum_\theta w_\theta b_\theta-F_{\varnothing}(w)\right).
\tag{10}
$$

For each fixed $w$ the recursion computes a Bayes-optimal adaptive strategy against the unknown fixed model. The maximization is an LP. Introduce an auxiliary value at each node, equal to the specified terminal linear form, at least the sum at a sum node and at least each child at a maximum node. Subtract the root variable in the objective. Backward substitution shows equality of the LP and (10). For strategies committing to a Markov policy at each episode start, branch once on the finite set of deterministic stage-dependent Markov policies after that episode's initial observation. Then sum through the episode following its policy and allow a new choice at the next episode. In both conventions the learner may remember all previous episodes and use private randomness. Randomizing over complete pure plans permits all such mixtures.

Let $\mathcal R$ be minimax expected regret for the chosen convention. For **every** graph, including graphs with no influence loops, and for unions with no scope-size gap,

$$
B_M\le \mathcal R \le B_M + 2T^2 W_0/M .
\tag{11}
$$

Indeed any prior gives a lower bound by averaging. Finite minimax applied to pure plans and grid models gives equality on the grid since the recursion optimizes every prior. Round an arbitrary model row to the grid by rounding down then distributing leftover units, within total variation $w_i/M$. At identical histories couple actions by shared coins and observations by coupling their independent factors. By time $T$ the probability of any divergence is at most $T W_0/M$. The loss in expected total reward of **any** fixed plan is at most $T^2 W_0/M$. The optimal known-model benchmark satisfies the same bound by taking maxima. This proves the upper certificate. In particular the dyadic lower bounds increase to the exact minimax value. A finite-computation description with zero tolerance is also possible via real quantifier elimination over the mixed-plan simplex and the row simplices, using the polynomial path likelihoods and all pure comparator plans. Neither method asserts a compact combinatorial formula or a fast standalone runtime.

### 7.2. Minimax with a polynomial number of planning queries

For history-dependent learning, even the grid calculation can be exploited without forming its huge LP. For any $0<\xi\le1$ we give a randomized learner with worst-case expected regret at most $\mathcal R+\xi$, using polynomial effort and polynomially many exact planning queries in the compact inputs, $T$ and $1/\xi$. Use a grid with $2T^2 W_0/M\le\xi/2$. The model list can use duplicate descriptions. Write $N'$ for its length. We need a polynomial bound on the bits in **one** model description and on $\log N'$. These follow by listing one choice of each scope and its local tables. A union can use any polynomial-length description with a polynomial-space membership test and polynomial upper bounds on table sizes. If unrestricted parent sizes allow an exponentially large single table, the size for this guarantee includes the largest allowed local table.

Use multiplicative weights on grid models, all weights initially one. At iteration $j$ the deterministic learner plan $\pi_j$ maximizes the prior expected reward of the entire experiment with current weights, breaking every tie in a fixed order. This is the recursion above. For each model the loss of this plan, normalized to $[0,1]$, is $l_{\theta j}=(b_\theta-\mathbb E_\theta R(\pi_j))/T$. Multiply its weight by $1+\alpha l_{\theta j}$. For any $0<\alpha\le1$, the grid regret of choosing a uniformly random plan from $J$ iterations is at most

$$
B_M+T\left(\alpha+\frac{\log N'}{\alpha J}\right).
$$

For the proof, each weighted average loss is at most $B_M/T$ by (10). Compare the total weight to any single weight using $x-x^2\le\log(1+x)\le x$ for $0\le x\le1$. Take dyadic $\xi/(16T)\le\alpha\le\xi/(8T)$ and a power of two $J\ge 8T(1+\log N')/(\alpha\xi)$ rounded up using a description-length bound. Together with (11)'s coupling argument this gives the claim.

For implementation, sample one iteration index before the first episode and retain it. Each action bit of its plan at the actual history is computable in polynomial space. Here are details because simply postulating a Bayesian planning oracle would change the oracle model.

* Enumerate descriptions with a bit counter, rejecting invalid encodings. Compute a requested weight at iteration $j$ by recomputing earlier losses of that model. Computing such a loss uses its ordinary return recursion with action bits of a **strictly earlier iteration**. At a fixed iteration the Bayes recursion maximizes by working down the remaining horizon using its fixed weights. At terminal nodes it recomputes per-model weights and likelihoods as needed, without an explicit posterior table. The nested calls have depth polynomial in $JT$ and the local input size by this lexicographic order. Each recursion can traverse children one at a time with only a stack and an accumulator.
* Bit sizes also remain polynomial. For explicit tables take the product of their input denominators, including reset and deterministic reward entries, as a common denominator. A fixed power polynomial in $T$ and the number of factors of this denominator times $M$ clears **every** path probability, return and comparator expectation, independent of which deterministic plans were selected. Include $T$ for the normalization. Products defining weights then have a common denominator whose bit length increases at most linearly in $J$, including the dyadic step size. Accumulate subtree sums at these common scales. The logarithms of the numbers of histories and descriptions are polynomial, and the weight magnitude is at most $2^J$. This avoids recursively accumulating the arbitrary representation sizes of earlier optimizers.
* Compile this bit program by §2. The planning instances contain the verification circuit, the input and the requested history. They contain neither the grid list nor a flat policy table. The learner never executes the possibly exponential traversal. On each real step, even a factored action needs only polynomially many queries for its bits. No claim is made that this small-gap oracle reduction is practical.

For succinct reset probabilities or known rewards with no short common denominator, run this construction at tolerance $\xi/2$ after the following preprocessing **inside** the bit program. Use a dyadic denominator $Q\ge 32(T+1)^2(1+|\mathcal S|)/\xi$ rounded up to the next power of two. Round each reset probability down to that grid and give the missing mass to the first state. Compute the residue by a state counter and a scaled accumulator. Round each known deterministic reward down as well. Use the same known data as parameters throughout, simulating the rounded deterministic feedback when applying a plan to real histories. Equivalently omit deterministic observations from histories since the state and action determine them. For any fixed plan on such histories the reset laws can be coupled to disagree with probability at most $K|\mathcal S|/Q$ over the experiment. Thus its return differs by at most $T(K|\mathcal S|+1)/Q$, uniformly over models. The same bound holds for the comparator by optimizing, so both the minimax value and the worst-case regret of a given strategy change by at most twice this amount. The total transfer cost is below $\xi/2$. All scaled entries now share a polynomial-bit denominator. The calculation of (10) itself concerns the original probabilities.

This proves oracle-efficient minimax approximation in the history-dependent model. It remains worth giving the short-per-episode variance algorithm and the direct unknown-structure construction. They do not require choosing the minimax strategy for the entire horizon, and their Markov policies are fixed within episodes.

## 8. What can be read directly from an arbitrary graph?

Here are smaller certificates independent of (10). Consider the class with arbitrary tables allowed on the stated scopes, including arbitrary **disclosed** local rewards, averaged over $m_r\ge1$ components. Suppress singleton coordinates. A path of interest starts at an action parent of a transition, passes through $\ell$ states and ends at a reward having the last state as parent. Require $1\le\ell\le H-1$. There is no loop requirement.

If there is no such path, future reward-relevant states have a law unaffected by any preceding actions. To see this, trace their ancestors backwards for the available number of steps. Affected coordinates would give just such a path. Couple two controllers with identical reset states and independent per-coordinate sampling uniforms shared between controllers. The reward arguments other than the **current** action agree on the coupled paths. Thus maximizing known immediate mean reward incurs zero regret, even though other states may be highly controllable.

Conversely take any simple such path, writing its states $i_1,\ldots,i_\ell$. Let $A_0\ge2$ count joint settings of all action parents of $i_1$. Use as contexts the joint settings of any of its state parents **outside** the path, of cardinality $C_0$ (empty product one). With independent uniform resets on these contexts, the graph admits the lower bound

$$
c\,\frac{K(H-\ell)}{m_r}
 \min\!\left(1,\sqrt{\frac{C_0 A_0}{KH}}\right).
\tag{12}
$$

Draw fresh uniform context coordinates every step independently of the other factors. Draw a bit at $i_1$ with mean $1/2+\epsilon$ on the designated best joint action in the current context, $1/2$ otherwise. Each later path node copies the preceding bit, using two symbols. Pay the terminal bit in one known reward component and set all other rewards to zero. A reward affected by a draw is observed $\ell$ steps after the corresponding action. The initial contents of the copying chain affect only uncontrollable rewards. Hence the first $H-\ell$ decisions of each episode count, and the learner sees at most one new informative draw per step, including during unscored steps. The oracle knowing the best action in each context can always choose it.

To verify (12), choose the best action independently uniformly for each context. Hold all except one fixed, and compare to a null law with that one context fair. At any scored step, the current context is fresh and uniform. Conditional on its being the designated context, the law of previous data is unchanged by that conditioning. The preceding expected total visits to the context under the null are at most $KH/C_0$. Averaging over the $A_0$ possible improved actions, the conditional probability of selecting the best one is at most

$$
1/A_0+\sqrt{2\epsilon^2 KH/(C_0 A_0)} .
$$

This is the bound of §6 applied to the preceding data and the present decision. Components drawn simultaneously with the current context are independent of its fresh draw. Set $\epsilon=\min(1,\sqrt{C_0 A_0/(KH)})/8$, and sum the resulting constant probability of error over scored decisions. This proves (12). For a prescribed point reset the same argument with **no context coordinates** works for every such path. Thus the positivity conclusion does not depend on the reset convention.

For unknown local rewards with an action parent, even a single component can realize the ordinary bandit lower bound $c\min(T,\sqrt{A_1T})/m_r$ where $A_1$ is its action alphabet product. Make all transitions independent of actions and the other components constant, and repeat the fair-versus-improved comparison. If no unknown reward depends on an action, its unknown immediate contribution is action-independent. In the absence of a path the same greedy argument applies to the disclosed components. These observations and the upper bounds give a zero versus $\sqrt K$ dichotomy up to logs for fixed graphs, alphabets and horizon with unrestricted allowed tables. For a prescribed reward table one must also check its entries. A constant reward can kill every path obstruction. The variational calculation handles that case as well.

## 9. Verification and limits

The Lean file checks mathematical components of the reductions, the statistical accounting, the experiment bounds and the oracle comparison. The scope report lists the precise hypotheses. The concentration, full algorithm and complexity arguments in the manuscript and the cited general results are necessary for the conclusions. The finite verifier exercises small instances and does not establish an asymptotic rate. In particular, no conclusion here gives a dimension-independent log convention for the entire problem, a lower bound for every model on a given graph, or a polynomial implementation of unrestricted factored planning without the oracle.
