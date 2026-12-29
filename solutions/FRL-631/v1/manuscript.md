# Can a policy avoid the test?

## 1. A boundary for learning signed predictive states

An agent sees an observation and then chooses an action. In the computational lower bound below, any one action fixed in advance has probability one half of producing a report. The distribution of the reported label identifies the predictive state. A policy that uses the observation can make that probability zero on every round. The profitable policies do just that.

This distinction changes the proposed answer to FRL-631. We give an algorithm when the relevant differences between futures are visible **along the policy being run**. At test length one this follows from the stated conditioning. At length two we give a computational lower bound even with a good inverse for **every** fixed intervening action. Both results allow signed predictive state representations (PSRs).

Throughout, time is measured on explicit finite alphabets. A returned policy must be executable within the time bound, including any computations it needs to choose actions on one episode. The learner can interact with the system in fresh episodes. Known stage rewards are functions of the current observation and action with values in $[0,1]$. A final observation can carry the whole reward. We allow total return as large as $H$. Exact complexity statements take rational input, with the usual polynomial cost for reading the input and handling its bit precision. We discuss other reward conventions in §7.

Here are the results. The statements include the assumptions needed for the computational conclusions.

**Theorem 1 (a positive case).** Suppose the span of continuation laws has dimension at most $d$ at each time and the process satisfies (1) below with parameters $m,C$. Given upper bounds on these parameters, an algorithm using only episodes learns a finite memory model. With probability at least $1-\delta$, for **every** history policy the model gives the full trajectory law within $\varepsilon/(2H)$ in $\ell_1$. The model therefore yields an $\varepsilon$-optimal policy by dynamic programming. For $0<\varepsilon,\delta<1$ its time and episode bounds are
$$
 (2OA)^{O\left(m C^2\log(2dHC/\varepsilon)\right)}
 \operatorname{poly}(d,H,C,1/\varepsilon,1+\log(1/\delta)).
$$
Here $O,A$ denote the alphabet sizes of observations and actions. At $m=1$ this covers ordinary B-stability with one-observation core tests and $C=\Lambda_B$. It also covers bounded $\ell_1$ prediction operators or a bounded $\ell_1$ inverse on a basis of reachable predictive states. No latent states, known operators, test-selection oracle, model optimization or planning oracle are needed.

**Theorem 2 (two observations).** With four actions, fixed positive accuracy and fixed confidence, the learning guarantee for the unrestricted question would put PSPACE in randomized quasipolynomial time. Even with the model given, distinguishing two ranges of optimal value separated by a constant is PSPACE-hard. The instances have bounded B-stability and a reachable core basis with bounded inverse in the induced $\ell_1$ norm. Tests need at most two observations. The inverse bound still holds if we specify the intervening action arbitrarily in advance. A positive latent realization needs exponentially many states in the horizon, even though rank, alphabet and description size are polynomial. The reward is a known function of the last observation.

Thus the full guarantee would have a complexity consequence already for a fixed test length of two. A conditional barrier is the appropriate interpretation. No unconditional separation of the complexity classes is being asserted. There is a second, quantitative comparison. In §12 we give an observable version with one-step tests and a matching quasipolynomial obstruction in the combined size and accuracy parameters under a randomized exponential-time hypothesis. One trial uses smaller accuracy. Repetition gives a fixed gap with a longer horizon. We do not assign the difficulty to negative entries alone.

## 2. Visibility in the order of play

A history stops just before observation $o_h$. It gives a continuation law $P$ at time $h$. This law specifies the probabilities of future observation strings under prescribed actions. Products with policy probabilities give the joint laws $P^\pi$ on observations and actions. A continuation policy starts afresh at $h$. Its instructions can encode any fixed past. Let $\mathcal P_h$ be the convex hull of the laws of reachable histories. Its members are experiments in which a history has been drawn out of sight of the continuation policy. They stay in the corresponding hulls on conditioning on an observation and prescribing the next action, whenever the observation had positive probability.

All signed linear combinations of these laws live in the same finite vector space. We write
$$
 \|v\|=\max_\pi\|v^\pi\|_1,\qquad
 \|v\|_{[j]}=\max_\pi\|v^\pi_{[j]}\|_1
$$
where $[j]$ means the first $j$ observations, or all the remaining ones if fewer remain. Actions selected up through the last observation may be included without changing the sum of absolute masses. The first quantity is a norm since prescribed action strings read all the entries. It is one on probability laws. A PSR of rank $d$ gives dimension at most $d$ since multiplication by the future test rows is linear. No claim about the dimension of the positive cone is needed.

Our visibility assumption, for $m\ge1$ and $C\ge1$, is
$$
 \|P^\pi-Q^\pi\|_1\le C\,\|P^\pi_{[m]}-Q^\pi_{[m]}\|_1
 \quad (h,\ P,Q\in\mathcal P_h,\ \pi).
 \tag{1}
$$
It suffices to require it for deterministic policies. This is a comparison **for each such policy**, using that same policy on both sides. In particular $\|P-Q\|\le C\|P-Q\|_{[m]}$. The latter implication alone would be insufficient in the forgetting proof. A sufficient assumption for (1) is that every adaptive tree of depth $m$ identifies mixture differences with a bounded inverse controlling the norm on full continuations.

For one-observation tests the right side is independent of the policy. For [Chen, Bai and Mei, Definitions 2–4](https://arxiv.org/pdf/2209.14990v2#page=6), the fused norm reduces to the sum of absolute core entries and is bounded by the one-observation difference. We use the absolute policy norm as in their Appendix B. For an inverse statement, suppose $K$ consists of columns of reachable normalized test probabilities spanning the predictive states, and $L$ is a left inverse with $\|L\|_{1\to1}\le C$. Expand the difference of core vectors with $L$. Each corresponding history produces a probability law under any continuation policy. Thus the continuation norm is bounded by the sum of the absolute coefficients, at most $C$ times the observable difference. The same conclusion follows from the direct operator bound of [Huang, Liang and Yang, Assumption 1](https://proceedings.iclr.cc/paper_files/paper/2024/file/cbfa01fae7875353d954429795d954f5-Paper-Conference.pdf#page=5) when the prediction coordinates are single observations, each counted once. We distinguish these conventions because a conditioning constant can change with the choice of coordinates. We never use a Euclidean inverse bound as a dimension-free $\ell_1$ inverse bound.

Even a latent model with no well-conditioned PSR chart satisfies (1) at $m=1$ if at each time the observation channel sends any two latent distributions to observation laws at $\ell_1$ distance at least $1/C$ times the original distance. Apply data processing from the latent state to the entire policy tree. The analogous multi-step implication requires the separating observation tree to be the one the policy actually uses.

## 3. A martingale argument without latent beliefs

We prove a forgetting estimate with a single logarithm. In particular the hidden information may be a **signed** difference of predictive states. The quantity we follow is an ordinary nonnegative likelihood ratio on a finite policy tree.

Let $Y_j=\mathbb E[Y_*\mid\mathcal F_j]$ for a terminal variable on a finite tree. The index $j$ counts blocks. Put
$$
 R_j=\mathbb E[|Y_*-Y_j|\mid\mathcal F_j].
$$
Suppose at each nonterminal block under consideration
$$
 R_j\le C\,\mathbb E[|Y_{j+1}-Y_j|\mid\mathcal F_j].
 \tag{2}
$$
Let $k=\lceil 2^{19} C^2\rceil$. We claim that
$$
 \mathbb E[\sqrt{R_{j+k}}\mid\mathcal F_j]\le \tfrac12\sqrt{R_j}
 \tag{3}
$$
whenever (2) holds for these $k$ increments. The terminal variable can lie much farther in the future.

Work conditionally at the starting node. If $R_j=0$ there is nothing to prove. Subtract the starting mean and divide by $R_j$, restarting at zero. In these units $\mathbb E|Y_*|=1$, $\mathbb E|Y_i|\le1$ and $\mathbb E R_i\le2$. Also $\mathbb E[R_k\mid\mathcal F_i]\le 2R_i$ for $0\le i\le k$ by the triangle inequality and conditional Jensen. If $\mathbb E\sqrt{R_k}>1/2$, then $\mathbb E\sqrt{R_i}>1/(2\sqrt2)$. On $|Y_i|>64$ the contribution is at most $\sqrt{2/64}$ by Cauchy–Schwarz and Markov's inequality. Hence on $G_i=\{|Y_i|\le64\}$ we get
$$
 \mathbb E[{\bf1}_{G_i}R_i]>1/32,\qquad
 \mathbb E[{\bf1}_{G_i}|\Delta_i|]>1/(32C),
 \quad \Delta_i=Y_{i+1}-Y_i.
$$

Use the convex function $F(x)=x^2/2$ on $[-65,65]$, extended linearly at each end. When $|x|\le64$, the remainder $F(x+b)-F(x)-F'(x)b$ is at least $b^2/(2(1+|b|))$. Indeed for $|b|\le1$ it is $b^2/2$. Beyond that first unit the tangent there gives a lower bound $|b|-1/2$. Everywhere else the remainder is nonnegative. The first-order term has zero expectation. Applying Cauchy–Schwarz with weight $1+|\Delta_i|$ gives
$$
 \mathbb E[F(Y_{i+1})-F(Y_i)]\ \ge\
 \frac{\mathbb E[{\bf1}_{G_i}|\Delta_i|]^2}{2(1+\mathbb E|\Delta_i|)}
 >\frac{1}{6144 C^2}.
$$
This is impossible for $k$ steps because $0\le F(x)\le65|x|$ and $2^{19}>65\cdot6144$. Undoing the normalization gives (3).

### From (3) to a prediction bound

Start two laws $P,Q$ in the same hull and fix a deterministic policy for the next $L=mkb$ steps, where $b$ is a positive integer. Allow the policy to choose the rest of its instructions separately at each resulting node. Use reference law $Q^+=(1-\alpha)Q+\alpha P$, with $0<\alpha<1$. Under this reference and the fixed policy, take $Y_*$ to be the full likelihood of $P$ relative to $Q^+$. It belongs to $[0,1/\alpha]$. The conditional means are the prefix likelihoods. Stop the filtration every $m$ observations. At any positive reference node with $Y_j>0$, $R_j$ equals $Y_j$ times the $\ell_1$ distance of the two conditional laws under the remaining policy. The absolute increment on the right of (2) has the identical formula with just the next $m$ observations. With $Y_j=0$ both are zero. This proves (2) by (1).

At depth $L$ write $P_z,Q_z^+$ for the two conditional continuation laws. Choose the tail policy at each node to realize $\|P_z-Q_z^+\|$. The earlier block comparisons are valid for exactly that policy. Passing back to sampling under $P$ and iterating (3) gives
$$
 \mathbb E_P\|P_z-Q_z^+\|
 =\mathbb E_{Q^+} R_{kb}
 \le \alpha^{-1/2}\mathbb E_{Q^+}\sqrt{R_{kb}}
 \le \sqrt{2/\alpha}\,2^{-b}.
 \tag{4}
$$
This argument only needs (1) for the policy on the tree, including its chosen tail. A good experiment somewhere else in the core test set cannot replace it.

## 4. Covering histories without listing them

The data at the start of a window will come from a mixture of previously executed policies. We give two reasons why this works. First, rank controls the average price of selecting an individual history from a single policy. Second, a new policy can be hard to cover only a limited number of times.

### Within a policy

At a fixed layer let $x=\sum_i w_i P_i$ be a mixture of reachable histories with $w_i>0$, $\sum_i w_i=1$. For each $i$ let $r_i$ be the maximum of $P_i(t)/x(t)$ over complete future observation and action strings with positive denominator. Probabilities for a string use its prescribed actions. Then
$$
 P_i(t)\le r_i x(t),\qquad \sum_i w_i r_i\le d.
 \tag{5}
$$
To see this, take a maximizing string $t_i$ for each row. The matrix with entries $w_j P_j(t_i)/x(t_i)$ is stochastic and has rank at most $d$. Its trace is the left side of the second inequality. Its eigenvalues have modulus at most one, and the number of nonzero eigenvalues with multiplicity is at most its rank. A zero denominator entails zero numerator. Summing over completions and including the policy factors preserves domination. In particular one can use a **different** continuation policy for every $i$.

### Between policies

Start a list with any one policy. At each iteration let $n$ be its length. At layer $s$ let $x_{j,s}$ be the unconditional mixture of the continuation laws at that layer when the prefix policy is entry $j$. This mixture is defined before the next observation, with its prefix hidden. Write $Q_s=n^{-1}\sum_{j=1}^n x_{j,s}$.

For analysis only, at each layer choose a basis of maximum absolute determinant among columns of norm at most one in the continuation space, in any fixed coordinate system. Compactness gives the maximum. Each basis vector has norm one. Replacing a column shows that every unit-ball vector has coordinates of magnitude at most one in this basis. Use those coordinates below, padding by zeros to dimension $d$ as needed. In particular $\|x\|_2\le\sqrt d$ for probability laws and $\|e\|\le\sqrt d\,\|e\|_2$.

With a tolerance $0<v<1$, take
$$
 \lambda=v^2/d,\quad N=\lceil(16 H d/\lambda)^2\rceil,\qquad
 V_s=\lambda I+\sum_{j=1}^n x_{j,s}x_{j,s}^{\mathsf T}.
$$
Say a prospective policy passes at $s$ if its mixture $x_s$ satisfies $x_s^{\mathsf T}V_s^{-1}x_s\le1$. Then
$$
 x_s=\sum_j c_j x_{j,s}+e,\qquad
 \sum_j c_j^2\le1,\quad \|e\|\le v.
 \tag{6}
$$
Indeed use $u=V_s^{-1}x_s,\ c_j=x_{j,s}^{\mathsf T}u,\ e=\lambda u$. Now $\sum c_j^2+\lambda\|u\|_2^2\le1$. In particular, against any continuation policy, the probability vector of any prefix length under $x_s$ is dominated entrywise by $n$ times the corresponding vector under $Q_s$, plus a nonnegative error vector of sum at most $v$. Use $c_j\le1$ and the absolute signed error. This also controls integrals of bounded nonnegative functions.

If every appended policy fails at some layer we cannot make $N$ appends. In fact each such addition multiplies the product of determinants over layers by more than two. Starting from empty lists, even $N+1$ total entries increase its logarithm by at most
$$
 Hd\log(1+(N+1)/\lambda)<N\log 2.
$$
The first bound uses the trace and arithmetic-geometric mean at each layer. The strict inequality follows from $\log(1+x)\le2\sqrt x$, $N+1\le2N$ and the choice of $N$. The learner will never compute a basis, identify an $x_{j,s}$ or evaluate (6).

### Combining the estimates

Fix a small tolerance $0<\eta<1$ and set
$$
 v=\eta/(64d),\qquad
 \alpha=\eta/(64dN),\qquad
 b=\lceil\log_2(8/(\eta\sqrt\alpha))\rceil,\qquad L=mkb.
$$
Use $W=(2OA)^{\min(H,L)}$ and $\tau=\alpha/W$. At layer $h$ put $s=\max(1,h-L)$. A window $z$ is the string of observations and actions from $s$ through $h-1$. Let $q(z)$ be its probability from $Q_s$ with its actions prescribed. Let $Q_z$ be the continuation law after this experiment, using an arbitrary fixed member of $\mathcal P_h$ when $q(z)=0$. Time $h$ is implicit in the window. The empty window at the initial time gives the true law.

For any deterministic policy passing at every layer, $n\le N$, and any set of marked windows of probability $q(z)\le 2\tau$ each, we claim
$$
 \mathbb E_{\rm true}\|P_{\rm history}-Q_z\|\le\eta,\qquad
 \Pr_{\rm true}(z\text{ marked})\le\eta
 \quad\text{at every } h.
 \tag{7}
$$
Here $P_{\rm history}$ uses the entire actual past through $h-1$.

For a full window, condition first on the history $i$ at $s$. The subsequent instructions may use $i$. When $Q_s$ plays those same instructions with $i$ fixed externally, its conditional law at any positive resulting window is still $Q_z$. Actions prescribed by the instructions give no extra information about the hidden prefix. By (5) and (6) the resulting window distribution under $P_i$ is dominated by $r_i$ times the distribution under $nQ_s$ plus $r_i$ times an error vector of mass at most $v$. Thus the marked probability after averaging is at most $d(2NW\tau+v)$.

Apply (4) with $P_i,Q_s$. It remains to remove the smoothing. The average of $\|Q_z^+-Q_z\|$ under $Q_s$ and the fixed instructions is at most $4\alpha$. In fact $Q_z^+$ mixes $Q_z$ with the conditional law from $P_i$ with weight $\alpha p_i(z)/((1-\alpha)q(z)+\alpha p_i(z))$ on compatible windows, where $p_i$ uses $P_i$. Multiply twice this weight by $q(z)$, sum and use $\alpha\le1/2$. The pointwise distance is at most two including on zero-mass reference windows. By domination and (5), the prediction error under the actual policy is at most
$$
 \sqrt{2/\alpha}\,2^{-b}+d(4N\alpha+2v)<\eta .
$$
For a shorter initial window there is no prior mismatch and the marked probability is at most $2W\tau$. This proves (7). In particular, the logarithm determining $L$ contains no factor from the number of possible windows. Paying for that count in the smoothing parameter would make the definition of the memory length circular.

## 5. How the learner finds missing data

At a window the learner uses two empirical predictions. One looks ahead $m+1$ observations. The other advances one step, drops the oldest pair if needed, and then looks ahead $m$ observations from the new window. Disagreement between them is a measurable reward for exploration. Crucially, it is optimized on a finite state space.

### Tables from fresh episodes

For each $h,z$ estimate $q(z)$ and build an empirical causal tree $\widehat T_z$ for $m+1$ more observations with prescribed actions, truncated at the horizon. Mark $z$ if its estimated $q(z)$ is less than $\tau$. We need the following simultaneous event at every iteration.

* A marked window has $q(z)\le2\tau$. An unmarked window has $q(z)\ge\tau/2$.
* At each unmarked window, the tree and the corresponding truncation of $Q_z$ differ by at most $\eta$ in the maximum policy $\ell_1$ norm.

Here is one explicit implementation. At layer $s$ run each list policy to $s-1$ in fresh episodes. Force the window actions and any desired further string of at most $m$ actions, ignoring observations. Estimate joint probabilities of the window and future observations up to every required node by averaging the empirical frequencies equally across the list. At a future prefix use the estimated child frequencies for its next observation, normalized by their own sum. Use any fixed distribution if that sum is zero. Take any causal tree on marked windows. There is no reset to an intermediate history. All estimates concern joint events obtained by starting a new episode.

To see the precision required, put $J=(2OA)^{m+2}$, taking $m\le H$ without loss. Use absolute accuracy $\xi=\eta\tau/(16J)$ for each raw frequency. If $a$ is a vector of true child masses and $\widehat a$ its estimate, the conditional $\ell_1$ error times the true parent mass $\sum a_i$ is at most $2\|a-\widehat a\|_1$. This remains true for zero estimated sum. Telescope the replacements of observation kernels on any deterministic tree, weighting local errors by the true prefix probabilities. The sum before division by $q(z)$ is at most $2J\xi$ since even the total number of child entries over all choices is at most $J$. This gives the required accuracy. Use Hoeffding's inequality with fresh samples conditional on the earlier iterations. If $B$ bounds the total number of raw frequencies including list indices over at most $N$ iterations, $\lceil\log(2B/\delta)/(2\xi^2)\rceil$ independent samples per frequency suffice. For example $B=10(N+1)^2 H W J$ suffices by counting the possible windows, action and observation prefixes, and list entries. Pooling samples that give several frequencies is optional. Independence between frequencies is unnecessary. The probability of the simultaneous event is at least $1-\delta$.

### A decision at a window

Denote the first marginal of $Q_z$ by $p_z$ and the first marginal of $\widehat T_z$ by $\widehat p_z$. The finite model uses $\widehat p_z$ on each visit, and shifts to $z'=S(z,o,a)$ after the observation and action. A decision $g$ assigns $a=g(o)$ to each current observation. For $h<H$ the true residual is
$$
 R(z,g)=\sum_o p_z(o)
 \|Q_z^{o,g(o)}-Q_{S(z,o,g(o))}\|_{[m]},
 \tag{8}
$$
where a superscript $o,a$ denotes conditioning on $o$ and doing $a$. A zero coefficient discards its term. At $h=H$ set $R=0$.

A marked window costs two. An unmarked terminal window costs zero. At any other unmarked window define the computable cost
$$
 c(z,g)=\sum_o\widehat p_z(o)
 \begin{cases}
 2 & z'\text{ marked},\\
 \|\widehat T_z^{o,g(o)}-\widehat T_{z'}\|_{[m]} & z'\text{ unmarked}.
 \end{cases}
 \tag{9}
$$
For the two lines here $z'=S(z,o,g(o))$. The norm compares trees of the same truncated length. It sums absolute differences of leaf masses with the best choices of actions, chosen separately after each observation. A backward pass therefore suffices. All these costs are in $[0,2]$. Write $u(z)$ for the mark indicator. On the event above,
$$
 R(z,g)\le c(z,g)+5\eta,\qquad
 c(z,g)\le R(z,g)+5\eta+2u(z)+2\sum_o p_z(o)u(z').
 \tag{10}
$$
Drop the last sum at the terminal layer. For an unmarked current window, on unmarked successors compare the two **unnormalized** arrays in (8) and (9). The total first-array error is at most $\eta$ since the future maximizing policies can be attached separately below each current observation. The second-array error is at most $\eta$ for the change of weights and $\eta$ for the changes of successor trees. On marked successors the error of replacing the weight in the penalty is at most $2\eta$ in total and the true term is between zero and twice its weight. The other cases follow from the range. In particular no division by a rare current observation enters (10).

## 6. A certificate in both directions

Write $\widehat C(\pi)$ for the expected sum of (9), with the stated boundary costs, under policy $\pi$ in the finite model. Maximize it by dynamic programming. The choice after each observation maximizes the corresponding summand plus the expected next value. There is no enumeration of the $A^O$ maps $g$. A deterministic maximizing window policy exists and dominates all history policies by backward induction.

**Soundness.** For any deterministic policy the distance of its full trajectory law in the true system from its model law is at most
$$
 C\widehat C(\pi)+6 C H\eta .
 \tag{11}
$$
At a history in the model with window $z$, compare the policy started from $Q_z$ with the model continued there. At a marked window use the bound two. At an unmarked window change first to the new continuation $Q_{z'}$ on each observation, retaining $p_z$. By (1) this costs at most $C R(z,g)$ in $\ell_1$. The chosen policy beyond this node may depend on the entire history. Next change the first weights to $\widehat p_z$, at cost at most $\eta$. What remains is the average of the next comparisons weighted with the **model** probabilities. At a terminal unmarked window only the change of weights is needed. Use (10), unroll the recursion and use the true starting law at the empty window. This proves (11) including histories the true policy never visits. Randomized policies follow by first fixing the random tape and then averaging.

**Progress.** Any deterministic policy passing at every layer satisfies
$$
 \widehat C(\pi)\le 22H^2\eta .
 \tag{12}
$$
For a true history put $D_h=\|P_{\rm history}-Q_z\|$. Then
$$
 R(z,g)\le 2D_h+\mathbb E_{\rm true}[D_{h+1}\mid{\rm history}].
$$
Indeed insert the true joint law of the next observation and the following $m$ observations as an intermediate array. The first change costs at most $D_h$. Then compare true continuations with $Q_{z'}$ using true first weights and change those weights to $p_z$ for at most another $D_h$. The statement holds at the terminal time with $D_{H+1}=0$. The last sum in (10) without the factor two is at most the conditional true probability of a mark at the next window plus $D_h$. Thus the expectation of $c$ at each true layer is at most $14\eta$ by (7).

The expected single-observation error under the true prefix law is at most $\mathbb E[D_h+\eta+2u(z)]\le4\eta$. A sequential replacement of the conditional laws, keeping the true prefix and model suffix, bounds each prefix distance by $4H\eta$. Since $c\le2$, evaluating it in the model adds at most $8H\eta$ per layer. Summing proves (12). This direction only uses (7) for the policy under test.

### The algorithm and its cost

Set
$$
 \theta=\varepsilon/(8HC),\qquad \eta=\theta/(100 H^2).
$$
Start with the constant-action policy. In each iteration collect the tables, compute the highest exploration value and apply the following rule.

1. If the maximum exceeds $\theta$, append a maximizing policy to the list. Retain its decision table so that subsequent experiments can execute its prefixes.
2. Otherwise return the finite model and an optimal policy for the stage rewards in that model.

Stop after at most $N$ iterations and return a fixed policy and a fixed model if the rule did not terminate. On the simultaneous event, (12) implies that every append fails the coverage test at some layer. The determinant argument forces termination by the second rule. Equation (11) then gives full trajectory error at most $\varepsilon/(2H)$ for every policy. The error for any bounded return in $[0,H]$ is at most $\varepsilon/2$, which gives the claimed planning guarantee by comparison with a true optimum.

The budgets $N,1/\eta,1/\alpha$ are polynomial in $d,H,C,1/\varepsilon$. Hence $b=O(\log(2dHC/\varepsilon))$. The raw frequency count, reciprocal accuracy, table sizes, tree comparisons and both dynamic programs have polynomial cost in $N,H,W,J,1/\eta,1/\alpha$ and $1+\log(1/\delta)$. One can round $C$ up to an integer and choose $b$ by comparing rational squares. Sample sizes can use a binary length upper bound on the logarithm. The tree probabilities use rational counts. Products follow paths, and all policy comparisons can use common denominators formed from the product of the count denominators and input denominators raised to a polynomial power in $H$. To see this directly, a tree leaf uses at most $H$ conditional factors. Sums, signs and maxima of those leaves preserve a shared denominator. Each step of model dynamic programming adds at most one more conditional factor to the cost or reward denominators. Intermediate bit lengths are polynomial in the displayed budgets. This proves Theorem 1.

## 7. Scope of the algorithm and a sharpness example

The reward-free part is stronger than learning for a given reward. Once the event above holds, the same model works simultaneously for every bounded functional of the observations and actions. The **planning** runtime uses the stage reward convention in [Chen, Bai and Mei, §2](https://arxiv.org/pdf/2209.14990v2#page=5). A known finite reward automaton can also be added by taking a product in the planning step. The trajectory reward convention in [Huang, Liang and Yang, §3](https://proceedings.iclr.cc/paper_files/paper/2024/file/cbfa01fae7875353d954429795d954f5-Paper-Conference.pdf#page=3) needs care. An arbitrary polynomial-size reward circuit could evaluate a Boolean formula on past actions even if there is only one possible observation. Accuracy below one half then distinguishes satisfiability by value. If only terminal bandit access to an unknown arbitrary functional is given, even the single rewarding binary string among $2^H$ possibilities requires exponentially many queries in the worst case. Before the first success, the queries and final guess on the all-zero transcript cover at most the number of queries plus one strings.

Unknown deterministic stage rewards observed on play pose no such problem. Here are details also for bounded independent reward samples whose means depend just on $(h,o,a)$ and whose realizations carry no extra predictive information. Let $M=HO$ and $\zeta=\varepsilon/(32M)$. Run the construction with trajectory error at most $\zeta$ and half the failure budget. In the model maximize the probability of each triple by dynamic programming. For triples with modeled maximum at least $2\zeta$, run that policy in fresh episodes. The true probability is at least $\zeta$. With a polynomial number of episodes in $1/\zeta$ and $\log(2MA/\delta)$ per triple, the visit count and reward average give accuracy $\zeta$ simultaneously except with the remaining failure probability. This follows by binomial concentration and Hoeffding's inequality on independent visits. Use zero for other triples. In the true system, for any policy using only observation and action histories, the omitted expected total is at most $3M\zeta$. Indeed at a given time the maximum modeled probability is the same for all actions at a given observation since the action follows it. Count each omitted time and observation once, irrespective of the chosen action. Other reward errors total at most $H\zeta$. Evaluating the estimated return in the model adds at most $H\zeta$. Optimizing that return loses at most twice the sum, below $\varepsilon$. A policy using the reward observations as well cannot improve the optimum in the true system, since for a fixed environment the reward samples can be simulated with private randomness from the observable history. Informative rewards outside the specified process are excluded.

### Why a square and a logarithm occur in (4)

A static balanced sign emits independent bits which match the sign with probability $(1+\gamma)/2$ for $0<\gamma\le1/2$. The observation channel has induced $\ell_1$ inverse norm $1/\gamma$. The sign can be given by an earlier observation and then dropped from memory. With a balanced reset prior, after $t$ emissions the expected posterior probability of the wrong sign, averaged over the true sign and data, is
$$
 \sum_y\frac{p(y)q(y)}{p(y)+q(y)}
 \ \ge\ \frac12\left(\sum_y\sqrt{p(y)q(y)}\right)^2
 =\tfrac12(1-\gamma^2)^t .
$$
Here $p,q$ are the two product laws on the observed window. The inequality is Cauchy–Schwarz. If sufficiently many observations remain, the two pure continuation laws have $\ell_1$ distance at least one by a majority test, for example after $8/\gamma^2$ further samples rounded up. The expected full continuation error is then at least the last display, at least $\tfrac12 e^{-2\gamma^2 t}$. Even an arbitrary estimate based on that window incurs at least half this lower bound by conditional triangle inequality applied to two independent posterior signs. This shows the order $C^2\log(1/\text{error})$ for forgetting in this norm. It concerns predictive memory. In a control problem a player might be able to record a bit in past actions.

## 8. A constant-gap decision problem inside a finite process

We now prove Theorem 2. We first describe a register for checking a transcript and then give its predictive realization. The distinction between the registers used to specify the linear maps and a probabilistic hidden state will matter.

### The transcript

Use the public-coin form of the interactive proof theorem for PSPACE, with acceptance probability at least $2/3$ on yes inputs for some prover and at most $1/3$ for every prover on no inputs. See [Shamir's theorem and the public-coin consequence in Vadhan's lecture 18](https://people.seas.harvard.edu/~salil/cs221/spring10/lec18.pdf#page=1). Pad the polynomially many messages to a fixed schedule, serializing each into bits. Verifier bits are fresh fair coins. Prover bits depend only on the prefix. A deterministic polynomial-size Boolean circuit on the transcript and the fixed input checks acceptance.

Convert this circuit to a conjunction of clauses of width at most three using auxiliary gate bits, enforcing the truth table of each gate and requiring the output bit to be one. All auxiliary bits are supplied by the prover at the end. For a fixed transcript there exists a satisfying extension exactly on acceptance. Let $D\ge1$ be the number of literal occurrences. List them clause by clause. For each occurrence $j=0,\ldots,D-1$ write $i(j)$ for its variable. After the gate bits, ask for $D$ more bits, intended as copies of the underlying variables at the occurrences, **before** applying the literal signs. Pad this entire first string with irrelevant prover positions to length $n$, a power of two at least two. Call the result $x$. The occurrence copies belong to $x$ but are separate positions from all variables $i(j)$.

### One hidden arithmetic check

Take $M$ the first power of two at least $24D$. Fix a prime $M<p<2M$, available by Bertrand's postulate and searchable here by trial division in polynomial time. A register is indexed initially by $r\in\{0,\ldots,M-1\}$. It maintains one residue in $\mathbb F_p$ initialized at zero, a flag recording satisfaction of all finished clauses, and the disjunction for the unfinished clause. On arrival of a variable bit $x_i$ add
$$
 x_i \sum_{j:i(j)=i} r^j .
$$
On arrival of occurrence copy $y_j$ subtract $y_j r^j$ and use its literal sign to update the two flags. At the end require zero residue and satisfaction of the clauses. The stage supplies the index. Each register transition on a bit is deterministic with a polynomial number of possible states.

For fixed $x$, write $a(x)$ for the fraction of the $M$ initial registers accepting. If the variables satisfy and the copies agree, $a(x)=1$. For a rejecting public transcript, either the occurrence answers fail a clause or at least one copy disagrees. In the latter case the final residue is the evaluation of a nonzero polynomial of degree at most $D-1$. Hence $a(x)\le1/24$ on any rejecting transcript. This bound holds for a prover choosing every bit without knowledge of $r$. For no inputs the expectation of $a(x)$ is at most $1/3+1/24=3/8$. Only the elementary polynomial root bound enters this check.

The remaining $n$ positions give a second string $u$ of freely chosen mask bits, indexed like $x$. They have no effect on these registers.

## 9. The process and its gap

There are four actions, pairs of bits. There is a deterministic start observation, followed by a descriptor, $2n$ data rounds and a final observation. Actions at the start, descriptor and final observation have no effect. The active data rounds emit independent fair challenge bits $b$. The action is $(c,a)$. If $c=b$, the next bit to be written is $a$, except that at public verifier positions it is $b$ itself, regardless of $a$. On a mismatch, the next observation instead reports a label sampled from the current register vector, **before** the update, and all subsequent observations are a blank. The report and blank are distinct from every other type of observation and have zero reward. A mismatch on the last round reports the label at the final observation. On an uninterrupted path the final observation belongs to $\{W,S,F\}$ with rewards $1,1/16,0$. This is the only reward.

### What a register vector means

Use a separate coordinate for each of the following labels. The update on a matching action sends each label deterministically to a label at the next time, extending by linearity to vectors.

* The arithmetic registers in §8 are updated during $x$ and then held fixed.
* There is one register for each ordered pair $i,j$ of positions in $x$, with space for two bits. It copies $x_i,x_j$ as they arrive and multiplies the stored bits by $u_i,u_j$ during the mask. Both updates are made for $i=j$. The initial bits are zero.
* Two constant labels $+,-$ keep their identity. Each label $j$ listed so far has a separate companion $j^*$. When $j$ goes to $k$, its companion goes to $k^*$. A companion can be reported just like any other label.

The terminal map on a unit arithmetic register gives $W$ for acceptance and $F$ for rejection. The constants give $W,F$ respectively and every companion gives $S$. On a unit pair register with final bits $v_i,v_j$ the map gives mass
$$
 c_{ij}=(v_i-1/n)(v_j-1/n)
$$
to $S$ and $1-c_{ij}$ to $F$. This last column is a signed vector. A pair label in isolation is **not** required to be a possible predictive state.

The descriptor selects and announces one of these initial vectors.

1. With probability $1/2$ choose the ordinary vector, half uniform on the $M$ initial arithmetic registers and half uniform on the $n^2$ initial pair registers.
2. With total probability $1/4$ choose a named unit vector $e_{j^*}$ for an initial label $j$, including the constants $+,-$. Reserve probability $1/8$ for $+^*$ and spread the other $1/8$ over all the initial companions.
3. With total probability $1/4$ choose a named vector $(e_{j^*}+e_j)/2$ for an initial label $j$ as above. Call these the calibration vectors.

In both lists give positive mass to each entry, using dyadic probabilities, for example by repeating entries to the next power of two and sampling a uniform slot.

On ordinary play the uninterrupted terminal probabilities are
$$
 P(W)=\tfrac12 a(x),\quad
 P(S)=\frac{(1-\sum_i x_i u_i)^2}{2n^2},\quad
 P(F)=1-P(W)-P(S).
 \tag{13}
$$
Indeed the average of the pair products is a square. Both displayed probabilities are in $[0,1/2]$. On a calibration vector the only problematic column could be the pair column. Its $S$ probability after averaging with its companion is $(1+c_{ij})/2\in[0,1]$ and $W$ has probability zero. Every earlier active vector is a probability vector over report labels. Thus the specification is a valid law on every policy tree. It is straightforward to simulate it without treating the signed terminal map as a stochastic matrix. Keep the vector until the report or terminal distribution is computed, then draw the actual symbol. Counts and probabilities have polynomial bit length. In particular the final averaged probabilities are dyadic. All simulation can use a bounded polynomial number of fair bits.

### Values

For the ordinary descriptor, a yes input has value at least $1/3$ by matching every challenge and following the prover, giving correct gate and occurrence answers whenever acceptance is possible. A no input has value at most
$$
 (3/8)/2+(1/2)/16=7/32.
$$
Indeed on matching paths the extra challenges at prover positions are only private randomness for the prover. Every strategy with mismatches can be extended to a fully matching strategy at no decrease in expected return. Keep all matching instructions until the first mismatch and replace that action and the remaining instructions by any matching ones. All rewards are nonnegative. No label or arithmetic seed is revealed on a matching prefix. Thus the soundness calculation applies without conditioning on a rare survival event.

Let $B$ be the **unconditional** contribution to optimal return from the two other descriptor types. It can be computed in polynomial time. Following the descriptor, a pure companion or a companion paired with one known label remains of that form on matches. Ordinary finite-state backward induction over time and that label suffices. Policies may condition on the descriptor, so the full yes value is at least $B+1/6$ and the full no value at most $B+7/64$. The thresholds have gap $11/192$. They are efficiently supplied with the instance. Equivalently one can give the threshold $B+53/384$ and ask on which side the value lies under the promised gap.

These facts give a many-one reduction to a value promise problem. For learning, use for example accuracy $1/128$ and failure probability $1/8$. Simulate the episodes in the reduction and estimate the returned executable policy's value on fresh independent episodes to within $1/128$ with failure probability at most $1/8$. A constant number of episodes suffices by boundedness. The midpoint test separates the two cases with bounded error. A randomized quasipolynomial learner on the stated parameters would thus give randomized quasipolynomial algorithms for PSPACE. For the explicit finite rational model, the value comparison itself is in polynomial space for polynomial horizon. One can traverse the tree depth first, computing optimal continuation sums on the unnormalized vectors. Common denominators for products along paths need only polynomially many bits. The maximum over actions and summation over observations require only the current stack. This membership statement concerns promised valid inputs.

## 10. A bounded inverse even for each fixed action

The process has an explicit signed linear realization. Before an observation the coordinates at a data time are in disjoint blocks for active labels, labels about to be reported, and a blank when reachable. Keep only labels possible in the indicated block. Each challenge observation selects half of the active mass. With a matching action the deterministic register update routes this half into the next active block, using the terminal map after the last write. With a mismatch it routes this half into the next report block without any update. Each report observation selects that label and routes it to blank. A blank repeats. At the final observation use separate coordinates for each possible symbol. The start and descriptor layers need one coordinate each, with the descriptor observation routing its probability times the corresponding vector to the active block. After the final observation just keep the selected mass. Each rule is linear on unnormalized inputs and the products give the joint masses under prescribed actions. All labels and matrices can be generated by polynomially many elementary operations, including forward propagation of the sets of reachable individual labels.

### Spanning actual histories

At a data layer, if an active label $j$ is possible, it is the image of some initial label on a matching prefix. Both $e_{j^*}$ and $(e_{j^*}+e_j)/2$ are realized by actual positive-probability histories. Choose that starting descriptor and that prefix. The companion evolves in parallel. The same holds in the report block, by taking a mismatch. Here the history ends **before** seeing the report. The blank has a deterministic representative whenever it is possible. At the terminal time use those same representatives for report and blank. For the remaining three symbols $S,W,F$, use $e_S,(e_S+e_W)/2,(e_S+e_F)/2$, realized using the constants. Reachability does not require a satisfying assignment.

In the active and report blocks the basis of normalized histories, in label coordinates and ordered by companion pairs, is a direct sum of
$$
 D=\begin{pmatrix}1&1/2\\0&1/2\end{pmatrix},
 \qquad D^{-1}=\begin{pmatrix}1&-1\\0&2\end{pmatrix}.
$$
The terminal three-symbol block adds one more half column sharing the first symbol. Its inverse has first row $(1,-1,-1)$ and diagonal entries $1,2,2$. In particular the inverse norms induced by $\ell_1,\ell_2,\ell_\infty$ are bounded by three for these unscaled blocks. For $\ell_2$ use the geometric mean of the other two bounds. The separate companions keep the Euclidean norm bounded even as the number of active labels grows.

### A core with at most two observations

At each data layer specify **any** one action $(c,a)$ for all its core tests. For each active label take the test with first observation $1-c$, this action, and the corresponding report symbol. For a pending report take that symbol followed by blank under the same action, and for the blank take two blanks. The tests read the active block multiplied by $1/2$ and read the other blocks unchanged. At the terminal layer just use the possible individual observations. At the first two layers a single test per layer suffices. Use the start followed by the distinguished pure companion descriptor at the start, and that descriptor followed by challenge zero at the descriptor layer. Their probabilities are at least $1/8$ and $1/16$ respectively.

Let $D_h$ now denote the invertible coordinate change to these test masses on the entire coordinate space at the given time. Conjugate the linear updates, using $D_{h+1}$ on the left and $D_h^{-1}$ on the right. The resulting matrices are predictive operators. They satisfy the product identities also for histories of zero probability since the corresponding unnormalized vectors vanish. The normalized history columns just described give a square core matrix $K_h$ with
$$
 \max\big\{\|K_h^{-1}\|_{1\to1},\|K_h^{-1}\|_{2\to2},
             \|K_h^{-1}\|_{\infty\to\infty}\big\}\le16 .
 \tag{14}
$$
These are actual normalized conditional histories as in [Chen, Bai and Mei, Example 8](https://arxiv.org/pdf/2209.14990v2#page=8). Their probabilities of being reached need not be large. The uniform bound would not follow from a random unobserved initialization over the labels alone. The announced calibration vectors are important.

Each test uses the same action string at a given layer. Its fused norm on the entire vector is thus $\ell_1$. Every input is a signed combination of the representative basis states. Each of those gives a probability law for every continuation policy. Applying (14) bounds the policy operator on **all** inputs by 16 in the required norm. This gives the B-stability and direct prediction-operator bounds as well. We allow the natural varying dimensions, or zero-pad for a common operator size and ignore the padded columns. The inverse statement uses the actual unpadded bases.

For a convention requiring full future strings, extend a reporting test by its deterministic blanks, with prescribed actions padded arbitrarily. For the first two layers use the same distinguished descriptor, challenge opposite the prescribed action's first bit at the first data round, the resulting deterministic report and then blanks. Their test probabilities are at least $1/16$. This gives the corresponding full-string basis. Short core length throughout refers to the unpadded observable tests.

Finally, a deterministic policy that always matches the challenge has **no** report on its active path. For example at the last data round compare the two reachable calibration states for the constant labels $+,-$. They have identical challenge laws and different terminal laws on a match. At a data round with at least two writes remaining, their first two observations under matching play are identical in law and the final ones differ. Thus (1) fails even at $m=2$. The quantifier over the intervening action cannot be interchanged with the observation.

## 11. Why the positive state space must be large

Every finite process can be given a latent state containing the entire history. The meaningful distinction for the question is whether a small positive representation exists. Here it does not.

At the cut after $x$ on the ordinary descriptor, every $x\in\{0,1\}^n$ is reachable with positive probability. Fix a compatible prefix for each, choosing the public bits as required. For each mask $u$ consider the future test where every remaining challenge is zero, the prescribed actions match and write $u$, and the terminal observation is $S$. From (13) the matrix of conditional probabilities is
$$
 T_{x,u}=\frac{2^{-n}}{2n^2}(1-\langle x,u\rangle)^2.
 \tag{15}
$$
Up to a positive factor this is exactly the matrix of [Fiorini, Massar, Pokutta, Tiwary and de Wolf, §2, pp. 7–8](https://arxiv.org/pdf/1111.0837v5#page=7). Their Theorem 1 credits the earlier exponential rectangle bound to de Wolf. The role of (15) here is to realize these entries by tests inside the controlled process.

A positive latent realization with $s$ states at this cut factors $T$ as a product of two nonnegative matrices of inner dimension $s$, using the posterior distribution at the cut and the probabilities of the future tests from each latent state. The same applies to nonnegative linear realizations by multiplying the prefix and suffix maps and normalizing the prefix mass. Each inner index contributes a rectangle of positive entries. These rectangles must cover every disjoint pair and avoid every pair with intersection size exactly one.

We recall the counting argument of [Kaibel and Weltge, Lemma 1 and proof of Theorem 1](https://arxiv.org/pdf/1307.3543#page=2) for this matrix. Identify bit strings with subsets. Every such rectangle $A\times B$ covers at most $2^n$ disjoint pairs. For the induction, split by the last bit into projected sets $A_0,A_1,B_0,B_1$. The two rectangles
$$
 A_0\times(B_0\cup B_1),\qquad (A_0\cup A_1)\times B_0
$$
still avoid intersections of size one. For each disjoint projected pair the possible disjoint lifts have last bits $00,01,10$. Lifts $01$ and $10$ cannot both occur, since their cross pair would have intersection exactly one. A $00$ lift belongs to both projected rectangles. A single $01$ or $10$ lift belongs to the appropriate one. Thus total disjoint multiplicity is at most the sum of the two projected counts. The zero-dimensional bound is one, proving the induction. Since the full disjoint count is $3^n$, we have $s\ge(3/2)^n$.

The lower bound uses an exact factorization. We have not inferred a robust lower bound from a pattern of zeros. The payoff gap, in contrast, is a constant. The two arguments serve distinct purposes. The gap rules out efficient planning subject to a complexity assumption. The factorization bound rules out interpreting the entire process as a small latent POMDP. This completes Theorem 2.

## 12. The size of the exponent

Here are two further comparisons. The first concerns the strongest visibility condition, and the second concerns the length of a visible experiment. Both use the hypothesis that randomized bounded-error 3-SAT on $q$ variables has no algorithm in $2^{o(q)}$ time up to polynomial input factors. The exponential-time hypothesis is used only for these running time comparisons.

### One observation

We adapt the grouping and occasional disclosure idea of [Golowich, Moitra and Rohatgi, §6](https://arxiv.org/pdf/2201.04735#page=32). We include the construction to check conditioning on genuine signed instances. Delete duplicate clauses so that the clause count $M_0$ is polynomial in $q$, assume at least one clause, and pad the variables to $n$, a power of two between $q$ and $2q$ for $q\ge2$. Use the same pairing, descriptors and terminal law, with the following changes.

* Replace the arithmetic registers by one deterministic checker per clause recording whether the first string has satisfied it. Pad the clause list by tautologies to a power of two $M$ between $M_0$ and $2M_0$. Thus $a(x)$ in (13) is the fraction satisfied. All first-string bits are chosen freely. Give $S$ reward $1/(4M)$.
* Write each string in $l=\lceil n/g\rceil$ groups with $g=\lceil\sqrt n\rceil$. One action supplies $g$ bits, ignoring unused positions. The register updates within a group are simply composed. There are $A=2^g$ actions.
* At each of the $2l$ active rounds, with probability $1/2$ immediately report a label sampled from the active vector and go blank forever, and otherwise emit a fixed continuation symbol and perform the chosen update. There is no matching action requirement. Reports carry no reward. The probability $\rho=2^{-2l}$ of completing the writes is independent of all choices.

There is now a one-observation core. At a data time use the individual report symbols and a blank if reachable. This reads the active vector scaled by $1/2$ and the blank unchanged. The initial single tests are the deterministic start and the distinguished descriptor at their respective layers. The terminal basis is unchanged except for no pending report. Thus (14) holds and (1) holds with $m=1,C=16$. The factorization lower bound of §11 remains valid with $2^{-n}$ replaced by $2^{-l}$ in (15). Here it is exponential in $n$, and even the one-observation result of Theorem 1 covers processes with this property.

On the ordinary descriptor conditional on completion, a satisfying assignment gives at least $1/2$, whereas a failing assignment gives at most $1/2-3/(8M)$, whatever the mask. The descriptor is known, so for a satisfiable instance the total regret of a returned policy is at least
$$
 \tfrac12\rho\,\frac{3}{8M}
 \Pr(\text{failing assignment}\mid\text{ordinary, completion}).
$$
At accuracy $\varepsilon=\rho/(64M)$ the conditional failure probability of a good policy is at most $1/12$. Execute that policy on the ordinary all-continuation path and check its assignment directly. This exactly samples the required conditional distribution since completion is independent of its random tape. An unsatisfiable instance cannot produce a positive answer. Training at failure probability $1/8$ and simulating this execution therefore give a bounded-error test.

Let $D=2+d+O+A+H+1/\varepsilon$. Then $\log D=\Theta(\sqrt q)$, $\log(2dH/\varepsilon)=\Theta(\sqrt q)$, and $\log(2OA)=\Theta(\sqrt q)$. Explicit descriptions and simulations require at most $2^{O(\sqrt q)}$ time per construction or episode. A uniform $D^{o(\log D)}$ learning algorithm even at fixed confidence on this family would contradict the hypothesis. This matches the order of the exponent for combined size in Theorem 1. It leaves open improvements in individual parameters.

### Longer visibility along the actual policy

One can charge for $m$ in the running time as well. Fix any integer $1\le m\le n/(\log_2 n)^2$ for large $n$. Take
$$
 g=\left\lceil\sqrt{n/m}\right\rceil,\qquad
 k_0=\left\lceil n/(mg)\right\rceil .
$$
Give each string $m k_0$ writes of $g$ bits, ignoring unused trailing positions. There are still $A=2^g$ actions. **Every time can write data** but only every $m$th time, just before that write, is there a fair chance of a report. Other active observations are fixed. Use clause registers storing the values of at most three relevant variables, initially zero. Evaluate them at the end. They ignore the mask. This convention allows the action writing zeros on unfilled first-string positions and the action writing ones on mask positions to preserve all current register data.

For any fixed deterministic policy, from a data time to the next disclosure opportunity, the active observations before that opportunity are fixed. Thus its instructions deterministically update the active vector. The report part of the first $m$ observations reads half the resulting vector in distinct symbols. Differences that disappeared during those updates have no effect on future play. A unit active label contributes at most two in signed policy norm from the disclosure time, since its only possible signed output is the terminal pair column with coefficient at least $-1/4$. The blank outcome is separate. For any two mixtures the $\ell_1$ difference of their complete paths under the policy is therefore at most four times that of the first $m$ observations. Initial and terminal layers are immediate. This proves (1). There are also short core tests of length at most $m$: use the data-preserving actions just described and read the report labels, or the blank. One action string per layer suffices, with a blank test extended to the same length. This gives the same scaled coordinates and inverse bounds as before.

Now $\rho=2^{-2k_0}$. The conditional execution argument still applies at $\varepsilon=\rho/(64M)$ and so does the exact rank separation, with mask continuation probability $2^{-k_0}$. Here $\log D=\Theta(\sqrt{n/m})$ because $g,k_0$ are of that order and the other sizes apart from $A,1/\varepsilon$ are polynomial in $n$. The same holds for $\log(2dH/\varepsilon)$ and $\log(2OA)$. Describing and simulating an instance costs at most $2^{O(\sqrt{n/m}+\log n)}$. Thus a uniform $D^{o(m\log D)}$ bound on this range would give a $2^{o(q)}$ algorithm for 3-SAT. One can for instance specialize to $m=\lfloor\sqrt n\rfloor$ to see the obstruction with growing test length. This comparison uses $C$ bounded by a constant.

There is also a prediction example. Insert $m-1$ silent times before each noisy bit in §7, on a fixed schedule. The next $m$ observations include a noisy bit unless the remaining horizon is shorter, in which case the comparison is exact. Hence (1) holds with $C=1/\gamma$. At group boundaries only one informative sample is available per $m$ times. This gives a worst-case requirement of order $m C^2\log(1/\text{error})$ for the same window prediction problem.

### Keeping accuracy fixed

The small accuracy in the single trial is optional. We give details of an amplification, following the repetition principle of [Golowich, Moitra and Rohatgi, Lemmas 6.2–6.3 and Theorem 6.4](https://arxiv.org/pdf/2201.04735#page=32). It preserves both (1) and the genuine core basis, including for growing $m$.

Use independent trials at predetermined times. A report gives no success in that trial. Keep one score, the number of completed trials with symbol $W$, regardless of descriptor. Include the score so far in **every** observation, using the old score on the trial's last observation. Give zero interim rewards. Append one observation of the final score with reward one if a threshold is met, zero otherwise. Do not carry the descriptor into the next trial.

Let $b_0$ be the unconditional optimal contribution to the probability of $W$ from nonordinary descriptors **in a trial with all reports disabled**. It is computable by the finite-state recursion in §9 with reward $\mathbf1_W$. Set
$$
 p_0=\rho(b_0+1/4),\quad \Delta=\rho/(4M),\quad
 T=\lceil128/\Delta^2\rceil .
$$
On a yes input one can achieve conditional expected score increment $p_0$ in every trial. On a no input every strategy has conditional expectation at most $p_0-\Delta$ given all prior trials. Indeed the probability $\rho$ of no report is independent of choices. On this event the ordinary assignment either satisfies or loses at least one clause out of $M$. The choice of descriptor is fresh and observed. With threshold $T(p_0-\Delta/2)$, rounded up, the martingale bounded-difference inequality gives yes value at least $1-e^{-16}$ and no value at most $e^{-16}$ using increments centered by their conditional means and bounded in absolute value by one. This supplies the reduction at fixed accuracy, for example $1/10$, by a constant number of evaluations of a good policy.

We check why repetition costs no visibility. At the start of a trial and before its descriptor the current score is the only varying datum. At each later layer the mixture splits into disjoint score blocks. Projection on the upcoming observations keeps these blocks disjoint. Within a score, the report, blank or terminal tests read precisely the same scaled coordinates as before. At a disclosure or from its preceding write positions, the signed continuation norm of an individual active label remains at most two. Indeed after the current terminal symbol or abort, all future transitions are a stochastic continuation from the resulting score. This is true even when the actions in later trials depend on the full path. Thus the proof for any fixed deterministic policy in the growing-$m$ construction still bounds the full path variation by four times that on the first $m$ observations. Terminal and boundary layers that expose the entire relevant state use just the current observation. This also treats the one-observation case.

For (14) take the earlier normalized representatives separately for each possible score. Every score at a trial start can be followed by every descriptor and locally feasible prefix. A deterministic blank after an early report carries the old score, which is all that is needed until the next trial starts. At the start and before the descriptor, the scalar tests are now one per score, using the observable start or distinguished descriptor. At the very end the score is read directly. Thus the core matrix consists of the same bounded blocks. At the cut of the first trial the earlier positive rank obstruction survives by marginalizing everything after its last symbol. The new rank, observation size and explicit storage are polynomial in the earlier bounds and $T$. Here $\log T=O(k_0+\log n)$ in the grouped construction, so the order of $\log D$ is unchanged at fixed accuracy. This proves the stated conditional running time comparison also at constant accuracy. The amplification increases the horizon and does not imply a matching result at polynomial horizon and constant accuracy simultaneously.

## 13. Relation to prior work

The question combines several sources and sharpens their computational motivation. We do not attribute its full quantifiers to a particular theorem or open-problem sentence.

* [Liu, Chung, Szepesvári and Jin, §6](https://proceedings.mlr.press/v178/liu22f/liu22f.pdf#page=14) identify computational efficiency for partially observable learning as a remaining challenge. [Zhan and coauthors](https://arxiv.org/pdf/2207.05738#page=3) develop sample-efficient learning under PSR regularity. [Chen, Bai and Mei](https://arxiv.org/pdf/2209.14990v2#page=7) unify structural conditions and give statistical guarantees. [Huang, Liang and Yang, Remarks 1–2](https://proceedings.iclr.cc/paper_files/paper/2024/file/cbfa01fae7875353d954429795d954f5-Paper-Conference.pdf#page=7) already give reward-free PSR exploration. They count $H$ likelihood oracle calls per episode and explain how UCB planning avoids maximizing optimal value across the entire confidence set. Under (1) the proposed learner instead uses short interventions and ordinary finite dynamic programs throughout.
* The latent-state route from filter stability to planning, including the lower bounds from repeated trials and the binary statistical obstruction, is due to [Golowich, Moitra and Rohatgi, Theorems 4.1, 4.7 and §6](https://arxiv.org/pdf/2201.04735#page=15). Their [BaSeCAMP, Theorem 3.1](https://arxiv.org/pdf/2206.03446#page=7) already gives oracle-free quasipolynomial learning with finite memory for observable POMDPs, including exploration by policy covers. We use a different potential on a scalar likelihood martingale, rank control by the trace of a stochastic matrix, and an exploration objective comparing two empirical experiments. This gives the single logarithm with quadratic dependence on the visibility constant in the window length and works on signed predictive spaces. [Dobson, Jog and Shiu](https://arxiv.org/pdf/2611.09778#page=1) give a distinct planning result under latent decodability, where their examples warn against inferring general filter forgetting.
* The cost of information in a multi-step revealing system has precedents. [Chen, Wang, Xiong, Mei and Bai](https://arxiv.org/pdf/2302.01333#page=8) use a special revealing action that competes with reward. [Luo and coauthors](https://arxiv.org/pdf/2610.05063#page=1) separate revealing under a logger from useful information for a target in off-policy evaluation. Our obstruction concerns computation in online learning even though **every fixed intervening action** gives a bounded inverse. The order of observation and action is essential.
* Hardness of general POMDP planning goes back to Papadimitriou and Tsitsiklis. [Lusena, Goldsmith and Mundhenk, Theorem 4.11](https://www.cs.cmu.edu/afs/cs/project/jair/pub/volume14/lusena01a.pdf#page=14) treat approximation of history-dependent value with nonnegative rewards. Our reduction uses the public-coin interactive proof theorem, a streamed consistency check on a Boolean circuit and a separate calibration for the observable tests. The signed versus positive realization problem is classical, as reviewed by [Monràs and Winter, §2](https://arxiv.org/pdf/1412.3634#page=4). The test matrix in §11 is from [Fiorini et al., §2](https://arxiv.org/pdf/1111.0837v5#page=7). We use the short counting proof of [Kaibel and Weltge](https://arxiv.org/pdf/1307.3543#page=3) to obtain the explicit $(3/2)^n$ bound. The proposed contribution is its use inside this family with actual well-conditioned history columns and a constant value gap.

Condition (1) is sufficient. This work gives no necessary criterion for an individual signed process to be tractable. The $C^2$ price for prediction does not settle the best possible dependence on conditioning for all planning algorithms. The arithmetic and finite examples are independently checkable components. The algorithmic and complexity claims are manuscript arguments. Human review and priority remain pending.
