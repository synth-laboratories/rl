# Asking for help before a trap

## 1. Answer and conventions

Here is the regret–query frontier up to constant factors for every budget bounded away from full querying, including a model of persistent distance error. We also give an exact variational description at every budget. There is a geometric qualification to the question. Smoothness of visitation on its own puts no uniform bound on how far apart the states can be.

Use the protocol of [Plaut, Liévano-Karim, Zhu and Russell, §§3 and 6.1](https://arxiv.org/pdf/2502.14043v4#page=15). In particular:

* The state is observed. The state set is countable, possibly infinite. The learner knows the deterministic policy class and the reference probability $\beta$. A mentor fixed throughout the experiment belongs to the class. One can ask for the current mentor action **before** acting. Rewards are used to score the experiment and are not directly observed. States, own actions and requested labels are observed. There are no resets. The lower examples use stationary kernels and rewards.
* We give the VC result for binary actions, the actual convention of [the paper, p. 11](https://arxiv.org/pdf/2502.14043v4#page=11). For any fixed finite number of actions, use a VC bound for each one-versus-rest class, as explained below. Without a convention for multiclass complexity, a bare binary VC dimension has no canonical interpretation for that setting.
* A single known $\beta$ dominates the initial law and **every** transition row with density at most $1/\sigma$, $0<\sigma\le1$. This is the smoothness convention of [§3.5](https://arxiv.org/pdf/2502.14043v4#page=9). For mentor $f$ the transition assumption is
  $$
  \|P(s,f(s))-P(s,f(z))\|_{\rm TV}\le L\,\operatorname{dist}(s,z)
  \quad(s,z\in S).
  $$
  This is a comparison at the **same current state**. There is no smoothness assumption on the reward $r(s,a)\in[0,1]$.
* $R$ is the expected total reward of the mentor on its own trajectory minus that of the learner on its trajectory. $Q$ is the expected number of requests. Both expectations include the learner's randomization. For budget $0\le q\le T$, minimize worst-case $R$ subject to $Q\le q$ on **every** instance. Denote the result by $\mathcal V(q)$. We take the worst case over the known inputs too, with the strategy allowed to use them. The class has VC dimension at most $d$. The state space lies in Euclidean $n$-space with diameter at most $D$ unless otherwise stated. We consider the multichain setting allowing absorbing traps. The lower examples have disjoint closed classes under the mentor and an absorbing zero-reward state.
* Assume $d,n\ge1$, $D>0$ and $0<\sigma\le1/2$. Two disjoint closed classes require $\sigma\le1/2$, since each must carry $\beta$-mass at least $\sigma$. At $d=0$ a nonempty binary class has only one labeling and needs no requests. The requested minimax rate is a worst-case assertion. A particular class of the same dimension may be much easier.

### 1.1. Rate

Use natural logarithms and write
$$
u=1+\lfloor q\rfloor,\quad x=\max(1,u/d),\quad
s(u)=D u^{-1/n},\quad a(u)=\min(1,Ls(u)).
$$

Define $\phi(r)=r\log(e/r)$ on $(0,1]$. This function increases continuously from zero to one. Define $r_x$ by
$$
\phi(r_x)=\min\left(1,\frac{\log(e x/\sigma)}{x}\right),\qquad
F(q)=T\min\{1,r_x(1+T a(u))\}.
$$
Equivalently $h=xr_x$ is the largest number in $[1,x]$ with $h\log(e x/h)\le\log(e x/\sigma)$. In particular $1/x\le r_x\le1$.

**Theorem 1.** There are absolute constants $C,c>0$ such that
$$
\mathcal V(q)\le C F(q)\qquad(0\le q\le T),\qquad
\mathcal V(q)\ge c F(q)\qquad(q\le T/2).
\tag{1}
$$
For each $0<\eta<1$, the lower bound holds with a positive constant depending only on $\eta$ throughout $q\le(1-\eta)T$. This includes every sublinear budget sequence eventually. At $q=T$ the value is zero. We do not claim the power expression is uniformly sharp in a vanishing $1-q/T$ boundary layer. Section 7 gives the exact value there as well by a more expensive description.

For fixed $\sigma>0$, $r_x$ is of order $1/x$ with constants depending only on $\sigma$. The smallest possible worst-case maximum of $Q,R$ is then, up to those factors,
$$
\boxed{\displaystyle \min\!\left(T,\ \max\left\{\sqrt{dT},\
 (LDdT^2)^{n/(2n+1)}\right\}\right).}
\tag{2}
$$
Section 5 gives the balanced value when $\sigma$ also varies.

For fixed positive parameters the power is $2n/(2n+1)$, strictly below $(2n+1)/(2n+2)$. For example it is $2/3$ in one dimension. The first term in (2) survives at $L=0$ because labels can affect immediate reward. If $D$ is unrestricted and $L>0$, take the supremum in (1) over $D$. This gives **linear** worst-case balanced loss, already with $d=1$ and fixed positive $\sigma\le1/2$. Thus no power below one is uniform in the parameters of the question alone. This does not contradict [Theorem 10](https://arxiv.org/pdf/2502.14043v4#page=17), whose query bound contains the moment of the diameter of the visited states. It does not rule out sublinear performance pointwise for a fixed unbounded model.

### 1.2. Geometry available to the learner

No exact ball test is needed. In the fully observed setting a partition fixed before interaction at the resolution specified by the horizon and budget suffices. In the following coarser observation experiment the learner sees state identities, the label class, $\beta$ and a table $\widehat d$ of approximate distances. There is a Euclidean embedding of the identities with diameter at most $D$, not otherwise revealed. For every pair,
$$
|\widehat d(i,j)-\operatorname{dist}(i,j)|\le\tau .
$$
The table is fixed and can have adversarial, perfectly correlated errors. The embedding is common throughout an instance. The class and reference law are specified on the identities. In this model **(1) holds with**
$$
s(u)=\min\{D,\ D u^{-1/n}+\tau\}.
\tag{3}
$$
Consequently for fixed $n,d,\sigma,D,L>0$ sublinear loss and queries are uniformly possible exactly when $\tau=o(1)$, with a known tolerance bound. Hiding the coordinates matters. If coordinates are already available the learner can ignore an unreliable external detector. We address randomized tests, imperfect advice, offline labels and nonfatal warnings in §6.

### 1.3. Relation to the reductions

[Corollary 4, Theorems 5 and 9](https://arxiv.org/pdf/2502.14043v4#page=14) already imply the improved **balanced upper exponent** by retuning their parameters. With fixed $d,n,\sigma,D,L$, take $k=T^{2n/(2n+1)}$ and $\epsilon=k^{-1/n}$. Their query term is bounded up to logs by $k+T/k+\epsilon^{-n}$ and their regret by $(1+TL\epsilon)T/k$. We credit this implication explicitly. The algorithm below accounts for all requested labels to remove the $T/k$ query term, which matters for a prescribed small budget. An information-based minimax argument then removes the remaining logarithmic losses. The upper bounds track dimension in the packing term and tolerate metric errors. The lower bounds use the reset-free counterfactual experiment itself. They distinguish information from a request, information from survival and information carried by the next state.

## 2. Upper bound at a prescribed budget

### 2.1. An explicit strategy within a logarithmic factor

**Finite predictions.** Use a cover of the class in $\beta$-disagreement probability of radius $\delta=\sigma/T$. Its size $N$ can satisfy
$$
\log N\le C d\log\big(2(d+1)T/\sigma\big).
$$
Here is a short derivation. For any finite $\delta$-separated subfamily of size $N$, a sample of $\lceil(2\log N+1)/\delta\rceil$ independent $\beta$-states separates all pairs with positive probability by the union bound. The number of restrictions to $m$ points is at most $\sum_{j=0}^d\binom mj\le(m+1)^d$ by the VC growth lemma. For the first inequality one can remove the last coordinate, counting the restrictions that extend both ways separately. They have dimension at most $d-1$, giving the Pascal recursion. Thus $x=(\log N)/d$ satisfies $e^x\le 4(d+1)(x+1)/\delta$, which gives the stated bound since $x+1\le2e^{x/2}$ for $x\ge0$. A greedy separated family must stop and then covers. This is information-theoretic. We do not assume an efficient cover construction. For a fixed finite action set of size $A$, take the product of the binary covers with radii $\delta/A$ and turn their proposed coordinates into one action by deterministic decoding, correct whenever all proposals are correct. This changes the constants by factors depending on $A$.

Assign each predictor initial weight $1/N$. Predict the action $b_t$ of largest total weight, breaking ties deterministically. On **every** query multiply the weight of each wrong predictor by $1/2$. Let $J$ count rounds on which the proposal was wrong and queried, even though the executed action follows the mentor. On each such round the correct action has at most half the weight, so the total retained weight is at most $3/4$ of the previous total. If a fixed cover member disagrees with the mentor on $M$ visited states (counting repetitions, queried or not), its final weight is at least $2^{-M}/N$. For the approximant to the mentor,
$$
(4/3)^J\le N 2^M,\qquad
\mathbb E M\le T\delta/\sigma=1,\qquad
\mathbb E J\le B:=\frac{\log N+\log 2}{\log(4/3)} .
\tag{4}
$$
The middle inequality uses the conditional law at each round given the history **before** seeing the state. It does not require smoothness after conditioning on a query. The prediction is deterministic given the past and the current state. This matters for paying for a wrong proposal on an adaptively selected query.

**Requests.** If $q<\max(12A,3B)$ just use the trivial $T$ regret bound without querying. Otherwise put $m=\lfloor q/(3A)\rfloor$, $p=q/(3T)$, $r_0=4D m^{-1/n}$ and maintain the list of all requested state-label pairs. Every round independently audit with probability $p$. Also request the label if the proposed action has no witness on the list within reported distance $r_0+\tau$. Query at most once that round, execute the mentor action when queried, and otherwise execute the proposal. Use the same rule with $\tau=0$ for exact distances.

Two forced requests on **correct** proposals of the same action have true distance strictly greater than $r_0$. Consequently there are at most $m$ per action. Indeed if $r_0\ge D$ one suffices. Otherwise disjoint radius-$r_0/2$ balls fit inside a ball of radius $D+r_0/2$ around any one center. Their number is at most $(1+2D/r_0)^n\le m$. The last inequality uses $m^{1/n}>4$. The expected total is at most
$$
pT+A m+B\le q .
$$
Correct forced requests during an audit can be counted twice in this upper bound. For any wrong proposal the independent audit alone triggers a request with probability $p$. Hence the expected **total** number of wrong proposals is at most $B/p$. This argument uses the current coin's independence, not independence of future errors.

**Counterfactual value.** At a nonqueried round the executed action belongs to the mentor at a point within true distance $\min(D,r_0+2\tau)$. Its transition row at the current state therefore differs from the mentor row in total variation by at most
$$
a_*=\min(1,L\min(D,r_0+2\tau)).
$$
At queried or correct rounds the transition difference vanishes. Let $V_t$ denote the true mentor value from stage $t$, with $V_{T+1}=0$. Starting from the same initial law, the following is a telescoping identity along the **learner's** path:
$$
R=\mathbb E\sum_{t=1}^T
\left[r(s_t,f(s_t))-r(s_t,a_t)
 +(P(s_t,f(s_t))-P(s_t,a_t))V_{t+1}\right].
$$
Indeed replace the first reward plus its continuation by $V_t(s_t)$, and take conditional expectations of the actual continuations. Since $0\le V_{t+1}\le T-t$, we obtain
$$
R\le \min(T,(1+T a_*)B/p).
\tag{5}
$$

For $q\ge12A$ we have $m\ge q/(4A)$ and $r_0+2\tau\le C_A (D u^{-1/n}+\tau)$ with $C_A$ independent of $n$. For $d\le T$ the above cover gives $B\le C_A d\log(2T/\sigma)$. When $x>1$ and $r_x<1$, we have $1/x\le r_x$ and $\log(1/\sigma)/x\le\phi(r_x)\le r_x\log(e x)$. Thus $B/u\le C_A r_x\log(2T)$. If the trivial branch was taken, either $r_x=1$ or $u\le C_A B+C_A$, sufficient for the same conclusion with the trivial regret. This proves the upper bound within a single logarithm.

For a version requiring only partition membership, use cells of diameter at most $r$ and look for witnesses in the current cell. At most $A$ correct forced requests occur per cell. A maximal $r/2$-packing gives such a partition by assigning each point to a center within $r/2$, with a fixed tie rule. A known bounding cube can instead be subdivided into boxes with side at most $r/\sqrt n$. The latter simpler implementation may pay a dimension-dependent constant. Neither requires an exact nearest-point test on the request history.

### 2.2. Removing the logarithm

We give a strategy-existence argument using finite priors. Work with fixed public inputs. In the nontrivial regime $x>1$ take a coarser cover with disagreement radius $\sigma/x$. This time the useful estimate is
$$
\log N\le C_A d\log(e x/\sigma).
$$
Indeed use the same separation proof with sample size $m=d+\lceil(2\log N+1)x/\sigma\rceil$ and the sharper growth bound $\sum_{j\le d}\binom mj\le(e m/d)^d$, obtained by weighting the sum by $(d/m)^j$. Then $y=(\log N)/d$ satisfies $e^y\le C(y+1)x/\sigma$. Use the finite-action decoding argument if needed.

Fix **any** finite prior on instances compatible with the known data. Its Bayes learner can compute all conditional laws, with no computational claim. Let $Z$ be the index of a fixed approximating predictor for the hidden mentor. This index is the same throughout the trajectory. At a decision, condition on the complete observed past and the current identity. Write $Y$ for the true current label, $\widehat Y$ for the prediction of $Z$, $p$ for the posterior error probability of the modal label, and $v$ for the conditional probability that $Y\ne\widehat Y$. We have $\sum_t\mathbb E v_t\le T/x$ by conditional smoothness **given the instance** and the pre-state history.

Use the following information test, with $\gamma=1/(128 A)$ and threshold $z$ to be chosen. Request when
$$
p\ge z\quad\text{and}\quad v\le\gamma p.
$$
At any such request the conditional mutual information between $Z$ and $Y$, at this history and identity, is at least $\phi(p)/4\ge\phi(z)/4$. Here are the details. The entropy of $Y$ in nats is at least $-\log(1-p)\ge p$, and is also at least $p\log(1/p)$ by grouping all nonmodal outcomes. Thus it is at least $\phi(p)/2$. Given $Z$ one can encode the error flag, then the label if needed. Hence the remaining entropy is at most
$$
-v\log v-(1-v)\log(1-v)+v\log A\le v\log(e A/v)
\le \gamma(1+\log(A/\gamma))\phi(p)\le\phi(p)/4.
$$
Use continuity at zero. The last bound follows from $A\ge2$ and the chosen $\gamma$.

The expected sum of information from these requests is at most the initial entropy of $Z$, hence at most $\log N$. This is just the chain rule applied to the transcript. Each observation, including a state which might itself give information about $Z$, decreases the conditional entropy in expectation. The information test is a function of already observed variables. When it fires the label is observed, so its full information is counted. There is no posterior assumption that the sequence of states is independent of the mentor. Therefore
$$
\mathbb E[\text{number of information requests}]\le 4\log N/\phi(z).
$$

When the test does not fire, propose the posterior modal action. Apply the witness rule of §2.1 to this proposal, taking $m=\lfloor q/(16A^2)\rfloor$ and storing all requests. When forced to ask, the conditional probability that this proposal is correct is at least $1/A$. The pathwise packing bound on such **correct** requests is $A m$. Thus expected extra requests are at most $A^2 m$, even if there are very many actual prediction errors. Every requested label is followed. Otherwise the conditional mistake probability is at most $z+v/\gamma$. Writing $M_{\rm act}$ for the count of executed actions differing from the mentor, we obtain
$$
\mathbb E M_{\rm act}\le Tz+T/(\gamma x).
$$
All executed actions differing from the mentor have transition penalty at most $C_A a(u)$ by the same packing-radius comparison, with (3) if applicable.

Choose a sufficiently large constant $C_0$ depending only on $A$ and take $z=C_0 r_x$ when $r_x\le C_0^{-2}$. In this regime $u\ge C_0^2$ and $q\ge u/2$. Also $\phi(z)\ge C_0\phi(r_x)/2$, so $4\log N/\phi(z)\le 8 C_A u/C_0\le q/16$ upon increasing $C_0$. This ensures $m\ge1$, expected total queries at most $q/8$, and $\mathbb E M_{\rm act}\le C_1 T r_x$ with $C_1=C_0+1/\gamma$. Outside this regime the trivial strategy gives (1) with a constant.

To remove the prior, use the **same** nonnegative loss
$$
\frac{8\sum_t q_t}{q}+\frac{M_{\rm act}}{C_1 T r_x}
$$
for every instance. Restrict the strategy space to those asking or using a witnessed action at each history, with the stated radius. The Bayes argument gives prior expectation at most two for every finite prior. Finite-dimensional minimax and compactness therefore give one randomized strategy with expectation at most two simultaneously on every instance. Section 7 supplies the compactness details, including countably many histories. In particular the query budget holds on each instance and the executed mistake count has expectation at most $2 C_1 T r_x$ on each. The counterfactual telescope now proves (1) without the logarithm. Using the actual signed regret as one summand in the minimax loss would not justify this argument, since the learner might outperform the mentor.

## 3. Lower bound under smooth independent visits until a trap

We give two constructions. The first works even at $\sigma=1/2$. The second shows why very small $\sigma$ can multiply the effective dimension even with VC dimension one. Both use private random seeds for the learner, coupled identically in comparison experiments. A prior is just a device for lower bounding the supremum. Every mentor and kernel in its support is fixed at time zero.

### 3.1. Geometry and penalties

For $N$ designated positions we can put their centers in a ball of radius $D/4$ with mutual distances at least $(D/4)N^{-1/n}$. A maximal separated set at this scale covers the ball, so comparison of volumes gives at least $N$ centers. We may allocate distinct state points in tiny neighborhoods of the centers with distances between different neighborhoods at least
$$
\rho=D N^{-1/n}/8 .
$$
Keep the total diameter below $D$, including any additional points. Each construction can use an infinite state set by adding countably many inaccessible points, with zero reference mass and transition rows leading to a specified live state distribution or to the trap independently of action. Give those points a fixed label, keep them separated from all hazardous positions and respect the same diameter. For clarity one can always use $N+3$ centers in place of $N$, reserving the last three for the trap, a terminal state and padding. In that convention use $\rho=D(N+3)^{-1/n}/8$.

For hidden geometry with error $\tau>0$, we may alternatively place all label-zero states in one tiny cluster and all label-one states in another, with opposite-label distance at least $\min(D,\tau)/4$ and all distances at most $\min(D,\tau)$. Report the same distance $\min(D,\tau)/2$ for every pair of distinct identities, zero on the diagonal. This is itself a metric. The learner's inputs on the identities are identical across choices of mentor. Here the underlying geometry is a hidden parameter, just as the kernel is. This construction would not apply if coordinates were revealed.

Use whichever of the two placements gives the larger separation, and put
$$
\alpha=\min(1,L\rho)
$$
using the corresponding separation. For $N\le C u$ we obtain $\alpha\ge c_C a(u)$ even under (3), since the maximum dominates half the sum and $(C+3)^{1/n}\le C+3$. The exact placement uses the same geometry for all models on those identities. The second placement needs only the reported table. In either case, at a state whose opposite-label set is at distance at least $\rho$, an incorrect action may replace an $\alpha$ fraction of the next-state law by a point mass at a trap. At other states both actions can have identical transitions. The trap pays zero and is absorbing. Give each live state reward one for the correct action and zero for an incorrect action. The mentor always gets $T$, and a death in the first $h$ steps loses at least $T-h$ reward. This implements the stated local transition condition without any smoothness of the rewards.

### 3.2. A sparse set of exceptions

First suppose $u\le T/2^{16}$. Take $N=512u$ live identities with one per position and $D_1$ uniform on them. At every live state the correct transition redraws an independent uniform live state. A wrong action has probability $\alpha$ of going to the trap instead. Use the first placement with one live identity per center, or the two-cluster placement. Take $\beta$ half uniform live, half trap. Every row is $\sigma$-smooth. The mentor's labels are one on a uniformly random subset of size $D_1'=\min(d,N/16)$, zero elsewhere. This is a subclass of the at-most-$d$-exceptions class, of VC dimension at most $d$. Below write $v=D_1'$.

Generate the first $h=\lfloor T/2\rfloor$ live contexts in advance, independently of the labels and the agent. Run a shadow learner on these contexts receiving its requested labels, with no transition to the trap. Let $M$ be the number of its incorrect actions. Couple real and shadow learners until the first fatal transition. Conditional on the entire shadow path, death by step $h$ has probability $1-(1-\alpha)^M$. In particular,
$$
R\ge\mathbb E M,\qquad
R\ge(T-h)\mathbb E[1-(1-\alpha)^M].
\tag{6}
$$
Here and in the lower proofs $R,Q$ can denote the averages over the prior. The first inequality holds pathwise before expectation because after death every lost step dominates any shadow mistake. The shadow sees no reward feedback. Even if the real learner reads information from its survival, the shadow feeds it exactly the same live history until death. The query constraint is **not** silently imposed on the shadow.

We claim $M\ge c v h/N$ with probability bounded below by an absolute positive constant, unless $R\ge T/64$, in which case the desired bound is automatic. To prove this:

1. A live identity is heavy if its number of appearances is at least $h/(2N)$. Each count has mean $h/N\ge63$ and variance at most its mean. Chebyshev followed by Markov gives probability at most $8N/h$ of fewer than $N/2$ heavy identities.
2. If the shadow queries more than $N/16$ times, either the actual learner dies by $h$ or it also exceeds this count. The event therefore has probability at most $2R/T+16q/N$. Among the first $N/16$ **distinct** shadow requests the expected number of positives is at most $v/16$. Extend a stopped list to that length by arbitrary fresh identities. Conditional on each new request the unrevealed positives are still a uniform subset of the remaining identities, so sampling without replacement gives this expectation. The probability of seeing more than $v/2$ in the list is at most $1/8$.
3. The preceding good events for heaviness, total requests and at most $v/2$ positives in the actual shadow request list hold jointly with probability at least $1/2$ by the stated bounds. Condition on the full shadow transcript, contexts and learner coins on these good events, **not** on any artificial extensions or survival coins. The unqueried identities have at least $v/2$ uniformly placed positives left. At least $7N/16$ heavy identities have not been queried. If $N/4$ of these are predicted one on at least half their appearances, at least $N/4-v$ of them are negative. This alone yields the claim. Otherwise at least $3N/16$ heavy unqueried identities are predominantly predicted zero. Their number of positives has conditional expectation at least $3v/32$ and is at most $v$. Thus with conditional probability at least $3/64$ there are at least $3v/64$ such positives. Each contributes at least $h/(4N)$ mistakes.

For $z\ge0$, $1-e^{-z}\ge \tfrac12\min(1,z)$, since $e^z\ge1+z$. Using (6) and $v/N\ge c\min(1,d/u)$, we conclude
$$
R\ge c T\min\left\{1,\frac{d}{u}(1+T a(u))\right\}.
\tag{7}
$$
The inequality follows by taking the larger of the immediate and delayed lower bounds, which dominates half their capped sum. In particular this lower bound already yields the claimed horizon powers at fixed positive smoothness. For the transition part alone the same proof can use a constant reward one on **every** live action, even if that reward is observed. In this case use only the second bound of (6). No pre-death mistake is revealed by the reward.

### 3.3. Fixed fractions of the horizon

Here are details extending (7) to $u>T/2^{16}$ and $q\le(1-\eta)T$, allowing constants that depend on $\eta$. In this regime $T/u\le 2^{16}$ and $u\le T$. Take
$$
h=\lfloor(1-\eta/4)T\rfloor,\quad
N=\lceil256T/\eta^2\rceil,\quad
v=\min(d,\lfloor\eta T/64\rfloor).
$$
Suppose first $T\ge128/\eta$ and $R<\eta^2 T/256$. Use the same experiment as in §3.2 with these values. By Markov, the probability of exceeding $(1-\eta/2)T$ real requests is at most $(1-\eta)/(1-\eta/2)\le1-\eta/2$. Death by $h$ has probability at most $4R/(\eta T)\le\eta/64$. The expected number of repeated appearances beyond the first is at most $T^2/(2N)$, so the probability of more than $\eta T/16$ repeats is at most $\eta/32$. Among the first $T$ distinct queried identities extended as above, the expected number of positive labels is $Tv/N$. The probability of spending more than half the positives is at most $2T/N$.

Consequently, with probability at least $\eta/4$, the shadow requests at most $(1-\eta/2)T$ labels, sees at most $v/2$ positives on them, and has at most $\eta T/16$ repeats. This event depends only on the unextended shadow transcript. There are then at least $\eta T/8$ distinct visited identities without any request. Use their first predictions. If half or more are one we have at least $\eta T/16-v$ mistakes. Otherwise the conditional expected number of missed positives among the zero predictions is at least $v\eta T/(32N)$. Since this number is at most $v$, the conditional probability that it exceeds half the indicated lower bound is at least $\eta T/(64N)$. Now use (6) with $T-h\ge\eta T/4$, $v\ge c_\eta\min(d,T)$ and $N\le C_\eta u$. This proves (7) with constants depending on $\eta$.

For $T<128/\eta$ it suffices to force a positive constant depending only on $\eta$, since even the trivial bound is then bounded in terms of $\eta$. Use the hypothesis family consisting of all zero or one positive among $N=\lceil 8T/\eta\rceil$ live identities. Use no transition penalties and keep the separate absorbing trap. Under the all-zero mentor at least $\eta T$ actions in expectation have no request. At most $T^2/(2N)$ in expectation are repeats. At each first unqueried appearance of identity $j$ the all-zero experiment and the alternative with positive $j$ agree through the decision. Their error indicators there sum to one under the common coupling. Summing over $j$, the sum of the all-zero and all $N$ alternative regrets is at least $\eta T-T^2/(2N)$. This proves the required strictly positive bound and also handles small $T$ for Theorem 1.

## 4. The matching dependence on smoothness

Two features of the construction matter. Within a group, the tests on the mentor's hidden parameters form a laminar family, so even a VC-one class can encode a long sequence of challenges. Across groups, a single random position is shared and the group is freshly sampled. Neither a factor of $d$ nor the number of repetitions of a position has to be paid for in the smoothness parameter.

Fix $0<\eta\le1/2$ and $q\le(1-\eta)T$. It suffices to consider $T\ge128/\eta$ by §3.3. Let $\epsilon=\eta/128$, $C=4/\epsilon^4$, $s=\min(d,u)$, and recall $x=u/s$, $h_*=x r_x$. We will choose an integer $h\le h_*$ and use
$$
B=s h,\qquad m=\left\lceil C u/B\right\rceil,\qquad N=B m .
$$
Thus $C u\le N\le(C+1)u$. For now suppose
$$
3(m+1)^h\le1/\sigma.
\tag{8}
$$

### 4.1. A Markov clock and prefix tests

There are $s$ groups, each with $h$ stages. A block $b$ is a group-stage pair. At each block independently choose a change symbol $J_b\in\{1,\ldots,m,\infty\}$, equal to $\infty$ with probability $p_0=1-\epsilon$ and otherwise uniform on the $m$ finite positions. This prior is drawn once. The mentor and kernel are stationary after this draw.

The public clock consists of $h m$ places ordered by stage and then by position $i\in[m]$. On each live step independently draw a **fresh uniform group**. The state records the group, current stage and position, and a prefix of the change symbols in the earlier stages of this group. All such prefixes are possible identities. The actual live path carries the true prefix. At this state the label is one exactly when the recorded prefix is correct and $i<J_b$. This defines a policy even on counterfactual prefixes.

In the parameter space of a single group the positive sets of these tests are laminar. At equal prefixes they are nested terminal segments of the possible next symbols. At incomparable prefixes they are disjoint. At comparable unequal prefixes the longer prefix fixes the shorter test, so the longer positive set is contained in or disjoint from the shorter one. Two tests cannot realize all four patterns because a nested pair misses a directed difference and a disjoint pair misses the joint positive. Any shattered set therefore uses at most one point per group. Fixed labels at additional states do not increase the VC dimension.

The initial position is the first, with a fresh group. A safe transition advances one clock place with probability
$$
\pi=\min(1,\epsilon h m/T)
$$
and otherwise stays at the current place. In both cases draw the group anew with the appropriate true prefix. Advancing from the last place goes to a live absorbing state. Off-path prefix states have the same rule pointing to true prefixes. Use the geometry of §3.1 with one neighborhood for each of the $N$ group-stage-position triples. All markers for a triple with $i\ge J_b$ have label zero. At such a triple action one instead goes to the trap with probability $\alpha$, taking the safe transition otherwise. At earlier positions use the safe transition for both actions. In particular guessing zero before the change can lose immediate reward but does not endanger the trajectory. This asymmetry is necessary because a true label one may be very close to a zero marker for the wrong prefix. The trap and final live state are separately absorbing with fixed labels. Use the rewards of §3.1.

For smoothness let $\beta$ put mass $1/3$ each on the two absorbing states and distribute $1/3$ uniformly over all the markers. Their number is
$$
s m\sum_{j=0}^{h-1}(m+1)^j=s((m+1)^h-1).
$$
Every conditional atom at a marker has probability at most $1/s$. Hence (8) suffices for smoothness on every history. Inaccessible padding can move to the trap independently of action. Witnesses for local generalization include **all** prefix markers, not just the ones encountered under a particular parameter. The initial law and displayed identities reveal no current change symbol in advance.

### 4.2. How many opportunities remain?

Pre-generate a live schedule of clock transitions and groups, ignoring deaths. It is independent of all change symbols. Inspect just
$$
H_0=\lfloor(1-\eta/4)T\rfloor
$$
steps. An opportunity is a scheduled marker within these steps. Count at most the first
$$
k=\max\left\{1,\left\lceil 2T/(\epsilon^3 N)\right\rceil\right\}
$$
opportunities at each triple. Write $G$ for the total retained count. We have
$$
\mathbb E G\ge H_0-2\epsilon T,\qquad
kq\le q+\epsilon T.
\tag{9}
$$
For the first estimate, the probability of completing the clock by the cutoff is at most $\pi T/(hm)\le\epsilon$, by Markov on the number of advances. This charges at most $\epsilon T$ expected missing steps. If $\pi=1$ there are no repeats. Otherwise, extend the independent schedule until completion. At each place the total number of visits $V$ has the geometric law on positive integers with success probability $\pi$. Thus $\mathbb E[V(V-1)]=2(1-\pi)/\pi^2$, by differentiating the geometric series. Conditional on $V$ the count $Z$ for one group has second factorial moment $V(V-1)/s^2$. Consequently
$$
\mathbb E(Z-k)_+\le \frac{\mathbb E[Z(Z-1)]}{k}
 \le \frac{2T^2}{\epsilon^2 N^2 k}.
$$
Summing over $N$ triples loses at most another $\epsilon T$. The estimate on $kq$ follows from $N\ge C u$ and $q<u$.

### 4.3. Comparing one change at a time

For each block $b$ consider the conditional experiment in which $J_b=\infty$, leaving all other symbols distributed as before. Write $\mathbb E_b$ for its expectation. Use real dynamics, **including deaths caused in other blocks**. Each retained opportunity in this block is live if the learner has not yet died. At position $i$ count live one actions on retained visits in this block as $U_{bi}$, setting the count to zero if there was any request on those live retained visits. In particular $0\le U_{bi}\le k$. Let
$$
Y=\sum_{b,i}\mathbb E_b U_{bi}.
$$
Then
$$
Y\ge \mathbb E G -
\frac{T R/(T-H_0)+kq+R}{p_0}.
\tag{10}
$$
To see this, the retained count before imposing survival is independent of $J_b$. Lost opportunities after death, under the conditional law for each block, sum in expectation to at most $T\Pr(\text{death by }H_0)/p_0$. Indeed replace each conditional expectation by the ordinary expectation with the indicator of $J_b=\infty$, divided by $p_0$, and use disjointness of the scheduled triples across time slots. Bound the death probability by $R/(T-H_0)$. A requested position deletes at most $k$ live opportunities and all real requests across the conditional experiments similarly cost at most $q/p_0$ in expectation. Every live zero action in this block costs one when $J_b=\infty$, so the corresponding total count is at most $R/p_0$. This proves (10).

Compare with the conditional experiment $J_b=i$. Use the same learner seed, live schedule, other symbols and other hazards. Until position $i$ of this block all observations coincide. At this position the prefix still omits $J_b$, and observations in other groups at the same clock place do not depend on $J_b$. On a simulated no-query position the coupling therefore persists during the retained visits up to a fatal transition. The additional independent hazards at that position have probability $1-(1-\alpha)^{U_{bi}}$ of killing the learner there when the count is positive. More precisely this is the probability conditional on the no-change simulation, using only the extra coins on the counted visits. Any other death in the simulation already ends the count. When $U_{bi}=0$ use the trivial lower bound zero.

The loss within that triple in the changed experiment is at least $U_{bi}$ on this coupling. Before death each counted one is wrong, and after death every remaining scheduled step loses one. These losses are on disjoint time slots when summed across actual changed triples. First deaths are disjoint events. Since $1-(1-\alpha)^v\ge(v/(2k))\min(1,\alpha k)$ for integers $0\le v\le k$, averaging over the possible first changed positions gives
$$
R\ge\frac{\epsilon}{m}Y,\qquad
R\ge(T-H_0)\frac{\epsilon}{2mk}\min(1,\alpha k)\,Y.
\tag{11}
$$
This proof accommodates an agent using the information in every survival. It does not condition a simulated learner on having survived the entire experiment.

Suppose $R<\eta^2 T/512$. Then $TR/(T-H_0)\le\epsilon T$, $R\le\epsilon T$, and $(q+3\epsilon T)/p_0\le q+5\epsilon T$. Since $H_0\ge(1-\eta/4-\epsilon)T$, (9) and (10) give $Y\ge\eta T/2$. Now $1/m\ge B/((C+1)u)$ and $1/k\ge c_\eta u/T$. Thus (11) implies
$$
R\ge c_\eta T\min\left(1,\frac{B}{u}(1+T a(u))\right).
\tag{12}
$$
In detail the first bound pays $c_\eta TB/u$. The second pays at least $c_\eta T^2(B/u)\min(\alpha,u/T)$, sufficient for the transition term because $B\ge1$ and $\alpha\ge c_\eta a(u)$. If the small-regret premise fails, (12) follows by decreasing the constant.

### 4.4. Matching the inverse entropy

We now realize $B/u$ of order $r_x$. For each $\eta$ choose a fixed integer $K\ge16$ so large that
$$
(1+\log(2K(C+2)))/K\le1/4 .
$$
If $h_*<2K$, then $r_x<2K/x$ and (7) with its fixed-fraction extension suffices. Otherwise take $h=\lfloor h_*/K\rfloor$. We have $B/u=h/x\ge r_x/(2K)$. Put $w=\log(e x/h_*)\ge1$. The definition of the inverse gives
$$
\log(1/\sigma)\ge h_* w-\log(e x)
=(h_*-1)w-\log h_*\ge h_* w/2 .
$$
Since $m+1\le(C+2)x/h$, we obtain
$$
h\log(m+1)\le(h_*/K)(w+\log(2K(C+2)))\le h_* w/4 .
$$
This leaves room for $\log 3$ and proves (8). Thus (12) gives the claimed lower bound without a logarithmic loss. Taking $\eta=1/2$ gives absolute constants throughout $q\le T/2$.

A conceptual distinction is useful here. Prefixes can be extremely numerous but occupy tiny neighborhoods. They expose past challenges and do not reveal the current one. The $N$ separated neighborhoods pay for the safety margin. The number of possible prefixes pays for smoothness. A single deterministic global time coordinate with a distinct atom per time would not give this joint dependence.

## 5. Balanced loss, dimension and the role of the oracle

Extend $F$ to a function $G(t)$ of a **real** effective budget $1\le t\le T$ by substituting $u=t$. For $\tau=0$ use $s(t)=D t^{-1/n}$ and otherwise (3). The quantity $\log(e x/\sigma)/x$ is nonincreasing for $x\ge1$, so $G$ is continuous and nonincreasing, $G(1)=T$, $G(T)\le T$. Let $Z$ solve
$$
G(Z)=Z .
$$
There is exactly one solution. The minimax maximum of the two losses is $\Theta(Z)$ with absolute constants, including when $\sigma$ varies. The upper bound uses $q=\lfloor Z\rfloor$, or full querying if $Z=T$. For the lower bound let $q$ be the worst-case expected number of requests. Either $q\ge Z/4$ or $u\le Z$ and $q\le T/2$. Indeed $u=1$ if $q<1$, and otherwise $u\le2q$. Apply (1).

When $\sigma$ is fixed, $1/x\le r_x\le C_\sigma/x$. To check the latter bound, $h_*=x r_x$ satisfies
$$
(h_*-1)\log(e x/h_*)\le \log h_* + \log(1/\sigma)
$$
and the logarithm on the left is at least one. Thus $h_*$ is bounded in terms of $\sigma$. With $t\le T$ and $d\ge1$, clipping the transition penalty at one does not affect a bound already capped at $T$ once $L s(t)\ge1$. Consequently $G(t)$ is within constant factors of
$$
\min\left\{T,\ \frac{dT}{t}+\frac{L D d T^2}{t^{1+1/n}}+
  \frac{L\min(D,\tau)dT^2}{t}\right\}.
$$
Indeed (3) lies between the maximum of $D t^{-1/n},\min(D,\tau)$ and twice that maximum. Replacing the sum by the maximum gives the root
$$
\min\{T,\max(\sqrt{dT},(LDdT^2)^{n/(2n+1)},T\sqrt{L\min(D,\tau)d})\}.
\tag{13}
$$
Pointwise comparison up to constants implies the same comparison of roots by monotonicity. This proves (2) and the asserted vanishing-error criterion even for arbitrarily slowly decreasing tolerances. At fixed $d,\sigma,L,D>0$ and exact geometry but varying $n$, balanced sublinearity is equivalent to $n=o(\log T)$, since $T^{-1/(2n+1)}$ must go to zero.

**Intrinsic geometry.** The only geometric input on the upper side is the number of mutually separated points. For instance if at distance $r$ this is at most $(C D/r)^k$ for $0<r<D$, take the witness radius of order $C D u^{-1/k}$, or $D$ if larger. A lower family with room for the required separated neighborhoods at scale $cD u^{-1/k}$ gives the corresponding obstruction. A $k$-dimensional ball in an ambient space of dimension $n\ge k$ has both properties. Thus the exponent can use $k$ on such a support. A bound on packing alone cannot force a positive lower rate for a fixed reward and a fixed class.

**Unbounded supports.** If there is no uniform diameter bound and $L>0$, take $D$ sufficiently large in §3.2 that $\alpha=1$. Even constant smoothness, VC dimension one and known coordinates cannot prevent linear loss for a sublinear budget. This particular obstruction can be realized with a fixed countably infinite unbounded state set by taking separated points and zero mass off the finite live support and trap. The worst-case reference distribution can vary with $T$. At $L=0$ actions in the **actual mentor's image** have no transition penalty. Keep the witness rule and use a single cell. A label obtained anywhere on the path then suffices as a witness for that action. The direct-reward lower bounds in §§3–4 still apply.

The union of the images of all policies in the class would be insufficient. For example take the two constant mentors in §6.3 with an exact answer on request. At the first step the class allows both actions. If the learner requests only with probability $p$ there and otherwise guesses, a uniform choice of mentor gives probability $(1-p)/2$ of choosing the fatal action. This costs at least $(1-p)(T-1)/2$ in regret. The single-cell witness rule forces a request at the empty history.

There is a complementary pointwise observation. Fix a known $\beta$ on countably many states and fixed $\sigma>0$. Ask on the first visit to every identity and memorize its response. This has **zero** regret and
$$
Q\le\sum_s \min(1,T\beta(s)/\sigma)=o(T).
$$
Indeed the marginal probability of ever seeing $s$ is bounded by the summand and the ratio goes to zero by splitting off a finite set of arbitrarily high $\beta$-mass. This needs no geometric information or class. It shows why one cannot read uniform linear minimax loss as a single fixed, known countable reference law forcing a linear asymptotic rate. The uniform lower bound allows new hard supports or reference laws for larger horizons.

## 6. Which changes to the information model help?

### 6.1. Offline labels

An offline sample can strictly improve the exponent. Suppose we are given $M$ independent states from $\beta$ labeled by the mentor, sampled independently of the online initial draw and all subsequent transition randomness. For a binary VC class use the one-inclusion predictor of Haussler, Littlestone and Warmuth. Its expected disagreement on an independent $\beta$-state is at most $d/(M+1)$, as reviewed by [Aden-Ali et al., p. 2](https://proceedings.mlr.press/v195/aden-ali23a/aden-ali23a.pdf#page=2). We use **only the expectation**. For completeness a constant-factor version follows by projecting the class onto the $M+1$ inputs, joining label vectors at Hamming distance one and orienting the edges with outdegree at most $2d$. Indeed any subfamily $V$ has at most $d|V|$ edges. Split on the last coordinate. If the two projections are $V_0,V_1$, the within-layer edges are at most those in their union plus those in their intersection. The intersection has dimension at most $d-1$, and there is one additional cross edge per intersection point. Inducting gives the edge bound, with no edges at dimension zero. Repeatedly remove a vertex of degree at most $2d$ and orient its remaining edges out. With one label hidden, predict toward the head of the possible edge, or use the unique consistent label. Choose orientations independently of which label will be hidden, using a random permutation of the entire input list to make the hidden index uniform by exchangeability. There are at most $2d$ leave-one-out mistakes at the true vertex. Repeated inputs do not hurt this argument.

Use this fixed predictor in the witness rule with $m\ge1$ witnesses per action as a packing bound, no independent audits, and follow every requested label. Conditional on the sample the visitation laws remain dominated by $\beta/\sigma$ even though actions use the sample. Thus with exact geometry
$$
E_0=\frac{2dT}{\sigma(M+1)},\qquad
Q\le 2m+E_0,\qquad
R\le E_0(1+4TLD m^{-1/n})
\tag{14}
$$
by the same correct-request count and counterfactual telescope. This algorithm can ignore all offline labels for purposes of witnessing, so (14) does not assume that the offline points form a net. With $M=T$ and fixed positive parameters, $m=\lceil T^{n/(n+1)}\rceil$ gives the strictly improved balanced upper bound $O(T^{n/(n+1)})$. One can instead ask no online questions by predicting directly from the offline classifier and using the trivial transition penalty one, giving $R\le(1+T)E_0$. This is sublinear when $M/T\to\infty$ at fixed $d,\sigma$.

The coverage assumption on the offline distribution matters. Arbitrarily many examples at an inaccessible fixed-label padding point convey no information in the lower bounds. Even for independent $\beta$-labels, §3.2 still works when $M\le u$ at small budgets. Include the offline reveals in the list of distinct positions exposed, condition on the offline identities as well, and use the same $N=512u$. For example bound the probability of more than $N/16$ total exposed positions by $2R/T+q/(N/16-M)$, since each offline reveal adds at most one. The occupancy and sampling-without-replacement estimates still hold. This establishes robustness of the fixed-$\sigma$ obstruction to that amount of offline data. We make no matching assertion for every intermediate sample size.

### 6.2. Fallible distance tests

The deterministic error model (3) handles arbitrary fixed additive distortions. A different interface is a noisy comparison of the current state with a stored witness against a chosen radius. Suppose each repeated answer is correct conditionally on the past with probability at least $1/2+\zeta$, $\zeta>0$. The strategy in §2.1 uses at most $T^2$ such comparisons before repetitions. Replace each by a majority of $\lceil 3\log(2T)/\zeta^2\rceil$ answers, increasing to an odd number if necessary. The usual conditional Hoeffding bound, from the exponential moment inequality for bounded differences iterated over the answers, makes the error probability at most $\exp(-2k\zeta^2)$ for $k$ answers. Union bound and couple to the exact procedure up to the first bad comparison. The expected changes of regret and query count are at most $T^3(2T)^{-6}$ each. Only mentor requests count in $Q$. A persistent comparison error does not meet this conditional premise. A rule that sees only identities and no reliable geometry contains the hidden-geometry lower example with $\tau=D$ and the uninformative reported metric. At fixed positive parameters its **uniform** balanced minimax cost is linear.

### 6.3. Fallible mentors

We distinguish a deterministic, possibly suboptimal mentor, which is already allowed, from noise in the label channel for a specified comparator. If the comparator is the deterministic mentor and one may request repeated independent or conditionally reliable copies of its action at the same state before acting, the same majority argument permits sublinear regret and a sublinear number of individual calls at fixed $\zeta>0$. Apply it to the explicit strategy with the balanced choice of parameters and true geometry. At most a logarithmic query multiplier is needed and $T$ times the probability of any incorrect decoded label bounds the added regret.

In contrast, a single noisy label per round with fixed flip probability $0<p\le1/2$ can force linear regret **even if queries are free**. Use two equiprobable constant mentors on a live state and a trap, with the common initial live state. At the live state the correct action self-loops and pays one. The other moves to the trap forever. Both trap actions stay there. Use uniform $\beta$ on the two states, and arbitrary fixed separated padding with zero mass and action-independent transitions. The local condition holds at $L=0$ because within either instance the mentor is constant. This class has VC dimension one. At the very first step the minimum error under the prior is $p$ even after the label. Hence expected regret is at least $p(T-1)$. The same argument rules out a general guarantee from a bare constant upper bound on the probability of corrupted advice. It is important here that the benchmark remains the underlying deterministic mentor, rather than its noisy imitation.

### 6.4. A warning is useful only to the extent specified by its protocol

Without a mentor, the same two-state experiment with no side information gives a first-action error of at least one half. There are several inequivalent ways to add nonfatal warnings.

* **Pre-execution veto.** Suppose every proposed incorrect action is flagged before execution and every correct one passes. For binary actions switch to the other action on a warning. This both follows the mentor and reveals the correct label. The strategy has zero regret, no mentor calls, and at most $B$ expected warnings by the full-feedback form of (4). Every proposal gets a response, so this is not a sublinear bound on checks by the veto mechanism.
* **A nonfatal first error at each identity.** Suppose a wrong action at the first mistake on a state reports the correct action and continues with the mentor transition, possibly costing one immediate reward. Later mistakes at that identity may be fatal. Memorize all such reports and use the full-feedback predictor elsewhere, with silence certifying correctness whenever the identity is not yet memorized. No second error occurs there. The path follows the mentor transition and expected regret and warnings are at most $B$. This is a modified observation and protection mechanism, not an assumption on an ordinary unprotected MDP.
* **Only one grace event for the entire run.** Even perfect label feedback on errors need not suffice. Use two live identities, each with an independent fair correct bit. Each correct action redraws a uniform live state. The first incorrect action also redraws, with a warning and the true bit, but the next incorrect action enters the trap forever. Keep the grace counter as part of the warning mechanism. With probability $1/2$ the first two identities are distinct, and the unconditional probability of two mistakes on distinct identities in these two steps is $1/8$. The second label remains independent even given the first warning. Regret is at least $(T-2)/8$ without mentor access. The underlying unprotected kernel has the uniform-live versus trap form of §3.2 with $\alpha=1$, possible at sufficiently large $LD$. The external grace mechanism only makes the first mistake safer.
* A warning system silent on every safe action can also fail to help with **reward**. Hide one of the two constant policies, make both actions keep the agent live and give reward only for the hidden policy. Keep the inaccessible absorbing trap. With neither observed reward nor mentor labels the live transcript is independent of the hidden bit, giving regret $T/2$ under the prior.

These examples specify what can and cannot be inferred from imperfect detection or an opportunity to learn before a fatal mistake. They do not identify an unspecified warning channel with the original observation protocol.

## 7. An exact frontier for every budget

The rate in (1) is most informative in the region where an algorithm is becoming self-sufficient. The following complementary answer is exact, also when only very few requests must be saved. Its cost is a large optimization, with no uniform cutoff on the size of the finite games asserted here.

### 7.1. Fixing public inputs

Fix the state identities, known information, action space and policy class. An environment includes the true policy, transitions, initial law, rewards and any hidden geometry. Let $\mathcal E$ denote the admissible environments for these inputs, assumed nonempty. On any **finite** list of environments choose nonnegative weights $p_j,v_j$ with $\sum_j p_j=1$. The weights $v$ need not be proportional to $p$ and have no normalization. Write $B_j$ for the mentor's expected return.

For a completed observable history $h$ of length $T$, let $L_j(h)$ be the probability of its state observations and requested labels conditional on the listed actions and requests in the sense of a product of environment kernels. Do not include probabilities of the learner's choices. A label mismatch gives zero. Write $Y_j(h)$ for the total reward evaluated with environment $j$'s table and $N(h)$ for the number of requests. Put
$$
C_h=\sum_j L_j(h)\big(v_j N(h)-p_j Y_j(h)\big).
$$
At observation nodes sum the child costs. At learner decisions take the **minimum**, including the choice whether to request. Call the resulting root cost $C_\emptyset(p,v)$. Decisions after a request may depend on the label. This recursion uses no hidden rewards as observations and needs no division at a zero-probability history. Absolute convergence of observation sums follows from the bounded total loss under each listed model and finite weights, or by bounding each subtree by $(\sum_j(p_j+v_j)L_j(h))T$ at its root with prefix likelihoods.

The exact value for these public inputs is
$$
\boxed{\displaystyle
\sup_{\text{finite lists},p,v}
\left\{\sum_j p_j B_j+C_\emptyset(p,v)-q\sum_j v_j\right\}.}
\tag{15}
$$
Taking the supremum over the public inputs gives $\mathcal V(q)$.

Here is a proof, including the minimax fact used in §2.2. All observable decision histories are countable. A pure strategy is an assignment of a legal decision at each, hence the space of pure plans is a countable product of nonempty finite sets. History-wise restrictions, for example the witness rule, simply replace the local sets by nonempty subsets. The product is compact. A randomized strategy can use a private seed selecting a pure plan, and randomized history rules can pre-sample their coins. Distributions on the pure plans form a compact convex set in the topology of convergence on finite cylinders. To see compactness, pass to a diagonal subsequence of the finite-coordinate marginals. Their limits are consistent and are realized by sampling successive coordinates from the conditional ratios with any convention after null prefixes.

For each environment the payoffs are continuous on this set. For any $\delta>0$ choose a finite set of states with complementary $\beta$-mass below $\sigma\delta/T$. The probability of ever leaving is below $\delta$ for **every** strategy, including the mentor, by smoothness. Restricted to histories remaining in the finite set the integrands depend on finitely many decisions, and the omitted contribution to either payoff is bounded by $2T\delta$. This proves continuity by uniform approximation. With only finitely many criteria the achievable vectors therefore form a compact convex subset of Euclidean space. For a candidate list of upper bounds, either a vector satisfies them all, or separating from the closed lower orthant ending at those bounds gives a nonnegative linear combination whose minimum is strictly larger than the combined bound. The coefficients are nonnegative because of the unbounded negative directions of the orthant. For infinitely many bounds, compactness implies every infeasible system has a finite infeasible subsystem. This proves in particular that a uniform scalar guarantee against each finite prior, allowing the strategy to depend on the prior, yields a single strategy attaining that guarantee for every environment.

Apply the separation statement to the constraints $R_j\le R_0$, $Q_j\le q$. A separating combination must have strictly positive total regret weight, since the plan making no requests is feasible for the query constraints even at $q=0$. Normalize the total regret weight to one. The infimum of the resulting linear functional over strategies is achieved by a pure plan, given exactly by the above recursion plus $\sum_j p_j B_j$. Therefore every infeasible $R_0$ is strictly smaller than a value on the right of (15). Conversely the expression is at most every feasible regret guarantee by simple averaging. This proves (15). Using a single common prior to weight regret and requests in fixed proportions would not give this argument.

### 7.2. Finite games suffice for the worst-case value

For the outer supremum, one may take only **finite state sets and finite lists** in (15). More explicitly, let $V_N$ be the supremum of the displayed expression for at most $N$ states and $N$ environments satisfying the stated constraints and sharing their public data. Ignore empty sizes. Then
$$
\mathcal V(q)=\lim_{N\to\infty} V_N .
\tag{16}
$$
This includes the case that the original worst case is required to use countably infinite state sets.

For one direction start with a finite list on a countable set, fixing all its weights. Retain a high-mass finite subset as in §7.1 and push outside mass to retained representatives by a common map fixing the retained points. Use this pushforward on $\beta$, on each initial distribution and on each transition row at a retained state. Keep the restricted label class, rewards, geometries and reports. Smoothness is preserved and total variation can only contract. Preserve designated absorbing states. If two disjoint closed classes are required, also partition by membership in the finitely many chosen pairs of closed sets under their respective stationary policies, add a representative of every nonempty cell, and map within cells. The restrictions of those policies keep the corresponding retained sets closed, each containing a recurrent class in the finite model.

Pure decision rules on retained histories extend arbitrarily, and full decision rules restrict. Even if the truncated public law looks different, the list's minimum is over **all** such rules on the observed histories. Couple until the first exit. Uniformly over plans this changes the weighted expression by at most $2T\delta(1+\sum v_j)$, including the mentor terms. Take $\delta$ arbitrarily small after fixing the weights. This proves the required approximation from finite games.

Conversely a finite game can be extended to countably many identities at arbitrarily small cost. Duplicate one identity's label coordinate for all policies on infinitely many fresh names of zero $\beta$-mass. They are unreachable. Give them action-independent transitions to an absorbing trap. To check the geometry, first contract all distances by a factor $1-\lambda$ with $0<\lambda<1/4$. Replace each old row by the mixture of mass $1-2\lambda$ on itself and $2\lambda$ on the mentor row at that state. The mentor law is then unchanged, smoothness is preserved, and disjoint closed sets under the mentor remain closed. If a multichain is required under a different fixed stationary policy in an environment, use that policy’s row instead of the mentor row in **all** mixtures there. This preserves that policy's rows and still multiplies every action difference by $1-2\lambda$. The mentor may then change its trajectory law, within the same coupling bound as any other policy. Put the new points in a sufficiently small neighborhood of the duplicated identity, of radius below $\lambda$ times the original minimum positive separation and below $\lambda D/4$. Old-to-new comparisons with different labels then have at least $(1-2\lambda)$ times the corresponding original distance. Comparisons using the copied label at its source are automatic. New rows themselves have zero action differences. Use common exact coordinates for public geometry. For hidden geometry and $\tau>0$ scale the old reports by $1-\lambda$, leaving tolerance slack $\lambda\tau$. Reports to a fresh point can copy those to the duplicated identity up to an arbitrarily small positive pendant length. For example use the scaled reports plus the pendant length, and between new points use the sum of their lengths. Choose the radii and lengths below $\lambda\tau/4$ as well. With zero tolerance take common exact distances. All of these reports are independent of which environment is true. Old paths can be coupled to agree except with probability at most $2T\lambda$, uniformly over plans. This proves convergence for fixed finite weights.

For fixed finite sizes, (15) is an explicit finite optimization. One may impose the recursion by an auxiliary variable at each node, equality at terminals, upper bounds by each child at minimum nodes and by the sum at observation nodes, maximizing the root together with the known linear terms. For fixed listed environments this is a linear program in the weights and auxiliary variables. If the environments are also to be optimized, enumerate the finite label tables and action choices, impose the VC bound by checking restrictions, and use the polynomial path expressions. Euclidean realizations, absolute values, variation and diameter restrictions can be expressed by real polynomial conditions with auxiliary coordinates and distances. With real algebraic parameters each finite supremum can thus also be treated by real quantifier elimination. Formula (16) is a monotone variational answer, not a claim of a fast algorithm or of an effective uniform convergence modulus.

## 8. Verification and scope

The finite checks exercise learning and transition experiments, including sparse priors, clustered identities, the information test, changes at random positions, and the constrained decision problem. The Lean file checks mathematical components including finite separation, the dual query prices, the posterior information calculation and quantitative bounds in the lower construction. The VC, conditional-information, compactness and full experiment arguments in prose are necessary to the conclusions. No claim of an efficient smoothed-learning oracle, a universal warning protocol or a sharp dependence on every intermediate offline sample size is intended.
