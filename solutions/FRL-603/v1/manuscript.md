# Reactive planning with two states per observation

## 1. Two questions and three computational models

All tables are explicit and rational. A finite state emits an observation, and the policy draws an action from the distribution for that observation, independently on each visit. Conditional on state and action the transition and expected reward are given. The reward is between zero and one. The starting law is part of the instance. Write $n$ for the number of hidden states. We use

* the normalized discounted criterion $V_\gamma=(1-\gamma)\sum_{t\ge0}\gamma^t\mathbb E r_t$ for $0<\gamma<1$, and
* the Cesàro criterion $V=\lim_{T\to\infty}T^{-1}\sum_{t<T}\mathbb E r_t$.

Every reactive policy induces a finite homogeneous Markov chain, so the second limit exists. With one recurrent class it is the stationary reward independent of the start. In general we explicitly use the starting law. A supremum over policies need not be attained for the second criterion. Removing the normalization leaves all discounted approximation ratios unchanged.

[Azizzadenesheli, Lazaric and Anandkumar, COLT 2016, pp. 3–4](https://proceedings.mlr.press/v49/azizzadenesheli16b.pdf#page=3) define a stationary average reward and seek an approximate policy with performance close to optimum. The catalogue asks about multiplicative discounted approximation. We address both. For deterministic observations call the largest number of states sharing a signal the **ambiguity**. In the ordinary output model the policy lists each probability as a numerator and denominator written in binary. The last part also considers mantissas with binary exponents and normalization.

**Theorem 1.** For either discounted POMDPs, or expected average reward restricted to models where every deterministic reactive policy induces one recurrent class, the following are equivalent.

1. $\mathrm P=\mathrm{NP}$.
2. A deterministic polynomial-time algorithm can output an ordinary rational reactive policy attaining a fixed positive fraction of optimum.
3. For every rational $0<\epsilon<1$ in binary, a deterministic algorithm can output an ordinary rational reactive policy attaining at least $1-\epsilon$ times optimum, in time polynomial in the table bit length and $\log(1/\epsilon)$.

In item 3 one may equivalently supply a positive integer number of accuracy bits in unary. We count reading the accuracy parameter as well. In the discounted case necessity holds even for fixed $\gamma=1/2$, binary actions, ambiguity at most two and deterministic transitions acyclic off sinks. For both criteria, necessity also holds with binary actions, ambiguity at most two, strictly positive transition rows and a common inverse-polynomial Doeblin minorization. On those latter families, even any fixed additive guarantee strictly below $1/2$ requires $\mathrm P=\mathrm{NP}$. With deterministic observations, ambiguity one identifies the hidden state, so exact optimal planning is ordinary finite MDP planning. Randomized polynomial algorithms with success probability at least $2/3$ replace the class equality by $\mathrm{RP}=\mathrm{NP}$.

**Theorem 2.** For unrestricted starting-law Cesàro reward, there are $O(d)$-state families with binary actions, at most two states per signal, zero-one rewards and deterministic transitions such that for every $0<\epsilon<1$, a guarantee of relative error $\epsilon$ forces at least $2^{d-1}\log_2(1/\epsilon)$ ordinary bits in a single policy entry. Conversely in every $n$-state instance relative error $\epsilon$ can be attained with
\[
 2^{O(n)}\big(\operatorname{poly}(L)+\log(1/\epsilon)\big)
\]
bits per probability, with $L$ the table bit length. This applies also to stochastic observations and arbitrarily many actions. The proof gives a polynomial-size representation by **normalized** floating-point weights and a polynomial verification algorithm to relative accuracy. In this representation the equivalences in Theorem 1 hold for general Cesàro reward. With ordinary fractions both polynomial-time output guarantees are impossible on that class regardless of complexity assumptions. Even a single fixed positive approximation ratio would require exponential output length on the example.

### What was already known

[Lusena, Goldsmith and Mundhenk, §4](https://www.cs.cmu.edu/afs/cs/project/jair/pub/volume14/lusena01a.pdf#page=10) study inapproximability including deterministic stationary policies. [Bose, Ibsen-Jensen and Totzke, Theorem 3.4](https://arxiv.org/pdf/2405.09406#page=8) give hardness for memoryless randomized play in one-player reachability games. Their hidden-clause argument and repetition already suggest a negative answer in general. Their [§7](https://arxiv.org/pdf/2405.09406#page=26) also treats succinct strategies and value verification at much greater generality. We give direct proofs to locate the transition at two hidden states per signal, address the precise two reward criteria, and quantify the necessary and sufficient precision as a function of $n$.

## 2. Conflicting tests

Take a 3-CNF formula. Give each literal **occurrence** a distinct observation. Use two actions labelled zero and one. A successful run has two parts.

* For each variable, a private selector chooses its truth value. Scan the occurrences of this variable on a path for the chosen truth value. At each falsified literal require action zero at that occurrence's observation. At a true literal use a padding state with a private observation that ignores the action. The two paths merge at the next selector.
* For each clause, a depth-two binary tree of private selectors chooses one of its three literal occurrences. Map the fourth leaf to an existing test, so there are only three test states. At the chosen occurrence require action one at its observation. Proceed to the next clause.

Every wrong action at a test goes to failure. A run surviving the last clause succeeds. All remaining states, including selectors, padding and sinks, have distinct private observations. There are two test states per literal occurrence, since exactly one truth value falsifies it. All successful paths have a common length and the construction uses linear size in the formula with unused variables removed.

If the formula is satisfiable, a satisfying assignment and a true choice per clause give a deterministic policy succeeding surely. To upper bound an arbitrary stochastic policy, pre-sample just the private selectors. This specifies a potential path ignoring test failures. For an unsatisfiable formula, at least one clause has no true literal under that path's assignment. Its selected occurrence will have to pass both tests. Conditional on the selectors, the two action draws at this shared observation are independent, and the probability of meeting both requirements is at most $p(1-p)\le1/4$. This upper bound remains valid for success if a failure could occur before those tests, by pre-sampling the two draws as well. Averaging over the selectors preserves the bound.

Use $k$ copies in series with disjoint observation sets and a common failure state. Conditional on reaching any copy the same soundness bound holds. Thus the success probability $P$ is one for a suitable policy in the yes case and at most $4^{-k}$ for every reactive policy in the no case. Let success and failure absorb, with reward one only in success. With $H$ transitions to success, the normalized discounted return from the start is $\gamma^H P$. This proves the fixed-discount multiplicative assertion, with the discount regarded as part of the data or fixed in advance. In particular allowing polynomial dependence on $(1-\gamma)^{-1}$ as in the catalogue does not help. Even though the benchmark can be exponentially small, the separating threshold is rational with polynomial bit length.

### One uniformly mixing construction

Let $P_\pi$ be the resulting chain and $e$ the point mass at the start. Change every transition row, independently of action, according to
\[
 \widetilde P_\pi=(1-\rho)P_\pi+\rho\mathbf1\nu,\qquad
 \nu=(1-\sigma)e+\sigma\,{\rm Uniform}.
\]
Here $0<\rho,\sigma<1$. Every entry is at least $\rho\sigma/n$. This has no effect on the observation aliases. The stationary law is the geometric mixture of $\nu P_\pi^j$ with continuation $1-\rho$, by direct multiplication. The normalized discounted law from $e$ has continuation $a=\gamma(1-\rho)$ and starting mixture
\[
 w=\frac{(1-\gamma)e+\gamma\rho\nu}{1-a},
\]
as is seen by solving $d=(1-\gamma)e+\gamma d\widetilde P_\pi$. Both starting mixtures are within $\sigma$ in total variation of $e$. Hence the attainable yes performance is at least $a^H-\sigma$ for both criteria and every no performance is at most $4^{-k}+\sigma$. Take $k$ large enough, then $\sigma$ small enough, both constant depending only on the desired gap. Taking $\rho=1-\gamma=\tau/(2H)$ for a sufficiently small fixed rational $0<\tau<1$ gives $a^H\ge1-\tau$. The contraction in total variation is at most $1-\rho$ per transition. These games separate performances arbitrarily close to zero and one.

A proposed rational policy is evaluated exactly in polynomial bit time by solving a rational linear system on these instances. An algorithm meeting either fixed guarantee would therefore decide 3-SAT. In the randomized case, accept only when the verified performance exceeds the no bound. This has one-sided error. A fixed but unspecified success ratio can be replaced by any smaller positive rational constant.

## 3. Ordinary output when a tree is guaranteed

For a finite chain $Q$, let $\tau_i$ be the sum of products of edge probabilities over directed spanning trees pointing toward $i$. When $Q$ has one recurrent class, $D=\sum_i\tau_i>0$ and the stationary weight of $i$ is $\tau_i/D$ by the Markov chain tree theorem. This includes transient states with weight zero. One proof is to pair a tree rooted at $i$ plus an extra edge out of $i$ with the resulting unique cycle. For an edge from $i$ to $j$, remove the cycle edge out of $j$ to obtain a tree rooted at $j$ plus that removed edge. The inverse reinserts the removed edge and cuts the cycle just before $j$. Summing the weight identity over $i$ gives stationarity, including self-loops. A directed tree exists precisely when some vertex can be reached from every state, which is equivalent to one recurrent class.

For the discounted problem take $Q=\gamma P_\pi+(1-\gamma)\mathbf1\mu_0$ for initial law $\mu_0$. This has one recurrent class and its stationary law gives the normalized discounted criterion by the same geometric formula. For average reward under the promise in Theorem 1 use $Q=P_\pi$. Each $Q$ entry and each state reward is a nonnegative affine expression in policy probabilities. Thus $N=\sum_i\tau_i r_\pi(i)$ and $D$ are nonnegative sums of monomials of degrees at most $n$.

Throughout, bit bounds can be generous. Let $L\ge2$ count the explicit encoding of all rational tables, dimensions and any supplied discount, with every cardinality at most $L$. A nonzero data probability or reward is at least $2^{-L}$, as is $1-\gamma$. Including an observation, an action transition and a discount costs at most $3L$ in negative binary logarithm. In each row of $\pi$ fix a largest entry. It is at least $1/L$. The resulting deterministic policy admits a positive tree by assumption or by reset. Its edges each have weight at least $2^{-4L}$ under $\pi$. Thus the randomized policy also has a unique recurrent class and $D(\pi)\ge2^{-4nL}$. For $n=1$ use the empty product.

For a positive integer $K$, round every probability $p$ up to $\lceil Kp\rceil/K$ and renormalize each row. Call the resulting policy $\pi'$. It has denominator at most $K+L$ per row, each entry is at least $p/(1+L/K)$, and each row has $\ell_1$ error at most $2L/K$. Consequently
\[
 N(\pi')\ge (1+L/K)^{-n}N(\pi),\qquad
 |D(\pi')-D(\pi)|\le n^n n(2L/K).
\]
For the second bound count rooted trees by choosing the root and one outgoing neighbor for each remaining vertex and telescope products of probabilities. Choose a power of two $K$ with $nL/K\le\epsilon/8$ and $2n^{n+1}L/K\le(\epsilon/8)2^{-4nL}$. Its bit length is polynomial. The tree ratio then retains at least $1-\epsilon/2$ of the original value. Compactness and the denominator bound give an optimizer.

For completeness, all finite-grid threshold decisions for rational policies belong to NP. Cap denominators by $K+L$, encode one denominator and a vector of numerators per observation, and verify the score by rational linear equations. Fraction-free elimination or determinant bounds give polynomial intermediate bit lengths. There is a computable polynomial $b$ bounding numerator and denominator bit lengths of every such score from the input and grid size, since clearing all input denominators and using the Leibniz determinant bound suffices. Distinct scores differ by at least $2^{-2b}$. Binary search down to a strictly shorter interval and prefix search in the witness bits recover a maximizing policy under $\mathrm P=\mathrm{NP}$. The same argument with amplified RP oracles for the polynomially many adaptive queries succeeds with probability at least $2/3$ if $\mathrm{NP}=\mathrm{RP}$. Invalid outputs on an erroneous transcript may be replaced by a uniform policy. The promise is needed for rounding, not for defining an NP language. A verifier may require the candidate chain to have one recurrent class. This completes Theorem 1.

## 4. The exact probability threshold with two states per signal

Fix $d\ge2$. The chain has $2d+2$ states. States $A_i,B_i$ emit observation $i$, for $1\le i\le d$. Success and failure are absorbing, with separate signals. All transitions are deterministic given the action. Start in $A_1$. Only success earns one per step. Everywhere else the reward is zero.

* At $A_i$ action one advances to $B_i$. Action zero restarts at $A_1$.
* At $B_i$ action one goes to failure. Action zero advances to $A_{i+1}$, with $A_{d+1}$ meaning success.

Let $p_i$ be the probability of one at observation $i$. Cesàro gain is the probability of eventual success by bounded convergence. An attempt ends with absorption or a restart. Denote the probabilities of success and failure before restart, starting from $A_i$, by $S_i$ and $F_i$. Then
\[
 S_{d+1}=1,\quad F_{d+1}=0,\qquad
 S_i=p_i(1-p_i)S_{i+1},\quad
 F_i=p_i^2+p_i(1-p_i)F_{i+1}.
\]
Positive gain requires $0<p_i<1$ for all $i$. In this case the probability of eventual success is $S_1/(S_1+F_1)$ since each attempt starts afresh and has positive probability of terminating play. Boundary choices have gain zero, even when there is no absorption.

For fixed $0<\epsilon<1$ put $q=\epsilon/(1-\epsilon)$. We claim that the **largest possible** $p_1$ attaining gain at least $1-\epsilon$ is $b_2$, where
\[
 b_{d+1}=\epsilon,\qquad b_i=\left(\frac{b_{i+1}}{2-b_{i+1}}\right)^2 \quad (i=d,d-1,\ldots,2).
 \tag{1}
\]
To prove this, set $Y_i=qS_i-F_i$. The required inequality is $Y_1\ge0$ for an interior policy. The suffix follows
\[
 Y_{d+1}=q,\qquad Y_i=p_i(1-p_i)Y_{i+1}-p_i^2.
\]
The right side is nondecreasing in the suffix value. For a positive upper value $y$ of the suffix, completing the square gives
\[
 p(1-p)y-p^2
 =\frac{y^2}{4(1+y)}-(1+y)\left(p-\frac{y}{2(1+y)}\right)^2.
\]
Thus the maximum $y_i$ of $Y_i$ for $i\ge2$ is positive and attained recursively by interior choices. Its transform $b_i=y_i/(1+y_i)$ obeys (1). Finally, $Y_1\ge0$ with $p_1>0$ is possible exactly for $p_1\le y_2/(1+y_2)$. The endpoint is attained at $p_i=b_{i+1}/2$ for $i\ge2$ and gives gain exactly $1-\epsilon$. In particular the supremum is one. No policy attains it since $F_1\ge p_1^2$.

Equivalently, with $u=(1-\sqrt{1-\epsilon})/(1+\sqrt{1-\epsilon})$ and $M=2^{d-1}$,
\[
 b_2=\frac{4u^M}{(1+u^M)^2}.
\]
Substituting $4u/(1+u)^2$ into the map in (1) replaces $u$ by $u^2$. Since that map is at most squaring on $[0,1]$, any successful approximation requires $0<p_1\le\epsilon^M$. Its ordinary denominator is at least $\epsilon^{-M}$. A rational input $\epsilon$ gives a rational endpoint policy. Each iteration replaces $a/b$ by $a^2/(2b-a)^2$, at most doubling the bit length up to a constant additive term. Thus for dyadic errors $2^{-k}$ the longest entry of the endpoint policy takes $\Theta(2^d k)$ bits.

This locates a precision threshold at ambiguity two. Under deterministic observations, ambiguity one is a fully observed MDP with a deterministic stationary optimum. The example needs a specified starting law and more than one recurrent class. Its precision obstruction is unconditional.

## 5. Bounding the smallest probabilities needed

We prove the matching upper order in Theorem 2. Write $L$ as in §3, with $L\ge n$. We count bits per probability including both parts of a rational. No assumption on observation ambiguity or on recurrent classes enters this argument.

### 5.1. A common family of trees

Let $\mu_0$ denote the starting law. For $0<\xi<1$ use the chain $(1-\xi)P_\pi+\xi\mathbf1\mu_0$. Its stationary reward is the Abel average of the original sequence from $\mu_0$, which converges to the Cesàro mean as $\xi\downarrow0$. For example summation by parts expresses it as an average of the first $j$ Cesàro means with weights $\xi^2j(1-\xi)^{j-1}$, $j\ge1$. These sum to one and give vanishing total mass to every fixed finite prefix.

Fix a policy support. Form a directed multigraph on the states and a new vertex $0$ with no outgoing edges. The old vertices are numbered $1,\ldots,n$. Omit terms with zero weight. The edges out of $i$ are

* ordinary moves $i\to j\ne i$ labelled by observation and action $o,a$, of weight $\Omega(o\mid i)\pi(a\mid o)P(j\mid i,a)$,
* resets $i\to j\ne i$ of weight $\mu_0(j)$, and
* root edges $i\to0$ labelled by $o,a$, of weight $\Omega(o\mid i)\pi(a\mid o)$.

In a tree toward $0$ every nonroot vertex has one outgoing edge and reaches $0$. Consider only trees with exactly one root edge. There is at least one such tree using resets to a state of positive initial mass. Among these trees let $b$ be the minimum number of reset edges. Let $\mathcal T$ contain all one-root trees with $b$ resets.

The denominator for $V$ is the sum $D$ of products on $\mathcal T$. The numerator $N$ uses the same terms multiplied by the reward of the state-action pair at the root edge. Indeed, in the stationary tree formula the root weights sum to one for the denominator and to the expected reward for the numerator. Group terms by the number of reset choices, stripping off $\xi^b$ and taking the limit. The factors $(1-\xi)$ on the ordinary moves tend to one. The leading denominator is positive. When the leading numerator vanishes the gain is zero. This proves the representation including for multiple recurrent classes.

Each product uses exactly $n-b$ policy entries, with repetition allowed. Let
\[
 W=\big(4(n+1)(L+1)^2\big)^n,\quad R=4nL+\lceil\log_2 W\rceil+2.
\]
There are at most $W$ possible edge selections. Every positive data factor per edge, including a possible reward, is at least $2^{-3L}$, and none exceeds one. If the supremum $V^*$ is positive, some support has a positive numerator term. Taking the uniform policy on that same support preserves $\mathcal T$ and gives $V^*\ge 2^{-4nL}/W\ge2^{-R}$. If $V^*=0$, a uniform policy suffices.

### 5.2. Truncating costs without changing any near-minimum tree

Fix $0<\epsilon\le1/4$, $\delta=\epsilon/(100n)$ and a policy of positive value at least $(1-\epsilon/8)V^*$. Larger errors can use the same bound with $\epsilon=1/4$. For each positive entry $j=(o,a)$ write
\[
 \pi_j=u_j 2^{-y_j},\qquad y_j\in\mathbb Z_{\ge0},\qquad 1/2<u_j\le1.
\]
Use the endpoint convention $u_j=1$ at powers of two. Round $u_j$ up to a multiple of $2^{-s}$ where $s=\lceil\log_2(2/\delta)\rceil$, obtaining $w_j$. Then $1\le w_j/u_j\le1+\delta$. For the moment use these **unnormalized** weights. The two tree sums increase by factors between one and $(1+\delta)^n$. Each positive coefficient in front of a power of two is at least $2^{-4nL}$.

For tree $T$, let $c(T)$ be the sum of the $y_j$ along its ordinary and root edges. Put $m_0=\min_{\mathcal T} c(T)$. Scale both raw sums by $2^{m_0}$. The scaled denominator is at least $2^{-4nL}$. The scaled numerator is at least $2^{-4nL-R-2}$ since the raw ratio is at least $(1-\epsilon/8)V^*/(1+\delta)^n$. Use the integer cap
\[
 K=4nL+R+\lceil\log_2 W\rceil+
    \lceil\log_2(1/\delta)\rceil+\lceil\log_2 L\rceil+6.
\]
Then $W2^{-K}\le\delta\,2^{-4nL-R-2}$ and $L2^{-K}\le\delta$. The goal is to preserve every excess $c(T)-m_0$ below $K$ exactly and keep all larger excesses at least $K$. We also require $y_j<K$ to remain fixed and $y_j\ge K$ to stay at least $K$.

**Lemma 3.** Such replacement exponents exist, with every exponent at most $2^{O(n)}K$. The constant is independent of the observation and action counts.

**Proof.** Give every ordinary edge cost $y_j$, every reset cost $A$, and every root edge cost $B+y_j$. Choose nonnegative integers $A>n\max_j y_j$ and $B>n(A+\max_j y_j)$. An optimum over *all* directed trees toward $0$ has one root edge and then exactly $b$ resets. Within $\mathcal T$ this adds a common $B+bA$ to all costs.

Here is the minimum arborescence fact needed below, with a proof to keep track of the number and shape of its variables. For nonnegative integral edge costs $c_f$ there is a laminar collection of nonempty subsets of the nonroot vertices including singletons, with nonnegative integral weights $z_U$ and
\[
 s_f=c_f-\sum_{U:\ f\ {\rm leaves}\ U} z_U\ge0.
\]
Some minimum tree has zero total slack and exits each positively weighted set exactly once. To see this, subtract the minimum outgoing cost at each nonroot vertex and choose one zero outgoing edge there. Add the subtracted amounts to singleton weights. If there is no directed cycle, the chosen edges give the assertion. Otherwise contract one chosen cycle, discard internal edges and retain parallel edges with their residual costs and original endpoints. Apply induction on the smaller graph. Lift its sets by expansion, adding their weights to any identical sets. The resulting family is laminar. Expand the contracted vertex's single chosen exit and keep every chosen cycle edge except the one from that exit's tail. All vertices still reach $0$, and internal cycle edges incur no further subtractions. Exits of lifted sets correspond to exits in the contracted tree. This proves the assertion, since every tree $T$ has excess over $\sum_U z_U$ equal to
\[
 \sum_{f\in T}s_f+\sum_U z_U\big(\#\{f\in T:f\ {\rm leaves}\ U\}-1\big).
 \tag{4}
\]
Every term is nonnegative. A contraction always leaves a rooted tree available, for every contracted vertex can still reach $0$. This is the directed branching contraction argument with edges oriented toward the root.

Include a common top node containing all vertices, including $0$, with fixed potential zero. Give each laminar set potential $P_U$ equal to the sum of weights from that node to $U$ in the inclusion tree. Thus $z_U=P_U-P_{\rm parent}$. For an edge $i\to j$ the total charge is $P_{\{i\}}-P_{\operatorname{lca}(i,j)}$, where the lowest common ancestor is the smallest set containing both endpoints, or the top node. There are at most $2n-1$ nonsynthetic sets since nonsingletons have at least two children. This difference of two potentials is important for the bound.

Now let the potentials, $A,B$ and all positive-entry exponents vary over nonnegative integers. For each slack $s_f$, each weight $z_U$ and each $y_j$, impose equality to its old value if below $K$, and a lower bound of $K$ otherwise. The old values witness feasibility. The minimum tree above continues to give zero in (4). Formula (4) shows that every tree with original excess below $K$ keeps exactly that excess. A tree with larger excess either keeps it or has a term at least $K$. This holds in particular for every tree of $\mathcal T$. We do not need the new penalties to select $\mathcal T$ lexicographically. Its membership is fixed by support, and the old minimizing tree belongs to it. Hence the new excess within $\mathcal T$ is still given by (4).

Each occurrence of an entry exponent in a constraint is alone among the entry exponents and has coefficient $+1$ in the expression being fixed or bounded below. Eliminate it by requiring each lower bound to be at most each upper bound for that exponent, including zero among the lower bounds. There is no comparison to make if there is no upper bound. This preserves integer feasibility, since the bounds are integer affine expressions. There remain at most $2n+1$ variables, including the two penalties. Each inequality has integer coefficients of bounded absolute row sum and right side at most $2K$ in absolute value. This follows directly from each slack involving at most two potentials, one penalty and one entry exponent, and from pairwise comparisons.

For detail on integer size, homogenize with a nonnegative height coordinate, so the original integral point has height one. The cone lies in the nonnegative orthant and is pointed. Each extreme ray has an integer generator with entries at most $2^{O(n)}K$. Indeed in dimension $d$ take $d-1$ independent tight rows, use the signed maximal minors and select the nonnegative sign. A rank smaller than $d-1$ would allow a nontrivial two-sided perturbation. In any minor at most one column contains right sides. Expanding along that column and using Hadamard on all remaining rows proves the bound. For minors omitting it the ordinary row bound suffices.

Express the height-one point as a nonnegative combination of at most $d$ such rays, for instance by intersecting the cone with the unit-coordinate-sum simplex and applying Carathéodory. The coefficients on generators of positive height are at most one. Subtract the integer parts of coefficients on height-zero generators times their integral generators. The result is still integral, has height one, lies in the cone and satisfies the same exponential bound. Back-substitute each entry exponent by the maximum of its lower bounds. This increases the bound by at most a constant factor and completes the proof.

### 5.3. Restoring probabilities

Keep $w_j$ and use the new exponents. After dividing out the minimum cost in each system, the two versions of either sum have identical terms of excess below $K$. Each remaining tail is between zero and $W2^{-K}$. Therefore each new scaled sum is within relative error $\delta$ of its former value. Before the change the unnormalized policy rows summed to between $1$ and $1+\delta$. Only entries with both old and new exponents at least $K$ can change. The row sums now lie between $1-\delta$ and $1+2\delta$. Normalizing changes each tree product by a factor between $(1+2\delta)^{-n}$ and $(1-\delta)^{-n}$. The final relative guarantee is at least
\[
 (1-\epsilon/8)(1+\delta)^{-n}
 \frac{1-\delta}{1+\delta}
 \left(\frac{1-\delta}{1+2\delta}\right)^n
 \ge 1-\epsilon/2.
\]
For the last step bound the three losses by $n\delta,2\delta,3n\delta$ respectively. Writing the probabilities as ordinary fractions over a common integer row sum takes at most the largest exponent plus $O(s+\log L)$ bits per numerator and denominator. Alternatively one can specify the weights with binary exponents before normalization. This takes polynomially many bits. The proof is existential and does not require access to an exact continuous optimizer.

## 6. Polynomial verification of a succinct policy

Here we specify each row by a nonempty list of positive dyadic weights with signed binary exponents and bounded binary mantissas. Missing actions have weight zero. The interpretation divides by the sum in the row. We show how to evaluate the starting-law average to arbitrary relative accuracy in time polynomial in the representation, table length and number of requested bits. This also shows why a long binary denominator in §4 is compatible with a short description.

Use the reset chain of §5.1 as a function of the formal parameter $\xi$. Compute positive leading terms at zero. Record zero separately and for a nonzero entry keep its integer order and positive leading coefficient. For addition use the smaller order or add coefficients when the orders tie. For products and quotients add or subtract orders and multiply or divide coefficients. The leading pair of $(1-\xi)P(i,j)+\xi\mu_0(j)$ is obtained directly from its two nonnegative summands. We never compute a difference of nearly equal probabilities.

To justify a polynomial-size circuit with only these operations, choose a state $b$ with $\mu_0(b)>0$. In the reset chain with $\xi>0$, every state reaches $b$. Keep the off-diagonal transition weights. Eliminate a state $i\ne b$, recording $s_i=\sum_{j\ne i}Q_{ij}>0$ and its incoming weights. For remaining distinct vertices $j,k$ replace
\[
 Q_{jk}\ \leftarrow\ Q_{jk}+Q_{ji}Q_{ik}/s_i.
\]
The missing diagonal is implicit. The new row-exit sum is the sum of the new off-diagonal entries, and paths to $b$ persist. In particular all required denominators are positive. The balance equation gives the eliminated weight $w_i=\sum_{j\ne i}w_jQ_{ji}/s_i$. Substitution in the other balance equations gives exactly the update, with self-returns cancelling on both sides. After eliminating all but $b$, set $w_b=1$, undo the eliminations in reverse order with the saved data, and form $\sum_i w_i r_\pi(i)/\sum_i w_i$. This equals the stationary reward at every positive $\xi$. Its limit is zero for a zero numerator or a positive final order, and otherwise is its leading coefficient. The order cannot be negative since the ratio stays in $[0,1]$.

There are polynomially many gates $G$, including computation of the normalized policy and the induced transitions. A sign or equality decision between **orders** uses integers of polynomial bit length since their magnitudes at worst double per gate. Structural zeros are exact. Coefficients are evaluated by normalized positive binary arithmetic with unbounded exponents. With $s\ge4$ mantissa bits one can keep local errors in natural logarithm below $16\,2^{-s}$. Indeed when leading binary exponents differ by more than $s+3$ on addition, dropping the smaller summand contributes relative error below $2^{-s-2}$. Otherwise align at most $s+3$ places. Truncating normalized products, sums and quotients to $s$ bits incurs relative error at most $2^{1-s}$ per operation, and rational input constants can be rounded by integer division. Thus the bound holds with room to spare. Absolute errors in log scale propagate by the maximum for positive addition and at most the sum for multiplication and division. With input rounding included among gates a bound on final log error is $2^G 16\,2^{-s}$. Taking $s=G+\lceil\log_2(1/\epsilon)\rceil+12$ suffices for relative error less than $\epsilon/32$. Absolute binary exponents also have polynomial bit length by the same doubling estimate with an additive constant. The arithmetic never materializes a shift by a binary-encoded huge exponent.

For an explicit polynomial cap in the witness search, one may take the bounds from §5. Each row of the reduced inequalities has coefficient norm at most $10$ excluding the height coordinate. In dimension $d\le 2n+2$, each generator coordinate is at most $(2K+1)d\,10^d$. The bounded point uses at most $d$ such generators with coefficients at most one. Substitution of a lower bound for an entry exponent uses at most three of these coordinates plus $K$. Thus weights with mantissa length $s_{\rm in}=\lceil\log_2(2/\delta)\rceil+2$ and exponent magnitudes bounded by $10(2K+1)(2n+2)^2 10^{2n+2}$ suffice. Restrict the search to this format. Comparing the computed score with a dyadic threshold needs only the exponent and mantissa. With $\mathrm P=\mathrm{NP}$, binary search on $[0,2]$ to width $\epsilon 2^{-R}/32$ and prefix search recover a witness whose computed score is within that width of the best computed score. If $V^*>0$ the width is at most $\epsilon V^*/32$. The rounding loss in §5 and the two relative evaluation errors then give at least $(1-\epsilon)V^*$. If $V^*=0$ any policy works. The randomized variant uses the same amplified NP queries as §3. Conversely the constant-gap hardness instances have enough separation that this verifier distinguishes the two promised cases for succinct outputs as well.

These conclusions concern explicit policies and their behavior. They do not claim polynomial-time solution of an exact threshold over arbitrary real-valued policies, or a sample-complexity lower bound for a learning agent with unrestricted memory.
