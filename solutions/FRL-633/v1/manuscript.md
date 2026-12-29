# A limitation of action-value regression with simulator resets

## 1. The answer depends on what the oracle fits

Suppose a learner can restart a simulator at a state it has seen. It can also ask for a least-squares fit of the optimal action-value class on any data it chooses. Can the learner solve a covered decision process with polynomially many calls if this class contains the truth?

We give a negative answer in the black-box model. At every ordinary state the average of the optimal action values will be public and exactly right in **every** candidate function. The maximum will encode progress towards a reward. A good regression fit to an arbitrary collection of artificial labels can reveal nothing about that progress. The argument allows all states, all actions and arbitrarily precise labels in the same query.

The distinction matters for the question raised by [Mhammedi, Foster and Rakhlin, §§3–5](https://arxiv.org/pdf/2404.15417v2#page=14). Their statistically efficient SimGolf uses global optimization. Their RVFS uses additional assumptions and works with **state values**. A least-squares oracle for $Q$ does not by definition supply a least-squares oracle for $\max_a Q(\cdot,a)$. In §7 we show that adding the latter oracle suffices on the hard family here.

### Model

All spaces are finite. A horizon-$H$ process has a fixed initial state, separate state sets at successive times and rewards in $[0,1]$. Write $V_h^*=\max_a Q_h^*(\cdot,a)$ and take the terminal continuation value to be zero. Let $\mathcal F=\prod_{h=1}^H\mathcal F_h$ be a finite product of action-value classes. The only required representation assumption is $Q_h^*\in\mathcal F_h$. For the lower bound we give the learner the following resources.

* It knows all state names and can sample a fresh reward and successor from **any** named state and action, at a cost of one call. Training with local resets only is a special case.
* One optimization call returns the entire minimizing table for
$$
   \sum_{h,x} L_{h,x}\big(f_h(x,\cdot)\big),\qquad f\in\mathcal F.
   \tag{1}
$$
Each $L_{h,x}$ can be any finite real convex function on $[0,1]^A$. All our tables take values in this cube. Choices across states and across calls are unrestricted. In particular the learner can sum arbitrarily many squared errors with arbitrary real responses and nonnegative weights. Linear objectives of either sign are allowed. We also allow a separate oracle for cost-sensitive classification over the greedy policies, as specified below.
* Computation and the use of returned tables are free. Before any calls the learner may see the entire list of alternatives we use to hide each distinguished table. The only access to the additional, unknown members of the classes is through the stated oracles. The oracles use fixed tie rules. A guarantee for a black-box ERM returning a minimizer must allow these rules.
* The learner returns a policy, possibly randomized and dependent on the history during execution. Its value is the expected return on fresh transitions. A budget includes preprocessing. The proof even permits additional charged oracle calls during a single evaluation episode, subject to the same total bound. Free unbounded calls after training are outside this convention.

For a distribution of state-action pairs $d_h^\pi$ under a policy $\pi$, the coverability coefficient is
$$
 C_{\rm cov}=\max_h\sum_{x,a}\sup_\pi d_h^\pi(x,a).
$$
For pushforward coverability replace the sum by $\sum_y\sup_{x,a}P_{h-1}(y\mid x,a)$ at transitions into a new layer, with the initial law contributing one. These formulas follow by normalizing the pointwise supremum to a probability distribution. Conversely any dominating measure of mass $C$ must have at least the displayed mass.

### Result

**Theorem 1.** For each sufficiently large integer $k$, set
$$
 H=k^2+1,\quad A=16k+1,\quad q=2^{\lfloor k/4\rfloor}.
$$
There are two families satisfying
$$
 C_{\rm cov}\le A(k+2),\quad
 \log|\mathcal F|=O(k^8),\quad \log|\mathcal S|=O(k)
 \tag{2}
$$
with unique optimal actions at ordinary states and total realized reward at most one. In the first family $C_{\rm push}\ge 2^k$. In the second $C_{\rm push}\le k+2$. In either family, for every randomized learner with at most $q$ simulator calls and $q$ optimization or classification calls in total, there is a fixed instance on which
$$
 \Pr\!\left\{V_1^*(x_1)-V_1^{\widehat\pi}(x_1)\le 1/10\right\}<1/3.
 \tag{3}
$$
In fact this upper bound on success tends to zero. The learner may know which family it faces. The same impossibility of polynomial complexity holds for uniformly bounded expected call counts.

The two claims use the same hidden action experiment. The first addresses plain coverability with an exponential pushforward coefficient. The second shows that by itself even a small pushforward coefficient fails to make this particular oracle sufficient. The gap can become exponentially small. We make no lower-bound claim against RVFS under its assumptions, against arbitrary representations of the class, or against optimization coupling different states in one loss.

The proof has two parts. In transductive prediction [Wu, Lemmas 4.1–4.2](https://arxiv.org/pdf/2611.28757v2#page=7) uses a public set of binary predictions to control the chance that a hidden alternative wins a fixed query. [His proof of Lemma 5.2, part II, (24)–(25)](https://arxiv.org/pdf/2611.28757v2#page=10) bounds the first changed reply along a run with the public set. We use the same comparison strategy. For the decision process the losses can be convex in a vector, the hidden displacements have different lengths, and even the state names returned by the simulator can depend on earlier hidden choices.

A finite set of alternative tables defeats each fixed convex query with high probability (§§2–3). A decision process makes the transcript independent of the best actions until a rare event, if only these alternatives are returned (§§4–5). Running both experiments on the same random inputs then handles adaptivity (§6).

## 2. A small list for many simultaneous scores

Let $D$ be a finite set of size $n$ and $[A]=\{1,\ldots,A\}$. A word is a map $D\to[A]$. We will choose a public list of words **before** any scores are specified. Write $w_i$ for the range of the $A$ real scores $b_{i,a}$ at $i$. Write $\bar b_i$ for their uniform average and $z_{i,a}=b_{i,a}-\bar b_i$.

**Lemma 2 (one-sided comparison).** For integers $p\ge1$ and $A\ge2$ there is a list $\mathcal C\subseteq[A]^D$ with
$$
 |\mathcal C|\le 1+\sum_{l=1}^{\min(n,2p+1)} {n\choose l}A^l.
$$
For every $I\subseteq D$ and every array of scores, put $S^2=\sum_{i\in I} w_i^2$. If $w_i\le S/\sqrt{16Ap}$ for $i\in I$, then
$$
 \max_{\gamma\in\mathcal C}\sum_{i\in I} z_{i,\gamma(i)}
 \ \ge\ \frac{\sqrt p}{4\sqrt A}S.
 \tag{4}
$$
Without any range condition the maximum is at least zero.

**Proof.** For each word form the vector of indicators of all assignments to nonempty sets of at most $2p+1$ positions. By the convex hull theorem of Carathéodory the mean of these vectors under independent uniform letters is a convex combination of at most one more than the number of coordinates. Alternatively, if the positive weights have larger support, take a nonzero affine dependence, subtract a multiple until a weight first vanishes and iterate. The remaining words give the list, with a probability law matching independence up to $2p+1$ distinct positions. A linear average is preserved, proving the last claim. Fix one such list and law.

Assume $S>0$. Split $I$ into $p$ groups so that each contains at least $S^2/(2p)$ in squared ranges. For the first $p-1$ groups stop at this threshold. Each uses at most $S^2/(2p)+S^2/(16Ap)\le S^2/p$, leaving enough for the last. For group $j$, let $Z_j$ be the sum of its centered scores under fully independent uniform letters and let $\sigma_j^2=\mathbb E Z_j^2$. The largest and smallest score deviations at a position have squared sum at least $w_i^2/2$ when $w_i>0$. Thus
$$
 \sigma_j^2\ge \frac{S^2}{4Ap},\qquad
 |\mathbb E Z_j^3|\le \max_{i\in I}w_i\,\sigma_j^2\le \frac12\sigma_j^3 .
 \tag{5}
$$
Indeed in the expansion of the third moment every term involving an independent singleton is zero. Each remaining third moment in absolute value is at most its range times its second moment.

Change the weights of the words by the nonnegative factor
$$
  W=\prod_{j=1}^p W_j,\qquad W_j=\frac12(1+Z_j/\sigma_j)^2 .
$$
Under independence $\mathbb E W_j=1$ and
$$
 \mathbb E[Z_j W_j]=\sigma_j+\mathbb E Z_j^3/(2\sigma_j^2)
 \ \ge\ \sigma_j/2.
$$
Consequently $\mathbb E W=1$ and $\mathbb E[W\sum_j Z_j]\ge\sum_j\sigma_j/2$. Both expectations are unchanged under the small list law. Each expanded monomial uses at most $2p+1$ distinct letters, including when some positions repeat. This weighted mean is at most the maximum on the list, which proves (4). No independence between different uses of the list is needed. $\square$

A symmetric absolute-moment estimate alone would leave a sign problem here. An extreme word with a large negative sum of centered scores would be useless to an oracle maximizing a gain. Weighting by the displayed square selects a positive sum even when individual scores have very asymmetric distributions.

## 3. Hiding one action-value table

At each position $i$ let $u_i\in[0,1]^A$ and let $d_{i,1},\ldots,d_{i,A}$ be vectors with sum zero. Give the learner a finite set $E_i\subseteq[1,R]$ containing one, with all $u_i+r d_{i,a}$ in the cube for $r\in E_i$. Assume coordinate $a$ is the unique maximum at this vector. Fix any $r_i\in E_i$. Our exceptional table has rows
$$
  f^*(i,\cdot)=u_i+r_i d_{i,\theta_i}
  \tag{6}
$$
where the $\theta_i$ are independent and uniform on $[A]$. In particular the row mean **over the hidden choice** is $u_i$, even when the scale $r_i$ is unknown. In our application the average over actions will also be the same scalar for every realized row.

**Lemma 3 (a single call).** Let $k\ge1$ be an integer. Set
$$
 p=\lceil16 A R^2 k\rceil,\qquad m=32 A p .
 \tag{7}
$$
There is a public set $\mathcal B$ with
$$
 \log |\mathcal B|=O\!\left((m+p)\log(2+n A\max_i |E_i|)\right)
$$
independent of the choices $r_i,\theta_i$, consisting of tables of the form (6) with at most $m$ scales different from one. For any fixed collection of convex losses $L_i$, the probability that $f^*$ strictly beats the best member of $\mathcal B$ on $\sum_i L_i(f(i,\cdot))$ is at most
$$
 e^{-2k}+e^{-4p}.
 \tag{8}
$$
The same is true for a fixed sum of arbitrary costs of the individual greedy actions.

**Proof.** For each word in Lemma 2 take all rows with that letter and unit scale. Include all changes on at most $m$ positions, allowing arbitrary letters and scales there. This takes at most
$$
 |\mathcal C|\sum_{l=0}^{\min(n,m)}{n\choose l}(A\max_i |E_i|)^l
$$
tables. A change may leave the original row intact.

Use gains relative to $L_i(u_i)$ and define the scores
$$
 b_{i,a}=L_i(u_i)-L_i(u_i+d_{i,a}).
$$
The mean $\bar b_i$ is nonpositive by convexity and the zero vector sum. Since $r_i\ge1$, the actual gain of the exceptional row satisfies
$$
 g_i=L_i(u_i)-L_i(u_i+r_i d_{i,\theta_i})\le r_i b_{i,\theta_i}.
 \tag{9}
$$
This uses $u_i+d_{i,\theta_i}$ as a convex combination of the center and the actual row. For greedy action costs use the uniform average cost minus the cost of the letter as the score and the gain. Then $\bar b_i=0$ and (9) holds with multiplier one regardless of the actual scale. In what follows the multipliers are fixed numbers in $[1,R]$.

Put the $\min(m,n)$ largest ranges $w_i$ in a set $J$ with arbitrary fixed tie resolution. Let $I=D\setminus J$ and $S^2=\sum_{i\in I}w_i^2$. The public tables can match the exceptional rows on $J$ whatever word is used on $I$. In fact at any $i\in J$ where $\theta_i$ equals a particular letter minimizing the score, they can gain at least $w_i$ **more** than the exceptional row. The minimum is nonpositive, so by (9) the actual gain there is at most that minimum. A unit-scale row attaining the maximum is available as a replacement. This argument only establishes the existence of a table in the public set. It does not require anyone to identify the exceptional letters.

On $I$ the exceptional gain is at most
$$
 \sum_{i\in I}\bar b_i + R\sqrt{k}\,S
 \tag{10}
$$
except with probability at most $e^{-2k}$. For $S=0$ the claim is deterministic. Otherwise apply Hoeffding's inequality to the independent scaled scores in (9). Their mean sum is at most $\sum_{i\in I}\bar b_i$, and the sum of squared ranges is at most $R^2S^2$.

If all ranges in $I$ are at most $S/\sqrt{16Ap}$, (4) and (7) give a public word with gain at least (10) on $I$. Make the replacements on $J$. This also covers $I$ empty.

Otherwise $|J|=m$ and every position in $J$ has range greater than $S/\sqrt{16Ap}$. The number of designated minimizing letters hit in $J$ is binomial with mean $m/A$. With probability at least $1-\exp(-m/(8A))$, at least $m/(2A)$ are hit, by the multiplicative Chernoff bound. The extra gain on $J$ alone is then at least
$$
 \frac{m}{2A}\frac{S}{\sqrt{16Ap}}
   =4\sqrt{p/A}\,S\ \ge\ R\sqrt{k}\,S.
$$
Use the last assertion of Lemma 2 on $I$. The union bound proves (8). $\square$

The lemma covers arbitrarily unbalanced coefficients, including a query that puts almost all its weight on one state. It uses the convexity **within** a row. It gives no such conclusion for a loss of several rows together, for an arbitrary nonconvex loss of the row, or for an oracle returning all minimizers.

## 4. A process in which progress is invisible to the row mean

### Values first

Use the parameters of Theorem 1 and put
$$
 \rho=1-1/k,\qquad c=1+1/(2k),\qquad
 M_h=\rho^{h-1}/5,\qquad v_j=c\rho^{-j},
 \qquad w_j=1-\frac{v_j-1}{A-1}
 \quad(0\le j\le k).
 \tag{11}
$$
An ordinary state $x$ at time $h$ has a private level $j$ and a private letter $\theta_x$. We want its optimal action values to be
$$
 Q_h^*(x,a)=M_h
 \begin{cases}
  v_j & a=\theta_x,\\
  w_j & a\ne\theta_x .
 \end{cases}
 \tag{12}
$$
Their average is $M_h$ since $v_j+(A-1)w_j=A$. The best value is $M_hv_j$.

For $k\ge2$ we have $\rho^{-k}\le4$. For example, $x\log(1-1/x)$ increases for $x\ge2$ by $\log(1+t)\le t$ at $t=1/(x-1)$. Thus $c\le v_j\le 5$. Also
$$
 \rho c=1-\frac1{2k}-\frac1{2k^2}
  <1-\frac1{4k}\le w_j <1<c .
 \tag{13}
$$
In particular (12) lies in $[0,1]$ and has a unique maximizing action.

Start at time one at level zero. Before the last time, these are the dynamics, with zero reward except as stated.

1. A correct letter at $j<k$ moves to level $j+1$.
2. A correct letter at $j=k$ pays $M_hv_k$ and enters a zero-reward absorbing state.
3. A wrong letter goes to level one with probability
$$
 \beta_j=\frac{w_j-\rho c}{c-\rho c}
 \tag{14}
$$
and to zero otherwise. Both outcomes have positive probability.

At time $H$ an ordinary state pays a Bernoulli reward of mean (12) and stops. Absorption always has zero continuation, including at the last time. There is at most one positive payment on any path. Backward induction gives (12). Indeed the correct letter preserves $M_hv_j=M_{h+1}v_{j+1}$ until payment. The other letters interpolate between $M_{h+1}v_0=M_h\rho c$ and $M_{h+1}v_1=M_h c$. In particular
$$
 V_1^*(x_1)=c/5>1/5.
 \tag{15}
$$
A wrong letter destroys accumulated progress above one. The small probability of a terminal payment will prevent a cheap way of reading out the level.

### State names and the random instance

We now specify exactly how the level process becomes a fully observed finite MDP. The numerical name observed by the learner is itself the state. The level and correct letter are fixed functions of that name, with the layer included. No unobserved memory is needed to determine the transition law.

Write
$$
 B=2^{4k},\qquad N=B^2,\qquad
 U\in\{2^k,1\},\qquad J_h=\min(k,h-1).
$$
At every time $h\ge2$ there are $U$ public groups, each with $N$ public ordinary names. We also allow one absorbing name per layer. In each ordinary group put $B$ names at each level $1,\ldots,J_h$ and all remaining names at level zero. Choose these partitions independently and uniformly at random, once for the entire instance. Level zero has size $N-J_hB\ge B$ for large $k$. Assign independent uniform letters to all ordinary names including the initial state, independently of the partitions.

On the first transition choose the next group uniformly, independently of the level. After that keep the same group until absorption. Conditional on a group and a next level, draw the next name independently and uniformly from its fixed bucket in that layer. All choices of next level above are thus defined even for starts at arbitrary ordinary names.

### Coverage and class size

Under any policy starting at $x_1$ the ordinary mass entering a group is at most $1/U$. Within a bucket the incoming mass is uniform. Hence at a given layer the sum over states of the largest possible incoming probability is at most $J_h+1$ for ordinary states, plus at most one for absorption. Multiplying by $A$ suffices even for randomized history-dependent policies. For pushforward coverability, a row of the transition kernel is a mixture of bucket distributions and the possible absorbing mass. There are at most $U(k+1)+1$ such distributions, giving that upper bound. At the transition from time two to time three choose one ordinary predecessor per group. These $U$ rows have pairwise disjoint supports for $k\ge2$, giving the lower bound $U$.

Use Lemma 3 independently to specify a public set $\mathcal B_h$ on the ordinary names of each layer. Take $u_x=M_h\mathbf 1$ and let $d_{x,a}$ be the displacement from that center of the level-zero row with correct letter $a$. The sum of these vectors over letters is zero. Use exactly the scales
$$
 r(j)=\frac{v_j-1}{c-1}\in[1,8k],\qquad 0\le j\le J_h .
 \tag{16}
$$
The corresponding row is exactly (12). Set $R=8k$ in (7). Every alternative that can be returned is a table of rows with the same known average and the same list of possible levels as in the process. It need not be globally consistent with any transition law. All candidates use zero rows on absorbing names.

Define
$$
 \mathcal F_h=\mathcal B_h\cup\{Q_h^*\}.
 \tag{17}
$$
At the root every possible row is already available. In every subsequent layer the true table has at least $B>m$ nonunit scales for large $k$ and is always a new member. Even exact class cardinalities are independent of the draw. We have $p=O(k^4)$ and $m=O(k^5)$, with $\log(2+UN)=O(k)$. Lemma 3 gives $\log|\mathcal F_h|=O(k^6)$, proving (2) after summation. Neither membership tests on arbitrary proposed tables nor an enumeration of the hidden members are included in black-box access.

An optimization call minimizes separately in each layer, resolving ties by a fixed public ordering of the alternatives before any additional table. Thus for the response to change when we add the truth, that table must strictly improve the objective in some layer. For the extra classification oracle allow arbitrary sums of costs of greedy actions over the layers, with a fixed convention at absorption. It can return an entire minimizing policy and even a realizing table, using the same rule. We use two separate kinds of calls. A joint loss adding an arbitrary nonconvex letter cost to an arbitrary convex row loss is not part of the model.

## 5. An experiment with fresh names

Run training and one independent deployment episode, allowing
$$
 T=q+H
$$
transition requests including that episode. We distinguish three experiments.

* The real experiment uses the actual process and (17).
* A comparison experiment uses the actual process with just the public sets $\mathcal B_h$ in the oracles.
* An ideal experiment uses just those sets too, pays zero everywhere and always returns a fresh ordinary name after a nonterminal ordinary request. It chooses the group as in the real process. Absorbing and final requests have their natural zero responses. A call explicitly starting at a named state is allowed, even if that state has never been returned.

A fresh name is uniform among names in the destination layer and group that have never been used as a simulator source or returned as a simulator successor. A name appearing in a regression query does not count as used. All labels in an arbitrary query are permitted, including every possible simulator name. At most $2T$ ordinary names are used apart from the root.

### A completion of the ideal experiment

Fix a learner tape, the ideal public record, and the independent group and name random choices used to generate it. This record, including the resulting queries and the actions on the deployment episode, is independent of all hidden letters. Draw those letters independently and uniformly. Attach levels to this record as follows.

1. The root and any ordinary name first introduced by a direct simulator start have level zero.
2. For each returned ordinary name use the level rule of §4 with the source letter, recorded action and an independent coin for (14). If a correct letter at level $k$ would have paid early, assign level zero to this successor and continue anyway.
3. Complete all remaining partitions by uniform draws subject to the assigned levels and the original bucket sizes. There is room even if all $2T$ names go into one bucket. These completions use independent auxiliary randomness.

Every returned ordinary name has just one incoming edge in the record. A name reused for resets retains its original level and letter. With the public record fixed, the **whole** level assignment in layer $h$ depends only on earlier-layer letters and on auxiliary randomness independent of the letters. This follows by induction in layer order, even if the learner starts a later layer before visiting an earlier one. In particular, conditional on that record and on the levels at time $h$, the letters at time $h$ are still independent uniforms. We will need this property without conditioning on agreement with the comparison experiment.

### Cost of coupling

**Lemma 4.** The comparison and completed ideal experiments admit a coupling for which the records, all letters and all partitions agree except on an event of probability at most
$$
 E_T=
 \frac{2kBT}{N-2T}+\frac{2T^2}{B}
      +T A^{-k}+T\rho^{H-1}.
 \tag{18}
$$
Here agreeing records include the payments. In particular all payments in the comparison experiment are zero on agreement.

**Proof.** Generate the completed ideal experiment in request order, writing each assigned level when needed. This has exactly the law just described since none of those assignments affects the public record. Use the same letters in the comparison experiment and expose its partitions lazily. Given the letters and the assignments exposed so far, the remaining names in each bucket form a uniform completion with the remaining counts. To see that this property persists, one can expose a direct-start name by the proportions of remaining counts. For a requested bucket draw, first decide between a name already assigned to that bucket and a fresh one according to their respective counts. In the fresh case all unassigned names are equiprobable by permutation symmetry. Conditional on the returned name the unexposed partition is still uniform, since sampling any particular member of this bucket has the same probability. The comparison oracles use only public tables, so their answers impose no further restrictions. The construction includes the fresh evaluation trajectory in exactly the same way as a simulator conversation.

While the experiments agree, a new direct start in the comparison experiment hits a nonzero level with conditional probability at most $kB/(N-2T)$. Couple at level zero otherwise. For a sampled successor in a requested ordinary bucket, the probability of an already assigned name is at most $2T/B$. Otherwise use the ideal fresh uniform name and assign it the same level. This gives the first two terms of (18), with slack. The counts refer only to simulator names. There is no bound on how many names the learner has written in its losses.

For an early payment consider its ideal edge and follow the incoming edges backwards. Starting from zero, an incorrect letter can take the level only to zero or one. To pay from level $k$ requires at least $k$ consecutive correct letters counting the payment edge itself. The same implication holds after the artificial continuation from an earlier payment. Conditional on the public record, each specified run of $k$ edges along an ancestry has probability $A^{-k}$, since the source names are in different layers and their letters are independent. There are at most $T$ candidate last edges. This argument allows the learner to try every action at the same source. There is no assertion that repeated trials there use independent letters.

At the last layer a payment has probability at most $5 M_H=\rho^{H-1}$ for each request. Use fresh reward coins. Taking the union bound gives (18). If the records never differ, use the same uniform completion in both experiments. After a first discrepancy continue each process according to its own conditional law. This proves the coupling. $\square$

The comparison process is important. With the actual ERM oracle a reply might constrain many unvisited states, and lazy uniform completion conditional on those replies would need justification. We next restore that oracle using fixed full tables.

## 6. Restoring the real oracle

**Proof of Theorem 1.** Generate the comparison experiment on a fixed draw of the process, with the learner tape and random inputs for transition requests. On the same draw run the real experiment using the same random inputs up to any first difference. This is legitimate also with lazy exposure in the comparison experiment. One can first define its joint law by sampling a complete instance and then fresh transition randomness. In the lazy description the unexposed assignments just represent conditioning in this same law. The real process can use fresh randomness after the first difference.

If the real oracle were to give a different answer along the comparison record, it would have to do so for a query on that record. In at least one layer the true table would then **strictly** improve on the public minimum. Ties in (17) can even be resolved by ordering tables by the total number of nonunit scales in the table, smaller first, then ordering tables lexicographically. For the root, the true row already occurs among the public rows. For later layers every public table precedes the true one.

On the agreement event in Lemma 4, it suffices to check for these strict improvements along the completed ideal record, using its completed tables. Bound the probability of this latter event **unconditionally** in the ideal experiment. Fix its public record. A particular query in it is now fixed. For any one layer condition further on that layer's levels alone. They specify all scales in (16), and the letters in that layer are independent uniforms by §5. Apply Lemma 3 on its ordinary names, dropping the common absorbing loss. A union bound over the at most $qH$ query and layer pairs gives
$$
 \Pr\{\text{any positive deployment reward in the real experiment}\}
 \ \le\ E_T + qH(e^{-2k}+e^{-4p}).
 \tag{19}
$$
No independence of the scales of later layers from the current letters is used. One must not condition on those later scales in the application of Lemma 3.

For large $k$, $2T<B$, $N=B^2$ and $T\le 2^{1+k/4}$. The first two terms of (18) go to zero by $B=2^{4k}$. The other two do as well, using $A\ge2$ and $(1-1/k)^{k^2}\le e^{-k}$. The last term in (19) vanishes by (7). Since the reward total never exceeds one, the right side of (19) bounds the expected value of the returned policy averaged over the instance, the learner and training. By (15) a $1/10$-optimal policy has value greater than $1/10$. Markov's inequality bounds the average success probability by ten times (19). At least one fixed instance has success probability no larger than this average. This yields (3).

For clarity, when an algorithm is specified only with a bound on real runs, truncate it on every transcript at the budgets and have a fixed policy ready at truncation. This leaves bounded real runs unchanged. For a uniformly polynomial expected number of calls in the listed parameters the same truncation at $q$ costs $o(1)$ probability by Markov's inequality. A guarantee such as $2/3$ on every instance would still contradict the vanishing bound. $\square$

The comparison also applies if a solver wants to return a number for the optimum in addition to a policy. Knowing (15) in advance does not change the argument. For the related value estimation problem we change the initial level in §7.

## 7. Two checks on the interpretation

### The maximum can be recovered by a different fit

**Proposition 5.** On the families of Theorem 1, add a least-squares oracle over the state-value classes
$$
 \mathcal V_h=\{x\mapsto\max_a f_h(x,a): f_h\in\mathcal F_h\}.
$$
It need return only the minimizing value function, without an action-value witness. With the original action-value regression oracle and local resets, polynomially many calls in $k$ and $\log(1/\eta)$ now suffice to return an executable optimal policy with probability at least $1-\eta$, for $0<\eta<1/2$. Even polynomial-size query data supported only on visited states suffice.

**Proof.** Write $b_h=cM_h$ for the smallest ordinary state value allowed by any candidate in layer $h$. For $2\le h\le k+2$ the true value at positive levels exceeds $b_h$ by at least
$$
 D_h=M_h(v_1-c)=b_h/(k-1)\ \ge\ D_0:=1/(40k)
 \tag{20}
$$
for $k\ge2$. Indeed $\rho^{k+1}\ge1/8$. Public alternatives differ from $b_h$ on at most $m$ ordinary names. Both the scale and the number of exceptional names in this observation matter.

For each such layer collect $n_0$ independent trajectories with uniform actions from the start, retaining the state at that layer. Here $n_0$ will be polynomial. Up to time $k+1$ the trajectory cannot yet have absorbed. For $h\le k+1$ the last incoming action is correct with probability $1/A$ and advances to a positive level. For $h=k+2$, the preceding level can equal $k$ only if the transition into it used the correct action, since a wrong action leads at most to one. Its probability is at most $1/A$. So the chance of a positive ordinary level at the retained time is at least $(1-1/A)/A\ge1/(2A)$ throughout. This estimate holds on each fixed process.

Take $s=\lceil 4(m+1)/D_0^2\rceil$. First aim for constant success probability. Take $n_0$ large enough that $n_0/(4A)\ge s$ and $(k+1)\exp(-n_0/(16A))\le1/16$, with $n_0$ polynomial in $k$. A binomial lower-tail bound ensures at least $s$ positive ordinary draws at every required layer except with probability $1/16$. The probability of any repeated ordinary name within these batches is at most $(k+1)n_0^2/B$ by the bucket size, which is below $1/16$ for large $k$. Retain all ordinary draws, removing duplicates.

On the retained set in each layer ask for a state-value least-squares fit with every label equal to one. Relative to the constant $b_h$, the improvement at a positive true name is at least $D_0^2$, since
$$
 (1-b_h)^2-(1-V_h^*(x))^2
  =(V_h^*(x)-b_h)(2-b_h-V_h^*(x))
  \ge (V_h^*(x)-b_h)^2 .
$$
Every true improvement is nonnegative. A public alternative improves the sum by at most $m$. The fit therefore returns exactly $V_h^*$ on the **whole** layer. The learner can now pick $s$ distinct visited positive names at every time $2,\ldots,k+1$ using the returned values.

For each of these names, and also at the initial state, use local resets for every action to estimate the mean of reward plus the returned next-state value. This random variable lies in $[0,2]$. With polynomially many independent draws all these estimates are within $D_0/(8\sqrt A)$ of the correct action values except with probability $1/16$, by Hoeffding and a union bound. Indeed one can condition on successful collection and use fresh draws, as the value functions on that event are exact. At any layer with $s$ selected names the true squared loss on the $sA$ estimates is at most $sD_0^2/64$. Every public alternative disagrees in maximum by at least $D_0$ on at least $s-m$ of the names. It incurs at least $(s-m)D_0^2/4$ from one action at each of those names. Hence the action-value regression returns the whole true table. At the initial state the correct action is directly identifiable from the estimates, since the gap $M_1(c-w_0)$ is at least $1/(10k)$.

Use that action and the greedy actions of the recovered tables. They attain the early payment at time $k+1$ with certainty on the good event, so later decisions are immaterial. This gives an optimal policy with probability at least $13/16$. To amplify, repeat the entire procedure independently on the fixed instance, using a default policy if a required selection fails. At execution take a majority of the proposed actions separately at each state, resolving ties arbitrarily. Each successful run gives the same optimal decisions at every ordinary name through time $k+1$, so a strict majority of successful runs suffices simultaneously. A logarithmic number of repetitions gives the stated guarantee. $\square$

Regression with target one on the maximum involves $(1-\max_a f(x,a))^2$. It is nonconvex on the action cube, as the two distinct unit coordinate vectors and their midpoint demonstrate. Proposition 5 pinpoints why this easy query on the induced class is unavailable under (1). It gives a comparison on these families only.

### Estimating the value alone

**Proposition 6.** A modification of either family makes even estimating $V_1^*(x_1)$ to absolute error $1/25$ impossible with probability $2/3$ uniformly under the budgets of Theorem 1.

**Proof.** Make the public list of allowed levels $0,\ldots,k$ at every layer, including the possible root rows. In every group after the root give each positive level $B$ names as before. Use either root level zero or root level $\lfloor k/2\rfloor$. Keep a uniform hidden root letter and use the same public oracle base for both possibilities, including every root row. The induction and the upper bounds in (2) still hold. For the large pushforward bound choose ordinary predecessors of level zero. These exist in each group.

The fresh-name record has the same distribution in the two cases. For the completion only the fixed root assignment changes. A run leading to early payment now requires at least $\lfloor k/2\rfloor$ consecutive correct letters, also when traced back to a direct start at another name. Thus (18) with $T A^{-\lfloor k/2\rfloor}$ in place of $T A^{-k}$ and the restoration argument imply that the two transcript laws each couple to the common ideal law with failure probability $o(1)$. This covers the output estimate. Yet the two values differ by
$$
 \frac c5\left(\rho^{-\lfloor k/2\rfloor}-1\right)
 \longrightarrow \frac{\sqrt e-1}{5}>\frac2{25}.
$$
For large $k$ the two acceptable intervals are disjoint. Under a fair choice the average success probability is at most $1/2+o(1)$ because the common ideal estimate can fall in at most one interval. Some fixed instance has at most that success probability. $\square$

## 8. Scope and related results

The coefficient in (2) is the all-policy coefficient of [Xie, Foster, Bai, Jiang and Kakade, Definition 2 and Theorem 1](https://arxiv.org/pdf/2210.04157v1#page=6). Their Golf guarantee assumes completeness as well as realizability. [Mhammedi, Foster and Rakhlin, Theorem 3.1 and Algorithm 1](https://arxiv.org/pdf/2404.15417v2#page=5) obtain a polynomial statistical guarantee using local simulator samples and optimal action-value realizability. They impose a Bellman comparison involving both consecutive layers in the search for an optimistic function. The proof above gives no obstruction to that statistical result. Indeed an enumeration of the full class would change our experiment.

There are several separate changes in [their Theorem 4.1](https://arxiv.org/pdf/2404.15417v2#page=11) relative to Theorem 3.1. [Section 4.1](https://arxiv.org/pdf/2404.15417v2#page=8) uses state-value approximation with additional assumptions, including a gap in the first setup or all-policy realizability in the second. Its discussion of convex optimization over state values should not be equated with an ERM for the action-value product. Even at ordinary names our last-layer action gaps can be exponentially small. Absorbing names have ties. Proposition 5 gives a separate positive statement about the information supplied by a fit over the induced class. It applies without any assumption that the learner can approximately solve a global optimism problem.

[Rohatgi and Foster](https://proceedings.mlr.press/v291/rohatgi25b.html) study which supervised oracles suffice for reward-free exploration under structured observation assumptions. Their reset comparison uses a regression task for the representation. Here the available predictors are candidates for the optimal action values of a specified reward problem. We use a finite query lower bound with unrestricted intervening computation.

The sign and scale of the inequality in (9) are essential to the separation. A query may penalize even a very small violation of a relation among the actions at one state. The public alternatives therefore preserve the average exactly. They have the same available directions as the hidden row, and a shorter displacement along a direction can be better under a convex loss. In contrast, rewarding the size of the maximum at many names directly exposes the hidden table.

The result answers the question with **only** black-box action-value ERM. It leaves open the power of different oracles, additional representation promises, and efficient learning under other combinations of coverability and gap assumptions. In particular this is neither a separation between resets and ordinary online data in statistical sample complexity nor a lower bound on runtime with an explicit class. Human review and priority remain pending.
