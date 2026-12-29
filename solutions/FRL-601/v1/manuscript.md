# Chance laws, value orders and strategy pairs in stochastic reachability games

## 1. A known time bound and a question about all laws

**Yes for the catalogue's single input.** [Gimbert and Horn, Theorems 3 and 4](https://arxiv.org/pdf/0712.1765v1#page=16) obtain the factorial algorithm. Their conclusion suggests updating a failed permutation. The specific single-exponential target is the catalogue's formulation. [Ibsen-Jensen and Miltersen, Theorem 1](https://arxiv.org/pdf/1112.5255#page=2) give a deterministic $O(k2^k(k\log k+n))$ algorithm for Condon's fair-coin model under their word-cost convention, and discuss strategy extraction. The constant and zero-coin cases need only polynomial time. Binary decision trees implement larger finite deterministic action sets without introducing any coins. Their discussion on page 3 distinguishes arbitrary probability encodings. [Auger, Coucheney and Strozecki, p. 3](https://arxiv.org/pdf/1901.05316v1#page=3) report a randomized method with expected time polynomial in $2^k$, the graph size and probability bit length.

There is also a direct reduction covering the latter case. Make the target absorbing with reward one and give all other transitions reward zero. The pathwise mean payoff is the reach indicator even on plays that never stop. [OpenAI, Theorem 11 and the reachability application, pp. 42–43](https://mathcommunity.github.io/oai-math-revised/papers/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf#page=42) give polynomial bit time for the exact value vector and both optimal policies with binary rational transitions. This conclusion uses the stated theorem. There is no claim here of a new scalar algorithm or of strong polynomiality for two players with arbitrary real transition scalars.

**Now fix just the support.** Give every random vertex its own unknown distribution, positive on all its outgoing edges. A planner may inspect the law before selecting a pair of policies from a stored list. How small can that list be? Which comparisons can ever reverse? If no transition can be extremely rare, do those answers change?

The results proposed here are as follows.

* A graph with at most $2^{k+2}$ nodes and $3^{k+2}$ edges represents exactly the attainable weak orders, including ties and nontermination. Every strictly increasing assignment of interior levels to one path is possible. A path also determines all optimal positional pairs.
* A shortest list needs one pair per **distinct unordered partition of all positions** arising from a regular path, defined in §4. Its length equals the largest number of pairwise incompatible laws. The sharp worst case is $k!$. The list and matching witnesses admit $3^k\operatorname{poly}(n+|E|)$ delay, including startup and exhaustion.
* If each binary outcome must have probability at least $\eta\in(0,1/2]$, put $q=1-\eta$. All games with $k$ random vertices retain all their attainable orders exactly in the regime
\[
 q^{\lfloor k/2\rfloor}+q^{\lceil k/2\rceil}>1.
\]
The same threshold is sharp for preservation of shortest list lengths. Section 5 gives an exact separation formula for unequal floors and arbitrary degrees. Section 6 treats decision and counting complexity.

The constructions build on the deterministic attractors and live orderings of [Gimbert and Horn](https://arxiv.org/pdf/0712.1765v1#page=9), the [never-worse relation](https://arxiv.org/pdf/1710.07903#page=9), [minimum optimal scheduler sets](https://arxiv.org/pdf/1904.01503#page=7) and the analytic argument for [discounted policy lists](https://frontierrltheory.com/questions/frl-598.html). The inputs here have two players and independent rows. We require optimality from every starting vertex. A policy in a pair sees the current position, with no law argument.

## 2. Orders as paths

There are $n$ positions, two distinct sinks $0,1$, a set $I$ of $k$ random vertices and two sets of decision vertices belonging to Max and Min. Every nonsink has at least one outgoing edge. At random vertices each visit draws afresh from the law there. The payoff is the indicator of ever reaching $1$. The opponent may randomize and use history. We use the standard positional determinacy theorem for finite stochastic reachability games, including simultaneous optimality from every start. See [Gimbert and Horn, §1](https://arxiv.org/pdf/0712.1765#page=3). Write $v(u)$ for the value at $u$. An *optimal pair* consists of one deterministic positional strategy for each side, each guaranteeing its value bound against every opponent.

Put $R=I\cup\{0,1\}$. For nonempty $A\subseteq R$, let $H(A)$ be the least deterministic Max attractor of $R\setminus A$ with all of $R$ terminal. Start at the target, repeatedly add Max vertices having a successor present and Min vertices having all successors present. In particular $H(R)=\varnothing$. **Set $H(\varnothing)=V$ by convention.** A deterministic trap that never reaches a terminal must still belong to the zero block.

The nodes are subsets $A$ of $R$. An edge adds a nonempty block $C\subseteq R\setminus A$. Put $B=A\cup C$. Require $0\in C$ exactly when $A$ is empty, $1\in C$ exactly when $B=R$, and never both. Only paths from $\varnothing$ to $R$ matter. On such a path the sets
\[
 W=H(A)\setminus H(B)
\]
partition all positions in increasing order. Each contains precisely $C$ among the terminals. Keep the edge if it passes both tests below.

1. Each random vertex of $C$ either has all successors in $W$ (**neutral**) or has a successor outside $H(A)$ and a successor in $H(B)$ (**mixing**). In particular the endpoint blocks have only neutral rows.
2. Except in the first block, initially mark all positions outside $W$ and the target $1$. Within $W$ repeatedly mark a random vertex having any marked successor, a Max vertex having a marked successor **in $W$**, or a Min vertex having all successors marked. Require that all of $W$ be marked. The round of first marking is the progress rank, with initial rank zero.

**Theorem 1.** These paths correspond bijectively to the attainable weak value orders on all vertices. If a path has $b+1$ blocks, any numbers $0=x_0<x_1<\cdots<x_b=1$ can serve as their values. For those numbers, the realizing laws are exactly the positive rows with the indicated successor means.

*Necessity.* At a threshold $t>0$, take $A=\{r\in R:v(r)<t\}$, which includes $0$. From $H(A)$ Max forces a terminal of value at least $t$ in finitely many moves and can then play optimally. Outside, Min can stay outside until a terminal in $A$ or forever, then play optimally upon a hit. This bounds the value by the largest value in $A$, strictly below $t$. Thus $H(A)=\{v\ge t\}$. The same argument applies above one with empty high set. It follows that no deterministic value can lie strictly between consecutive terminal values. Taking equal terminal values together yields the stipulated blocks. A positive weighted mean gives the first test.

For a positive block that fails the second test, consider the unmarked residue. Each remaining random vertex has only successors in that residue. Min can choose to stay in it. Max can stay or exit strictly downwards, since the Bellman maximum equals the block level. Min switches to an optimal policy on the first exit. Staying forever pays zero and every possible exit value is strictly below the block level. Finiteness gives a uniform strict shortfall, a contradiction.

*Construction.* The least-attractor rule gives at every deterministic position the desired maximum or minimum of the assigned successor levels. Indeed the threshold rule holds for each of the positive levels, by membership in the corresponding $H(A)$. At level zero the same tests determine whether any positive level is attained. A tight edge is one preserving the level. Min selects a tight edge. At positive levels Max selects a tight edge of smaller progress rank and at zero selects any tight edge. Neutral rows may use arbitrary positive probabilities. For a mixing row put a sufficiently small positive amount at every successor, then split the remaining mass between a minimum and a maximum successor to give the required mean.

For clarity, call a nonempty set $S$ of positive nonsinks **closed against Max's policy** if the selected Max edges stay inside, each Min vertex has at least one edge inside and all random successors stay inside. Such a set is impossible for the policy just constructed. Take a vertex of largest level in $S$ and smallest progress rank among these. At Max the selected edge contradicts minimality. At Min every internal successor would have to be equal in level, hence of smaller rank. At a random vertex the mean and maximality force all successors to have the same level, and one has smaller rank. None can be the target inside $S$.

Consequently the policy reaches zero or the target almost surely against every opponent. To see uniformity for a fixed law, start with those destinations and mark positive nonsinks that must make progress, using the selected edge at Max, all successors at Min and any successor at chance. A remaining set would be closed. In at most $n$ steps there is probability at least $p_*^n$ of following decreasing ranks to a destination, where $p_*>0$ is the smallest positive probability, or one if there are no rows. Apply the bound conditionally in successive windows.

Until that hit the assigned level is a bounded submartingale under Max's policy. Its stopped limit is the indicator of hitting the target before zero, giving Max the desired lower bound. With Min's policy the unstopped level is a nonnegative supermartingale, and at time $t$ dominates the indicator of reaching the absorbing target by $t$. Letting $t$ grow gives Min's upper bound. This proves the assertion even with ties, traps and cycles.

**Corollary 1.** The optimal pairs on a path are exactly the tight pairs whose Max part permits no such closed set. Sufficiency follows by the same proof. A nontight move at its own start loses the guarantee against an optimal opponent after that move. A closed set gives Min a way to keep play away from the target forever. All three conditions depend only on the **unordered equality partition**, since the zero class is the one containing $0$ and the target is fixed.

There are at most $3^{k+2}$ candidate edges by assigning each terminal to $A,C$ or the remainder. Every test is polynomial in the input graph size. For rational witnesses choose levels $j/b$. In degree $d$ reserve $1/(2d(b+1))$ per edge. The effect of the reserved mass on either endpoint mean is below $1/b$, so the residual interpolation works. The resulting denominators divide $2d(b+1)(h-l)$ on a mixing row with extremal indices $l,h$. Uniform neutral rows suffice. Thus $O(\log(2+(k+1)|E|))$ bits per probability suffice.

## 3. Why a factorial list always suffices

There is a useful distinction between solving one game and storing a pair for every possible law. We give the permutation argument explicitly to fix conventions on zero values and ties.

For any permutation, place $0$ first, then the random vertices in that order from low to high, then $1$. Lift the singleton terminal labels using $H$, even if some edges fail the path tests. Deterministic vertices take the maximum or minimum of their successor labels by the same threshold argument. At a positive label Max uses a tight edge decreasing the deterministic attractor rank for reaching that label or higher. More precisely, choose a successor already present when Max enters that threshold attractor. Its label must be equal. Min uses any tight edge. At label zero choose tight edges too. Fix tie breaking once.

Given a realizing path, refine each block to such a permutation, placing earlier progress ranks **later** in a positive block. Place $1$ last and $0$ first. Coarsening the resulting labels recovers the path since all old prefix cuts are retained. Both strategies are thus tight for the original levels.

Every random vertex $r$ at a positive level has some successor with strictly greater refined label. Indeed choose an earlier marked successor. For mixing vertices one can instead directly use a successor of higher level. For neutral vertices an earlier mark in the same block suffices. To see this for a deterministic successor, induct over progress ranks in that block before the rank of $r$. Max has an earlier tight successor. At Min all successors are earlier in the block or higher in value. Earlier random vertices, the target and all higher blocks already have larger labels than $r$. The deterministic extremum rule proves the induction.

If a closed set of positive nonsinks existed, take its largest refined label. At this label the selected Max edge decreases deterministic attractor rank. At Min an internal successor exists and must have that label and lower rank. Thus the set contains a terminal with this label. It cannot be the target. A random terminal has a higher successor, a contradiction. Corollary 1 now gives optimality. This proves the $k!$ upper bound.

It is attained on an acyclic game. Each of $k$ independent binary rows leads to the two sinks. For each unordered pair of rows put a Max vertex choosing one of them. At distinct probabilities of success the optimal decisions recover their entire permutation. Different permutations require incompatible pairs. The example with $k=3$ has thirteen attainable weak orders and six required pairs.

## 4. Exact minimum and enumeration

A path is **regular** if every interior block contains exactly one mixing row. Every interior block has at least one. Otherwise, among vertices of that block of smallest progress rank, a neutral vertex needs an earlier equal successor, as does a Max vertex. At a Min vertex at least one successor is equal by tightness and all such successors are earlier. There is no sink there.

Use the product of open probability simplices as the parameter domain, with one coordinate per row eliminated by normalization. All openness below is relative to this domain. A regular path holds on a nonempty open set. Collapse every interior block to its unique mixing row, keeping $0,1$ absorbing. With fixed support, every interior state in this chain has a positive-probability path strictly upwards, so all are transient. Thus the harmonic equations have a unique solution, rational in the row coordinates and continuous throughout the domain. At a realization its entries are strictly ordered. This persists on an open neighborhood. Neutral rows then satisfy their equations automatically, so Theorem 1 applies. If there are no interior blocks the argument uses the empty system.

The union of all regular realizations is dense. For an irregular path choose one mixing row per interior block and solve the same system. A second mixing row in one block must match its level. After clearing the nonvanishing denominator this is a nonzero polynomial condition. Indeed at a realization the chosen system is independent of that extra row, and shifting a little of its mass between two different successor levels breaks its equation. The finitely many irregular paths are therefore confined to a finite union of proper polynomial zero sets.

For a fixed positional pair its vector of hit probabilities is also rational and continuous throughout the domain. Delete all vertices lacking a support path to the target and give them value zero. On the remaining nonsinks each state has a positive-probability path to the target. The transient system is invertible as above. Optimality of the pair is closed in the domain, since it is given by the finitely many weak saddle inequalities in every starting position against positional deviations. Positional best responses suffice by the one-player case of determinacy.

**Theorem 2.** Let $M$ be the number of distinct unordered equality partitions of all positions arising from regular paths. Then
\[
 \min\{\text{size of a covering list of pairs}\}
 =
 M
 =
 \max\{\text{size of a pairwise incompatible family of laws}\}.
\]
Incompatibility means there is no pair optimal for both laws. A list and witnesses can be enumerated without duplicates with delay $O(3^k\operatorname{poly}(n+|E|))$.

*Proof.* Corollary 1 identifies the set of optimal pairs on a whole partition. For distinct regular partitions these sets are disjoint. Otherwise take a common pair. Two positions tied in just one partition would have equal hitting probabilities for that pair on an open set. Clearing its denominators makes that equality a polynomial identity, contradicting inequality on the other partition. Choosing one law per regular partition gives the packing. Conversely one pair per regular partition covers a dense set and hence the full domain by closedness and finiteness. Every covering list needs distinct entries for incompatible laws.

For enumeration keep only edges meeting the regularity rule. Prescribe bits of the equality relation on unordered pairs of positions, in fixed order. For a prescribed equality delete every edge whose $W$ contains exactly one of the two. For a prescribed inequality delete every edge whose $W$ contains both. Since the $W$ sets partition the vertices, a completed path survives exactly when it obeys all prescriptions. A reachability test on the subset graph decides whether to retain a branch. Depth-first search branches on at most $\binom n2$ bits and only descends into viable prefixes. Between leaves it does at most polynomially many graph tests, also before the first and after the last leaf. Each leaf gives a partition once. Use any surviving path to output the pair from Theorem 1 and its rational witness. The total need not be single exponential, since the output can be factorial. In particular, testing for one universal pair, with two incompatible witnesses on failure, costs single-exponential time.

## 5. Exact price of probability floors

Fix the $k$ row degrees $m_i\ge2$ and a positive floor $\lambda_{ie}$ for each outgoing edge, with $\sum_e\lambda_{ie}\le1$. Write
\[
 \rho_i=\sum_e\lambda_{ie}-\min_e\lambda_{ie},\qquad q_i=1-\rho_i.
\]
The support destinations and game graph can vary. For each game and each weak order attainable before imposing floors, maximize the **smallest gap** between consecutive distinct levels, including the gaps at the sinks, over realizations respecting the floors. Score an impossible order zero. For a given path this is a linear program. Use weakly increasing levels, require each gap at least the nonnegative objective variable, and put each row's level between the two means obtained by assigning the residual probability to a lowest or a highest successor. Both means are affine in the levels. A positive optimum gives a strict realization by interpolation and Theorem 1. Infeasibility of this weak program also means score zero.

**Theorem 3.** The worst score over all such games and attainable orders equals
\[
 D=\max\left(0,\;
 \min_{\substack{P,Q\subseteq I\\P\cap Q=\varnothing}}
 \frac{\displaystyle\prod_{i\in P} q_i+\displaystyle\prod_{i\in Q}q_i-1}
 {k+1-|P|-|Q|}\right).
\]
The worst case is attained by acyclic games. All orders survive in every game exactly when $D>0$. This condition is also necessary and sufficient for the floors to preserve the minimum covering list length in every game.

*Lower bound.* Suppose $D>0$. From the empty choice $D\le1/(k+1)$. Fix a path with $b+1$ blocks, $b\le k+1$. Write $d_j=x_j-x_{j-1}$ for gaps in this proof, with $1\le j\le b$. The compact simplex $d_j\ge D$, $\sum_jd_j=1$ is nonempty. For a mixing row $i$ at level $s$ with successor extrema $l<s<h$, write $L_i,H_i$ for its minimum and maximum allowed means. By leaving as much mass as possible on one lowest or highest successor we obtain
\[
 L_i\le x_l+\rho_i(1-x_l),\qquad H_i\ge q_i x_h.
\]
Thus the lower inequality $x_s\ge L_i$ is ensured by
\[
 d_s\ge\rho_i(1-x_{s-1}),
\]
since $x_l\le x_{s-1}$. The upper inequality $x_s\le H_i$ is ensured by $d_{s+1}\ge \rho_i x_{s+1}$ since $x_h\ge x_{s+1}$. Requiring both sufficient inequalities for every row at once would be wasteful.

Here is a useful interpolation lemma. On a convex set suppose each row has two affine constraints $L_i\le x_s\le H_i$ with $L_i\le H_i$ throughout. If every selection of one inequality per row can be met, then all the constraints can be met at once.

To prove it, induct on the number of rows required to satisfy both sides, keeping one arbitrary prescription at each remaining row. At the next row take two feasible points for the previous stage, differing in the prescription at that row. One meets the lower bound and the other meets the upper bound. If neither meets both, the affine function $x_s-L_i$ takes a positive and a negative value on this segment. Where it vanishes, the upper bound follows from $L_i\le H_i$. All previously imposed constraints survive the interpolation. This proves the induction.

Apply the lemma on the gap simplex. For each mixing row select one side, requesting gap $s$ for the lower bound, or gap $s+1$ for the upper. It is now enough to satisfy the corresponding one-sided sufficient inequalities. The interval condition holds because the row has nonnegative residual probability and the levels are increasing.

At gap $j$ take the largest $\rho$ among left requests, denoted $u_j$, and the largest among right requests, denoted $w_j$, using zero on empty sets. Form the two sequences
\[
 a_j=u_j\prod_{r<j}(1-u_r),\qquad
 c_j=w_j\prod_{r>j}(1-w_r).
\]
We claim that $\sum_j\max(D,a_j,c_j)\le1$. For each gap choose one maximizing term. For each winning $a_j$ select a witnessing row of weight $u_j$ and put it in $P$. For each winning $c_j$ do the same in $Q$. These sets are disjoint, and no row occurs twice. Removing nonwinning factors from each product only increases it. The resulting sums telescope in their respective directions. Therefore the total is at most
\[
 \left(1-\prod_{i\in P}q_i\right)+
 \left(1-\prod_{i\in Q}q_i\right)+(b-|P|-|Q|)D\le1,
\]
by the definition of $D$.

Now give gap $j$ at least $\max(D,a_j,c_j)$ and distribute any slack. Since $\sum_{r<j}d_r\ge\sum_{r<j}a_r=1-\prod_{r<j}(1-u_r)$,
\[
 d_j\ge a_j\ge u_j(1-x_{j-1}).
\]
In reverse order $d_j\ge c_j\ge w_j x_j$. Thus every request is met. The interpolation lemma now supplies one assignment meeting both actual mean inequalities at every mixing row. Neutral rows impose no constraint, proving the lower bound.

*Sharpness.* Choose disjoint $P,Q$ attaining the inner minimum. Form two chains using their rows in arbitrary fixed orders. The lower chain starts at value zero. Each new vertex sends one edge of minimum floor to its predecessor and all other edges to positions of value one. The upper chain starts at one and sends its other edges to positions of value zero. Fresh deterministic copies leading to the sinks avoid parallel edges. Let $u,v$ be the respective final values, using the starting values for empty chains. With floors, induction gives
\[
 u\ge1-\prod_{i\in P}q_i,\qquad v\le\prod_{i\in Q}q_i.
\]
Every remaining row has both sink values as successors, using copies as necessary. Before imposing floors take $u<v$, with all remaining rows strictly ordered between them. This is possible because the predecessor probabilities can be arbitrarily close to one and the remaining mixtures arbitrary in $(0,1)$. The order has $k+1-|P|-|Q|$ gaps from $u$ to $v$. Their sum can be at most the numerator in the formula, proving sharpness, including failure at equality.

If $D>0$, representatives of all regular partitions survive and their sets of optimal pairs are unchanged. The old minimum list still covers the restricted laws, so the minimum length is preserved. If $D=0$, both minimizing chains are nonempty since all $q_i$ are positive. Add a single Max comparison of their ends. Without floors either strict ordering can be achieved, so two choices are necessary. With floors $u\ge v$ throughout and one choice suffices. All other decision vertices have a single edge. This also shows a strict comparison can be lost at the threshold.

**Binary specialization.** With two equal floors $\eta$, all $q_i=q=1-\eta$. At a given total $s=|P|+|Q|$, balancing the sizes minimizes $q^{|P|}+q^{|Q|}$ by convexity. This sum decreases with $s$. Thus positivity is equivalent to the strict inequality in §1. In particular the critical floor for even $k\ge2$ is $1-2^{-2/k}$, excluded. For $k=1$ even the fair coin preserves every unrestricted order. At $k=3$ the critical floor is $(3-\sqrt5)/2$, from $q+q^2=1$.

## 6. Computational consequences

**Universal comparison.** Given $x,y$, is $v(x)\le v(y)$ for every law? This is a two-player version of a [never-worse comparison in MDPs](https://arxiv.org/pdf/1710.07903#page=1), where coNP-completeness was already known. On the subset graph, a violating path has a step where $y$ belongs to $W$ and $x$ belongs to the higher set $H(B)$. Ordinary forward and backward reachability therefore give a $3^k\operatorname{poly}(n+|E|)$ test. The path certificate gives coNP membership. For rational floors a violating path also has a polynomial-size rational realization by the linear program in §5 and standard rational vertex bounds.

The comparison is coNP-hard even with acyclic nonsinks and binary branches. For a 3-CNF formula on $m$ variables with nonempty clauses use $2m$ independent binary rows going to the sinks, one per literal. Use deterministic min and max trees to implement the two values
\[
 X=\min_{\text{clauses }C}\max_{\ell\in C}p_\ell,\qquad
 Y=\max_i\min\{p_i,p_{\neg i}\}.
\]
A satisfying assignment gives $X>Y$ by placing true literals at $3/4$ and false literals at $1/4$. Conversely, for $X>Y$ at least one literal per clause has $p_\ell>Y$ and no complementary pair does. Set these literals true and complete the assignment arbitrarily. This also works with any fixed common rational floor below $1/2$, using two distinct allowed probabilities. In particular a $2^{o(k)}\operatorname{poly}(n+|E|)$ test would contradict the [exponential time hypothesis for 3-SAT](https://www.sciencedirect.com/science/article/pii/S0022000000917276). This concerns quantification over laws. The deterministic polynomial scalar result in §1 is entirely consistent with this reduction.

**Counting.** Counting the weak orders uses ordinary path counting. Output bit length is polynomial since the number of ordered partitions of $k+2$ terminals is at most $(k+2)^{k+2}$ by rank encoding. Counting just the orders strictly separating all terminals is $\#\mathrm P$-complete under polynomial-time Turing reductions, even on acyclic binary games. Membership follows by guessing a permutation with a unique encoding and testing singleton edges. For hardness reduce from [counting linear extensions](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/BrightwellGraham/brightwelllinext.pdf#page=1). Give each poset element a binary chance vertex leading either to zero or to the minimum over its upper covers, using one for the minimum of an empty set. Realize each minimum by a Min tree. Full support gives strictly positive values below one, increasing along the poset. Conversely any strictly increasing interior assignment along a linear extension is realized by giving the nonzero branch probability equal to that element's value divided by the minimum above it. The denominator is larger, so the choice is valid. This bijects extensions with strict terminal orders.

## 7. Scope

The scalar answer uses earlier results. The support analysis requires independent rows, a reachability objective and optimality from every start. Coupled parameterizations can change the geometry substantially, as in [weighted parametric never-worse comparisons](https://arxiv.org/pdf/2305.05739#page=1). The minimum list theorem concerns a selector with access to the law. It neither learns that law from data nor asserts that any one policy pair works throughout the family. The floor theorem is a worst-case guarantee over supports, with a separate linear program for a particular order. The mathematical proposals await human review and priority is unestablished.
