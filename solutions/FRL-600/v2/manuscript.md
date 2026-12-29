# A nearly exponential lower bound for randomized policy iteration and Random-Edge

## 1. Statement

Let $T$ count actual changes of a stationary policy in a rational discounted Markov decision process with $N$ states and two actions per state. At each policy, use exact evaluation. If there are $b>0$ strictly improving switches, choose $1\le k\le b$, then choose a uniform $k$-subset of these switches and perform them simultaneously. The choice of $k$ may use the instance, the history, the current policy and fresh randomness. Uniformity is conditional on this information and the chosen size. Stop at $b=0$.

**Proposed theorem.** There is an absolute $C$ such that for every sufficiently large $N$ there is one such process and one initial policy for which, for every rule just described,
\[
 D_N=\frac{N}{(\log N)^C},\qquad
                     \Pr\{T\ge\exp(D_N)\}\ge 1-\exp(-D_N).          \tag{1}
\]
This statement concerns each rule's own law. The rewards can lie in $[0,1]$, all comparisons at all policies can be strict, and the total encoding length is polynomial in $N$. Transition support can grow with $N$. The discount tends to one. In particular (1) includes uniform single switches, uniform nonempty subsets and switching all improvements. On rational simple polytopes of dimension $N$ with $2N$ facets and the face lattice of a cube, (1) also holds for the pivot count of Random-Edge from a specified vertex, with a generic linear objective.

The logarithm of the worst expected count would therefore lie between $N/(\log N)^C$ up to a constant and $N\log 2$. The proof below does not yield an exponent $cN$ for a fixed $c>0$. In particular it does not establish a matching exponential base.

The starting point is the two-register idea in the [earlier submission](https://github.com/synth-laboratories/rl/blob/f256a42fb9a6ce8863897cd3c9f30d2014ecd3f2/solutions/FRL-600/v1/manuscript.md). Each register holds one word while the other is being written. A weakly improving trajectory can have a vast number of switches with very small gains. The main difficulty in making such a trajectory long is that any single comparison may wait a long time before being switched. An extremely unlikely bad write matters if there are exponentially many writes. We use four devices.

* A short chain of random-walk states implements a comparison robust to missed switches. Its effective choice is discrete. All strict comparisons are justified at each policy separately.
* Redundant sums protect a word during reading, including when the gates doing the reading can fail to switch. At each reduction of the word length, the two halves are themselves encoded in exactly the same way. This allows an exact weighted sum without a last unprotected bottleneck.
* A change in one information bit requires a column of the encoder. A differentially represented command can use an approximate lookup. Signs, an orthogonal transform and a bound on the coordinatewise maxima **over a whole interval** limit the number of coordinates with unreliable differences.
* Timed lists first prepare and then transfer a word. The last step closes a feedback equation at the new integer. At no point do we accumulate tiny numerical errors over exponentially many changes.

This is a proposed strengthening. The accompanying Lean file checks several finite arguments, including the conversion of local switches to represented improvements, adaptive timing, repair and the lookup estimate. The construction of the family and the proof that all its parts work together are paper arguments. Human review and priority remain pending. The analogy with error correction guides the design of the rows. The proof allows the selected policy to choose a wrong alternative at every gate.

### Parameters

Let $a$ be a large integer and $d=2^a$ the number of information bits. In the construction there are at most $d$ times a fixed polynomial in $a$ states. Call such a bound **near-linear** in $d$. The parameters for the time estimates are
\[
      f=\lfloor d/a^B\rfloor,\qquad t=a^{B+2},\qquad
                              \tau=t a^{C_0}.
\]
We can take the absolute positive integers $C_0,B$ as large as required. Depths of read circuits in basic intervals are bounded by fixed polynomials in $a$ independent of both constants. We first take $C_0$ to dominate these depths and later take $B$ large. The interval length $t$ makes the cost in probability of more than $f$ missed switches more than sufficient for a union bound over the entire count. When bounding the logarithm of a time or size by $O(a)$, we can require $a$ sufficiently large depending on the fixed constants. The implicit polynomial exponents in bounds on the numbers of errors will be independent of $B$.

## 2. Comparisons that can wait for many marks

In a finite affine program a row is $r_i+\sum_j p_{ij}v_j$ with rational $p_{ij}\ge0$ and $\sum_j p_{ij}\le1$. A wire has one fixed row. A decision has two rows, with one evaluated as specified by the current policy. Write a maximum to specify those rows. This notation does not assume the better one is selected. Initially the directed graph using edges of unit-sum rows has no cycles. The result then has a unique selected evaluation $v=(I-P)^{-1}r$, with nonnegative inverse by a geometric series. Indeed in a bounded number of steps some mass is lost uniformly on every path still alive. A simultaneous update to any weakly improving alternatives has nonnegative value change, equal to the new nonnegative inverse times the vector of row gains.

Use a small rational perturbation of the constant terms so that all comparisons at all policies are strict, preserving all originally strict signs. To see this directly, every selected system $I-P$ has a nonnegative inverse by transience, with entries of polynomial bit length by determinants. Every base advantage is a rational of polynomial bit length. For each tie the unused action's constant has coefficient one. Here is a grid argument. Take a common positive mesh so small that changing every constant by at most $2^{3Q+4}$ mesh lengths preserves every strict sign, where $Q$ is the number of states before expansion. Such a mesh of polynomial bit length exists by the inverse and gap bounds. Choose each constant shift independently uniformly on that many consecutive positive mesh points. Conditional on the other shifts a given tie has probability at most $2^{-3Q-4}$ of remaining. There are at most $Q2^Q$ comparisons. Fix a successful choice. The least new absolute difference also has polynomial bit length. We refer to the original unperturbed values when proving inequalities in the register. An update according to a perturbed sign permits either direction at an original tie.

Choose some binary decisions to protect. At each such decision replace the maximum of two affine rows, called left and right, by the following finite chain. The endpoints $0,l+1$ are fixed copies of the respective rows with the old decision references replaced by their new representatives. Use an even width $2\le l\le d$, and take $h=l/2$ and $D=2l+1$. The representative is position $h$. At each $i=1,\ldots,l$ the two actions step to $i-1$ or $i+1$ with probabilities having left-to-right odds
\[
        A^{D+1}\quad\hbox{or}\quad A^{-D+1}
\]
respectively. Thus an action called left has left probability $A^{D+1}/(1+A^{D+1})$, and similarly for right with the second odds. There are no immediate rewards in the interior. Choose the same integer $A=2^b$ throughout, with polynomial $b$ specified by the bounds below. References to the endpoints elsewhere in the original program are unnecessary. The endpoints can depend on this chain or on other chains via the old rows.

For a fixed policy let $E_0=0$ and $E_i$ be the sum of the first $i$ selected exponents. With values $L,R$ at the endpoints, the internal equations have the unique solution
\[
       V_i=L+(R-L)
         \frac{\sum_{j=0}^{i-1} A^{E_j}}{\sum_{j=0}^l A^{E_j}}.     \tag{2}
\]
Indeed successive differences are in the indicated odds ratio. This argument holds for **the actual endpoint values under the policy**, even with feedback. All differences have the sign of $R-L$. Every interior state thus prefers the same endpoint, since the two actions differ only in the probability of stepping right.

The $E_j$ are pairwise distinct integers since every nonempty difference is congruent to the length of the intervening segment modulo $D$, with length between one and $l$. Declare the represented decision right if the maximizing index is less than $h$, left otherwise. Its coefficient in (2) at $h$ is at least $1-l/A$. Changing a choice toward right reduces a suffix of the exponents by $2D$, so the maximizing index cannot move rightward. The mirror statement holds for changes toward left. If all but at most $l/8$ positions point right then $E_j<0$ for all $j\ge h$, by summing at most $l/8$ positive steps. If all but $l/8$ point left the reverse calculation on suffixes gives $E_l>E_j$ for $j<h$. Thus in both cases the represented decision is the intended one.

**Simultaneous validity at every policy.** Eliminate the chains by (2). The remaining equations at the old decisions use convex combinations of the two perturbed rows at protected positions, with wrong-endpoint weight at most $d/A$. All other rows are unchanged. This reduced system is transient. Any consecutive path of unit edges in its unit rows is still a path allowed by the old unit rows. In particular every sufficiently long path crosses a positive loss of mass. More quantitatively, let $Q$ bound the number of old states, $L_0$ the maximum number of successive unit edges and $\beta>0$ the least positive row deficiency, using both actions. One may bound the inverse at every deterministic perturbed policy in row-sum norm by $B_*=(L_0+1)/\beta$, or use the uniform determinant bound instead. If $R_0$ bounds the absolute constants by at least one and $M_0$ is the least positive absolute advantage after perturbation, choose $A$ so that
\[
           2B_* d/A\le1/2,\qquad
           8B_*(1+B_*) R_0 d/A < M_0/2 .
\]
The resolvent identity, or a geometric series in the change of the coefficient matrix of norm at most $2d/A$, gives reduced inverse norm at most $2B_*$. The value error from the represented deterministic policy is at most $4B_*(1+B_*)R_0 d/A$. Thus every perturbed advantage has its represented sign, also for the endpoint difference of each chain. All parameters require only polynomial bit length. This proves the claim uniformly, without inductively adding an approximation error per update.

The enlarged system is also transient under every policy. Each finite chain reaches an endpoint almost surely, and elimination at returns to the old part gives the transient reduced chain. To justify a common discount for systems with such unit cycles, give each state an auxiliary reward one. No nonempty subset of states permits a choice of unit rows supported entirely in that subset, since it would give a nontransient stationary policy. Successively remove states all of whose actions have a positive probability of death or departure to a previously removed state. This exhausts the graph. In blocks of its size even a history-dependent policy then has a uniformly positive probability of absorption by following decreasing removal indices. Optimal expected total auxiliary rewards $z_i$ are finite and satisfy $z_i=1+\max_a\sum_j p_{ia,j}z_j$ by finite truncation and monotone convergence. Choosing a maximizing row at each state gives a linear system, hence $z_i$ have polynomial bit length by determinants. With $\gamma=1-1/(2\max_i z_i)$ scale values and constants at $i$ by $1/z_i$ and use transition probabilities $p_{ia,j}z_j/(\gamma z_i)$, sending any slack to a zero sink. This gives the scaled equations exactly and preserves every preference. Fixed wires, padding and the sink receive a second strictly worse action. A common affine reward change gives rewards in $[0,1]$.

**Effect on updates.** The represented policy can change a protected decision only toward a strict perturbed improvement. If an original preference stays strict throughout a basic interval in the same direction, the decision takes that direction by its end provided all but $l/8$ interior states receive at least one mark. When two sides both attain the required upper bound, either selection gives it. These are the only properties of protected decisions used below. Original values are nondecreasing under represented updates by weak policy improvement. In particular a group of micro-switches can make no represented change, but can never reverse a required improvement at the same update.

## 3. Timing with arbitrary subset size

At each trial choose $s\in[1/N,1]$ predictably, allowing fresh randomization before the marks, and suppose the conditional probabilities that any specified subset of $q$ states is entirely marked or entirely missed are at most $s^q$ and $(1-s)^q$ respectively. Switch the marked improvements of the expanded process at the old policy. For a uniform size-$k$ subset of the $b$ improvements take $s=k/b$ and use fresh independent marks of bias $s$ on the remaining states for analysis, and apply sampling without replacement on the improvements. For $u$ specified improvable states the probability that all are chosen is at most $(k/b)^u$ by the falling factorials, and that none is chosen is at most $(1-k/b)^u$ by the same argument. For our process every mark on a strict improvement causes that change. After termination continue dummy trials. This covers the rules in §1, including arbitrary predictable randomization of cardinality. Time is accumulated $\sum s$, with an interval ending at the first trial reaching the requested length. Overshoot is less than one unit.

We state the good event precisely. Require the following at every starting trial in the time horizon specified below.

* In a basic interval $t$ at most $f$ individual states receive no mark. Thus the number of decisions of width at least $L$ missing the guarantee of §2 is at most $8f/L$. This includes unprotected decisions, which count as width one. A gate whose correct choice is available from the start and remains strictly preferred while its selected output misses the required bound attains that bound unless it is one of the exceptions.
* On the disjoint length-$j$ lists of each family below, at most $f$ fail an ordered passage in $8j$ time, and at most $f$ lists admit ordered marks on a subsequence of at least $j/2$ of their positions within $j/64$ time.

For completeness, at each trial watch one required position on each of $q$ specified disjoint paths. After a path finishes, keep watching one of its positions for this calculation only. By expanding over subsets of the requested positions the conditional generating functions for their mark count $Z$ satisfy
\[
       \mathbb E 2^{-Z}\le (1-s/2)^q,\qquad
       \mathbb E 16^Z\le(1+15s)^q .
\]
Use the two products of $ (1+\mathbf1_{\rm missed})/2$ and $1+15\mathbf1_{\rm marked}$. For a duration $u$ ending on its crossing trial, the sum $W$ thus has $\mathbb E 2^{-W}\le\exp(-qu/2)$ and $\mathbb E16^W\le\exp(15q(u+1))$ by the product supermartingales. In detail the two processes after multiplying by $\exp(q\sum s/2)$ and $\exp(-15q\sum s)$ respectively have initial value one and conditional expectation at most their previous values. Sum this inequality up to the bounded crossing time and use $u\le\sum s<u+1$. Stopping is bounded by $\lceil Nu\rceil+1$. For paths of length at most $u/8$ the simultaneous failure probability is at most $2^{qu/8}\exp(-qu/2)$. For fast passages put $u=j/64$ and sum over at most $2^{qj}$ possible subsequences. The probability that all $q$ lists have one such passage is at most
\[
             2^{qj}16^{-qj/2}\exp(15q(j/64+1))\le2^{-qj/2}.
\]
Use $q=\lfloor f\rfloor+1$ in each union bound. There are at most $N^q$ choices of $q$ positions or lists for each test. Take all starting trials up to
\[
                      2^{d+1} N(10\cdot 2^{72}\tau+10)
\]
including the trials of an initialization if needed. Continue dummy trials long enough to end all such tests. The log of this horizon is $O(d)$ since $N$ in the construction including the eventual padding is at most $d$ times a polynomial in $a$. Also $q\log N=O(qa)$ and every tested length is at least $t$. As $q t\ge d a^2$, these tests hold simultaneously with probability at least $1-\exp(-\Omega(d))$. Overshoots of one time unit per basic interval are included below. The choices of intervals in the proof may depend on what happened before them.

### A network for combining list endpoints

At width $n$, in descending order $d,d/2,\ldots,2$, form $n/2$ outputs as follows. Choose $q$ even, the least even integer at least $512\log(2d)$, reusing the letter for a different parameter. Index the inputs by the binary group of size $n$. For each output take the slots given by $q$ common translations of its index, possibly with repetitions. Use the largest average of $q/2$ slots. Compute this with binary maxima, one for each attainable positive cardinality $k$ after seeing each successive slot. Either skip that slot or take it, combining the preceding average of $k-1$ slots with weight $(k-1)/k$ and the new slot with weight $1/k$. Use wires for forced choices, including taking the slot alone when appropriate. Every selected result is the average of an actual subset of the slots. Each binary comparison at this width is given width $2d/n$ in §2. The number of states over the network is $O(d q^2 a)$.

Choose the translations so their full $n$-by-$n$ matrix of uniform slot averages $P$ has Euclidean norm at most $1/8$ on vectors of sum zero. Indeed the characters are an orthogonal eigenbasis, and with independent uniform translations each nonconstant eigenvalue is a mean of independent fair signs. The inequality $\cosh u\le\exp(u^2/2)$ gives a tail of at most $2\exp(-q/128)$ for each such eigenvalue. A union bound suffices. The matrix is doubly stochastic. Keep the first $n/2$ outputs at each step. There is one final output.

1. In **every** policy, the output is a convex combination of the inputs with coefficient vector of norm at most $4/\sqrt d$. Transport mass backwards from the single output. For a probability row $\pi$ on the retained outputs, pad by zeros. The new row satisfies $0\le\pi'\le2\pi P$ entrywise. Hence $\|\pi'\|_2\le2/\sqrt n+\|\pi\|_2/4\le4/\sqrt n$ if $\|\pi\|_2\le4/\sqrt{n/2}$. In particular any $2f$ inputs have total coefficient at most $4\sqrt{2f/d}<10^{-4}=:\zeta$ for large $a$.
2. Suppose every input stays at or below a common target, all but $f$ inputs start at the target, and **every** input that attains it at any time keeps that equality throughout the propagation. This last condition also covers an initially missing input that later attains the target. Then the output attains the target within $a q$ basic intervals. In fact for a set $S$ of at most $n/8$ misses, at most $|S|/9$ of the full outputs have at least half of their slots missed, since
\[
       \|P{\bf1}_S-(|S|/n){\bf1}\|_2^2\le |S|/64.
\]
All other retained outputs can attain the target after $q$ layers, one interval per layer, by induction on slots and cardinalities. Failure of a required comparison affects only its own output network. Thus the fraction missing at the new width is at most $2/(8\cdot9)+8q f/d<1/8$. An equality in a selected average needs equality along all its positive predecessors. It persists if these input hits persist and all upper bounds still hold. The comparison dynamics in §2 justify the induction even when an equal choice changes, since its new witness also consists entirely of attaining inputs.
3. A positive coefficient is at least $(2/q)^a\gg2^{-d}$. Follow one contributing path.

The same network recovers one bit from $d$ replicas in the following sense. Let $X$ be a reference value. A bit of amplitude $v>0$ is a pair of entries indexed by zero and one, each at most $X+v$. Call the pair valid if its false entry is at most $X$, and known if in addition the true entry is $X+v$. For the two sides separately, after each averaging stage subtract $(1-2/q)v$ and use new amplitude $2v/q$. An entry can exceed $X$ only if at least half the slots could exceed $X$. The same contraction without any timing errors then gives validity in every selection from all but $d/8$ valid replicas. If all but $d/8$ replicas are persistently known, the timing calculation yields a known bit. This network is used on each of the $a$ pointer bits.

## 4. A word that can be read despite concentrated faults

### Integer encoding

Use one real-linear code $C_n$ for each input length $n=d,d/2,\ldots,1$. Its entries are nonnegative integers. Both **halves of the input** are themselves stored with the code $C_{n/2}$. The additional information is an array of sums with progressively more repetition. We describe the construction and the repair procedure, including the redundancy needed for the intermediate sums.

Let $R$ be the least power of two at least $a^6$. At $n<64R$ use the identity code. For $n\ge64R$ put the two child codes side by side to form $y_0$, padding internally with zeroes to the next power of two $m_0$. The padding need not be a transmitted coordinate. Set
\[
                   m_1=m_0/R,\qquad m_{i+1}=m_i/2\quad(i\ge1)
\]
stopping at $m_b=32$. Write $K_i=m_i/m_{i+1}$. From a vector $y_i$ of length $m_i$ form $y_{i+1}$ of length $m_{i+1}$ by 32 partitions of $[m_i]$ into groups of size $32K_i$. Each new coordinate is the sum on one group. There are 32 checks on each old coordinate, counted with distinct labels even for repeated groups. Store $y_0$ without padding and, for each $1\le i\le b$, store $\lambda_i=m_1/m_i$ copies of every coordinate of $y_i$. Put $\lambda_0=1$. These copies are separate positions of $C_n$, including when $C_n$ forms part of a larger codeword.

The code length is at most $2n$. Indeed if the child lengths are at most twice their input lengths then $m_0\le4n$. The redundancy added at this node is $b m_1\le4(a+2)n/R$. Across all levels of a binary tree on $n$ letters this adds at most $4a(a+2)n/R$ to $n$. The bound follows by induction. The product of the largest group sizes along a chain at one node has logarithm $O(a)$, and a path crosses at most $a$ nodes. Hence a common unsigned word length $h=O(a^2)$ suffices for all coordinates on all binary inputs, all generator entries and all partial sums. Take it large enough and write $J=2^h-1$. In particular the entries divided by $J$ are fractions in $[0,1]$.

### Lossless partitions and a repair pass

Use the following elementary form of the small-set expansion argument for error reduction, related to [Sipser and Spielman](https://cs-www.cs.yale.edu/homes/spielman/PAPERS/expandersIT.pdf#page=1) and [Spielman](https://www.cs.yale.edu/homes/spielman/PAPERS/linearTimeIT.pdf#page=1). The 32 partitions at length $M$ and ratio $K$ can be chosen such that every nonempty set of size $s\le\epsilon M/K^2$ meets more than $30s$ checks for an absolute $\epsilon>0$. For independent uniform partitions a union bound for failure at $s$ is
\[
 {M\choose s}{M/K\choose 30s}(30Ks/M)^{32s}
                       \le (C_1 K^2s/M)^s.                        \tag{3}
\]
Indeed if the chosen checks give $v_i$ groups in partition $i$ then the probability of containment there is at most $(32K v_i/M)^s$. Multiply and apply the arithmetic-geometric mean inequality. Summing (3) works for small enough $\epsilon$. If no integer qualifies the condition is empty. Use a common fixed choice of matrices for all appearances of the same code size.

To repair $y_i$, predict each coordinate in 32 ways from its group sum in $y_{i+1}$ minus the other group entries. Consider a set of $s$ affected coordinates of $y_i$ and $g$ affected group sums of $y_{i+1}$. A prediction is affected if its group sum or one of its **other** coordinates is affected. If both counts are at most $c M/K^2$ for a sufficiently small absolute $c$, then
\[
 \#\{\text{positions with at least 16 affected predictions}\}
                         \le (3/5)s+g/2 .                           \tag{4}
\]
Here is a proof with room in the first constant.

* Among the $s$ positions, at most $4s/12$ have at least twelve checks meeting another such position. There are at most $4s$ incidences in groups hit at least twice, by expansion.
* For $u$ positions off the affected set with at least twelve checks meeting it, expansion gives $30(s+u)<32s+20u$ when $u>0$. This gives $u<s/5$. If there are too many to apply expansion, take just a subset of size $\lceil s/5\rceil$ and get a contradiction. For $s=0$ there are none.
* A set of $v$ positions with four or more affected group sums satisfies $30v<28v+g$ for $v>0$ in range. Again take a subset first if needed. For $g=0$ there are none. For $g\ge1$ a putative violation can be witnessed with $\lfloor g/2\rfloor+1$ positions. This argument works even when the initial expansion threshold is small by taking $c\le\epsilon/8$.

The sum of the first two coefficients is $8/15<3/5$. Outside these sets fewer than 16 predictions can be affected. The last estimate uses expansion of the union with possible new errors or of a group of outputs. Expansion on just the initial affected positions would be insufficient. This argument works on either side of any bit, including when a whole integer is charged for a single faulty bit.

### The gates

A bit is represented as in §3. The two inputs to a binary operation can be given equal amplitude $v$ by attenuation towards $X$. Negation interchanges the entries. The two entries of AND on $A,B$ are
\[
       (A_1+B_1-v)/2,\qquad (X+\max(A_0,B_0))/2
\]
on sides one and zero respectively. For exclusive-or, on side $s$ use
$\max_{i=0,1}(A_i+B_{i\oplus s}-v)/2$. Use De Morgan for OR. The new amplitude is $v/2$. Valid inputs give valid outputs for **any** choices. Both sides always respect the absolute upper bound, even on invalid inputs. A circuit gives known outputs on known inputs after the necessary internal decisions are marked in successive layers. A hit of the upper bound is witnessed by selected hits, so it persists as the inputs witnessing it persist with the same relative upper bounds. A tie switching witnesses causes no problem. Constant pairs use $X$ and $X+v$.

A prediction uses ordinary addition and subtraction modulo $2^h$. For instance use the full adder on triples of bits and propagate the carry, complementing and adding one for subtraction. This has size and depth polynomial in $a$, even doing all $32K$ operands sequentially. On valid data the result is the intended in-range integer. From the 32 predictions at a bit and a side take the largest average of 16, then subtract $15v/16$ at common amplitude $v$. The new amplitude is $v/16$. One may use the slot rule in §3. If fewer than 16 false predictions can exceed $X$, the false output is bounded by $X$ in **every** selection. If at least 16 true inputs attain their maximum, the output can attain it after the indicated layers. Fixed downward shifts in these gates never exceed the decrease in amplitude. In particular they cannot cause unbounded losses when chains of arithmetic operations are used.

We will also repair already valid entries with some missing equalities. For a supplementary scalar input let two entries be at most $X+u z$ and $X+u(1-z)$ for a target fraction $z$. It is known when both attain their bounds. The array is required to satisfy the sum equations exactly at the level of the target fractions. To predict the fraction at position $i$ in a group $G$ of size $r'$ with sum coordinate $Y$, use
\[
 \frac{A_Y^++\sum_{j\in G\setminus\{i\}} A_j^--u(r'-1)}{r'},
 \qquad
 \frac{A_Y^-+\sum_{j\in G\setminus\{i\}} A_j^+}{r'} .
\]
They have the required bounds at amplitude $u/r'$ by the sum equation and attain them when all used inputs do. For an erasure pass take the maximum separately over the 32 predictions. One full prediction suffices. This is even stronger than required by (4). The same use of maxima of predictions on valid binary pairs works for an erasure pass on digital words. All equalities used in a scalar average require attainment on every positive input. The bounds apply to the target fractions even if no choice at some gate actually attains the target.

### The budget over all scales

Here is the repair guarantee in the form we will need. At size $n$ give ordinary decisions width $W=d/n$ (one means no expansion), and in the chain at this size use width $W\lambda_i$ for processing individual $y_i$ coordinates. In this calculation $y_0$ includes the **whole** two child words, which are treated as ordinary coordinates. We do not recursively repair their subwords yet.

Suppose at most $n/a^{C_2}$ transmitted positions are exceptional, for a large absolute $C_2$. On the others the digit inputs are valid, and known from the start of the timing calculation. On exceptional inputs both entries can hit their absolute upper bounds. We need persistence of these hits in the sense of §3 during the read. A repair of size $O(d\,\mathrm{poly}(a))$ with depth polynomial in $a$ has the following properties for some absolute $C_3$.

* All its digits are valid, regardless of marks or selections, from the **validity** assumption alone.
* By the end of the allotted intervals at most $a^{C_3} f/W$ transmitted positions lack known outputs. The bound is independent of the initial number within the quota.
* For the separate case of scalar erasures, assuming all inputs valid with the right target fractions and the same quota on unknowns, the same availability bound holds. In this case the output remains valid regardless of the quota.

We count errors twice. For safety count possible false signals using only the graph and validity guarantees, with no timing charges. For availability count all positions lacking known valid data, including all possible false signals, and add missed decisions. In both cases a count bound applies to whole symbols. The set used for safety is uniform over the read. For scalar erasures just the availability count is needed.

First combine the replicas at each position of $y_i$. If $\lambda_i>1$, use the shrinking network of §3 starting at width $\lambda_i$, giving each gate at network width $l$ comparison width $2W\lambda_i/l$. For each digit use the two shifted averages of §3, and for scalar entries the unshifted version, with the common target at all copies. At $\lambda_i=1$ pass the pair directly. A group with more than $\lambda_i/8$ exceptional copies is charged, costing at most $8n/(a^{C_2}\lambda_i)$ groups. Any other group gives valid binary outputs regardless of selections. If in addition at most $W\lambda_i/1000$ states in total miss marks during their required intervals, counted with multiplicity over the network's layers and digits, the group gives known outputs. Indeed at width $l$, more than $(2W\lambda_i/l)/8$ misses are required at one decision to lose the guarantee there. At most $4l/1000$ outputs at that stage can consequently be lost to such failures. The fractional recurrence in §3 has new loss at most $8/1000$ and still keeps the missing fraction below $1/8$. The same proof works for scalar attainment. With all groups in parallel the additional loss is at most $a^{C_4}f/(W\lambda_i)$ groups for an absolute $C_4$, by the basic interval bound and the polynomial number of layers.

Next process $y_b$ through $y_0$ in descending order. The last level has $m_b=32$, so the previous counts there are zero for large enough $a$ and then $B$. More generally their ratios to $m_i$ are bounded by
\[
                    8R/a^{C_2}+a^{C_4}R f/d,
\]
since $\lambda_i m_i\ge n/R$. Use a fresh network for each output symbol of a single pass. It may share its inputs with other outputs. It has polynomial size in $a$ before width expansion. At level $i<b$ do $p_0=8a$ passes of (4), always using the already repaired group sums in $y_{i+1}$. For one pass, one failed gate can spoil at most one output symbol beyond those counted in (4). Later effects are charged by (4) afresh. All additional charges over the passes at this level are at most $a^{C_5} f/(W\lambda_i)$ by the width bound and the polynomial depth. Use no such charge in the safety argument. If the entering count is $s_i$ and the repaired count at $i+1$ is $e_{i+1}$, the result satisfies
\[
 e_i\le (3/5)^{p_0}s_i+\tfrac54 e_{i+1}
                             +a^{C_5} f/(W\lambda_i).              \tag{5}
\]
This uses $\sum_{j\ge0}(3/5)^j/2=5/4$. The same upper bound with the first factor replaced by one works at every intermediate pass.

For clarity, take $C_4,C_5$ large enough to absorb all the fixed constants above. Since $s_i\le4d$, the first term after the passes is less than $1/8$. In the safety count $e_b=0$ and by descending induction (5) with zero charge gives $e_i=0$. In the availability count, integrality allows the bound
\[
          e_i\le \tfrac{10}{7}e_{i+1}
                         +\tfrac87 a^{C_5} f/(W\lambda_i).
\]
Indeed for $e_i\ge1$ the first term in (5) is at most $e_i/8$. Since $\lambda_{i+1}=2\lambda_i$ for $i\ge1$, the bound on $\lambda_i e_i$ is a geometric sum with ratio $5/7$, times $8a^{C_5} f/(7W)$. For $i=0$ there is just one extra factor $10/7$ since $\lambda_1=\lambda_0$. These calculations also justify applying (4) at every intermediate pass. Choose $C_2$ so that $8R/a^{C_2}=o(1/R^2)$ and $B$ so that all the fixed polynomial multiples here of $R f/d$ are $o(1/R^2)$. The intermediate estimate with first factor one and the descending bound on $e_{i+1}$ then put both counts strictly within $c m_i/K_i^2$, including in the induction verifying the estimates. No restriction on an individual bad subset stronger than its size was used.

Supply each of the $\lambda_i$ outgoing copies with the corrected answer for that position, and drop the padding. Summing $\lambda_i e_i$ over the $O(a)$ levels proves the availability bound with some $C_3$. For $n<64R$, the input quota itself is less than one and we return the inputs. All widths are at most $d$. The sums of the products of work and widths are as claimed since $W m_0\le4d$ and $W\lambda_i m_i=Wm_1$ for $i\ge1$. In the shrinking networks the same cancellation holds at every stage. Neither the number of successive passes nor any single pass requires more than polynomial depth in $a$. The statement includes very small attainable amplitudes. All amplitudes here are positive rationals of polynomial bit length. Products along paths have polynomially many factors with polynomial bit lengths, and unequal amplitudes can always be equalized by taking the smaller of the two and inserting a fixed convex combination with $X$.

## 5. Exact reading and the count

The word consists of $d$ information bits and a pointer $0\le k<d$. Start with zero bits and pointer zero. At each step flip the pointed-to bit. If it was zero return to pointer zero. If it was one advance the pointer. Stop at overflow. With
\[
             W_i=2^{i+1}-1,\qquad
             b=\sum_{i=0}^{d-1}W_i u_i+W_k-1,                       \tag{6}
\]
each step raises $b$ by precisely one. For a zero the change is $W_k+1-W_k=1$, and for a one it is $W_{k+1}-2W_k=1$. At visits to pointer zero the ordinary binary word takes successive integer values, since each intervening sequence clears trailing ones and sets the first zero. The first $2^d$ displays therefore exist without overflow. We do not need to count longer.

Store $C_d(u)$ in unsigned bits and each of the $a$ pointer bits in $d$ replicas. Each individual digit has two raw lists to be specified in §8. Their endpoints form a pair at amplitude $e=1/256$. We assume for the present read that all raw entries are at most $X+e$, and each hit at $X+e$ persists relative to $X$. Outside at most $d/a^{C_2}$ exceptional positions the pairs are valid and known. One integer, including all of its bits, counts as one position, and a pointer replica counts as one. The set covers the entire read.

Use the pointer network of §3. Apply §4 at length $d$ to the integer data. Its outputs, before folding, will be used for the commands. Also use three reductions of the data in parallel.

1. Take the half indicated by the top pointer bit, then the next, down to one position. On each digit use the OR of the two alternatives ANDed with their respective pointer entries. The result is the smaller child code, because the same encoder was used in both child positions. A false choice of half cannot supply a wrong high. At each new length $n$ repair again, now on valid data with some missing equalities, using the digital erasure calculation. This gives the actual pointed-to bit.
2. From the integer outputs produce scalar entries for the fraction equal to the integer divided by $J$. For each bit and side, clean the value $A$ of amplitude $v$ by $\max(X,A-v/2)$. It is at most $X$ for a false side and $X+v/2$ for a true side, with both bounds attained upon settling on a known input. Equalize amplitudes and combine the resulting pairs by normalized powers of two. This gives upper bounds on the plus fraction and its complement and attainment on fully known integers after settling. Repair as in §4. At length $n>1$ replace corresponding entries of the two child codes by their weighted averages with weights $1,2^{n/2}$, normalized to sum to one. Drop the extra checks at this length. Both signs use the same weights. At the next length the targets again satisfy every sum and replication equation on the plus side by linearity, and the minus fractions are their complements. Use scalar erasure repair and continue until length one.
3. Do the same using equal weights.

At every length use width $d/n$ for ordinary selections and cleaning, a separate network per output position, and the prescribed widths for repair. In reducing a pair of child words a missing input affects at most one output. Thus at the next length the number of unknowns entering repair is at most $a^{C_6}fn/d$ for an absolute $C_6$, with $n$ the **new** length. Indeed use the output bound of §4 at the previous length $2n$ and the polynomial number of layers with disjoint selections. Choose $B>C_6+C_2+2$. The repair quota at every length holds. The same reasoning applies to the first scalar cleaning and erasure repair at full length. The polynomial exponent $C_6$ is used afresh on each reduction because the bound at the end of a repair is independent of its input error count within the quota. This proves availability at the final length by integrality. Every upper bound is valid even before the corresponding decisions have settled. All equalities persist relative to $X$ because the selected paths witnessing the upper bounds keep their input equalities. In a cleaned bit, for example, an equality on a false side must use the fixed baseline and the true upper value requires a hit on the true side.

For the pointer itself write $k=\sum_{i<a}2^i k_i$. Compute the fraction
\[
 Q_k=\prod_{i<a} 2^{-2^i(1-k_i)}=2^{k-(d-1)}.
\]
Start at the constant fraction one. Given an entry $V\le X+v z$ for a target $0<z\le1$ and pointer entries $A$ at the same amplitude, take
\[
        \max_{c=0,1}(\lambda_c V+(1-\lambda_c)X+A_c-v)/2,\qquad
                   \lambda_1=1,\quad \lambda_0=2^{-2^i}.
\]
The wrong choice is at most $X$, and the correct one has the desired upper bound at amplitude $v/2$. Use width $d$ for this and other single-output pointer logic, so the good event ensures every required comparison in its allocated interval.

Put $M=2^d-1$. The scalar plus value after the second reduction, the minus value after the third, and the pointer value now have the target fractions and coefficients
\[
 \begin{array}{c|c}
 \sum_j 2^j u_j/(JM) & 2JM\\
 1-\sum_j u_j/(Jd)  & Jd\\
 Q_k                 & 2^d
 \end{array}
\]
respectively. The sum of the products is $b+A_0$ with $A_0=Jd+2$, by (6). Let $\Lambda$ be the sum of the three coefficients $\mu_i$. Equalize the three entries $V_i$ to amplitude $v>0$ and define
\[
 r=\Lambda/(\Lambda+v),\quad \eta=1-r=rv/\Lambda,\qquad
 H=\frac r\Lambda\left(\sum_i\mu_i V_i-v A_0\right).
\]
Then $\eta2^d\le e$, and in every selection during a read,
\[
                  H\le rX+\eta b,                                \tag{7}
\]
with equality after the calculation. Equality persists relative to $X$. The coefficients on values are nonnegative and sum to $r<1$. These equations will allow the feedback $X=H$ to give the integer $b$ exactly in the unperturbed represented evaluation.

## 6. An arbitrary address table with a small exceptional set

Here a bit can be given by the **difference** of two displayed values. A positive difference means one and a negative difference means zero. The individual entries need not be at prescribed heights. Only the sign will be used for the write.

We want column $k$ of an arbitrary fixed $d$-by-$d$ sign table $F$. The $a$ bits of $k$ can be taken clean, so that both sides of each are attained scalars, by full-width cleaning as in §5. We seek a correct answer on all but $f\,\mathrm{poly}(a)$ rows throughout a specified interval of polynomially many trials. It is important to get **one set of rows** for this assertion. A norm bound at each instant would not do this.

### A sign mask with a small evaluation circuit

There is a sign matrix $U$ such that
\[
                L_{ij}=F_{ij}U_{ij},\qquad
                \|L\|_{2\to2}\le 2a\sqrt{2d},                     \tag{8}
\]
and for each row $i$ the function $k\mapsto U_{ik}$ has a Boolean circuit of size polynomial in $a$. Here is a limited-independence proof.

Take $4a^2$ binary linear maps from $a$ bits to $p$ bits, with $2^p$ the least power of two at least $32a^2$. They can be chosen so that on each subset of at most $2a$ addresses one map is injective. Indeed one matrix of independent fair bits fails on a fixed such subset with probability at most $\binom{2a}{2}/2^p\le1/16$, and there are at most $(2a+1)d^{2a}$ subsets. Fix successful maps. For each row and each map choose a separate table of $2^p$ independent fair signs. Multiply the signs looked up on all maps at the given address. Within each row the resulting signs are independent fair signs on each such subset by conditioning on all tables except one injective there. The rows are independent. These maps, small tables and parity of sign bits have polynomial size in $a$ per output.

In $\mathbb E\operatorname{tr}((LL^\top)^a)$ a term is a closed walk of length $2a$ on a bipartite graph. Its expectation vanishes unless every edge occurs evenly, by the independence just proved. There are at most $a$ distinct edges in a surviving term, so at most $a+1$ distinct vertices by connectedness. There are at most $(2a)^{2a}$ patterns of vertex repetitions and at most $d^{a+1}$ labelings per pattern. Thus some choice has trace at most $(2a)^{2a}d^{a+1}$. The $2a$th root gives (8). No efficient search for that choice is asserted. The required matrix and circuits have polynomial description length.

### A maximal bound

For a real matrix $D$ and a vector path $\xi(t)$ on $s$ successive trials let
\[
       V_j=|\xi_j(1)|+
                   \sum_{t=2}^s|\xi_j(t)-\xi_j(t-1)|.
\]
Then
\[
 \sum_i\max_{t\le s}|(D\xi(t))_i|^2
       \le (1+\lceil\log_2 s\rceil)^2\,\|D\|_{2\to2}^2
                                             \sum_j V_j^2.         \tag{9}
\]
This is the dyadic argument for the Rademacher–Menshov inequality. Start at zero and pad the increments by zeros to the next power of two. A prefix is the union of at most one dyadic block at each scale, including the full interval. For each row use Cauchy–Schwarz at its own maximizing prefix, then sum the squared block contributions over all dyadic blocks at each scale. At a fixed scale the squared input norms of the block sums add to at most $\sum_j V_j^2$, since the blocks are disjoint. Apply the operator bound at that scale and sum over scales. This proves (9) even for nonorthogonal increments and an adaptively chosen path.

### Computing the column

Use the $d$-by-$d$ Walsh matrix $D_0$, with entries $(-1)^{i\cdot j}$ on binary strings. It satisfies $D_0^\top D_0=dI$ by pairing opposite signs. Take
\[
                  D=L D_0^\top/d .
\]
Each entry is a rational of absolute value at most one and $\|D\|_{2\to2}\le2\sqrt2\,a$. The product of $D$ with column $k$ of $D_0$ is column $k$ of $L$.

Generate the $d$ Walsh signs separately by balanced parity trees on the cleaned address using the exclusive-or gates of §4. Pad with constants to a power of two. The inputs can all be scaled to have the same two possible values $X,X+v_0$. Use a common output amplitude $v_1=v_0/2^{\lceil\log_2 a\rceil}$ and clean the two sides at the output as in §5. Order the sides so that on full attainment
\[
                P_j-Q_j=u(D_0)_{jk},\qquad u=v_1/2 .
\]
Give each tree its own unprotected decisions. At most $f\,\mathrm{poly}(a)$ trees miss any of the required layer marks. Each other tree attains both desired values $X$ and $X+u$ in their intended order and retains them relative to $X$. Even in a failed tree each of the two entries lies between $X-v_0$ and $X+v_0$ after the address is clean. This follows by telescoping the amplitude drops. In particular the ratio $v_0/u$ is $O(a)$, independent of earlier attenuation in the address circuit.

Consider an interval after these layers on which the same clean address persists and the reference root of this register is **constant**. All individual $P_j,Q_j$ are nondecreasing in actual trial order by weak policy improvement in the represented program. It follows that
\[
      \xi_j(t)=(P_j(t)-Q_j(t))/u-(D_0)_{jk}
\]
is identically zero outside the exceptional trees, and on each exceptional tree has $V_j=O(a)$ by the two monotone ranges. For any interval with $\log s=O(a)$, (9) yields a **single** exceptional set of at most $f\,\mathrm{poly}(a)$ rows outside which $|(D\xi(t))_i|<1/2$ throughout.

For each row use two fixed affine combinations $P,Q$. Give weight $|D_{ij}|/d$ to $P_j,Q_j$ in that order if $D_{ij}\ge0$, and in reverse order otherwise. Pad each row with the same weight on $X$ to total one. Thus
\[
               P-Q=(u/d)\big(L_{ik}+(D\xi)_i\big).                 \tag{10}
\]
The combination has a dense row but uses only two wires per output, with no decisions inside it. Set $\rho=u/(2d)$. Outside the exceptional set $P-Q$ has the correct masked sign and magnitude strictly greater than $\rho$ at every trial.

Use the pair
\[
    A=\max((P+X)/2,(Q+X)/2)+\rho/4,\qquad
    B'=\max((P+X)/2,(Q+X)/2+\rho/2).
\]
The additions can be implemented by using constants $X+\rho/2$ or $X+\rho$ in place of $X$. If $P-Q>\rho$, both maxima strictly choose the first alternative. If $P-Q<-\rho$, both strictly choose the second. After one layer on a good row with the marks, $A-B'$ is exactly $\rho/4$ or $-\rho/4$ respectively. No control on which operand advances more quickly inside the allowed sign range is needed.

It remains to remove the mask. For pairs with differences equal to $\pm v$, a swap realizes NOT. For two pairs $(A,B'),(C,D')$ let
\[
            ((A+C)/2,\ \max(A+D',B'+C)/2)
\]
be the AND pair. Its difference when the maximum is attained is half the smaller of the two input differences. The comparison is determined by those differences alone, even when the common levels change. On a tie both choices work. This and swaps implement Boolean operations, with amplitude equalization by mixing each member of the larger pair with $X$. Use the separate mask circuit for that row and multiply signs. The clean address inputs have exact signed differences already. Allocate successive basic intervals for all layers. Any missed unprotected decision charges at most its own output row. We have proved the claimed table access with near-linear state count. The construction does not require the rows which failed to be identified.

## 7. Command preparation

Let $G$ be the integer generator of $C_d$. Its number of rows is at most $2d$. For each bit of each entry use the method of §6, dividing the rows into at most two tables with $d$ rows and padding unused rows with arbitrary signs. On a display at pointer $k$, flipping bit $u_k$ changes $C_d(u)$ by
\[
                         (1-2u_k)G_{\cdot k}.
\]
There are $O(a^2)$ bit positions in a symbol. Compute the addition or subtraction on each symbol separately, modulo $2^h$, with the signed Boolean operations of §6. Use the repaired digital word **before reduction** from §5 and cleaned entries of each of its bits. No conversion of an inaccurate scalar into a full binary expansion is needed. The sign deciding between addition and subtraction is supplied by the exact pointed-to bit with full-width cleaning. Each symbol gets its own unprotected arithmetic circuit. The pointer transition is an increment or a reset on $a$ bits, with full-width comparisons and the same command shared by all replicas. Overflow is immaterial within the period used.

The output for each raw digit is a pair of commands $S_1,S_0$. The command for the desired side should strictly exceed the other one. The following is the precise guarantee. If a source register is held at a fixed displayed root for one write and has the raw guarantees of §5, start a fresh allotment of intervals there. Within $\tau$ time on the event of §3 all the desired strict inequalities hold and continue through the write, outside at most
\[
                              a^{C_7} f                              \tag{11}
\]
integer symbols. The pointer commands have no exceptions. The conclusion for a word at the beginning of a shorter prefix of the write holds up to the end of the prefix if the allotted time has elapsed. We do not assume or use these inequalities at other times.

To see the bound, perform the digital repair, pointer calculation, reading and cleaning, and Walsh calculation in this order on the held register. The held root makes the two monotone ranges in §6 applicable on the remaining interval, which is no longer than $10\cdot 2^{72}\tau+1$ time and has at most $N$ times that many trials up to one more trial. The exceptional set is the union of the unknown digital positions in §4, the output rows affected in §6 for all tables, and the symbols with misses in their own final logic. Each contributes only a fixed polynomial times $f$ errors. Use the difference gates on the whole remaining interval after the Walsh layer, allowing the requisite layers at its beginning for the two extrema in §6, the masks and arithmetic. Thus by the time commands are needed all other data yield the intended in-range codeword, and we only need the sign of each result. Taking the union of the exceptional sets is an analysis of an actual trajectory, not a step of the algorithm. In §9 we ensure the held-source property first, through the times when the next word is prepared, without using the command signs for that property.

### Bounds independent of correctness

We record coarse bounds for the cross-dependence of the two registers. Clamp the two roots to proposed values in $[0,2^d]$ differing by at most one. Let $x,y$ be the lesser and greater of them. Write $z_*$ and $u_*$ for the minimum and maximum respectively over the roots and **raw endpoints** in the two registers. Then all command entries belong to
\[
                           [z_*-e,u_*+e],
              \qquad H\le r(u_*+e).                                \tag{12}
\]
For the absolute upper bound, all inputs are at most $u_*+e$ and all gates consist of wires, convex averages, downward shifts and choices between them. Positive anchors are at most root plus $e$. In particular the positive constants of §6 are implemented using such anchors. For the lower bound on commands, on raw-derived paths an entry at amplitude $v$ is at least $z_*-e+v$ because each downward shift is at most the amplitude drop. This holds starting at $v=e$, including when a bit is invalid. It covers the shift in prediction thresholds and in pointer compression and the cleaning of bits. The difference operations after cleaning use only convex combinations, anchors and maxima, so inherit the bound $z_*-e$. The final lossy readout $H$ is never used in a command. For the scalar predictions of §4 the shift in the plus entry is exactly $u-u/r'$.

All depths used so far are polynomial in $a$ basic intervals. This includes the successive reductions of §5 and recomputing all commands while the source is held. Thus we may fix $C_0$ so that each such complete calculation and separately each network of §3 with a bounded number of extra comparisons fits within $\tau$ time, including all one-trial overshoots. This choice is independent of $B$. Choose $B$ large enough for all the quota conditions in §§3–5 and so that $(a^{C_7}+10) f\le d/a^{C_2}$. Indeed $C_7$ only uses the polynomial bounds on layer counts, the elementwise errors, the matrix norm, and $\log s=O(a)$, whose exponent does not involve $B$. We can enlarge $B$ by a fixed amount to absorb floors or small constants.

## 8. The two registers

The following affine choices complete the construction. The registers have identical rows, with roles interchanged. Write $X$ for the local root, $Y$ for the opposite one. In the description of a write $X$ is the receiver and $Y$ the held source. Use
\[
 B_0=rY-3/8,\quad B_1=rY-1/4,\quad p=rY-1/8,\quad P=rY-1/16,\qquad
                      j_l=2^{12l}\tau\quad(1\le l\le7).
\]
A list is a sequence $L_0=I$, $L_i=\max(L_{i-1},l_i)$ for $1\le i\le j$. Call the two choices forward and local. All list positions have width one. Use $d$ separate lists for each row in (13).
\[
\begin{array}{c|c|l|l}
 &j&I&l_i\\ \hline
 E& j_1&B_1&rX-7/32+i/(128j)\\
 U& j_2&p&rX-7/64+i/(128j)\\
 Q& j_3&p&rX-7/64+i/(128j)\\
 D& j_4&P&rX-3/64+i/(128j)\\
 Z& j_5&X&Q-1/32-(j-i)/(64j)\\
 K& j_6&H&B_0-\eta(j-i)/(4j).
\end{array}                                                        \tag{13}
\]
Denote the final output of the §3 combining network on the endpoints of family $F$ by $T_F$. Use
\[
        U=T_U,\qquad Q=T_Q,\qquad Z=\max(Q,T_Z),\qquad
                        X=\max(B_0,T_E,T_D,T_K) .                   \tag{14}
\]
The maxima in (14) have width $d$, using a binary tree for the last one. The feedback input $H$ is from this same register.

For each stored digit and side $s$ there is a raw list of length $j_7$ with endpoint fed to the read circuits of this register. Its two commands $S_s,S_{1-s}$ come from the **other** register. With $0<\lambda\le1/512$ chosen below set
\[
 \begin{split}
     I&=X+e,\\
     V_s&=(1-\lambda)U+\lambda(rS_s-4),\\
     Z_s&=(1-\lambda)Z+\lambda(rS_{1-s}-4),\\
     l_i&=(1-i/j_7)V_s+(i/j_7)Z_s .
 \end{split}                                                       \tag{15}
\]
In particular when $U=Z=p$ the difference between the two endpoints of the line of offers is $\lambda r(S_s-S_{1-s})$. This is why relative command differences suffice.

**Separation during the rise.** Choose $\lambda$ after fixing $r$, which depends only on the readout amplitudes. For every integer $Y=n$ from 1 to $2^d-2$ and each possible selected averaging pattern and list pattern in $D$, consider the single equation $X=T_D$. This equation is independent of $\lambda$ and of commands. Its right side is a convex combination of $P$ and local affine offers of slope $r<1$, so it has a unique rational solution of uniformly polynomial bit length. Indeed the network has polynomially many rational operations, only averaging and fixed choices, and the selected coefficients have common denominator dividing $(q/2)^a$ by §3. The constants in (13) and $n$ have polynomial bit length. Thus every **positive** gap $p-(X+e)$ in this finite family is at least $2^{-L}$ for some polynomially bounded integer $L$. Include $X=B_1$ as well. Fix a dyadic $\lambda$ with $7\lambda<2^{-L}$ and $\lambda\le1/512$. An exact equality $X+e=p$ is allowed. The upper bound on the command terms below ensures all local offers in (15) are strictly below $p$ whenever $U=Z=p$ during the rise. No counting or separation of the possible **command** values is required.

### Evaluation and uniform bounds

Before the expansion of §2 the unit-edge graph is acyclic. From a root, unit edges through $E,D$ end at a lossy row. Those through $K$ end at a lossy offer or the lossy scalar readout. Other edges enter acyclic computations from the raw endpoints and the roots. The raw offers always lose mass on their command term. In particular they cannot form a unit cycle through the other register, even if the commands are incorrect. The same applies with roots clamped. Use §2 to obtain the actual discounted process, reserving the term **evaluation** below for the unperturbed affine program at the represented policy. The dynamics there allow weak improvements, with the guarantees of §2 for strict comparisons.

At clamped roots as in (12), we have
\[
   x-1/4\le U,Q\le y,\qquad x-1/2\le Z\le y,\qquad
                     x-1\le z_*\le u_*\le y+e.                    \tag{16}
\]
The clock bounds follow directly using $\eta2^d\le e$. For the upper bound on raw endpoints, if a maximum $u_*>y+e$ were achieved, every command term $rS_s-4$ would be strictly smaller than $u_*$ by (12), whether the command is positive or negative. Every raw list input and local offer would thus be smaller. For the lower bound suppose $z_*<x-1$. Every command term is at least $z_*-4-2e$ by (12) and $\eta 2^d\le e$. Since $U,Z\ge x-1/2$, both $V_s,Z_s$ are then strictly above $z_*$. This contradicts a raw minimum. In particular every command term lies between $x-6$ and $y-3$.

To check a proposed upper bound for the receiver, clamp both roots, evaluate all remaining selected rows and compute copies of both root right sides. If the source copy equals the proposed display and the receiver copy is at most the proposed bound, the substituted vector is a supersolution. The actual evaluation is no larger by the nonnegative inverse. The source also has its old display as a lower bound by weak policy improvement. When both right sides agree with their proposed values the substitution is the exact evaluation. No sign guarantee about (10) is needed at **hypothetical** clamps.

## 9. Verifying a write

Take the first two displays $b=0,1$ of (6). Initialize each register with the matching stored word, each true rail fully forward, each false rail fully local, and all read and command circuits selecting attaining alternatives wherever required on these data. Set $Z,K$ lists forward and $E,U,Q,D$ local. Select the route through $T_Z$ at $Z$ and $T_K$ at $X$. At protected decisions set all chain positions toward the chosen action. The two original selected equations give exactly the proposed roots by (7). Indeed the false endpoints at these selections are below their roots by (15)–(16). One can set the decisions using the true paths on the data, independently of the exact low entries, since the Boolean witnesses give their high values for any low entries respecting the bounds. In the expanded process the represented policy has just these choices. It is the original projected values, and not exact equality of the perturbed discounted values with the integers, which will encode the count.

Consider a write from a source at $Y=n$ to a receiver at $X=n-1$, producing $X=n+1$, where $1\le n\le 2^d-2$. In a completed display require selected paths in $Z$ and $K$ giving respectively the register's own root and $H$, with every positively weighted contributing list fully forward. Use the read guarantees on the current word, with the quotas discussed below. Require the receiver's $E,U,Q,D$ lists to have at most $f$ forward **positions in total** per family at the start of this write. The source will have time for this reset during the write. A false-list quota from a previous write continues over the periods specified below. For times measured from the opening use the milestones
\[
                   a_l=j_l/128,\qquad b_l=10j_l .
\]
Allow rounding to the first trial crossing a milestone. We have $b_l+20\tau<a_{l+1}$ and the chosen constants absorb all rounding.

Whenever the offers of a list are strictly increasing, a position still local with any earlier local strictly prefers local. It follows that the initially local positions can be removed only in order on distinct trials. If the input is below the first offer all positions prefer local. If above the last one, an ordered passage sets the entire list forward. With decreasing offers whose first value is above the input it suffices to mark the first position to set it local. Every subsequent position then strictly prefers forward, since even the immediately preceding local offer is larger. These statements use the old represented evaluation. They hold with arbitrary tie resolutions at places where no strict comparison was needed.

**Exceptional lists.** In this construction $f$ can exceed the entire length of one list. A reset with at most $f$ unmarked positions in total can leave up to $2f/j$ lists with fewer than half the positions local. Charge these separately. Among all remaining lists, while the offers are increasing, at most $f$ can become fully forward within $j/64$ from reset, by the fast test at that start time. Thus at most $2f$ lists can complete early. For a clock family their total coefficient at the §3 output is at most
\[
                      4\sqrt{2f/d}<10^{-4}=:\zeta.
\]
For the receiver's first four clock families use the opening itself as reset, since their forward counts are still small then. For $Z,K$ use their resets within the current write. In each case the duration ending at $a_l$ is less than $j_l/64$. It gives a bound throughout the interval, not just at its last trial. Conversely if the input dominates all offers from a time at most $j_l$ onward, all but $f$ lists deliver it within $8j_l$ further time. When it is the upper target this and the §3 convergence guarantee allow the additional maxima and propagation by $b_l$.

### Holding and opening

Suppose $Y=n$ and $n-1\le X\le n$, initially as proposed roots. On the source side the inputs to $E,U,Q,D$ are no larger than $rn-1/4,rn-1/8,rn-1/8,rn-1/16$ respectively. Even the first local offers are higher. All positions prefer local and the four families have at most $f$ forward positions each after one basic interval. In particular at all times on this side $U,Q\le n-13/128$. The selected $Z$ paths carry $n$ with strictly inferior local offers and $Q<n$. For every raw list on this side $V_s< Z_s<n$ by (15)–(16). In detail the positive gap from $Z-U\ge13/128$ exceeds any adverse contribution of at most $7\lambda$ from the command difference. Thus the offers are increasing, with external input $n+e$ dominating them. All high hits persist and an endpoint with any remaining local choice is below $n$. The false-list quota below preserves the selected read equalities. Hence $H=n$ by (7), and the selected $K$ paths attain $n$ with offers strictly below it. The other root alternatives are strictly smaller. In every such clamped check the source root copy thus equals $n$. This argument handles equal choices internal to a network as well, since every selected witness of its upper bound uses only attaining paths.

On the receiver side, for $n-1\le X\le P$ before the respective $a_l$ the §3 outputs on $E,U,Q,D$ are bounded above by
\[
       X-27/128+2\zeta,\quad X-13/128+2\zeta,\quad
       X-13/128+2\zeta,\quad X-5/128+2\zeta .                      \tag{17}
\]
Every incompletely forward list ends at some local offer, and even the external input is at most $X+1$. In particular before $a_2$ we have $U<X-1/10$ and $Q<X$. The selected $Z$ route still gives $X$ and all its contributing lists maintain their forward choices. By (15)–(16), $V_s<Z_s<X$ for both sides of every raw digit. As in holding, the old high paths persist, the false quota applies, and the selected read gives
\[
                             H=rX+\eta(n-1).                       \tag{18}
\]
These comparisons also work at this opening if the other root has just jumped up by one.

Clamp at $B_0$ up to $a_1$. At this clamp
$H=B_0-\eta(B_0-(n-1))<B_0-\eta/4$. Even the highest $K$ offer is at most $B_0$. Together with (17) this gives the supersolution. The direct $B_0$ in the protected root tree gives $X=B_0$ within $\tau$. Indeed on the actual trajectory up to that time $H$ is bounded by the same value, so the $K$ positions all prefer local. All other root alternatives are at most $B_0$. An attaining branch of the root tree remains attaining, including if it is replaced by an equal one. Within another $\tau$ at most $f$ of the $K$ positions are still forward. Use this common time as their reset.

Now clamp at $B_1$ up to $a_4$. Before $a_2$ use (18) to bound $T_K\le B_1$. From $a_2$ up to $a_6$, even without a correct read at the receiver, the fast test from the reset and (12)–(16) give
\[
       H\le n+2e,\qquad
                       T_K\le B_0+2\zeta<B_1                       \tag{19}
\]
at either of the clamps $B_1,P$. The $D$ output up to $a_4$ is bounded by (17). The $E$ offers are below $B_1$ even at $P$ since $rP-27/128<B_1$. Hence the clamp at $B_1$ is valid. The input to $E$ dominates throughout this passage, so by $b_1$ its network and then the root give $B_1$. Weak improvement retains this lower bound.

### Clock schedule through the read

By $b_2$ the $U$ input has propagated and $U=p$. It persists for $X\le P$ since $rP-13/128<p$. Until $a_3$ we have $Q<X$ and $Z=X=B_1$. The $Q$ input gives $Q=p$ by $b_3$. Within another $\tau$ the direct protected maximum gives $Z=p$ as well. In fact before $a_4$, once $X=B_1$ we have $B_1\le Z\le p$ by monotonicity and (13)–(14). Since $p-3/64>B_1$, the $Z$ positions all prefer local once $Q=p$, and after another basic interval at most $f$ are still forward. Use this common time as their reset.

From $a_4$ up to $a_6$ use (19) at the clamp $P$. The $E,D$ outputs are at most $P$. The $D$ input dominates the offers from $b_1$, so $X=P$ by $b_4$. The $U,Q$ outputs remain $p$. Before $a_5$ following the $Z$ reset, all but at most $2f$ of the $Z$ lists end at local offers at most $p-1/32$. Even a complete one gives at most $P$. Thus $T_Z<p$ and $Z=p$ by its direct selected route. From $b_4$ the $Z$ input dominates, and by $b_5$ its output reaches $P$. Every positive contribution to the attained $T_Z$ must then come from a fully forward list.

Up to $b_5$ this schedule for the clock and root values used **no correct command out of the source**. In particular the construction through this milestone only requires (18) at the receiver during its old opening, (19), and coarse bounds on raw values thereafter. The held source uses its previously established display. All the comparisons up to here can be applied inductively through the next trial by clamping. The selected witnesses needed at a clamp persist from the preceding evaluation by the list comparisons and the witness property of the read circuits, and the lower bounds follow by weak improvement. We may therefore apply (11) to the actual held source on this interval, including the time for its fresh calculation at the beginning. From the end of that calculation through $b_5$ only a common exceptional set of $a^{C_7} f$ symbols needs to be discarded.

### The raw lists

We verify the new raw data on that same trajectory. In the following statements about a commanded side first exclude the exceptional symbols in (11). During preparation, once $U=p$ and while $Z\le p$, for a true command $V_s>Z_s$. Since $x\ge B_1$ and the command terms are at least $x-6$, the first local offer of a true list when $Z=B_1$ is above $B_1+e$. In fact $V_s\ge p-7\lambda$, $Z_s\ge B_1-6\lambda$ and $j_7\ge 2$. From $b_2$ while $Z=B_1$ allow one basic interval for the first position and one for all others. Except on at most $2f$ true lists the first becomes local and all others forward. The decreasing order of the offers persists until $Z$ reaches $p$ and while it stays there. The first offer stays above $B_1+e$ until the receiver root starts to rise.

Once $Q=Z=p$, on each false side $V_s<Z_s$, and even the first offer exceeds $B_1+e$ by the lower bound just used. All false positions prefer local. After one basic interval at most $f$ false positions on nonexceptional symbols are forward. Use that instant as their common reset. This is still before $a_4$. The selection of which lists to prove good can use the whole interval since the bound counts all unmarked positions.

During the rise of $X$ to $P$, a prepared true list still has decreasing offers, even though the common level of the commands may drift. This fact alone would not ensure that a list whose first position switched to forward stays forward. Here we use the separation chosen in §8. At the actual evaluation with $B_1\le X\le P$, before $a_5$ in this rise, we have $U=Z=p$. Every local offer of the raw list is in $[p-7\lambda,p)$ by (15)–(16). When $X>B_1$ the selected root route must be $T_D$ since (19) holds also at the actual evaluation and $T_E\le B_1$. Thus either $X+e<p-7\lambda$ or $X+e\ge p$. While in the first case, the first position stays local and all subsequent ones stay forward by the decreasing order. Once in the second case, the first position strictly prefers forward and, as $X$ cannot decrease, the input never drops below any of the offers in this period. Every later position therefore stays forward. At $P$ the second case holds. One basic interval after $b_4$ sets the first positions forward outside at most $f$ additional misses. This is before $a_5$. As $Z$ then rises to $P$, every local offer on both sides remains below $P+e$, so all these true lists stay fully forward.

### Quota and the subsequent opening

The new read starts at $b_5$. It must persist through feedback closure, the next write as source, and the opening through $a_2$ of the next write as receiver. The first two displays require shortened intervals starting at initialization. The duration from the false reset to the end of this use is less than $3 b_6+10\tau<j_7/64$. Outside (11) the false offers are increasing throughout. First $U=p$ and $Z\ge p$ with the correct signed commands up to $b_5$. Then $Z=X=P$, $U=p$, and the gap of $1/16$ is more than sufficient for $Z_s>V_s$ by (16), independently of the signs. On holding and opening the corresponding gaps were proved above. A list completing even before $b_5$ is counted in full.

By the fast test at most $2f$ nonexceptional false lists can ever complete. The true preparation misses and first-position misses affect at most $3f$ more symbols. Thus at most $(a^{C_7}+5)f$ positions are exceptional. During the read both sides have every local offer at most the local root. Indeed $U,Z$ are at most this root, and (16) gives the strict inequality on the command term. Hence a hit at root plus $e$ is equivalent to a fully forward raw list and persists, including for an erroneous hit. At the transfer substitution below, with new root $n+1$ and old one $n$, the new register has $U,Q$ strictly below its root by (13). The old one satisfies (17) starting from the four reset families. The same bounds therefore hold at that substitution.

Here the quota can be used without a future success assumption. At the reset, in the proof mark all lists with fewer than half their positions local and all admitting a fast subsequence of marks in the following $j_7/64$ units. The timing event bounds the latter set on **all** raw lists of this register together. Use this charge on the false lists outside (11), with the latter set established from the actual trajectory through $b_5$. For any subsequent first putative failure it is enough that the false offers were increasing up to that point. At a clamped check the list selections are those of the actual policy. The decoder bounds depend only on the permitted set of exceptional positions and the actual selected equality paths. No evaluation at a hypothetical root uses a good sign in (10). The initial displays start with all false positions local, so the same fast test from the beginning covers their shorter uses.

### Closing the feedback

By $b_5+\tau$ up to one-trial rounding, the read attains (7) with $b=n+1$. This precedes $a_6$, while (19) protects the root. At $X=P$ we have
\[
                     H=rP+\eta(n+1)>P .
\]
A selected combination in $T_K$ with any positive weight on an incomplete list is at most
\[
                    H-(2/q)^a(H-B_0)<P
\]
for large $a$ by the resolution bound of §3, since $H-P\le2\eta\le2e\,2^{-d}$ and $H-B_0\ge5/16$. Thus at this evaluation each possible root route is at most $P$ or gives exactly $H$. The route attaining $P$ through $T_D$ persists unless a fully attaining route through $T_K$ is selected. Its contributing $D$ lists are then forward and their offers strictly below $P$. As long as $X=P$, the $K$ input dominates every offer. All but at most $f$ lists therefore supply the input by the slow test, and the clock network and protected maxima give an attaining $K$ route by $b_6$ if none had been selected earlier. This last argument considers only the time up to the first such selection. While $H$ and $P$ are the targets at the clamped evaluation, hits of $H$ persist through the list and clock networks. Consequently an update closing the feedback, including simultaneous changes in internal choices, uses a full attaining path.

On that update set $X=n+1$. All positively weighted forward paths in $T_Z$ still carry $X$ and the raw and read paths are valid as checked above. The old source has (18) at its own opening, and its selected root equation still holds. The new register satisfies $X=H=rX+\eta(n+1)$ along the attaining feedback route. Thus the two root equations indeed have the substituted values. Both registers are ready for the next write, with the old source's four clock families reset. In particular no sum of an exponentially large number of approximation errors is used to infer the new display. The calculation is exact in the unperturbed selected system represented by the new policy.

Each write requires actual changes. By $b_4$ the selected route through $T_D$ at $P$ must attain the $D$ input. For large $a$ a positive contributor can be chosen that began this write with at least half its positions local, since those with fewer have total coefficient less than one by §3. It made at least $j_4/2$ ordered forward switches on distinct trials. These are actual list decisions. The writes use disjoint intervals, so deleting trials without a policy change leaves at least $2^d-2$ changes.

## 10. Size, padding and Random-Edge

The base code has $O(d)$ integer entries, each using $O(a^2)$ digits. Replicated pointer storage uses $d a$ digits. Each list has length polynomial in $a$ with our choices of $B,C_0$. There are a fixed number of clock families of $d$ lists, together with the number of raw lists just counted up to a factor of two. The shrinking clocks, pointer operations, successive integer repairs, scalar reductions and address tables all cost $d\,\mathrm{poly}(a)$ states **including** comparison widths. In particular (10) uses dense fixed rows. Counting individual nonzero transition probabilities instead of states could cost a quadratic factor. The exponent in the stated claim counts states.

All the dyadic constants and amplitudes, the coefficients of (10), the integer and mask data, the readout scalings, the choice after (15), and the perturbation, chain odds and discount conversion of §2 have polynomial bit length in $d$. For example powers of two up to $2^d$ have $d+1$ bits, and along any readout path only polynomially many arithmetic scalings are composed. The only use of a uniform gap for possible root values in §8 was on the coefficient patterns of $T_D$ independent of the small weight being chosen. There is no circular precision requirement.

Thus for some absolute integer $C_8$ the number of states including the sink is at most $2^a a^{C_8}$ for all sufficiently large $a$. For a given $N$ take the largest $a$ with $2^a a^{C_8}\le N$. Pad to $N$ with states having a fixed better alternative, started there. The timing estimates allow these states. Since $N<2^{a+1}(a+1)^{C_8}$ and $a\le\log_2 N$, the count $2^d-2$ and failure probability $\exp(-\Omega(d))$ imply (1) after increasing $C$.

The following standard LP argument uses the uniform single-switch case. One may make a further rational perturbation of the rewards of the final discounted process preserving every strict advantage while separating the objectives of all distinct vertices. Indeed each equality for a distinct pair of flow vectors gives a proper hyperplane, and the same mesh argument as in §2 works for fewer than $4^N$ pairs with a finer grid. Strict advantages have polynomial bit gaps and reward sensitivity by determinants in the final discounted family. A common positive rescaling and translation restores the reward range without changing comparisons or objective order.

Write $p_{ia,j}$ for its transition probabilities and $r_{ia}$ for its rewards. Use the discounted occupation linear program
\[
 \max\sum_{i,a} r_{ia} z_{ia},\qquad
 \sum_a z_{ja}-\gamma\sum_{i,a}p_{ia,j}z_{ia}=1\quad(1\le j\le N),
 \qquad z\ge0.                                                     \tag{20}
\]
Summing gives total mass $N/(1-\gamma)$, so this is bounded. At each state total outflow is at least one. Choosing one column per state gives a nonsingular basis with strictly positive basic flows $(I-\gamma P_\pi^\top)^{-1}\mathbf1$. This follows by the geometric series. The equalities have rank $N$. Every vertex is basic, hence it has precisely one positive column per state. No basic variable vanishes. Conversely every deterministic policy gives a vertex. Any nonempty face is obtained by forcing a collection of the $z_{ia}$ to vanish. Here feasibility is equivalent to leaving at least one action per state. A mixture of vertices using all allowed actions realizes exactly those zeros. Thus the dimension is $N$, the facets are exactly the $2N$ coordinate inequalities, and each vertex has precisely the neighbors that change one state. Eliminating the equations using any policy basis gives the same dimension and facet count in ordinary Euclidean space, still with polynomial bit length.

At a vertex use its policy value vector $v_\pi$ as equality prices. For any feasible $z$ the difference of its objective from that vertex's is
\[
     \sum_{i,a}z_{ia}\bigl(r_{ia}+\gamma\sum_j p_{ia,j}v_\pi(j)-v_\pi(i)\bigr).
\]
At a neighboring vertex all but one term are zero, and the new column has strictly positive flow. Thus the sign is exactly the sign of the one changed state's policy advantage. Uniform choice of an improving edge agrees with uniform choice of one improving state, pivot for pivot. The strict perturbation prevents a tied edge or a degenerate basis from changing this correspondence. This proves the claimed pivot bound.

In particular this would separate the two standard rules on actual linear programs over combinatorial cubes. [Gärtner's bound for Random-Facet](https://people.inf.ethz.ch/gaertner/subdir/texts/own_work/rf.pdf#page=1) is at most $\exp(2\sqrt N)-1$ expected pivots on every such $N$-cube. One may use a generic linear objective on (20) after the perturbation above. On this same instance the ratio of the two expected counts, Random-Edge divided by Random-Facet, is at least $\exp(\Omega(D_N))$. Even without coupling their random choices in any particular way, Markov's inequality and a union bound give a gap of this order with probability $1-\exp(-\Omega(D_N))$, taking any fixed threshold exponent smaller than the one in (1). [Hansen and Zwick](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2016.51) previously separated the rules on abstract cubes. The extra issue here is realizing the orientation by a linear objective on a polytope.

Prior lower bounds via related constructions include [Friedmann, Hansen and Zwick](https://oliverfriedmann.com/downloads/papers/random_edge_lower_bound.pdf) and [Hedblom, Theorem 5.15](https://www.diva-portal.org/smash/get/diva2%3A1806023/FULLTEXT01.pdf#page=41). The latter states the square-root power in the exponent for linear programs. The LP correspondence itself is standard. The claimed strengthening here rests on the reliable switching analysis, especially the treatment of fast passages and false signals. No conclusion about optimality or historical priority follows from this comparison.

## 11. Scope and references

[Mansour and Singh, §5](https://arxiv.org/pdf/1301.6718v1#page=5) give all subsets the same probability, including the empty one. With $b$ improvements the probability that a specified nonempty subset gives the next change is $\sum_{j\ge0}2^{-bj}2^{-b}=1/(2^b-1)$. Here $T$ counts those actual changes. Counting empty trials can only increase the running time. [Taraviya and Kalyanakrishnan](https://proceedings.mlr.press/v115/taraviya20a/taraviya20a.pdf#page=4) and the frozen question use the nonempty convention.

There is a correction to the frozen lead and source locator. [Theorem 11, PDF p. 6](https://arxiv.org/pdf/1301.6718v1#page=6) gives an exponential upper bound with reduced exponent for the random rule on two-action processes. [Section 7, PDF p. 7](https://arxiv.org/pdf/1301.6718v1#page=7) discusses the gap. The question about polynomial expected time is unchanged. Compare also [Friedmann's Switch-Half analysis, §4.7.3](https://edoc.ub.uni-muenchen.de/13294/1/Friedmann_Oliver.pdf#page=203). Different choices of improving actions or larger games need separate comparisons. The earlier submission has a square-root power in the exponent. The proposed improvement here uses reliable computation on a much shorter time scale. It is an existence result, with a specified start, stochastic transitions, unrestricted transition support and a discount depending on the instance. The conclusion does not concern fixed discounts. Section 12 gives a separate construction accepting almost all starting policies and additional switching laws. The scope review distinguishes the checked components from the proposed results in the paper. Human review and priority assessment remain pending.

## 12. Random starts and biased choices

The prescribed starting-policy assumption can be removed in a slightly larger construction. We state the strengthening separately because it requires a different initialization and estimates for the list positions themselves.

**Proposed strengthening.** Given a fixed $h_0\ge0$, for all sufficiently large $N$ there is one process as in §1, still with $D_N=N/(\log N)^C$ for some constant $C$ which may now depend on $h_0$, with the following property. At least a $1-\exp(-D_N)$ fraction of starting policies have the guarantee below for **every** starting policy at Hamming distance at most $\lfloor D_N\rfloor$ from them. From any such start and for any rule in §1, the conditional probability of at least $\exp(D_N)$ actual changes is at least $1-\exp(-D_N)$. The same guarantee covers a single switch chosen with history-dependent probabilities between
\[
          \frac{1}{b(\log N)^{h_0}}\quad\text{and}\quad
          \frac{(\log N)^{h_0}}{b}
\]
on each of the $b$ improving positions. It covers the corresponding choice at a uniformly random vertex of a combinatorial cube in §10, with Hamming distance equal to graph distance. This is a statement about the conditional law for each rule, not a simultaneous assertion over choices after seeing future random draws.

### A biased comparison

For certain comparisons only, designate the desired initial choice left. Replace the two exponents in §2 by $3D+1,1-D$ with the same $D=2l+1$ and even width $l$. The distinctness and monotonicity of the maximum index, the approximation argument and the discount conversion are unchanged, using the largest actual width in the error bounds. If all but at most $l/16$ positions point right, then on a prefix of length $j\ge l/2$ the exponent sum is at most $(1-D)j+4Dl/16<0$. If all but at most $l/16$ point left, the corresponding suffix sum from any index less than $l/2$ is positive. These statements give the persistent-choice guarantee using $l/16$ in place of $l/8$.

Under a uniform random initial policy each position in the chain points left independently with probability $1/2$. With probability at least $1-\exp(-c_0 l)$ for some absolute $c_0>0$ and large $l$, every suffix of length $m\ge l/2$ has at least $3m/8$ left choices. This follows by the fair-sign exponential moment estimate and a union over at most $l$ suffixes. Even after changing at most $l/32$ positions anywhere in the chain, each such suffix has at least $5m/16$ left choices. Its exponent sum is positive. Thus the represented decision is the designated left one for every such change. This estimate concerns initialization only. Either behavior can still be forced later by marking a sufficiently large fraction of the chain while there is a persistent preference.

Give each **list position**, including each raw one, a chain of even length $L=2t$ of this kind. In (14) add one outermost comparison with the constant zero at each root, and one with $-1/64$ at each $Z$. The four new comparisons have biased width $d$, with the constant designated left. All other gates use §2 unchanged. Fixed wires, endpoints of chains, padding states and the sink now need to accept arbitrary initial binary choices. After the discount conversion, first give each such state two **identical** actions, then decrease the second reward by an arbitrarily small positive rational amount. This can be done with polynomial bit length preserving the strict signs of every comparison of actual decisions under every selection of the duplicates. This follows by determinants and the finite gap argument in §2 applied in the expanded system. The inferior duplicates are strictly improvable when initially selected. Their moves have no effect on the represented policy. The generic objective perturbation of §10, if used, preserves all these signs.

### Timing of the longer lists

Here are bounds allowing also the biased choices in the statement. Take an integer $G=a^{\lceil h_0\rceil+2}$, so $G\ge(\log N)^{h_0}$ for the construction with padding. Put $A_*=G^2$. For uniform-size switches use the same time $s$ as in §3. For a biased single switch use $s=1/(Gb)$, with independent marks of bias $s$ on nonimprovable states. The conditional probability of missing any specified set of $u$ positions is at most $(1-s)^u$. Indeed on $v$ specified improving positions the avoidance probability is at most $1-vs\le(1-s)^v$. The conditional probability of marking all $u$ is at most $(A_*s)^u$, since two distinct improving positions are never both selected. These inequalities also hold for the other rules. Each trial contributes at least $1/(GN)$ to time, and at most one.

Use the new lengths and times
\[
 \begin{split}
 j_l&=(2^{12} A_* L^2)^l \tau,\quad
 a_l=j_l/(128 A_* L),\quad b_l=10 L j_l\quad(1\le l\le7).
 \end{split}                                                       \tag{21}
\]
Then $b_l+20\tau<a_{l+1}$ and $4b_6+20\tau<j_7/(64 A_* L)$. The horizon can be taken to be $2^{d+2}GN(b_6+20\tau)$ trials. State counts remain near-linear, and the logarithm of the number of trials in a write is still $O(a)$. Thus §6 and the polynomial charge estimates are unchanged. Use these new lengths when choosing $\lambda$ by the rational separation in §8.

The ordinary missing-mark bound in §3 is unchanged. A biased list position with a persistent preference takes the desired direction after one basic interval except on at most $f$ positions in total, since each failure requires at least one unmarked state. The four new outer comparisons have no failures in such a layer. Allow time for the extra constant number of layers in the slack of $\tau$.

For a length-$j$ list, allow $8Lj$ time for a slow passage. Under persistent input dominance it suffices to mark in order, position by position, the $L$ states of each comparison in a fixed order. The predecessor has already passed the input on and this persists, so marking every state indeed suffices. The first exponential moment estimate in §3 for a path of length $Lj$ applies. For a fast passage use duration $u=j/(64 A_* L)$. If initially local positions of an increasing-offer list flip forward in order, each requires at least one mark somewhere in its chain on the trial of the flip. On a fixed subsequence of at least $j/2$ such positions, watch **all** $L$ states of the next required position until one or more is marked, then advance by one starting at the next trial. This greedy test finishes whenever any ordered marks on that subsequence exist. With $q=f+1$ disjoint lists, the second exponential moment argument in §3 uses $Lq$ states and $A_*s$ in place of $s$. The probability that all the lists admit such fast subsequences, including the union over subsequences, is at most
\[
       2^{qj}16^{-qj/2}\exp(15 A_* L q (u+1))\le 2^{-qj/2}.
\]
Indeed $j/(A_*L)$ tends to infinity. No independence of marks at positions in one chain is being assumed. The union over starts and lists proves the same good-event probability as §3. Everywhere in §§8–9 use the new milestones. The read and command depths still fit the original $\tau$, since the only new comparisons outside the lists are the four outer ones. The event also covers the initialization below.

### Typical starts

Call the two registers zero and one. The intended initial words are the first two displays of (6), irrespective of the root values used temporarily. For every raw list position designate forward for its intended true side and local for its intended false side. For $K$ designate local in both registers. Other list designations can be arbitrary.

For a random initial policy require the suffix event above on all four constant comparisons and on all but at most $\lfloor f/2\rfloor$ list positions. This holds with probability at least $1-\exp(-\Omega(d))$. Indeed the four failure probabilities are at most $\exp(-c_0d)$ each. The list chains use disjoint coordinates. A union bound over sets of $r_0=\lfloor f/2\rfloor+1$ failing positions costs at most
\[
                N^{r_0}\exp(-c_0 Lr_0)=\exp(-\Omega(d a^2))
\]
as an upper bound. The suffix event implies the same initial **represented** choices on the four constants and all but $f$ list positions even after any $\lfloor d/256\rfloor$ changes of the action bits. Indeed an extra failing list position would require more than $L/32$ changes in its own chain, giving at most $32d/(256L)<f/2$ additional failures. We make no requirement at all on the internal clock averaging choices, the gates for reading and arithmetic, or their initial correctness.

### Both roots first stay at zero

At these starts both roots initially select zero and both $Z$ values select $-1/64$. Use the good event from time zero. We show that the roots remain at zero at least through $a_6$ measured from initialization and that the register called one then reaches one by $b_6$. The dummy continuation of the marks would give the same forcing statements if there were an earlier stop.

Clamp both roots at zero. All $E,U,Q,D$ endpoints are strictly negative and every position of those families prefers local. We have $U,Q\le-13/128$ and $-1/64\le Z\le0$ so long as the roots stay zero. The last lower bound starts with the designated constant and follows by policy improvement. In checking the next selected choices at this clamp, a newly selected nonconstant $Z$ attaining at least $-1/64$ must come from $T_Z$, since $Q<-1/64$. Its contributing forward prefixes cannot lose the zero input once they carry it. More generally the lower bound for the new selected $Z$ at the same clamp follows by weak policy improvement in the program with roots fixed. At a trial whose old roots are zero the old selected clamped values equal the actual old values, so all internal changes are weak improvements also with roots fixed. This program has nonnegative inverse as before.

The coarse estimates (12) and (16) apply at these roots, including the new $Z$ alternative. The gap $Z-U\ge 11/128$ forces $V_s<Z_s$ and all local raw offers are negative. Therefore any fully forward raw hit persists. At most $f$ true lists have a missing forward position initially. At most $f$ false positions in total are initially forward. The fast test from initialization permits at most $2f$ false lists to complete during the reserve period. This covers the extra initialization time by (21). Thus (7) holds at both roots from the beginning, regardless of the initial circuit choices. At zero the two upper bounds on $H$ are respectively $0$ and $\eta$.

In register zero every route in (14) is at most zero at this clamp. In register one any selected $T_K$ with a positive weight on an incomplete list is strictly below zero, since the incomplete endpoint is at most $-3/8$ and $(2/q)^a(3/8)>\eta$, with $q$ the averaging slot count. Until $a_6$ at most $2f$ of its $K$ lists can complete, since at most $f$ positions were forward initially. Their total weight is less than one. Hence both root copies are at most zero. This is a supersolution, and actual values are nondecreasing from zero at the roots. This proves the hold by induction, without assuming attained readouts in that period. The constant comparisons may have changed their selections at ties.

Within $\tau$ the reads settle at these fixed roots with $H=0,\eta$ respectively. By $b_5$ the $Z$ values are zero through attaining $T_Z$ paths. Indeed every $Z$ list has input zero dominating all its offers from the beginning. The slow test, averaging property and final maxima give the assertion. Both the constant alternative and $Q$ are now strictly smaller than the selected value. This proves the full-forward property on all contributing lists. The four opening families in each register also have their reset quotas.

### The first rise

At the zero clamp after $a_6$, the comparison in register one can increase the root only through a $T_K$ consisting entirely of complete lists. Such a route gives $\eta>0$. Until the first selection of such a route, the preceding clamped argument continues, since every incomplete selection is strictly below zero. With the $K$ input equal to $\eta$ and all offers negative, the slow test and combining network force the selection by $b_6$, including the new outer maximum. Consider the first resulting update. Register zero can only be using its constant or a route attaining zero in $T_K$, hence with every positively weighted list complete if the latter. All these witnessing paths persist through simultaneous changes because before the update the targets are attained and the other list offers are strictly lower.

Now substitute one at register one and zero at register zero. Both selected $Z$ paths still use the respective roots. The four clock families of register zero have their resets, so (17) applies at its opening, with the zero register the receiver. At register one the local $U$ and $Q$ bounds for holding apply. All the raw bounds for the two words and all the attained read witnesses still apply at these roots. In particular the first register to rise satisfies the equation for its word,
\[
                            1=r\cdot 1+\eta\cdot1 .
\]
The zero register has either its constant zero or $0=r\cdot0+\eta\cdot0$ on the selected route. This gives exact equality in both selected equations. The first two displays are ready for §9. The allowance of the constant zero in place of a selected $T_K$ at this first receiver does not affect (18), which is about the **read**. The $B_0$ route still forces the opening and the $K$ reset. The source has the attained $K$ route as required.

Once the $Z$ values have reached zero, weak improvement excludes a return to their added negative constant, even at an update changing the root. Hence it is never selected in subsequent clamped checks. The constant zero added to (14) is strictly below every positive milestone and cannot give an early high value. The rest of §9 therefore applies, with each new display initialized by the preceding write. The additional initialization time in the false-list quota is bounded by $b_6+1$. The choices of (21) cover this together with all the earlier uses. Each actual change of a represented list position requires at least one switch of a real state of that chain on that trial. The counted trials remain distinct. The estimate on $N$ in §10 only changes its fixed polynomial in $a$.

This proves the proposed strengthening on the good event. Enlarge $C$ so the three margins from $d/256$, the start probability and the conditional timing probability all give the stated bounds, also with the padding. Passing to the LP is unchanged because the vertex bijection sends uniform policies to uniform vertices, also on wires with initially inferior choices. Since the good-start property is deterministic and the conditional proof holds under any of the prescribed rules for choosing moves, a union bound also allows a pool of up to $\exp(D_N/2)$ uniform candidate starts, followed by selecting any one and editing up to $\lfloor D_N\rfloor$ bits before the run. No independence across the candidates is required. The bound on the probability of a bad candidate is at most $\exp(-D_N/2)$. This observation concerns a restricted sample budget. In particular a bound of this form is insufficient for unrestricted exponential-size initial searches, such as the larger sample counts considered in [Kalyanakrishnan, Misra and Gopalan](https://ece.iisc.ac.in/~aditya/KMG_AAAI2016.pdf#page=4).
