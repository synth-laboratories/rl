# Exact state tracking, online regret and the price of extrapolation

## Three different guarantees

For the language POMDP of [Lu et al., Proposition 4.1 and Appendix B.1](https://arxiv.org/pdf/2405.17358v3#page=15), use one input-dependent recurrent layer. Its elements are state transformations, combined by **ordered composition**. The same layer can be scanned in parallel for training and used one observation at a time online. In particular it works for the nonsolvable examples.

Let $q$ bound the number of states of the minimal complete deterministic automaton and $A=|\Sigma|\ge1$. The results below distinguish which quantities are given to the algorithm.

* **Exact representation.** Each target has a single parameter setting, independent of the horizon, giving the exact automaton state, point-mass belief and optimal action at every length. The state width is polynomial in $q$. The number of learned sequence layers is constant. Evaluating the scan in parallel takes a logarithmic number of composition stages.
* **Online learning with unknown target.** An actor using this representation achieves expected cumulative regret at most $Aq\log q+q\log 2$ for any number $K$ of episodes, given $q$. It uses the observed rewards. No lower bound on the frequency of a word is needed. This is also a bound on the expected number of wrong decisions. A genuinely one-sided learner can discard feedback on rejection and still attain a polynomial times $\sqrt K$ bound. We give matching rates in specific regimes below.
* **Exact identification from data.** Demanding a learner that, after a polynomial number of ordinary episodes, outputs the correct policy at **all** lengths is in general impossible, even with a fixed success probability above one half. We determine the exponential cost, including the base and the confidence dependence, for positive finite-memory sources.

Thus a representational equality and polynomial online regret are compatible. The same equality as a uniform finite-training guarantee would change the answer. More precisely, the same architecture class contains an exactly correct actor for each language and supports a single online learner with low regret for every language. If the displayed conjunction requires **one unknown-target policy** to have zero gap already on its first deployed episode for every language, it is false. The empty and universal languages have identical preterminal observations and opposite correct answers, including on the empty word. For an equiprobable choice, the first mistake probability conditional on termination is one half, regardless of the policy's private randomness. Some target therefore gives a positive gap at a finite horizon whenever termination has positive probability there. The same two choices preclude identifying the target from an unlabeled word prefix. The point-mass belief is conditional on the true parameter setting. A learner uncertain about the model can have a nondegenerate posterior.

The online procedures here are sample bounds. They can require exponential work or storage over candidate parameters. We make no assertion that gradient descent identifies the automaton.

In the source construction, input and termination are exogenous until the end symbol. The two actions are accept and reject, the only reward is the binary indicator of a correct terminal answer, and the observed action and reward reveal the target bit under **either** action. Acting before termination cannot steer the process. We analyze undiscounted cumulative regret relative to the correct terminal decision. Discount factors in $[0,1]$ can only lower the upper bounds. All lower bounds use unit weight at termination. A truncation at $H$ ordinary letters below allows words of lengths zero through $H$ to terminate and censors longer episodes with zero regret and no label. This fixes a horizon convention for the sharp rates. Representation works for every truncation that preserves the acceptance rule.

## One layer and two ways to evaluate it

Number the states and let $D_a$ be the matrix whose row $i$ is the basis vector for $\delta(i,a)$. The block for a word is the ordered matrix product $D_w$, with identity for the empty word. For any two blocks the $i$-th row of $D_uD_v$ is the row of $D_v$ indexed by the unique one in row $i$ of $D_u$. This proves closure, including for non-invertible transitions. Associativity yields the same answer for every parenthesization. No commutation is used. Equivalently the learner stores a vector of $q$ destination indices and implements composition by parallel gathers.

Starting with the basis row of the initial state, the prefix product before a letter gives the first coordinate of the current latent state. Adjoining the observed current symbol gives the entire state in Appendix B.1. Conditional on the target and the observation history its belief is a point mass there. At the end marker, dotting the prefix row with the accepting column returns the correct bit. These statements also hold when the transformations generate the symmetric group on five letters. The value gap is identically zero on every word, hence its supremum over horizons is zero.

For a word of length $m$, a balanced tree computes all products by an upward pass and all prefixes by a downward pass of $O(\log(2+m))$ stages, with $O(m)$ compositions in total for $m>0$. The block width is $q^2$ bits in matrix form or $O(q\log(2q))$ bits in index form. There are $A$ transition tables. Products of the exact matrices have only zeros and ones, including partial sums in each dot product. The tables can be updated discretely, as in the version algorithm below. Even the smooth multilinear extension of the terminal score has parallel derivatives at these tables. For the occurrence at position $j$, use the outer product of the prefix row before $j$ and the suffix column after $j$ with the accepting readout attached. This follows by inserting a single entry perturbation. Both arrays are available by scans. Sum these derivatives over occurrences of the same symbol to train tied parameters. Each entry at the discrete tables is an integer in $[0,m]$. The derivative is for the multilinear extension before discretization.

Exact integer computation differs from robustness to an arbitrary real perturbation at every step. If needed, a nonlinear projection to the unique largest coordinate of each row after each composition restores the table whenever the computed entries differ by strictly less than $1/2$ from their intended values before that projection. Induction gives length-independent correctness under this local condition. For example, [Brandoit et al.](https://arxiv.org/abs/2609.32447) study robust scanning under finite-precision perturbations. We use no claim of perturbation robustness for unprojected affine dynamics.

The ordered scan is essential to the interpretation of depth. Its implementation has growing circuit depth. If instead every permitted operation including the entire scan has a uniform constant-depth polynomial-size threshold circuit, the obstruction of [Lu et al., Theorem 4.4](https://arxiv.org/pdf/2405.17358v3#page=4) applies under the stated complexity separation. [Merrill, Petty and Sabharwal, Theorem 5.2](https://raw.githubusercontent.com/mlresearch/v235/main/assets/merrill24a/merrill24a.pdf#page=7) already prove one-layer IDS4 recognition of every regular language including the five-letter symmetric group word problem. We use this representation principle. The questions below concern learning from rewards, including sharp rates.

## A learner with a small deployed actor

Use the $M=2^q q^{Aq}$ labeled tables with initial state fixed, padding smaller machines by unused states. Maintain all tables consistent with observed terminal labels. Before each episode, independently draw a uniform surviving table and deploy that one actor. On a completed word let $m$ and $m'$ be the surviving counts before and after its label. Conditional on the past and the word, the chance of a mistake is
\[
 1-m'/m\ \le\ \log m-\log m'.
\]
The draw was independent of this word, and the true label is fixed by the word. Realizability gives $m'\ge1$. Censored episodes leave the set unchanged. Summing proves the bound in the introduction. It is valid as well for nonanticipating choices of words made independently of the current private draw. After a word is observed with its label, no later decision on that word can be wrong. The table update can use one independent scan per candidate, a mask and a parallel reduction. Only one actor needs to run online, and preterminal actions can be fixed constants.

With unknown $q$ start at one state, doubling the size bound whenever the class becomes inconsistent and retaining the old data. Within each nonempty phase the preceding argument charges all episodes except possibly the one eliminating the last candidate. Charge that one at most one. The final size bound is below $2q$ for $q>1$, and summing the geometric sequence preserves the order. This is an explicit exploration and updating rule for the original rewards. We next determine its minimax order more precisely, then study protocols where the agent has a genuine choice of information.

## Sharp online regret for finite-memory sources

Assume independent episodes from a fixed source, independent of the target and actions. At each step it chooses the next letter or the end marker with probabilities depending on the last $r_0$ letters, with a fixed initialization. All these probabilities are bounded below by $\eta>0$ for every history. This includes the iid uniform convention and makes termination almost sure. Write $P(v)$ for the probability of starting with the ordinary word $v$, before applying a horizon cap. Thus $P(\epsilon)=1$ and the probability of observing the completed word $v$ is between $\eta P(v)$ and $P(v)$ when $|v|\le H$. Allow $H=\infty$. Constants in this section can depend on the source. The learner need not know it.

For $K\ge1$, grow a full $A$-ary tree from the root, stopping a branch the first time
\[
      P(v)\le 1/K \quad\text{or}\quad |v|=H .
\]
Let $N(K,H)$ be its leaf count. For $A\ge2$ the minimax expected regret over languages with at most $q$ states satisfies
\[
 \mathcal R_K(q,H)=\Theta\big(\min\{q\log(2q),N(K,H)\}\big). \tag{1}
\]
In fact the tree can be defined for real $K\ge1$. It is finite since every ordinary extension has conditional probability at most $1-\eta$.

For the upper bound a wrong decision is possible only on a first visit. There are $(N-1)/(A-1)$ internal nodes. The expected number of episodes starting with a particular leaf of mass at most $1/K$ is at most one, even including all its continuations. A leaf cut by the horizon accounts for at most one distinct completed word. These facts and the table-count bound prove the upper half.

For the lower bound we prove that all the leaf labels can be independently specified by a small deterministic machine with **no other accepted words**. This support condition prevents side information from completions elsewhere. First, the numbers of leaves under sibling nodes are comparable by a constant depending only on the source. For any two siblings and any common suffix, the ratio of the two resulting prefix probabilities is bounded by $C=\eta^{-(r_0+1)}$. Only the branch letter and the first $r_0$ suffix letters can contribute different factors. Copy the stopping frontier of one sibling under the other. Each copied leaf at the horizon has no further descendants, and each copied leaf stopped by probability can have at most $A^b$ leaves below it for a fixed $b$ with $C(1-\eta)^b\le1$. If the second tree already stopped earlier, that only decreases the count. Interchange the siblings. In particular every child has at least a fixed positive fraction of its parent's leaves.

For any integer $t\ge1$ cut at the first nodes having at most $t$ leaves below them. Except for a cut at the root, each cut piece has at least $c t$ leaves for a source-dependent $c>0$. Retain the upper routing tree explicitly, of size $O(1+N/t)$. Below the cut use a single collection of shared states for all ordered full $A$-ary trees with at most $t$ leaves colored by bits. There are at most $\exp(C_A t)$ such trees for a constant $C_A$, by encoding node types in preorder. Each state routes a letter to the corresponding child tree. Colored leaves emit their specified bit and go to a rejecting sink on any further letter. Unfinished routing nodes reject. This gives a complete automaton using at most
\[
 C_1(1+N/t)+\exp(C_A t)+1
\]
states. Taking $t=\lfloor c_A\log q\rfloor$ with sufficiently small $c_A>0$ realizes arbitrary leaf bits when $N\le c_0 q\log(2q)$ for sufficiently large $q$ and a small source-dependent $c_0$. For a root cut, the initial state is the chosen tree state.

If necessary reduce the real parameter $K$ defining the tree until its leaf count is at most that budget and still at least a constant times the budget. To see existence, increase the parameter from one. Each jump expands some current leaves by one level each since ordinary transition probabilities are strictly below one. There are only finitely many relevant prefixes and no jump multiplies the count by more than $A$. In the selected tree every leaf has $P(v)\ge\eta/K$ with $K$ the original episode count, by the stopping rule at its parent or the root mass. Each leaf thus appears as a completed word with probability at least $1-\exp(-\eta^2)$ over the $K$ episodes. Assign independent fair bits to the leaves. On the first visit to any of them the bit is still independent of the entire observed past. The average loss is at least half the expected number visited, hence some fixed target attains at least this loss. Finitely many small $q$ are covered by two constant languages and the probability of termination in the first episode. This proves (1).

For iid ordinary probabilities $p_i$ and $H=\infty$, let $\beta$ solve $\sum_i p_i^\beta=1$. It lies in $(0,1)$ for $A\ge2$. The sum of $P(v)^\beta$ over leaves is one by splitting, so the leaf count is of order $K^\beta$. In particular, writing $B=A+1$ for a uniform source including the end marker, the tree is level and (1) becomes
\[
 \mathcal R_K(q,H)=
 \Theta_A\!\left(\min\{q\log(2q),\,A^H,\,K^{\log A/\log B}\}\right). \tag{2}
\]
The exponential rate for the number of words seen and the growth in the state budget reflect different constraints.

For $A=1$ the rate under the same positivity assumptions is
\[
 \Theta\big(\min\{q,H+1,\log(2K)\}\big).
\]
A unary machine has an ultimately periodic label sequence with transient plus period at most $q$, so there are at most $q^2 2^q$ descriptions. Use the same uniform sampling algorithm with these descriptions. The expected number of distinct lengths is $O(\log(2K))$ by summing $\min(1,K(1-\eta)^j)$ over $j\ge0$, and at most $H+1$. For $q\ge2$ take independent fair labels at the first $s$ lengths starting at zero and reject on all longer words, using $s+1$ states. Choose $s$ the minimum of $q-1,H+1,1+\lfloor\log K/\log(1/\eta)\rfloor$. Each such completed word has probability at least $\eta/K$, giving the matching lower bound. The constant case covers $q=1$.

## The exact cost of identifying the state at every length

For the same fixed finite-memory source form its directed graph of contexts of length $r_0$ with edges labeled by ordinary letters. For $r_0=0$ use a single vertex with loops. Give an edge the probability of that ordinary letter, including the effect of possible termination. Define
\[
 \rho=\min_{\text{directed cycles }C}
       \left(\prod_{e\in C}p_e\right)^{1/|C|}.
\]
For iid inputs this is the smallest ordinary letter probability. Fix $q\ge2$. For $0<\delta\le1/4$, the number of ordinary episodes necessary and sufficient in the worst case to return an all-length correct classifier with probability at least $1-\delta$ is
\[
 \Theta_{\rm source}\big(\rho^{-(2q-2)}\log(1/\delta)\big),
 \qquad H\ge2q-2. \tag{3}
\]
If $H<2q-2$ such a guarantee is impossible. In particular the uniform case has base $A+1$. The criterion concerns all words, even when training is truncated. Observed reward determines every observed label, so the result applies to adaptive policies and their full training transcripts. Minimizing an exactly correct table recovers the canonical state up to a renaming.

For the upper bound, two elementary facts about a minimal machine with $r\ge2$ states will be useful. Choose a shortest access word for every state, including the empty word for the start. In order of increasing length, index these from zero. The length at index $j$ is at most $j$, by breadth-first reachability. There is also a set $W$ of at most $r-1$ distinguishing suffixes, starting with the empty word, whose lengths at successive indices from zero are at most those indices. Start with the empty word and maintain $W$ closed under deleting the first symbol of a suffix. If its rows do not yet distinguish all states, there are two states with equal rows and a letter sending them to distinct rows. Otherwise equal rows would be stable and imply language equivalence. Prepend this letter to a distinguishing member of $W$. Each step therefore adds one suffix of length at most one plus the previous maximum, and increases the number of blocks. This proves the stated length and size bounds directly.

Let $S$ denote the access words. A sufficient test suite against any machine with at most $q\ge r$ states consists of
\[
        S\,\Sigma^{\le q-r+1}\,W . \tag{4}
\]
This is the classical [W-method of conformance testing](https://doi.org/10.1109/TSE.1978.231496). Here is the argument. Agreement on $SW$ forces $r$ distinct implementation states after $S$. Adding all extensions of length at most $q-r$ reaches every reachable implementation state, since the reachable set grows by at least one at each step until stable. Assign each such state its reference state by the observed row on $W$. The suite makes this assignment independent of the chosen access and checks every outgoing letter using one additional step. It preserves initial state, transitions and acceptance, so all continuations agree. For $r=1$ it suffices to test all words of length at most $q-1$, since any reachable state has such an access.

For the true minimal reference the longest test has length at most $q+r-2\le2q-2$ for $r\ge2$. Crucially the number of tests near the largest permitted length has a bound independent of $q$. At length $2q-2-j$ a test in (4) requires $j\ge q-r$. Each of the access and suffix lengths must be within $j$ of its respective maximum possible value $r-1,r-2$. By the index bounds at most $j+1$ choices of each qualify. The middle length is determined by these choices and the given total length, and is at most $j+1$. The number of tests at this length is at most $(j+1)^2 A^{j+1}$. This also covers $r=1$, since then $j\ge q-1$ for every test.

Every completed word of length $l\le H$ has probability at least $c\rho^l$ for a fixed $c>0$. Indeed remove cycles from the path after initialization. Every removed cycle has product at least $\rho$ raised to its length, and the remaining simple path, initialization and final termination contribute a uniformly positive factor. The minimum mean is attained by a simple cycle by the same decomposition. Put $z=cK\rho^{2q-2}$. The probability of missing any test is at most
\[
 \sum_{j\ge0}(j+1)^2 A^{j+1}\exp(-z\rho^{-j}).
\]
For $z\ge1$ this is at most $C e^{-z/2}$ by taking out that factor and bounding the remaining convergent series with $z=1$. The learner need not know the reference or the suite. On coverage, **every** consistent table of size at most $q$ is correct. This gives (3) without an extra $\log q$ from treating all test lengths equally.

For necessity at a short horizon, fix a letter $a$ and reset both machines to their starts on all other letters. One machine accepts trailing $a$-runs of length $q-1$ modulo $q$. The other accepts strictly positive multiples of $q-1$, using a separate start and then a $(q-1)$-cycle. Both have $q$ states. The first disagreement is at run length $2q-2$. Below that horizon all observable data agree. With the uniform prior on these two targets any learner fails at all-length identification with probability at least one half. Even without a cap, finite training cannot guarantee sure identification, because all episodes can be empty.

To get the source-dependent exponential base, follow a minimizing cycle of length $p$, repeating its ordinary letters from the beginning. The probability of its length-$l$ prefix is at most $C'\rho^l$. After the first $r_0$ letters the context is that of the periodic path, and the two incomplete portions cost only fixed factors. For all large $q$ put $m=p\lfloor(q-1)/p\rfloor\ge2p$. Use two automata that fall into a dead state on any discrepancy from this infinite periodic word.

* The first counts length modulo $m$, accepting residue $m-p$.
* The second accepts the positive multiples of $m-p$. It uses the $p$ transient positions $0,\ldots,p-1$ followed by a cycle of length $m-p$ starting at position $p$.

The letter expected at each position is well defined on these cycles since their lengths are multiples of $p$. Each machine uses $m+1\le q$ states including the dead state. Their first disagreement is at length $2(m-p)$, and every distinguishing word starts with that same prefix. Its probability is at most a constant times $\rho^{2q-2}$ since the lengths differ by at most a constant depending on $p$. For the finitely many smaller $q$, use the trailing-run pair with enlarged constants. If the one-episode distinguishing probability is $u$, the event of no distinction through $K$ episodes has probability $(1-u)^K$. On that event the two transcript laws agree even with adaptive actions. Thus the worst-case failure probability is at least $(1-u)^K/2$. Since $1-u\ge\eta$ from the empty word, $-\log(1-u)\le u/\eta$, proving (3).

## When the action controls information

There is no way to force a word in the source model. There are two natural stronger tests of exploration. In the first, choosing an action determines whether the agent learns the label. In the second, a training intervention can actually select a word. We keep their performance criteria separate.

### One-sided exploration with small actors

In this test the terminal reward for accepting is the membership bit and rejecting gives $1/2$ regardless of the label. Now a wrong answer costs $1/2$ in regret, and only acceptance reveals the bit. Episodes supply words chosen before the current private randomization, possibly based on the entire past, with a fixed unknown target. The same learner can be run with the original rewards by ignoring the label on rejection. Its original regret per wrong answer is then one. Preterminal behavior remains fixed. Put $D_q=q\log(2q)$. For fixed $A\ge2$ the worst-case minimax number of expected mistakes satisfies
\[
 \Theta_A\!\left(\min\left\{K,\sqrt{\frac{KD_q}{\log(e+K/D_q)}}\right\}\right)
 \quad\text{for }1\le K\le \exp(c D_q),\quad
 H\ge C\big(\log(2q)+\log(2K)\big), \tag{5}
\]
where $c>0$ is sufficiently small and $C$ sufficiently large. The lower bound uses prescribed words with a fixed target and the one-sided reward. The upper bound holds without either restriction on $K,H$. No lower bound in (5) is asserted for the two-sided reward or the exogenous iid law.

Maintain all $M$ tables as before, removing inconsistent tables only on a revealed label. Fix $\lambda\ge4$ and $p_0=4/(\lambda\log\lambda)\le1$. With probability $p_0$ deploy the constant accepting actor. Otherwise sample two independent uniform surviving tables, scan them side by side and accept exactly when **both** accept. If their positive fraction on the current word is $u$, the tasting probability is
\[
 p=p_0+(1-p_0)u^2.
\]
Thus the terminal decision requires only two copies of the layer and a Boolean head. The decision uses no count over all tables at the end of a word.

For a negative label,
\[
 p\le p_0+\lambda p[-\log(1-u)] .
\]
If $u\ge1/\lambda$ the log term covers $p$. Otherwise $p-p_0\le u^2\le u/\lambda\le\lambda p u$. For a positive label,
\[
 1-p\le \lambda p\log(1/u).
\]
Indeed if $u\le\sqrt{2/\lambda}$ the right side is at least $2\log(\lambda/2)/\log\lambda\ge1$. Otherwise $\lambda p\ge\lambda u^2\ge2$ and $1-p\le1-u^2\le-2\log u$. In both inequalities the log is evaluated only at a feasible label. Multiplication by $p$ gives the expected drop in log cardinality. Hence the expected mistake count is bounded by
\[
 Kp_0+\lambda\log M. \tag{6}
\]
This calculation uses the classical [finite-class apple-tasting rate](https://doi.org/10.1006/inco.2000.2870) as a benchmark. The two independent actors implement the decision without exposing a post-word version-space oracle to the deployed policy.

For bounded $K/D_q$ the trivial $K$ suffices. Otherwise take $\lambda=\sqrt{(K/D_q)/\log(e+K/D_q)}$, using the trivial bound until $\lambda\ge4$ and $\log\lambda$ is at least a fixed fraction of $\log(e+K/D_q)$. Since $\log M\le C_A D_q$, (6) proves the upper rate. For arbitrary alphabet size one may instead replace $D_q$ in this tuning by $\log M$, obtaining in particular $O(\sqrt{K\log M})$ expected mistakes. This gives polynomial-sample online exploration even with the one-sided observations.

### An addressable family of hard word lists

We prove the lower bound by showing what a $q$-state table can store. For integers $d,b\ge1$ and $l=\lceil\log_2(b+1)\rceil$ with $dl\le c_1 q\log(2q)$, there are $d$ groups of $b$ distinct binary words, each of length at most $C_1(\log(2q)+l)$, with the following property for all large $q$. Independently in each group we can accept exactly one chosen word or accept none. Behavior on words outside the list is immaterial here.

To construct the machine use $t=\lfloor(\log_2 q)/3\rfloor$ bits per memory cell. A complete binary addressing tree of depth $a=\lfloor\log_2(q/8)\rfloor$ uses less than $q/8$ internal states and has at least $q/16$ addresses. Its last edges enter a shared decoder state encoding the $t$ bits stored at that address. Use the root as the accepting state and return there on a successful comparison. On failure enter a rejecting sink.

* If $l\le t$, pack $\lfloor t/l\rfloor$ groups into one cell, encoding a number from zero to $b$ for each. Zero means no word. The test word consists of the address, a fixed-width within-cell group index and the $l$-bit proposal from one to $b$. The decoder reads the index and compares the proposal to the selected field.
* If $l>t$, store one padded code across $\lceil l/t\rceil$ cells. The test concatenates the respective address and $t$-bit proposal pairs, one per chunk. Each success returns to the root ready for the next pair. Success at the end requires every chunk to match.

The decoder can have a separate index tree for each of the $2^t$ payloads, followed by a chain comparing the designated field for each index. In the second case only one chain per payload is needed. Together these require $O(2^t(t+1)^2)=o(q)$ states. Unused addresses and invalid codes can reject. In both cases at most $1+2dl/t$ addresses are required, which fit for small $c_1$. Addresses and indices distinguish groups, and the proposals distinguish words. The length in the second case is at most $(1+l/t)(a+t)=O(l)$.

Present each word $b$ times. In each group choose the all-negative target with probability one half, and otherwise make one uniformly chosen word positive. For any learner, fix its tape and the targets in the other groups. On the all-negative path for this group, let $Q$ be the number of its distinct words ever accepted by the learner. The cost in mistakes is at least $Q$. For each of the other $b-Q$ possible positive words the observed history is identical, including visits to other groups, and the learner misses all $b$ occurrences. The mean is at least $Q/2+(b-Q)/2=b/2$. Sum over groups to get a fixed target giving at least $db/2$ expected mistakes.

For clarity let $Z=\log(e+K/D_q)$ and take $d=\lfloor u\min(K,D_q/Z)\rfloor$ for a small absolute $u>0$, $b=\lfloor\sqrt{K/d}\rfloor$. When the quantity before flooring is at least two, $db^2\le K$ and
\[
 l\le C_2(1+\log(1/u)) Z,\qquad dl\le C_2 u(1+\log(1/u))D_q.
\]
Indeed $K/d\le(2/u)\max(1,KZ/D_q)$ and $\log Z\le Z$. Choose $u$ first to meet the storage bound. For all sufficiently large $q$, a sufficiently small $c$ in (5) ensures $D_q/Z\ge2/u$ throughout the stated range. The excluded bounded values of $K$ or bounded $q$ in that range are covered by a fair choice of two constant languages on the first word. Extra episodes can repeat the final test after the lower bound has accrued. Finally $db\ge\sqrt{Kd}/2$, proving (5).

### Choosing entire words for training

Suppose finally that an intervention can present any chosen word and obtain its label via a terminal action. This is a membership query, outside Appendix B.1. Exponential query bounds go back to [Angluin](https://www.sciencedirect.com/science/article/pii/S0019995881900905). We include a comparison with (3), making the horizon of every query explicit. For fixed $A\ge2$ and $q\ge2$, order $A^q$ membership queries are necessary and sufficient for exact identification with success probability at least $3/4$. The upper bound is deterministic and uses only words of length at most $2q-2$.

For the lower bound consider the empty language and the $A^{q-2}$ singleton languages accepting one length-$(q-2)$ word. Each requires at most $q$ states. Against the equal mixture of empty and a uniformly selected singleton, a deterministic learner making $N$ queries sees the empty transcript on the empty language and on every singleton missed along that transcript. It can correctly name at most one of these indistinguishable possibilities. Its success is at most $1/2+N/(2A^{q-2})$. Averaging the tape gives the claim.

For the upper bound maintain a prefix-closed list $S$ of accesses and a list $E$ of suffixes, initially each containing just the empty word. Require distinct true output rows on $E$ for all $s\in S$. Write $r=|S|$ and maintain $|E|\le r$ and maximum suffix length at most $q-2$. This invariant is true at initialization. Each pass either finishes or increases $r$, hence there are at most $q$ passes.

Check every one-letter extension $sa$ on $E$. If its row is new, append that access and restart. Otherwise define transitions of an $r$-state hypothesis from $s$ by the unique matching row in $S$, with the empty word as start. The output at $s$ is the true label of $s$. This hypothesis reaches each access state by its own word by prefix closure. First check that its output from each state $s$ on each $e\in E$ agrees with the true label of $se$. If all agree, the hypothesis is minimal. For $r\ge2$ form its distinguishing suffixes $W$ as in (4) and check (4), using these accesses. If $r=1$ check all words of length at most $q-1$. Agreement finishes the algorithm by conformance.

Any failed check after defining transitions gives a state $s$ and a continuation $v$ of length at most $q-1$ on which the hypothesis output from $s$ differs from the true label of $sv$. This follows from $|e|\le q-2$ and $(q-r+1)+(r-2)=q-1$ in the suite. Follow the hypothetical path from $s$ along $v$. At each position evaluate the true label of the current access followed by the remaining suffix. The initial and final bits differ. Across some letter $a$ from access $s'$ to $s''$, the true labels of $s'a u$ and $s''u$ differ for the remaining word $u$ of length at most $q-2$. The two prefixes agree on $E$ by the definition of the hypothesis. Thus $s'a$ is new and adding it to $S$ and $u$ to $E$ restores all invariants. A restart with an extra distinct row is impossible once $r=q$.

Every query has length at most $2q-2$, since current accesses have length at most $r-1$, extension tests use at most $r+q-2$ letters and the path checks use at most $r-1+q-1$. Aside from polynomial overhead per pass, the suite costs $O_A(r^2 A^{q-r+1})$ at size $r$. The sum is $O_A(A^q)$ by geometric convergence. In the unary case one can instead query all lengths through $2q-2$, giving order $q$, also necessary by considering singleton lengths through $q-2$.

The two protocols illustrate different restrictions. A controller with membership queries can choose which rare words to test, but cannot avoid an exponential search in general. In the original POMDP it may experience a much longer waiting time for a separating word, yet it can incur small cumulative regret while waiting. None of the identification bounds require the agent to see the automaton state during training.
