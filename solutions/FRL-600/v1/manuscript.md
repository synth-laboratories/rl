# Random subsets of improving actions can take superpolynomial time

## 1. Result

In a discounted Markov decision process, evaluate the current policy exactly. With two available actions, at each improvable state there is exactly one strict improvement. Change the actions on a uniformly random **nonempty subset** of these states, then evaluate again. Stop when there are no improvements. Let $T$ count policy changes, with a simultaneous change counting once.

**Theorem 1.** There are absolute constants $a,b>0$ such that for all sufficiently large $N$ there is a two-action, $N$-state discounted Markov decision process and a starting policy with
\[
            \Pr\{T\ge \exp(a\sqrt N)\}\ge 1-\exp(-b\sqrt N).
 \tag{1}
\]
In particular the worst-case expectation has no polynomial upper bound in $N$. Rewards can lie in $[0,1]$, all action comparisons can be strict under every deterministic policy, and the rational encoding length is polynomial. The examples can have at most three successors per state-action pair. Alternatively they can have strictly positive transition probabilities throughout.

The discount varies. In the construction with $d$ binary digits,
\[
    N=\Theta(d^2),\qquad H=\frac1{1-\gamma}=\Theta(d\,2^d),
    \qquad \Pr\{T\ge cH\}\ge 1-\exp(-\Omega(d))
 \tag{2}
\]
for a numerical $c>0$. This gives a lower bound linear in the effective horizon with only $O(\log^2 H)$ states. We do not determine the best possible exponent in (1).

[Mansour and Singh, §5](https://arxiv.org/pdf/1301.6718v1#page=5) allow the empty subset in their analysis. Their binary upper bound in [Theorem 11](https://arxiv.org/pdf/1301.6718v1#page=6) is exponential with a reduced exponent. Their [conclusion](https://arxiv.org/pdf/1301.6718v1#page=8) emphasizes the gap in lower bounds. [Taraviya and Kalyanakrishnan](https://proceedings.mlr.press/v115/taraviya20a/taraviya20a.pdf#page=4) specify the uniform nonempty rule and give a [linear lower bound](https://proceedings.mlr.press/v115/taraviya20a/taraviya20a.pdf#page=8). Sampling a single pivot has a different distribution.

There is substantial precedent for a negative answer. [Friedmann's dissertation, §4.7.3](https://edoc.ub.uni-muenchen.de/13294/1/Friedmann_Oliver.pdf#page=204) gives exactly the nonempty law by conditioning the binomial subset size to be positive. [Theorem 4.78](https://edoc.ub.uni-muenchen.de/13294/1/Friedmann_Oliver.pdf#page=205) states a lower bound for oblivious randomized rules including Switch-Half in the framework of infinitary payoff games, which [includes Markov decision processes](https://edoc.ub.uni-muenchen.de/13294/1/Friedmann_Oliver.pdf#page=79). The [corresponding discussion by Friedmann, Hansen and Zwick](https://oliverfriedmann.com/downloads/papers/random_edge_lower_bound.pdf#page=19) focuses on two-player games. The dissertation also gives the [discounted transfer for Random-Edge](https://edoc.ub.uni-muenchen.de/13294/1/Friedmann_Oliver.pdf#page=199) and [Table 4.5](https://edoc.ub.uni-muenchen.de/13294/1/Friedmann_Oliver.pdf#page=113) records a fourth-root exponent for Switch-Half. We make no claim of priority for superpolynomial growth. We give a direct discounted construction with a square-root exponent, explicit control of the discount and a tail estimate that counts changes.

### What has to survive randomization

The use of counters and delayed improvements goes back to earlier lower bounds, including [Fearnley](https://arxiv.org/pdf/1003.3418). In particular [Zhong and Ye, Theorem 2.1](https://arxiv.org/pdf/2609.40147v3#page=3) already give an exponential binary **Howard** lower bound with deterministic transitions. Their [five updates](https://arxiv.org/pdf/2609.40147v3#page=8) use two copies of a binary encoding and simultaneous greedy decisions. Requiring a long sequence of prescribed simultaneous updates would give very little probability. We use stochastic transitions and two registers which take turns writing. The newly written register is held while the other is prepared. The register holding $n-1$ is rewritten to $n+1$ using the one holding $n$. A write has room for arbitrary orders, including many repeated failures to take available improvements.

Two features of the construction make this possible.

* A list of states each choosing between continuing and taking its own alternative has a fast reset and a slow passage in the other direction. When the alternatives increase strictly down the list and dominate the input, every state can reset independently. When the input overtakes all alternatives, it has to pass through the reset list one switch at a time.
* The alternatives on a digit list are convex combinations of two **shared scalar values**. First they decrease down the list. This prepares the whole list in parallel. A change to one of the two scalars then reverses the ordering just on the lists that should store zero. On a subsequent increase of the input, lists storing one transmit immediately after their first switch. Lists storing zero can transmit only after a long sequence of switches. The common scalar is held back during this last change so that a list storing one cannot be reset by a premature increase of its alternatives.

A further list prevents closing the feedback loop during a partial write.

## 2. Representation and timing

### Affine rows

We first specify equations. A state has two affine rows $b+\sum_t p_t v_t$, with nonnegative coefficients of sum at most one. The notation $\max(f,g)$ specifies **two actions**. At policy evaluation the state has the value of its selected row, even if that row is inferior. A marked state switches if the other row has strictly larger value at this evaluation. All comparisons in one tick use the same evaluation. A single affine formula can also be used as a wire with no choice, evaluated without waiting for a mark.

All rows below have sum one or $r<1$. Following only sum-one rows is acyclic. Section 7 implements these equations by a standard discounted process and accounts for the discount and bit lengths. In particular every policy has a unique evaluation. At each tick the new values are componentwise at least the old ones, by the policy improvement inequality. Equivalently, after the positive rescaling in §7, the new evaluation map sends the old values above themselves and iteration converges to its fixed point.

### Schedules

Give every state a fresh independent fair mark at each tick. At the current nonoptimal policy, deleting ticks with no change gives exactly the uniform nonempty rule. Indeed, every subset of $s$ improving states has probability $2^{-s}$, and trials repeat at the same policy until a nonempty subset occurs. We count changes even when proving the result using ticks. We may keep marking after termination with the policy fixed.

Use integers $d\ge3$ and $m=64(d+64)$. A block of $k$ ticks starting at time $t$ means decisions based on the policies at $t,\ldots,t+k-1$, with the last result available at $t+k$. We will need only the following two properties over a specified finite time.

1. Every state receives a mark in every block of $m$ ticks.
2. On specified lists of $\ell$ distinct states there are marks in list order at strictly increasing ticks in every block of $m+4\ell$ ticks. These lists will be individual delay lines and paths through binary trees.

All delay lengths below are numbers of states. They are chosen for separation, with no attempt to minimize constants. A decision can advance only one step down a list at a tick if all as yet unreached states prefer to stay in their current alternatives. Conversely the second property suffices to propagate an improvement that becomes permanent, without any assumption about how many other actions switch. The lists to which property 2 applies are fixed by the construction before the sampling. We impose the properties for **all** starting times in range, so there is no conditioning on a lucky start.

## 3. Two registers

Put
\[
 M=2^d-1,\qquad e=1/256,\qquad r=M/(M+e),\qquad \eta=1-r.
\]
In particular $re/M=\eta$ and $0\le x-rx<e$ for $0\le x\le M$.

The two registers have roots $X$ and $Y$. Give **each** register the following states, displayed for $X$ with the roles interchanged for $Y$. All internal states belong just to that register. We use the state names also for their values. For lists a subscript zero denotes the input. A forward action selects the preceding entry. The other action is called local. A list is reset if all its actions are local. Write the symbol without a subscript for the final entry, except for $K$, whose final entry is $X$.

| List | Length | Role |
| --- | ---: | --- |
| $V^u$ for each literal $u$ | $5m$ | Supply the comparison for the new digit |
| $Q$ | $32m$ | Separate the two possible digit values |
| $D$ | $140m$ | Raise the root a second time |
| $Z$ | $2m$ | Delay the common input to the local digit rows |
| $K$ | $650m$ | Close the cycle |
| $C^u$ for each literal $u$ | $7000m$ | Store the result |

### Reading the other register

A literal $u=(i,t)$ means that bit $i$ equals $t$, for $0\le i<d$ and $t\in\{0,1\}$. The least significant bit has index zero. There is a list for each of the $2d$ literals. A complete register of value $n$ has endpoint $n+e$ on each true literal and $n$ on each false one. Let $Y^u$ denote the endpoint of $C^u$ in the other register.

To write literal $(i,t)$ form the following family $\mathcal J_u$ of nonempty conjunctions of input literals.
* One conjunction contains $(i,1-t)$ and every $(j,1)$ with $j<i$.
* For each $j<i$ there is a conjunction containing $(i,t)$ and $(j,0)$.

Their disjunction tests exactly the desired literal after adding one. The first case is a carry into position $i$, including the unconditional carry at position zero. The other cases preserve the bit. For each such conjunction $J$ use the affine formula
\[
       A_J=\frac r{|J|}\sum_{v\in J} Y^v
           -\frac18-re\left(1-\frac1{2d}\right).
 \tag{3}
\]
The input $V^u_0$ is a binary maximum tree on these formulas, with depth at most $d$, or just the formula when there is only one. Its internal vertices are decision states. Even while the tree is unsettled the selected value is some leaf value.

If $Y$ holds $n$, set $h=rn$ and $q=h-1/8$. All leaves lie in $[q-e,q+e]$. A true conjunction gives $q+re/(2d)$ and a false one gives at most $q-re/(2d)$. For the latter statement use $|J|\le d$. During any interval in which these endpoints of $Y$ are fixed, the correct maximum is present at every tree root after at most $5m$ ticks under the schedule conditions. Indeed, follow marks from a maximizing leaf upwards. A vertex already holding a maximum cannot lose the maximum value. Property 2 is imposed for every leaf path, so this argument works for any input. Nothing depends on which maximizing action is retained at a tie.

### First three lists and the bridge

For a length $\ell$ and constant $a$ use the list
\[
        W_j=\max\left(W_{j-1},\ rX-a+\frac{j}{128\ell}\right),
        \qquad 1\le j\le\ell.
 \tag{4}
\]
Use this definition for $V^u,Q,D$ with the following inputs and offsets.
\[
\begin{array}{c|c|c}
 W&W_0&a\\ \hline
 V^u&\text{tree from (3)}&7/64\\
 Q&rY-1/8&7/64\\
 D&rY-1/16&1/32
\end{array}
\]
One more decision state, the bridge, has rows
\[
                   R=\max(rY-1/4,D).
 \tag{5}
\]
For a fixed source $Y=n$ we use the names
\[
                B=h-1/4,\qquad q=h-1/8,\qquad P=h-1/16.
\]
They are respectively the early bridge offer, the value for testing, and the late bridge offer. At no point do we take a maximum across unselected actions during evaluation.

### Digit storage

For $z=2m$ let
\[
        Z_0=X,\qquad
        Z_j=\max\left(Z_{j-1},Q-\frac{z-j}{64z}\right).
 \tag{6}
\]
For $L=7000m$ use
\[
\begin{split}
        C^u_0&=X+e,\qquad
        F^u_j=\frac jL Z+\left(1-\frac jL\right)V^u,\\
        C^u_j&=\max(C^u_{j-1}, F^u_j),\qquad 1\le j\le L.
\end{split}
 \tag{7}
\]
In particular $F^u_L=Z$, independent of $V^u$. Only the final entries are read by the other register and by the cycle.

### Feedback

For $k=650m$ define
\[
      K_0=\frac rM\sum_{i=0}^{d-1}2^i C^{(i,1)}_L,\qquad
      K_j=\max\left(K_{j-1},R-\eta\frac{k-j}{4k}\right),
      \qquad X=K_k.
 \tag{8}
\]
The root is the last decision state itself. In a policy with all of $K$ forward and with endpoint values $X+e$ or $X$ according to a binary string of value $b$, this equation is $X=rX+\eta b$. Thus $X=b$. If $K$ has any local action, the last such action instead gives $X$ directly from $R$ within the interval $[R-\eta/4,R]$. During the write we use both cases, including policies with only part of the list forward.

This finishes the specification. In particular there is no special rule for choosing states or controlling the updates.

## 4. How the lists work

Write a list as $W_j=\max(W_{j-1},f_j)$. At any evaluation, $W_j$ is the input or $f_i$ for the last local choice $i\le j$.

**Increasing alternatives.** Suppose $f_1<\cdots<f_\ell$ at every evaluation in an interval. If $W_0<f_1$, every position strictly prefers local, regardless of the positions that are currently forward. One block of $m$ ticks resets them all if this inequality persists. If $W_0>f_\ell$, the position just after a forward prefix strictly prefers forward. Every position beyond that next position strictly prefers local if the prefix ends with a local action immediately after it. Indeed its predecessor can only have value $f_i$ for $i$ strictly smaller than its own index. An existing forward prefix persists. From reset, there is exactly a forward prefix and a local suffix, and the length of the prefix increases by at most one per tick. From any starting policy the whole list becomes forward within $m+4\ell$ ticks if property 2 applies and the inequality persists.

Two useful consequences hold even when the comparison of $W_0$ to the alternatives varies. If there is a local suffix following position $j$ (positions $j+1,\ldots,\ell$ are local), all but possibly its first position stay local in the next update. From reset it takes at least $\ell$ **changes** to reach an all-forward policy on the list. These facts need only strict ordering of the alternatives at each evaluation. In particular, a large simultaneous increase of all the local values need not cost any of this protection.

**Decreasing alternatives.** Let $f_1>\cdots>f_\ell$ be constant with $W_0<f_1$ constant. After $m$ ticks, position one is local and every position has value at least its own $f_j$. For the latter assertion, when the position is marked it takes a row worth at least $f_j$ and policy improvement preserves that bound. Now each position $j\ge2$ strictly prefers forward since its predecessor is worth at least $f_{j-1}>f_j$. Within another $m$ ticks all those positions are forward. The resulting pattern persists as long as the ordering and the comparison at position one persist. If the input then rises above all alternatives, only position one needs to change. It suffices to keep the decreasing order until that position changes and to keep the input above all alternatives thereafter.

These arguments allow arbitrary tie resolution in the sense that a marked state may also change between equal rows. This will be useful for removing degeneracies. Only strict comparisons are used to force or forbid a particular action.

## 5. One increment

Say a register displays $b$ with allowance $a$ if the following policy conditions hold.

* All of $K,Z$ are forward.
* For each true literal of $b$, all of $C^u$ is forward.
* For each false literal, $C^u_j$ is local for every $j>a$, where $a<L$.

This suffices to give root $b$ and exactly the stated endpoints. Indeed $Z=X$ and a local final digit entry gives $X$ by (7). Then (8) determines the root. These values are independent of the rest of the policy. We call a display prepared if $D,Q$ and all $V^u$ are reset as well.

**Increment lemma.** Assume $1\le n<M$. At time zero let $Y$ display $n$ with allowance $3200m$ and $X$ have a prepared display of $n-1$ with allowance $6400m$. All unspecified actions may be arbitrary. Under the two schedule properties, at some time $\tau$ with
\[
                      140m\le \tau\le 3200m
\]
the new register $X$ displays $n+1$ with allowance $3200m$, and $Y$ has a prepared display of $n$ with allowance $6400m$. At least $140m$ policy changes have occurred.

We give the argument in detail. Times in this proof are relative to its starting policy. The source will remain at $n$ throughout the write. The following bounds explain how to check this while evaluating both registers in the same process.

### Holding a display

Suppose the root of a displayed register is $n$. If the other root is at most $n$ and each of its digit endpoints is at most $n+e$, then every input in (4) for the displayed register is **strictly below its first local row**. For (3) even the coarse bound $rn-1/8+e<rn-7/64$ suffices. For $D$ use $rn-1/16<rn-1/32$. Consequently $V^u,Q,D$ take their local actions as soon as marked, and in any of their policies $V^u,Q<n$ and $D<n$. Also $R<n$, so all of the forward $K$ rows are strictly preferred. All of $Z$ remains forward. Each list storing a one remains forward since $X+e$ (with $X$ here denoting the displayed root) exceeds every alternative. Each list storing a zero has strictly increasing alternatives as $V^u<Z$. Its local suffix can shrink by at most one per tick. Thus a display is held for the required time by increasing the allowance by one each tick, and becomes prepared within $m$ ticks.

In applying this argument to $Y$, the needed bounds on $X$ up to the last change will follow from the write itself. There is no simultaneous fixed-point assumption here. At a given policy the display pattern in $Y$ fixes its root and endpoints by (8) alone. These are all the inputs to $X$ from $Y$. We can evaluate $X$ first with those inputs, and then evaluate the remaining states of $Y$. As long as $X\le n$, every $X$ digit endpoint is at most $n+e$. In fact all selected values of $Q,V^u$ in $X$ are at most $n$, by (3)–(4), and $Z\le n$ by (6). Thus (7) gives the bound. This verifies the holding condition for **the next update**. It also suffices for the last update that closes the new cycle, even though the new root will then exceed $n$. In the following argument the initial allowance in $Y$ plus $3200m$ is still less than $L$.

### The old cycle opens

Until time $5m$ the ends of the reset lists in (4) cannot yet transmit their inputs, since their local alternatives strictly increase. In particular their endpoints before that time are at most their last local values. With $X\ge0$, all three types have endpoints strictly below $X$. Hence $Z$ remains forward, the true digit lists stay forward and the old zero lists retain their final local entries. The old root is nonnegative by policy improvement. In fact throughout this opening interval the endpoints in $X$ read $X+e$ or $X$ according to $n-1$ and
\[
              K_0=rX+\eta(n-1).
 \tag{9}
\]
Initially $X=n-1$. While $R$ selects the end of $D$, this is below $X$, $K$ stays forward, and the other offer $B$ exceeds $n-1$. Within $m$ ticks $R$ selects $B$ unless already there. It stays there while $D$ is below $B$.

Once $R=B$, if all of $K$ is forward the root is $n-1$, and otherwise $X\in[B-\eta/4,B]$. In either case $X\le B$ and
\[
       K_0\le B-\eta(B-(n-1))<B-\eta/4,
       \qquad B-(n-1)>3/4-e.
\]
Every $K$ position therefore strictly prefers local. This calculation still holds if some of them have already reset, including the last position. Within a second block of $m$ ticks they have all reset and $X=B$. In particular no jump above $n$ has occurred. The old suffix length suffices since $6400m+5m<L$.

From this reset it takes at least $650m$ further ticks before the last $K$ position could be forward. This gives $X=R$ through all the preparation below, whatever the transient values of the digit lists. In using this conclusion we only need that the reset has occurred by $2m$ and that the last position is still local for times less than $650m$.

### Three timed inputs

While $X=R$ and the early offer is selected, $X=B$. The end of $D$ is below $X$ until it transmits $P$. When $P$ reaches the end, the bridge strictly prefers $P$ and after switching keeps it, with $X=P$. Indeed for either root value, $P$ exceeds every local $D$ row. This argument also applies just before the early choice because $X\le B$ there. Thus through the preparation the only possible transition of the root after reaching $B$ is to $P$, which is still less than $n$. In the remainder of the proof, until the cycle closes, these two root values make the following estimates valid.
\[
\begin{split}
   rX-7/64+j/(128\ell)&\le P-13/128 < q-e,\\
   rX-1/32+j/(128\ell)&<P .
\end{split}
 \tag{10}
\]
In particular all selected inputs to the $V^u$ lists, even before the trees finish, dominate all their local rows. The same bounds hold earlier at $X\le B$.

The times are as follows. Property 2 applies to every $V^u,Q,D,Z,K$ list in each register as well as the tree paths.
* By $5m$ the trees give their exact maxima. By $26m=5m+(m+4\cdot5m)$ all $V^u$ are forward and their outputs have the correct strict signs about $q$. They stay so while writing.
* $Q$ delivers $q$ no sooner than $32m$ and by $129m$. In fact until it is through, its output is at most its last local row and is below $X$.
* $D$ delivers $P$ no sooner than $140m$ and by $561m$. The bridge switches to it at a time $s$ with $140m\le s\le562m$. Each of the $140m$ forward advances in $D$ from reset requires a separate policy change. The early offer has been selected long before $D$ can finish.

Each upper deadline follows by ordered marks and each lower deadline by the strict ordering of the local rows. In particular no deadline requires the different lists to finish at the same time.

### Preparing all digits before testing

Throughout $[26m,32m)$ the root is $B$ and $Z=B$ because $Q$ is still below $X$. All $V^u$ are constant and at least $q-e>B+e$. The alternatives in (7) strictly decrease with $j$. Also
\[
       F^u_1\ge B+(1-1/L)(1/8-e)>B+e=C^u_0.
\]
By $28m$ the decreasing-alternative argument has put **every** digit list into the same policy, local at one and forward everywhere else. This includes all lists that previously stored true literals. It remains so until the test.

Upon delivery of $q$ the alternatives in (6) are strictly increasing and all greater than $B$. Within $m$ ticks all of $Z$ is local. Its endpoint is then $q$, and it stays there until release. During this change $Z$ stays between $B$ and $q$. For a true output literal $V^u>q$, the alternatives in (7) keep decreasing and the first stays above $B+e$. This list stays prepared. For a false output literal $V^u<q$, once $Z=q$ the alternatives strictly increase, all above $B+e$. Within another $m$ ticks that whole digit list is local. Thus by $131m$ all lists have the desired policy patterns and keep them through time $s$. All comparisons here concern the literals of **$n+1$**.

### Releasing the digits

At time $s$ the new input to (7) is $P+e$, which exceeds even $q+e$. The ordering of its local rows still uses $Z=q$. All entries of $Z$ were local. Its input is now $P$ above all its alternatives, so $Z$ keeps output $q$ for at least $2m$ ticks and delivers $P$ within $9m$ ticks. A list for a true output has its first entry marked within $m$ ticks, strictly preferring forward. Until this mark every later entry still prefers forward by decreasing order. Afterwards the whole list remains forward since its input dominates all alternatives even at $Z=P$. Without the delay in (6), some of the later entries could instead reset before the first mark.

For a false output $V^u<q\le Z$ and the alternatives keep increasing strictly. Starting with the entirely local list, the local suffix can shorten by at most one per tick. In particular its last entry is still local at all times of interest. As soon as $Z$ is through, this entry is worth exactly $X=P$. Therefore by $571m$ all endpoints are correct relative to $X=P$ and all $Z$ entries are forward. $K$ cannot have finished yet.

### Closing the cycle and exchanging roles

Now $K_0=rP+\eta(n+1)>P$, above every local row in (8). The local suffix bound sufficed through $571m$. Beyond this point the policy in the interior of $K$ can be arbitrary. As long as some local action remains in $K$ and $R$ still selects the fully forward $D$, evaluation gives $X\le P$ by (8). Policy improvement gives $X\ge P$ since it reached $P$ at time $s$. Thus $X=P$. This verifies by induction that the rows in (4)–(6) supplying $R$ and $Z$ stay forward on their respective lists with $R$ selecting $D$, by (10) and $P>q$. The true digit lists remain forward and the false digit lists keep local final entries for the duration in question. Thus $K_0$ continues to exceed all the local rows. Ordered marks propagate through $K$ in at most $2601m$ further ticks.

At the first time $\tau$ all of $K$ is forward after its reset, the digit actions and the forward $Z$ actions still have the asserted form, since their decisions used the preceding policy. Equation (8) gives $X=n+1$ exactly. The time is at most $3172m<3200m$. The new zero lists have lost at most $3200m$ positions of their local suffixes since release. The old source has increased its allowance by at most $3200m$ and was prepared during its first $m$ ticks. This proves the increment lemma.

## 6. Counting changes

Initialize $X$ to display zero and $Y$ to display one, both with allowance zero and both prepared. For instance choose the first leaf in each tree and the early offer at each bridge. These are legitimate action choices even if some displayed alternatives are already better.

Apply the increment lemma for $n=1,\ldots,M-1$, interchanging the two register names after each increment. Up to time
\[
             t_* = 3200m\,2^d
\]
the schedule conditions suffice. In each increment $D$ on the receiving side begins reset and has to transmit $P$. Even if every other switch in the system occurs on ticks already counted, there are at least
\[
                   140m\,(2^d-2)
 \tag{11}
\]
different ticks with policy changes. Thus the lower bound also holds on the chain with empty updates deleted.

For a fixed start and a list of $\ell$ states watch for the next required mark at each tick. Until completion this is a fresh fair trial, and we can append fair trials afterwards. Failure to see the list in order within $m+4\ell$ ticks has probability at most $\exp(-(m+4\ell)/16)$ by the multiplicative Chernoff bound at half the mean. Failure of property 1 at a specified state and start has probability $2^{-m}$. There are $O(dm+d^2)$ states and lists including all leaf paths. A union bound over these and all starts through $t_*$ costs at most
\[
          O\big((dm+d^2)m\,2^d\big)\exp(-m/16)
                       =\exp(-\Omega(d)).
\]
The table lengths and the two literal lists per bit give $\Theta(d^2)$ states. The implementation below keeps this order. This proves the probability assertion. For any sufficiently large prescribed $N$ take $d=\lfloor\sqrt{N/C}\rfloor$ for a sufficiently large constant $C$ and pad with uncoupled states initialized at their better action. The number of states needed before padding is still $\Theta(N)$.

### Single switches, simultaneous switches and rules in between

**Theorem 2.** The same bounds hold on one family for every rule which, conditional on the past, changes a nonempty subset and gives all currently improving states the same marginal probability of selection. More generally the ratio of the largest to the smallest such probability can be bounded by any fixed $b\ge1$, with constants and family depending only on $b$.

The equal-marginal case includes Howard's simultaneous rule, uniformly choosing a single improvement, and uniformly choosing any prescribed number among the available improvements. The number can depend on the history. The family for $b=1$ is exactly the one above. We give a proof because a bound for single switches by itself need not pass to simultaneous changes.

Let $N$ be the actual number of states and $p_{\max}$ the largest selection probability at an update. It is at least $1/N$ since every update is nonempty. Insert waits as follows. In each trial advance the algorithm with probability $1/(2Np_{\max})$, otherwise leave it and its history unchanged. At advance draw from the conditional update distribution. The marked improving states are precisely the selected ones. Give all remaining nonimproving states auxiliary marks with probability $1/(2N)$, including after termination. In this enlarged probability space the original update chain is preserved, and each conditional marginal per trial is in
\[
                            [1/(2bN),\,1/(2N)].
\]
These bounds also apply to the next requested state when watching for ordered marks along a fixed path. They require no independence among the states. If working after the strict perturbation in §7, use the improving states of the perturbed process. In the original equations the only additional freedom then needed is how to take ties.

Take $v=\lceil4b\rceil$, $m=16v(d+64)$. Measure time in units of $N$ trials, starting a block at any individual trial. Use the following schedule requirements.
1. Each state receives a mark within $m$ units.
2. The specified ordered lists of length $\ell$ receive ordered marks within $m+v\ell$ units.
3. No contiguous segment of length $\ell\ge m$ of a single list in the table receives marks in order at distinct trials within $\ell$ units.

For a fixed block and list the next requested mark has conditional probability in the given interval at every trial. One can couple to independent lower or upper Bernoulli trials by splitting a fresh uniform variable at this conditional probability and then drawing the rest of the marks conditionally. The lower comparison for requirement 2 has mean $(m+v\ell)/(2b)\ge 2\ell$, so failure has probability at most $\exp(-m/(16b))$. For requirement 3 the upper comparison has mean $\ell/2$, giving failure probability at most $\exp(-\ell/6)$. The first requirement fails with probability at most $\exp(-m/(2b))$. Even with all contiguous segments and all trial starts in the argument below, the union costs only a polynomial in $d$ times $2^d$ for fixed $b$. Thus the requirements hold with probability $1-\exp(-\Omega(d))$.

For clarity, the following details give the transfer of the increment lemma. A local suffix cannot lose $j$ positions without marks in order on its first $j$ positions, because each position after the first is protected until its predecessor changes. While all alternatives are strictly increasing this holds regardless of any shortening of a forward prefix. Requirement 3 now gives the lower time bounds for transmission and the suffix bounds in place of counting individual ticks. Every list traversed from reset still costs at least its length in **actual changes**.

In units of $m$ states keep lengths $5,2$ for $V^u,Z$ and set
\[
  q'=6v+8,\quad d'=vq'+12,\quad k'=vd'+2v+82,\quad
  t'=vk'+vd'+2v+32 .
\]
Use $q',d',k'$ as the lengths in these units for $Q,D,K$, and digit length $(2t'+600)m$. In time units of $N$ trials, the trees finish by $(v+1)m$ and $V^u$ by $(6v+2)m$, leaving six blocks of length $m$ before $Q$ can be through. The test lists are ready by $(vq'+3)m$, before $D$. Release and propagation through $Z$ finish by $(vd'+2v+3)m$, before $K$ can be through. Its propagation costs at most another $(vk'+1)m$ units, within $t'm$. The source and receiver have initial allowances $t'm$ and $2t'm$. During the first $5m$ units of the write the receiver loses at most $5m$ additional positions of any old local suffix. The source loses at most $t'm$ positions throughout the write and each newly prepared zero loses at most $t'm$ positions after release. All uses of requirement 3 therefore have segment length at least $m$. These bounds apply from arbitrary trial starts, with no alignment of the two registers' updates. The lemma now gives $d'm$ changes per increment. For $b=1$ the constants reduce to those in §§2–5.

### Comparison with Random-Edge

For a single uniform switch, earlier work already gives this **power** in a closely related setting. [Friedmann, Hansen and Zwick](https://oliverfriedmann.com/downloads/papers/random_edge_lower_bound.pdf#page=4) use a counter in a Markov decision process to prove a lower bound for Random-Edge on linear programs. [Hedblom, Theorem 5.15](https://www.diva-portal.org/smash/get/diva2:1806023/FULLTEXT01.pdf#page=41) states the $\exp(\Omega(\sqrt N))$ lower bound there, also via single random improving switches. The [construction and delay analysis](https://www.diva-portal.org/smash/get/diva2:1806023/FULLTEXT01.pdf#page=23) already use a fast and a slow way to change decisions. We make no claim to the first such rate for a single pivot. Here the comparison of ordered mark times works on a common binary discounted family even for arbitrary dependence among selections in the same update, under the marginal ratio condition.

To see the single-switch implication directly, use nonnegative state-action flows with balance equations
\[
        \sum_a x_{sa}-\gamma\sum_{t,a}P(s\mid t,a)x_{ta}=1
\]
and maximize total reward. One action per state gives an invertible basis with strictly positive basic flows by the geometric series. Every feasible basis has this form since every state needs positive outflow. With two actions, each choice of one entering nonbasic variable gives the adjacent basis changing just that state. Indeed all other states must retain their variables and the entering variable has positive step length. There are no rays since total flow is fixed. Reduced costs are the one-step advantages by the basis dual equations. Thus the strict instance gives the same walk for Random-Edge. The other subset rules in Theorem 2 may change many coordinates per update.

## 7. Ordinary discounted transitions

Here we compile the affine rows to a single discount factor without relying on real-valued input of unbounded precision. The variable of a wire can be kept as a state with a single prescribed row. Give it a second row with the same transitions and a reward one unit smaller and start with its prescribed action. Such a state never changes. Use this convention also for the zero sink below. Averages in (3) and (8) can be computed through binary trees of fixed weighted averages. Split the positive weights according to their subtotals, applying the factor $r$ at the root of the average and adding any constant there. Use an explicit node at that root even for a single term. These trees cost $O(d^2)$ extra states in total. For each bit and each output literal only one conjunction has length as large as $i+1$ and each other conjunction has length two. These wires leave the policy dynamics at decision states exactly as before.

All coefficient sums are now either one or $r$. A dependency edge of a unit row goes from that state to one of its successors of positive coefficient. The graph of these edges has no directed cycle. Indeed a dependency out of (8) goes to an earlier position or the bridge. The average at position zero loses mass. From the bridge we can reach the $D$ list by unit edges but its local rows and its initial input lose mass. From (7) we can reach earlier positions, $X$, (6), or a list of type (4). From (6) we reach earlier positions, the root or $Q$. The trees feeding $V^u$ stop at the lossy formulas (3). The interior of a tree of fixed averages only points downwards to its leaves, and one cannot enter its interior from the root by unit edges. This description also gives maximum path length $O(m+d)$ since only a bounded number of lists in sequence can occur. In particular take $J$ to be the maximum path length, in edges, and $j_s$ the maximum length starting at state $s$. Then $J=\Theta(m+d)$.

Put
\[
           \xi=\frac{\eta}{4(J+1)},\qquad
           \gamma=1-\xi,\qquad a_s=1-2\xi j_s .
\]
For row $b+\sum_t p_t v_t$ give the immediate reward $a_s b$ and transition probabilities
\[
                 P_{st}=\frac{a_s p_t}{\gamma a_t},
 \tag{12}
\]
putting the leftover probability on a zero-valued absorbing state. For a unit row, $a_s\le a_t-2\xi<\gamma a_t$ at every successor. For a lossy row, $a_s\le1$ and $\gamma a_t\ge(1-\xi)(1-2J\xi)>1-\eta=r$. Thus all probabilities are valid. This gives support at most three. Evaluation with values $a_s v_s$ has exactly the rescaled action values, preserving every comparison, and uniqueness follows from discounting. This also justifies the policy improvement argument in §2. The sink and fixed states are initialized as specified. Rewards can be translated and scaled into $[0,1]$ by a common positive affine transformation which preserves all comparisons in a stochastic discounted model.

The rational data above require $O(d+\log m)$ bits per number before optional perturbations. Also
\[
                H=4(J+1)/\eta=\Theta(m\,2^d).
\]
Together with (11) this proves (2).

### Removing all ties and allowing mixing

In the analysis of the unperturbed process, allow a marked state to take either action at a tie, even changing its current action. Policy improvement is still weakly monotone. The conclusions used strict preferences whenever a choice was required and remain true under this convention. In particular the forced advances on $D$ involve strict improvements. This permits the following finite perturbation argument.

At fixed transitions and discount, for each deterministic policy and state the difference between its selected and unselected action values is linear in the reward vector. It is a nonzero linear form because the unselected immediate reward has coefficient of magnitude one. The coefficient sizes, including denominators, have polynomial bit length, uniformly over policies, by clearing denominators and applying the determinant bound to the policy evaluation system. The same applies to values of these forms at the specified rational rewards. Every nonzero gap therefore has magnitude at least $2^{-\mathrm{poly}(N)}$. The forms have norm at most $2H$ in the sense of absolute output per unit sup norm of the reward perturbation.

Within a box of radius $2^{-\mathrm{poly}(N)}$ chosen small enough to preserve all strict signs, use a product grid with more than $N2^N$ levels per coordinate, say $2^{2N+1}$ levels. Each tie hyperplane hits at most one layer's worth of grid points, by fixing all other coordinates and varying the unselected reward. Some grid point avoids all of them. The new rewards still have polynomial bit length. The strict trajectory on the perturbed process follows an allowed trajectory in the original equations for the very same marks. If it were to terminate too soon, one could keep the policy fixed thereafter, still allowing tie choices in the original process, contradicting (11). This argument simultaneously gives strict comparisons at policies outside the run.

For the full-support alternative replace every transition row by its mixture with the uniform distribution at a sufficiently small common positive rational weight. For example, for rewards bounded in magnitude by $R_0$, mixing at weight $\delta$ changes any policy value by at most $2\delta R_0 H^2$, by the fixed-point equation and the stochastic resolvent bound. The same bound holds for a one-step action followed by the policy, since $2\delta R_0 H+\gamma\,2\delta R_0 H^2=2\delta R_0 H^2$. The minimum nonzero gap after the grid perturbation still has an inverse-exponential bound with polynomial exponent. Thus a weight of polynomial bit length preserves all strict signs, including those at fixed wires. Translate and scale rewards after the perturbations.

## 8. Dependence on the discount

For context, one can bound the expectation for the uniform nonempty rule by $O(NH\log(2NH))$ for every binary discounted process. The same short argument applies whenever the conditional marginal for each improvement is at least $1/2$. This comparison explains why allowing the discount to vary matters. Fixed-discount bounds for greedy iteration have a long history, including [Ye](https://doi.org/10.1287/moor.1110.0516).

Write $v_t$ for the value at update $t$, $v_*$ for the optimum, and $P_*$ for transitions of one optimal policy. Continue a terminated run constantly. Conditional on the past, a state takes its best one-step row with probability at least $1/2$ and otherwise keeps its current row. Policy evaluation after the update dominates a single application of the updated rows to $v_t$. Thus componentwise
\[
  \mathbb E[v_*-v_{t+1}\mid\text{past}]
       \le \tfrac12(I+\gamma P_*)(v_*-v_t).
\]
The same inequality holds when the current row is already greedy at some states. Iteration, followed by summing coordinates, gives expected sup error at most $N\exp(-j/(2H))$ times the initial sup error after $j$ updates.

At the start of a block with sup error $E>0$, the current policy uses a row whose loss against $v_*$ is at least $E/H$. Indeed applying the vector of losses against the optimum $v_*-T_\pi v_*$ through $(I-\gamma P_\pi)^{-1}$ gives the error. Any policy using that row has sup error at least its loss, by monotonicity and nonnegativity of the error vector. A block of $\lceil2H\log(2NH)\rceil$ updates therefore has conditional probability at least $1/2$ of reducing sup error strictly below $E/H$. This permanently eliminates the row. At most $N$ suboptimal rows exist with binary actions. The expected number of blocks is at most $2N$, by the geometric tail for the wait to each elimination or termination.

In particular along (2), even allowing arbitrary models with the same $N,\gamma$, the gap between this upper bound and the construction is only a power of $\log H$. A bound polynomial in $N$ alone is ruled out by (1).
