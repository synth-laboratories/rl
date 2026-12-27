# Particle counts for myopic sampling with imperfect process values

## Main results

Consider a finite autoregressive tree, with any reference law, a nonnegative terminal reward of positive mean and the exact terminal value supplied to the filter. Write $P$ for the reward-tilted law, $P_i$ for its prefix marginals, and $Q_i$ for the depth-$i$ reference marginal reweighted and normalized by the supplied process value. Assume $P_i\ll Q_i$, put $Q_H=P_H$ and use a single root. We study the law of **one returned trajectory**, averaging over all particle randomness. The two algorithms are the multinomial filter of Algorithm 1, output option 1, and the filter with rejection sampling of Algorithm 2 in [Golowich et al.](https://arxiv.org/pdf/2603.07887v1#page=6). Call them SMC and RS. There are no outer restarts. The budget $N$ counts particles. It does not count the number of rejected proposals. In the RS bounds we use the accepted-particle kernel exactly, with valid rejection envelopes. If all weights vanish or there is no acceptable proposal, count a failure as a separate output. The upper bounds permit any fallback on that event.

The following are worst-case total variation errors over the indicated classes, with absolute comparison constants for the displayed fixed budgets.

* For SMC with an **exact** verifier and action likelihood ratios at most two the answer is
\[
 \Theta(\min\{1,H/N\}).
\]
The same order holds for any fixed two-sided multiplicative approximation factor greater than one. For RS the exact error with a perfect verifier is zero. With multiplicative factor two the worst-case error is $\Theta(\min\{1,(H-1)/N\})$.
* Suppose instead $\max_i\chi^2(P_i\Vert Q_i)\le 3$ and the true action likelihood ratios are at most two. Define $k=\max\{1,\lfloor H/2\rfloor\}$ for SMC and $k=H-1$ for RS. The RS error is zero if $H=1$. In every other case the answer is
\[
 \begin{cases}
 \Theta\big(N^{-k/(2k-1)}\big)& k\le \lceil\log(eN)\rceil,\\
 \Theta\left(\min\left\{1,\frac{H}{\sqrt{N}\log(eN)}\right\}\right)&k>\lceil\log(eN)\rceil .
 \end{cases}
 \tag{1}
\]
The constants are uniform over **both** positive integers. The examples for the harder powers use constant terminal reward and true action likelihood ratio one. The RS upper bounds even drop the true action restriction. The large-horizon lower bounds are for particle count. They allow very small acceptance probabilities.
* For **all myopic filters** of Definition F.1, with unrestricted current-layer access, action coverage at most two and $\max_i\chi^2(P_i\Vert Q_i)\le3$, the minimax error for $H\ge C\log^2(eN)$ is
\[
 \Theta\left(\min\left\{1,\frac{H}{\sqrt{N}\log(eN)}\right\}\right).
 \tag{M}
\]
In particular the constant-error particle threshold is $\Theta(H^2/\log^2(eH))$. The lower bound uses fair binary reference bits on active intervals, a binary terminal reward, and scores in $[0,1]$. It concerns the average condition. The separate general-myopic frontier under two-sided multiplicative scores is open.
* We also give a pathwise error bound involving truncated tails, and a success bound for a set of useful outputs which can apply even if the TV error approaches one.

The exponent for fixed $H$ under the average condition thus depends on how many successive stages can each suppress a still-relevant part of the tree. The first change from $1/N$ occurs at $H=4$ for SMC and $H=3$ for RS. At large horizons the constant-error worst-case particle requirement is of order $H^2/\log^2(eH)$ under this average condition. The proof for arbitrary myopic algorithms uses a different family with hidden target paths.

## A conditional first moment

Write $R_i$ for the reference transition, $c_i=P(x_i\mid x_{i-1})/R_i(x_i\mid x_{i-1})$ on a path $x$ drawn from $P$, and $r_i=P_i(x_i)/Q_i(x_i)$, with $r_0=r_H=1$. Here $x_i$ is the whole prefix. For $0\le i\le j$ let
\[
 d_{i,j}(x)=Q_j\{\text{prefix }x_i\}/P_i(x_i).
\]
In particular $d_{i,i}=1/r_i$ and $d_{i,H}=1$. The variable $r_i$ has $P$-mean $1+\chi^2(P_i\Vert Q_i)$. For each fixed $j$ the variables $d_{i,j}$ form a nonnegative supermartingale as $i$ increases, starting at one. To see this, sum over the children with positive $P$ mass. The omitted $Q_j$ mass is nonnegative. Consequently $D_j=\max_{0\le i\le j}d_{i,j}$ satisfies $P(D_j>z)\le 1/z$ by stopping at the first crossing. This bound does not cost a factor $j$.

Scale the scores separately at each time to have reference expectation one, which leaves both particle kernels unchanged. The incremental weight $G_i$ is the ratio of successive scaled scores. On a target path it is $c_i r_{i-1}/r_i$. For SMC the normalizer increment is the mean of the $N$ weights from independent resample-and-propose draws. For RS the increment is the exact conditional mean weight of one draw, followed by $N$ independent samples tilted by the weight. Denote the product of the increments by $W_t$, with $W_0=1$. Use $W=0$ after failure. A transition from a prefix with zero score can be discarded. Every positive target path has positive scores at every depth.

Let $Y$ be the selected trajectory, with law $\nu$. The joint simulation law tilted by $W_H$ is a probability law and has marginal $P$ for $Y$. Conditional on $Y=x$ under this tilt, one lineage is fixed to $x$, and the remaining $N-1$ slots at each stage have the ordinary conditional particle law given the whole preceding population. This is the conditional particle filter identity. For completeness, include all parental labels and the final selection label. Along a specified lineage the selection probabilities for SMC include each weight divided by the total weight at its layer, including at the last draw. Multiplication by $W_H$ cancels the totals, leaving the product of reference transitions and weights along the line times $N^{-H}$. For RS one parent is drawn uniformly with its proposed transition tilted by $G_i$ and divided by the conditional mean increment. The final selection is uniform. The same cancellation gives the same factor. The product telescopes to $P(x)$. The off-lineage slots retain their ordinary conditional probabilities, which sum to one successively backwards. Summing the $N^H$ label choices proves the identity. Failures have zero tilted mass.

Write $B_t(x)$ for the conditional expectation of $W_t$ in this simulation with one forced line. Then, on the target support,
\[
 \nu(x)\ \ge\ P(x)\,\mathbb E[1/W_H\mid x,\text{tilt}]
 \ \ge\ P(x)/B_H(x).
 \tag{2}
\]
The first inequality allows fallback outputs. In particular, if $B_H(x)\le 1+S(x)$ for a nonnegative $S$, the TV distance is at most $\mathbb E_P\min\{1,S\}$. Only a first moment under the conditional simulation is required. A second moment bound on the original normalizer need not be useful.

Here is the useful expansion. For SMC let $I$ range over nonempty subsets of $\{1,\ldots,H\}$. For RS let it range over nonempty subsets of $\{1,\ldots,H-1\}$. For $i\in I$, write $i'$ for the next member, with end conventions $H+1$ for SMC and $H$ for RS. The following choices satisfy $B_H\le 1+S$.
\[
 S_{\rm SMC}=\sum_I N^{-|I|}\prod_{i\in I} c_i r_{i-1} d_{i,i'-1},
 \qquad
 S_{\rm RS}=\sum_I N^{-|I|}\prod_{i\in I} r_i d_{i,i'} .
 \tag{3}
\]
Indeed, multiply the weighted particle measure at time $t$ by $W_t$ and take its conditional expectation along the forced path. For SMC its recursion is the preceding measure transported by $R_t G_t$ times $1-1/N$, plus $B_{t-1}G_t(x)/N$ at $x_t$. For RS, $B_t$ is first obtained by transporting the previous measure and taking its mass. The new measure is the transported measure times $1-1/N$, plus $B_t/N$ at $x_t$. Its last random draw is unnecessary for computing $B_H$. Transporting a unit atom from $x_i$ to depth $j$ gives total mass at most $r_i d_{i,j}$, by telescoping the weights and omitting paths crossing zero scores. For $i=0$ the bound is one. Expand by the set of times where the extra atom was used. Dropping the factors $1-1/N$ proves (3). In the strictly positive case retaining these factors gives equality, with a factor $(1-1/N)^{m-|I|}$ for each term including the empty term, where $m=H$ or $H-1$ respectively.

## Two-sided and exact scores

If the raw scores are within a factor $b$ of the exact values, the normalized $r_i$ and every $d_{i,j}$ are bounded by $b^2$. For SMC each summand in (3) is bounded by $(2b^4/N)^{|I|}$, for RS by $(b^4/N)^{|I|}$. The binomial theorem and (2) give the stated upper bounds. With perfect scores the RS transitions from a uniformly drawn parent are exactly the target transitions. Induction gives zero error.

For the lower bound consider a class label $A$ with initial probability $1/2$. In one update with current class probability $p$, make $N$ independent draws of the label with probability $p$, assigning weight one outside $A$ and weight $1\pm\eta$ equiprobably inside $A$, with $0<\eta\le1/2$ fixed. Let $p'$ be the resulting weighted proportion of $A$, $J$ the number of such draws and $Z$ their total excess weight. With $q=J/N$ we have
\[
 p'=q+(1-q)\frac{Z}{N+Z},\qquad
 q-\mathbb E[p'\mid J]=(1-q)\,\mathbb E\left[\frac{Z^2}{N(N+Z)}\mid J\right].
\]
Since $\mathbb E[Z^2\mid J]=\eta^2 J$ and $N/2\le N+Z\le3N/2$, for $N\ge2$
\[
 p-\mathbb E p'\ \ge\ \frac{\eta^2}{3N}p(1-p),
 \qquad \mathbb E[(p'-p)^2]\le C_0/N .
 \tag{4}
\]
The second estimate follows from $\mathbb E(q-p)^2=p(1-p)/N$ and $|p'-q|\le2|Z|/N$. Also $p-\mathbb E p'\le 2\eta^2/N$. Hence the expected heterozygosity $\mathbb E[p'(1-p')]$ is at least $p(1-p)-C_1/N$ by expanding the quadratic. An additional neutral multinomial draw at the end of each update preserves the mean and reduces the expected heterozygosity by at most $1/(4N)$. Starting at $p=1/2$, throughout the first $cN$ steps the expected heterozygosity before each update is at least $1/8$ for a sufficiently small absolute $c$. Sum the drift through $\min\{H,\lfloor cN\rfloor+1\}$ updates. Later updates cannot recover lost class probability.

For SMC the first action emits the label and a fair sign jointly. Carry the label forward and propose fresh fair signs. Give each terminal path reward equal to the product of the above incremental weights, scaled by $(1+\eta)^{-H}$ if desired. The product up to the present times the same global scale is exactly the conditional value, since each future weight has conditional mean one. True action coverage is at most $3/2$. The target class probability is $1/2$ and (4) applies at every step. This example uses a fixed finite alphabet. With $N=1$ a single biased binary first action, followed by neutral padding, already gives constant error.

For RS take constant terminal reward, a fair label and independent signs under the reference. At odd steps in pairs of consecutive steps the proxy is one off $A$ and $1\pm 1/3$ on $A$ with equal reference probabilities. At even steps it is one everywhere. Use exact padding. At the odd step the conditional mean of the score is one for every parent. The accepted particles have class probability $p$ and the sign on $A$ is tilted by the score. At the even step their reciprocal scores are used to select parents. Conditional on $A$ these weights are independent with mean one, lie in $[3/4,3/2]$ and have variance $1/8$. Thus the proof of (4) applies with $\eta^2$ replaced by $1/8$. The even accepted sample adds the neutral draw. This proves the RS lower bound with $\lfloor H/2\rfloor$ updates. For $N=1$ the first odd sign is already biased and its ancestry cannot be changed.

## The uniform upper bound with average coverage

Set $A=\sum_{j=0}^{H-1}r_j$ and $Z_j=r_j D_j$ for $1\le j<H$. Now $\mathbb E_P A\le4H$ and
\[
 P(Z_j>z)\le 5/\sqrt z,\qquad
 \mathbb E_P\log(1+u^2 Z_j)\le 5\pi u\quad(u>0).
 \tag{5}
\]
The first inequality splits at $\sqrt z$. The second integrates the tail against $u^2/(1+u^2 z)$ and makes the substitution $v=u\sqrt z$. No independence is assumed.

In each term of (3) the first $r$ can be left alone. Pair every subsequent $r_j$ with its preceding $d$ to bound the pair by $Z_j$. All paired indices are distinct. For SMC a consecutive pair of selected times actually contributes $r_jd_{j,j}=1$. In particular both sums satisfy
\[
 S\le \frac{2A}{N}\exp(L),\qquad
 L=\sum_{j=1}^{H-1}\log(1+2 Z_j/N).
 \tag{6}
\]
For $N$ sufficiently large take $b_N=\log(\sqrt N/\log(eN))$, which is at least a positive constant times $\log(eN)$. On $L\le b_N$, (6) costs at most $8H/(\sqrt N\log(eN))$ in expectation. The complementary event has probability at most $C H/(\sqrt N\log(eN))$ by (5). This proves the large-horizon part for every $H$. For bounded $N$ enlarge the constant.

For shorter horizons the number of uncancelled factors gives a sharper bound. We provide the uniform estimate since constants growing exponentially in $H$ in a fixed-horizon theorem would obscure the transition. For $0<u\le1$ exclude a set of $P$ probability at most $u$. On its complement one has simultaneously
\[
 A\le 8H/u,\qquad \sum_{j=1}^{H-1}\log(1+u^2 Z_j)\le 10\pi H.
 \tag{7}
\]
This follows from Markov's inequality twice. Thus any product of $l$ distinct $Z_j$ is at most $e^{10\pi H}u^{-2l}$.

In RS a set of $b$ insertions uses one unpaired $r$ and $b-1$ pairs, $1\le b\le k$. In SMC group consecutive insertions into $b$ maximal runs. Cancel the adjacent factors exactly. Each term has at least $b$ powers of $N$ in the denominator. If the first insertion is after step one then $2b\le H$, with one unpaired $r$ and $b-1$ pairs. If the first insertion is at step one, its $r_0$ is exactly one, and $2b-1\le H$. In this case $b$ can reach $k+1$, but only $b-1$ pairs remain with no unpaired variable. The $c_i$ contribute at most $2^H$. There are at most $2^H$ subsets. Consequently a fixed absolute $C>1$ gives, outside the exceptional set in (7),
\[
 S\le C^H
 \begin{cases}
 N^{-k}u^{-(2k-1)} & 1/N\le u\le 1/\sqrt N,\\
 1/(Nu)& 1/\sqrt N\le u\le1 .
 \end{cases}
 \tag{8}
\]
Indeed the ordinary terms have size up to the common factor bounded by $(Nu)^{-1}(Nu^2)^{-(b-1)}$. The extra run at $b=k+1$ contributes $N^{-k-1}u^{-2k}$, whose ratio to the first line is $1/(Nu)$.

For $k\ge2$ integrate the decreasing upper quantile of $\min(1,S)$ over $u\in(0,1)$. In a finite space this identity follows by sorting the values and giving each value an interval of length its probability. The range below $1/N$ costs $1/N$. Integrating the first line after capping at one costs at most
\[
 \left(1+\frac1{2k-2}\right)C^{H/(2k-1)}N^{-k/(2k-1)},
\]
by splitting at the point where the uncapped expression equals one and extending the integral to $(0,\infty)$. The power of $C$ is uniformly bounded. The remaining range costs at most $C^H\log(eN)/N$. If $H\le c_0\log(eN)$ for a sufficiently small fixed $c_0$, this is $O(N^{-2/3})$. For all larger horizons (6) suffices. Indeed when $H>c_0\log(eN)$ but $k\le\lceil\log(eN)\rceil$, the ratio $H/\log(eN)$ is bounded above, and $\log N/(4k-2)$ is bounded by an absolute constant, so the long-horizon estimate is $O(N^{-k/(2k-1)})$. When $k=1$, every term except a possible two-run term at $H=3$ in SMC is bounded in expectation by $O(1/N)$, since at most one unpaired $r$ survives. That exceptional term is bounded by $4r_2 d_{1,2}/N^2$. Its expectation after capping at one is $O(1/N)$ by taking the square root and applying Cauchy–Schwarz, since $\mathbb E_P d_{1,2}\le1$. This proves the upper half of (1).

## A matching family of nested rare prefixes

Here are binary, positive-score examples. We use unnormalized scores because their separate depth scales cancel. Let $m\ge1$ be a number of tests, $m\le\lceil\log(eN)\rceil$, and set
\[
 a=\beta N^{-m/(2m-1)},\qquad \delta=1/m
\]
for a small absolute $\beta$ to be chosen. The true reward is one and $P$ is the reference law. With probability $a$ the first bit enters an active branch. Otherwise it enters an inactive branch. At each of the $m-1$ later tests the still-active trajectories independently leave the branch with probability $\delta$ and otherwise continue. Inactivity is permanent within the block. All other transitions can be deterministic. At the end the event of still being active has target probability $a(1-1/m)^{m-1}\ge a/e$, with the factor interpreted as one at $m=1$.

For SMC a block takes $2m$ steps. Test $j$ is at step $2j-1$. Give continuing active trajectories score $a$, trajectories that just left at a later test score $m/a$, and others score one. At the first test all inactive trajectories have score one. At every even step except the last, give active paths score $1/a$ and all others one. The last step is exact. At each depth the mean of the score is at most two, since the active mass is at most $a$ and the newly exiting mass at most $a/m$. Its mean reciprocal is at most two as well. Their product minus one bounds $\chi^2$ by three.

At the first test the number of active proposals has law $\mathrm{Bin}(N,a)$. Except with probability exponentially small in $N$, at least $N/2$ proposals are inactive. The expected probability of selecting an active parent at least once in the next $N$ draws is therefore at most $2Na^2+e^{-cN}$, using the union bound and $\mathbb E\mathrm{Bin}(N,a)=Na$. At each subsequent test, conditional on the population just before the test, each incremental weight is one for an inactive parent, $m$ for an active parent exiting, and $a^2$ for an active parent continuing. Its conditional mean is at least one, and all $N$ weights are conditionally independent and in $[0,m]$. Hoeffding's inequality shows that the sum is at least $N/2$ except with probability at most $\exp(-N/(2m^2))$. In that case the probability of any active parent being selected in the next step is at most $2Na^2$. The event of some active descendant after the entire block requires this survival at every test. Integrating sequentially, conditional on the entire pre-block history, its probability is at most
\[
 (3Na^2)^m
\]
for all sufficiently large $N$, uniformly over the given $m$, since $Na^2\ge\beta^2/N$.

For RS a block takes $m+1$ steps. Use the same odd-step scores directly at the $m$ tests, then an exact final step. The moment bounds still hold. At the first test one accepted particle is active with probability at most $2a^2$. At any later test, from each active parent the ratio of continuing to exiting unnormalized accepted mass is $(1-1/m)a^2$ because the exit contribution is $(1/m)(m/a)$ before division by the old parent score. Other parents cannot produce an active child. Thus the chance of at least one active accepted child is at most $Na^2$. Again the block survival bound holds.

The ratio of the block survival bound to $a$ is $3^m\beta^{2m-1}$. Fix, for example, $\beta=1/100$. This gives a deficit of at least $a/(2e)$ on the terminal active event for either algorithm. For $k\le\lceil\log(eN)\rceil$ take $m=k$ and pad with exact steps if necessary. An active path lost in a block cannot reappear. The special case $H=1$ for SMC was covered by the exact example. For $k>\lceil\log(eN)\rceil$ use blocks of $m=\lceil\log(eN)\rceil$ tests. In this case $a$ is within constant factors of $1/\sqrt N$.

To see the full long-horizon bound, take as many independent blocks as fit, up to $\lfloor1/a\rfloor$, and use exact padding. Test the union of their terminal active events on the returned path. For $b$ blocks the target probability is at least $ba/(2e)$ by independence and $ba\le1$. By the conditional survival bound and a union bound, the algorithm gives probability at most $3\beta ba$. The resulting deficit is at least a constant times $\min(1,H/(\sqrt N\log(eN)))$ whenever one full logarithmic block fits. This covers the second regime of (1). Bounded $N$ poses no problem. A single biased first-action example gives positive SMC bias for every fixed $N$, by strict concavity of the weighted good fraction as a function of its binomial count. For RS use one test with a small fixed $a$ depending only on the upper cutoff on $N$. Its survival probability is at most $2Na^2$, which can be made smaller than $a/2$ uniformly. Pad with exact steps. These examples meet the same average condition.

## Tail risk and useful outputs

The path formula yields an alternative to a global second-moment requirement. For any $1\le M\le N$ put $F=\{\max_{0\le j<H} r_j\le M\}$ on the target path. Then
\[
 \|\nu-P\|_{\rm TV}
 \le P(F^c)+C\,\frac{HM}{N}\log(eN/M).
 \tag{9}
\]
Indeed on $F$, (6) gives a prefactor at most $2HM/N$ and exponent at most $\sum_j\log(1+2MD_j/N)$. For $a,l\ge0$, $\min(1,a e^l)\le ea+l$ by splitting at $l=1$. Integrating the maximal tail gives
$\mathbb E\log(1+tD_j)\le \log(1+t)+t\log(1+1/t)$.
This proves (9). A single exceptional set of full paths suffices. At fixed $H$ the bound tolerates an arbitrarily large likelihood ratio on a set of vanishing target mass. For instance give a binary first action reference and target probability $N^{-1/4}$, use proxy mass $N^{-3}$ there through all intermediate steps and keep the target exact at the end. The $\chi^2$ cost of an intermediate step grows faster than $N$, whereas (9) tends to zero. The original paper already gives a truncated coverage bound in Theorem 3.5. Formula (9) uses the union along one target path and changes the dependence on the truncation threshold and particle count.

There is also a different criterion for answering correctly. Choose useful prefix sets $U_0,\ldots,U_H$ including the root at time zero. From every useful parent at step $h-1$ suppose a reference proposal has probability at least $p_h>0$ of being useful with incremental weight at least $b_h>0$. Suppose every non-useful proposal from that parent has weight at most $b_h\lambda_h$. These comparisons use the same $b_h$ across useful parents. Under SMC the probability of a non-useful output is bounded by
\[
 \sum_{h=1}^H\left[e^{-Np_h/8}+2N\lambda_h/p_h\right].
 \tag{10}
\]
Starting with all selected parents useful, at least $Np_h/2$ proposals meet the useful threshold except with the first indicated probability by the binomial lower tail. The next $N$ parent selections have conditional probability at most $2N\lambda_h/p_h$ of including any non-useful particle, also valid for the single final draw. Induct on the event of no failure so far. For RS the bound is $\sum_h N\lambda_h/p_h$ since the exact tilted kernel gives the comparison directly. These are sufficient bounds. They do not assert that increasing $N$ while keeping the score ratios unchanged hurts performance.

For an example use independent fair bits, reward one when the final bit is zero **or** the first $H-1$ bits are all zero, and zero otherwise. Take the all-zero prefix through time $H-1$ as useful, and both completions of it as useful at the end. Give the useful prefixes score one and other intermediate prefixes score $\lambda=\exp(-1/\tau)$ for temperature $\tau>0$. Here $p_h\ge1/2$, $\lambda_h\le\lambda$, and true action coverage is at most two. With $H=N$ and $\lambda=\exp(-2N)$, (10) tends to zero. Yet the useful set has target probability at most $2^{2-H}$, so the TV error tends to one, and already the first-step $\chi^2$ grows exponentially in $N$. Thus a process score that rejects many correct responses can succeed at finding one correct response while having extremely poor sampling accuracy.

## A minimax result for all myopic filters under average coverage

The family used to prove (1) has constant terminal reward. An algorithm can ignore the scores and sample it exactly. We now give a different argument which allows an arbitrary randomized algorithm to see **every** score at the current layer and to use arbitrary computation. We impose just [Definition F.1, page 31](https://arxiv.org/pdf/2603.07887v1#page=31). There are at most $N$ retained prefixes, each has a retained parent, the joint history law up to a given layer depends only on the reference and scores through that layer, and the output must be a retained terminal path. If SMC would encounter zero total weight, propagate any one retained prefix using the reference from then on. This is a valid myopic fallback, so (6) proves the upper bound in (M).

### Staggered hidden words

Let $m$ be the smallest even positive integer with $K=2^m\ge256N$. Thus $K<1024N$. Set $L=64\sqrt K$, $a=1/L$, and $d=6+m/2$. Start with $d$ fair bits selecting a tag among $L$ possibilities. All tags have probability $a$ under both target and reference. Each tag has a predetermined interval of $m^2$ subsequent steps. During its interval the reference emits independent fair bits, interpreted as $m$ consecutive words of $m$ bits each. Outside the interval it emits zeros after the tag. Under the target there is exactly one prescribed string of words per tag. The terminal reward is its indicator. Every tag has reference success probability $K^{-m}$, so reward tilting gives exactly this target. All true action likelihood ratios are at most two.

Reserve $b$ tags for hidden strings, with $b$ chosen below. On these tags draw all prescribed words independently and uniformly, once to specify the instance. Other tags use the known all-zero string. Their reference intervals may start at the first step after the tag. Schedule hidden tags in batches of at most $m$. Each batch occupies $m^2+m$ layers. In a batch, index the tags starting with zero and start the interval of tag $i$ at offset $i$ from the first layer of the batch. Leave one layer after the last word to reveal it. Use
\[
 b=\min\left\{L,\ m\left\lfloor\frac{H-d}{m^2+m}\right\rfloor\right\}.
\]
Assume $H\ge d+m^2+m$, and pad with deterministic zeros. At any time and for each $1\le r\le m$ there is at most one hidden tag currently at position $r$ of a word. The distinct offsets modulo $m$ ensure this property.

Specify unnormalized proxy masses $q_t$ on the prefixes. At tag selection use the true marginal. A known tag, and a hidden tag outside its interval, has mass $a$ on its true prefix. During a hidden word at position $r$ the completed earlier words are public, and all $2^r$ strings for the current partial word have equal mass with total
\[
 \lambda_r=\frac18 2^{-\lfloor(m-r)/2\rfloor}.
\]
The true word remains hidden through its **last** bit and is revealed at the next step. There are no other positive masses. Supply the score $K^{-m}q_t(x)/\pi_{{\rm ref},t}(x)$ on each reference-supported prefix, and zero off that support. This equals the exact terminal reward at $H$. For correct known prefixes the score is the exact value. Within the $j$-th word the score equals $K^{j-1-m}\lambda_r/a\le 8/\sqrt K\le1$, also on currently incorrect prefixes. Thus an algorithm cannot learn future words from an off-support entry or the common scaling of the table.

Let $Z_t$ be the total proxy mass. For any time the sums over active positions satisfy
\[
 \sum_r\lambda_r\le1/2,\qquad
 \sum_r 2^r/\lambda_r\le24K .
\]
Indeed the first sum is bounded by twice the geometric sum of $2^{-i}/8$ and the second by $8K$ times $1+2\sum_{i\ge1}2^{-i}$. With $Q_t=q_t/Z_t$ this implies $Z_t\le3/2$ and
\[
 1+\chi^2(P_t\Vert Q_t)
 = Z_t\sum_x P_t(x)^2/q_t(x)
 \le (3/2)(1+24Ka^2)<4 ,
\]
where only positive target masses need be included. Before the tag is complete the divergence is zero. Staggering is essential to this bound. Charging the full cost of every hidden tag at every step would lose a factor in the horizon.

### A survival test independent of the algorithm

Fix one hidden tag. At the last bit of any of its words, condition on all prescribed words except that one. The scores through this layer do not depend on the remaining word, even when the algorithm can inspect the entire layer. Therefore the full particle history through this layer is independent of that word under this conditioning. At most $N$ of its $K$ values occur after the preceding correct prefix. Moreover if that preceding prefix was absent at the previous milestone, none can occur. Thus the probability that the correct tag prefix is retained at the current milestone is at most $N/K$ times the probability at the preceding milestone. To see the multiplication directly, hold all earlier words fixed, average the indicator of a hit over the remaining uniform word for the fixed history, then average over histories and the other words. The preceding hit is measurable from this history and the earlier words. The first milestone uses the trivial preceding bound one.

Consequently the probability of ever outputting the correct trajectory of this tag is at most $(N/K)^m$ on average over instances. This argument uses only the history-law condition, even if the algorithm correlates all decisions. Let $E$ consist of the $b$ prescribed hidden trajectories. Its target mass is $ba$ on every instance. Summing the probabilistic bound over tags proves that some instance satisfies
\[
 P(E)-\nu(E)\ \ge\ b\left(a-(N/K)^m\right)\ \ge\ ba/2.
 \tag{11}
\]
In the last step $(N/K)^m\le 2^{-8m}=K^{-8}\le a/2$. Since the floor of a real number at least one is at least half that number, $ba$ is bounded below by a constant times $\min\{1,H/(\sqrt N\log(eN))\}$ for $H\ge d+m^2+m$. This proves (M).

Once all $L$ tags fit, the same proof gives TV error at least $1-LK^{-8}$ and success probability at most $LK^{-8}$ on the chosen instance. This implies the constant-error particle lower bound even for a fixed tolerance such as $1/3$. Indeed $d+\lceil L/m\rceil(m^2+m)\le C'\sqrt N\log(eN)$ for an absolute $C'$. Conversely the upper bound with a sufficiently large multiple of $H^2/\log^2(eH)$ gives error at most $1/3$.

### Short horizons for the full myopic class

Write $e(H,N)$ for the minimax TV error in (M), taking the supremum over arbitrary finite alphabets. Then $e(1,N)=0$ and
\[
 \left(1-2^{-\min(H-1,2)}\right)^N
 \le e(H,N)\le
 \left(1-2^{-(H-1)}\right)^N \qquad(H\ge2).
 \tag{12}
\]
In particular the values for $H=2$ and $H=3$ are exact, and the minimax rate for every fixed $H\ge2$ is exponential in $N$, even though the fixed filters in (1) have polynomial worst-case rates.

The full current-layer oracle matters. Until depth $H-1$ propagate $N$ independent reference trajectories. At time $H$ the entire terminal table and reference law are available. The target marginal at $H-1$ has density at most $2^{H-1}$ relative to its reference marginal. Independently mark each current prefix with probability equal to this density divided by $2^{H-1}$. The first marked prefix, conditional on at least one mark, has the correct target law. Extend it according to the true terminal conditional, retaining that extension. On no marks use any allowed extension. This obeys the history-law constraint. For $H=1$ sample directly.

For the lower bound put $s=\min(H-1,2)$. Use a deterministic initial segment and $s$ successive independent uniform reference draws from $2M$ symbols just before a deterministic final step. At every branching vertex choose an independent uniform $M$-subset of its children. Reward one exactly when all chosen edges are in their respective subsets. The conditional values on surviving prefixes equal $2^{-j}$ with $j$ branching steps remaining. Thus action coverage is at most two. Use constant proxy $2^{-s}$ before the terminal layer, so the average divergence is at most $2^s-1\le3$ and the subsets are hidden. The algorithm's at most $N$ penultimate paths are independent of all the subsets.

For any fixed list of paths, the membership indicators on its requested distinct edges converge jointly to independent fair bits as $M\to\infty$, uniformly over lists for fixed $N$. Indeed at most $2N$ bits are inspected. At a vertex with $i$ previously inspected distinct edges of which $j$ are in the subset, the inclusion probability on a fresh edge is $(M-j)/(2M-i)$. Summing the deviations from $1/2$ bounds the coupling error by $O(N^2/M)$. In the independent-bit experiment with $s=1$, no successful path occurs with probability at least $2^{-N}$. With $s=2$ group the distinct paths by their first symbol. A group of $l$ distinct paths fails with probability $(1+2^{-l})/2\ge(3/4)^l$ by convexity, independently across groups. Repeated paths cannot help. Thus the average probability of no successful prefix is at least $(1-2^{-s})^N-O(N^2/M)$. Such an absence forces failure even with full terminal access. Take the supremum over instances and then let $M$ grow. A fixed small alphabet is not asserted to give this lower bound.

## Remaining questions

The hidden-word construction uses bounded average divergence and is outside any fixed two-sided multiplicative accuracy class. That stronger condition still leaves open the sharp horizon dependence for **arbitrary** myopic algorithms. The sharp joint dependence for intermediate horizons between (12) and (M) is also open. The short-horizon exponents in (1) refer only to the named algorithms. Nothing in these results lower-bounds total queries for a non-myopic algorithm. Rejection probabilities can affect running time independently of the population size.
