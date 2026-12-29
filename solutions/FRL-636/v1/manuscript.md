# Learning through drift with changing start states

## 1. Which horizon exponent?

Consider the finite episodic model in [Mao et al., §2](https://arxiv.org/pdf/2010.03161v1#page=4). The $M$ initial states, the reward means and the transition kernels are fixed before play. The starts may change in every episode. The learner observes the current state before choosing an action. Rewards lie in $[0,1]$ with the specified conditional means and the successor has the specified conditional law given the history through the action. No independence between those two observations is needed. Let $T=MH$, with $H$ the horizon, $S$ the number of states and $A$ the number of actions. Use the budget
$$
 \sum_{m<M}\sum_{h=1}^H\max_{s,a}
  (|r^{m+1}_h-r^m_h|(s,a)+
   \|P^{m+1}_h(\cdot\mid s,a)-P^m_h(\cdot\mid s,a)\|_1)
 \le\Delta .
$$
Taking the two maxima separately changes the budget by at most a factor of two. Write $R$ for the sum over episodes of the optimal value at that episode's start less the value of the policy played there. We work in expectation over the full interaction.

**Proposed result.** For $S,A\ge2$ put
$$
 X=HSA,\quad J_0=1+(M\Delta^2/X)^{1/3},\quad
 F=\min\{T,H\sqrt{XM J_0}\}.
$$
The minimax expected regret is at least $c F$ for every parameter choice. A single model-free learner, given the dimensions and $M$ but no budget, has
$$
 \mathbb E R\ \le\ \widetilde O\left(H\min\left\{M,\ \sqrt{XM J_0}+ X H^8 J_0+\sqrt{X H^9 M\Delta}\right\}\right). \tag{1}
$$
Only logarithms of $2XM$ are hidden. In particular, a sufficient large-sample condition is
$$
 M\ \ge\ X(H^{16}+H^{27}\Delta).                                      \tag{2}
$$
In this regime the rate up to logarithms is
$$
 F\ \asymp\ \min\left\{T,\ H\sqrt{SA T}+
                      (SA\Delta)^{1/3}H^{2/3}T^{2/3}\right\}.           \tag{3}
$$
Indeed $M\gtrsim XH^{16}J_0$ and $J_0\ge H^9\Delta$ follow from (2). This gives exponent $2/3$ for the drift term in the polynomial sample regime of [Theorem 2 of Mao et al.](https://arxiv.org/pdf/2010.03161v1#page=9). The polynomial in (2) is a sufficient one for this proof. It may be much larger than necessary. A uniform upper bound matching (3) without any burn-in remains open here.

There is a correction to the question. The pure drift expression cannot hold throughout $\Delta\ge SAH/T$. The crossover of the two terms is $\Delta=H\sqrt{SA/T}$. Even at fixed $S,A,H$ with $S,A\ge2$, the budget $SAH/T$ admits stationary instances with order $\sqrt T$ regret while the proposed drift term has order $T^{1/3}$. A budget is an upper bound. Section 8 treats $S=1$ and the trivial $A=1$ case.

The algorithm stores $\widetilde O(X)$ scalars and never fits a transition model. It uses two ideas to pay for adaptation. A sum of squared confidence widths bounds the losses on sets of episodes chosen **after** the run. This controls brief bursts for which starting a fresh learner would be expensive. On longer intervals, occasional fresh learners compare their rewards directly to the main learner's. Comparing policies on the same interval matters here. Even an exactly stationary MDP can have a different optimal value in every episode as the starts change.

## 2. One useful observation per episode

Normalize values by $H$. Choose the policy at the start of the episode and use it throughout. Independently of the environment, at each still live step $h$ stop with probability $1/(H-h+1)$. On stopping, turn the observed reward into a bit by an independent uniform comparison. Retain just that bit at this step. On continuation, retain just the successor. Discard all remaining observations after stopping. The actual policy can finish the original episode as planned.

This gives an exact auxiliary MDP. At a live row $(h,s,a)$ its kernel goes to win or loss with probabilities $r_h^m/(H-h+1)$ and $(1-r_h^m)/(H-h+1)$, and otherwise follows the original transition. The two terminal states persist with known values 1 and 0. Equivalently the observed reward index is uniform, so the initial values of every Markov policy are its original values divided by $H$. The auxiliary optimal value has the same relation by backward induction, with divisor $H-h+1$ at step $h$. Write $P$ below for the auxiliary kernels. Their summed layer variation is at most $2\Delta$ in $\ell_1$. The conditional law of the retained trajectory depends only on fixed kernels and the chosen policy, even if discarded observations have more complicated dependence. Thus independent uniforms suffice to generate a potential retained trajectory for each possible learner at each episode.

Use $L=\log(2^{20}XM)$. All numerical constants below can be taken universal. We give the estimates with enough slack for simultaneous probability at least $1-(2XM)^{-10}$ over polynomially many uses within a run. In particular one can use a tail parameter $200L$ for each elementary concentration bound below. Increasing universal constants has no effect on (1). A quantity described as predictable is evaluated before the observation whose law is being used.

Here are three concentration details used in the proof.

* For observations $Y_i\in[-1,1]$ with conditional expectations $p_i$, let $b$ on $n$ observations be
$$
 b=C_0\left(\sqrt{\widehat v L/n}+L/n\right),\qquad
 \widehat v=n^{-1}\sum_i(Y_i-\bar Y)^2 .
$$
With a sufficiently large fixed $C_0$,
$$
 |\bar Y-\bar p|\le b\le C\left(
 \frac{\sqrt{L\sum_i\mathbb E_i (Y_i-a)^2}}{n}+\frac L n\right)        \tag{4}
$$
for any fixed $a\in[-1,1]$. Here $\mathbb E_i$ means conditional expectation just before observation $i$. To see this, use Freedman's inequality for the sum of $Y_i-p_i$ with predictable variance $V$, giving $C(\sqrt{VL}+L)$ by grouping $V$ in powers of two above 1 and using one bin below. For each $z$ of a fixed grid of mesh at most $1/M$ in $[-1,1]$, apply the same argument to squared deviations, whose conditional variance sum is at most $4Q_z$ with $Q_z=\sum_i\mathbb E_i(Y_i-z)^2$. The empirical sum is between $Q_z/2-CL$ and $2Q_z+CL$ by the elementary product inequality. Nearest grid points extend these bounds to the whole interval with adjusted constants, since $n\le M$. Use $V\le Q_{\bar Y}$ for the first inequality of (4), and the minimizing property of the empirical mean for the second.
* For $0\le Z_i\le K$ and $0<\eta\le1$, the same argument and the variance bound $K\sum_i\mathbb E_i Z_i$ give
$$
 \sum_i\mathbb E_i Z_i\le (1+\eta)\sum_i Z_i+C K L/\eta,\qquad
 \sum_i Z_i\le 2\sum_i\mathbb E_i Z_i+C K L .                           \tag{5}
$$
For instance absorb a fraction $\eta/2$ of the predictable sum into the left side of its lower-tail estimate.
* These bounds and Hoeffding bounds hold for a row stream sampled at visits. One may zero out all increments except those whose predictable visit number is in a specified range, then union over endpoints. All evaluations use tables from before the transition. We use at most two learners per tree node counting the main learner, $O(M)$ nodes in a potential epoch, at most $M$ epochs, and at most $O(X)$ streams per learner. Row ranges, prefixes, scalar grids, variance bins and starting and ending episodes need only polynomial unions, fewer than $(2^{20}XM)^{20}$ elementary applications including both tails. Conditional estimates at an epoch start suffice. No concentration statement below conditions on a future trigger.

## 3. A learner with two tables

A learner proposes a policy in every episode of its interval. It is assigned observations by independent draws of probability $r\ge1/(2d)$ per episode, where $d=1+\lfloor\log_2 M\rfloor$. The assignment is independent of its current proposal. It makes no updates on skipped episodes. All steps of the policy and all update targets use the tables from immediately before the assigned episode.

At each live row keep an upper action score $Q$ initialized at 1 and a lower action score $D$ initialized at 0. Let $U$ and $B$ be the statewise maxima of their respective tables. Play greedily for $Q$ with fixed tie breaking. Set $e=(U-B)_+$ and $\tau=1/H$. At a state and layer the reference $R$ follows the current $U$ until it freezes at that value on the first occasion $e\le\tau$, including initialization. It then stays fixed. The two persistent terminal states have all scores and references equal to their known values and width zero.

At each row group successive visits into stages of lengths
$$
 n_1=H,\qquad n_{j+1}=\lfloor(1+1/H)n_j\rfloor .
$$
At a stage end let $b$ denote the most recent stage of visits and $c$ all visits to the row so far. In this section use $\beta_I(Y)$ for the bonus in (4) on list $I$, and $a_b=C_1\sqrt{L/|b|}$ for a Hoeffding radius. A bar denotes the observed average. The targets $U_i,B_i,R_i$ in the next display mean values at the **observed successor** from the table in force at visit $i$. Replace the old $Q$ by the minimum of itself and both of
$$
 \overline U_b+a_b,\qquad
 \overline R_c+\overline{(U-R)}_b+\beta_c(R)+\beta_b(U-R).             \tag{6}
$$
Replace the old $D$ by its maximum with $\overline B_b-a_b$. Clip scores to $[0,1]$. Refresh the maxima and check the reference rule after the episode. This needs only counts, first and second moments and the indicated state and action tables. The letters used for the lists are independent of the lower score $B$.

### A deterministic energy bound

Let $f=(Q-D)_+$ at the chosen action. The action widths obey a pathwise inequality regardless of how the observations were generated:
$$
 \sum_{i,h} f_{i,h}^2\ \le\ C X H^3 L^2 .                       \tag{7}
$$
Here $i$ indexes assigned episodes, padded with the terminal states. To prove it, group the visits in a layer by row. For a chosen action the state width is at most the positive part of that action's upper minus lower score, because the lower state maximum dominates the lower score. After a first stage the chosen action width $f$ is at most the preceding stage's average successor width plus $2a_b$. This follows by subtracting the two ordinary updates, even if the two scores cross. In a first stage use 1. The averaging map has squared Euclidean norm at most $1+1/H$ as an operator bound on the squared output norm. Indeed Jensen's inequality charges the next stage's length divided by the preceding length to each input square. The first stages and the radius terms have total squared cost $O(X L^2)$ per layer. There are at most $C H L$ stages per row because $n_{j+1}\ge(1+1/(2H))n_j$.

Let $u_h$ be the Euclidean norm of the layer action widths on visits. The triangle inequality gives $u_h\le\sqrt{1+1/H}\,u_{h+1}+C\sqrt X L$ and $u_{H+1}=0$. Iteration proves (7). In particular the sum of squared state widths at observed successors is bounded by the same quantity. Each live successor is the next visit on that trajectory and $e\le f$ there.

### Comparing scores to the first episode

Fix a prefix of this learner's interval. For each $h$ let $w_h$ be the sum within the prefix of maximum row changes in auxiliary $\ell_1$ distance in that layer. Put $W=\sum_h w_h$ and $t_h=\sum_{k\ge h}w_k$, with $t_{H+1}=0$. Let $P^0$ be its first episode's kernels and $v,q$ the first episode's optimal state and action values. Every kernel $P_i$ in that layer differs from $P^0$ by at most $w_h$ on each row, and different prefix kernels are within $w_h$ of one another. For every policy, values differ from their first-episode counterparts by at most $t_h$ by backward induction. The same holds for optimal values.

On the concentration events at all visits in this prefix,
$$
 Q_h\ge q_h-3t_h,\qquad D_h\le q_h+t_h.                               \tag{8}
$$
For the ordinary updates use the Hoeffding bounds on the predictable targets and backward induction on layers. For the second candidate in (6), its conditional average terms combine as
$$
 \overline{P_i U_i}_b+
        \overline{P_i R_i}_c-\overline{P_i R_i}_b,                     \tag{9}
$$
where the symbols now denote functions of the successor. At fixed kernel $P^0$ the last difference is nonnegative since references only decrease and $b$ is a suffix. The change of kernels costs at most $2w_h$. Apply (4) and the upper induction hypothesis $U_{h+1}\ge v_{h+1}-3t_{h+1}$ to get the first inequality in (8). Minima with earlier scores and clipping preserve it. The lower scores use only the ordinary update. All these estimates hold also for the unvisited rows.

In particular the gap at the chosen action in **the current episode** is at most $f+6t_h$, using $Q=U$ there, (8) and the two value comparisons. This needs the action width $f$, since the state width may be much smaller.

## 4. Two regret estimates for a single learner

Write $g_i\in[0,1]$ for normalized dynamic regret of the proposal at episode $i$, whether assigned or skipped. It is predictable since kernels and starts are fixed. In this section $m$ counts all episodes of the prefix. For the main learner with $r=1/2$ we prove, simultaneously for every subset $I$ of the prefix,
$$
 \sum_{i\in I}g_i \le C L^2 H^2\sqrt{X|I|}+\min(1,6HW)|I|.              \tag{10}
$$
For every allowed $r$, if $W\le\sqrt{X/m}$ we prove
$$
 \sum_{i=1}^m g_i \le C L^5(\sqrt{Xm}+XH^4).                           \tag{11}
$$
No budget appears in (6).

For (10) let $z_i$ be the conditional expectation of the sum of the squared action widths in a trajectory of the proposal. The assigned sum, taken as zero if skipped, is bounded by $H$ and has conditional mean $r z_i$. Thus (5) and (7) give $\sum_i z_i\le C X H^3 L^2$ for main. The performance difference identity follows by telescoping optimal values under the policy. With (8) and Cauchy it gives $g_i\le\sqrt{H z_i}+6HW$. Sum over the subset using Cauchy again and use $g_i\le1$. This argument does not have to predict the subset.

For (11) assume $m> XH^4$, since otherwise the claim is immediate. Hence $W\le H^{-2}\le1$. On every state whose reference has frozen,
$$
 |R-v|\le \tau+3t_h,\qquad |U-R|\le \tau+4t_h.                          \tag{12}
$$
At freezing $U\le B+\tau\le v+t_h+\tau$. Use (8) and monotonicity of the upper scores thereafter. At an unfrozen successor $R_i=U_i$ and $|R_i-v|\le e_i+3t_{h+1}$. Here $e_i$ denotes the **function** of that successor before the transition. Using (5) and (7),
$$
 N=\sum_{\text{assigned visits}}P_i e_i^2\le C X H^3 L^2 .                \tag{13}
$$
The width function is predictable even though the successor is random.

### Paying for the two bonuses

We first bound the sum of $\sigma_i^2=\operatorname{Var}_{P_i}(v_{h+1})$ over the visits by $C(m+HL)$. Along a path put $x=v_h(s_h)$ and $y=P_i v_{h+1}$. Then $y\le x+w_h$ and
$$
 \sigma_i^2\le P_i v_{h+1}^2-x^2+2(x-y)+2w_h .
$$
Sum along all padded assigned paths. Replacing predictable expectations of $v$ and $v^2$ by observed values costs at most $C\sqrt{mHL}$ by bounded martingale differences. The observed differences telescope and $mW\le m$, proving the bound. These estimates also apply to a thinned stream by zeroing increments off it.

For the all-visit reference in a row take the fixed center $a=P^0 v_{h+1}$ in (4). At a visit,
$$
 P_i(R_i-a)^2\le C(\sigma_i^2+w_h^2+\tau^2+W^2+P_i e_i^2).
$$
For the recent advantage take center zero. Its second moment is at most $C/H^2$ by (12) and the exact equality $U_i=R_i$ before freezing. The two total moment bounds are therefore $C(m+X H^3 L^2)$ and $Cm/H$, respectively, since $W\le H^{-2}$.

Here are the aggregation details. A candidate computed at a stage end is used as an upper bound for the next stage only. Call a next-stage length, truncated at the end of the run, $k$. For all-visit bonuses the term with square root in (4) contributes per row at most
$$
 C\sqrt{L Z_{\rm row}}\sum_{\rm stages} k/|c|
       \le C L^{3/2}\sqrt{Z_{\rm row}}
$$
where $Z_{\rm row}$ is the final sum of corresponding second moments. Indeed $k\le 2|c|$ and the length ratios sum to at most a constant times the harmonic sum over visits. For recent bonuses $k\le2|b|$ and the recent blocks used as inputs are disjoint. Cauchy over at most $C X H L$ blocks gives a total at most
$$
 C L\sqrt{X H\sum_i P_i(U_i-R_i)^2}.
$$
Here the factor $\sqrt H$ would cost a horizon power if applied to the stationary variance. Instead the advantage bound $Cm/H$ cancels it exactly. Summing the first display over rows by Cauchy and including the $L/n$ terms, at most $C X H L^2$ by the same length counts, bounds the two bonuses charged over all visits by
$$
 C L^3(\sqrt{Xm}+XH^2).                                                \tag{14}
$$

### Paying only local drift at a backup

Take $R_f$ to be the reference function at the end of the prefix for the relevant successor layer. If a successor was already frozen its reference stays put. At an unfrozen one, (8) and $e_i>\tau$ give
$$
 0\le R_i-R_f\le e_i+4W\le 5H e_i^2 .
$$
Thus the last difference in (9) is at most
$$
 2w_h+5H\,\overline{P_i e_i^2}_c.                                    \tag{15}
$$
This uses positivity and the $\ell_1$ bound pointwise for $R_f$ on the realized path. It does not use a concentration bound for the future-dependent function $R_f$. Each nonnegative term of the running average in (15) is charged at most $CL$ times by the harmonic estimate in §4. Hence its total cost including $5H$ is at most $C X H^4 L^3$ by (13).

At a visit let $\gamma=v_h(s)-q_h(s,a)$, and use the state surplus
$$
 z_h=U_h-v_h+3t_h\in[0,4].
$$
This use of $z_h$ is local to the recursion. It is nonnegative by (8). After the first stage, the bound on the chosen score from (6), (9) and (15) yields
$$
 z_h+\gamma\le
  \overline{P_i z_{i,h+1}}_b+
 6w_h+5H\overline{P_i e_i^2}_c+2\beta_c(R)+2\beta_b(U-R).              \tag{16}
$$
In fact the first average of (9) contributes the next surplus minus $3t_{h+1}$ plus $q_h+w_h$ as an upper bound. The remaining shift is $3(t_h-t_{h+1})$. This is why the drift in (16) is local. For a padded terminal state the surplus is $3t_h$, so just its next surplus and $3w_h$ suffice. For first-stage visits charge 5 apiece, at most $5XH$ overall.

Sum at one layer over assigned episodes. Each predictable next surplus is charged at most $1+1/H$ times by the stage ratio. Inequality (5) with $\eta=1/H$ compares the sum of predictable surpluses to the actual sum at the next layer with factor $1+1/H$ and cost $O(HL)$. Formally use the surplus clipped to $[0,4]$ on all histories, which agrees on the good event. The prefix endpoint is fixed in this use of (5), with a union over possible endpoints. Thus the summed recursion has coefficient $(1+1/H)^2$. Multiply successive layers by powers of this number, bounded by $\exp(2)$, and telescope. The surpluses at the ends have the right signs, since $z_{H+1}=0$. The sum of all assigned $\gamma$ is at most
$$
 C L^3(\sqrt{Xm}+XH^4)+C mW .                                         \tag{17}
$$
In particular the drift charge is proportional to $mW$ without a further factor of $H$.

For the current episode's fixed policy, the expected sum of $\gamma$ along its **current** path differs from its current regret $g_i$ by at most $2W$. Indeed replace $q_h=P^0 v_{h+1}$ by $P_i v_{h+1}$ at cost at most $w_h$ in each term and telescope. The initial optimal values differ by at most $W$. The nonnegative actual sum of $\gamma$ in one assigned episode lies in $[0,H]$. Apply (5) across episodes, with zero on skipped episodes, to compare (17) to the sum of conditional expectations times $r$. Dividing by $r$ costs at most $2d$ and $mW\le\sqrt{Xm}$. This proves (11).

## 5. Learning without a drift budget

Let $h_0$ be the smallest power of two at least $X H^8$ and let $a=C_2 L^6\sqrt X$ for a sufficiently large universal constant. In this section $h$ denotes an interval length. Equation (11) guarantees loss at most $a\sqrt h$ on any prefix of nominal length $h\ge h_0$ for which the actual length $m$ obeys $W\le\sqrt{X/m}$.

Start an epoch of nominal length $n=1$. Double the nominal length on ordinary completion and reset it to 1 after a trigger. Use fresh learners each epoch. Halt after episode $M$. An epoch has a new main learner. In its relative dyadic tree on $n$ episodes, activate an independent fresh test at each node of length $h\ge h_0$ with probability
$$
 p_h=\frac1{64d^2}\sqrt{h/n}.                                         \tag{18}
$$
Coins can be drawn lazily. Only one node at a given level contains the current episode. Independently each episode assign probability $1/2$ to main and $1/(2d)$ to each of $d$ levels. On main or a live test, play and update that learner. On an unused, stopped or inactive level play main's current policy and discard all observations. In particular main is updated only on its own assignment.

For each live test compare its cumulative reward to main's since the node began. Estimate each sum by the observed bit divided by the corresponding assignment probability on assigned episodes and zero on others. If the estimated test lead exceeds $6a\sqrt h$, trigger at the end of that episode. If the estimated deficit exceeds $6a\sqrt h$, stop that test alone for the rest of its node. A trigger has priority. These comparisons use only the two learners' own assignments. The number of live tables is at most $1+d$, so counters and sums fit within the claimed space.

### Conditioning on potential trajectories

Conditional on an epoch start, generate in advance its assignments and independent transition uniforms for main and for a hypothetical learner at **every** test node, to nominal completion or the horizon. Ignore triggers, stopping and activations in these hypothetical runs. Each learner uses just its assigned observations. The joint run is independent of the activation coins. It agrees with actual main up to epoch end, and with every activated test up to its last live episode. This follows by induction on episodes using the fixed starts and the observation reduction in §2. It works even though the assignment indicators of different learners in the same episode are dependent.

The estimates in §4 hold in this potential run at the stated confidence. For each node and prefix, assigned-bit estimates of cumulative expected rewards of main and test err by at most $a\sqrt h$ each, by bounded martingale differences of magnitude at most $2d$ and a union bound. These are estimates of the policies on all episodes of the prefix, including skipped ones. The good event so far is independent of activation. As the actual run agrees on live prefixes the comparisons apply there too.

For analysis, partition the episodes into maximal successive intervals obtained by extending each one greedily while its internal auxiliary variation is at most $\sqrt{X/\text{length}}$. This condition passes to subintervals. If $J$ is their number, writing $l_j$ for their lengths,
$$
 2\Delta\ge\sum_{j<J}\sqrt{X/(l_j+1)}
      \ge \sqrt{X/(2M)}(J-1)^{3/2}.                                 \tag{19}
$$
The charged increments for successive failed extensions are disjoint. The second inequality is Jensen's inequality. Hence $J\le C J_0$.

A full node contained in one segment of (19) has test regret at most $a\sqrt h$ on every prefix, even for an inactive test in the potential experiment. Instantaneous main regret is nonnegative. Consequently such a test when live cannot stop for falling behind. If the node's main regret exceeds $10a\sqrt h$, its activation must trigger by the end unless the epoch has ended already.

### How often can the clock reset?

The initial part of an epoch is its intersection with the segment of (19) in which it starts, truncated at nominal length or the horizon. For $n<h_0$ there are no triggers. Otherwise the entire potential main regret in this part is at most $a\sqrt n$ on the good event. A trigger in this part requires an activated node with at least $4a\sqrt h$ main regret on its intersection with the initial part. This follows from the comparison error and nonnegative test regret, even for a node extending past the part. At each level these intersections are disjoint. Conditional on the potential run, the probability is at most
$$
 \sum_{\text{levels}} p_h\,\frac{a\sqrt n}{4a\sqrt h}
       \le\frac1{256d}.
$$
Including exceptions, it is at most $1/(4d)$ conditional on the start. Other triggers each use a distinct segment boundary. There are at most $d$ epochs per doubling sequence, including its last epoch, since starting nominal length $n$ requires at least $n-1$ previous episodes. Thus with $E$ the epoch count,
$$
 \mathbb E E\le d(J+\mathbb E E/(4d))
 \quad\Longrightarrow\quad \mathbb E E\le2dJ .                         \tag{20}
$$
Also $\sum n\le3M$ pathwise, since each nominal length greater than 1 is twice the preceding completed length and the unit lengths sum to at most $M$.

## 6. Paying for missed tests

A node of length at least $h_0$ is bad if wholly in the available horizon and in one segment of (19), with potential main regret above $10a\sqrt h$. At each level order the bad nodes chronologically in the potential run. Conditional on that run the chance of missing its first $k$ bad nodes, if they exist, is $(1-p_h)^k$. No activated bad node can finish strictly before the actual epoch end on the good event of §5. Thus except with additional probability at most $d\exp(-20L)$ per epoch, for every level at most $\lceil20L/p_h\rceil$ bad nodes have finished strictly before the end. Over the levels their summed square-root lengths are at most $C d^3 L\sqrt n$. We used only an initial sequence of misses at each level. The probability of a miss on a retrospectively selected interval need not equal its original probability.

Omit the final played episode of the epoch at cost at most 1. Split the rest at the boundaries in (19). If the epoch touches $j$ segments, cover the resulting pieces by their maximal dyadic nodes. There are at most two per length per piece. Their summed square-root lengths are at most $C\sqrt{nj}$ by geometric summation and Cauchy, and those shorter than $h_0$ have total length at most $C j h_0$. Charge the latter in full. Charge each remaining good node by $10a\sqrt h$. Split each bad node longer than $h_0$ in two and recurse. The child weights created by a split sum to $\sqrt{2h}$, so the total charge for good nodes is at most
$$
 C a(\sqrt{nj}+d^3 L\sqrt n).
$$

There is a genuine issue at the last level. A fresh test has a startup cost, and a missed bad node of length $h_0$ could in principle lose its full length. Let $I$ be the union of these remaining nodes. The miss count gives $|I|\le C d^2 L\sqrt{n h_0}$. Apply (10) on the actual main prefix with internal variation $W$ of the played epoch. That estimate works on this retrospective set by construction. Its first term is at most
$$
 C L^4 H^2 \sqrt X(nh_0)^{1/4}
 \le C L^4(\sqrt{Xn}+X H^8),                                        \tag{21}
$$
using $2uv\le u^2+v^2$ and $h_0<2XH^8$. Summed across epochs, the second term of (10) costs at most
$$
 C d^2 L\sqrt{h_0}\sum_{\text{epochs}}\sqrt n\min(1,6HW)
      \le C d^2 L\sqrt{X H^9 M\Delta},                                \tag{22}
$$
because $\sum W\le2\Delta$, $\min(1,x)^2\le x$ for $x\ge0$ and $\sum n\le3M$. Equations (21) and (22) keep the startup cost out of the leading square-root term.

Finally compare actual play with the main proposals. Before assignment the conditional extra expected regret is the sum over live tests of their true main-minus-test reward differences multiplied by $1/(2d)$. Being live is predictable. On the good events each activated test has cumulative main-minus-test difference over its live prefix, including skipped rounds, at most $8a\sqrt h+1$. Before the last live episode the observed deficit has not crossed its threshold and the final true increment is at most one. This works for tests that span changes. Sum the conditional identity in expectation, bounding positive costs by counting all potential activations. The expected charge per epoch conditional on its start is $O(a\sqrt n)$ up to negligible exceptions since
$$
 \sum_{\text{levels}} (n/h)p_h\sqrt h\le\sqrt n/(64d).
$$
The exceptional costs are bounded in total expectation by a constant, using at most $M$ epochs and at most $M$ episodes per epoch, with instantaneous regret and the assignment-weighted difference bounded by 1 in absolute value. We have not conditioned the assignment identity on a future good event.

As $\sum j\le E+J-1$, Cauchy, (19) and (20) bound the expected sum of the $\sqrt{nj}$ terms by $C\sqrt{MdJ}$. The full-length charges sum to $O(h_0 d J)$ in expectation. Restoring the normalization $H$, and also using $R\le T$, proves (1).

## 7. A lower bound with few states

We give details to cover varying starts, small budgets and saturation. Assume first $H,S,A\ge2$. Use $S-1$ context states and a success state. The starts are independent uniform contexts, all drawn before play. Work with $K\le M$ consecutive blocks of as equal lengths as possible. At layers $h\le\lfloor H/2\rfloor$ in a context, any action goes to success with probability $p=1/(4H)$, increased by
$$
 \varepsilon=c_0\min\{1/H,\sqrt{(S-1)A K/(M H)}\}                       \tag{23}
$$
for one exceptional action, and stays in that context otherwise. Draw an independent uniform exceptional label per block, layer and context. Later transitions in a context just stay there. Rewards are zero in contexts and one in success, which is absorbing. The variation cost is at most $2H\varepsilon(K-1)$. Take $c_0$ a sufficiently small positive constant, for example $1/256$.

Even playing optimally, the chance of eventual success from a context is at most $H(p+\varepsilon)/2\le1/4$. Thus at any opportunity the continuation value difference between entering success and staying in the context is at least $3(H-h)/4\ge3H/8$. Each reached wrong action costs at least $3H\varepsilon/8$ in the optimal Bellman gap.

Fix one label and condition on all other labels and all starts. Let $N$ be the number of episodes of this block starting in its context. Under a null experiment remove just this advantage. Let $N_a$ count reached plays of action $a$ at this opportunity. Write $\mathbb E_0$ for null expectation and $\mathbb E_a$ for expectation when $a$ is the exceptional action. The KL chain rule on the full interaction and the Bernoulli divergence bound by chi-square give
$$
 {\rm KL}(\mathbb P_0\Vert\mathbb P_a)
   \le 8H\varepsilon^2\mathbb E_0 N_a .
$$
Only that row and action change and $(p+\varepsilon)(1-p-\varepsilon)\ge 1/(8H)$. This calculation includes all later observations and any learner randomization. As $0\le N_a\le N$, Pinsker's inequality and Cauchy imply
$$
 \frac1A\sum_a\mathbb E_a N_a
      \le N/A+2N\varepsilon\sqrt{HN/A}.                               \tag{24}
$$
Averaging over starts, $N$ is binomial of mean $\mu\le 2M/((S-1)K)$ and $\mathbb E N^{3/2}\le\mu\sqrt{1+\mu}$ by Cauchy. The excess term in (24) is at most $\mu/8$ by (23), using its first cap for the 1 and its second for $\mu$. At least $3\mu/4$ reaches occur in expectation under the alternative. Thus wrong reaches average at least $\mu/8$.

Sum over contexts, layers and blocks. The performance difference identity yields expected regret at least
$$
 c M H^2\varepsilon\ \gtrsim\ H\min\{M,\sqrt{X M K}\}.
$$
All draws specify an oblivious instance, every draw meets the same budget bound, and one such instance attains at least the average for the given algorithm.

For $H=1$ use $S$ contexts with independent uniform starts, a reward with Bernoulli mean $1/2$ and one action increased by $c_0\min\{1,\sqrt{SAK/M}\}$ in each block and context. The same KL bound holds with $H=1$, all opportunities are reached, and the per-error gap is the boost. This gives the same conclusion.

In both cases let $u=(M\Delta^2/X)^{1/3}$. If $M<X$, choose $K=1$ for saturation. Otherwise take
$$
 K=\max\{1,\lfloor\min(M/X,u)\rfloor\}.
$$
For $K>1$ the budget cost is at most $2c_0\sqrt{X/M}\,K^{3/2}\le\Delta$. For $K=1$ it is zero. Since $K$ is within constant factors of $\min\{M/X,1+u\}$ when $M\ge X$, this proves the lower bound including the stationary regime.

## 8. Boundary cases

One action gives zero regret. With one state and at least two actions, there is no transition uncertainty. The rate for this case alone, for every sample size, is
$$
 \widetilde\Theta\left(\min\{T,\sqrt{AHT}+(A\Delta)^{1/3}T^{2/3}\}\right).
$$
Use an independent copy of the one-layer construction in each layer, observing only that layer for the copy. At $H=1$ the upper proof applies also to $S=1$. For layer variation $\delta$ and $M\ge A$, if $\delta\le M/A$ then $A J_0\lesssim\sqrt{AM J_0}$ and $\delta\le J_0$, now with $X=A$ and this layer's $\delta$. If $\delta>M/A$ or $M<A$, use the trivial bound. Sum and use $\sum_h\delta_h^{1/3}\le H^{2/3}\Delta^{1/3}$. For the lower bound take the independent one-layer reward families of §7 with $S=1$ and budget $\Delta/H$ per layer. The conditional null argument still uses the full interaction because only one label changes. This gives the stated rate after summing. Thus the two-state threshold for transition uncertainty matters for the drift term.

## 9. What the argument uses from earlier work

The starting comparison is [Mao, Zhang, Zhu, Simchi-Levi and Başar, pp. 3–6 and 9](https://arxiv.org/pdf/2010.03161v1#page=6). They already give the drift lower exponent, the stationary comparison and a model-free restart analysis. Their [Algorithm 2](https://arxiv.org/pdf/2010.03161v1#page=21) in the cited first version uses a variation correction. Importantly, the [later version, pp. 11–12](https://arxiv.org/pdf/2010.03161v4#page=11), already removes local variation inputs and tracks the resulting optimism error. Its Theorem 3 retains the linear horizon factor on the drift term. Its [Theorem 4](https://arxiv.org/pdf/2010.03161v4#page=15) handles an unknown total budget with an additional $H^{3/4}T^{3/4}$ term. We do not claim the first model-free method with unknown drift. The lower-bound method in §7 belongs to the established line of hard tabular instances with rare transitions, independent action labels and changes across blocks. Its purpose here is to make the budget, constants and small-parameter cases explicit.

The recent-stage and full-history updates are based on [Zhang, Zhou and Ji, Algorithm 1](https://arxiv.org/pdf/2004.10019v2#page=6). Early settlement by comparing upper and lower tables is due to [Li et al., Algorithm 1](https://arxiv.org/pdf/2110.04645v2#page=10). See also [Haochen Zhang et al., §4.1](https://arxiv.org/pdf/2506.04626#page=8), whose stationary-in-episodes regret scales at fixed settlement parameter as $H\sqrt{SAT}+H^6SA$ up to logarithms. The startup term in (11) in original units has that same order. The all-sample stationary result of [Zihan Zhang et al.](https://arxiv.org/pdf/2307.13586#page=1) uses a model-based method. The steps proposed here concern how to handle changing kernels with no variation input and how to use the same width bound on arbitrarily selected episodes.

[Chen et al.](https://proceedings.mlr.press/v99/chen19b/chen19b.pdf#page=4) use replay phases in contextual bandits. [Wei and Luo, Theorem 2](https://arxiv.org/pdf/2102.05406v1#page=5) give the MASTER approach to adaptation. The [later version, pp. 5–6](https://arxiv.org/pdf/2102.05406v3#page=5), explicitly gives the horizon coefficients for the tabular Q-UCB example. In particular its transition variation is weighted by $H^2$. The scalar reward comparison needs attention when the starting state can change for free. Its [Theorem 28](https://arxiv.org/pdf/2102.05406v1#page=30) concerns communicating infinite-horizon MDPs. [Gerogiannis et al., p. 4](https://arxiv.org/pdf/2604.16684#page=4) raise a conditioning concern about an earlier scheduling argument. Their own piecewise-stationary guarantees use reachability and separation assumptions. The proof here is independent of that disputed step. [Jali et al.](https://arxiv.org/pdf/2504.16415v1#page=1) treat infinite-horizon average reward.

The dyadic comparison in §§5–6 builds on the ideas of [Zhang on oblivious switching regret](https://arxiv.org/pdf/2609.13547#page=1) and uses the independent hypothetical trajectories argument also developed for the fixed-menu part of the companion study of FRL-637. In the present problem the fresh learners have a substantial startup cost. Controlling missed tests at the bottom level is essential. The proposed proof uses (7), (10) and (21)–(22) for that purpose. There is no claim of a priority determination or of a result for adaptive initial states. Human review is pending.
