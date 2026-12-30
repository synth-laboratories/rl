# How many trajectories reveal a game's feasible rewards?

## 1. Three rates and two experiments

There is **no uniform polynomial bound** as stated. Even with a single state, two players, two actions each and one stage, there is no uniform finite bound for unregularized Nash or coarse correlated equilibrium (CCE). Under explicit regularity conditions the dependence on the number of players differs sharply among equilibrium notions. Even a completely mixed product policy can cost exponentially many demonstrations under entropy regularization.

Here are the one-stage results, followed by a matching interior rate in (13). There are $m\ge2$ players with $A\ge2$ actions each, one state, and $N$ independent expert profiles. Put $D=A^m$ and $d=m(A-1)$. Take $0<\varepsilon\le c_0$, $0<\delta\le1/8$ for a sufficiently small universal $c_0$. Orders below are up to absolute constants, uniformly in the displayed parameters. They refer to worst-case sample size for Hausdorff error $\varepsilon$ with probability at least $1-\delta$.

* **Product Nash.** The two-player obstruction and the two-player rate up to logarithms are due to [Barbara, Poiani, Bernasconi and Celli](https://arxiv.org/pdf/2602.04397v2#page=4). We give the dependence on arbitrary $m$ and match the support logarithm for the fixed sample budget here. If each positive action probability is at least $\beta$, $0<\beta\le1/(2A)$, the order is
$$
 \frac{d+\log(1/\delta)}{\varepsilon^2}
 +\frac{\log(d/\delta)}{\beta}.
 \tag{1}
$$
For the class with known full support, even with no lower bound, omit the second term.
* **CCE.** Write $P$ for the expert law, $\pi_i,\nu_i$ for its marginals on player $i$ and the other players, and $\rho_i=\|P-\pi_i\otimes\nu_i\|_1$. Require $\min_i\rho_i\ge\rho$ for $0<\rho\le 1/16$. Even restricting every atom to have mass at least $1/(2D)$, the order is
$$
 \frac{D+\log(1/\delta)}{\rho^2\varepsilon^2},
 \tag{2}
$$
except for two binary players. In that exception, with the atom condition, the order is
$$
 (\rho^{-2}+\varepsilon^{-2})\log(1/\delta).
 \tag{3}
$$
The upper bound in (2) works without the atom condition. A product law, if promised, is a different stratum. There CCE and Nash feasibility coincide.
* **Product logit equilibrium (QRE).** Use known common temperature $0<\lambda\le1$, natural logarithms, and Shannon entropy of one's own action. Put $b=(1+(A-1)e^{1/\lambda})^{-1}$. Over all realizable policies the order is
$$
 \frac{\lambda^2\log(mA/\delta)}{b^{2m-1}\varepsilon^2}.
 \tag{4}
$$
The lower examples even have unique equilibrium under this regularization. Temperature one and binary actions already give exponential cost. The phenomenon concerns inversion into a **bounded reward cube**. The cost can fall dramatically if an interior inverse is promised.

For multiple stages we give constructive upper bounds under coverage, with polynomial dependence for product Nash and interior QRE with polynomially bounded condition parameters. We also characterize strategic ambiguities. Neither competition nor identical interests can in general be read off from equilibrium play, even across all changes of dynamics. For a specified stronger observation protocol, we calculate exactly which payoffs are visible under fixed dynamics. We show that **two** fixed transition laws are necessary and sufficient for maximal identification in nondegenerate horizons and state spaces. We give a matching count of independent measurements, a stable binary implementation, and a test for strategic equivalence to common-interest or constant-sum games. For the type alone, a single randomized design suffices with high probability for each fixed game, using exact measurements.

### Convention for the question

There are $H$ stages, a common state space of size $S$, transition laws $T_h$, possibly unequal action counts $A_i\ge2$, and arbitrary stage-specific rewards $R_{ih}(s,a)\in[0,1]$. Use the sup norm on the entire tensor and the induced symmetric Hausdorff distance on nonempty compact sets. At each stage the expert draws afresh according to a Markov joint law given the current state. A demonstration records states and all players' actions. Episodes are independent from a fixed initial law. In online episodes the learner controls all the actions from that law, with no rewards or expert advice. A policy intervention on the expert, a payoff comparison or a transfer experiment is extra information, treated separately in Sections 8–11.

Equilibrium rationalization is from **every** stage and state. For product play use the usual unilateral best-response test, adding own conditional entropy in regularized play, for a known common temperature. No uniqueness assumption enters the definition. For CCE a player may instead commit from that start to playing against the opponents' marginal, ignoring recommendations for the whole suffix. This is a coarse test, with no action-dependent swaps. We estimate the entire set of rewards passing the relevant test. The input does not specify a ground norm, reset model for interventions or dynamic correlation protocol. These choices matter. One-stage bounds need no distinctions between starting states or between suffix and one-step deviations. There is no assumption that the unknown game is zero-sum, common-interest or parametric. Sample counts put no bound on enumeration or output size.

### Versions and scope

The pinned [Freihaut and Ramponi v1, Definition 4.1 and Lemma 4.1](https://arxiv.org/pdf/2411.15046v1#page=5) already treat **unregularized Nash** experts. See also their [Section 5](https://arxiv.org/pdf/2411.15046v1#page=7) for a generative experiment with a different criterion. The [later version, Section 3.2](https://arxiv.org/pdf/2411.15046v4#page=6) discusses entropy regularization. We use the episodic problem and Hausdorff target posed here. A small forward equilibrium gap need not give small distance to the inverse set. The [strategic games paper, p. 13](https://arxiv.org/pdf/2610.21912v1#page=13) asks about dynamic exploration and trajectory estimation. Its observation model and parameterization should be distinguished from recovering arbitrary tables in a cube.

## 2. Tests, discontinuities and statistical tools

For a fixed player use $x$ for that player's action and $y$ for the opponents' profile. Suppress the player index. Let $u_x=\mathbb E_\nu R(x,Y)$. For a product policy Nash requires every supported action to maximize $u$. Logit equilibrium requires
$$
 u_x=c+\lambda\log\pi(x)
 \quad\text{for all }x
 \tag{5}
$$
for a scalar $c$. This follows by optimizing payoff plus entropy over the simplex. For CCE let $D_i=P-\pi_i\otimes\nu_i$ in player-first coordinates. The test is
$$
 \mathbb E_P R\ge \max_x u_x,
 \quad\text{equivalently}\quad
 \langle D_i,R\rangle\ge\max_x u_x-\pi_i\cdot u .
 \tag{6}
$$
All player tests are separate. For a product of inverse sets with the max norm the Hausdorff distance is the maximum of the factor distances. This follows by optimizing over each component independently in each direction.

**Nash discontinuity.** This is the support obstruction in [Barbara et al., Theorem 3.1](https://arxiv.org/pdf/2602.04397v2#page=4). Give an absent action payoff zero and all others one. Introducing that action with arbitrarily small probability forces a tie with a formerly supported action, costing at least $1/2$ in sup norm. More generally, whenever supports differ, orient the pair so that some action is absent on the first side and present on the second. That action must be optimal on the second side even if no old action survives. The same witness works because the other actions give payoff one whether or not supported.

**CCE discontinuity.** On two signs $x,y\in\{-1,1\}$ take $P_\pm(x,y)=(1\pm txy)/4$, $0<t\le1/2$. The marginals are uniform. Give player one $R=(1+xy)/2$ and the other player a constant. This passes (6) for $P_+$. At $P_-$, (6) forces $\sum xy R(x,y)/4\le0$, costing at least $1/2$. All four entries stay at least $1/8$.

In each example the observation laws of any fixed number of episodes get arbitrarily close in total variation. Indeed they can be coupled with failure probability at most $N$ times the single-profile distance. Whatever the learner does on its own in these one-stage games can be simulated from the demonstrations and private coins. For Hausdorff error below $1/4$, successful estimation distinguishes the pair. Thus neither problem admits a uniform finite bound. In multiple stages a permanently unreachable cell gives exact indistinguishability for statewise tests, for example by putting the two Nash policies at an unreachable terminal state with identical play elsewhere and all other rewards constant.

**Tools for the quantitative claims.** Write $\operatorname{TV}$ for half the $\ell_1$ distance. We will use three facts.

1. In a family of inverse sets with pairwise distances greater than $2\varepsilon$, nearest-set decoding has error at most $\delta$ whenever estimation does. For $M$ equally likely hypotheses with one-draw relative entropies bounded by $k$ to a common reference, the information in $N$ draws is at most $Nk$ by the KL chain rule and nonnegativity of KL. Fano's inequality gives $Nk\ge(1-\delta)\log M-\log 2$. For any two separated hypotheses testing with both errors at most $\delta$ gives $N$ times their one-way KL at least $(1-2\delta)\log((1-\delta)/\delta)$ by binary data processing. This also covers a pair consisting of an alternative and its reference. We use $\mathrm{KL}(p\|q)\le\sum (p-q)^2/q$ on positive reference cells.
2. There is a set of sign vectors of length $k\ge1$ with pairwise Hamming distances at least $k/4$ and log size at least $c k$ for an absolute $c>0$. Greedily remove balls of radius $\lceil k/4\rceil-1$. Each removes at most $2^k e^{-k/8}$ points by the binomial tail bound. For bounded $k$ one can always use two opposite signs.
3. Estimate an $A$-ary law from $N$ draws by empirical frequencies. Reveal its counts by $A-1$ successive binary splits. Conditional on earlier counts the next count is binomial with the remaining sample size $n$ and true remaining fraction $p$. The KL chain rule writes $N\mathrm{KL}(\widehat p_{\rm law}\|p_{\rm law})$ as the sum of $n\,\mathrm{kl}(\widehat p\|p)$ over splits. Empty remainders contribute zero. Each conditional upper tail at $z>0$ is at most $2e^{-z}$ by the two binomial Chernoff bounds, so its conditional exponential moment at $1/2$ is at most $3$ by integration. For a product law the marginal count arrays are independent, and KL for the product of empirical marginals adds. With a total of $d$ splits, with probability at least $1-\eta$,
$$
 N\mathrm{KL}(\widehat P\|P)\le 2d\log 3+2\log(1/\eta).
 \tag{7}
$$
Pinsker gives a TV bound. This applies also to one arbitrary joint law with $D-1$ splits.

## 3. Nash depends on opponents' distributions and exact supports

For the same supports, changing the opponents' law from $\nu$ to $\nu'$ perturbs every row mean by at most $t=\operatorname{TV}(\nu,\nu')$. Add the old mean minus the new mean to each row. This restores the entire test exactly but may leave the cube. For a perturbed table $Z$ in $[-t,1+t]$ use
$$
 Z\longmapsto\frac{Z+t}{1+2t}.
 \tag{8}
$$
This positive affine transformation preserves optimality. Relative to the original reward the combined move costs at most $2t/(1+2t)$, since the change is the row correction plus $t(1-2R)$ divided by $1+2t$. Do this in both directions. This reward correction and rescaling follow the method of [Metelli et al., Theorem 3.2](https://arxiv.org/abs/2304.12966). Here one must transport expectations against the opponents even in a single stage.

Conversely, for full support let one action pay the indicator of an event realizing the opponents' TV and let all other actions pay its probability under $\nu$. Everything ties under $\nu$. Under $\nu'$ the difference is $t$, so restoring a tie costs at least $t/2$. Thus on full support the distance is between $1/2$ and $2$ times the largest opponents' TV. This largest TV is at most joint TV and at least half of it, by splitting off one player's marginal, using the triangle inequality for product laws and observing that another player's opponents contain this marginal.

For the upper bound take the product of empirical marginals and require the observed supports. The chance of missing any positive entry is at most $mA e^{-N\beta}$. If full support is given, require ties for all rows regardless of empirical zeros. Apply (7). This proves the upper half of (1).

For the **support lower bound**, in each marginal give $A-1$ actions probability $\beta$ each and the remaining action the rest. There are $d$ alternatives, each conditioning one marginal to avoid one rare action. Every law respects the floor. The KL of an alternative to the reference is $-\log(1-\beta)\le2\beta$. All pairs including the reference are separated by Section 2. The information and testing bounds give $\log(d/\delta)/\beta$ up to constants.

For the **distribution lower bound**, keep one player uniform. In each of the other $l=m-1$ marginals start from the uniform law and pair consecutive actions, leaving the last one alone if necessary. Within each pair multiply the two masses by $1+t\sigma$ and $1-t\sigma$ for a sign $\sigma$ assigned to the pair. Use the code of Section 2 on $l\lfloor A/2\rfloor$ signs and put $t=\alpha/\sqrt l$, $0<\alpha\le1/4$. All entries exceed the required floor. Each law has KL at most $\alpha^2$ to the uniform reference by summing the one-coordinate bounds. We need **linear** separation in $\alpha$.

Under the uniform opponents' law $U$ let $L_\sigma=\prod_{j=1}^l(1+t Z_{j,\sigma})$ be the density. Each $Z$ takes symmetric signs and possibly zero, with second and fourth moment $v=2\lfloor A/2\rfloor/A$. Products involving distinct subsets of players are orthogonal, even across the two codewords, by centering and independence. Retain just singletons to obtain
$$
 \mathbb E_U(L_\sigma-L_\tau)^2
 \ge t^2\sum_j\mathbb E_U(Z_{j,\sigma}-Z_{j,\tau})^2
 =\frac{8t^2}A\,\operatorname{Ham}(\sigma,\tau)
 \ge c\alpha^2.
$$
Also
$$
 \mathbb E_U(L_\sigma-1)^4
 =(1+6vt^2+vt^4)^l-4(1+3vt^2)^l+6(1+vt^2)^l-3
 \le C\alpha^4 .
$$
Indeed the constant and $lt^2$ terms cancel. The remaining first-order term is at most $lt^4$, and for $z\ge0$ the error of $1+lz$ in $(1+z)^l$ is at most $(lz)^2 e^{lz}/2$. Hence the difference of two densities has fourth moment at most $16C\alpha^4$. By Hölder, $\mathbb E|X|\ge(\mathbb E X^2)^{3/2}/(\mathbb E X^4)^{1/2}$, giving TV at least $c'\alpha$. The same calculation works against the uniform reference using singletons of just one word. Choose $\alpha$ a sufficiently large absolute multiple of $\varepsilon$. The tie witness and both tests of Section 2 prove the first term of (1), including the confidence dependence.

## 4. Correlation, a directional singularity

**Upper bound.** There is a useful strict witness for each player. Set $z=\operatorname{sign} D_i$, $w(x,y)=z(x,y)-\mathbb E_{\nu_i}z(x,Y)$ and
$$
 B_i(x,y)=\tfrac12+(w(x,y)-\rho_i)/8 .
 \tag{9}
$$
It lies in the cube. Its mean under obedience is $1/2$, since $\mathbb E_P w=\rho_i$. Every pure deviation has mean $1/2-\rho_i/8$.

If two joint laws are within $t$ in TV, each inequality in (6) in its expectation form changes by at most $2t$, and $\rho_i$ changes by at most $6t$ by the triangle inequality for products. For $t\le\rho/12$ both laws have a witness of slack at least $\rho/16$. Mix the old reward with the destination witness with weight $2t/(2t+\rho/16)$. This restores feasibility at cost at most $32t/\rho$ in either direction. Estimate the joint law empirically and use (7). This proves the upper bound in (2).

**A packing of correlation directions.** Exclude two binary players for now. Label actions by residues $0,\ldots,A-1$, take the uniform measure $U$ on profiles, and set
$$
 g(a)=\cos\left(2\pi\sum_i a_i/A\right).
$$
Here $\pi$ inside the cosine is the circle constant. The mean of $g$ over any single coordinate with all others fixed is zero, and $\mathbb E_U g^2\ge1/2$ by summing roots of unity.

Construct disjoint functions $v_j$ of sup norm at most one with zero average along each of the first two coordinates separately, orthogonal to $g$ in $L^2(U)$. We want $k\ge cD$ such functions with $\mathbb E_U v_j^2\ge c/D$. For each fixed tuple of the last $m-2$ coordinates take all disjoint two-by-two blocks obtained by separately pairing consecutive actions in the first two coordinates. There are $J=\lfloor A/2\rfloor^2 A^{m-2}\ge D/9$ blocks, each with a checkerboard of signs (positive diagonal). Pair blocks and in each pair take a linear combination of their checkerboards orthogonal to $g$, normalizing the larger absolute coefficient to one. For $J\ge2$ this gives $k=\lfloor J/2\rfloor\ge J/3$, with squared norm at least $4/D$ each. For $J=1$ the remaining case is $m=2,A=3$. Use one function, the sine with the same argument as $g$.

For a sign code as in Section 2 let $w_\sigma=\sum_j\sigma_j v_j$. Use density relative to $U$
$$
 L_\sigma=1+2\rho g+\rho\alpha w_\sigma,\qquad 0<\alpha\le1.
 \tag{10}
$$
The density is at least $1/2$. Every individual marginal is uniform and the opponents of player one are jointly uniform. Indeed averaging $w$ along either of the first two axes kills it. For every $i$, testing against $g$ gives $\rho_i\ge2\rho\mathbb E_U g^2\ge\rho$, since $\pi_i$ is uniform and $g$ centers along $i$. Also $\rho_1\le3\rho$. All pairwise KLs are at most $8\rho^2\alpha^2$.

Take $f=(w_\sigma-w_\tau)/2$. Player one gets $(1+f)/2$, the others constants. Row means are $1/2$, and obedience exceeds this in world $\sigma$ by
$$
 \tfrac12\rho\alpha \sum_{j:\sigma_j\ne\tau_j}\mathbb E_U v_j^2
 \ge c'\rho\alpha ,
$$
with the opposite difference in world $\tau$. In world $\tau$ a feasible table must have nonnegative inner product with $D_1$. To repair this negative value thus costs at least $c'\rho\alpha/\|D_1\|_1\ge c'\alpha/3$. Choose $\alpha$ a sufficiently large constant times $\varepsilon$. The packing and a pair give (2). The amplification arises because the **direction** of a small correlation can carry many bits, even with well-spread marginals and joint mass.

### Why two binary players differ

For player one take signs $x,y$ and write $p=\Pr(x=1)$, $q=\Pr(y=1)$. The zero row and column sums force $D_1(x,y)=cxy/4$, where $c=\mathbb E[xy]-\mathbb E[x]\mathbb E[y]$ and $\rho_1=\rho_2=|c|$. Let $C=\sum xyR(x,y)/4$, $d'=u_+-u_-$. Test (6) reduces exactly to
$$
 cC\ge0,\qquad -cC/p\le d'\le cC/(1-p).
 \tag{11}
$$
If both laws have atom floor $1/8$ and the same nonzero sign of $c$, the first test is unchanged. Allow an estimated law with floor $1/16$ here as well. Both endpoints and the row difference for a fixed reward move by $O(t)$ for TV change $t$, since the denominators stay away from zero and $c$ is Lipschitz. Clip the new difference into the new interval by adding a row constant of magnitude $O(t)$. This leaves $C$ unchanged. Use (8) to fit the cube, preserving all inequalities. Repeat for the other player and in both directions. The empirical law has the needed floor and sign and gives error at most $\varepsilon$ if $t\le c_1\min(\rho,\varepsilon)$ for an absolute small $c_1$. This and (7) prove the upper bound of (3).

For a matching sign cost use $P_\pm$ of Section 2 with $t=\rho$, with KL $O(\rho^2)$. For the other term use $p=1/2$, $c=1/8$ and vary $q$ from $1/2$ to $1/2+z$ for small positive $z$. These laws are $P=\pi\otimes\nu+cxy/4$, obey the floor, and have KL $O(z^2)$. Take
$$
 R(x,y)=1/2+xy/4+cx/4 .
$$
The initial difference $c/2$ meets the upper endpoint exactly, and the new difference is $c/2+z$. The pure plus deviation gains $z/2$, so changing rewards by less than $z/4$ cannot fix it. Take $z=12\varepsilon$ and apply binary testing. The larger of these two lower bounds is within a factor of two of their sum.

## 5. Entropy and the smallest joint cell

For logit play, always $\pi_i(x)\ge b$ by (5). The policy class in one stage is exactly the product laws with positive marginals satisfying $\lambda\log(\max_x\pi_i(x)/\min_x\pi_i(x))\le1$ for all $i$. Necessity follows from the cube. For sufficiency take rewards constant within each row at the log probabilities times $\lambda$ shifted to minimum zero.

### Transport in two steps

Suppose two realizable product policies have marginal log probabilities within $\eta$ uniformly, with $(m-1)\eta\le1$. Write $B=b^{m-1}$. For each player the two opponents' laws satisfy a log ratio bound $r=(m-1)\eta$ pointwise. First restore each old row mean $u$ under the destination law. Its uncorrected mean $v$ obeys both $u\ge e^{-r}v$ and $1-u\ge e^{-r}(1-v)$. If $v>u$ mix with the zero row by weight $(v-u)/v$, and if $v<u$ mix with the one row by weight $(u-v)/(1-v)$. This costs at most $1-e^{-r}\le r$.

Now the scalar $c$ of (5) belongs to
$$
 [-\lambda\min_x\log\pi(x),\ 1-\lambda\max_x\log\pi(x)].
$$
Clip it into the destination interval. The desired means move by at most $2\lambda\eta$. To increase one mean by $a>0$, the weighted total unused capacity in its entries is at least $a$. Allocate this increment up to capacity in each entry in succession. Each entry moves by at most $a/B$ since its weight is at least $B$. The same holds for decreasing a mean. In either direction the total cost is at most
$$
 (m-1)\eta+2\lambda\eta/B\le C\lambda\eta/B.
 \tag{12}
$$
Indeed $(m-1)e^{-(m-1)/\lambda}/\lambda\le1/e$.

By multiplicative Chernoff and a union bound the empirical marginal logs lie within $\eta/2$ of the truth for $N\ge C'\log(mA/\delta)/(b\eta^2)$ and $0<\eta\le1$. Project onto the realizable marginal class by minimizing maximum log error to the empirical marginals (use a uniform fallback if there are zeros). This compact minimization gives error at most $\eta$ on the good event. Apply (12) with $\eta=c\varepsilon B/\lambda$. This proves the upper half of (4). Using a joint TV bound followed by division by $B$ would lose the uniform constants in this argument.

### Rare-cell alternatives

Take as baseline in each marginal a single low action of expected reward zero and $A-1$ high actions of reward one, realized by tables independent of the opponents. The low probability is $b$. Equation (5) forces **every** feasible table to have these same zero and one entries, since the spread is one and opponents have full support.

For any one player raise its low reward only when every opponent takes the low action, from zero to $u=4\varepsilon$. Keep other rewards fixed. Its low row mean increases by $uB$. In the resulting product policy the other marginals stay fixed. Their log spreads still force their complete tables to equal their baseline tables. Thus the modified table witnesses inverse distance at least $u$ to the baseline and to every other player's alternative. In the actual generating games, all opponents have fixed logit responses independent of play and the remaining response is uniquely determined.

Changing one low expected reward by $uB$ tilts one log weight by $v=uB/\lambda\le1$. For original mass $p$ its log normalizer is $F(v)=\log(1-p+p e^v)$. The one-draw KL to the baseline is $vF'(v)-F(v)\le epv^2/2$, by integrating $tF''(t)\le tep$ for $0\le t\le v$. With $p=b$ we obtain the $\log(m/\delta)$ cost by Section 2.

To obtain $\log A$ when $A\ge4$, use a second family. Only the first player now has $\lfloor A/2\rfloor$ low rows and all remaining rows high at baseline. Opponents still have a single low action each. For the first player, any one low row has mass at most $2b$ by the explicit softmax formula. Modify just one of its low rows on the same rare opponents' profile. At least one low row stays at zero and a high row stays at one. Every untouched low row is thus forced to zero in every inverse table for this policy. Distinct alternatives are again separated by $u$, with KL to baseline at most $ebv^2$. The log cardinality term follows, or is covered by the first family for bounded $A$. Combining the bounds proves (4).

The exponential cost does not require collecting joint-action counts. A scalar mean can hide a large entrywise change at the boundary of the reward cube. Observing only a small forward logit error cannot rule this out.

### A matching interior law

Fix $0<s\le1/2$ and restrict all log spreads in reward units to at most $1-s$. Equivalently an inverse table with entries in $[s/2,1-s/2]$ exists, as is seen by choosing constant rows. The target is still the **entire** inverse in the original cube. Write $b_s=1/(1+(A-1)e^{(1-s)/\lambda})$. For $\varepsilon\le c_0\lambda$, the order, with constants allowed to depend only on $s$, becomes
$$
 \frac{d+\log(1/\delta)}{\varepsilon^2}
 +\frac{\lambda^2\log(mA/\delta)}{b_s\varepsilon^2}.
 \tag{13}
$$

For the upper bound fit a product policy in this class within $c_s\varepsilon$ in joint TV and $c_s\varepsilon/\lambda$ in maximum marginal log error to the product of empirical marginals. With a sufficiently large multiple of (13), (7) and the multiplicative binomial bound guarantee that the truth qualifies. If fitting fails use the uniform policy. The fitted and true laws differ by at most twice each tolerance. Take any source reward and hold its scalar $c$ in (5) fixed. Add a row constant to give exactly the required logit means in the destination, at cost at most $4c_s\varepsilon$. The corrected table may protrude from the cube by this amount. Mix with the destination's interior table by weight $4c_s\varepsilon/(s/2+4c_s\varepsilon)$. Equality (5) is preserved with a mixed scalar. This gives the upper bound in both directions for small enough $c_s$.

For the first lower term use the distribution packing of Section 3. Its marginal log spreads times $\lambda$ are at most $1/2$ on reducing $c_0$ if necessary. The player used to witness separation is uniform in all worlds, so the same tie test applies. Give each other player constant rows realizing (5) in the source world. For the second lower term use both families from Section 5 with high reward $1-s$ and low reward zero. This time raise one low row by $8\varepsilon$ **everywhere**. The log tilt is $8\varepsilon/\lambda\le1$, and the baseline low masses are at most $2b_s$. Between different players' alternatives, the changed player's constant-row table has a logit mean difference wrong by $8\varepsilon$ in the other world, independently of the opponents. For two changes of different rows of the same player use one high row and a row changed in just one world. Repair costs at least $4\varepsilon$. This gives (13), including comparisons to the baseline.

In particular, for a fixed interior margin and fixed temperature the exponential dependence on $m$ disappears, even though the target still contains boundary rewards.

## 6. Dynamics without a simulator

We give sufficient sample sizes. We do not claim sharp dependence on $H$ or coverage. Let
$$
 L=\sum_i A_i,\quad D=\prod_i A_i,\quad
 \ell=\log(16HSL/\delta).
$$
Assume every state at every stage has probability at least $\kappa>0$ under the expert. In Nash play every positive marginal entry is at least $\beta$. In QRE play every marginal entry is at least $\beta$ and there is one true feasible reward tensor with all entries in $[\xi,1-\xi]$, $0<\xi\le1/2$. In CCE play assume $\rho_i\ge\rho$ at every state and stage, $0<\rho\le1$. All these are promises. Exact ties, zeros and the coverage of rationalization states matter.

Choose a tolerance $t$ equal to $c\varepsilon/H$ for Nash, $c\xi\varepsilon/H$ for logit, and $c\rho\varepsilon/H$ for CCE, with a sufficiently small numerical $c$. Use $0<\lambda\le1$ in the logit case. The following episode counts suffice up to universal factors:
$$
 \begin{split}
 N&=\left\lceil\frac C\kappa\left[
 (d_*+\ell)(t^{-2}+HS)+J_*
 \right]\right\rceil,\\
 K&=HL\left\lceil C(S+\ell)/(\kappa t^2)\right\rceil .
 \end{split}
 \tag{14}
$$
Here $d_*=L$ for product play and $D$ for CCE. Take $J_*=\ell/\beta$ for Nash, $\ell/(\beta t^2)$ for QRE, and $(S+\ell)/t^2$ for CCE. Terminal transitions need not be sampled. Degenerate parameters may be bounded using a smaller tolerance. Product cases with polynomial inverse margins thus require only polynomially many episodes, including for arbitrary interactions in transitions. Section 4 already excludes removing $D$ in general CCE. A player with a rare action can make even the product problem expensive. For example the support test with that action available only at a state of exogenous probability $\kappa$ gives a two-point cost of order at least $\log(1/\delta)/(\kappa\beta)$ by the same KL calculation.

### Learning the reduced models

At each cell $(h,s)$ use empirical expert marginals for product play and the empirical joint law for CCE. If data are insufficient use any fixed fallback. Write $p_{hs}$ for expert state occupancy. With probability at least $1-\delta/4$ every visit count is at least $Np_{hs}/2$ by a binomial bound. For any fixed cell, conditional on its visit indicators across episodes, the action draws there are independent samples from the conditional policy. Apply (7) per cell and union bound, with no independence required across cells. Except on an additional event of probability at most $\delta/4$, each estimated law has TV error at most $t$ and its KL **to** the true law is at most $C_1(d_*+\ell)/(Np_{hs})$. The same budget includes exact Nash supports by the miss bound, or logit marginal log error at most $t$ by multiplicative Chernoff, by adjusting constants. Use all subsequent online episodes independently conditional on this fit.

Here is why the fitted policy visits each cell with at least half its original probability. Write $P,Q$ for true and fitted trajectory laws under the same dynamics. Write $h^2(P,Q)=\sum(\sqrt P-\sqrt Q)^2$. For conditional action laws let $e_{hs}$ denote their squared Hellinger distance in this convention. We use
$$
 h^2(P,Q)\le 10\sum_{h,s}p_{hs}e_{hs}.
 \tag{15}
$$
For clarity, stop a trajectory tree at the first prefix with $Q>4P$ in prefix mass, or at its end. The squared distance of the stopped tree equals the sum over internal prefixes of $\sqrt{PQ}$ times the local squared distance. This telescopes by the affinity identity $h^2=2-2\sum\sqrt{PQ}$. Genuine transition steps contribute zero. Before stopping, $\sqrt{PQ}\le2P$. Restoring the subtree at an early stop can add at most $2\sqrt{PQ}\le4(\sqrt P-\sqrt Q)^2$ there. Sum these contributions to get (15). [Foster, Han, Qian and Rakhlin, Lemma F.2](https://papers.neurips.cc/paper_files/paper/2024/file/4b6908c6695009dd84846e273d6c2607-Paper-Conference.pdf#page=28) already prove one-sided subadditivity of squared Hellinger distance with constant seven. Common transitions leave only the occupancy-weighted action terms in their inequality. This is the stopped likelihood-ratio method for trajectory comparison, also used in [FRL-644](https://frontierrltheory.com/questions/frl-644.html).

Squared Hellinger is at most KL in either direction, for example by Jensen on the affinity. Thus the right side of (15) is at most $10 C_1 HS(d_*+\ell)/N$. With (14) it is less than $\kappa(1-1/\sqrt2)^2$. Grouping trajectories according to whether they visit a cell only decreases squared Hellinger by Cauchy–Schwarz. This proves the occupancy assertion.

For each stage and each player-action pair $(i,x)$ run a batch of the size inside the ceiling defining $K$, using the fitted policy up to that stage. There play $x$ for player $i$ and draw the opponents jointly from their fitted marginal, conditional on the state. This gives state counts simultaneously for all $s$. Estimate the distribution of the next state at each cell. The target is
$$
 T^i_h(\cdot\mid s,x)=\sum_y\nu_{ihs}(y) T_h(\cdot\mid s,x,y).
$$
By the occupancy bound, Chernoff, (7) on next states and a union bound, all sampling errors are at most $t$ in TV with failure probability at most $\delta/4$. Replacing the true opponents by the fit costs at most another $t$ by contraction. In CCE play also estimate the obedient transition $T^0_h$ directly from expert visits, averaging over all joint actions. The CCE term $J_*$ in (14) covers this estimate by (7), using the last $\delta/4$ of failure probability. Alternatively one additional batch per stage with no deviation estimates $T^0_h$ up to $2t$. No sample conditions on a particular joint action.

Use the estimated policy and these stochastic kernels in the tests below. The estimates need not come from a common fitted transition tensor. The tests define a set directly in the reward cube. On exceptional data return a fixed singleton if the set is empty or a required logarithm is undefined.

## 7. Transporting every rationalizing reward through time

Fix a player. In formulas below, time and state are implicit, primes denote the destination model, a subscript $+$ denotes the next-stage value, and all terminal values beyond $H$ are zero. Distances between matched transition rows are at most $2t$. The policy distances used below are at most $t$ in TV. For any continuation of span at most $H$, changing the kernel thus costs at most $2Ht$. Write $e=(1+2H)t$.

**Nash.** The optimal unilateral values obey
$$
 Q_x=\mathbb E_\nu R(x,Y)+T^i_x V_+,\qquad V=\max_x Q_x .
$$
Backward induction shows feasibility is exactly the supported maximizer test at every cell. Take a feasible tensor and add to each row
$$
 a_x=(\mathbb E_\nu-\mathbb E_{\nu'}) R(x,Y)+(T^i_x-T^{i\prime}_x)V_+ .
 \tag{16}
$$
These shifts are bounded by $e$ and preserve every $Q$ and $V$ exactly by backward induction. Supports agree. Apply (8) with $e$ everywhere, which scales all action differences by the same positive factor since the remaining horizon is fixed. The cost is at most $2e$. Repeat in reverse. The correction uses the span of a single continuation and does not sum a new error at every earlier stage.

**QRE.** Use the same $Q$ equation with soft optimal value $V=\lambda\log\sum_x\exp(Q_x/\lambda)$. The test is $Q_x=V+\lambda\log\pi_i(x)$ at every cell. With $j$ stages left the value lies in $[j\lambda\log A_i,j(1+\lambda\log A_i)]$ by comparison to always playing uniformly and the entropy upper bound. In (16) also add $\lambda(\log\pi_i'(x)-\log\pi_i(x))$. This preserves $V$ and the destination test exactly, with cost at most $a=e+\lambda t$. For a fixed policy the test with auxiliary $V$ is affine. Transporting the true interior table gives a fitted witness with margin at least $\xi-a\ge\xi/2$. In either direction mix the corrected reward with the destination interior witness at weight $a/(a+\xi/2)$. Mixing the values as well proves feasibility, and the total distance to the original is at most $a+2a/\xi$.

**CCE.** Let
$$
 V=\mathbb E_P R+T^0 V_+,\qquad
 W=\max_x\{\mathbb E_{\nu_i} R(x,Y)+T^i_x W_+\}.
$$
The committed-deviation test is $V\ge W$ everywhere. The committed player optimizes a finite MDP, so allowing randomization or history in this deviation does not change $W$. With $j$ stages left put $U=j/2$. In both models the correlation norms are at least $\rho/2$, since their differences are at most $6t$. For the destination construct (9) with denominator **16** throughout, giving a table $B'$ in $[1/4,3/4]$ of obedient mean $1/2$ and deviation means at most $1/2-\rho/32$. Take
$$
 z=\frac{64e}{\rho+64e},\qquad
 a_0=(\mathbb E_P-\mathbb E_{P'})R+(T^0-T^{0\prime})V_+,\qquad
 R'=(1-z)(R+a_0)+z B'.
$$
Here $a_0$ is common to every action at the cell, with magnitude at most $e$. The tensor is in the cube since $(1-z)e\le z/4$. Its obedient value equals $(1-z)V+zU$ by induction. The deviating value is at most $(1-z)W+zU$. Indeed, substitute this bound on the continuation in each action. The change of opponents and kernel costs at most $(1-z)e$, the correction costs at most another $(1-z)e$, and the baseline saves $z\rho/32=2(1-z)e$. This verifies every suffix constraint. Distance is at most $e+z$ and the argument is symmetric. All three errors are at most $\varepsilon$ for the stated choices of $t$.

## 8. What could experiments identify?

Even perfect inverse-set recovery does not recover the generating reward. Without transfers, positive player-specific scaling preserves unregularized incentives whenever the rewards stay in the allowed range. A first-stage term $g_i(s,a_{-i})$ independent of the player's own action is invisible to unilateral comparisons even with transfers and arbitrary dynamics. For example, let $g$ be the indicator of a specified action of player one. At the first stage compare the two games
$$
 (R_1,R_2)=(g,g),\qquad (R_1,R_2)=(g,1-g).
$$
Use $1/2$ for both players thereafter. One game has identical interests, the other is constant-sum. Both have exactly the same unilateral rankings from every start, for every transition law, even after the same known additive bonuses. In particular all Nash correspondences agree. Unknown selection among equilibria cannot guarantee identification of the literal type. Neither arbitrary on-policy data nor learner-controlled rollouts resolve this.

There is no model-independent unit of intervention. We specify one, calculate both its limitations and its power, and distinguish a **transition design** from a **measurement**. These results concern unregularized play.

* Fix a player $i$, write $A_i$ for its action count and $B_i=\prod_{j\ne i}A_j$ for the number of opponents' profiles. An experiment may start at any $(h,s)$ in a known transition design. The other players are committed to a common deterministic Markov profile in both alternatives. Compare two deterministic own Markov plans. An exact measurement gives the **difference** of expected total payoffs. A binary measurement compares this difference to a known price, allowing either answer at equality.
* Even the smaller menu of pairs differing just at the starting cell suffices for the ranks and constructions below. A binary comparison of this form can be implemented by known action transfers and observation of an equilibrium action at the start, if such transfers and starts are available. Use zero transfer at prescribed actions, a penalty larger than $4H$ at forbidden actions and a charge of magnitude at most $H$ on one of the two allowed initial actions. Future prescribed play is forced by backward induction, as are the other players' actions. The two permitted actions encode the comparison. Only thresholds in $[-H,H]$ are needed. This is a stronger experiment than the passive trajectories in (1)–(4).
* For any fixed menu the invisible subspace is the kernel of the matrix with rows equal to differences of expected state-time-action occupancy vectors. Indeed the return is their pairing with the reward. Exact identification modulo this kernel costs precisely the rank in scalar linear measurements. A basis suffices. With fewer, even adaptive deterministic queries on the transcript of the constant $1/2$ table leave a nonkernel direction annihilated by all rows asked. A small nonzero multiple still fits the cube. The exact-count lower bound refers to worst-case exact recovery, with no side information about the selected equilibrium. With additional prior restrictions the relevant fiber is the intersection with those restrictions.

### A closed form for one fixed dynamics

Say that a cell $(t,z)$ is **sensitive for $i$** if from some strictly earlier start two own plans against the same opponents induce different probabilities of visiting that cell. Otherwise call it insensitive. Let $I_i$ count insensitive cells. In particular all first-stage cells are insensitive. Set $u_{H+1}=0$. The entire kernel consists exactly of tables
$$
 R_h(s,x,y)
 =u_h(s)-T_h(\cdot\mid s,x,y)u_{h+1}+g_h(s,y)
 \tag{17}
$$
with $g$ zero at sensitive cells and $g_h(s,y_0)=0$ at a fixed reference opponents' action $y_0$. Its dimension and the scalar measurement count are
$$
 HS+I_i(B_i-1),\qquad
 HS A_i B_i-HS-I_i(B_i-1),
 \tag{18}
$$
respectively. This linear calculation is on differences in the ambient vector space.

For sufficiency the first two terms telescope in expectation. At insensitive cells both visit probability and the opponents' action conditional on a visit agree. For necessity assume all unilateral comparison differences vanish, and take $u$ to be the value from each cell under fixed reference actions $(x_0,y_0)$. Subtract the telescoping part. The residual vanishes on these reference actions. Against arbitrary opponents at the start and reference play thereafter, changing just the initial action forces the residual to be independent of that action. Thus it is some $g_h(s,y)$ with the stated normalization.

At a sensitive cell one may witness the probability difference with a single initial switch and common future own plan. To see this, change one cell of an own policy at a time. A nonzero change in visit probability at a switch is its effect conditional on reaching the switched cell times the probability of reaching it, which is common. Restart there. Compare the two plans twice, making all play reference from stage $t$ onward except for a choice of $y$ versus $y_0$ by the opponents at $(t,z)$. Subtract the two null comparisons. The visit difference times $g_t(z,y)$ is zero. Hence this residual vanishes. Finally, using reference play recovers $u$ uniquely and then $g$, proving (18).

The first two terms in (17) are classical potential shaping. The extra degrees of freedom depend on **where interaction can change reach probabilities**. They can be computed without enumerating all Markov plans. For a target $(t,z)$ start with the span of the indicator of $z$ at $t$. At each earlier stage $h$, the vectors to span are the probabilities of reaching the target from each state under all deterministic continuations. If $v$ ranges over a basis of the next span, propagate $T_h^\alpha v$ for statewise joint-action choices $\alpha$. For each $v$ it suffices to take a reference choice and all changes of a single row, since arbitrary row changes add about the reference. Linearity in $v$ proves the span recursion. Before propagating, test whether any row difference at a fixed state and opponents' move, changing just $x$, is nonzero on this basis. Such a test detects some actual continuation by linearity. Conversely the initial-switch argument proves detection of every sensitivity. There are at most $S$ basis vectors per stage. This is polynomial in the explicit transition table size in arithmetic operations.

## 9. Two transition designs attain the universal limit

Suppose $H,S\ge2$. Label states $0,\ldots,S-1$, and give each player's actions binary labels including both zero and one. The universal invisible subspace, intersecting over all transition designs, is
$$
 R_1(s,x,y)=g(s,y),\qquad R_h(s,x,y)=c_h\quad(2\le h\le H).
 \tag{19}
$$
Here subscripts denote stages for a fixed player. Its dimension is $SB_i+H-1$. No single transition design suffices. Exactly two suffice simultaneously for all players. They are deterministic and time independent.

Use a **reset** design which always goes to state zero. All visits strictly after a start are insensitive, so its kernel consists of rewards independent of the player's own action. Use a **switch** design which stays at the current state if the parity of the joint labels is odd and goes to zero otherwise. At every positive state any one player can choose between these two successors against any fixed opponents. Every cell after the first stage is sensitive, including state zero. For a table invisible under both designs, (17) in the second design and own-action independence in the first imply $u_{h+1}(s)=u_{h+1}(0)$ for every positive state $s$ and $h<H$. Substituting in (17) gives (19). Conversely (19) is invisible for any dynamics.

To see minimality, even ignoring later residuals, a single design always has kernel dimension at least $HS+S(B_i-1)$ by (18). Its excess over $SB_i+H-1$ is $(H-1)(S-1)>0$. With $H=1$ or $S=1$ the starts alone see all within-row action differences, and no later cell can ever be sensitive. One design then suffices and the universal kernel is arbitrary own-action-independent terms at every cell.

### An explicit stable basis

The exact number of measurements for $H,S\ge2$ and player $i$ is
$$
 r_i=HS(A_i-1)B_i+(H-1)(SB_i-1).
 \tag{20}
$$
This is the table dimension minus the dimension of (19). Here is a basis avoiding any ill-conditioned matrix inverse.

In each row $(h,s,y)$ choose a reference own action $x(y)$ giving even parity. Write $b_h(s,y)=R_h(s,x(y),y)$. In the reset design measure every other action against $x(y)$, using identical continuations. The returns differ by just their immediate reward difference. This is the first term of (20).

For each $t\ge2$, in the switch design start at $(t-1,z)$ with $z>0$ and fixed opponents $y_0$. Compare staying at $z$ with resetting to zero. At stage $t$ prescribe opponents $y$ at $z$ and $y'$ at zero, and choose the corresponding even-parity reference actions at both states. Both paths coalesce at zero at the next step, or terminate. The initial reward difference is already measured. Subtracting it gives
$$
 b_t(z,y)-b_t(0,y').
$$
Take all $z>0,y$ with $y'=y_0$. Also take $z=1,y=y_0$ with each $y'\ne y_0$. This uses $(S-1)B_i+B_i-1=SB_i-1$ differences, determining every level relative to $b_t(0,y_0)$ by at most two corrected comparisons. These are genuine single-switch comparisons against common opponents. In particular the menu spans the full observable quotient.

If each measurement has absolute error at most $\gamma$, every own difference has error at most $\gamma$. Each level relative to its anchor has error at most $2\gamma$. For a nonreference row at zero the two comparisons from state one use the same initial actions, so their initial correction cancels. Thus every entry relative to its anchor has error at most $3\gamma$. Use one anchor per first-stage row and one per later stage as prescribed in (19). This is a canonical coordinate system with $r_i$ free entries. The sup norm in these coordinates lies between the sup distance modulo (19) and twice that distance, by anchoring or taking differences. If a cube representative is required, project each group to the set of anchored vectors of range at most one, including the zero anchor. A nearest vector in the sup norm is within twice the preceding error of the truth and can be shifted into the cube.

With binary prices the order of queries is
$$
 \Theta\left(\left(\sum_i r_i\right)\log(1/\varepsilon)\right)
 \tag{21}
$$
for uniform recovery modulo (19). All measured differences in this construction lie in $[-2,2]$. Bisect to accuracy a sufficiently small constant times $\varepsilon$ for the upper bound. Thresholds need not exceed $H$. For the lower bound hold the anchors at $1/2$ and vary every free entry independently in $[1/4,3/4]$ on a grid of spacing $5\varepsilon$. Distinct points are more than $2\varepsilon$ apart even modulo (19). A binary transcript of length $n$ decodes at most $2^n$ such points for any fixed coins and tie convention. Averaging over the grid gives the same order for randomized recovery with success at least $2/3$ on every table.

If a protocol additionally gives **absolute** payoff measurements, $SB_i+H-1$ independent anchors per player suffice and are necessary after exact quotient recovery. One may read the designated immediate anchor rewards. Equivalently, a known outside payoff and a comparison with a forced one-stage outcome can approximate each anchor by bisection. With only unilateral comparisons no number of transition changes supplies those anchors.

## 10. Competition and cooperation after quotienting

Here are explicit type tests for two players. The passive ambiguity goes beyond the example of Section 8. On binary actions $x,y\in\{0,1\}$ put
$$
 F=1/2-(x+y)/8+xy/16,\qquad G=1/2-x/8+y/8+xy/16 .
$$
Compare $(F,F)$ and $(G,1-G)$. Both players have strict dominant action zero in both games. Yet the interaction coefficients are nonzero, with the same sign in the first game and opposite signs in the second. Use these tables in the first stage at all states and constant halves later. Even knowing the unperturbed Markov Nash correspondence for **all** transitions leaves the types ambiguous. For full support in a single observed equilibrium, a common matching payoff on two signs and the corresponding constant-sum matching game both admit uniform independent play.

For the active experiment, call a game strategically cooperative if positive player-specific scalings and addition of universally invisible terms can make the two rewards identical. Call it strategically competitive if they can make their sum constant. These are definitions modulo incentives. Literal equality of the original payoffs is a different question. Any resulting real tables can be brought into the cube by a common small positive scale and constant shifts.

For $H,S\ge2$ let $\Phi$ take each first-stage matrix at each state to all its anchored rectangle differences
$$
 R(s,x,y)-R(s,x,y_0)-R(s,x_0,y)+R(s,x_0,y_0),
 \qquad x\ne x_0,\ y\ne y_0 ,
$$
and each later stage to **all** state and action entries less a single reference entry for that stage, omitting the reference. Use the same joint-action order for both players. Let $v_i=\Phi R_i$ and
$$
 k=S(A_1-1)(A_2-1)+(H-1)(S A_1 A_2-1).
$$
This map has rank $k$ by setting reference entries, first-stage reference rows and columns to zero. Its kernel is exactly the sum of the players' invisible subspaces. Indeed a matrix with vanishing rectangles is a sum of a row and a column effect. At later stages only constants disappear. Therefore
$$
 \begin{array}{ll}
 \text{strategically cooperative} &\iff v_1=a v_2\text{ for some }a>0,\\
 \text{strategically competitive} &\iff v_1=-a v_2\text{ for some }a>0 .
 \end{array}
$$
For example in the first case write $R_1-aR_2$ as a sum of two invisible terms and move one to each side. For $H=1$ or $S=1$ use just the rectangles at every cell. Both zero gives both types, exactly one zero gives neither, and noncollinear vectors give neither. With a promise of one type and nonzero vectors, any coordinate of nonzero magnitude determines the answer through the sign of its product. Under noisy recovery, both corresponding coordinates must be distinguishable from zero for this test. With no separation promise arbitrarily small interactions can change the answer.

Even for the **promised type alone**, two fixed designs are necessary when $H,S\ge2$. Given a single design, take a common potential term $Z=u_h-T_h u_{h+1}$ with nonconstant terminal-stage potential. It is invisible to both players by telescoping and has nonzero projection $\Phi Z$ because of the final stage. Compare rewards $(1/2+\alpha Z,1/2\pm\alpha Z)$ for small $\alpha>0$. All unilateral comparisons agree, including under known prices. This covers any fixed first design with no prior observations.

The deterministic worst-case number of exact unilateral measurements to decide the promised type is $\Theta(k)$. Equations (19)–(20) give an upper bound since $r_i\le 2k$. For the lower bound follow the zero-difference transcript for fewer than $k$ measurements, even allowing arbitrary designs. Restrict tables $Z$ to the $k$-dimensional subspace above on which $\Phi$ is injective. There is a nonzero $Z$ killed by every occupancy difference asked, whichever player it concerns. The two signs of the same construction give identical transcripts. In the degenerate cases use $k=HS(A_1-1)(A_2-1)$ and within-cell differences for the upper bound.

These tests describe what stronger, priced unilateral experiments can recover. In the original passive protocol, given exact expert behavior and dynamics, a property of the generating reward is identified precisely when constant over the compatible set, or over its intersection with known restrictions. The examples exhibit failure even with unusually rich passive information. Other restrictions, including known payoff structure or a specified equilibrium-selection law, need separate analysis.

## 11. One random design can decide type for a fixed game

There is a quantifier distinction. Two fixed designs cover **all** games simultaneously. For any game fixed before randomization, a single random design suffices for the strategic type, even without the promise that it is one of the two types. This statement uses **exact** scalar measurement and exact comparisons with zero. It does not extend our noisy guarantee to a random inverse.

Assume $H,S\ge2$. Choose an integer $M\ge2$. Draw each nonterminal transition row independently. Its first $S-1$ entries are independent uniform draws from $\{1,\ldots,M\}$ divided by $2SM$, and the last entry is the remainder. For any fixed nonconstant state vector $f$ the expectation of $f$ under a row has probability at most $1/M$ of equaling any prescribed number. Indeed some coordinate of $f$ differs from its last coordinate, and conditioning on the other entries leaves a nonzero affine slope. We show a failure probability at most
$$
 \frac{2(H-1)S+3}{M}.
 \tag{22}
$$
Continuous draws in the same intervals give success almost surely.

First, with failure probability at most $2(H-1)S/M$, both players can affect the probability of every cell after the first. Test each target with an initial switch just one step earlier at a fixed state, keeping opponents fixed. Apply the row bound to its indicator. On the sensitivity event, by (17) the sum of the two invisible spaces consists of
$$
 Z_h(s,a)=u_h(s)-T_h(\cdot\mid s,a)u_{h+1}+J_h(s,a)
 \tag{23}
$$
where $J$ is zero after the first stage and is a sum of row and column terms at the first stage. Call the linear space on the right $K_T$, defined even if sensitivity fails. It contains $\ker\Phi$. Take any linear projection with kernel $K_T$. Using measurements from a basis as in Section 8, both players' projections are determined because the respective invisible spaces are contained in $K_T$ on the sensitivity event. It remains to prove that passage from the universal quotient to this smaller quotient preserves the dimension of the span of the two given payoff classes with high probability. Injectivity on their span preserves all linear relations, including positive and negative proportionality.

Here is the proof, without conditioning the row bounds on sensitivity. Take a fixed lift $E$ of that span on which $\Phi$ is injective, of dimension at most two. We bound the probability that $E\cap K_T$ contains a nonzero vector. A zero-dimensional lift needs no check. At stages $h\ge2$ take each lifted table modulo a stage constant. If all those stages vanish identically on $E$, (23) forces $u_h$ constant at every $h\ge2$ by backward induction, then all first-stage rectangles vanish. Thus a surviving table in $E$ must be zero.

Otherwise let $q\ge2$ be the latest stage where some lifted table varies over states or actions. For a table in $E\cap K_T$, later stages are constant and hence $u_{q+1}$ is constant. Its stage-$q$ table must depend only on state. If restricting to such tables cuts the dimension, the possible survivors lie on at most a fixed line. For a **fixed line**, including an initially one-dimensional lift, take its own latest varying stage. Action variation there is impossible for a survivor. If the table there is state-only and nonconstant, $u_q$ at that stage equals this state vector plus a constant, using $q$ now for that line's latest varying stage. At stage $q-1$, the table plus the transition expectation of this state vector must be independent of actions if $q>2$, or have zero rectangles if $q=2$. In either case take one action difference or rectangle. It contains one independent row with nonconstant test vector, so survival has probability at most $1/M$. If there is no varying later stage, the first-stage argument above applies.

It remains to treat a plane on which all tables at $q$ are state-only. Let $F$ be the linear map from this plane to those state vectors modulo constants, of rank one or two. At stage $q-1$ take one required action difference or rectangle at each of two distinct states. Each test is a random linear functional on the plane, independent of the other, with a fixed term from the earlier reward. On any fixed vector outside $\ker F$ it vanishes with probability at most $1/M$.

* For rank two the first test is nonzero as a functional except with probability at most $1/M$, by evaluating it on one fixed nonzero vector. Conditional on that test, the second vanishes on its null line with probability at most $1/M$. Otherwise there is no nonzero survivor.
* For rank one, test values on $\ker F$ are deterministic. If either functional is nonzero there, take it first. Its null line is then outside $\ker F$ except for zero, and the other functional vanishes on that line with probability at most $1/M$. If both vanish on $\ker F$, the first confines survivors to this fixed line except with probability at most $1/M$. Apply the fixed-line argument separately and add the two failure probabilities.

This proves (22) by a union bound, with room in the constant. Using both measurement bases takes $O(k)$ exact measurements. No randomization over a single design restores exact recovery of the whole quotient for every fixed game at positive guaranteed success probability. For a reward drawn uniformly in the cube, the full menu in a given design is a linear map whose kernel strictly contains the universal kernel. On almost every fiber through the cube, the conditional density is uniform with respect to relative volume. Any one guessed universal class has relative volume zero there. Equivalently use linear coordinates and Fubini along a lost direction. Integrating over the design and any decoder coins proves the claim for measurable protocols. This last argument concerns exact reward recovery, with only the menu data and no extra prior observations.

## 12. Related results and limits of the claims

In particular, [Barbara et al., Theorems 3.1, 3.2 and 4.1](https://arxiv.org/pdf/2602.04397v2#page=4) already separate the support cost from the distribution cost in two-player general-sum games. Their losses in $[-1,1]$ convert to rewards in $[0,1]$ by $R=(1-L)/2$. The change simply rescales the sup distance. Their lower bound uses $\log(1/\delta)$ for support and their upper includes $\log(A/\delta)$, with logarithmic factors suppressed. Section 3 uses a multi-hypothesis deletion experiment for the $\log(d/\delta)$ support term at fixed sample size and a product-density packing for the player dependence. Their zero-sum and approximate Nash results concern separate targets.

The equilibrium constraints, potential transformations, support issue and use of linear rank have substantial precedents. The [Nash inverse equations of Freihaut and Ramponi](https://arxiv.org/pdf/2411.15046v1#page=5) and the reward transport in [Metelli, Lazzati and Restelli](https://arxiv.org/abs/2304.12966) motivate Sections 2 and 7. [Liao et al., Theorem 2.7](https://arxiv.org/pdf/2601.12707v1#page=11) already give a Hausdorff confidence-set result for logit observations with two-player zero-sum payoff structure. Our rate (4) concerns arbitrary separate bounded payoff tables and ambient sup distance. The [strategic identification problem of Bergerault, Kone and Ramponi](https://arxiv.org/abs/2610.21912) also motivates asking which observations carry information about incentives.

[Freihaut and Ramponi, v4, Section 4](https://arxiv.org/pdf/2411.15046v4#page=8) reduce the problem to dynamics averaged over opponents. Their Theorem 4.1 gives a rank criterion for recovering a common opponent-averaged reward up to a constant from two quantal-response experiments. Theorem 4.2 treats estimation of the induced transitions. Proposition 4.3 gives two-environment rank conditions under linear separability. In Sections 9–11 the observer can choose starts, commit opponents and price unilateral comparisons. With these additional measurements two fixed transition designs recover a quotient for arbitrary stage-dependent tables.

[Lu, Schwartz and Givigi](https://arxiv.org/abs/1401.3907) study potential shaping in general-sum stochastic games. Identifiability across environments and the role of rank have been studied by [Cao, Cohen and Szpruch](https://arxiv.org/abs/2106.03498), [Rolland et al.](https://arxiv.org/abs/2209.10974) and, for constrained problems, [Schlaginhaufen and Kamgarpour](https://proceedings.mlr.press/v202/schlaginhaufen23a.html). [Hwang and Rey-Bellet](https://arxiv.org/abs/1602.06648) analyze strategic decompositions modulo nonstrategic terms. Our calculation fixes a priced unilateral menu, allows arbitrary Markov opponents common to both plans, and counts its invisible coordinates and measurements. A change of observation model can change every one of these counts.

The manuscript gives proposed mathematical results. The finite computations check examples and identities. The formal certificate has its own narrower scope. No priority or completed human review is claimed.
