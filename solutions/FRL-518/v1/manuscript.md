# Ranking by the strongest separating comparison

For the [pointwise question](../../../questions/FRL-518/v1), define $F(x)=\sqrt{1/2-x}$ for $0\le x\le1/2$, put $\Delta^u_{ii}=0$, and compute
$$
D_{ij}=\max_{u,k}|F(\Delta^u_{ik})-F(\Delta^u_{jk})|,\qquad
W=\max_{\text{spanning trees }G}\sum_{\{i,j\}\in G} D_{ij}^{-2}.
$$
The maximum runs over trees on the labeled items, with no need to know the true ranking to evaluate the formula from the gaps. There is no query of an item against itself. The diagonal convention means that $k=i$ or $j$ is a direct comparison against the known value $1/2$. Every $D_{ij}>0$ for distinct items, because their direct margin is positive.

For $N\ge2$, $M\ge1$ and $0<\delta\le1/8$, the candidate bounds are
$$
\boxed{\quad
\frac{\operatorname{kl}(1-\delta,\delta)}{32}W
\ \le\ \mathcal Q_\delta(P)\ \le\
544\log(16N/\delta)W .
\quad}
$$
Here $\operatorname{kl}$ is Bernoulli relative entropy, and $\operatorname{kl}(1-\delta,\delta)\ge\tfrac12\log(1/\delta)$ in this range. For one item the answer and the empty sum are zero.

## 1. What the tree measures

Place the items in the true order. Strong stochastic transitivity (SST) and complementarity make each judge's win-probability rows coordinatewise nonincreasing down this order, including diagonal $1/2$. To see this, compare two items against an opponent above both, below both, or between them. The outside cases are SST, with complementarity for the stronger opponent. The inside case follows from the signs. Conversely such row monotonicity and complementarity imply the non-strict SST inequalities. A gap across an interval of ranks dominates every gap inside that interval, for the same judge.

For any adjacent pair $i\succ j$, the two entries against an outside opponent $k$ are on the same side of $1/2$. The larger difference between the two square roots of success probabilities and the two square roots of failure probabilities is the difference of square roots of the **smaller** probabilities. This follows by rationalizing the differences, whose numerators agree and whose denominators are smaller on the smaller-probability side. It holds at deterministic endpoints by continuity. Thus $D_{ij}$ is exactly the largest difference in either Bernoulli square-root coordinate, including direct comparison with $1/2$.

Let $e$ be any adjacent cut and $i,j$ lie on its opposite sides. For each judge, every witness against an opponent inside the rank interval $[i,j]$ has square-root difference bounded by $F(0)-F(\Delta^u_{ij})$, since both gaps are in $[0,\Delta^u_{ij}]$. Against any opponent outside, monotonicity of gaps on that side and monotonicity of $F$ show that the difference for the two endpoints of $e$ is bounded by that for $i,j$. Hence $D_{ij}\ge D_e$. The edge across $e$ between the two adjacent items has largest inverse-square weight among all edges crossing that cut. The true order path is therefore a maximum weight spanning tree. More explicitly, insert any missing path edge into a tree and remove another edge on the new cycle crossing its cut. No other path edge crosses that cut. This preserves all previously inserted path edges and never decreases weight. It follows that
$$
W=\sum_{e\ \mathrm{adjacent}}D_e^{-2}.
$$

## 2. A separate alternative for each cut

Fix two adjacent items and a judge. Replace their probabilities against every outside item by their arithmetic mean, in both corresponding rows, completing reverse comparisons by complementarity. Replace their mutual comparison by a fair coin. Do this for every judge. Equivalently average the two adjacent rows, then the corresponding columns. Columnwise row order survives the first averaging, because adjacent entries are replaced by a number between them. The second averaging takes common nonnegative combinations of columns. The resulting matrix has complementary entries and two identical rows and columns. It is weakly ordered for both adjacent orders.

For each judge mix this matrix with weight $\lambda\in(0,1)$ on the fixed comparison matrix giving probability $3/4$ to the better item in the **swapped** order and $1/4$ to the worse. The resulting alternative is strictly ordered and satisfies SST, including triples with the two modified endpoints. It can change all entries, but tends to the pooled matrix as $\lambda\downarrow0$.

For any universally correct procedure with finite expected stopping time at $P$, let $n_z$ be the expected number of calls to query $z$ there. For every alternative $Q_\lambda$ above,
$$
\sum_z n_z\operatorname{kl}(P_z,Q_{\lambda,z})\ge b_\delta:=
\operatorname{kl}(1-\delta,\delta).
$$
Indeed truncate at a deterministic time $t$ with stopped histories padded. The chain rule adds only the queried Bernoulli divergences, since conditional decisions follow the same algorithm at either instance. Reduce by data processing to the event that the true $P$ order has been output by $t$. Its limiting probability at $P$ is at least $1-\delta$, and under the swapped order at most $\delta$. Taking the limit and using binary divergence monotonicity proves the inequality. Infinite expected time is already covered by the lower bound.

Take $\lambda$ to zero **after** fixing the instance and expected counts. There are finitely many query types. At a pooled parameter zero or one, the original parameter is identical, so divergence still tends to zero there. For an unchanged entry it vanishes. For an exterior entry with original row values $x,y$ the limiting divergence is at most
$$
\operatorname{kl}(x,(x+y)/2)\le
(\sqrt x-\sqrt y)^2+(\sqrt{1-x}-\sqrt{1-y})^2\le2D_e^2 .
$$
For the first inequality put $v=(x+y)/2$. From $\log t\le t-1$,
$x\log(x/v)\le x-v+(x-v)^2/v$, and the last fraction is at most $(\sqrt x-\sqrt y)^2$ by $(\sqrt x+\sqrt y)^2\le2(x+y)$. Sum both bits, using zero contributions when both masses vanish. On the direct pair orient $x\ge1/2$. We have $\operatorname{kl}(x,1/2)\le4(x-1/2)^2\le8D_e^2$ by the same calculation and rationalization.

Thus $b_\delta\le8D_e^2$ times the total expected calls incident to either endpoint. A query touches at most four adjacent edges. Dividing by $D_e^2$ and summing proves the lower bound, including fully deterministic judges.

## 3. The pointwise upper bound

The infimum is over procedures correct on **every** instance. The procedure that is fastest at a particular instance need not be fastest at every other one. We exhibit a countable family of procedures, each universally correct, and bound the cost of a member for each $P$. A member contains a guessed permutation, a witness for each consecutive pair, its orientation, and a positive dyadic threshold $b_e\le1$. It receives no true probabilities or gaps as inputs. On the instance being bounded, choose a member whose permutation is correct, whose witnesses attain $D_e$ and whose dyadic numbers obey $D_e/2<b_e\le D_e$.

A witness contrast is a difference of square roots of two success probabilities for the same judge and opponent, or the reverse difference for failures. Orient it so that it is positive in the conjectured order. For a direct comparison take the appropriate coordinate against the known $1/2$. For *any* instance where the pair is ordered in reverse, this contrast is nonpositive by row monotonicity, regardless of the opponent's position.

Set $L=\log(16N/\delta)$. At stage $j=0,1,\ldots$, draw fresh independent samples, using
$$
n_{e,j}=\lceil16\cdot2^j L/b_e^2\rceil
$$
for each unknown bit probability in the witness. Accept the guessed order if every estimated contrast exceeds $b_e/2$. Otherwise run the next stage.

For an empirical Bernoulli frequency $\widehat x$ based on $n$ draws,
$$
\Pr\{|\sqrt{\widehat x}-\sqrt x|\ge u\}\le 2e^{-nu^2},\qquad u>0.
$$
The standard Chernoff bound on each tail has exponent $n\operatorname{kl}(z,x)$ at the tail boundary $z$. This dominates $n(\sqrt z-\sqrt x)^2$, since Jensen's inequality gives divergence at least minus twice the log of the Bernoulli affinity, at least twice one minus that affinity. Empty tails and deterministic bits satisfy the bound immediately.

A wrong guess has an inverted adjacent pair in its own list. Whenever both coordinates on that pair are estimated to square-root error strictly less than $b_e/4$ it cannot pass. At the targeted instance every pair passes whenever its coordinates have those errors. By a union bound, error in a stage of either type is at most $4N e^{-2^j L}$. The sum over stages is less than $\delta/2$. No union bound over the family of procedures is needed because each procedure has its own guarantee.

In parallel, alternate individual queries with a fallback. The fallback polls every pair using judge one, in full sweeps. At sweep $r$ use radius $\sqrt{\log(4N^2r^2/\delta)/(2r)}$ around each empirical mean, and stop when every interval excludes $1/2$ and the decisions give a consistent order. Hoeffding and summing $r^{-2}$ bound the probability of any erroneous sign by $\delta/2$. Positive margins ensure almost-sure termination and finite expected time on every instance. For example, after the radii are below half the minimum margin, the probability of an unfinished sweep is at most a finite sum of exponentially decreasing deviation probabilities. Output the first accepted answer. All procedures in the family are therefore universally correct.

At the targeted instance the chance of reaching stage $j\ge1$ is at most $4Ne^{-2^{j-1}L}$ by the previous stage's failure, using a virtual primary run if the fallback has already stopped. Since $n_{e,j}\le17\cdot2^jL/b_e^2$, two coordinates and alternating the fallback cost at most $272\cdot2^j LW$ queries at that stage. Now
$$
\sum_{j\ge1} 2^j 4N e^{-2^{j-1} L}
\le4N\sum_{j\ge1}(2e^{-L})^j\le1.
$$
This proves the claimed expected cost. In particular no continuous real advice about the unknown means is required.

## 4. Comparison to the reference scale

At either endpoint $i$ of an adjacent edge $e$, $D_e\ge\max_u\Delta^u_e/\sqrt2$ by the direct witness. Hence $D_e^{-2}\le2M/\sum_u(\Delta^u_e)^2\le 2H_i$. Charge each path edge to its upper endpoint to get $W\le2\sum_i H_i$. There can be a large separation, even for two items if only one judge is accurate. For three items and one judge take $p_{12}=1/2+\varepsilon$, $p_{23}=3/4$, $p_{13}=1$, with $0<\varepsilon<1/4$. The first two items can be distinguished against the third with square-root difference $1/2$, while the direct margin goes to zero. The SST constraint makes this a valid witness. Both neighboring separations stay bounded below.

The pointwise quantifier matters. With two items and one strong judge hidden among $M$ weak ones, a single universal procedure may have to search. To see this, randomize the strong label uniformly and the sign fairly. Let that judge have margin $1/4$ and all others margin $1/(100M)$. Couple up to $s=\lfloor M/4\rfloor$ queries with a fictitious all-fair run, using the same random seed. Its set of queried labels meets the strong label with probability at most $s/M$. Until that happens, each draw disagrees with a fair draw with probability at most $1/(100M)$ under common uniforms. The chance of a correct answer by $s$ in the true mixture is at most $1/2+s/M+s/(100M)$ since the fictitious transcript is independent of the sign. Universal correctness forces a fixed positive probability of running past $s$ on average. Some instance therefore costs $\Omega(M)$ although its pointwise $W$ is bounded. This rules out interpreting the upper bound as one simultaneous guarantee.
