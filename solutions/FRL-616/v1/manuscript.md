# How many batches does Markov self-play require?

Consider $K$ independent resets of a finite-horizon zero-sum Markov game, with a fixed or known start law, $S$ states, $A$ maximizing and $B$ minimizing actions per stage, horizon $H$, rewards in $[0,1]$, both players controlled during data collection and a single pair of Markov policies as output. A batch algorithm can set the number and the full experimental plans of its next episodes from all previous batches and shared random bits. Within a batch, no outcome from one episode may affect another. Arbitrary state and history adaptation *within* each episode is allowed. The estimate after the last batch can use all data. We study sample complexity for the final duality gap. This is the difference between the best start payoff against the output minimizer and the worst start payoff secured by the output maximizer. There is no constraint on regret during training.

Can a pair of Markov policies attain an error of order $\sqrt{H^3 S(A+B)/K}$ up to logarithms? We obtain two different answers depending on the order of the quantifiers.

* For a fixed game, two batches suffice once the sample size is large enough. One batch can fail even at well-conditioned games. The exact logarithms are in §§6–7.
* Uniformly over games, every fixed batch budget can incur the full action product. In fact at $A=B=n$ and error $1/n$, the proposed lower bound forces at least $\widetilde\Omega(n^{1/5})$ batches for the desired sample scaling at fixed $H\ge4$ and $S\ge3$. The question with unrestricted adaptation is left open.
* Sections 7–8 locate the sample threshold for a class with a bounded one-stage error modulus. It grows quadratically with that bound, allowing constants depending on the dimensions.

The following result gives an obstruction for any bounded number of batches. It applies to unrestricted computation and deterministic, publicly known rewards. Even the transitions have only two possible next states at any of the unknown cells. In particular the obstruction survives when the transition support and all but the actual Bernoulli parameters are disclosed.

## 1. A path inside a matrix

Fix $k\ge1$, $A\ge k+1$, $B\ge k+1$. Independently sample an ordered list of distinct rows $i_0,\dots,i_k$ uniformly without replacement and similarly distinct columns $j_1,\dots,j_k$. Use the following payoffs specified by their action on a probability vector $y$ of columns:
$$
 (M_\theta y)_{i_0}=1/k-y_{j_1},\qquad
 (M_\theta y)_{i_l}=y_{j_l}-y_{j_{l+1}}\quad(1\le l<k),\qquad
 (M_\theta y)_{i_k}=\theta y_{j_k}
$$
with $\theta\in\{0,1\}$ and all remaining rows zero. Payoffs lie in $[-1,1]$. Only the first row in the list has a dense baseline. The $2k$ remaining single-entry terms lie on alternating pairs
$$
 (i_0,j_1),(i_1,j_1),(i_1,j_2),\ldots,(i_k,j_k)
$$
with signs alternating, and the last entry multiplied by the hidden bit.

At bit zero the matrix value is zero. A zero row secures it and the uniform distribution over the displayed columns attains it. At bit one the value is $1/(k(k+1))$. The uniform distribution over all displayed rows secures this payoff by telescoping. Give column $j_l$ mass $(k+1-l)/(k(k+1))$, and put the residual half on any unlisted column. This attains the bound.

Write $g_\theta(y)=\max_a(M_\theta y)_a-\operatorname{val}(M_\theta)$. Put $c=1/(4k^2)$. A decoder given the labels of the path predicts zero if $y_{j_k}\ge 3/(4k)$ and one otherwise. Every mistake costs at least $c$. For bit zero sum the first $k$ row payoffs, obtaining $1/k-y_{j_k}$, and divide by $k$. For bit one, $3/(4k)-1/(k(k+1))\ge1/(4k)$. The learner need not know the labels for this argument.

## 2. Many independent paths in an online game

Use $H\ge4$ and $S\ge3$. The states consist of one fixed initial state, a winning state and $D=S-2$ ordinary contexts. From the initial state at time one enter a uniform context. The winner stays put and earns reward one per step, all other rewards being zero. At each context and active layer $h=2,\ldots,m+1$, $m=\lfloor H/2\rfloor$, put an independent hidden path matrix with an independent fair bit. From this cell the probability of entering the winning state at the next step is
$$
                p_{ab}=\frac{1}{2H} + \Delta M_\theta(a,b),
                \qquad 0<\Delta\le \frac{1}{4H}.
$$
Otherwise stay in the current context. After the active layers there are no further chances to win.

At each active cell the one-step matrix for the true optimal continuation is a constant plus $\Delta L_{hs}M_\theta$, where
$$
        L_{hs}=H-h-v^*_{h+1}(s)\ge H/8 .
$$
Indeed $H-h\ge H/4$ and even the probability of winning at any later layer under any play is at most $m/H\le1/2$. The same union bound implies that the probability of being at any given active cell is at least $1/(2D)$ under any joint policy, including the policy which greedily maximizes this one-step matrix against the reported columns.

Decode each bit from the reported column distribution at that cell as in §1. Write $Z\in[0,1]$ for the fraction of incorrect bits among the $mD$ cells. By telescoping the true optimal continuation along the just-described greedy play against the output minimizer,
$$
   \text{Nash gap}\ \ge
   \sum_{h,s}\Pr_{\rm greedy,y}(s_h=s)\Delta L_{hs}g_{\theta_{hs}}(y_h(s))
   \ \ge\ \frac{H^2\Delta}{192 k^2} Z .
   \tag{1}
$$
The sum ranges over active cells and $m\ge H/3$. The first inequality uses the fact that the value secured by the output maximizer is at most the game value. The residuals at all other cells vanish. Thus recovery of a constant fraction of the bits is necessary. The greedy policy exists as a comparison, without giving the algorithm the hidden game.

## 3. Comparing a single cell

Allow an arbitrary, fully adaptive pilot of $N$ online episodes followed by at most $2k$ batches, with $K$ episodes in total. Include the case $N=0$. Padding by empty batches and by discarded experiments covers fewer episodes. Use the joint law $\mathbb P$ of the random game, all learner randomness, transcripts and report. Fix **one** active cell. Form a different comparison law $\mathbb Q$ for each designated cell, leaving the prior and all other cells unchanged. At the designated cell use the baseline $1/(2H)$ in the pilot. In batch $b=1,\ldots,2k$ use the matrix with its dense baseline row and only the first $b-1$ edges. These comparison laws are experiments for bounding distances and need not be stationary Markov games.

The designated bit never enters the comparison data. Even given all path labels and the learner's randomness, the comparison report cannot predict it with success probability above one half.

Consider a specific batch, including its random length. Under the comparison, the past through the preceding batch uses at most the first $b-2$ edges and the dense row if $b>1$. In the order
$$
             i_0,j_1,i_1,j_2,\ldots,j_k,i_k
$$
it therefore uses at most the first $b-1$ labels. Condition on that prefix, all other cell parameters, the learner seed and past batches. The remaining row and column lists are still independent uniform ordered samples from their unused labels. Every omitted edge, starting at edge $b$, has **both** endpoints among those remaining labels. Its conditional probability of agreeing with a given action pair is at most $1/((A-k)(B-k))$.

This last argument applies separately to each episode in the batch. The probability of reaching the designated cell is at most $1/D$. Conditional on reaching it, the action pair may depend on this episode's earlier observations, but no earlier observation in that episode uses the designated matrix. Neither the action rule nor the earlier observations can use outcomes of other episodes of the current batch. In bounding the expected sum over this batch we do not condition on these other outcomes. In particular we do not reveal earlier episodes in a batch before applying the uniform-suffix argument. The random length is already fixed by the conditioning. In the pilot the entire path is hidden even between episodes.

Write $\rho=(A-k)(B-k)$. A comparison Bernoulli success probability and its true counterpart both lie in $[1/(4H),3/(4H)]$. Their directed relative entropy is at most $8H$ times the squared difference in probabilities, by the chi-square bound. In the pilot the expected squared difference conditional on a visit is at most
$$
      \Delta^2\left(\frac{2}{A k^2}+\frac{4k}{A B}\right).
$$
Use $(u+v)^2\le 2u^2+2v^2$ on the dense and sparse terms, with at most $2k$ distinct edges. In a later batch the dense row cancels, and the corresponding bound is $2k\Delta^2/\rho$ by disjointness. The chain rule for the *augmented* distributions yields
$$
 D_{\rm KL}(\mathbb Q\|\mathbb P)
 \ \le\ \frac{8H\Delta^2}{D}\left[
      N\left(\frac{2}{A k^2}+\frac{4k}{A B}\right)
       +(K-N)\frac{2k}{\rho}\right].
 \tag{2}
$$
For clarity, first expand the chain rule conditionally on the full game labels, bits and random seed. Each contribution is the expectation under $\mathbb Q$ of a local Bernoulli divergence or zero. After expansion use the coarser conditioning above to bound the expectation of each batch sum. This order avoids any independence assumption about actions given the complete transcript. There is no multiplication by the number of batches or cells.

## 4. What the comparison forces

Let
$$
  T=N\left(\frac{2}{A k^2}+\frac{4k}{A B}\right)
            +(K-N)\frac{2k}{(A-k)(B-k)}
$$
and take $\Delta=\min\{1/(4H),\sqrt{D/(256 H T)}\}$ for $K\ge1$. The right side of (2) is at most $1/32$. By Pinsker's inequality the true probability of an error at the designated cell is at least $3/8$. This holds one cell at a time under the same true prior, with no need to couple the different comparison laws. Hence $\mathbb E_{\mathbb P} Z\ge3/8$ and $\mathbb P(Z\ge1/4)\ge1/6$. By averaging there is one fixed game on which this last event occurs with probability at least $1/6$ over the learner and online experiment. By (1), on that event the reported gap is at least
$$
   \frac1{768 k^2}
       \min\left\{\frac H4,\sqrt{\frac{H^3 D}{256 T}}\right\}.
   \tag{3}
$$

In particular, to guarantee gap at most $\varepsilon<H/(3072 k^2)$ with failure probability less than $1/6$, it is necessary that
$$
       T\ge\frac{H^3 D}{256\cdot768^2 k^4\varepsilon^2}.
   \tag{4}
$$
Several implications have different quantifiers.

* If $N=0$ and $2k\le\min(A,B)$, a strategy with at most $2k$ batches needs
$$
       K\ge\frac{H^3 D A B}{2048\cdot768^2 k^5\varepsilon^2}.
$$
Thus any **fixed** number of batches retains the entire action product at sufficiently small target accuracy, even though data collection may be centralized. If the number of batches is odd, take the ceiling of half that number for $k$.
* At $A=B=n$, $H,S$ fixed and $\varepsilon=1/n$, an action-sum guarantee up to logarithms requires at least $\widetilde\Omega(n^{1/5})$ batches in the worst case. Indeed unless the batch count already exceeds a constant times $\sqrt n$, condition (4) applies with $k$ the ceiling of half that count, with the constant chosen sufficiently small for the stated accuracy. Substitution gives $k^5\gtrsim n/\operatorname{polylog}(n)$. This is a final-policy lower bound, without any restriction on the regret during training.
* With $k=1$ and $A\ge B\ge2$, (4) implies $N+K/B=\Omega(H^3 S A/\varepsilon^2)$ since $T\le 8(N+K/B)/A$. At each fixed choice of dimensions, any pilot with $N=o(K)$ followed by at most two batches therefore needs $\Omega(H^3 S A B/\varepsilon^2)$ in the uniform small-error problem, with an absolute implied constant after a dimension-dependent threshold. Exchange players and replace rewards by their complements for $B>A$.

The obstruction concerns the amount of **interaction between batches**. It leaves fully adaptive online learning unrestricted. The hard games can vary with the target accuracy and the sample budget.

## 5. One more batch can change the power of the action count

The same finite family has a direct algorithm. Take $B\ge4k$, $A\ge k+1$ and suppose the family and $\Delta$ are known, with all path labels and bits unknown. Given $0<\delta<1$ put
$$
       \ell_*=\log(100 H D(A+B)(2k+1)/\delta).
$$
There is a $2k+1$ batch learner returning an **exact** Markov equilibrium with probability at least $1-\delta$ using at most
$$
 \left\lceil\frac{4096 D A k^2\ell_*}{H\Delta^2}\right\rceil
  +2k\left\lceil\frac{4096 D (A+B)\ell_*}{H\Delta^2}\right\rceil
 \tag{5a}
$$
episodes. All cells in a layer, and all layers, learn in parallel from the same batch of ordinary trajectories.

1. Play independent uniform actions everywhere. In each active cell, condition on the row but average over the column. The first row in the path has mean success probability above the baseline by $\Delta(1/k-1/B)$. Intermediate rows have zero shift and the last has shift $\theta\Delta/B$. Hence the first row leads by at least $\Delta/(2k)$. Recover $i_0$ by the largest empirical mean.
2. At each odd edge $2l-1$, $1\le l\le k$, fix row $i_{l-1}$ and sample uniform columns. The smaller entry identifies $j_l$ by the minimum conditional mean, with separation $\Delta$ even for the first edge.
3. At each even edge $2l$, fix $j_l$ and sample uniform rows, testing rows outside the known list. A unique upward shift $\Delta$ reveals $i_l$, with the sole exception that at $l=k$ there is no shift when the bit is zero. A threshold at the baseline plus $\Delta/2$ handles both cases. The last row need not be identified in the zero case.

Use the first batch size in (5a) for step 1, and the common remaining batch size for each single edge in alternating order. Arbitrary defaults specify the policies after inconsistent data. On successful decoding, at bit zero use any row outside $i_0,\ldots,i_{k-1}$ and the uniform distribution on $j_1,\ldots,j_k$. At bit one use the displayed saddle of §1. The resulting strategy pair is an equilibrium by backward induction, since the scaling in §2 is positive.

Here are details of the probability estimate, stated with $B\ge4k$. Conditional on the previous batches, every context is reached with probability at least $1/(2D)$ at every active layer, and the sampled coordinate is uniform among at most $A$ or $A+B$ choices, respectively. For the first batch put $d=k$ and $C=A$, and for each later batch put $d=1$ and $C=A+B$. At the indicated sizes, except with probability $e^{-\ell_*}$ per test, counts are at least $1024d^2\ell_* /(H\Delta^2)$ by the binomial lower tail. Conditional on the episodes reaching the cell and selecting this coordinate, the recorded successor indicators are independent Bernoulli variables with mean at most $1/H$. The other action, if randomized, is averaged out. Bernstein bounds each empirical mean error by $\Delta/(8d)$ except with probability $2e^{-\ell_*}$. Union over cells, tested coordinates and batches proves the guarantee.

For the precise comparison take $B\ge4k$, $A\ge2k$ and $\Delta=1536k^2\varepsilon/H^2$ for $0<\varepsilon\le H/(6144 k^2)$. Now (1) at $Z\ge1/4$ is at least $2\varepsilon$. The zero-pilot argument using (2) gives failure probability at least $1/6$ for some member of this **same family** whenever
$$
   K\le\frac{H^3 D AB}{2048\cdot 1536^2 k^5\varepsilon^2}
$$
and at most $2k$ batches are used. In contrast (5a) costs
$O(H^3 D(A+B)\ell_*/(k^2\varepsilon^2))$.
In particular, for every fixed $k$, a single additional batch suffices on this family to replace the product by the sum up to a logarithm. This last comparison does not claim such an upper bound for arbitrary games.

## 6. One batch fails even on a fixed, well-conditioned game

Use the same winning-state construction as in §2, now with $A,B\ge2$ and $\Delta=1/(4H)$. At each active cell choose an independent uniform row $i$ and column $j$, and an independent uniform real $z\in[1/2,1]$. The matrix equals $z$ at $(i,j)$ and one where **neither** label matches, and is zero everywhere else. This prior is the same at every sample size. With $t=y_j$, the row player's best payoff is $\max\{zt,1-t\}$. The optimal column mass is $t_z=1/(1+z)$ and the value is $z/(1+z)$. The local loss is at least $|t-t_z|/2$. The maximizing player obeys the symmetric error bound. Changing the special mass to its optimum costs first norm exactly twice that change, by moving probability to or from the complementary block. Including the scaling $\Delta L_{hs}\ge1/32$, the one-stage error-bound constant used below is at most 128 in all these games. At inactive cells every policy is optimal.

Fix a one-batch algorithm at budget $K$. Let
$$
  d=\frac1{4\lceil\sqrt{K/(HDAB)}\rceil}.
$$
Partition $[1/2,1]$ into equal intervals of length $2d$, pairing each point in a left half with its translate by $d$ into the right half. Endpoints of measure zero can be assigned arbitrarily. For one designated cell, condition on the interval, the within-half coordinate and all other parameters, leaving its half-bit fair. The learner is not given this conditioning information. Testing may use it.

Only the probability at $(i,j)$ changes, by $\Delta d$. Before visiting the designated cell the actions of each fixed episode are independent of its labels, conditional on the other cells. The expected number of visits to that pair, averaged over the labels, is at most $K/(DAB)$. This uses the single batch and the distinct state-time parameters. Include both labels, the conditioning information and the learner's random seed in the laws being compared, integrating over their common distribution. As in §3 their KL divergence between the two half-bits is at most
$$
        8H(\Delta d)^2 K/(DAB)\le 1/32 .
$$

Pinsker gives total variation at most $1/8$. Thus even with the testing information, classification by whichever of the two target masses is closer to the reported $y_j$ errs with probability at least $7/16$. The target masses differ by at least $d/4$, so an error costs at least $d/16$ in unscaled local payoff. As in §2, if $Z$ is the fraction of cells with such an error then the start gap is at least $Hd Z/3072$. With probability at least $1/6$ we have $Z\ge1/4$. For $K\ge HDAB$ the gap is therefore at least
$$
          \frac1{98304}\sqrt{H^3 DAB/K}
$$
with probability at least $1/6$ under the common prior.

Let $f_K(M)$ denote the probability of this large gap for the fixed game $M$. Reverse Fatou for functions bounded by one gives
$\int\limsup_K f_K\,d\pi\ge\limsup_K\int f_K\,d\pi\ge1/6$.
Consequently, for any sequence of one-batch learners there is one fixed game where the displayed lower bound holds with probability at least $1/7$ for infinitely many budgets. This is a statement about the coefficient of $K^{-1/2}$, and it rules out a universal coefficient times $\sqrt{H^3 S(A+B)\log(32HS(A+B)/\delta)}$ by taking large equal action counts and fixed $\delta<1/7$. A multiplier diverging with $K$ could eventually conceal any fixed action ratio. We therefore retain the exact logarithms in our pointwise comparison.

## 7. An action-sum bound on each fixed game

We now switch to an arbitrary finite game. It has $H$ decision times, $S$ states per layer and $A,B$ actions respectively, a known start law, and observed rewards in $[0,1]$. Given the state and joint action at a layer, the next state and reward can be dependent. The unknown Markov kernels are the same in fresh episodes. The duality gap uses initial-law averages. All computation is unrestricted. Against a time-dependent Markov policy there is a time-dependent Markov best response by backward induction.

Write $L\ge1$ for a common error-bound modulus at the true equilibrium matrices. For each player at each state, the distance in first norm to the corresponding optimal strategy polytope must be bounded by $L$ times one-sided matrix exploitability. Such a finite number exists for each fixed finite game by [Hoffman's inequality](https://nvlpubs.nist.gov/nistpubs/jres/049/4/V49.N04.A05.pdf) applied to the systems of linear inequalities defining the optimal strategies. No uniqueness, support condition or full mixing is required.

**Upper theorem.** There is a two-batch algorithm, given neither the modulus nor the equilibrium values, such that with probability at least $1-\delta$ its pair of Markov policies has duality gap
$$
     \le 100\sqrt{H^3 S(A+B)\log(32HS(A+B)/\delta)/K}
$$
as soon as $K\ge C_2 L^2$. The threshold coefficient can depend exponentially on $H$. A second algorithm takes at most $H+1$ batches and has the same conclusion with $C_{H+1}$ polynomial in $H,S,A,B,\log(1/\delta)$. Both constants are independent of the least positive state visitation probability, for either player or the experimenter. Together with the preceding section this identifies the pointwise batch threshold, in the sense of a common leading coefficient and a game-dependent onset. Neither theorem gives the unrestricted uniform minimax bound.

### Controlling error over all policies

For a state-action trajectory law denote by $I$ the expected sum of known nonnegative costs $u_h(s,a,b)\le 2$. Take two models $P,\bar P$ with a common initial law. The squared Hellinger distance convention is $\sum(\sqrt p-\sqrt q)^2$. Suppose each successor kernel has squared Hellinger discrepancy at most the corresponding $u_h(s,a,b)$. Use the same joint Markov policy in both models. Let $I_P,I_{\bar P}$ denote the respective costs.

The squared Hellinger distance of the two state-action trajectory laws is at most $\sqrt{I_P I_{\bar P}}$. Indeed telescope the loss in affinity at each transition, obtaining a sum of conditional squared distances weighted by square roots of the two prefix masses. Cauchy–Schwarz across all prefixes and times gives the result. The norm difference inequality applied to square-root trajectory densities multiplied by the square root of the realized total cost gives
$$
 \left|\sqrt{I_P}-\sqrt{I_{\bar P}}\right|
 \le \sqrt{2H}(I_PI_{\bar P})^{1/4}.
$$
If either cost vanishes both do. Otherwise with $z=(I_{\bar P}/I_P)^{1/4}$ we have $z^2\le1+\sqrt{2H}z$, so $z\le 1+\sqrt{2H}$. The two costs are within a factor $L_H=(1+\sqrt{2H})^4$ either way. We only include states and actions, since exploration need not use rewards within a trajectory.

Reserve $N=\lfloor K/4\rfloor$ preliminary episodes. In the two-batch algorithm keep all of this data. In the version with $H$ preliminary batches keep only the designated layer of each batch for estimation. Denote the resulting counts by $N_i$ for a joint cell $i=(h,s,a,b)$. Write $\bar P$ and $\bar r$ for the empirical laws and means, filling empty cells by any fixed successor law and reward in range. Set
$$
 \ell_0=\log(128 H S^2 AB/\delta),\qquad
 u_i=\min\{2,128 S\ell_0/(N_i\vee1)\}.
$$
With simultaneous high probability both the squared Hellinger errors and the squared reward mean errors are bounded by $u_i$. For a successor probability $p$, empirical $q$ with $n>0$ designated visits, use Bernstein in the form
$$
 |q-p|\le\sqrt{2p\ell_0/n}+2\ell_0/(3n).
$$
If $p\ge\ell_0/n$ square and divide by $p$ to bound the squared root difference. Otherwise bound it by $|q-p|$. Sum over successors. Use Hoeffding for mean rewards. Each estimate uses independent episodes within a single batch. Condition on the earlier batches and the visiting episodes for that cell, through their actions at that layer. All failures so far cost at most $2HSAB(S+1)e^{-\ell_0}$ by a union bound.

### Two choices of preliminary design

Write $F_0=HSAB$ for the number of joint cells. We give known numbers $J\ge1$ such that with probability at least $1-\delta/4$ the preceding confidence event holds and
$$
       \sup_d\mathbb E_d\sum u_i \le \alpha^2=J^2/K ,
        \tag{5b}
$$
where $d$ ranges over arbitrary joint Markov play in either the true or preliminary model. In particular the corresponding state-action paths at a common policy differ in first norm by at most $2\alpha$. We take $K\ge16 F_0$ and return arbitrary policies at smaller budgets.

**One preliminary batch.** Draw both actions independently uniformly at all states. For each joint cell let $w_i$ be its visitation probability. By the binomial lower tail, except with probability at most $F_0e^{-\ell_0}$, $N_i\ge Nw_i/2$ whenever $Nw_i\ge 8\ell_0$. This gives $w_i u_i\le256 S\ell_0/N$ in both cases. Relative to uniform play the probability of any prefix under any joint Markov policy grows by at most $(AB)^H$, by multiplying action density ratios. Thus using $N\ge K/8$ and the Hellinger comparison for the empirical model, we can take
$$
       J^2=2048 L_H (AB)^H F_0 S\ell_0 .
$$

**One preliminary batch per layer.** Set $n=\lfloor N/F_0\rfloor\ge K/(16 F_0)$. For exploration only, discard small successor entries of the preceding empirical layers, keeping a subprobability kernel, without renormalization. Retain an entry of empirical mass $q$ in a cell with $N_i>0$ exactly when $q\ge128 H^2\ell_0/N_i$. Discard every entry of empty cells. For each joint cell in the next layer compute its maximal surviving visitation probability $\chi_i$ by dynamic programming through this truncated model. Run a maximizing policy for $n$ fresh episodes for that particular target. Complete the policy arbitrarily off the surviving prefixes. Keep the visits to the target in this block only. All targets in one layer are planned before running the batch. We do not need to observe an indicator of survival under the estimated model.

On the confidence event, a retained entry satisfies $|q-p|\le q/(4H)$ for true probability $p$, and each discarded entry has $p\le256 H^2\ell_0/(N_i\vee1)$. Indeed with $t=\ell_0/N_i$ and $p\ge 128H^2 t$, Bernstein gives $|q-p|<p/2$. Thus for a retained entry $p\le2q$ and $|q-p|\le 2\sqrt{qt}+2t/3\le q/(4H)$. The discarded bound follows by contraposition for $p>256H^2t$. Empty cells obey it directly.

On every surviving prefix the true probability is between $1/2$ and $2$ times its truncated probability, by multiplying these bounds over at most $H$ layers. Here survival for a true prefix means that each realized transition was retained. Consequently the probability of reaching a target under its chosen policy is at least $\chi_i/2$, and under any policy the probability of reaching it on a surviving prefix is at most $2\chi_i$. Except for probability $F_0e^{-\ell_0}$, $N_i\ge n\chi_i/4$ whenever $n\chi_i\ge16\ell_0$. This lower-tail argument conditions on earlier batches with the preceding-layer confidence bounds, so does not condition on future confidence events.

Hence each cell contributes at most $1024 S\ell_0/n$ to expected cost on surviving prefixes. The probability of a first discarded edge there is at most $2048 S H^2\ell_0/n$. For $n\chi_i\ge16\ell_0$ these follow by multiplying $2\chi_i$ by the cell cost and the sum of discarded probabilities, respectively. For smaller $\chi_i$, use $u_i\le2$ and a total discarded probability at most one. Once a path is lost, the remaining cost is bounded by $2H$. Thus true expected cost is at most $5120 F_0 S H^3\ell_0/n$. Return to the **untruncated** empirical model for all subsequent calculations. Applying the Hellinger comparison once more, we may take
$$
         J^2=81920 L_H F_0^2 S H^3\ell_0 .
$$
Neither construction demands any minimum cell visitation probability. The preliminary failure probabilities in each construction sum to less than $\delta/4$.

### Choosing a fixed radius

Use $D_+=HS(A+B)$, $\ell=\log(32 D_+/\delta)$ and fix
$$
        P_0=100 H^3 D_+ J,\qquad R=P_0^{-6}.
$$
It suffices to have
$$
   \sqrt K\ge\max\{4\sqrt{F_0},6 L H^{5/2}J/R,48 H D_+\ell,16\ell/R\}.
   \tag{6}
$$
This is a condition for the proof only. The algorithm does not use $L$. In particular the coefficient of $L^2$ in a sufficient sample threshold is polynomial in $H,S,A,B,\log(1/\delta)$ for the second construction. The fixed radius allows a small, nonvanishing fraction of the leading statistical error to come from the preliminary estimates. In this part the letter $k$ denotes the size of each of two independent groups in **one** final batch, unrelated to the earlier path length.

### Finding an equilibrium in a small occupancy neighborhood

For a nonnegative array $g_h(s)$ set
$$
 \|g\|_{\rm path}=\sup_{\bar d}
       \left(\mathbb E_{\bar d}\sum_h g_h(s_h)^2\right)^{1/2}
$$
over the preliminary model's joint Markov policies, with statewise maxima over additional actions taken before this definition. The supremum is a dynamic program. This is a seminorm on signed arrays by the same formula. It is monotone on nonnegative arrays.

Put $F_h(s)=\max_{a,b}\sqrt{u_h(s,a,b)}$. At any chosen layer $h$ the controller can keep the prefix and then choose a maximizing action pair. Thus for any $\bar d$,
$\mathbb E_{\bar d} F_h(s_h)^2\le\alpha^2$, and $\|F\|_{\rm path}\le\sqrt H\alpha$. A useful propagation rule is this. If $0\le g_h\le e_h+\max_{a,b}\bar P_h g_{h+1}$ with $g_{H+1}=0$ and $e_h\ge0$, then
$\|g\|_{\rm path}\le H\|e\|_{\rm path}$. Indeed from any state bound $g_h$ by the maximal expected future sum of $e$ and its square by $H$ times the corresponding expected sum of squares. For each layer separately join the given prefix and a maximizing continuation. Then sum over the $H$ layers.

Let $Q^0,v^0$ be the preliminary equilibrium matrices and values, and $Q^*,v^*$ their true counterparts. The array
$g_h=\max_{a,b}|Q_h^0-Q_h^*|$
satisfies this recursion with $e=3HF$. The local mean reward error is at most $F$, transition first-norm error at most $2F$, and the matrix game value is Lipschitz. Thus $\|g\|_{\rm path}\le3H^{5/2}\alpha$.

Use the modulus $L$ defined above. For a minimizer the exploitability at that state is $\max_a (Q_h^* y)_a-v_h^*$. Use the analogous formula for the maximizer. At an equilibrium $(x_0,y_0)$ of the preliminary game these exploitabilities are bounded by $2g$ separately. Therefore a true Markov equilibrium exists with each player's displacement from the preliminary center at most $6 L H^{5/2}\alpha$ in the path seminorm of the statewise first-norm distance. This fact holds even at states unreachable in the preliminary model, since their displacements have zero cost there.

By (6) this displacement is at most $R$. Hence a true saddle supplies a comparator for each of the two policy searches.

### Designs and residual observations

Use two independent sets of $k=\lfloor(K-N)/2\rfloor$ additional episodes, one per player. We describe exploration against preliminary minimizer $y_0$. Let $D=HSA$ with $i=(h,s,a)$, and put
$$
 \xi=4\alpha+2\sqrt H R.
$$
In the preliminary dynamics take the occupancy $m$ maximizing $\sum_i\log(m_i+\xi)$ against $y_0$. By the usual flow polytope and its first-order inequality,
$\sum_i d_i/(m_i+\xi)\le D$ for all empirical occupancy arrays $d$ against $y_0$. Implement the maximizing array by its induced Markov policy and run it in the true model against $y_0$.

Let $y$ be any policy in the specified ball, and $u'$ any responding Markov policy. Denote by $d'$ the resulting row occupancy in either the preliminary or true model. Against the same row strategy at $y_0$ in the preliminary model the array $d$ satisfies $|d_i-d'_i|\le\xi/2$. Indeed changing only the opponent policy in the preliminary model costs first norm at most $\sqrt H R$ on paths by telescoping and Cauchy–Schwarz, changing only dynamics costs at most $2\alpha$ by (5b). Thus
$$
 \sum_{i:m_i\ge\xi} d'_i/m_i\le 3D,\qquad
 \sum_{i:m_i<\xi} d'_i\le3\xi D .
 \tag{7}
$$
For the first inequality bound $d_i/m_i$ by $2d_i/(m_i+\xi)$ and the change by $1/2$. For the second, bound $d_i$ by $2\xi d_i/(m_i+\xi)$ and the change by $\xi/2$.

At large cells $m_i\ge\xi$, true design visitation is at least $m_i/2$, so the counts are simultaneously at least $km_i/4$ except on an event of probability $D\exp(-k\xi/16)$. Estimate the expected $r+v^0_{h+1}(s')$ against $y_0$ by its sample mean there. Call the mean, estimate and variance $c_i,\hat c_i,\sigma_i^2$. Except with further probability $2De^{-\ell}$,
$$
 |\hat c_i-c_i|\le\sqrt{8\ell\sigma_i^2/(k m_i)}+4H\ell/(k m_i).
$$
For each cell condition only on the preliminary data and which independent episodes reached its state and picked that row, before selecting the independent column action. This gives the required independent outcomes. At smaller cells, and as a fallback at unvisited cells, take the preliminary model prediction. On the small cells the error is at most $3HF_h(s)$.

For every responding row policy in the preliminary dynamics the sum of variances weighted by its occupancy against $y_0$ is at most $3H^2+8H^3\alpha$. Here is a verification using true dynamics first. In the true process against $y_0$, take $Z_h$ equal to reward accumulated before layer $h$ plus $v^0_h(s_h)$. Its increment has conditional variance $\sigma_i^2$ given the history through the row selection. Its conditional mean $b_h$ is at most $3HF_h(s_h)$ by the preliminary equilibrium property. The argument giving $\|F\|_{\rm path}\le\sqrt H\alpha$ works in the true model too. Thus $\sum_h\mathbb E(b_h)_+\le 3H^2\alpha$, whence $\sum_h\mathbb E(-b_h)_+\le H+3H^2\alpha$. Squaring $Z_{h+1}=Z_h+\Delta_h$ and summing now gives
$$
 \sum_h\mathbb E\Delta_h^2\le H^2+2H(H+3H^2\alpha).
$$
Changing from true to preliminary dynamics costs at most $2H^3\alpha$ in this variance sum. More explicitly, for either dynamics compare its trajectory law with the true law at $y_0$, using the preliminary law at $y_0$ as an intermediary if needed. The upper bound $H^3(4\alpha+\sqrt H R)$ covers both comparisons. Hence $\sum d'_i\sigma_i^2\le 5H^2$ since $H(12\alpha+\sqrt H R)\le2$ by (6).

Equations (5b) and (7), followed by Cauchy–Schwarz separately on large and small cells, give simultaneously for every such array
$$
 \sum_i d'_i |\hat c_i-c_i|
 \le \sqrt{120H^2D\ell/k}+12HD\ell/k
       +3H\sqrt{3\xi D H}\alpha .
 \tag{8}
$$

### Corrected best responses

Fix a minimizer in the prescribed neighborhood. With true rewards and transitions let $Q^{\rm ref}$ denote the one-step matrix for continuation $v^0$, and let $W_h(s;y)$ be the true best-response value against $y$ less $v_h^0(s)$. Write $\Delta_h(s)=\|y_h(s)-y_{0,h}(s)\|_1$, and use $P_i^y$ for the transition obtained by averaging over the selected column distribution. Then $W_{H+1}=0$ and
$$
 W_h(s;y)=\max_a\{c_i+Q^{\rm ref}_h(s,a,\cdot)(y_h(s)-y_{0,h}(s))
             -v_h^0(s)+P_i^y W_{h+1}(\cdot;y)\}.
$$
Define $\hat W$ by replacing $c_i$ by $\hat c_i$, $Q^{\rm ref}$ by $Q^0$, and $P_i^y$ by $\bar P_i^y$. There is no clipping. This uses the second experiment to measure the response to the center and the first experiment to extrapolate away from it.

Since $|W_h|\le H$, replacing its transition by the preliminary law costs at most $2HF_h(s)$ locally. The maximized local part, excluding the continuation, has absolute value at most $3HF_h(s)+H\Delta_h(s)$ by comparison with the preliminary saddle at $y_0$. The propagation rule above therefore gives
$$
 \|W\|_{\rm path}\le H^2(5\sqrt H\alpha+R).
 \tag{9}
$$
The crude first-norm bound just used is sufficient for this step. For the actual prediction error we require a sharper inequality. For any vector $w$ bounded in absolute value by $H$, two probability vectors $p,q$ of squared Hellinger distance at most $u$ satisfy
$$
 |(p-q)w|\le 2\sqrt u\sqrt{q w^2}+Hu.
 \tag{10}
$$
Expand the difference of densities as $2\sqrt q(\sqrt p-\sqrt q)+(\sqrt p-\sqrt q)^2$ and apply Cauchy–Schwarz to the first term.

Subtract the two Bellman recursions, retaining the preliminary transition on $\hat W-W$. The absolute start error is bounded by the maximal empirical expected sum of
$$
 |\hat c_i-c_i|+3HF_h(s)\Delta_h(s)
       + |(P_i^y-\bar P_i^y)W_{h+1}|
$$
over row responses to $y$. This follows by backward induction from the Lipschitz bound for the maximum. The first cost is bounded in expectation by (8). The second costs at most $3H\sqrt H\alpha R$ by Cauchy–Schwarz. For the third apply (10) before averaging the column action. Sum under the preliminary path law and use Cauchy–Schwarz over all visits. Equation (5b) bounds the expected sum of $u$ by $\alpha^2$, and the expected sum of the squares of next-state offsets is at most $\|W\|_{\rm path}^2$. This is why the square-root density expansion is around the preliminary model. Combining the estimates gives, simultaneously over the entire ball, an absolute start error at most
$$
 B_A=\sqrt{120H^2D\ell/k}+12HD\ell/k
      +3H\sqrt{3\xi D H}\alpha+3H\sqrt H\alpha R
      +2\alpha H^2(5\sqrt H\alpha+R)+H\alpha^2 .
 \tag{11}
$$

Minimize the start-law expectation of $\hat W_1$ over the ball up to additive $K^{-1}$. Only existence of a sample-efficient procedure is asserted. The set is compact, nonempty and convex by the path seminorm. A finite implementation can use a covering mesh of the unrestricted policy product followed by nearest-point projection onto the ball in maximum statewise first norm. Projection increases the covering radius by at most a factor two by the triangle inequality. Indeed $\|\hat W\|_\infty\le 3H^2$ by summing absolute local bounds, and the objective is $4H^3$-Lipschitz in that metric by backward substitution. Thus a mesh of radius $1/(20H^3K)$ suffices. Alternatively globally optimize the continuous finite-dimensional criterion. As usual the analysis uses exact planning, with no computational complexity guarantee.

By the displacement bound the comparator can be taken to be a true equilibrium minimizer. Its true best-response value is the game value at the initial law. Consequently the chosen minimizer permits a true payoff at most that value plus $2B_A+1/K$. Apply the same construction with player roles reversed and reward $1-r$ on the second independent set to get the bound $2B_B+1/K$ in the opposite direction. The two output policies each condition only on the current state and layer. Their start duality gap is bounded by
$$
     2(B_A+B_B)+2/K.
 \tag{12}
$$

Finally (6) gives $k\ge K/4$, $k\xi\ge16\ell$, $\alpha\le R$ and $\xi\le6\sqrt H R$. Thus all the failure probabilities sum to less than $\delta$. Multiply (11) by $\sqrt K$. Its second term is at most one. Its remaining terms after the first two together are bounded by
$$
   3\sqrt{18}\,H^{7/4}\sqrt{D_+}\,J\sqrt R +16 H^{5/2}J R \le 1
$$
by the choice of $R$. The first terms on the two sides contribute at most $4\sqrt{240}\sqrt{H^3 S(A+B)\ell}$ to the scaled gap in (12), using $\sqrt A+\sqrt B\le\sqrt{2(A+B)}$. This proves the upper theorem with room to spare.

## 8. The exponent of the threshold

For a prescribed fixed batch budget $b\ge2$, set $k=\lceil b/2\rceil$. Fix $H\ge4$, $S\ge3$, $A=B=n\ge 4k$ and $\delta=1/8$. Suppose we require a coefficient $C$ independent of all dimensions in front of
$\sqrt{H^3 S(A+B)\log(32HS(A+B)/\delta)/K}$.
We show that with $n$ large enough, no $b$-batch learner can guarantee this with a threshold $o(L^2)$, even allowing that little-oh threshold to depend on the fixed dimensions.

Indeed use (3) with zero pilot. All unscaled path matrices for these dimensions belong to a finite collection, so their two one-stage error-bound moduli are bounded by a common finite $L_0\ge1$. Adding a constant to every entry has no effect and scaling by a positive scalar divides the modulus by that scalar. The dynamic games therefore have modulus at most $\max\{1,8L_0/(H\Delta)\}$ by §2. For all sufficiently large $K$ the square-root branch applies to $\Delta$ and this bound on the modulus is $C_n\sqrt K$ for a fixed positive constant. Every game in the lower-bound prior then belongs to the class with $L\le C_n\sqrt K$. A uniform onset $o(L^2)$ would have passed at budget $K$.

But the lower-bound coefficient from (3) grows linearly in $n$ at fixed $k,H,S$, whereas the required upper coefficient grows only as $\sqrt{n\log n}$. Choose $n$ so that the first is strictly larger. The error probabilities $1/6$ and $1/8$ contradict the proposed guarantee. The same argument applies if the threshold is a function of the least admissible modulus, since those moduli tend uniformly to infinity on this particular family. Indeed every base matrix has a suboptimal strategy for at least one player, the minimum positive distance-to-loss ratio from one such witness per matrix is positive by finiteness, and the scaling factor in every active game is at most $H\Delta$. Thus the quadratic dependence on a class bound is optimal in this sense. In particular one may set $b=2$ or $b=H+1$ with $H$ fixed before choosing $n$. There is no assertion of an optimal dimension dependence in the threshold.

## 9. Scope and sources

This paper studies the question in the catalogue. The source details matter. [Feng et al., p. 2](https://arxiv.org/pdf/2308.08858v2#page=2) explicitly ask about the model-free horizon dependence, which they answer. [Their discussion following Theorem 4.1 on p. 9](https://arxiv.org/pdf/2308.08858v2#page=9) explains the remaining tradeoff with the action count. The combined Markovian target here is the catalogue's formulation. [Bai, Jin and Yu, Table 1](https://arxiv.org/pdf/2006.12007v2#page=3) report the underlying action-sum lower benchmark. The model-based comparison uses [Liu, Yu, Bai and Jin, Theorem 4](https://arxiv.org/pdf/2010.01604v2#page=9), whose bound also has a lower-order term. The apparent restriction to history dependence at the slower action-sum rate is unnecessary. [Jin et al., Theorem 8](https://arxiv.org/pdf/2110.14555v1#page=13) give Markov outputs with the guarantee of their Theorem 5.

The product obstruction here has a different information structure from the [reward-free lower bound of Liu et al., Theorem 6](https://arxiv.org/pdf/2010.01604v2#page=12). All rewards in our construction can be shown to the learner in advance. [Qiao and Wang, Theorem 4.2](https://arxiv.org/pdf/2402.01111#page=11) give a batch lower bound for low regret, while our test applies even to algorithms permitted arbitrary losses during training. We use established ideas of exploration with infrequent transitions removed, as in [Qiao, Yin, Min and Wang, Algorithm 2](https://arxiv.org/pdf/2202.06385#page=9) and especially the [Markov game construction of Qiao and Wang, Algorithm 2](https://arxiv.org/pdf/2402.01111#page=9). Their layerwise maximization of visitation in a model with infrequent transitions removed is the basis of our second preliminary design. We allocate a fixed block to each target and retain its designated visits. Logarithmic occupancy design and the elementary concentration and testing inequalities are tools in our proofs.

The proposed additions are the hidden alternating path and comparison experiment, the common-prior one-batch bound, and the local correction analysis with a quadratic threshold in the polyhedral error bound. The examples prevent a direct extension of the two-batch construction to the uniform target. They do not rule out an algorithm using a growing number of changes of experimental plan. The unrestricted minimax question remains open in this analysis. Priority is unestablished and human review is pending.
