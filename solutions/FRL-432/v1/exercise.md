# Can the sharp regret bound survive repeated arm labels?

**Yes.** Consider the policy in [the paper](manuscript.md) with $K$ physical arms, exactly $A$ optimal arms and $T\ge K$ pulls. The number $A$ is known, and every pull produces a fresh sample from its arm's stationary reward law. Put
$$
p=\frac AK,\qquad q=1-p,\qquad
L=\sqrt{T/p},\qquad r=1-p/4.
$$
The policy draws $T$ labels $d_0,\ldots,d_{T-1}$ independently and uniformly from the $K$ physical labels. Position $j$ has scale $z_j=\sqrt{Tp}\,r^j$ and its own observation list. If this position has been selected $n$ times, its score is $1-1/z_j$ for $n=0$. For $n\ge1$, set $k=\lfloor\log_{16} n\rfloor$ and use
$$
\widehat\mu_{j,16^k}+\frac{\sqrt{z_j}}{2^{3k}}-\frac1{z_j},
$$
where $\widehat\mu_{j,16^k}$ is the average of its first $16^k$ observed rewards. Each round the policy selects the position with the highest score, breaking ties in favor of the earliest position, and pulls its corresponding physical arm.

## Questions

1. Show that the proposed benchmark $(K-A)\sqrt{T}/\sqrt{KA}$ equals $qL$. Evaluate it for $K=4$ and $T=16$ with first $A=1$ and then $A=3$. Simplify its order for $A\ge K/2$ and for the endpoint $A=K-1$.
2. Suppose $K=4$, $A=3$, $T=16$ and the three best arms have labels 1, 2 and 3. The first four sampled positions carry labels $(2,2,4,3)$. For the hypothetical sequence of position choices 0, 1 and 0, which physical arm does the learner pull and how many observations does each position have at the end? Can independent virtual reward lists represent this sequence? Before the labels are drawn, compute the probability that the first two positions are both optimal, and the probability that they carry the same optimal label.
3. Let $J$ be the first optimal position among all $T$ sampled labels, when such a position exists, and set
   $$
   Z=\sum_{j=0}^{T-1}z_j\,\mathbf 1\{d_j\text{ is suboptimal}\}.
   $$
   Compute $\Pr(J=j)$, the probability that every label drawn is suboptimal, and $\mathbb E Z$. Show that $\mathbb E Z\le4qL$ and $Tq^T\le qL$. For a fixed draw $d$ containing an optimal position $i$, write $R(d)$ for expected regret conditional on the labels. The proof gives two bounds with the same absolute constant $C\ge1$,
   $$
   R(d)\le C(Z+T/z_i),\qquad
   R(d)\le C(1+T/z_i^2)Z.
   $$
   Use the appropriate bound to show that averaging over the labels gives regret of order at most $qL$. In the dense case, account for $J=0$ and $J\ge1$ separately. Is $R(d)=0$ when $Z=0$?
4. Suppose $p>1/2$. Under a reference law $Q$, all $K$ physical arms yield Bernoulli rewards of mean $1/2$. For $B$ a set of labels, write $N_B$ for its total number of pulls. Show that some set $B$ of size $K-A$ satisfies $\mathbb E_Q N_B\ge qT$. Form an alternative $P$ by lowering the means on $B$ by $\delta=1/(16\sqrt T)$. The proof establishes
   $$
   \mathbb E_Q N_B\le 2\mathbb E_P N_B
   +8T\delta^2\mathbb E_Q N_B.
   $$
   Derive a regret lower bound of at least $qL/128$ under the alternative.
5. Does this lower bound cover learners that use a persistent private random seed, even when they use the known number $A$? Explain why the same conditional action probabilities represent such a learner in every Bernoulli model with means strictly between zero and one. Which experiment in question 4 provides the admissible adversarial instance?

## Worked answers

**1.** Directly,
$$
qL=\left(1-\frac AK\right)\sqrt{\frac{KT}{A}}
=\frac{K-A}{\sqrt{KA}}\sqrt T.
$$
When $K=4$ and $T=16$, the benchmark is $6$ for $A=1$ and $2/\sqrt3$ for $A=3$. For $p\ge1/2$, the multiplier $1/\sqrt p$ is between $1$ and $\sqrt2$. Hence the benchmark has order $q\sqrt T$. If $A=K-1$, it equals $\sqrt{T/[K(K-1)]}$, of order $\sqrt T/K$.

**2.** Yes. All three actions pull physical arm 2. Position 0 receives the first and third rewards, position 1 receives the second reward, and every other position has received zero rewards. Three rounds consume three physical observations. A sampled position is simply a label together with a separate observation list.

Conditional on the fixed label tuple, an implementation can use the actual fresh rewards from each physical pull. A model with independent virtual rows can instead reveal the next unused reward in the currently selected row. In either case the conditional law of the next reward, given the previous history and chosen position $j$, is the law of physical arm $d_j$. Induction on the number of rounds gives the same joint law of actions and rewards, and therefore the same expected regret. This remains true when position choices depend on observed rewards.

Before conditioning on the labels, the probability that both first positions are optimal is $p^2=9/16$. Exactly three ordered pairs among the sixteen equally likely pairs repeat an optimal label, so the probability of the same optimal label is $3/16$. The optimality indicators of independently sampled labels are independent. A repeated label conditionally has the same mean in both positions, and the pulls from that arm supply separate independent reward samples.

**3.** Independence gives $\Pr(J=j)=pq^j$ for $0\le j<T$, with no optimal position occurring with probability $q^T$. Linearity of expectation gives
$$
\mathbb E Z=q\sum_{j=0}^{T-1}z_j
=4qL(1-r^T)\le4qL.
$$
Also $Tq^T\le q+q^2+\cdots+q^T\le q/p\le qL$, using $Tp\ge1$.

For $p\le1/2$, use the first conditional bound with $i=J$. As $T/z_J=Lr^{-J}$, the expected contribution of its second term on the event of an optimal position is at most
$$
CL\sum_{j=0}^{T-1}pq^j r^{-j}
\le CL\frac{p}{1-q/r}
=\frac{4r}{3}CL.
$$
Since $q\ge1/2$, this contribution is of order $CqL$.

For $p>1/2$, use the second conditional bound. The form $T/z_J^2=p^{-1}r^{-2J}$ gives an extra term $C p^{-1}r^{-2J}Z$ beyond the base term $CZ$. When $J=0$, its unconditional expected contribution is bounded by
$$
\frac Cp\mathbb E Z\le 8CqL.
$$
When $J\ge1$, we have $Z\le\sum_jz_j\le4L$. The estimate for the extra expected contribution on $1\le J<T$ is
$$
\frac{4CL}{p}\sum_{j=1}^{T-1}pq^j r^{-2j}
\le \frac{4CLq}{r^2-q}
\le 16CqL,
$$
because $r^2-q=p/2+p^2/16\ge p/2>1/4$. The base term contributes at most $4CqL$. In either regime, the remaining event with no optimal position contributes at most $Tq^T\le qL$, since all instantaneous gaps are at most one.

This proves the desired order. Yes, on $Z=0$ every sampled position is optimal, because each $z_j>0$. Every pull then has zero gap and $R(d)=0$ for any realized scores. The dense estimate preserves this fact through its factor $Z$.

**4.** The average of $\mathbb E_Q N_B$ over all $(K-A)$-element subsets $B$ equals
$$
\frac{K-A}{K}\sum_{a=1}^K \mathbb E_Q N_{\{a\}}
=qT.
$$
Thus at least one such set has expected count at least $qT$. This counting argument applies to any policy, with no symmetry assumption.

The alternative has exactly $A$ optimal arms and valid Bernoulli means. Since $8T\delta^2=1/32$, the transfer inequality gives
$$
\mathbb E_P N_B\ge\frac{31}{64}\mathbb E_Q N_B
\ge\frac14qT.
$$
Each pull in $B$ incurs gap $\delta$, while every other pull has zero gap. Thus its expected regret is at least
$$
\frac{q\sqrt T}{64}\ge\frac{qL}{128},
$$
where the last inequality uses $p>1/2$. The inequality transfers the expected pull count multiplicatively, which preserves the small factor $q$ even when very few arms are inferior.

**5.** Yes. Fix a learner and all its known problem parameters. Denote its private seed law by $\lambda$. For a prescribed history $h$ consisting of actions and recorded binary rewards, let $E_h$ be the set of seeds compatible with the prescribed actions when fed the rewards in $h$. Let $E_{h,a}$ be the subset of those seeds that would next choose physical arm $a$. The sets depend only on the learner and the prescribed history.

For any Bernoulli instance with means $(\mu_i)$, the probability of the history and seed lying in a measurable set $F$ is
$$
\lambda(F\cap E_h)\prod_{(i,x)\in h}\mu_i^x(1-\mu_i)^{1-x}.
$$
For a possible history, the product of reward probabilities cancels in the conditional next-action probability, leaving $\lambda(E_{h,a})/\lambda(E_h)$. These probabilities are the same under each interior Bernoulli mean vector. Histories with zero seed mass can be assigned arbitrary normalized action probabilities. This constructs a single randomized strategy on the finite history space with the same trajectory law as the original learner in every relevant environment. The choice to lower the means of $B$ keeps exactly $A$ optimal arms, yielding the admissible hard instance. The all-tied reference is used for the count comparison.

The independent-row correspondence in answer 2 and the private-seed correspondence in answer 5 are written statistical arguments. The [Lean certificate](lean/Solution.lean) proves the bounds in their respective canonical probability models.
