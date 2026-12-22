# Does minimax-optimal Sequential Halving retain its instance-dependent error rate?

**No.** On a family of bounded reward problems the probability of a wrong recommendation is at least $3/32$, even as the proposed upper bound goes to zero. The issue is how few observations from the whole budget determine the last comparison. We also give a different allocation that preserves minimax-order expected simple regret and recovers the strengthened 2023 instance-dependent exponent up to a fourth power of the logarithm. The counterexample is checked in Lean. The result for the different allocation is a written argument.

## 1. Two questions about stage budgets

Zhao, Stephens, Szepesvári and Jun ask two questions in [Appendix B.12 of their 2023 paper](https://proceedings.mlr.press/v202/zhao23g/zhao23g.pdf#page=30). Does the minimax allocation called Option 2 retain a bound like their Theorem 1? Could some other allocation achieve both guarantees? The [archived question](../../../questions/FRL-431/v1/) specifies the first question for powers of two. Its benchmark is the strengthened 2023 theorem. An [earlier formulation](https://arxiv.org/pdf/2210.16913v1#page=19) referred to a different theorem.

Let $n=2^d\ge2$. Each arm has independent rewards with a mean in $[0,1]$ and 1-sub-Gaussian centered noise. Let $T$ be the budget. At stage $i=0,\ldots,d-1$ there are $s_i=n/2^i$ survivors. Take $m_i$ fresh observations per surviving arm and keep the half with the highest empirical means from that stage. Resolve ties in fixed label order. Return the sole survivor $J_T$. The use of fresh scores is the theoretical convention, as clarified in the [discussion of practical variants](https://proceedings.mlr.press/v202/zhao23g/zhao23g.pdf#page=47).

Sort the true means in decreasing order for analysis. Write
$$
 \Delta_j=\mu_1-\mu_j,\quad g(x)=\#\{j:\Delta_j\le x\},\quad
 g=g(\varepsilon),\quad h=g(\varepsilon/2).
$$
Take $0<\varepsilon<1$ and $g<n$. Define
$$
 M=\max_{g<j\le n}\frac{j}{\Delta_j^2},\qquad H_2=M/h.
$$
The algorithm knows neither the gaps nor $\varepsilon$. The error event is $\Delta_{J_T}>\varepsilon$.

**Theorem 1.** For the Option 2 allocation
$$
 m_i=\left\lfloor\frac{T}{81n}(16/9)^i(i+1)\right\rfloor,
$$
there are no universal $c,C>0$ and $q\ge0$ for which every admissible instance with $T\ge\max\{81n,C M(\log(2n))^q\}$ satisfies
$$
 \Pr(\Delta_{J_T}>\varepsilon)
 \le\exp\left(-\frac{cT}{H_2(\log(2n))^q}\right).
$$

Section 5 gives a positive result for the second question in the same power-of-two setting. That result uses a new allocation and does not change the answer for Option 2.

## 2. All the uncertainty survives to the last round

Choose an integer $k\ge1$ and put
$$
 d=12k,\qquad n=2^d,\qquad T=81n^2\,2^k,\qquad \varepsilon=\frac{1}{2n}.
$$

Arm one pays $1/2+X/4$, where each $X$ is an independent fair sign. Arm two always pays $1/2-1/n$, and the other $n-2$ arms pay zero. All rewards lie in $[0,1]$, and the centered noises meet the required moment-generating-function bound. For instance the variable part of the first reward has moment generating function $\cosh(t/4)\le\exp(t^2/32)\le\exp(t^2/2)$.

Each of the first two arms strictly outranks every other arm at every stage where it is present. As long as at least two arms advance, these two survive. Their relative ranking before the last stage has no effect on the last decision. There is only one $\varepsilon$-good arm, so $g=h=1$. Rank two contributes $2n^2$ to $M$ and every other eligible rank contributes at most $4n$. Consequently
$$
 M=H_2=2n^2.
$$

Every stage has at least one observation per survivor. The allocation is feasible. Summing costs before taking floors gives at most
$$
 \frac{T}{81}\sum_{i\ge0}(i+1)(8/9)^i=T.
$$
Let $m$ be the final observation count for each of the two survivors. Then
$$
 m=\left\lfloor n\,2^k(16/9)^{d-1}d\right\rfloor,
 \qquad
 \frac{m}{n^2}\le 12k\left(2(8/9)^{12}\right)^k
 \le\frac{12k}{2^k}.
$$
In particular $256m\le n^2$ for all sufficiently large $k$.

## 3. A uniform lower bound on the chance of a mistake

Let $S$ be the sum of the $m$ fresh signs. On $S\le-\sqrt m/2$, the best arm scores at most
$$
 \frac12-\frac{1}{8\sqrt m}<\frac12-\frac1n.
$$
The last inequality follows from $n\ge16\sqrt m$. Arm two then wins strictly, whatever the tie order.

Expanding the moments and using independence gives $\mathbb E S^2=m$ and $\mathbb E S^4=m+6\binom m2=3m^2-2m$. For $x\ge0$ the polynomial
$$
 P(x)=x/2-x^2/16-1/8
$$
is nonpositive on $[0,1/4]$ and is everywhere at most $7/8$. Hence
$$
 \Pr(|S|\ge\sqrt m/2)
 \ge \mathbb E P(S^2/m)
 \ge 1/2-3/16-1/8=3/16.
$$
The two tails have equal mass by reflection of all signs. Thus the error probability is at least $3/32$. This calculation holds conditional on any earlier observations. In the formal proof, the polynomial is compared directly with the two reflected strict upset indicators.

## 4. Why a logarithmic allowance cannot repair the rate

For every fixed real $q\ge0$,
$$
 \frac{T}{M(\log(2n))^q}
 =\frac{81\,2^k}{2((12k+1)\log 2)^q}\longrightarrow\infty.
$$
Every proposed lower threshold on $T$ is eventually satisfied. Since $H_2=M$, the proposed upper bound tends to zero for every fixed $c>0$. This contradicts Section 3 and proves Theorem 1.

The usual minimax accuracy scale on these instances is $n/\varepsilon^2=4n^3$, and $T/(4n^3)\to0$. The earlier worst-case guarantee remains consistent with the example. The issue is the instance-sensitive prediction when most arms are easy to discard. The construction uses one good arm and no accumulation of old scores. It makes no claim about a variant that spends leftover samples on the finalists.

## 5. A different allocation with both guarantees

The two components are the equal-stage-budget schedule of [Karnin, Koren and Somekh](https://proceedings.mlr.press/v28/karnin13.pdf#page=5) and [Option 2 of Zhao et al.](https://proceedings.mlr.press/v202/zhao23g/zhao23g.pdf#page=30). Each receives half the budget. The stage tolerances in the worst-case argument follow their Theorem 11. The proof in Sections 6–7 adapts their [good-arm count argument](https://proceedings.mlr.press/v202/zhao23g/zhao23g.pdf#page=17) and the group comparisons of [Lemma 9.1](https://proceedings.mlr.press/v202/zhao23g/zhao23g.pdf#page=27). We use one decreasing requirement on the number of good survivors to analyze the combined allocation.

**Theorem 2 (written result).** For $T\ge162n$, use the following fresh sample count per survivor, with a single ranking of the resulting batch,
$$
 m_i=\left\lfloor\frac{T}{2d s_i}\right\rfloor
      +\left\lfloor\frac{T}{162n}(16/9)^i(i+1)\right\rfloor.
$$
The expected simple regret is at most a universal constant times $\sqrt{n/T}$. Moreover, writing $D=d+1$, whenever $T\ge65536 M D^4$,
$$
 \Pr(\Delta_{J_T}>\varepsilon)
 \le\exp\left(-\frac{T h}{2048 M D^4}\right).
$$
Thus the same deterministic allocation gives the minimax order and the 2023 instance bound up to powers of $\log(2n)$. The fourth power permits more logarithmic loss than the sharpest bound sought for the original equal-stage schedule. The logarithmic gap discussed in [Table 2](https://proceedings.mlr.press/v202/zhao23g/zhao23g.pdf#page=32) remains. Since $M\ge n$, the second condition implies the first. For smaller budgets the trivial bound of one on regret still gives the worst-case order after enlarging the constant and allowing an arbitrary recommendation.

The two summands use at most $T/2$ each by the geometric identity in Section 2. The second floor is at least one, which covers the amount lost by rounding down the first term. It is also at least half its argument. Therefore
$$
 m_i\ge\frac{T}{2d s_i},\qquad
 m_i\ge\frac{T}{324n}(16/9)^i(i+1).
$$
Conditional on the past, the fresh observations in a batch are independent across arms and pulls. Our proof analyzes the survivor sets produced by the combined rule. It requires no monotonicity of a recommendation probability under added samples.

### Worst-case guarantee

Condition on all past data before a stage and let $v$ be the largest surviving true mean. Fix a surviving maximizer. For the next best surviving mean to fall below $v-x$, either that maximizer undershoots by at least $x/2$, or at least $s_i/2$ arms overshoot by at least $x/2$. In the latter case all retained arms must have outranked the discarded maximizer. The conditional probability is at most $3\exp(-m_i x^2/8)$ by sub-Gaussian concentration and Markov's inequality for the number of overshoots. Integrating over $x>0$ bounds the expected decrease by $C_0/\sqrt{m_i}$ with $C_0=3\sqrt{2\pi}$. Summing the decreases telescopes. The second sample bound gives
$$
 \mathbb E\Delta_{J_T}
 \le C_0\sqrt{324n/T}\sum_{i\ge0}(3/4)^i/\sqrt{i+1}
 \le4 C_0\sqrt{324n/T}.
$$
The same reasoning supplies an error tail. Give stage $i$ a decrease allowance $\varepsilon(3/4)^i/4$. The allowances sum to at most $\varepsilon$, and each failure probability is at most $3\exp(-(i+1)T\varepsilon^2/(41472n))$. Summing and taking the minimum with one gives a bound $C_1\exp(-T\varepsilon^2/(41472n))$ with $C_1=6$. Indeed, if the exponential factor is at most $1/2$, sum the geometric series. Otherwise the bound exceeds one.

## 6. Keeping a sufficient number of near-optimal arms

For the instance-sensitive estimate, define $G=\Delta_{g+1}>\varepsilon$. Before stage $i$, including $i=d$ at the end, set
$$
 v_i=\varepsilon/2+\frac{iG}{2D},\qquad
 R_i=\left\lceil h\left(1-\frac{i}{2d}\right)
       \min\left\{1,\frac{s_i}{4g}\right\}\right\rceil.
$$
Call a stage successful so far if at least $R_i$ survivors have gap at most $v_i$. Initially there are $h$ such arms and $R_0\le h$. At the end $R_d\ge1$ and $v_d<G$. A surviving arm with gap less than $G$ is $\varepsilon$-good, since $G$ is the smallest gap strictly above $\varepsilon$. All these quantities are used only in the proof.

Fix a stage $i<d$ with a successful incoming set and write $s=s_i$, $\tau=\max\{g,s/4\}$. Suppose the next set fails. We obtain two groups.

1. **Discarded arms.** At least $R_i-R_{i+1}+1$ incoming arms of gap at most $v_i$ are discarded, since at most $R_{i+1}-1$ of them can be retained. The unrounded requirement drops by at least
$$
 u=\frac{h}{2d}\min\{1,s/(4g)\}=\frac{hs}{8d\tau}.
$$
Rounding therefore leaves at least $\lceil u\rceil$ discarded arms of the stated kind.

2. **Retained arms.** More than $s/2-s/8=3s/8$ retained arms have gap greater than $v_{i+1}$, since $R_{i+1}-1$ is strictly less than its unrounded requirement, which is at most $h s/(8g)\le s/8$. If $s\ge4g$, ignore those with global rank at most $s/4$. More than $s/8$ remain, each of rank $j>s/4\ge g$, so $\Delta_j\ge\sqrt{\tau/M}$ and $\Delta_j\ge G$. If $s<4g$, ignore none. In either case the remaining group has at least $\lceil u\rceil$ members since $u\le s/8$.

Every arm in the second group has true mean lower than every arm in the first group by at least
$$
 \delta=\frac{\sqrt{\tau/M}}{2D}.
$$
For $s<4g$ use $v_{i+1}-v_i=G/(2D)$ and $G^2\ge(g+1)/M$. For $s\ge4g$ use $\varepsilon\le G\le\Delta_j$ and $i\le d-1$ to get $\Delta_j-v_i\ge\Delta_j/(2D)$.

## 7. Concentration and the cost of retaining the wrong arms

All retained empirical scores are at least all discarded scores. Consequently either every first-group arm undershoots its mean by at least $\delta/2$ or every second-group arm overshoots by at least $\delta/2$. Otherwise a better discarded score would strictly exceed a retained score.

Conditional on the past, for any specified collection of $l=\lceil u\rceil$ arms, independence bounds the probability of all deviating in one prescribed direction by $\exp(-a l)$, where
$$
 a=\frac{m_i\tau}{32 M D^2}\ge\frac{T}{256M d D^2}.
$$
The groups themselves depend on current data, so take a union bound over every possible subset of size $l$ and both directions. Since there are at most $n^l$ subsets, the failure probability is at most $2\exp[-(a-\log n)l]$. Our budget condition implies $a\ge256D$, so $a\ge2\log n$ and $a/4\ge\log(2d)$. As $l\ge1$, the bound is at most
$$
 \frac{1}{d}\exp(-al/4).
$$
Using the first lower bound on $m_i$ together with $l\ge u$ gives
$$
 \frac{al}{4}\ge
 \frac14\cdot\frac{T\tau}{64d s M D^2}\cdot\frac{hs}{8d\tau}
 = \frac{T h}{2048 M d^2 D^2}
 \ge\frac{T h}{2048 M D^4}.
$$
Sum over the first unsuccessful transition among the $d$ stages. This proves the second claim of Theorem 2. In particular, no assumption that there is only one good arm enters the positive result.

## 8. What was checked

The [Lean proof](lean/Solution.lean) covers Theorem 1 using actual finite sign tables, exact rankings and floors, and a family of instances that works against every fixed logarithmic power. Sections 5–7 are a separate mathematical argument for the companion question. See the [scope review](review/scope.md) and [comparison with previous results](review/literature.md) for the model conventions, prior work and verification limits. Human review and priority assessment remain pending.
