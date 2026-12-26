# The cost of adapting to the gap with many optimal arms

**No.** A full logarithm in the exponential rate is necessary for the uniform guarantee in [FRL-050](../../../questions/FRL-050/v1/). Three Bernoulli means suffice, even with the fraction of optimal arms given in advance and fixed at a quarter. We prove a stronger allocation law. A procedure can put large error exponents on selected gap scales, but their normalized sum is bounded. Conversely, a single procedure can spend this allowance in any prescribed proportions.

Two means behave differently. At a fixed positive fraction, comparison with a fresh arm produces a log-free exponent. We quantify the transition, including fractions that tend to zero.

## 1. Results and conventions

We follow [de Heide, Cheshire, Ménard and Carpentier, revised version, pp. 2–3](https://arxiv.org/pdf/2103.12452v2#page=3) in the independent reservoir model of the question. Each new arm has an independent draw of its reward law. It has a label for reuse, with no side information. Conditional on the laws, rewards are independent, with each pull of a label drawn from its fixed law on $[0,1]$. Let $\mu_*$ be the highest mean, $p\in(0,1)$ its mass and $\mu_-$ the supremum of the smaller means, with $\Delta=\mu_*-\mu_->0$. The learner knows only the positive integer horizon $T$. It may randomize, use arbitrary feedback from previous pulls and recommend any sampled arm. Write $e$ for its probability of failing to recommend a true maximizer. The bounds below use a deterministic pull cap. One may always pad to exactly $T$ and ignore the padding.

Use natural logarithms. Put
$$
k_j=4^j,\qquad \lambda_j=2^{-j},\qquad g_j=\lambda_j/4,\qquad j=0,1,\ldots.
$$
Gap band zero is $[1/4,1]$. Band $j\ge1$ is $[g_j,2g_j)$. In inequalities $c,C$ denote positive absolute constants that can change across displays.

**Theorem 1 (simultaneous converse).** Fix $0<p\le1/4$. In reservoir $j$, each arm is Bernoulli with mean
$$
1/2+\Delta_j,\quad 1/2,\quad 1/2-\Delta_j
\quad\text{with respective probabilities}\quad
p,\quad 1-2p,\quad p,\qquad
\Delta_j=\tfrac12\tanh(\lambda_j).
\tag{1}
$$
Here $g_j\le\Delta_j<2g_j$ since $x/(1+x)\le\tanh x<x$ for $x>0$ (use $e^{2x}\ge1+2x$ and $\tanh' x<1$ there). For **every** single rule at budget $T$, with errors $e_j$ on these reservoirs,
$$
\boxed{\displaystyle\sum_{k_j\le pT} k_j\log(1/e_j)\le31pT.}
\tag{2}
$$
The learner can even know $p$, the family and a subset of candidate scales. The same bound applies to that subset for the rule designed for it. Allowing the output to be a fresh, untested arm does not weaken the bound.

**Theorem 2 (attainability).** For any deterministic array of nonnegative weights $w_{T,j}$ with $\sum_j w_{T,j}\le1$ for each $T$, there is a procedure using only $T$ and its preassigned weights such that for all reservoirs in band $j$,
$$
\boxed{\displaystyle e\le C\exp(-cTp\Delta^2 w_{T,j}).}
\tag{3}
$$
Only weights with $k_j\le T$ need to be used. Thus the choice of band can be left entirely to the analysis. The claim covers all $0<p<1$ and all bounded reward laws in the setup. As usual for prescribed real allocations, it suffices to specify the rounded integer budgets used by the procedure.

**Consequences.** When $pT\ge1$, consider even just the $J=1+\lfloor\log_4\sqrt{pT}\rfloor$ scales with $k_j\le\sqrt{pT}$. Some such scale satisfies
$$
\log(1/e_j)\le\frac{31pT}{Jk_j}
\le \frac{496pT\Delta_j^2}{J},\qquad
pT\Delta_j^2\ge\sqrt{pT}/16.
\tag{4}
$$
At fixed $p=1/4$, $J$ grows proportionally to $\log T$. For any fixed $C,c>0$, even a polynomial prefactor times $\exp(-cTp\Delta^2)$ is eventually too small at the scale guaranteed by (4). In particular $C\log(eT)$ cannot work. Conversely, equal weights on $k_j\le T$ give
$$
e\le C\exp\!\left(-\frac{cTp\Delta^2}{\log(eT)}\right).
\tag{5}
$$
For omitted bands $Tp\Delta^2\le1$, absorbed by $C$. If given $p$ one can instead use $k_j\le pT$ and denominator $\log(e+pT)$, with the same convention for trivial cases. We use $e$ inside logarithms of the form $\log(eT)$ or $\log(e+x)$ for Euler's number.

There is also an exact test for **pointwise** adaptation. For prescribed finite $a_j\ge0$, a single sequence of procedures can satisfy
$$
\liminf_{T\to\infty}\frac{\log(1/e)}{Tp\Delta^2}\ge c_0 a_j
\tag{6}
$$
on every fixed reservoir in its band $j$, for some common $c_0>0$, **if and only if** $\sum_j a_j<\infty$. Indeed, apply (2) on any fixed finite prefix, divide by $pT$, take lower limits and use $k_j\Delta_j^2\ge1/16$. For sufficiency normalize the weights in (3), with the all-zero case immediate. The constant in (6) may depend on their sum. Thus each fixed instance can have a positive exponent. A common rate of order $p\Delta^2/\log(e/\Delta)$ is impossible even pointwise, since it demands the harmonic series. One can attain weights proportional to
$$
\frac1{(j+1)\log^{1+\epsilon}(j+2)}
$$
for every fixed $\epsilon>0$. This addresses the critical power raised in [the first version, pp. 10–11](https://arxiv.org/pdf/2103.12452v1#page=11).

The revised paper's [Theorem 4](https://arxiv.org/pdf/2103.12452v2#page=8) gives the logarithmic loss with an additional logarithmic prefactor. Its [Theorem 5](https://arxiv.org/pdf/2103.12452v2#page=9) compares at one prescribed resolution. We use only the order of that comparison. In [Appendix B.2, equation (21)](https://arxiv.org/pdf/2103.12452v2#page=22), the printed $\Delta^2/16$ upper bound for the changed Bernoulli term is too small. The divergence is $2\Delta\log((1/2+\Delta)/(1/2-\Delta))$, bounded above by $16\Delta^2$ for $0<\Delta\le1/4$ by $\log x\le x-1$. One can keep both coupled latent environments in the comparison experiment when bounding the error event involving them. In (2) the same null experiment must finance testing at every resolution. For other criteria, [Zhao et al., Theorem 14](https://proceedings.mlr.press/v202/zhao23g/zhao23g.pdf#page=43) analyze successive halving with effective count $t/(4\log t)$, and [Pilliat, §4.2](https://arxiv.org/pdf/2510.27319v3#page=9) considers a two-mean example up to logarithmic factors. The gap is strictly positive on every hard instance. This distinguishes the question from the general quantile criterion discussed by [Gong and Sellke, §1.3](https://arxiv.org/pdf/2306.01995v1#page=5).

## 2. A likelihood bound under one common experiment

We prove Theorem 1. Fix $j$ temporarily and abbreviate $k=k_j,\lambda=\lambda_j$, so $\lambda^2 k=1$. Under a reference experiment all rewards are fair bits, written as signs $+1,-1$ for reward one and zero. Include the learner's independent random seed. Number the potential fresh arms in order, using at most $T+1$ labels. Let $n_i,S_i$ be the number and sum of signs of arm $i$, and $A$ the recommendation. Unused arms have both statistics zero.

A shift of the Bernoulli mean from $1/2$ by $\pm\Delta_j$ gives likelihood ratio $e^{\pm\lambda X}/\cosh\lambda$ for one sign $X$. Mixing once per arm gives the ratio
$$
L(n,S)=1-2p+2p\exp(-n\log\cosh\lambda)\cosh(\lambda S).
\tag{7}
$$
For any fixed terminal history the likelihood ratio is $\prod_i L_i$, where $L_i=L(n_i,S_i)$. This follows by first fixing the latent types of all arms, multiplying conditional probabilities along that history, then summing independently over the types. The choices along the history are the same functions of the seed and observed signs in both experiments. In particular we can keep just configurations in which the **selected** arm is middle type. With $E_0$ denoting null expectation,
$$
e_j\ \ge\ (1-2p)E_0\prod_{i\ne A}L_i,\qquad
\log(1/e_j)\ \le\ -\log(1-2p)+\sum_i E_0[-\log L_i]+E_0\log L_A .
\tag{8}
$$
This uses Jensen's inequality and strict positivity. It avoids requiring any one arm to have a large null selection probability.

For each label $L_i$ is a mean-one martingale under the null, updated only on pulls of that label. Since $\log\cosh x\le x^2/2$ (integrate $\tanh x\le x$ for $x\ge0$ and use evenness), $L_i\ge 1-pn_i/k$. Hence
$$
E_0 L_A\le1+\sum_i E_0(L_i-1)_+
=1+\sum_i E_0(1-L_i)_+\le1+pT/k.
$$
For the selection cost in (8), Jensen gives
$$
E_0\log L_A\le\log(1+pT/k)\le 2\sqrt{pT/k}.
\tag{9}
$$
The last inequality follows from $1+x\le(1+\sqrt x)^2$.

### 2.1. What a partially tested arm can cost

For one label put $m=\min(n,k)$ and let $s$ be the sum of its first $m$ signs. The following two polynomials have mean zero under the reference experiment, even with adaptive sampling across labels,
$$
m-s^2,\qquad V(m,s)=s^4-6ms^2+3m^2+2m.
$$
Both vanish initially. Before the cap, averaging over the two possible signs at the next pull preserves the polynomial at its current value. Other pulls and all pulls after the cap leave it unchanged. There are only $T$ steps.

The key pathwise inequality is
$$
-\log L(n,S)
\le p\lambda^2(m-s^2)
  +p\lambda^4\{V(m,s)+15m^2\}.
\tag{10}
$$
For $n\le k$ use concavity of the logarithm in (7), taking the middle component and the symmetric mixture as the two summands. Then
$$
-\log L\le2p(n\log\cosh\lambda-\log\cosh(\lambda S)).
$$
Here $\log\cosh x\ge x^2/2-x^4/4$ by $\cosh x\ge1+x^2/2$ and $\log(1+y)\ge y/(1+y)\ge y-y^2$ for $y\ge0$. So it remains to check
$$
V+15m^2-s^4/2=(s^2-6m)^2/2+2m\ge0 .
$$
For $n\ge k$, the right side of (10) divided by $p$ is $u^2-7u+19+2/k$, with $u=s^2/k$. This exceeds $4$, whereas $-\log L\le-\log(1-2p)\le 4p$ for $p\le1/4$. The cap lets the argument forget even arbitrarily extreme observations after the first $k$ pulls.

### 2.2. Adding across resolutions

Take expectations in (10), sum over arms and multiply by $k$. All scales use the same fair-sign experiment, in particular the very same terminal counts. For each realized integer count $n$,
$$
\sum_{j\ge0}\frac{\min(n,k_j)^2}{k_j}\le\frac53 n
\tag{11}
$$
with equality of both sides at zero. Indeed for $n>0$ write $k$ for the largest power of four at most $n$. Summing $k_j$ through $k$ and $n^2/k_j$ above $k$ gives $(4k-1+n^2/k)/3$. Use $(n-k)(4k-n)\ge0$. Thus the middle term of (8) costs at most $25pT$ after weighting and summing. The first term costs at most $(4/3)pT$, since $-\log(1-2p)\le\log 2\le1$. The last costs at most $4pT$ by (9) and $\sum_{k_j\le pT}\sqrt{k_j}\le2\sqrt{pT}$. Together these give (2).

## 3. Turning one lower bound on the gap into a test

We first spend an integer budget $B\ge1$ under the promise $\Delta\ge g$, where $0<g\le1$. We will prove
$$
e\le C\exp(-cpBg^2)
\tag{12}
$$
without any information about $p$ or the location of the best mean. Break ties deterministically and use fresh samples for every comparison. A known elementary bound used below is that a sample mean of $m$ independent $[0,1]$ rewards deviates on one specified side by at least $a$ with probability at most $\exp(-2ma^2)$, by Hoeffding's inequality. This holds conditionally for unused samples of selected arms given their laws and past data.

**First pass.** Take $N$ to be the largest power of two at most $Bg^2/1024$. If none exists, return the first arm after one pull. Otherwise draw $N$ fresh arms (one initial pull each, ignored). Make a fixed knockout bracket, pairing the current survivors within disjoint consecutive blocks. In round $\ell\ge1$ compare each pair by their means on $\lceil64\ell/g^2\rceil$ new observations **per** arm. Keep the larger. Save a copy of the list of survivors at every level, including the initial list and the final singleton.

Within a block containing an optimal arm, condition on the laws. Follow one such arm, switching to the winner if paired with another optimal arm. As long as this path carries an optimal arm, losing it at round $\ell$ has conditional probability at most $2e^{-32\ell}$, by testing deviations of size $g/2$. Thus, for a block of size $2^\ell$, its winner is bad with probability at most
$$
(1-p)^{2^\ell}+\sum_{r\ge1}2e^{-32r}
\le e^{-p2^\ell}+1/64.
$$
At a fixed level the blocks are independent. If $pN\ge4$, the first level with $2^\ell p\ge4$ has $K=N/2^\ell>pN/8$ survivors, independent and each optimal with probability at least $7/8$. We call this the useful level. The algorithm never needs its index.

**Second pass.** On each saved list separately run the following procedure from scratch in fixed block order. Keep a champion and a nonnegative integer counter. The counter starts at zero with no champion.

* When empty, take the next arm as champion with count one.
* Otherwise compare the next arm and the champion using $\lceil64/g^2\rceil$ new pulls per arm. Subtract one if the challenger beats the champion by **more than** $g/2$. Add one otherwise. Discard the challenger in either case. At count zero forget the champion too.

Output the champion, or an arbitrary member of that list on emptiness. To analyze the useful list, give a positive sign to the counter for an optimal champion and a negative sign for an inferior one. The signed counter starts at zero and moves by $\pm1$. In the marginal experiment for this pass, reveal just the earlier blocks, their laws and the comparisons used so far in the pass. A new block still has its original distribution. This marginal argument is valid even though other passes use related lists. No decisions of this pass consult them or the first-pass observations, and the additional rewards are fresh.

With an optimal champion a negative move requires a deviation of size at least $g/4$ on one of the two sides. With a bad champion, an optimal challenger forces a positive move unless such a deviation occurs. When empty, a bad new block is needed for a negative move. In each case the conditional probability of a negative move is at most $1/8+2e^{-8}\le1/4$. Consequently the probability of ending nonpositive is at most $\exp(-K/8)$. For example, subtract the predictable conditional means, which sum to at least $K/2$, and apply the conditional Hoeffding bound with range length two. The event of returning a bad arm is contained in this lower tail.

**Final pass.** Combine the representatives of the lists in increasing order of list size, starting at size one. To incorporate a list of size $K'$ compare its representative with the running winner by ordinary empirical means using $\lceil K'/g^2\rceil$ pulls per arm. Identical arms can simply advance. If the useful list returned a good arm, it suffices to prevent the loss of an optimal arm at its insertion and every later comparison. Conditioning afresh each time, the total error is at most
$$
e^{-K/8}+\sum_{r\ge0}2\exp(-2^r K/2)\le C e^{-K/8}.
$$
There is no factor for the number of levels.

The initial pulls cost $N$. In round $\ell$ the first pass uses both arms of $N/2^\ell$ pairs. Its total cost is bounded by
$$
2N\sum_{\ell\ge1}2^{-\ell}\left(64\ell/g^2+1\right)
=256N/g^2+2N\le258N/g^2.
$$
The second pass costs at most $260N/g^2$ since the sum of all list sizes is below $2N$. The final pass costs at most $8N/g^2$ by the same sum. Thus all pulls together cost at most $527N/g^2\le B$ on every run. When $N$ exists it exceeds $Bg^2/2048$. Cases without a useful level have $pBg^2<8192$ and are covered by increasing $C$ in (12). This proves (12).

## 4. Spending a budget over resolutions

For each $j$ with $k_j\le T$ give budget $B_j=\lfloor T w_{T,j}/64\rfloor$ to the procedure of §3 at $g_j$, ignoring zeros. If there are no entrants, use the first pull. Combine all entrants as follows. The claims about correctness of §3 will be used only for the target band.

* Group the positive budgets by the largest power of two $b\le B_j$. For a group of size $m$, pad a fixed bracket to the next power of two (including equality) with byes. An empty bracket position loses to a real arm. Compare real pairs in round $\ell$ by ordinary empirical means with $b\ell$ new samples each. Cost is at most $8mb$, since there are at most $2m/2^\ell$ pairs in round $\ell$.
* Combine the group winners in increasing order of $b$, using $b$ new samples per arm to insert the next group. This costs at most twice the sum of the distinct $b$.

Including the entrants, the cost is at most $11\sum_j B_j\le T$. Fix the true band $j$. For $k_j>T$ or $Tw_{T,j}<128$ the desired bound follows by increasing $C$. Otherwise $b>B_j/2\ge Tw_{T,j}/256$ in its group and $g_j\ge\Delta/4$. The chosen entrant is optimal except with the probability bounded in (12). Conditional on its being optimal, the probability of losing the tracked optimal arm, switching when two such arms meet, is at most
$$
\sum_{\ell\ge1}2e^{-b\ell\Delta^2/2}
+\sum_{r\ge0}2e^{-2^r b\Delta^2/2}.
$$
For $b\Delta^2\ge1$ this is at most $Ce^{-b\Delta^2/2}$ by geometric summation. For smaller values the risk bound one suffices. This proves Theorem 2. Only the candidate on the correct scale has to do well.

## 5. Why two means can be easier

Let $\bar\mu$ be the mean of a fresh reward. Consider the class
$$
\bar\mu-\mu_-\ge h\Delta,\qquad 0\le h\le p,\qquad 0<p\le1/4 .
\tag{13}
$$
The maximal value $h=p$ means that all inferior arms have mean $\mu_-$ almost surely. At $h=0$ this class contains (1). There may be different reward laws at any one mean.

**Theorem 3 (transition).** There is one algorithm for prescribed weights as in Theorem 2, given no structural information, with
$$
e\le C\exp\{-cT\Delta^2(pw_{T,j}+h^2)\}
\tag{14}
$$
on every class (13) in the true band $j$. It retains (3) on arbitrary reservoirs. Conversely, for each $p,h$ in (13) replace the three masses of (1) by $p,1-2p+h,p-h$ respectively. Every procedure, even given $p,h$ and the family, satisfies
$$
\boxed{\displaystyle
\sum_{k_j\le pT} k_j\,[\log(1/e_j)-C h^2 T/k_j]_+\le C pT.}
\tag{15}
$$
In particular the largest possible minimum of $\log(1/e_j)/(T\Delta_j^2)$ on $k_j\le\sqrt{pT}$, for a learner given $p$ and $pT\ge1$, is of order
$$
h^2+\frac{p}{\log(e+pT)}
\tag{16}
$$
in the growing regime $pT\to\infty$. The upper bound follows by averaging (15) over this prefix, the lower by (14) with equal weights there. The additive constant $\log C$ in the log error is negligible uniformly on the prefix because $\sqrt{pT}/\log(e+pT)\to\infty$. With only $T$ given, the same order is achieved if $pT\ge T^\alpha$ for any fixed $\alpha>0$, with constants depending on $\alpha$. Thus two means have a log-free rate at fixed $p$. For $p$ of order $1/\log T$, even two means require a full logarithm relative to $p\Delta^2$ in this simultaneous comparison.

### 5.1. A walk against fresh arms

The following auxiliary rule needs exactly $2N$ pulls for $N\ge1$ steps. Start with a new incumbent and score zero. At every step take one incumbent reward $X$ and one reward $Y$ from an independent new arm. When the incumbent is new, $X$ is the first observation used to draw it. Generate a sign with probability $(1+X-Y)/2$ of being positive, using fresh randomness. Add the sign to the score. At the first hit of $-1$, start the next step with an independent new incumbent and score zero. **Output the incumbent used at step $N$**, even if it just hit $-1$.

In fact this rule alone works for any $p\in(0,1)$ with $\bar\mu-\mu_-\ge h\Delta$ and $0\le h\le p$. Put $\rho=\min(h,1-p)\Delta$. Its error is at most
$$
(1-\rho^2/2)^N\le\exp(-N\rho^2/2).
\tag{17}
$$
Given the past and the current incumbent law, the sign has drift $d=\mu-\bar\mu$. A good incumbent has $d\ge(1-p)\Delta$, and every bad one has $d\le-h\Delta$. Thus $|d|\ge\rho$. Also $-1<d<1$ since $0<\bar\mu<1$.

At score $s$ for that incumbent consider $W=(1-d)^{s+1}$. A fresh start has expected potential one, because a fresh incumbent has mean drift zero. Conditional on the past and current law, the next expected potential, evaluated just after adding the sign, is
$$
\frac{1+d}{2}(1-d)^{s+2}+\frac{1-d}{2}(1-d)^s
=(1-d^2/2)W\le (1-\rho^2/2)W.
$$
At a hit of $-1$ the potential is exactly one. A restart therefore preserves its expectation, including on histories selected by the hitting rule. At the last step evaluate it before any restart. If the output is bad, $d\le0$ and the final score is at least $-1$, so the potential is at least one. Iterating the inequality proves (17). In particular, for two means one may set $h=p$ at every fixed $p\in(0,1)$. The procedure never uses the unknown drifts.

Use $\lfloor T/3\rfloor$ pulls for the weighted procedure (keep the **original** weights $w_{T,j}$), $2\lfloor T/6\rfloor$ for the walk, and compare their candidates with $\lfloor T/6\rfloor$ additional samples per arm. Use a single first arm for $T<6$. With either candidate optimal the final comparison fails with probability at most $2e^{-\lfloor T/6\rfloor\Delta^2/2}$ conditionally on the candidates and their laws. Take the smaller of the two individual error bounds, using $\max(x,y)\ge(x+y)/2$ for $x,y\ge0$. For (13) we have $\rho=h\Delta$. This proves (14) and retains (3).

### 5.2. A matching family of biased mixtures

Use the altered masses in Theorem 3. Their fresh mean exceeds $1/2$ by exactly $h\Delta_j$. Denote the latent direction of a single arm by $U\in\{-1,0,1\}$, with
$$
E U=h,\qquad E U^2=r=2p-h,\qquad p\le r\le 2p\le1/2 .
$$
For one scale use $k,\lambda$ as before and now
$$
L(n,S)=E\exp\{U\lambda S-U^2n\log\cosh\lambda\}.
$$
The output bound (8) holds with $1-r$ as the middle mass. Under the null,
$L_i-1-h\lambda S_i$ has mean zero and is at least $-rn_i/(2k)$ by $e^x\ge1+x$. Using the sum of the positive parts as in (9) and $E_0\sum_i S_i^2=T$ gives
$$
E_0 L_A\le1+h\sqrt{T/k}+pT/k\le1+2pT/k
\qquad(k\le pT).
\tag{18}
$$
Here $T/k\ge1$ and $h\le p$. Thus the weighted log selection cost remains at most $CpT$ by (9) with the factor two included.

We prove, arm by arm, the estimate
$$
E_0[-\log L]\le C h^2 E_0 m/k + C r E_0 m^2/k^2,\qquad m=\min(n,k).
\tag{19}
$$
As in §2 let $s$ be the stopped sign sum. Set $u=\lambda s$, $v=m\lambda^2/2$ and $\gamma=h(1-3r+2h^2)$. The pathwise bound we need is
$$
\log L(n,S)
\ \ge\
hu+r(u^2/2-v)+\gamma(u^3-6uv)/6
-C\{h^2u^2+r(u^4+v^2)\}.
\tag{20}
$$
For $n\le k$ we can lower bound $\log L$ by $\log E e^W$ with $W=Uu-U^2v$. When $|u|\le1$, Taylor expansion of $t\mapsto\log E e^{tW}$ through order three gives the lower bound
$$
hu-rv+(r-h^2)u^2/2-h(1-r)uv+\gamma u^3/6-Cr(u^4+v^2).
\tag{21}
$$
Here are details on uniformity. The first three derivatives at zero are $EW$, its variance, and its centered third moment. In the half variance we dropped the nonnegative $v^2$ term. In the cubic, the coefficient before division by six is $E(U-h)^3=\gamma$. The omitted mixed and pure $v$ terms are bounded in absolute value by $Cr(u^2v+|u|v^2+v^3)\le Cr(u^4+v^2)$ since $0\le v\le1/2$. Indeed every nonconstant raw moment of $U$ has magnitude at most $r$, and each coefficient contains at least one such factor. The fourth derivative is the fourth centered moment minus three times the squared variance under tilt by $e^{tW}$. For $0\le t\le1$ this tilted law assigns mass at most $e^3 r$ to $U\ne0$ since $|W|\le3/2$. The absolute fourth derivative is at most $Cr(|u|+v)^4$ by Cauchy–Schwarz and centering, proving the claimed remainder. For $|u|>1$ Jensen gives the first two terms $hu-rv$ and the remaining polynomial terms are bounded by $Cr u^4$, so (21) holds globally after increasing $C$.

Rewrite the cubic with $u^3-6uv$. The residual mixed term is $-2h(r-h^2)uv$, bounded below by $-h^2u^2-rv^2$ since $(r-h^2)^2\le r$. This proves (20) through the cap. After the cap $v=1/2$ and the first three terms of its right side are at most $Cr(1+u^4)$ since $|\gamma|\le Cr$ and $h\le r$. A larger absolute constant makes the right side at most $-2r\le\log(1-r)\le\log L$.

The first three terms in (20) have mean zero under the null. The extra cubic uses the mean-zero polynomial $s^3-3ms$, checked by the same one-sign average. Also $E_0 s^2=E_0 m$ and $E_0 s^4\le36 E_0 m^2$ by the quartic identity in §2 and $6ms^2\le s^4/2+18m^2$. This proves (19).

For every scale sum (19) over arms and subtract $C h^2 T/k$ with a sufficiently large common $C$ in the upper bound on $\log(1/e_j)$. The remaining bound consists of nonnegative costs, namely the stopped square counts, the middle mass cost and the logarithm of (18). It bounds the positive part as well. Summing with weights $k_j$ and applying (11) proves (15).

## 6. Interpretation

On the symmetric hard family **one fresh observation has exactly the null law at every scale**. Testing a single label for a short time mainly changes a quadratic fluctuation. The quartic correction in (10) accounts for the fact that the learner itself decides which labels to keep. This makes the cost summable over geometric resolutions, even though observations can be reused. The recommendation is another adaptive decision, handled separately in (8)–(9).

A nonzero imbalance gives a linear signal in addition. Its information contribution is quadratic in the imbalance, as in (19). The comparison walk exploits exactly this additional rate on (13). No procedure in the upper bounds is supplied a threshold separating good and bad arms. The lower bounds use neither nearly optimal outputs nor a random stopping budget. They concern the probability of recommending a genuinely inferior arm after a fixed number of pulls.

These results determine orders up to absolute constants. They do not identify the best constants in the exponents, nor the optimal error for every individual prior on the gap.
