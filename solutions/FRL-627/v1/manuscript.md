# How much can a linear bandit afford to distrust its features?

## 1. Answer and quantitative form

**No.** The minimum in FRL-627 is unattainable in general, already on one fixed list of arms with Gaussian noise. The negative direction has a close precedent in [Ghosh et al., Theorem 1](https://arxiv.org/pdf/1704.06880#page=3), where perturbing a single arm can induce linear regret. There is an especially strong obstruction. The disturbance needed to hide a good arm can be tiny, even when the gaps that matter for testing are much larger than the uniform model error. We propose a quantitative description of the whole curve, including an algorithm that tracks it without knowing the model error.

Use the fixed-feature formulation of the question. There are $K\ge2$ arms, $n\ge1$ rounds, $d\ge1$ features, and the known rows of $X$ have Euclidean norm at most one. The mean vector $\mu$ belongs to $[0,1]^K$ and
$$
 \epsilon_X(\mu)=\inf_{\theta\in\mathbb R^d}\|\mu-X\theta\|_\infty.
$$
A minimizer exists since a finite-dimensional linear image is closed. No bound on its coefficients is required. Given all past information and the current choice, the observation minus the mean of the chosen arm is centered and 1-subgaussian. We allow the noise law to depend on this information. Write $R_\pi(X,\mu)$ for expected cumulative pseudo-regret, suppressing the noise law, and define
$$
 F_\pi(e)=\sup_{X,\mu:\epsilon_X(\mu)\le e} R_\pi(X,\mu),\qquad
 B_\pi=F_\pi(0),
$$
including the admissible noise laws in the supremum. The policy takes the feature list as input. Within a comparison we use the same policy at every error level. Put
$$
 r=\min(d,K),\quad L=\log(2K),\qquad
 D=\begin{cases}0&d=1,\\ \min\{K,rL\}&d\ge2.\end{cases}
$$

**Proposed upper bound.** For any $0<B\le\sqrt{Kn}$ there is one policy, given $B$ but no error level, with
$$
 F_\pi(e)\ \le\ C\min\{n,\ \sqrt{Dn}+B+
                  \min\{e\sqrt r\,n,\ Kn/B\}\}\quad(0\le e\le1).       \tag{1}
$$
In particular the fallback has no factor $\log n$. Neither does the coefficient of the approximation error. There is a pure structured option with $B=0$ and $Kn/B=+\infty$. For rank one the special zero in $D$ uses nonnegative means. It would be wrong to impose a $\sqrt n$ regret floor there.

**Proposed converse.** Every policy satisfies, with the convention $K/0=+\infty$,
$$
 F_\pi(e)\ \ge\ \max\left\{B_\pi,\ c n
  \min\left\{1,\ e\max(1,\sqrt{r/L}),\ K/B_\pi\right\}\right\}.        \tag{2}
$$
For $d\ge2$, $B_\pi\ge c\min(n,\sqrt{rn})$. For $K\le r^a$, $a\ge1$ fixed, one can replace $\max(1,\sqrt{r/L})$ by $\sqrt r$ at the cost of a constant depending only on $a$. This last improvement also works for arbitrary $K$ if $2\le r$ and $n\le r^a$. The two sides thus describe the tradeoff up to logarithmic factors. With polynomially many arms and a chosen structured target $B\ge\sqrt{Dn}$, the error-dependent term matches up to constants. A target is a regret budget and need not be attained with equality on the linear subclass.

The bounds concern all error *balls*, simultaneously. The upper bound can be used at the actual error of each instance. If a policy spends much less than its budget on exact linearity, the converse applies with its actual smaller $B_\pi$. The singleton case $K=1$ has identically zero regret.

Below, §§2–3 give the lower bounds and the price of adaptation. Sections 4–6 give the algorithm and proof. Sections 7–8 discuss other feature descriptions and changing menus. Section 9 identifies the earlier work we rely on.

## 2. The lower bound inside every ball

Fix a number $M\in[1,K-1]$ of candidate arms, a special arm and as many duplicates of the special arm as needed to reach $K$ arms. Use independent unit Gaussian noise. For $0<\Delta\le1/2$ let the special arm have mean $\Delta$ and the candidates mean zero. Under alternative $i$, raise only the mean of candidate $i$ to $2\Delta$. The features will be common to these $M+1$ experiments, the first exactly linear and all alternatives within error $e$.

Let $N_i$ be the number of pulls of candidate $i$, and use subscripts $0,i$ for the reference and alternative laws. If $B_\pi\ge n\Delta/4$ we already have the desired cost on the reference. Otherwise there is an $i$ with
$$
 \mathbb E_0 N_i\le B_\pi/(M\Delta)<n/4.
$$
The chain rule for relative entropy of observable histories gives
$$
 {\rm KL}(P_0\|P_i)=2\Delta^2\mathbb E_0 N_i\le 2\Delta B_\pi/M.         \tag{3}
$$
Indeed the conditional action kernels agree and the conditional Gaussian means differ only upon pulling $i$. If $\Delta B_\pi\le M/16$, Pinsker's inequality applied to $N_i/n\in[0,1]$ gives $\mathbb E_i N_i\le n/2$. Every other arm then costs at least $\Delta$ per play. This argument also works when $B_\pi=0$. In that case (3) gives equality of laws. Thus in either case $F_\pi(e)\ge n\Delta/4$. This proof uses the actual regret on a reference instance. It does not replace an unspecified logarithmic factor by a fixed constant.

### 2.1. Turning a small model error into a large gap

The special row is a unit vector orthogonal to all candidate rows. If all candidates have zero features, the alternative is within $2\Delta$ of the reference model. This works even for $d=1$. Alternatively take $M$ unit vectors $v_i$ in $r-1$ coordinates orthogonal to the special row, with
$$
 |v_i^\top v_j|\le \rho\qquad(i\ne j).
$$
The reference uses coefficient $\Delta$ on the special coordinate. For alternative $i$ add $2\Delta v_i$ to the reference parameter. This fits the changed arm and all special rows exactly, with error at most $2\rho\Delta$ elsewhere. This is the near-orthogonal feature construction of [Lattimore, Szepesvári and Weisz](https://proceedings.mlr.press/v119/lattimore20a/lattimore20a.pdf#page=3) used here with a common nonzero reference gap. The unobserved predictions need not be nonnegative. All true means are in the required interval.

For $r\ge2$ use normalized random signs. Hoeffding's inequality and a union bound over pairs give existence with $\rho=\min(1,\sqrt{6L/(r-1)})$. If the minimum is one the assertion is automatic. Otherwise the probability of any failure is at most $M^2 e^{-3L}<1$. Use $\rho=1$ and zero candidate rows when $r=1$. Now take
$$
 M=K-1,\qquad
 \Delta=\min\{1/2,\ e/(2\rho),\ M/(16B_\pi)\}.                         \tag{4}
$$
For $e=0$ the claim follows by monotonicity. Otherwise (3) and (4) give (2).

### 2.2. Polynomial sizes and the clean floor

For $K\le r^a$ we can avoid the logarithm on the model error. Use [DeVore's polynomial graph construction, p. 922](https://doi.org/10.1016/j.jco.2007.04.002). For sufficiently large $r$ let $q$ be the largest power of two with $q^2\le r-1$. Thus $q>\sqrt{r-1}/2$. Over the field with $q$ elements take all polynomials of degree at most $h$, where $h$ is a fixed integer greater than $2a$ and $q>h$. For each polynomial take the vector in $q^2$ coordinates that equals $q^{-1/2}$ on its graph and zero elsewhere. There are $q^{h+1}\ge K-1$ such vectors for large enough $r$. Two distinct graphs intersect in at most $h$ places by the root bound. Hence $\rho=h/q=O_a(1/\sqrt r)$. For the finitely many smaller $r$, $\rho=1$ suffices after adjusting the constant.

If $n\le r^a$ and $K$ is larger than the polynomial range, take $M=\min(K-1,n)$ and duplicate special rows. The same proof works because $M\le r^a$, and $B_\pi\le n$ implies that when $M=n$ the third term of (4) is at least $1/16$. Any remaining factor is absorbed by the constant in the minimum with one.

For the clean floor use $r$ different coordinate vectors and $K-r$ zero rows, with all means initially zero. Under the null some coordinate has expected pull count at most $n/r$. Set just its mean to $\gamma=\min(1,\sqrt{r/n})/4$. This preserves exact linearity. Pinsker and the chain rule give expected pull fraction at most $1/r+\gamma\sqrt{n/r}/2\le5/8$ under the new law. Here $r\ge2$. The regret is at least $3n\gamma/8$. Repeating this argument with $K$ arbitrary arms gives the usual unrestricted floor $c\min(n,\sqrt{Kn})$.

For scalar features the situation differs. Choose an arm $j$ of largest absolute feature. If $x_j\ne0$ the other linear predictions are multiples $c_i=x_i/x_j\in[-1,1]$ of its prediction. Thus $\mu_i\le c_i\mu_j+(1+|c_i|)e\le\mu_j+2e$ since $\mu_j\ge0$. If all features vanish then all means are at most $e$. So the repeated choice of $j$ has regret at most $2en$ without any learning. The same argument works for any rank-one feature list by reducing to one coordinate.

### 2.3. An elementary binary version

The sparse test also works on finite binary decision trees. Use observations $-1/2,3/2$, with upper probability $1/4+\mu_i/2$. Their means are correct and the centered noise is 1-subgaussian by Hoeffding's lemma. At the changed arm the upper probability goes from $p=1/4$ to $q=1/4+\Delta$. Elsewhere it is identical. Thus
$$
 {\rm kl}(p,q)\le (p-q)^2/(q(1-q))\le8\Delta^2,
$$
using $\log x\le x-1$ and $q\in[1/4,3/4]$. We give a direct comparison without a global history divergence inequality.

Let $\Phi(x)=2n[\log(2n)-\log(2n-x)]$ for $0\le x\le n$. Then $x\le\Phi(x)\le2x$ by the log inequality in both directions. Write $M_p(x,y)=px+(1-p)y$. At every vertex, for conditional bit probabilities $p,q$ and any continuation values $x,y\in[0,n]$,
$$
 \Phi(M_q(x,y))\le M_p(\Phi(x),\Phi(y))+2n\,{\rm kl}(p,q).
$$
To see this put $a=2n-x$, $b=2n-y$, $c=qa+(1-q)b$. Apply $\log u\le u-1$ to $qa/(pc)$ and $(1-q)b/((1-p)c)$ and average with weights $p,1-p$.

For each subtree let $C_0,C_i$ denote its expected future counts of plays of the tested arm under the two laws. For a past count $k$ with $k$ plus the remaining depth at most $n$, induction gives
$$
 \Phi(k+C_i)\le2(k+C_0)+16n\Delta^2 C_0.
$$
At a leaf use the upper estimate on $\Phi$. At an internal node add the current indicator to the past count in both children. Apply the mixture inequality and charge the extra term only for a play of the tested arm. At the root use the lower estimate and then average over the learner's independent random seed. Hence $\mathbb E_i N_i\le(2+16n\Delta^2)\mathbb E_0 N_i$. Under $B_\pi<n\Delta/8$ and $\Delta B_\pi\le M/64$ this is at most $n/2$ for a least-sampled arm by the same counting argument as before. Only constants in (2) change.

## 3. How much must a single policy lose relative to the display?

There is a sharp constant-factor answer for the **simultaneous multiplier** of the proposed bound, including the finite-horizon saturation. Set
$$
 H=\min(n,\sqrt{Kn}),\quad A=\min(H,\sqrt{rnL}),\quad
 J(e)=\min\{A+e\sqrt r\,n,H\}.
$$
Up to absolute factors this is the displayed target with the trivial cap $n$. Replacing $d$ by $r$ makes no difference when $d>K$ since the cap is already attained for $L=\log(2K)$. Put
$$
 Q=\inf_\pi\sup_{0\le e\le1}\frac{F_\pi(e)}{J(e)}.
$$
Equivalently this is the best uniform multiplier using $J$ at the actual misspecification, by monotonicity. Then
$$
 Q\ \asymp\ \min\{n/H,\ \sqrt{H/A}\}.                                 \tag{5}
$$
For a policy with multiplier $q$, we have $B_\pi\le qA$, while (2) gives $qH\ge c\min(n, H^2/(qA))$ at $e=1$. The unrestricted lower bound ensures $q>0$. This proves the lower comparison in (5). For the upper comparison, the pure structured policy with $B=0$ pays a constant multiple of $J$ wherever $J<H$ and at most $n$ elsewhere. This gives $O(n/H)$. If $K\le n$, use (1) with $B=\sqrt{AH}$. Then $\sqrt{Dn}\le A$, the ratio is $O(B/A)$ wherever $J<H$, and $O(H/B)$ elsewhere. If $K>n$, $n/H=1$ already suffices.

For example, take $d=2$ and $K$ of order $n^{2/3}$. A policy within polylogarithmic factors of the linear rate must incur order $n$ in the worst case, by (2). The desired fallback is of order $n^{5/6}$. Even allowing a compromise on both rates costs a factor of order $(K/\log(2K))^{1/4}$ at these sizes. This rules out the proposed simultaneous bound with any fixed polylogarithmic slack. A more sensitive test uses (4) with polynomially many arms in the dimension. If $B_\pi\lesssim K$ and $n\gg K$, an error as small as order $1/\sqrt r$ can already cost order $n$.

The benchmark in (5) uses the particular display, including its logarithmic factor. For a different benchmark that is *zero* at exact linearity in dimension one, any finite multiplier requires $B_\pi=0$. The lower bound then forces order $n$ at $e=1$. Specifically, against $\min(en,H)$ the best multiplier is of order $n/H$ by the scalar rule above, requiring zero regret at $e=0$ and taking ratios only at positive $e$.

## 4. A master with a constant initial credit

Here is a general composition bound. It uses rested learners, meaning each advances one step only when called. The optimal mean $\mu^\star$ is common and fixed. All actual chosen means are in $[\mu^\star-1,\mu^\star]$. They may depend on prior observations. A selected learner chooses an action before the new noise is drawn and sees its observation. Let $N_i$ be learner $i$'s final number of calls. Write $G_i(s)$ for cumulative pseudo-regret on its first $s\le N_i$ calls and $S_i(s)$ for the sum of its observation noises. Thus its observed cumulative reward is $s\mu^\star-G_i(s)+S_i(s)$. A learner that always plays the same arm is allowed.

Give each learner $i$ an initial credit $a_i\ge0$ and a price $\lambda_i>0$. At every round use a learner maximizing
$$
 I_i(s)=\frac{\text{observed cumulative reward of }i+a_i+1/\lambda_i}{s}
          -\lambda_i,\qquad I_i(0)=+\infty,                           \tag{6}
$$
with $s$ its current count. Use a fixed tie rule. The only time dependence in (6) is through the counts and rewards. We use no tests to remove a learner. The comparison below is inspired by [unbalanced MOSS](https://arxiv.org/pdf/1511.00048#page=5) and the [meta-UCB of Cutkosky, Das and Purohit](https://arxiv.org/pdf/2012.13115#page=5). The different index allows a short analysis of a base that has a nonzero and unknown approximation error.

For comparison with any fixed $j$ and any $b\ge0$, put
$$
 Z_j=\max_{1\le s\le N_j}\frac{(G_j(s)-a_j-bs)_+}{s}.
$$
Use zero for an empty maximum of nonnegative terms. The algorithm uses neither $Z_j$ nor $b$. We claim
$$
 \mathbb E\sum_i G_i(N_i)\le a_j+n(b+\mathbb E Z_j)
 +\tfrac32 n\lambda_j+\sum_{i\ne j}(1+a_i+\tfrac{3}{2\lambda_i}).      \tag{7}
$$

To prove it define
$$
 U_i=\max_{1\le s\le N_i}\frac{(-S_i(s)-1/\lambda_i)_+}{s},\qquad
 V_i=\max_{0\le s\le N_i}(S_i(s)-\lambda_i s).
$$
Then $\mathbb E U_i\le\lambda_i/2$ and $\mathbb E V_i\le1/(2\lambda_i)$. Indeed for each fixed real $z$ the process $\exp(zS_i(s)-z^2s/2)$ on global time, with $s$ the number of uses so far, is a nonnegative supermartingale starting at one. It stays fixed when $i$ is skipped. Conditional subgaussianity applies after the action and hence also after averaging over it. The maximal inequality with $z=-2x$ gives $\Pr(U_i>x)\le e^{-2x/\lambda_i}$ for $x>0$. With $z=2\lambda_i$ it gives $\Pr(V_i>x)\le e^{-2\lambda_i x}$. Integrate both inequalities. No independence across learners or stopping counts is needed.

At all decisions $I_j\ge\mu^\star-D_j$ with $D_j=b+Z_j+U_j+\lambda_j$. At the last selection of any $i\ne j$ already used $s\ge1$ times, multiply $I_i(s)\ge\mu^\star-D_j$ by $s$. It yields
$$
 G_i(s)\le a_i+1/\lambda_i+V_i+sD_j.
$$
The last pull adds at most one. The resulting bound with $N_iD_j$ also holds when $N_i\le1$. For $j$ use $G_j(N_j)\le a_j+N_j D_j$ directly. Summing and taking expectations gives (7). In particular no union bound over arms appears.

### 4.1. A moment condition that suffices

We record how to control $\mathbb E Z_j$ when the learner is not a fixed arm. Suppose that, for some $D_0>0$, every dyadic $m\le n$ satisfies
$$
 \left\|\max_{m\le s<2m,\ s\le N_j}
     (G_j(s)-bs)_+\right\|_{L^4}\ \le\ c_0\sqrt{D_0 m}.               \tag{8}
$$
Here $m=1,2,4,\ldots$ and (8) is required under the actual interruptions. Let $W_m$ denote the maximum inside the norm. For any $a_j>0$,
$$
 \mathbb E Z_j\le \sum_m\frac{\mathbb E(W_m-a_j)_+}{m}
 \le \sum_m\min\left\{c_0\sqrt{D_0/m},\,
                   c_0^4 D_0^2 m/a_j^3\right\}
 \ \le\ C c_0^2 D_0/a_j.                                             \tag{9}
$$
For the second estimate use $(w-a)_+\le w^4/a^3$ for nonnegative $w$. Split at $m=a_j^2/(c_0^2D_0)$. The two geometric series satisfy the stated bound even if the split point is outside the range of $m$. For a repeated arm use $a_i=0$ and $b$ its fixed gap, so $Z_i=0$.

## 5. A structured learner that tolerates pauses

In this section $r=\min(d,K)\ge2$. We prove (8) with $D_0=rL$ and $b=C e\sqrt r$ for a learner unaware of $e$. We use [phased elimination of Lattimore, Szepesvári and Weisz, Algorithm 1](https://proceedings.mlr.press/v119/lattimore20a/lattimore20a.pdf#page=5), with restarts and phase-dependent thresholds. Their fixed-set algorithm already adapts to unknown uniform error. Here the goal is a moment bound with no horizon logarithm, even in the presence of interruptions.

Start successive epochs of $H=1,2,4,\ldots$ calls to this learner. Each epoch starts with all arms active. In it use planned batch lengths
$$
 m=2r,\ 4r,\ 8r,\ldots
$$
until the epoch is exhausted. Truncate the last batch if necessary. If a batch begins with only zero features, keep playing one active arm for the rest of the epoch. A truncated batch needs no estimate. A full batch of planned length $m\le H$ uses the following design.

### 5.1. Estimation

Work on the span of the active features, of dimension $r'\le r$. In an orthonormal coordinate system on this span select, with repetitions, a list of $m$ active features $x_1',\ldots,x_m'$ maximizing the determinant of $G=\sum_\ell x_\ell' x_\ell'{}^\top$. Commit to the corresponding arms in a fixed order for this batch. There are finitely many lists, and the maximum determinant is positive by spanning. No computational efficiency is needed.

We use [Madan, Singh, Tantipongpipat and Xie, Lemma 9](https://proceedings.mlr.press/v99/madan19a/madan19a.pdf#page=6). For any active row $x$ write $l=x^\top G^{-1}x$, $l_\ell=x_\ell'{}^\top G^{-1}x_\ell'$ and $c_\ell=x^\top G^{-1}x_\ell'$. Exchanging occurrence $\ell$ for $x$ gives determinant ratio
$$
 (1+l)(1-l_\ell)+c_\ell^2\le1
$$
by the two-column determinant identity. Summing, $\sum l_\ell=r'$ and $\sum c_\ell^2=l$ give $(m-r'+1)l\le r'$, hence $l\le2r/m$.

Predict arm $x$ by $\widehat\mu_x=\sum_\ell c_\ell Y_\ell$ with $Y_\ell$ the observations on the list. For identical feature rows we retain the arm labels since their true means can differ. The deterministic prediction error, including the target's own error, is at most
$$
 e\left(1+\sum_\ell |c_\ell|\right)\le e(1+\sqrt{2r})=:b_0.
$$
Indeed the linear predictions are reproduced exactly by this formula, and Cauchy–Schwarz bounds the coefficient sum. The random term is $\sum_\ell c_\ell\eta_\ell$ with squared coefficient sum at most $2r/m$.

### 5.2. A bound on the worst excess noise in the epoch

For each planned batch of length $m\le H$, set
$$
 q_m=\sqrt{\frac{4r}{m}\log\!\left(2K(H/m)^4\right)}.
$$
At completion retain the arms within $4q_m$ of the largest prediction, including ties. Let $Z$ be the maximum of $(|\sum_\ell c_\ell\eta_\ell|-q_m)_+$ over completed estimates and active arms during this epoch, with zero for no estimate. Then for $z>0$,
$$
 \Pr(Z>z)\le\sum_{m\le H}\left(\frac{m}{H}\right)^4
                         \exp(-m z^2/(4r)),                          \tag{10}
$$
where the sum uses only the planned lengths.

For clarity, condition on the start of one such batch and its list. For a fixed target, accumulate $\lambda c_\ell\eta_\ell-\lambda^2 c_\ell^2/2$ only on the corresponding calls and stop by the end of the batch or the global horizon. The exponential of this sum is a supermartingale of initial value one. On the event of completion and a positive noise sum exceeding $u$, its terminal value is at least $\exp(\lambda u-\lambda^2 r/m)$ for $\lambda>0$. Taking $\lambda=mu/(2r)$ and also using the negative sign gives probability at most $2\exp(-m u^2/(4r))$. This bounds a joint event. Conditioning on completion itself could introduce bias. The bound integrates over possible start histories, including the possibility of never starting. Take $u=q_m+z$ and sum over arms and lengths to obtain (10).

Integration against $4z^3\,dz$ gives
$$
 \mathbb E Z^4\le32r^2\sum_{m\le H} m^2/H^4\le C r^2/H^2,
$$
where the geometric spacing is essential.

### 5.3. Why errors do not accumulate across phases

Put $W=b_0+Z$. Every completed prediction is within $q_m+W$ of its target. The threshold itself is necessary even when $Z=0$. For the zero-span case one may continue the analysis with virtual predictions zero at each remaining phase boundary and no deletions. Their errors are at most $e$. While $q_m\ge W$, a best arm survives since its predicted deficit is at most $2(q_m+W)\le4q_m$. Every survivor then has true gap at most $4q_m+2(q_m+W)\le8q_m$.

At the first completed batch with $q_m<W$ all its entrants were already good enough. If this is the first batch, then $q_{2r}\ge\sqrt{2\log(2K)}>1$ bounds all gaps. Otherwise, writing $A_m=\log(2K(H/m)^4)\ge\log4$, the squared ratio $(q_{m/2}/q_m)^2=2(1+4\log(2)/A_m)\le6$, so $q_{m/2}<3q_m$. Hence every entrant has gap at most $24W$. From this point onward we use just set inclusion. There is no need to charge an additional bias for each future deletion. In a truncated batch the entering set alone suffices.

The first batch costs at most $\min(2r,H)$. Subsequent batches before loss of the guarantee cost in total at most $\sum_{m\le H}16m q_m$, because the next batch after $m$ uses at most $2m$ samples. This sum is at most $C\sqrt{rHL}$ by grouping $m/H$ between consecutive powers of two and summing $2^{-j/2}\sqrt{1+j}$ for $j\ge0$. All plays after the first threshold crossing cost at most $24WH$. Altogether the epoch regret is at most
$$
 C\sqrt{rHL}+24(b_0+Z)H,                                             \tag{11}
$$
including if the last batch, or the whole epoch, did not complete.

For $m$ a power of two, counts $m,\ldots,2m-1$ are in the epoch of size $m$. Sum (11) over the epochs of lengths $H\le m$, using zero cost for unused epochs. For $s$ in this range $\sum H<2s$. Thus $b=48b_0$ absorbs all deterministic bias terms, and the $L^4$ norm of the nonnegative remainder is at most $C\sum_{H\le m}\sqrt{rHL}\le C'\sqrt{rLm}$ by the triangle inequality and (10). This proves (8).

## 6. Obtaining both guarantees on one trajectory

First, a policy using only the structured learner of §5 has expected regret at most $C(\sqrt{rLn}+e\sqrt r\,n)$ by (11). A policy using only literal arms has expected regret at most $C\sqrt{Kn}$ by (7) with all $a_i=0$, $\lambda_i=\sqrt{K/n}$ and comparator a best arm, using the trivial $n$ for $K>n$. Thus if $d\ge2$ and $rL\ge K$ the literal policy alone proves (1). In dimension one use the known choice of §2.2 as the structured learner. These observations also prove the pure structured option of (1). For $B\le K$, $Kn/B\ge n$ so this option suffices.

It remains to treat $K<B\le\sqrt{Kn}$, which implies $K<n$, and either $d=1$ or $rL<K$. Use the following $K+1$ learners in (6).

* The structured learner has $a_0=\sqrt{Dn}$ and $\lambda_0=B/n$. In dimension one $Z_0=0$ with $b=2e$. In the other case $b=48b_0$ and (9) gives $n\mathbb E Z_0\le C\sqrt{Dn}$.
* Each literal arm has zero initial credit and price $\lambda_i=K/B$. A play of a literal arm does not advance the structured learner, even if it would have chosen that arm.

Apply (7) to learner zero. The $K$ literal arms cost at most $K+3B/2$, giving the structured regret bound. Apply (7) again to a best literal arm, now with $b=Z_j=0$. The total is at most
$$
 3Kn/(2B)+K+\sqrt{Dn}+3n/(2B)+3B/2.
$$
Since $K<B\le Kn/B$, this proves the desired fallback. Both comparisons refer to exactly the same run. Taking their minimum and the trivial cap proves (1). Nothing in the policy calls a test of the hypothesis $\epsilon_X(\mu)=0$.

## 7. Many feature descriptions

### 7.1. A simultaneous guarantee

A learner may have many plausible lists of features for the same arms. Let a structured option $i$ have (8) with $D_i\ge1$, an absolute $c_0$, and an unknown linear cost $b_i$ per call. A literal option plays just one arm, has $D_i=0$ and $b_i$ equal to its gap. Choose targets $0<B_i\le n$ and set
$$
 \lambda_i=B_i/n,\qquad a_i=nD_i/B_i.
$$
For every fixed comparator $j$, equations (7)–(9) give, simultaneously in the sense of expected regret,
$$
 R\le C\left(B_j+nb_j+\frac{nD_j}{B_j}
              +\sum_{i\ne j}\frac{n(1+D_i)}{B_i}\right).              \tag{12}
$$
For example, one may use all the structured options on the same arms, with $D_i$ the number of feature coordinates times $\log(2K)$, and $b_i$ proportional to their respective uniform errors times the square root of their dimensions. The same bound holds if an option uses a subset of the arms. Add the gap of the best member of that subset to its $b_i$, since each play pays exactly that much additional regret. The estimate needs no independence across the options. Earlier work already introduced asymmetric target conditions for combining stochastic bandits. The point of (12) is the unknown error term and the absence of extra master logarithms under (8).

### 7.2. When the cost of the alternatives adds up

This example shows why a sum occurs in (12) and how the summands can change with misspecification. There is an anchor arm and disjoint groups of sizes $k_j\ge1$ for $1\le j\le J$. The baseline is a rank-one description with an anchor of greatest absolute feature. Description $j$ has $s_j+1$ coordinates, $1\le s_j\le k_j$. Outside group $j$ each row is a scalar multiple of the anchor row by a number in $[-1,1]$. This includes the possibility of a zero row. Thus at error $e_j$, every outside arm has mean at most the anchor mean plus $2e_j$, by the scalar argument.

Take budgets $0<B_0\le\min_j B_j$, $B_j\le n$ and radii $ne_j\le B_j$. Let
$$
 H_j=
 \begin{cases}
 \min\{k_j,(s_j+1)\log(2k_j+2)\}&\text{if } ne_j\sqrt{s_j}\le B_j,\\
 k_j&\text{otherwise}.
 \end{cases}
$$
If $\sum_j nH_j/B_j\le B_0$, a single policy achieves $O(B_0)$ on the exact baseline and $O(B_j)$ on every ball $j$. The budgets and feature lists suffice to choose a structured or literal option when the radii are specified for this simultaneous design problem. This use of the target radii is confined to §7.2. Equation (1) holds at every error without any such input.

Use the anchor as a literal option with price $B_0/n$. In each group either use one structured learner for the anchor plus the group, as in §5 with $D_j=(s_j+1)\log(2k_j+2)$, or include each group arm as its own literal option. Use the structured choice only when it gives $H_j$ via the dimension term in the first case. All options in group $j$ receive target $B_j$. The inverse-budget charges in (12) from a whole group are $O(nH_j/B_j)$, including when one of its options is the comparator. The comparator's $B_j+nb_j$ allowance is separate. The anchor charge $n/B_0$ when comparing with group $j$ is at most $B_j$ by the assumed sum bound. On the exact baseline compare with the anchor. On ball $j$, compare with the group's structured option if present. Its per-call cost is at most $C e_j\sqrt{s_j}$ including the loss outside the group. Otherwise compare with the best arm among the group and anchor, whose gap is at most $2e_j$. These comparisons prove the claim.

**Converse for the groups.** Assume $\sqrt n\le B_j\le n/16$ for $j\ge1$. For any group with $k_j>s_j$, let $\rho_j$ be an upper bound on the absolute inner products of distinct members of some known list of $k_j$ unit vectors in $s_j$ coordinates. The sign construction allows $\rho_j=\min(1,\sqrt{6\log(2k_j+2)/s_j})$ and the polynomial construction gives $O_a(1/\sqrt{s_j})$ when $k_j\le s_j^a$. Put
$$
 h_j=\begin{cases}
 k_j& k_j>s_j\text{ and }ne_j\ge8\rho_j B_j,\\
 s_j&\text{otherwise}.
 \end{cases}
$$
There is a common collection of feature lists of the stated form such that any policy with regret at most $B_j$ throughout ball $j$ for all $j\ge1$ pays at least
$$
 \frac1{64}\sum_j \frac{n h_j}{B_j}                                   \tag{13}
$$
on an exactly linear baseline. If the right side exceeds $n$, the alternative guarantees themselves are infeasible. Thus outside the indicated transition interval this sum is necessary as well, up to constants and the dimension logarithm. Even with radii much smaller than $B_j/n$, a group can cost as much to insure as $k_j$ literal arms.

To prove (13) let the reference mean vector $u$ have anchor entry $1/2$ and entries $1/2-\Delta_j$ on group $j$, with $\Delta_j=4B_j/n$. The reference feature list is the single column $u$. In list $j$ take the first column $u/2$. Append $s_j$ coordinates that are zero off group $j$. In the first case of the definition of $h_j$ append half the corresponding unit vector in the group. In the other case append half the distinct basis vectors on $s_j$ designated arms and zeros on all others. All rows have norm at most one. This constructs the lists before choosing the alternative.

For each of the $h_j$ designated arms, raise its mean by $2\Delta_j$ with all other means unchanged. The new mean vector is in ball $j$. Indeed the coefficient two on the first column and $4\Delta_j$ times the designated direction on the others produce error at most $2\Delta_j\rho_j$ in the first case and zero in the second. All means lie in $[0,1]$. Against this alternative the expected number of plays of the designated arm must be at least $3n/4$, since every other arm loses at least $\Delta_j$. If its reference count has expectation below $n/2$, (3) and Pinsker imply that this expectation is at least $1/(16\Delta_j^2)$. The same inequality holds if its expectation is at least $n/2$, since $B_j\ge\sqrt n$. Each such arm therefore costs at least $1/(16\Delta_j)=n/(64B_j)$ on one and the same reference instance. The arms are disjoint, so these contributions add.

## 8. Which changing menus admit a fallback?

The fixed-set counterexample rules out the simultaneous target in every extension permitting constant menus. Even if the menus must vary, one can add an irrelevant zero arm on alternate rounds, reducing the number of candidates by one if needed. This arm can also be simulated at no extra information cost in (3). If fresh arm identities with unrelated means are allowed at every round, a fallback depending only on the number of choices **per round** is impossible even with the error bound supplied. For example offer two fresh positive scalar features each time, all distinct and at most one, and choose independently in advance which of each pair has mean one and which has mean zero. The zero parameter certifies uniform error at most one. The expected loss is $n/2$ against the instantaneous best choices with zero observation noise, so some fixed sequence is hard.

A different situation arises if each menu is a nonempty subset of a **known dictionary of $K$ arms** with fixed means. The comparator here is the best available arm each round. This includes the fixed-list problem. We give a separate procedure because the common optimal mean in §4 can now change.

**Additional bounds.** Fix $0<B\le\sqrt{Kn}$ and failure probability $\delta\in(0,1)$. When the menus are fixed before play and potential observations are independent across rounds, there is a policy with probability at least $1-\delta$ guaranteeing pseudo-regret
$$
 \widetilde O\left(\min\{n,\ \sqrt{rn}+B+
              \min\{e\sqrt r\,n,\ Kn/B\}\}\right).                     \tag{14}
$$
In the first case assume fixed deterministic menus, or impose the independence, mean and tail conditions conditional on the entire menu sequence. Within a round potential observations may be dependent. Only the played reward is observed. For predictable menus that can respond to past rewards and actions and with just the original conditional noise assumption, we obtain
$$
 \widetilde O\left(\min\{n,\ r\sqrt n+B+
              \min\{e\sqrt r\,n,\ Kn/B\}\}\right).                     \tag{15}
$$
Here and only in these two bounds we suppress logarithms in $2nK/\delta$. Both policies are independent of $e$. Both allow omission of the clean term in dimension one. Taking $\delta=1/(2n)$ gives the expected versions. We do not assert optimality of the clean term of (15) for adaptive subsets.

### 8.1. Screen first by individual arms

Let $\eta=K/B$. For $\eta\ge1$ skip screening and use the whole menu. Otherwise maintain separate empirical arm means only on screening plays, with radii
$$
 w(s)=\sqrt{2\log(4Kn/\delta)/s}
$$
for $s\ge1$ screening observations of that arm. Take lower and upper endpoints $l_i,u_i$ at mean minus and plus the radius, with no clipping. For an untried arm use $(-\infty,+\infty)$ and first take such an available arm, if any. With probability at least $1-\delta/2$ all these intervals cover the respective means throughout. This follows from the subgaussian exponential bound stopped at each given count or the horizon, as in (10), and a union bound. The cost of first plays is at most $K$.

For all other rounds take $U=\max u_i$ and $L_0=\max l_i$ over the menu. If $U-L_0>\eta$, play the maximizer of $u_i$ as a screening play. Otherwise take $C=\{i:u_i\ge L_0\}$. If some $i\in C$ has radius greater than $\eta$, play one such arm as a screening play. In all remaining cases pass just $C$ to the structured procedure. All ties are deterministic.

On the coverage event a screening play in the first test has loss at most $2w$ and $2w>\eta$. In the second test its loss is at most $\eta+2w\le3w$ since $U\le L_0+\eta\le u_i+\eta$. Thus each arm is screened only up to count $1+O(\log(4Kn/\delta)/\eta^2)$. Summing the radii costs $O(K\log(4Kn/\delta)/\eta)$. This is $O(B\log(4Kn/\delta))$. Each menu passed on contains an optimal arm and every remaining arm has gap at most $3\eta$ by the same inequality. The fallback follows, since $B\le n\eta$. When screening is skipped, the same menu guarantee holds trivially.

### 8.2. Then use layered estimates

In dimension one use the largest absolute feature in the passed menu, as before. Otherwise work on the span of all dictionary features, treating a zero span by arbitrary play of a passed arm since all differences are at most $e$. Use
$$
 V_*=\frac1K\sum_{i=1}^K x_i x_i^\top,\qquad
 J_0=\lceil\log_2(2n)\rceil,\qquad \alpha_j=2^{-j}\quad (0\le j\le J_0).
$$
Each layer $j$ uses only its own exploration samples, collected in $V_j=V_*+\sum x x^\top$ and $y_j=\sum x Y$. Write $w_j(x)=\sqrt{x^\top V_j^{-1}x}$. Let
$$
 \kappa=2+\begin{cases}
 \sqrt{2\log(4nK(J_0+1)/\delta)}&\text{for fixed menus and independent rounds},\\
 \sqrt{r\log(1+nK)+2\log(2n(J_0+1)/\delta)}&\text{in the general case}.
 \end{cases}
$$
Starting in layer zero with the passed menu, at layer $j$ use these rules.

* If any remaining arm has $\kappa w_j(x)>\alpha_j$, take the first such arm in dictionary order, add its observation only to this layer, and end the round.
* Otherwise compute predictions $x^\top V_j^{-1}y_j$ for the remaining arms. Keep those within $4\alpha_j$ of the best prediction. Proceed to the next layer on this reduced menu, or, at the end of the last layer, play any survivor without updating.

Use these choices even in a singleton menu. Screening never consults the layers, and samples from the layers never enter screening statistics. This order of information is part of the procedure.

For analysis fix a best fitting parameter $\theta$, projected onto the dictionary span. Then $\|\theta\|_{V_*}\le1+e\le2$ because the true means are bounded, and $x_i^\top V_*^{-1}x_i\le K$ because $x_i x_i^\top\preceq K V_*$. We have
$$
 \log(\det V_j/\det V_*)\le r\log(1+nK)=:D_*.
$$
Indeed $V_j\preceq(1+nK)V_*$. Every new sample changes the log determinant by $\log(1+w_j(x)^2)$ with the width computed before the update. Thus a layer has at most $2D_*\kappa^2/\alpha_j^2$ observations, since $\log(1+\alpha_j^2/\kappa^2)\ge\alpha_j^2/(2\kappa^2)$.

We bound the contribution of centered noise to each prediction by $(\kappa-2)w_j(x)$ simultaneously, with failure probability at most $\delta/2$.

* For fixed menus, the [SupLinUCB argument of Chu, Li, Reyzin and Schapire](https://proceedings.mlr.press/v15/chu11a/chu11a.pdf#page=4) applies. One may generate independent reward tables for screening and each layer, each with the correct law for every round. The algorithm decides who samples before observing that round's reward, so it has the same observable law with these tables. Conditional on the screening table and those of strictly earlier layers, the round indices and arms sampled in layer $j$ are determined without its table. This follows recursively because the decision to acquire a sample uses only the current set and the layer design. Once the layer uses its predictions in a round it cannot acquire a sample that round. For a fixed dictionary target and prefix, the linear coefficients of the noise have squared sum $x^\top V_j^{-1}(V_j-V_*)V_j^{-1}x\le w_j(x)^2$. The subgaussian tail and a union bound over $nK(J_0+1)$ predictions prove the claim.
* Under adaptive menus use self-normalization as in [Abbasi-Yadkori, Pál and Szepesvári, Theorem 3](https://arxiv.org/pdf/1102.2670#page=3). In detail, at a fixed prefix let $S=\sum x\eta_t$ over the samples of a given layer. Here $\eta_t$ denotes centered reward noise. For each $z$ the expectation of $\exp(z^\top S-z^\top(V_j-V_*)z/2)$ is at most one by successive conditioning. Integrating over $z\sim N(0,V_*^{-1})$ and completing the square gives $\mathbb E[\sqrt{\det V_*/\det V_j}\exp(\|S\|_{V_j^{-1}}^2/2)]\le1$. Use Markov's inequality and union over times and layers, then Cauchy–Schwarz for every tested arm. No conditional independence of the design is assumed.

The regularization error is at most $2w_j(x)$. The misspecification terms in a prediction from $m_j$ samples contribute at most $e(1+\sqrt{m_j}\,w_j(x))$ by the coefficient bound above, which is deterministic. Therefore whenever predictions are actually used for elimination,
$$
 |\widehat\mu_x-\mu_x|\le \alpha_j+W_*,\qquad
 W_*=e(1+\sqrt{2D_*}).
$$
While $\alpha_j\ge W_*$, the optimal arm on the menu survives and every survivor has gap at most $8\alpha_j$. If a layer is reached with $\alpha_j<W_*$ for the first time, then its entering set already has gaps at most $16W_*$, using the factor two between levels or the trivial bound at layer zero. This controls all deeper plays in that round. Thus exploration at layer $j$ costs at most $16(\alpha_j+W_*)$ per play and the terminal action costs at most $16(\alpha_{J_0}+W_*)$.

For the exploratory terms use
$$
 \sum_j m_j\alpha_j
 \le \sum_j\min\{n\alpha_j,2D_*\kappa^2/\alpha_j\}
 \le C\kappa\sqrt{nD_*}.
$$
Split the geometric sum at $\kappa\sqrt{2D_*/n}$. The terminal statistical terms sum to at most $16$. Add the screening cost, and use the additional $3n\eta$ cap on the loss after screening. This proves (14) and (15). In the fixed menu-sequence case the information order matters. If the environment picks later menus based on observed rewards, the lower layers can learn about a higher layer's observations through the menus themselves.

The general case here concerns a fixed dictionary. [Jin](https://arxiv.org/pdf/2609.15170#page=1) shows that fresh adaptive menus can change even the clean dimension dependence. The number of distinct arms ever available is a different budget from the number visible at one round.

## 9. Precedents and interpretation

The catalogue combines two ambitions. [Foster, Gentile, Mohri and Zimmert, §1.1](https://arxiv.org/pdf/2107.05745v1#page=2) discuss adaptation to the approximation error with changing action sets. [Their Theorem 1](https://arxiv.org/pdf/2107.05745v1#page=5) supplies a weighted-regression reduction. The requirement of a simultaneous finite-arm fallback here is the catalogue's additional comparison. The unknown-error guarantee for the **fixed** set is already explicit in [Lattimore, Szepesvári and Weisz, Proposition 5.1](https://proceedings.mlr.press/v119/lattimore20a/lattimore20a.pdf#page=5). In particular, their displayed elimination rule takes no error level as input. The known-error refinement there changes the logarithm.

[Ghosh, Ray Chowdhury and Gopalan, Theorem 1 and appendix](https://arxiv.org/pdf/1704.06880#page=8) already give the single-arm perturbation argument. Our (3)–(4) make the horizon, arm count, allowed linear regret and approximation radius explicit, including when a polylogarithmic loss is allowed on the linear class. The polynomial-size argument uses existing low-coherence designs. The basic negative answer and the use of low-coherence action lists for testing have substantial antecedents.

[Lattimore's regret frontier](https://arxiv.org/pdf/1511.00048#page=5) already gives a constant-factor Pareto theorem with a sum of inverse budgets for literal arms. Indeed, under his independence assumptions the scalar upper bound follows from his Corollary 3 by favoring an arm of greatest absolute feature, with the trivial pure rule at very small budgets. [Zhu and Nowak, Theorem 1](https://arxiv.org/pdf/2102.06593#page=4) establish a related product obstruction when adapting to unknown intrinsic dimension. [Liu, Attias and Roy, Theorems 3.2 and 3.7](https://arxiv.org/pdf/2407.00950#page=6) obtain a product frontier for causal structure with additional post-action observations. We claim no priority for the product law at two endpoints.

[Cutkosky, Das and Purohit, Algorithm 1 and Theorem 1](https://arxiv.org/pdf/2012.13115#page=5) already combine stochastic bandit algorithms as arms with individual targets and subtract a target-dependent price. Their analysis uses high-probability regret envelopes for well-specified learners. Here (6) gives an expectation guarantee against an arbitrary base with an additive approximation slope and a bound on prefix moments. The proposed contributions are the simultaneous radius-dependent comparison, its constant-factor multiplier for the stated target, and the extensions and proofs above. We leave precise logarithmic factors of the true minimax rate for all dictionary sizes and the adaptive-subset dimension dependence open. Priority and human review are pending.
