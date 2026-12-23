# When can hidden answers reveal which rater is better?

**Yes.** Pilliat's two-worker example asks whether repeated binary responses or Gaussian noise break the linear ranking barrier with unknown labels. They do. With independent Poisson counts of mean $\lambda>0$ per rater and item, the minimax expected squared ranking loss is of order
$$
\min\{d,\sqrt d/\lambda\}.
$$
With one standard Gaussian report per cell, it is of order $\sqrt d$. These statements concern ordering two raters whose relative quality never crosses. No labels need be revealed. The loss is sublinear exactly when $\lambda\sqrt d\to\infty$. The rate with repeated binary reports changes when $\lambda$ is comparable to $d^{-1/2}$.

## Model and result

There are $d\ge1$ items. Fix hidden $x_k\in\{-1,1\}$ and two unknown ability rows $M_i\in[0,1]^d$, one coordinatewise at least the other. Set $R=\sum_k(M_{1k}-M_{2k})^2$. Choosing the weaker rater costs $2R$, the squared Frobenius loss of exchanging the rows. Ties between identical rows cost zero. We take the worst expected loss over fixed signs and rows and minimize over all randomized rules. This is the two-worker ranking problem after Proposition 4 in [Pilliat, COLT 2025, §3.2](https://raw.githubusercontent.com/mlresearch/v291/main/assets/pilliat25a/pilliat25a.pdf#page=9), with the ranking convention of §2.2. Here $\lambda$ in the Poisson experiment is the paper’s mean count $\lambda^\prime$. The chance of at least one observation in that cell is $1-e^{-\lambda}$. A mask probability and a Gaussian precision will be specified separately.

The following extension permits different known designs across items. Within an item the two raters have the same design. All reports and masks or counts are independent conditional on the parameters. The signs are common to both raters. All counts, masks and item and rater identities are observed. For each item choose one of the following experiments and assign the indicated weight $v_k$.

* **Repeated binary reports.** Per cell take a Poisson number of reports with mean $\lambda_k>0$. A report in $\{-1,1\}$ has mean $x_kM_{ik}$. Set $v_k=\lambda_k^2$.
* **Gaussian reports.** Observe a normal variable with mean $x_kM_{ik}$ and precision $\lambda_k>0$ in each cell. Set $v_k=\lambda_k^2$. Alternatively, observe one unit-variance report per cell with independent probability $p_k\in[0,1]$. Set $v_k=p_k$ in this masked design.
* **Single binary reports.** Observe at most one binary report per cell with any fixed independent masking probability. Set $v_k=0$. This also covers absent items.

Define the deterministic quantity
$$
\Phi(v)=\max\Big\{\sum_{k=1}^d h_k:\ 0\le h_k\le1,\quad\sum_{k=1}^d v_k h_k^2\le1\Big\}.
$$
Then the minimax risk lies between $\Phi(v)/4$ and $2^{19}\Phi(v)$. When every Poisson intensity and Gaussian precision is at most one, the upper bound improves to $8\Phi(v)$. In particular the constants are uniform over the sparse Poisson range in the source. For equal positive $v$, Cauchy–Schwarz and a constant maximizing vector give $\Phi=\min(d,\sqrt{d/v})$. For $v=0$ throughout, the risk is exactly $d$.

## A pair of hard distributions

Fix feasible $h$. Under the first prior make rater 1 stronger on every item with squared ability $t_k=h_k/2$ and rater 2 completely uninformative. Under the second prior exchange the rows. Use independent fair truth signs on the items, and denote the two mixture laws by $P_+,P_-$. Each prior is supported on admissible fixed instances. Under the reference law $Q$ both rows have zero ability. Write $L_\pm=dP_\pm/dQ$. Under $Q$ these likelihood ratios are independent since they depend on disjoint rows. Their second moments both equal a product $F$ over items.

For a single informative binary row entry with count $j$, conditional on truth sign $s$ the density ratio given its reports $Y_\ell$ is $\prod_{\ell=1}^j(1+s\sqrt t\,Y_\ell)$. To square the averaged likelihood, take two independent copies of the hidden sign. The resulting second moment over fair reports is
$$
\frac{(1+t)^j+(1-t)^j}{2}.
$$
It is exactly one when $j=0,1$. Poisson averaging gives $\cosh(\lambda t)$. For a Gaussian report of precision $\lambda$, multiply the shifted-normal likelihood ratios for the two signs and integrate under the zero-mean normal. Their expectation for fixed signs $s,s'$ is $\exp(\lambda tss')$, again yielding $\cosh(\lambda t)$. Under unit precision with a random mask the factor is $1+p(\cosh(t)-1)$.

Using $\cosh z\le\exp(z^2/2)$ by the power series and $\cosh t-1\le t^2$ for $0\le t\le1$ gives
$$
F\le\exp\Big(\sum_k v_k t_k^2\Big)\le e^{1/4}\le4/3.
$$
Cauchy–Schwarz bounds total variation between the two priors' data laws by $\tfrac12\sqrt{\mathbb E_Q(L_+-L_-)^2}=\sqrt{(F-1)/2}\le1/2$. A randomized test with equal prior weights therefore errs with probability at least $1/4$. Its loss upon error is $\sum_k h_k$. Taking the maximum gives the lower bound. For all single binary experiments, take $t_k=1$ instead. The two data laws then coincide, yielding a lower bound $d$, attained by random guessing.

## How to combine unequal items

If $\sum v_k\le1$, then $\Phi=d$ and guessing suffices. Otherwise take $\beta>0$ such that
$$
h_k=\min(1,\beta/v_k),\qquad \sum v_k h_k^2=1,
$$
using $h_k=1$ at zero weight. Such a choice exists by continuity and monotonicity. Form $w_k=v_k h_k/\beta\in[0,1]$ and put
$$
B=\sum(1-w_k),\qquad D=\Big(\sum_{v_k>0}w_k^2/v_k\Big)^{1/2}=1/\beta .
$$
Then $B+D=\sum h_k=\Phi$. Indeed, $(1-w_k)h_k=1-w_k$ and $\sum w_k h_k=D$. For any feasible $g$, decompose $\sum g_k=\sum(1-w_k)g_k+\sum w_k g_k$ and bound the terms by $B$ and $D$ using the cap and Cauchy–Schwarz.

Write $\delta=M_{1k}-M_{2k}$ and $u=M_{1k}+M_{2k}$ itemwise. The unknown order ensures that the signs of all nonzero $\delta$ agree. We construct independent scores $Z_k$ for positive-weight items with
$$
\operatorname{sgn}(\delta)\,\mathbb E Z_k\ge\delta^2,\qquad
\operatorname{Var}Z_k\le 2^{15}(v_k^{-1}+\delta^2/\sqrt{v_k}).
$$
The mean is zero for equal abilities. Set $Z_k=0$ at zero weight. Rank according to the sign of $S=\sum w_k Z_k$, with any tie rule. Its mean in the correct direction is at least $R-B$ and its variance is at most $2^{15}(D^2+DR)$, since each $w_k/\sqrt{v_k}\le D$ when $v_k>0$. If $R\le2\Phi$, the loss is at most $4\Phi$. Otherwise an error needs a deviation of at least $R/2$. Chebyshev's inequality gives expected loss at most $8\cdot 2^{15}(D^2/R+D)\le 2^{19}\Phi$.

In the sparse designs below we have $\operatorname{Var} Z_k\le14/v_k$. On an error, $R\le B+|S-\mathbb ES|$, so the expected loss is at most $2(B+\sqrt{14}D)\le8\Phi$.

## Squared scores from rare repeats

For binary reports with $0<\lambda\le1$, keep a cell exactly when it has two reports. Multiply those two reports and divide by the known selection probability $p=\Pr\{\mathrm{Pois}(\lambda)=2\}=e^{-\lambda}\lambda^2/2\ge\lambda^2/6$. In every other case use zero. The product has conditional mean $(x_k M_{ik})^2=M_{ik}^2$. Selection multiplies the expectation by $p$ and division cancels it. The second moment is $1/p$.

For Gaussian precision $\lambda\le1$, use $Y^2-1/\lambda$, of mean $M_{ik}^2$ and variance $2/\lambda^2+4M_{ik}^2/\lambda\le6/\lambda^2$. With mask probability $p>0$ and unit precision use $(Y^2-1)/p$ if observed, zero otherwise. Its second moment is $(2+4M_{ik}^2+M_{ik}^4)/p\le7/p$.

Subtract the second rater's score from the first rater's. This has mean $\delta u$, of magnitude at least $\delta^2$ in the right direction, and variance at most $14/v_k$.

## Scores when many reports arrive

For the dense designs let $\lambda>1$. In the binary experiment, randomly split the Poisson reports into three independent streams per cell of mean count $\alpha=\lambda/3$, and use the sum of the reports in a stream divided by $\alpha$. In the Gaussian experiment we can generate three independent observations of precision $\alpha$ for each cell. For each observed report $Y$, independently of the data and across cells, generate auxiliary noise as follows. To $Y$ add three independent centered normals of variance $1/\alpha$ after subtracting their sample average from each of them. The resulting jointly Gaussian vector has diagonal covariance with entries $1/\alpha$.

From the first two streams take the differences of the two raters' measurements, denoted $X$ and $A$. From the third take their sum $V$. All three statistics are independent, have means $x_k\delta,x_k\delta,x_ku$ and have variance $\sigma^2=2/\alpha=6/\lambda$. The Poisson variance follows since every report has squared value one. When $\sigma>2$, the score $XV$ has mean $\delta u$ and variance $\sigma^4+(\delta^2+u^2)\sigma^2\le3\sigma^4$, which suffices.

Now take $\sigma\le2$. Put $\psi(z)=\max(-1,\min(1,z/(4\sigma)))$. We claim, writing $V_u$ for the sum with sign $+1$, that
$$
\mathbb E\psi(V_u)\ge \frac{3}{16}\min(u/\sigma,1),\qquad
u^2\operatorname{Var}(\psi(V_u))\le64\sigma^2.
$$
The negative sign reflects the distribution. For Gaussian observations, differentiate the expectation in $u$ using the bounded slope and absence of atoms at the corners. For $0\le u\le\min(\sigma,2)$ the slope is $1/(4\sigma)$ on $|V_u-u|\le 2\sigma$, an event of probability at least $3/4$. The expectation is nondecreasing elsewhere.

For binary observations, $V_u$ is a difference of independent Poisson variables with means $\alpha(1+u/2)$ and $\alpha(1-u/2)$, divided by $\alpha$. For $0<u<2$ differentiating the absolutely convergent series gives
$$
\frac{d}{du}\mathbb E\psi(V_u)=
\frac{\alpha}{2}\mathbb E\left[\psi(V_u+1/\alpha)-\psi(V_u-1/\alpha)\right].
$$
Indeed differentiating the expectation of a bounded function of a Poisson variable shifts its argument by one and subtracts its unshifted value. The derivatives converge uniformly on compact mean intervals by the factorial denominator. The formula extends continuously to the endpoints by the same convergence. The derivative is nonnegative. For $u\le\min(\sigma,2)$ and $|V_u-u|\le2\sigma$, both shifted points lie in the linear segment since $1/\alpha=\sigma^2/2\le\sigma$. This gives the same derivative lower bound. Both expectations vanish at zero by symmetry. Integration proves the first claim. For $u\le8\sigma$ the second follows from the range. For $u>8\sigma$ the clipped value equals one unless $|V_u-u|>u/2$, so its squared distance from one has expectation at most $16\sigma^2/u^2$.

Use the score
$$
Z_k=\frac{16}3 X (|A|+\sigma)\psi(V).
$$
By independence and $\mathbb E|A|\ge|\delta|$, the mean has the stated sign and magnitude, using $u\ge|\delta|$. To check the variance put $C=X(|A|+\sigma)$. The second moment of $|A|+\sigma$ is at most $2\delta^2+4\sigma^2$ and its variance is at most $\sigma^2$ by the Lipschitz property of absolute value. Thus
$$
\operatorname{Var} C\le3\delta^2\sigma^2+4\sigma^4,\qquad
(\mathbb EC)^2\le\delta^2(2\delta^2+4\sigma^2).
$$
Independence gives $\operatorname{Var}(C\psi(V))\le\operatorname{Var} C+(\mathbb EC)^2\operatorname{Var}\psi(V)\le135\delta^2\sigma^2+4\sigma^4$. Multiplying by $256/9$ proves the variance claim, as $v_k=\lambda^2$.

## What the sparse certificate uses

For a common count mean, one can omit the common division by $p$. The variance of the difference of the two unscaled scores on each item is at most $2p$. Its mean in the correct direction is at least $p\delta^2$. On an error, the absolute fluctuation of the total is at least $pR$. Thus the expected loss is at most
$$
\frac{2\sqrt{2dp}}{p}=\sqrt{8d/p}\le\sqrt{48d}/\lambda
$$
when $\lambda\le1$. The first bound is sublinear at every fixed positive intensity. To obtain a rate uniform as intensities grow, use the dense construction above.

## Interpretation

The proof uses answers from the same person on the same item. One report on each of many different items can be useless for ranking when every true label is hidden. This does not imply that more repeats always improve evaluation at a fixed cost. It also leaves the joint dependence on a growing number of workers and items outside the two-worker regime unresolved.
