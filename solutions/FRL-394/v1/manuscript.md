# Can every fixed emphasis decay still permit unstable average-reward TD?

**Yes.** For each $0<\beta<1$, a four-state problem with one feature has a negative eigenvalue in the mean-update matrix of [FRL-394](../../../questions/FRL-394/v1/). The same problem works for every relative gain on the reward-rate estimate. A second construction shows that the online learner itself can diverge almost surely even with uniformly bounded traces and importance ratios arbitrarily close to one.

The two conclusions call for different arguments. One compares current features with their successors under a weighted state distribution. The other follows the random product of the actual update matrices and shows that it expands area. This gives an explicit lower rate for the sum of squared reward-rate error and target-stationary mean squared value error, measured in accumulated step size.

## 1. The update and the two claims

He, Wan and Mahmood ask about fixed-decay differential emphatic temporal-difference learning in [Section 4, equation (6)](https://openreview.net/pdf?id=V0vLQvqCkpY#page=7). A behavior policy $\mu$ generates transitions. The learner estimates the reward rate and a differential value for a target policy $\pi$. Write $x_t=x(S_t)$ for a scalar state feature, $j_t$ for the reward-rate estimate and $\theta_t$ for the coefficient of the feature. Put $z_t=(j_t,\theta_t)^\top$. The relative gain is $\eta>0$. At each time,
$$
\rho_t=\frac{\pi(A_t\mid S_t)}{\mu(A_t\mid S_t)},\qquad
F_0=1,\qquad F_{t+1}=1+\beta\rho_t F_t,
$$
$$
\delta_t=R_{t+1}-j_t+(x_{t+1}-x_t)\theta_t,
\qquad
z_{t+1}=z_t+\alpha_t \rho_t F_t\delta_t
\begin{pmatrix}\eta\\x_t\end{pmatrix}.
$$

We use the gain $\eta$ on the entire first coordinate, including its term in $\theta_t$. This follows the recursion even where a displayed matrix in the source omits a gain on a cross term. The cross terms of our first limiting matrix vanish.

**Theorem 1.** Fix any $0<\beta<1$. There are four states, four actions, zero rewards, positive behavior and target policies and a single nonconstant feature with the following property. Start the behavior chain in stationarity. For any fixed $z=(j,\theta)^\top$, form the expectation of the increment per unit step with the current parameters held at $z$. Its limit has the form $-B_\beta z$. For every $\eta>0$, the matrix $B_\beta$ has a strictly negative real eigenvalue. For every constant step $\alpha>0$ the limiting mean iteration expands a fixed direction geometrically.

**Theorem 2.** For every fixed $0<\beta<1$, $\eta>0$ and $\varepsilon>0$ there is a second example of the same size with
$$
|\rho_t-1|<\varepsilon,\qquad 1\le F_t\le 2/(1-\beta)
$$
on every path. For the positive constants $a_*$ and $c$ below, take any deterministic nonincreasing sequence of steps satisfying
$$
0<\alpha_t\le a_*,\qquad A_n=\sum_{t<n}\alpha_t\longrightarrow\infty.
$$
For Lebesgue-almost every initial pair $z_0$, with probability one over the behavior draws, the actual iterates satisfy
$$
\liminf_{n\to\infty}\frac{\log\|z_n\|_\infty}{A_n}\ge b,
\qquad
b=\begin{cases}c/2&\text{if }\alpha_t\to0,\\c/4&\text{otherwise.}\end{cases}
$$
The sum of squared reward-rate error and target-stationary mean squared value error, defined in Section 7, has lower exponential rate $2b$ on the same clock. The initial physical state can be any of the four states. The exceptional set of parameter pairs may depend on the schedule. In particular the origin remains exactly fixed.

The first example is independent of $\eta$. In the second we choose the feature scale after specifying $\eta$ and the mismatch tolerance. Neither result concerns the normalized average trace introduced separately in the workshop paper.

## 2. Which states does the trace emphasize?

In both examples a state is a pair $(s,b')\in\{-1,1\}\times\{0,1\}$. An action names a destination state, and the next state is that destination. The target flips the current sign with probability $a$ and independently draws the new bit from a Bernoulli law of mean $r$. The behavior refreshes the bit fairly and preserves a fair sign marginal. Both policies use strictly positive transition probabilities. Their invariant laws have fair signs independent of the bit. For behavior the bit mean is $1/2$, and for the target it is $r$. Write these laws as $d_\mu$ and $d_\pi$.

The limiting state weights below specialize the followon resolvent of [Hallak, Tamar, Munos and Mannor, equation (2)](https://cdn.aaai.org/ojs/10227/10227-13-13755-1-2-20201228.pdf#page=2). Expanding the trace gives a finite-time identity as well.

Put $d=1-\beta$. Starting under $d_\mu$, for every test function $g$ and $t\ge0$ we have
$$
\mathbb E_\mu[F_t g(S_t)]
=d_\mu g+\sum_{k=1}^{t}\beta^k d_\mu P_\pi^k g
=d_\mu g+\frac{\beta(1-\beta^t)}{d}\,d_\pi g.
$$
Indeed, the term of age $k$ in $F_t$ has precisely the last $k$ importance ratios, ending at time $t-1$. Changing those transitions to target transitions gives the first equality. A single target step from $d_\mu$ gives $d_\pi$, which proves the second. One more ratio $\rho_t$ in the update changes the transition *out of* $S_t$ to the target rule. It leaves the total expected current weight unchanged.

The normalized limiting state law is therefore $m=d\,d_\mu+\beta d_\pi$. Its bit mean is
$$
p=\tfrac12+\beta(r-\tfrac12)=r-d(r-\tfrac12).
$$
Each feature below has the form $x(s,b')=L s(1+u b')$ with $L,u>0$. It has rank one and its span excludes every nonzero constant. Sign symmetry gives $\mathbb E_m x=0$ and $\mathbb E_m P_\pi x=0$. Conditional on sign $s$,
$$
P_\pi x=L s(1-2a)(1+ru).
$$
It follows that
$$
\mathbb E_m[x(x-P_\pi x)]=L^2 D,
\qquad
D=1+p(2u+u^2)-(1+pu)(1-2a)(1+ru).
$$
With all rewards zero, the limiting mean field at fixed parameters is
$$
-B_\beta z,\qquad B_\beta=\frac1d
\begin{pmatrix}\eta&0\\0&L^2D\end{pmatrix}.
$$

The sign of $D$ carries the effect of the distribution mismatch. At the current state the trace places less mass on the larger feature magnitude than the target would. A nearly persistent sign allows this difference in magnitudes to overcome the loss from sign changes.

## 3. Mean instability for all gains

Let behavior choose every destination with probability $1/4$. Choose
$$
r=\tfrac34,\qquad u=d/4,\qquad a=u^2/16,\qquad L=1.
$$
The target also has full support, and $p=r-u$. Expanding the expression from Section 2 gives
$$
D=-\frac{11u^2}{16}-\frac{u^3}{16}
   -\frac{7u^4}{128}-\frac{3u^5}{32}.
$$
Thus $D/d<-11u/64<0$. For $z=(0,1)^\top$, the limiting mean update $z\mapsto z-\alpha B_\beta z$ has multiplier $1-\alpha D/d>1$. Iterating gives the pair $(0,(1-\alpha D/d)^n)^\top$. This proves Theorem 1 and answers the archived question.

The argument used a fixed parameter pair inside an expectation. Substituting a learned pair dependent on the same history into that expression would require another justification. We next analyze the sampled recurrence directly.

## 4. A second family with bounded traces

Two precedents help locate the sampled question. In a discounted emphatic example at a fixed step size, Chen et al. prove that a [contracting mean multiplier](https://arxiv.org/pdf/2609.19170v1#page=5) can coexist with [positive almost-sure growth](https://arxiv.org/pdf/2609.19170v1#page=6). That example has no learned reward rate. In the average-reward setting, [Antrobius and Zhang, Example 4.5](https://arxiv.org/pdf/2605.06874v2#page=6) show mean instability for tabular differential TD under global clocks. Here we analyze actual sample paths of the coupled reward-rate and value estimates with bounded emphatic traces. The same construction covers constant and vanishing steps under the conditions of Theorem 2.

Fix $\eta>0$ and $\varepsilon>0$ as in Theorem 2. Set
$$
 e=\min\{d/4,\varepsilon/4\},\quad
 u=de,\quad r=\tfrac12+e,\quad a=u^2/16,\quad L=2\sqrt{\eta}/u.
$$
Now both policies flip the sign with probability $a$. Only the bit distributions differ. Use a fresh independent sign-flip draw and fair new bit at every behavior step. This single law of the random inputs works for every deterministic schedule. If the next bit is $b'$, the importance ratio is $1+2e(2b'-1)$. Hence the ratio differs from one by $2e<\varepsilon$. Also
$$
0<\beta\rho_t\le(1-d)(1+2e)\le1-d/2.
$$
Induction from $F_0=1$ gives $1\le F_t\le2/d$ on every path.

For this family $p=r-u$. Substitution into Section 2 yields
$$
 \frac{D}{u^2}=-1+p(1-r)+\tfrac18(1+pu)(1+ru)
 \le -1+\tfrac14+\tfrac18(19/16)^2<-\tfrac12.
$$
Here $p\le r\le3/4$ and $u\le1/4$. Define
$$
 c=\frac{-L^2D-\eta}{d}>\frac{\eta}{d}>0.
$$
In the limiting mean field at frozen estimates, scaling by $L$ makes expansion in one direction large enough to exceed contraction in the other. With $L=1$ instead, one may choose $\eta=u^2/4$.

The exact online update takes the form $z_{t+1}=(I+\alpha_t M_t)z_t$, where
$$
 M_t=\rho_t F_t
 \begin{pmatrix}\eta\\x_t\end{pmatrix}
 \begin{pmatrix}-1&x_{t+1}-x_t\end{pmatrix},
 \qquad
 W_t=\rho_tF_t\big[x_t(x_{t+1}-x_t)-\eta\big].
$$
The matrix has rank at most one and trace $W_t$, so
$$
 \det(I+\alpha_t M_t)=1+\alpha_t W_t.
$$
For a stationary start, Section 2 gives $\mathbb E W_t\to c$. We will need a statement about time averages on a single trajectory.

## 5. Time averages along the original process

Define
$$
 X=L(1+u),\quad M=2(1+2e)/d,\quad
 K=M(\eta+X)(1+2X),\qquad a_*=\min\{1,1/(2K),c/(2K^2)\}.
$$
The bounds $|W_t|\le K$ and $\|M_t\|_\infty\le K$ follow from the displayed rank-one form, where the matrix norm is induced by the maximum-coordinate norm.

**Lemma.** For any starting state,
$$
 \frac1n\sum_{t<n}W_t\longrightarrow c\quad\text{almost surely}.
$$

**Proof.** For an integer $k\ge1$ and $t\ge k$, truncate the trace to terms of ages $0$ through $k$. The discarded tail is at most $(2/d)(1-d/2)^{k+1}$. This perturbs $W_t$ by at most $K(1-d/2)^{k+1}$. Write $b_t$ for the bit at time $t$. The product $x_t x_{t+1}$ depends on signs only through the fresh flip at time $t$, and $x_t^2$ is independent of the sign. Once $t\ge k+1$, the truncated statistic uses only fresh bits among $b_{t-k},\ldots,b_{t+1}$ and the flip at $t$. In particular it forgets the initial state. Along each residue class modulo $k+2$ these variables are independent and identically distributed. Their mean is the same as under a stationary start and lies within the truncation bound of $c$, by taking the limit in the corresponding expectation for $W_t$.

Apply the strong law in each of those finitely many classes and discard the finite prefix. On the common event of probability one over all $k$, the limit superior of the absolute difference between the original average and $c$ is at most $2K(1-d/2)^{k+1}$ for every $k$. Sending $k$ to infinity proves the lemma.

Now fix any admissible schedule. Write $S_j=\sum_{t<j}(W_t-c)$. On the event in the lemma, $S_j=o(j)$. Summation by parts gives
$$
 \sum_{t<n}\alpha_t(W_t-c)
  =\alpha_{n-1}S_n+\sum_{j=1}^{n-1}(\alpha_{j-1}-\alpha_j)S_j=o(A_n).
$$
To see the last equality, the coefficients are nonnegative, and substituting $j$ for $S_j$ gives $A_n$. For each $\xi>0$, bound the tail by $|S_j|\le\xi j$. Each finite prefix contributes a bounded amount as $A_n$ diverges.

## 6. Expanding area forces typical starting points to escape

Write $P_n$ for the product taking $z_0$ to $z_n$, with the latest factor on the left. Since $|\alpha_t W_t|\le1/2$, each determinant is strictly positive. The elementary inequality $\log(1+v)\ge v-v^2$ for $|v|\le1/2$ gives
$$
 \log\det P_n\ge\sum_{t<n}\alpha_t W_t - K^2\sum_{t<n}\alpha_t^2.
$$
The ratio of the last sum of squares to $A_n$ is at most $a_*$. If $\alpha_t\to0$ it tends to zero, by bounding the tail with an arbitrarily small multiple of $A_n$. In either case
$$
 \liminf_n\frac{\log\det P_n}{A_n}\ge 2b.
$$

An expanding determinant alone need not expand every vector. We control the area of the exceptional initial vectors, allowing the most contracted direction to change with time. Fix one path with the determinant guarantee, and take $0<q<r_0<r_1<b$. For the first index $n_\ell$ with $A_{n_\ell}\ge\ell$, the area of
$$
 E_\ell=\{z\in\mathbb R^2:\|P_{n_\ell}z\|_\infty\le\exp(r_0 A_{n_\ell})\}
$$
is the area of the square divided by $\det P_{n_\ell}$. For all sufficiently large $\ell$ this is at most
$$
 4\exp\big(-2(r_1-r_0) A_{n_\ell}\big)\le4\exp\big(-2(r_1-r_0)\ell\big).
$$
The sum over $\ell$ is finite. The set of starting vectors in infinitely many such preimages has area zero. This use of accumulated step size also covers schedules with extremely slow divergence of $A_n$.

For $n_\ell\le n<n_{\ell+1}$ we have $0\le A_n-A_{n_\ell}<1$. Every update satisfies
$$
 \|(I+\alpha_t M_t)v\|_\infty
 \ge(1-\alpha_t K)\|v\|_\infty
 \ge\exp(-2\alpha_t K)\|v\|_\infty.
$$
Hence for almost every starting vector, eventually
$$
 \|P_n z\|_\infty\ge e^{-2K}\exp(r_0 A_{n_\ell})
 \ge \exp(r_0 A_n-2K-r_0)\ge \exp(qA_n).
$$
Intersect the full-measure sets for a sequence of positive $q$ increasing to $b$. The events are measurable, since each iterate depends measurably on a finite input prefix and continuously on $z$. Tonelli's theorem applied to the exceptional set interchanges the order of path and parameter almost-everywhere statements. There are only four initial physical states, so the bound can hold simultaneously for all of them. A uniform initial state independent of the path draws is a special case.

This proves the norm claim. A Euclidean version follows by the same argument with disks in place of squares and the bound $K_2=M\sqrt{\eta^2+X^2}\sqrt{1+4X^2}$ from Cauchy–Schwarz. It suffices there to take steps at most $\min\{1/(2K_2),c/(2K_2^2)\}$. Empty clock intervals may be skipped. The Lean result uses the maximum-coordinate bound $K$ and $a_*$.

## 7. What the divergence predicts

The target chain has zero rewards and a unique invariant law. Its reward rate and its differential value centered under that law are both zero. Under this distribution the feature has mean zero. For the realized parameters, the sum of squared reward-rate error and target mean squared value error is
$$
 \mathcal R(z)=j^2+\mathbb E_{S\sim d_\pi}\left[(x(S)\theta)^2\right]
   =j^2+L^2[1+r(2u+u^2)]\theta^2.
$$
In particular $\mathcal R(z)\ge\min\{1,L^2\}\|z\|_\infty^2$. Applying Section 6 with any exponent strictly below $b$ proves the rate $2b$ for this risk and completes Theorem 2. This is a prediction error evaluated under the target state distribution on a typical run. There is no averaging over training runs in its definition.

For a constant step $\alpha\in(0,a_*]$, the risk has lower log growth rate at least $\alpha c/2$ per update. If $\alpha_t=\alpha/(t+1)$ with the same initial bound, then $A_n\sim\alpha\log n$ and the risk eventually exceeds $n^q$ for every $0<q<\alpha c$. Both predictions concern asymptotic behavior. They do not give a finite time to visible divergence. In particular the admitted step bound can become small as the policies approach each other, and the chosen feature scale then grows.

## 8. Proof record

The [Lean file](lean/Solution.lean) treats the limiting mean problem and the sampled problem separately. In the sampled problem the formal proof obtains the time average by a bounded telescoping correction and a martingale argument. The truncation proof in Section 5 supplies another way to see why the original trace works. The [scope review](review/scope.md) maps the claims to checked statements, and the [prior-work review](review/literature.md) distinguishes earlier instability results. Human review and priority assessment remain pending.
