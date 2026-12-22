# When can the finite-block forgetting rate approach zero?

The singular set in [FRL-302](../../../questions/FRL-302/v1/) has an exact support-and-rank characterization. One mechanism involves the connected components of the states that have positive probability at the limiting belief. The other involves a state with vanishing probability whose possible joint outcomes are disjoint from those of the occupied states, but whose observation words remain available elsewhere. The second mechanism accounts for singular beliefs at which the forgetting rate itself is strictly positive or infinite.

We prove both mechanisms for every finite stochastic transition and emission matrix and every positive integer block length. The result includes zero entries in either matrix. The proof uses a uniform inequality for the square-root-weighted backward values of the states, followed by compactness in a space of dimension equal to the number of hidden states. A separate argument gives the value of the entire lower-semicontinuous envelope, including positive finite values.

## 1. Block channel and the singular set

Let $I$ be a nonempty finite hidden-state space and let $\mathcal O$ be a nonempty finite observation alphabet. Fix stochastic matrices $A$ and $H$, indexed by hidden states for the rows of each matrix. At time $t$, conditional on $X_t=i$, the next hidden state has law $A_{i,\cdot}$ and $Z_{t+1}$ has law $H_{i,\cdot}$. These two draws are conditionally independent. Fix an integer $\tau\ge1$.

Write $W=\mathcal O^\tau$ for the set of observation words and $Y=W\times I$ for the possible observations together with their terminal hidden states. The stochastic block channel is

$$
K_{i,(z,k)}=\Pr(X_\tau=k,Z_{1:\tau}=z\mid X_0=i).
$$

If $D_a$ denotes the diagonal matrix with entries $H_{i,a}$, the matrix of endpoint probabilities for a specified word $z$ is

$$
D_{z_1}A\,D_{z_2}A\cdots D_{z_\tau}A.
$$

The order follows the pre-transition emission convention. Equivalently, for each path $x_0=i,x_\tau=k$, multiply the factors $H_{x_t,z_{t+1}}A_{x_t,x_{t+1}}$ over $0\le t<\tau$, then sum these products over the intermediate hidden states. Row sums are one because the sum over the next observation and state at any step is one.

In what follows we allow any finite stochastic channel $K:I\to Y$ with a distinguished observation map $\omega:Y\to W$. For the HMM, $\omega(z,k)=z$. Put

$$
P_i(z)=\sum_{y:\omega(y)=z}K_{iy}.
$$

The outcome and word supports of state $i$ are

$$
Y_i=\{y:K_{iy}>0\},\qquad W_i=\{z:P_i(z)>0\}.
$$

For $E\subseteq I$, let $Y(E)=\bigcup_{i\in E}Y_i$ and $W(E)=\bigcup_{i\in E}W_i$.

Take a prior $p$ and write $q_y=\sum_i p_iK_{iy}$ and $q_z=\sum_{\omega(y)=z}q_y$. For a test $f:Y\to\mathbb R$, its conditional mean given the word is zero precisely when

$$
\sum_{\omega(y)=z}q_y f_y=0\qquad(z\in W).
$$

For $q_z>0$ this equation follows by multiplying the conditional mean by $q_z$. When $q_z=0$ all weights in that word are zero, and the equation holds for every test. Define the terminal second moment $E_p(f)$ and the initial backward second moment $G_p(f)$ by

$$
g_i=\sum_y K_{iy}f_y,\qquad
E_p(f)=\sum_y q_y f_y^2,\qquad
G_p(f)=\sum_i p_i g_i^2.
$$

These are $\mathbb E_p[f^2]$ and $\mathbb E_p[(\mathbb E_p[f\mid X_0])^2]$. The coefficient in the question is

$$
R(p)=\sup_{\substack{f\text{ centered}\\E_p(f)>0}}\frac{G_p(f)}{E_p(f)}.
$$

We set the supremum to zero if there are no eligible tests, so $\kappa(p)=-\log R(p)/\tau$ with $-\log 0=+\infty$. All logarithms are natural. Since $0\le R(p)\le1$, the singular set is

$$
\mathcal D_*=\{\rho:\overline R(\rho)=1\},\qquad
\overline R(\rho)=\limsup_{p\to\rho}R(p).
$$

Limits are in the relative topology of the entire probability simplex, including the incumbent prior. Indeed the extended function $r\mapsto-\log r/\tau$ is decreasing and continuous on $[0,1]$.

We use two objects built directly from $K$.

- For each row $i$, let $B_i=\{j:Y_j\cap Y_i=\varnothing\}$. These are precisely the rows whose entire joint outcome supports are disjoint from row $i$.
- For a prior $\rho$, let $S_0=\{i:\rho_i>0\}$. Join two vertices in $S_0$ when their joint outcome supports intersect. List the connected components as $C_1,\ldots,C_m$. Form the matrix with word rows and component columns given by

$$
M_\rho(z,c)=\sum_{i\in C_c}\rho_iP_i(z).
$$

Every column has positive total mass since its component contains an occupied state.

**Theorem 1 (singular-set characterization).** A prior $\rho$ belongs to $\mathcal D_*$ if and only if at least one of the following holds.

1. The matrix $M_\rho$ has rank strictly less than its number of columns $m$.
2. Some state $i$ satisfies both $S_0\subseteq B_i$ and $W_i\subseteq W(B_i)$.

The rank condition holds exactly when $R(\rho)=1$. The second condition describes a finite union of simplex faces

$$
\bigcup_{i:\,W_i\subseteq W(B_i)}\Delta(B_i),
$$

where $\Delta(B_i)$ consists of the priors supported within $B_i$ and $\Delta(\varnothing)=\varnothing$. Its witnesses always have $\rho_i=0$ since $K$ is stochastic and $Y_i$ is nonempty.

[Mehta's source paper](https://arxiv.org/pdf/2610.15085v1#page=28) introduced the rate in Definition 8.1, proved the variance identity in Proposition 3.2 and continuity on each fixed-support stratum in Lemma 8.4. Section 8.2 asks about exactly these cross-support limits. The [Lean file](lean/Solution.lean) proves the singular-set equivalence of Theorem 1 through the direct finite-channel characterization, a canonical component-kernel test, and the exact HMM path law. Section 5 below gives a further written theorem for the value of the envelope.

## 2. Uniform estimates for the backward values

The key variance identity is elementary in the finite channel. Expand the squares using $\sum_yK_{iy}=1$ and the definition of $g_i$ to obtain

$$
D_p(f):=E_p(f)-G_p(f)
=\sum_{i,y}p_iK_{iy}(f_y-g_i)^2. \tag{1}
$$

Every summand is nonnegative. In particular $0\le G_p(f)\le E_p(f)$, which justifies the bound on $R$ above.

Mehta uses the dissipation divided by the backward variance, minimizing this ratio over centered unit-backward-variance tests to define $\beta_\tau(p)$. On the centered test space the second moments are variances. For a test with $G_p(f)>0$, equation (1) gives

$$
\frac{G_p(f)}{E_p(f)}
=\frac1{1+D_p(f)/G_p(f)}.
$$

Thus $R(p)=(1+\beta_\tau(p))^{-1}$ whenever there is a test with positive backward variance, with $R(p)=0$ in the remaining case. This recovers the same rate $\kappa(p)=\tau^{-1}\log(1+\beta_\tau(p))$, including the source's infinite-rate convention. [Mehta, Definition 8.1](https://arxiv.org/pdf/2610.15085v1#page=25) and [Remark 4](https://arxiv.org/pdf/2610.15085v1#page=26)

If $\rho\in\mathcal D_*$, choose priors $p_n\to\rho$ with $R(p_n)\to1$. By the definition of a supremum, for all sufficiently large $n$ there are centered tests whose ratios differ from $R(p_n)$ by at most $1/n$. Scale each test by the inverse square root of its positive terminal second moment and discard finitely many initial values. The resulting normalized sequence satisfies

$$
E_{p_n}(f_n)=1,\qquad D_{p_n}(f_n)\to0. \tag{2}
$$

Conversely, a sequence with (2) and $p_n\to\rho$ gives $\overline R(\rho)=1$. Thus the problem is equivalent to finding the limits of priors that admit such sequences.

For one prior and test, write $h_i=\sqrt{p_i}$ and $a_i=h_i g_i$. The numbers $a_i$ are the prior-weighted backward values. When $E_p(f)=1$ they satisfy

$$
\sum_i a_i^2=1-D_p(f),\qquad |a_i|\le1.
$$

This bound is uniform even when the tests grow without bound on disappearing outcomes.

Choose $c_0>0$ no greater than the smallest positive entry of the fixed finite channel. Such a number exists because each row has at least one positive entry. Put $\varepsilon=\sqrt{D_p(f)/c_0}$. For every positive channel entry, a single term of (1) gives

$$
|h_i(f_y-g_i)|\le\varepsilon
\quad\text{if }K_{iy}>0. \tag{3}
$$

This inequality also covers $p_i=0$. If rows $i$ and $j$ share a joint outcome $y$, multiply their respective inequalities by $h_j$ and $h_i$ and subtract the two expressions involving $f_y$. The triangle inequality yields

$$
|h_j a_i-h_i a_j|
\le\varepsilon(h_i+h_j). \tag{4}
$$

Define the centered backward sum at the word $z$ to be

$$
r_z=\sum_j h_jP_j(z)a_j.
$$

Conditional centering implies $\sum_j p_j\sum_{\omega(y)=z}K_{jy}f_y=0$. Subtract this identity from $r_z$ and write the resulting expression as

$$
r_z=\sum_j h_j\sum_{\omega(y)=z}K_{jy}h_j(g_j-f_y).
$$

The terms with $K_{jy}=0$ vanish. Bound the remaining terms by (3) to obtain

$$
|r_z|\le\varepsilon\sum_j h_jP_j(z). \tag{5}
$$

Equations (4) and (5) control overlaps and word centering without division by the prior mass or the word probability.

**Lemma 2 (a word with no disjoint emitter).** Suppose $P_i(z)>0$ and every row $j$ with $P_j(z)>0$ shares a joint outcome with $i$. Then

$$
|a_i|\le\varepsilon
\left(2+\frac{\sum_j P_j(z)}{P_i(z)}\right). \tag{6}
$$

If $p_i=0$ the left side is zero. Otherwise the word mass $q_z=\sum_jp_jP_j(z)$ satisfies $q_z\ge p_iP_i(z)>0$. An exact identity gives

$$
q_z a_i-h_i r_z
=\sum_j h_jP_j(z)(h_j a_i-h_i a_j).
$$

Every nonzero word term corresponds to an overlapping row. Apply (4), then use (5) to bound the term involving $r_z$. This gives

$$
q_z |a_i|\le\varepsilon
\left(q_z+2h_i\sum_jh_jP_j(z)\right).
$$

Since $2h_ih_j\le h_i^2+h_j^2=p_i+p_j$, the right side is at most $\varepsilon(2q_z+p_i\sum_jP_j(z))$. Divide by $q_z$ and use $p_i/q_z\le1/P_i(z)$ to prove (6). Every constant in (6) depends only on the fixed channel and the selected row and word.

## 3. Necessity of the two conditions

Take a sequence from (2). The amplitudes $a^{(n)}$ lie in the compact cube $[-1,1]^I$ and their squared norms converge to one. Along a subsequence, let $v_i=\lim_n a_i^{(n)}$. Then $\sum_i v_i^2=1$ and $\varepsilon_n\to0$. At least one $v_i$ is nonzero. We consider the following two cases.

**A nonzero limiting amplitude at a vanishing state.** Suppose $v_i\ne0$ and $\rho_i=0$. If an occupied row $j$ overlaps $i$, equation (4) and continuity of the square root give

$$
\sqrt{\rho_j}v_i=\sqrt{\rho_i}v_j=0.
$$

Since $\rho_j>0$, this contradicts $v_i\ne0$. Hence $S_0\subseteq B_i$. For every word $z\in W_i$, if no row in $B_i$ emits $z$, the hypotheses of Lemma 2 hold. Then (6) forces $a_i^{(n)}\to0$, another contradiction. Consequently each such word lies in $W(B_i)$, which proves the second branch of Theorem 1.

**All nonzero limiting amplitudes are at occupied states.** Define $g_i^*=v_i/\sqrt{\rho_i}$ on $S_0$ and zero elsewhere. Some $g_i^*$ with $i\in S_0$ is nonzero. Let $i,j\in S_0$ be joined by an overlap edge. Taking limits in (4) gives $\sqrt{\rho_j}v_i=\sqrt{\rho_i}v_j$, hence $g_i^*=g_j^*$.

The equality propagates along graph paths. Let $u_c$ be the common backward value $g_i^*$ in component $C_c$ and note that $u\ne0$.

For each word, the right side of (5) tends to zero because $I$ is finite, $h_j^{(n)}$ is bounded by one and $\varepsilon_n\to0$. Pass to the limit on the left to obtain

$$
0=\sum_j \sqrt{\rho_j}P_j(z)v_j
=\sum_j \rho_jP_j(z)g_j^*.
$$

The terms with $\rho_j=0$ vanish. Group the remaining sum by components and obtain $M_\rho u=0$. Thus the component matrix has a nontrivial kernel and its column rank is less than $m$.

These cases include every sequence in (2). If both occupied and vanishing states have nonzero limiting amplitudes, the first case suffices. This proves necessity under arbitrary changes in the support and the relative rates of collapse of the prior coordinates.

## 4. Sufficiency and explicit witnesses

The graph used here is the classical Gács–Körner common-part construction for the joint law of the starting state and the word and endpoint pair. In the bipartite graph on their positive supports, two starting states connected through one outcome are adjacent in our graph. The connected components therefore give exactly the same labels on occupied rows. See [Salamatian, Cohen and Médard, Definition 2](https://arxiv.org/pdf/1604.03877v2#page=2). Ordinary maximal correlation one corresponds to decomposability, as recorded by [Ahlswede and Gács, p. 928](https://doi.org/10.1214/aop/1176995937). Here centering separately at each word imposes the extra equations $M_\rho u=0$.

**The rank condition.** Choose a nonzero component vector $u$ in the kernel of $M_\rho$. For every outcome supported by an occupied row, define $f_y=u_c$ where that row lies in component $C_c$. If two occupied rows support the same outcome they belong to the same component, so this definition is consistent. Assign zero at outcomes unsupported by occupied rows.

Under $\rho$, the test is centered because its weighted sum at each word is $(M_\rho u)_z=0$. Every occupied row is constant on its support and every such row has unit total mass. Its backward value equals its component value. Therefore

$$
E_\rho(f)=G_\rho(f)=\sum_c \rho(C_c)u_c^2>0.
$$

The ratio is exactly one. Using the constant sequence of priors $\rho$ gives $\rho\in\mathcal D_*$. Conversely, if $R(\rho)=1$ at a fixed prior, restrict the centered tests to supported outcomes. There the weight $q_y$ is strictly positive and the unit-energy centered set is compact when nonempty. The ratio attains one. Identity (1) forces the attaining test to be constant on each occupied row's outcome support, and therefore on each overlap component. Its nonzero component vector lies in the kernel of $M_\rho$ by centering. This proves the claimed fixed-prior equivalence.

**The support-enlargement condition.** Let $i$ satisfy $S_0\subseteq B_i$ and $W_i\subseteq W(B_i)$. For $t>0$ use the priors

$$
p_t(j)=
\frac{\rho_j+t\,\mathbf 1_{\{j\in B_i\}}+t^2\mathbf 1_{\{j=i\}}}
{C_t},
$$

$$
C_t=1+t|B_i|+t^2.
$$

Because every row has a nonempty outcome support, $i\notin B_i$. Thus $\rho_i=0$ and $\pi_t=p_t(i)=t^2/C_t$. The priors tend to $\rho$ and have no occupied states outside $B_i\cup\{i\}$. When some blocker rows lie outside $S_0$, their prior weights have order $t$, whereas the distinguished row $i$ has order $t^2$.

Let $U(y)=\mathbf 1_{\{y\in Y_i\}}$. Under $p_t$, $U(Y)=\mathbf 1_{\{X_0=i\}}$ almost surely. Indeed row $i$ produces its own supported outcomes and every other occupied row is disjoint from them. If $q_z(t)=\sum_jp_t(j)P_j(z)$, put

$$
m_t(z)=\begin{cases}
\pi_tP_i(z)/q_z(t),&q_z(t)>0,\\
0,&q_z(t)=0.
\end{cases}
$$

This is the conditional probability of state $i$ given the word. Consequently $f_t(y)=U(y)-m_t(\omega(y))$ is centered. Define $e_t=\sum_zP_i(z)m_t(z)$.

For every $z$ emitted by $i$, choose a blocker $j\in B_i$ with $P_j(z)>0$. This gives

$$
q_z(t)\ge \frac{tP_j(z)}{C_t},\qquad
m_t(z)\le t\frac{P_i(z)}{P_j(z)}.
$$

Thus $m_t(z)\to0$ on $W_i$, and $e_t\to0$ by finiteness. At every $t>0$, the blocker contributes strictly positive mass to $q_z(t)$ in addition to the mass from $i$, so $m_t(z)<1$ on $W_i$ and $0\le e_t<1$.

The terminal second moment of $f_t$ is computed from $U^2=U$ and conditional expectation. Since $\mathbb E[U\mid Z]=m_t(Z)$,

$$
\begin{aligned}
\mathbb E[m_t(Z)^2]
&=\mathbb E[U m_t(Z)]\\
&=\pi_t e_t .
\end{aligned}
$$

Here and below expectations use $p_t$. Expanding the square gives

$$
E_{p_t}(f_t)=\pi_t(1-e_t)>0.
$$

The backward value at state $i$ is $1-e_t$. Keeping its nonnegative term in the complete backward second moment shows

$$
G_{p_t}(f_t)\ge\pi_t(1-e_t)^2.
$$

It follows that $R(p_t)\ge1-e_t\to1$. Scaling $f_t$ by its positive terminal norm gives a sequence of centered unit-energy tests with defect tending to zero. Taking, for example, $t=1/(n+1)$ supplies a sequence of the form (2) and proves $\rho\in\mathcal D_*$. Together with Section 3 this completes Theorem 1.

At most three scales of prior mass suffice to produce a singular sequence. The original positive states have order one, the newly added blocker states have order $t$, and the designated vanishing state has order $t^2$. A single blocker may emit several of the required words, or different blockers may cover different words.

## 5. The quantitative envelope

The singular-set test decides whether the envelope equals one. We now give a finite variational expression for its value at every prior. Theorem 3 and its computational consequences are additional written mathematics. The Lean certificate covers the singular-set classification in Theorem 1, including its boundary cases and the canonical matrix test. The checked predicate for the matrix is existence of a nonzero vector in its kernel. By finite-dimensional rank-nullity this is equivalent to the rank defect in Theorem 1.

For disjoint subsets $E,S\subseteq I$ with $S\ne\varnothing$, take a probability vector $w$ supported exactly on $S$, with $w_i>0$ there. Define the available outcomes and their masses by

$$
Y'=Y(S)\setminus Y(E),\qquad q_y^w=\sum_{i\in S}w_iK_{iy}.
$$

Each $y\in Y'$ has strictly positive $q_y^w$. For a real vector $f$ on $Y'$ define

$$
\begin{aligned}
D_{E,S,w}(f)&=\sum_{y\in Y'}q_y^w f_y^2,\\
N_{E,S,w}(f)&=\sum_{i\in S}w_i
\left(\sum_{y\in Y'}K_{iy}f_y\right)^2 .
\end{aligned}
$$

Let $L(E,S,w)$ be the largest ratio $N_{E,S,w}(f)/D_{E,S,w}(f)$ over tests with positive denominator satisfying the equations

$$
\sum_{\substack{y\in Y'\\\omega(y)=z}}q_y^w f_y=0
\qquad(z\notin W(E)).
$$

Set $L=0$ if no test is eligible. For each fixed triple $(E,S,w)$ with eligible tests, the maximum exists by compactness after normalizing the denominator to one. The zero extension of $f$ to all of $Y$ and (1), applied with prior $w$ supported on $S$, show that $0\le L\le1$.

**Theorem 3 (value of the envelope).** Form a collection $\mathcal L_\rho$ of real numbers by including zero and $L(\varnothing,S_0,\rho)$, and also including $L(E,S,w)$ for every triple satisfying

$$
\begin{gathered}
S_0\subseteq E\subseteq I,\qquad
\varnothing\ne S\subseteq I\setminus E,\\
w_i>0\quad(i\in S),\qquad
\sum_{i\in S}w_i=1 .
\end{gathered}
$$

Then the desired upper and lower envelopes are

$$
\begin{aligned}
\overline R(\rho)&=\max\mathcal L_\rho,\\
\liminf_{p\to\rho}\kappa(p)&=
-\frac1\tau\log\big(\max\mathcal L_\rho\big).
\end{aligned} \tag{7}
$$

The combined maximum in (7) is attained, with the usual infinite-rate convention if its value is zero. There are finitely many choices of $E,S$, each involving an optimization over finitely many positive weights. An individual positive-weight domain need not be closed.

### The weighted matrix at one prior

For a prior $p$, define a matrix $T(p)$ with state rows and outcome columns by

$$
T(p)_{iy}=
\begin{cases}
\sqrt{p_i}K_{iy}/\sqrt{q_y},&q_y>0,\\
0,&q_y=0.
\end{cases}
$$

For each observation word $z$ define a column vector on outcomes,

$$
b_z(p)_y=
\begin{cases}
\sqrt{q_y/q_z},&\omega(y)=z,\ q_z>0,\\
0,&\text{otherwise}.
\end{cases}
$$

The nonzero $b_z(p)$ form an orthonormal family because distinct words have disjoint outcome sets. Let $B(p)$ be the matrix with these columns and let $\Pi(p)=\mathrm I-B(p)B(p)^\top$, the orthogonal projector onto their orthogonal complement. The identity matrix $\mathrm I$ acts on outcome coordinates.

The substitution $x_y=\sqrt{q_y}f_y$ transforms $E_p(f)$ into $\|x\|_2^2$ and the word-centering constraints into $B(p)^\top x=0$. It transforms $G_p(f)$ into $\|T(p)x\|_2^2$. At absent outcomes, $T(p)$ vanishes and $\Pi(p)$ preserves the subspace of vectors supported on those absent coordinates. Those coordinates can be discarded without affecting the numerator or increasing the denominator. It follows that

$$
R(p)=\|T(p)\Pi(p)\|_{\rm op}^2. \tag{8}
$$

This includes the convention for no eligible tests. In that case $\Pi(p)$ can have range only on absent outcomes, which $T(p)$ annihilates.

The weighted matrix normalization has classical antecedents in maximal correlation and strong data processing. [Anantharam, Gohari, Kamath and Nair, Section II.A](https://arxiv.org/pdf/1304.6133v1#page=3) give the singular-value characterization for the globally centered finite-alphabet problem. [Raginsky, Theorem 3.2](https://arxiv.org/pdf/1411.3575v4#page=14) relates the corresponding conditional expectation to the $\chi^2$ contraction coefficient. The projection in (8) enforces the centering for each observation word. [Mehta's Appendix J](https://arxiv.org/pdf/2610.15085v1#page=45) already treats fixed-prior projections and regularity within a fixed support.

### All limiting matrices

Take any sequence $p^{(n)}\to\rho$. After extraction the positive support is a fixed subset $Q\supseteq S_0$, and each of the finitely many ratios $p_i^{(n)}/p_j^{(n)}$ with $i,j\in Q$ has a limit in the extended interval $[0,\infty]$. Partition $Q$ into classes whose internal ratio limits are strictly positive and finite. This relation is an equivalence relation by multiplication of the ratios in the positive finite range.

The classes are totally ordered by their relative mass. A ratio between different classes tends to zero in one direction and infinity in the other. Transitivity follows by multiplying ratios tending to zero. Write the classes from largest to smallest as $S_0,S_1,\ldots,S_\ell$. The largest is exactly $S_0$ since its coordinates have positive limits and every other coordinate tends to zero. For the class $S_r$ set

$$
\begin{aligned}
\alpha_r^{(n)}&=\sum_{i\in S_r}p_i^{(n)},\\
w_i^{(r)}&=\lim_n p_i^{(n)}/\alpha_r^{(n)} .
\end{aligned}
$$

These limits exist, are strictly positive within each class, and sum to one there. This follows by dividing all the class coordinates by any fixed representative coordinate before normalization. The adjacent mass ratios $\alpha_r^{(n)}/\alpha_{r-1}^{(n)}$ tend to zero and the top-class weight is $\rho$.

Assign an outcome $y$ to the earliest class $S_r$ that supports it. Write $E_r=\bigcup_{j<r}S_j$ for the earlier classes and $Y'_r=Y(S_r)\setminus Y(E_r)$ for the outcomes first reached in class $r$. Outcomes never reached in $Q$ have identically zero matrix columns. For $y\in Y'_r$ the marginal satisfies

$$
\frac{q_y^{(n)}}{\alpha_r^{(n)}}\longrightarrow
q_y^r=\sum_{i\in S_r}w_i^{(r)}K_{iy}>0.
$$

Consider the column $T(p^{(n)})_{\cdot y}$. Every earlier row has $K_{iy}=0$ by the definition of $Y'_r$. Every later row has vanishing square-root mass relative to the column's marginal. The only nonzero limiting entries can therefore be in $S_r$, where their formula is

$$
\frac{\sqrt{w_i^{(r)}}K_{iy}}{\sqrt{q_y^r}}.
$$

The same reasoning applies to the word-level vectors. If $z$ has first appearance in class $r$, the marginal word mass has leading scale $\alpha_r^{(n)}$. The limiting column $b_z$ is supported on exactly those outcomes of word $z$ in $Y'_r$. Its nonzero entries are

$$
\sqrt{\frac{q_y^r}
{\sum_{\omega(y')=z,\,y'\in Y'_r}q_{y'}^r}}.
$$

No earlier outcome with that word is available, and all later ones have vanishing relative weight. If no class emits the word, its vector is identically zero.

We have proved entrywise convergence of both finite matrices in (8), hence convergence of their product in operator norm. The limiting product splits into blocks, one from the outcome coordinates $Y'_r$ to the row coordinates $S_r$. A word first reached in $r$ imposes its centering constraint on that block. Words reached earlier have their limiting vectors supported in earlier blocks, so they impose no constraints on the block at $r$. By the same square-root normalization as in (8), the squared norm of block $r$ is precisely $L(E_r,S_r,w^{(r)})$.

For a matrix with disjoint row and column blocks, the squared norm is the largest squared block norm. The absent columns contribute zero. Therefore along the extracted sequence

$$
R(p^{(n)})\longrightarrow
\max_r L(E_r,S_r,w^{(r)}). \tag{9}
$$

The top class gives $L(\varnothing,S_0,\rho)=R(\rho)$. Every other class has $E_r\supseteq S_0$, so all the terms of (9) lie in $\mathcal L_\rho$.

### Recovering every candidate and an actual maximum

Choose a sequence realizing the limit superior of $R$ at $\rho$. Such a sequence exists since $R$ is bounded and the simplex is metrizable. Extract the classes above. Equation (9) gives the envelope as one of the values in $\mathcal L_\rho$. In particular the envelope is at most its supremum.

For the reverse inequality, take a listed triple $(E,S,w)$ with $E\supseteq S_0$. If $E\setminus S_0$ is nonempty, choose a probability vector $v$ strictly positive there. For $t>0$ take

$$
p_t=\frac{\rho+t v+t^2w}{1+t+t^2}.
$$

If $E=S_0$, omit the intermediate term, using $p_t=(\rho+t^2w)/(1+t^2)$. The prior $\rho$ has the top mass scale, $E\setminus S_0$ the next scale when nonempty, and $S$ the final scale. Normalized final-class weights are precisely $w$. All remaining states have probability zero.

The limit formula (9) therefore includes $L(E,S,w)$ among its block values, so $\overline R(\rho)\ge L(E,S,w)$. The top-class candidate is attained along the constant prior sequence and zero is always a lower bound. This proves the equality with the supremum. The limsup-realizing hierarchy already produced one member of $\mathcal L_\rho$ equal to the envelope, which makes the supremum a maximum. Applying the extended logarithm gives (7).

### An exact algebraic procedure

For each fixed choice of $E,S$ and positive comparison level $r$, the condition of attaining a block ratio at least $r$ can be expressed by asking for real $w_i,f_y$ with

$$
\begin{gathered}
w_i>0,\qquad \sum_{i\in S}w_i=1,\\
\sum_{y\in Y'}q_y^wf_y^2=1 ,
\end{gathered}
$$

the same word-centering constraints, and

$$
\sum_{i\in S}w_i
\left(\sum_{y\in Y'}K_{iy}f_y\right)^2\ge r.
$$

Substituting $q_y^w=\sum_iw_iK_{iy}$ gives polynomial constraints of degree at most three in the weights and test values. Treat the top class by fixing its weights to $\rho$. If the matrices and prior are algebraic, real closed field quantifier elimination gives the semialgebraic set of admissible positive levels for each choice. A finite union and inclusion of zero recover the exact largest endpoint in (7), which is algebraic. The rate envelope then follows by the specified logarithm. This is an exact procedure with no asserted polynomial runtime. The singular-set test in Theorem 1 is much simpler than solving these weight optimizations.

## 6. Examples

The following examples all have block length one.

### Two distinguishable static states

Take $A$ to be the identity and the emissions to be

$$
H=\begin{pmatrix}3/4&1/4\\1/4&3/4\end{pmatrix}.
$$

The terminal state equals the initial state. The two rows have disjoint joint outcome supports and the same word support. At every interior prior the component matrix has two linearly independent columns, and no state is disjoint from the entire occupied support. Thus $R(p)<1$ there. Both vertices satisfy the second condition of Theorem 1.

At a vertex, conditional centering forces the mean of every eligible test to be zero. The initial state is deterministic, so $R=0$. Nevertheless, approaching either vertex gives $\overline R=1$.

One can see the limiting behavior directly. Let $p$ be the probability of the first state, $h_i(z)=H_{i,z}$, and

$$
q_z=p h_0(z)+(1-p)h_1(z).
$$

For $0<p<1$ the adjoint of the conditional expectation restricted to word-centered tests sends $g(X_0)$ to $g(X_0)-\mathbb E[g(X_0)\mid Z_1]$. Constants lie in its kernel and the space of globally centered functions of $X_0$ has dimension one. Taking the indicator $g(X_0)=\mathbf 1_{\{X_0=0\}}$ therefore yields the squared norm as

$$
\begin{aligned}
R(p)
&=\frac{\mathbb E[\operatorname{Var}(g(X_0)\mid Z_1)]}{p(1-p)}\\
&=\sum_z\frac{h_0(z)h_1(z)}{q_z}.
\end{aligned}
$$

The second identity uses the posterior probabilities of the two states, which are $p h_0(z)/q_z$ and $(1-p)h_1(z)/q_z$. Both vertex limits of this formula are one.

As a related example, replace the emissions by a single common observation symbol. All interior beliefs now satisfy the rank condition because the two component columns are scalars. The observation contains no information and static states retain their initial values. In this case the rate is zero throughout the interior.

### A vanishing intermediate population

Take three static states, with

$$
H=\begin{pmatrix}
1&0&0\\
0&1&0\\
0&1/2&1/2
\end{pmatrix}.
$$

Name the words $a,b,c$ and the states $0,1,2$. We examine the limit belief $\delta_0$. State 1 satisfies the second condition of Theorem 1. Its only possible word is $b$, which state 2 also emits, and its joint outcomes are disjoint from those of both other states.

For $t>0$, let $p_t$ be proportional to $(1,t^2,t)$. Use the test with values $f(b,1)=1$ and $f(b,2)=-2t$, and zero elsewhere. The word $b$ is centered because $p_t(1)=t p_t(2)$. The second moments give

$$
\frac{G_{p_t}(f)}{E_{p_t}(f)}
=\frac{1+t}{1+2t}\longrightarrow1.
$$

For any prior $p$ with $p_1,p_2>0$, centering forces zero on every supported outcome for words $a$ and $c$. At $b$ it leaves one free value, since $p_1 f(b,1)+(p_2/2)f(b,2)=0$. The preceding calculation therefore gives the exact supremum $(1+r)/(1+2r)$ with $r=p_1/p_2$. Approaching one requires $p_1/p_2$ to tend to zero. If either missing state stays absent, every word identifies the state and the ratio is zero.

The example requires care with the rates at which different coordinates vanish. Suppose there is only one later class in the limiting hierarchy of Section 5. The top class has $R=0$. A singleton later class, either $\{1\}$ or $\{2\}$, also has block coefficient less than one because its sole state emits a word absent from the top class. If the later class consists of both states, its new-word matrix on $b,c$, for positive class weights $w_1,w_2$, is

$$
\begin{pmatrix}
w_1&w_2/2\\
0&w_2/2
\end{pmatrix}.
$$

The two columns are independent. In the static-state setting every terminal state has its own disjoint joint outcomes, and equality of the block ratio to one requires a constant on each of the two states' outcome supports. Word centering then reduces to the kernel of this new-word matrix and forces both constants to be zero. The limiting ratio is consequently less than one for any single later class. The choice of scales $t,t^2$ uses two later classes and attains the envelope.

### A positive finite rate envelope

Use one observation symbol and a two-state transition matrix

$$
A=\begin{pmatrix}1/2&1/2\\0&1\end{pmatrix}.
$$

The word-centering requirement is ordinary mean-zero centering. For interior priors, with $p=\Pr(X_0=0)$, the centered terminal functions form a one-dimensional space. The squared norm of the conditional expectation is the squared correlation between the binary indicators of $X_0=0$ and $X_1=0$. Their success probabilities are $p$ and $p/2$, and the joint success probability is $p/2$. Hence

$$
R(p)=\frac{1-p}{2-p}\qquad(0<p<1).
$$

At $p=0$, the initial and terminal states are deterministic and $R=0$. Its envelope there is $\overline R(0)=1/2$, and the lower-semicontinuous rate envelope is $\log 2$. At $p=1$ the initial state is deterministic and the envelope is zero for $R$, giving an infinite rate envelope. The joint outcome supports intersect, so neither vertex is singular. This illustrates a boundary discontinuity for which Theorem 3 also gives the precise envelope.

### Fully observed static states

If both $A$ and $H$ are identity matrices, the word reveals the state, including the terminal state. Every centered test is zero almost surely. Each $R(p)$ is zero and $\mathcal D_*$ is empty. Here the rows are disjoint in their joint outcomes, but an individual row's words are unavailable in all the other rows. The word-coverage condition of Theorem 1 fails for each state.

## 7. Computing the singular set from an HMM

Theorem 1 uses only support comparisons and a matrix rank. If the block channel is supplied explicitly these tests use polynomially many arithmetic operations and exact comparisons in its row and column dimensions. This count treats exact arithmetic as unit cost. A block channel enumerated by words may be exponentially large in $\tau$. Several parts of the characterization can instead be evaluated using the one-step matrices.

### Joint outcome overlaps

Use the synchronized pair state space $I\times I$. Allow a move from $(i,j)$ to $(k,\ell)$ whenever $A_{ik}A_{j\ell}>0$ and there is a symbol $a$ for which $H_{i,a}H_{j,a}>0$. The rows of the block channel indexed by $i,j$ intersect precisely when a path of length $\tau$ from $(i,j)$ reaches a diagonal pair $(k,k)$. A path specifies one common word with a common terminal state. Conversely any shared joint outcome supplies two hidden paths with these properties. Boolean matrix powers therefore compute all sets $B_i$.

### Component rank

The word-probability vectors can be handled through a linear subspace of dimension at most $|I|$. Starting with the span $V_0$ of the all-ones column vector, calculate

$$
V_{r+1}=\operatorname{span}\{D_a A v:a\in\mathcal O,\ v\in V_r\}.
$$

This is the controllable-space recursion of [Mehta, Propositions 5.2 and 5.4](https://arxiv.org/pdf/2610.15085v1#page=18), expressed in emission-letter matrices. Indeed $\sum_a D_a A=A$ and the other generators there are differences $D_a A-D_0 A$ for a reference letter $0$. These identities recover the same span in both directions. Here we apply the recursion before weighting and aggregating occupied components.

By induction $V_\tau$ is the span of the vectors $(P_i(z))_{i\in I}$ over words of length $\tau$. Thus $\operatorname{rank} M_\rho$ is the dimension of the image of $V_\tau$ under the linear map

$$
v\longmapsto
\left(\sum_{i\in C_c}\rho_i v_i\right)_{c=1}^m.
$$

The recursion can use a basis at each step. The computation requires exact rank comparisons.

### Word coverage

We use the classical subset construction of [Rabin and Scott, Definition 11 and Theorem 11 (p. 121)](https://doi.org/10.1147/rd.32.0114) on two sets of starting states for the prescribed word length.

For $a\in\mathcal O$ and $U\subseteq I$, define the subset update

$$
J_a(U)=\{k:\exists i\in U,\ H_{i,a}A_{ik}>0\}.
$$

A word is possible from the starting set $U$ precisely when the successive subset updates leave a nonempty set after $\tau$ steps. For a candidate state $i$, start a pair of subsets at $(\{i\},B_i)$ and apply each symbol simultaneously to both subsets. The coverage test $W_i\subseteq W(B_i)$ fails if there is a length-$\tau$ sequence of updates ending with the first set nonempty and the second empty. This is an exact finite reachability test, although the number of subset pairs may grow exponentially with the number of hidden states.

### Positive emissions and detectability

Suppose $H_{i,a}>0$ for every state and observation symbol, and let $J_i=\{k:(A^\tau)_{ik}>0\}$. Every row supports every observation word. More precisely, $Y_i=W\times J_i$, since the same word can be emitted along any feasible hidden path. The second condition simplifies to asking whether some state has its length-$\tau$ endpoint support disjoint from those of all occupied states.

Under detectability and strictly positive emissions, Mehta's Lemma 8.4(4) supplies positivity of the fixed-belief rate for $\tau\ge\max\{\tau_1(A),\tau_2(A,H)\}$, with the times defined in the source. In that regime the first condition drops out, leaving the endpoint-support test. [Mehta, Lemma 8.4(4)](https://arxiv.org/pdf/2610.15085v1#page=26)

In particular, if $H$ and $A^\tau$ are both strictly positive, every entry of $K$ is positive. Every occupied graph has one component and every $B_i$ is empty. The singular set is empty. Compactness of the simplex then gives a strictly positive uniform lower bound for $\kappa$ in the extended sense. Indeed, a sequence of rates tending to zero would have a convergent subsequence whose limiting belief is singular.

## 8. Relation to filter stability

The singular set describes degeneracy of a local finite-block contraction coefficient at a limiting belief. It can be used alongside dynamical results about the beliefs visited by a hidden Markov filter. Under the equivalent-initial-priors hypothesis of Mehta's Theorem 8.6, on the event that the sum of the successive block rates is finite, the distance of the block-time beliefs to the singular set tends to zero. Theorem 1 supplies an explicit description of the set in that conclusion. [Mehta, Theorem 8.6](https://arxiv.org/pdf/2610.15085v1#page=27)

Related filter-stability results study merging of filters initialized under different distributions, using quantities and assumptions determined by the chosen model and notion of stability. Examples include the discrete-time total-variation results of Douc, Fort, Moulines and Priouret and the continuous-time conditional Poincaré approach of Kim, Joshi and Mehta. The present characterization concerns the particular finite-state, finite-observation coefficient defined above. Its proof also applies to finite stochastic channels with a specified observation partition. Applying the characterization to actual filter trajectories still requires the relevant dynamical hypotheses. [Douc et al., Theorem 1](https://arxiv.org/pdf/math/0703836v1#page=8), [Kim et al., Propositions 6–7](https://arxiv.org/pdf/2405.01127v2#page=6)

The finite-dimensional arguments use the finiteness of the supports and exact positivity tests. The quantitative envelope additionally depends on the values of the positive channel entries. For numerical data near a change in support or rank, deciding the exact singular-set conditions calls for adequate precision or a symbolic description of the entries. Extensions to continuous state or observation spaces, and asymptotic comparisons as the block length grows, require additional arguments.

The discrete-time formulation of the rate, the singular set, the motivating question and the fixed-support continuity result are due to Mehta. His Definition 8.1 adapts the earlier continuous-time definition of [Kim and Mehta](https://arxiv.org/pdf/2305.12850v3#page=7). The normalization in Section 5 draws on the classical conditional-expectation and projection methods discussed there. Further source comparisons and the scope of the computer-checked result are documented in the [literature review](review/literature.md) and [formal scope](review/scope.md).
