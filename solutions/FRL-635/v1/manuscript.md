# How many of the possible contexts will arrive?

## 1. Results

Consider a catalogue of $D$ contexts. The learner can put a weight on **every** one of them in a single regression query. Now expose only some of the contexts to the learner for play, in an order fixed before the first round. Does this small difference between the list of possibilities and the sequence that occurs have a cost?

For a simple family with two actions we obtain a regret scale of
$$
 \min\{T\Delta,\ \sqrt{D\log N}/\Delta\}.
 \tag{1}
$$
Here $N$ is the number of regressors and $\Delta$ is the known reward gap. In the range of parameters below, both bounds use the same oracle. Taking $D=T$ and choosing the gap gives order $T^{3/4}(\log N)^{1/4}$. On a known pool of just $T$ contexts this rules out the proposed rate times any fixed power of $\log T$ for the power-law choices of $G$ below. If additional powers of $\log N$ are allowed, the larger polynomial pool in Corollary 8 still rules out the general reduction. With deterministic rewards, linear regret is possible on a larger polynomial pool.

We first distinguish this conclusion from the unrestricted negative answer. [Foster and Rakhlin, pp. 7–8 and 15](https://arxiv.org/pdf/2002.04926v1#page=15) ask about replacing online regression by offline regression. For arbitrary context spaces the hidden order of [Attias, Hanneke and Ramaswami, Theorem 3.1 and Appendix D.1](https://arxiv.org/pdf/2506.00135v1#page=19) already gives the obstruction after a two-action encoding. Section 2 gives the reduction including weighted queries. It depends on how many distinct contexts a finite query can mention. That explanation by itself does not work on a public finite pool when only calls are counted.

### The experiment

Write $[D]=\{1,\ldots,D\}$. Let $\mathcal H\subseteq\{-1,1\}^D$ have $N$ elements. For $a\in\{-1,1\}$ and $0<\Delta\le1$ take
$$
 f_h(x,a)=\frac{1+\Delta\, a h(x)}2,\qquad h\in\mathcal H.
 \tag{2}
$$
One $h_*$ determines the conditional means throughout. Rewards lie in $[0,1]$. We assume the usual nonanticipating bandit protocol. Conditional on the past and the context, the draw of the learner's action uses fresh randomness independent of the current potential rewards. Equivalently for our proof the selected reward has the specified conditional mean given that action. Regret means the expected sum of mean gaps. A mistake costs $\Delta$. The upper bound permits adaptive contexts. Lower bounds have a fixed target, oblivious contexts, and independent Bernoulli reward draws or deterministic rewards.

A query returns a whole minimizing regressor for a finite weighted sum of squared errors at arbitrary context-action pairs. For (2) this is equivalent to maximizing a linear functional on $\mathcal H$. Indeed
$$
 (f_h(x,a)-r)^2=(1/2-r)^2+\Delta^2/4+\Delta(1/2-r)a h(x).
$$
Real coefficients of either sign are available with nonnegative weights and responses zero or one. The lower bound grants arbitrary real linear objectives, unlimited computation and fixed known lexicographic tie resolution. No other access to the class is allowed. Calls before play count. We use the worst-case call count. Unless a bit implementation is specified the query model is exact real arithmetic. All problem sizes, the gap and the distribution used in a lower bound may be known.

### Main bounds

**Theorem 1 (public finite pool).** For $N\ge2$ there is an algorithm using one weighted least-squares call per round whose expected regret on (2) is at most a universal constant times (1), for every finite pool and every $T$. Here and below the logarithm without a subscript is natural.

For the lower bound put $G=\log_2 N$. Let $D$ tend to infinity, let $Q\ge 1$ be a call budget, and set
$$
 u=\log D,\quad L=\log(QD^{12}),\qquad H_0=\sqrt{u\log u}.
$$
For any fixed $\epsilon>0$ and $0<\eta<1$ suppose
$$
 L\exp((1+\epsilon)H_0)\le G\le D^{1-\eta}.
 \tag{3}
$$
For all sufficiently large $D$ every randomized learner with at most $Q$ calls has an instance of (2), **exactly** $N$ functions on the known pool $[D]$, with regret at least a universal positive constant times (1). This holds for every $T\ge1$ and $0<\Delta\le1$. In comparing with a one-call-per-round algorithm take $Q\ge T$.

**Theorem 2 (selected coordinates).** Under (3) there is a distribution on a class of size $N$, a target in it, and an ordered sequence of
$$
 n=(1-o(1))\sqrt{DG}
 \tag{4}
$$
distinct coordinates such that a learner predicting the signs with at most $Q$ linear maximizations has expected mistakes at least $n/2-o(1)$. The learner sees each coordinate before predicting and receives the correct sign immediately afterwards. The error subtracted from $n/2$ tends to zero in absolute units. The same bound $k/2-o(1)$ holds on every prefix of length $k\le n$. The proof gives the distribution without consulting the learner.

One can also announce the entire list $1,\ldots,D$ before play and ask for the signs in this order. With an increasing version of the selected sequence, the same construction forces at least $n/2-o(1)$ mistakes on the full list. A learner may see all the intervening signs in this version. The full-list comparison is with [Wu, Theorems 1.1 and 8.1](https://arxiv.org/pdf/2611.28757v2#page=1), who proved the matching order for polynomial calls at fixed power exponents. We extend the range of sizes and call budgets and obtain a lower coefficient $1/2$ in units of $\sqrt{D\log_2 N}$. We do not assert optimality of this coefficient for the full list. The selected sequence itself has the trivial upper bound $n/2$.

**Consequences.** With $G=\lfloor D^\beta\rfloor$, $0<\beta<1$, condition (3) allows $\log Q$ as large as $G\exp(-(1+\epsilon)H_0)-12\log D$. In particular it holds for any fixed polynomial in $D$. The queried hypotheses can have any representation that reveals exactly their complete tables. The lower bound also applies in models that provide less information per call.

* For $D=T$ and $\Delta=(G/T)^{1/4}$, the regret in (1) exceeds the proposed $\sqrt{T\log N}$ rate by a power of $T$. The noisy instance uses repetitions. This statement concerns a known pool, with the order and the counts unknown.
* For $\Delta=1$, every horizon $T\le n$ for the sequence length constructed in (4) can incur $T/2-o(1)$ regret on distinct contexts. For example, take $D=\lceil T^{4/3}\rceil$, $G=\lceil 2\sqrt D\rceil$. Then $\sqrt{T\log N}=O(T^{5/6})$.
* At $D=T$ with the same power-law class sizes, a guarantee of the proposed order for all these noise levels needs $\log Q\ge G^{1-o(1)}$ in the sense of the exponent of $G$. Section 9 gives a counting upper comparison with $\log Q=O(G)$.

Theorem 1 concerns **(2)**. Section 11 extends the comparison to unequal gaps and midpoints, provided the unordered pair of means at a given context is the same in every rule. It gives two minimax rates for any such profile, one for a fully visible class and one for a class accessible only through fits. Section 12 proves that even with deterministic rewards, on sufficiently large finite public pools the required number of calls can grow linearly in the class size. The negative answer applies to general classes because they include these families. We do not claim a matching upper bound for arbitrary reward matrices.

## 2. Why a finite public pool matters

Here is the general-domain obstruction in the notation of this question. We use the hidden cells of [Attias, Hanneke and Ramaswami, Appendix D.1](https://arxiv.org/pdf/2506.00135v1#page=19). It suffices to consider $T\ge2$. Choose independent $z_1,\ldots,z_{T-1}$ uniform on $(0,1)$ and independent fair signs $b_1,\ldots,b_T$. In $[0,1]^{T-1}$ the cell of $x$ has index given by the first coordinate where $x$ differs from $z$, with index $T$ on full agreement. At time $t$ give $x_t$ with first $t-1$ coordinates equal to the corresponding $z_i$ and the rest zero. It has index $t$.

For $1\le i\le T$ and $d=\pm1$, let $h_{i,d}$ have the first $i-1$ cell signs $b_1,\ldots,b_{i-1}$ and value $d$ on everything else. These are functions on the whole space. The two constants appear first. At each later $i$ the choice $d=b_{i-1}$ repeats a previous function and the opposite choice adds one. Thus there are $T+1$ different functions, including the target $h_{T,b_T}$. Use (2) at gap one. Fix an oracle that prefers the earliest entry in this list among minimizers, in a fixed sign order at each $i$. The response is the function itself, with no metadata about the other entries. A finite description can use just the prefix that defines it.

At stage $t$, if all query points have indices at most $t$, each function with $i>t$ agrees on those points with $h_{t,b_t}$. Therefore every weighted objective has a minimizer among the entries through $t$, and the fixed rule always returns such an entry. The restricted list through $t$ uses only earlier signs and the already exposed coordinates of $z$. Simulate queries using this list. Conditional on the past, any finite set of query points in this simulation almost surely misses the next exact real coordinate, so every point has index at most $t$. Induction up to the first discrepancy couples the real run to the simulation. Preprocessing calls are covered by stage one. At stage $T$ there is no missing coordinate, and the list itself is independent of $b_T$. The argument assumes measurable strategies. Even the entire returned function discloses nothing about the next sign. Averaging gives $T/2$ expected regret and hence a fixed oblivious instance with at least this regret.

For a finite alphabet of size $M$ in place of the continuous choices of $z_i$, use nonzero letters and reserve zero for padding. The discrepancy probability is at most $S/M$ if the total number of individual query points is bounded by $S$. A single call on a known finite domain can exceed any useful such budget. We therefore develop a second argument that controls the number of calls alone.

## 3. A sharp estimate for hiding a linear query

The construction in §§3–5 follows the two-branch composition of [Changlong Wu, §§3–6](https://arxiv.org/pdf/2611.28757v2#page=5). The random sign embedding, the halfspace hitting set, simulated queries to the two branches, conditioning away collisions and padding for exact size are all due to Wu. Two issues matter here. First, we want to count mistakes on selected coordinates, including when the other labels are shown. Second, at large recursion depth a constant loss in the logarithmic cost of each embedding compounds. We prove a bound with leading coefficient one by using the one-coordinate means of a distribution conditioned on success. We give details since this change affects both the constants and the range of call budgets.

### A lower bound for the uniform mass of a halfspace

Write $U$ for the uniform law on $\{-1,1\}^m$. For $-1\le x\le1$ write
$$
 \phi(x)=\tfrac{1+x}{2}\log(1+x)+\tfrac{1-x}{2}\log(1-x)
$$
with $0\log 0=0$. This is the relative entropy to a fair sign of a sign of mean $x$. We use $x^2/2\le\phi(x)\le\log 2$ and convexity of $\sqrt{\phi(x)}$. For the latter use
$$
 \phi(x)=\sum_{k\ge1}\frac{x^{2k}}{2k(2k-1)} .
$$
It follows by integrating the series for $\phi'(x)=\operatorname{arctanh}(x)$ and taking limits. The square root is the Euclidean norm of nonnegative multiples of $|x|^k$, first for finite truncations and then in the limit. Apply coordinatewise convexity and the triangle inequality.

**Lemma 3.** Let $A=\{x:w\cdot x>t\}$. Suppose $a\in[-1,1]^m$ satisfies $w\cdot a>t$, and put $I=\sum_i\phi(a_i)$. For $m\ge2$,
$$
 -\log U(A)\le \big(\sqrt I+4\sqrt{\log(64m)}\big)^2 .
 \tag{5}
$$

**Proof.** Orient the means to agree with the signs of the weights, without changing their magnitudes. Increase any magnitude above $1-1/m$ to one in that direction. Denote the resulting product law by $P$ and its coordinate means by $c_i$. Its expected score is still strictly above $t$. Put $x=\log(64m)$ and $J=\sum_i\phi(c_i)$. Rounding each nearly fixed coordinate costs at most the binary entropy at $1/(2m)$, hence
$$
 J\le I+\tfrac12\log(2em)\le I+x .
$$
Write $S=w\cdot(X-c)$ under $P$, with variance $\sigma^2$. Each summand having nonzero variance has magnitude at most $2|w_i|$ and variance at least $w_i^2/m$. Its fourth moment is at most $4m$ times its squared variance. Independence and centering give $\mathbb E S^4\le(4m+3)\sigma^4$. If $\sigma>0$, interpolation gives $\mathbb E|S|\ge\sigma/\sqrt{4m+3}$. The positive part has half this expectation or more. Cauchy–Schwarz therefore gives $P(A)\ge1/(16m+12)\ge1/(28m)$. The same lower bound holds if $\sigma=0$.

Under $P$ the log density $\log(dP/dU)$ is a sum with mean $J$. Each centered summand is bounded above by $\log 2$ and has variance at most $2\phi(c_i)$. Indeed for $r=|c_i|<1$ its variance is $(1-r^2)\operatorname{arctanh}^2 r\le r^2$, by comparing the derivative of $\operatorname{arctanh} r$ with that of $r/\sqrt{1-r^2}$. A deterministic coordinate has zero variance. For $0<\lambda\le1$ the centered log moment generating function is thus at most $2J\lambda^2$, using $e^s\le1+s+s^2$ for $s\le1$. With $\lambda=\min\{1,\sqrt{x/(2J)}\}$, or one when $J=0$, the log density exceeds $J+3\sqrt{Jx}+2x$ with probability at most $e^{-x}$. Intersect the complementary event with $A$. Its $P$-mass is at least $1/(64m)$, so
$$
 -\log U(A)\le J+3\sqrt{Jx}+3x
 \le I+3\sqrt{Ix}+7x.
$$
This proves (5).

### What an embedded class can reveal

Fix $\mathcal F\subseteq\{-1,1\}^r$, $1\le r<m$, and write $g=\log|\mathcal F|$, $\rho=r/m$. Choose a uniform $r$-subset $S$ of $[m]$ and a uniform independent sign vector $X$ of length $m$. For every $f\in\mathcal F$ let $E(f)$ equal $X$ off $S$, and multiply $X$ on $S$ coordinatewise by $f$ in increasing order. The same $S,X$ serve all $f$.

**Lemma 4.** For any strict affine halfspace $A$ of the cube and $\ell\ge\log(64m)$,
$$
 \Pr\{\exists f\in\mathcal F:E(f)\in A\}\ge e^{-\ell}
 \quad\Longrightarrow\quad
 -\log U(A)\le(\sqrt{\rho g}+7\sqrt{\ell})^2 .
 \tag{6}
$$

**Proof.** Condition on the event on the left and select a successful $f$ by any fixed rule. Write $Y=E(f)$ for the selected vector. In this proof expectations and probabilities involving $S,X,Y$ use the conditioned law unless specified otherwise. Put
$$
 p_i=\Pr(i\in S),\qquad a_i=\mathbb E[Y_i\mid i\in S],\qquad
 b_i=\mathbb E[Y_i\mid i\notin S].
$$
Set any unused conditional mean to zero. We will use the three bounds in (7).
$$
 \sum_i(p_i-\rho)^2\le\ell,\qquad
 \sum_i p_i\phi(a_i)\le g+\ell,\qquad
 \sum_i(1-p_i)\phi(b_i)\le\ell .
 \tag{7}
$$

To see the first, the joint relative entropy of $(S,X)$ from its original law is at most $\ell$, by conditioning. The uniform $r$-subset law is the product of Bernoulli $(\rho)$ coordinates conditioned on their sum $r$, an event with probability at least $1/(m+1)$ since $r$ is a mode. Thus the relative entropy of $S$ from the product is at most $\ell+\log(m+1)$. This dominates the sum of marginal relative entropies by subadditivity of entropy. The binary lower bound $D_{\rm KL}(p\Vert \rho)\ge 2(p-\rho)^2$ follows by two differentiations. This proves the first inequality.

For the others, the chain rule gives $\sum_s\Pr(S=s)[m\log 2-\mathsf H(X\mid S=s)]\le\ell$, where the outer average uses the realized sets $s$. Given $S=s$ and $Y$, there are at most $|\mathcal F|$ possible $X$, since each sign change can be undone. Hence the corresponding average entropy deficit of $Y$ given $S$ is at most $\ell+g$. For each $s$ the deficit dominates the sum of the individual deficits. Retain the coordinates of $s$ and use convexity of $\phi$ to average their conditional means. This gives the middle inequality. Off $s$, $Y_i=X_i$, so the original deficit bound for $X$ gives the last one.

The vector $v=\mathbb E Y$ satisfies the strict inequality defining $A$. By convexity of $\sqrt\phi$,
$$
 \sqrt{\phi(v_i)}
 \le \sqrt{\rho p_i}\sqrt{\phi(a_i)}
 + |p_i-\rho|\sqrt{\log 2}
 + (1-p_i)\sqrt{\phi(b_i)} .
$$
Indeed $|p_i-\sqrt{\rho p_i}|\le|p_i-\rho|$. Taking the Euclidean norm and using (7) gives
$$
 \Big(\sum_i\phi(v_i)\Big)^{1/2}
 \le \sqrt{\rho(g+\ell)}+\sqrt{\ell\log 2}+\sqrt\ell
 \le\sqrt{\rho g}+3\sqrt\ell .
$$
Apply Lemma 3. The use of a halfspace is essential in this argument. The mean of a selected point retains its strict score inequality. No such step was used for the arbitrary-set inequality in [Wu, Lemma 3.1](https://arxiv.org/pdf/2611.28757v2#page=5).

### A comparison set

Use a known upper bound $\bar g\ge g$ and take
$$
 M=\left\lceil\exp\left((\sqrt{\rho\bar g}+8\sqrt\ell)^2\right)\right\rceil .
 \tag{8}
$$
When $M\le2^m$ there is a fixed set $C$ of $M$ points, independent of $S,X$ and of the actual right class, such that for every fixed $w$
$$
 \Pr\left\{\max_{f\in\mathcal F}w\cdot E(f)>\max_{c\in C}w\cdot c\right\}< e^{-\ell}.
 \tag{9}
$$
Indeed the number of intersections of strict affine halfspaces with the cube is at most $(2^m+1)^{m+1}$ by the VC dimension bound and Sauer's lemma, as in [Wu, Lemma 4.1](https://arxiv.org/pdf/2611.28757v2#page=7). Set $\tau=\exp(-(\sqrt{\rho\bar g}+7\sqrt\ell)^2)$. Sampling $M$ distinct points misses any one set of mass at least $\tau$ with probability at most $\exp(-M\tau)$. The union bound is below one since $M\tau\ge e^{15\ell}$. Fix a successful set. The strict halfspace above its maximum score is missed, and (6) proves (9).

For comparison, the sufficient logarithmic leading cost from [Wu, Lemma 4.2](https://arxiv.org/pdf/2611.28757v2#page=8) is $2g/(B+1)$ at $B=m/r$. Equation (8) replaces this by $g/B$ when $\bar g=g$, up to the square-root cross term and the additive confidence cost. We will use $B$ large and pay these costs at many levels.

## 4. Counting only the designated mistakes

A prediction problem now has a distribution over triples $(\mathcal G,u,I)$ consisting of a sign class, a target in it, and a set of designated coordinates. Its ambient width $s$ and designated count $|I|$ are fixed. All $s$ coordinates are presented in order. At each coordinate the learner is told whether it is designated before predicting. It sees the true sign afterwards even at coordinates that are not designated. Count only mistakes in $I$. The learner knows the distribution, but does not see future designations. It may query the entire class on arbitrary real objectives at any time. Require at most $Q$ calls on every transcript, which one can enforce by stopping further calls at the cap.

Let $(\mathcal F,v,J)$ be an independent problem of width $r$ on the right. Fix $m>r$ and the comparison set from (8) for an upper bound on $\log|\mathcal F|$. Write $\sigma:[r]\to S$ for the order-preserving bijection. Use the class and target
$$
 \mathcal K=(\mathcal G\times C)\ \cup\
   (\{u\}\times E(\mathcal F)),\qquad z=(u,E(v)).
 \tag{10}
$$
Designate the old left set and, on the right, the image $\sigma(J)$ shifted by $s$. The new width is $s+m$. Its designated count is the sum of the old counts.

**Lemma 5 (composition with designations).** Suppose every $Q$-call learner has expected counted mistakes at least $b_L,b_R$ in the two problems. For (10) the lower bound is
$$
 b_L+b_R-|I|Q e^{-\ell}.
 \tag{11}
$$

**Proof.** The simulations below adapt [Wu, Lemmas 5.1 and 5.2](https://arxiv.org/pdf/2611.28757v2#page=9). Refine each query independently of the class by an arbitrarily small lexicographic perturbation. For example the score with weights $2^{-i}$ on the finite sign cube is strictly increasing in lexicographic order when $+1$ is preferred. Multiply these weights by a positive number less than one quarter of the smallest nonzero difference of original scores on the whole cube. If no such difference exists, use one. The refined objective is injective on the cube and implements the specified choice. Its restriction to a fixed operand, or to the embedded signs with the other coordinates fixed, is still injective.

Through the last left prediction, simulate the learner with only the comparison branch $\mathcal G\times C$. This takes one left call per query and uses only the left feedback. Given the left draw and the learner's randomness, every query in this simulation is fixed independently of the right embedding. Condition also on the unembedded right draw. A first discrepancy with the true run requires some $(u,E(f))$ to beat every $(u,c)$ under the refined score. Equation (9), applied to its right part for each query on the simulated transcript, bounds the probability of any discrepancy by $Q e^{-\ell}$. The left cost on the bad event differs by at most $|I|$. In particular there is no union bound over adaptive decision trees.

For the right part, a right learner samples the entire left triple, $X$ and $S$ internally. It can simulate the original learner from the very beginning. For each refined query the best comparison score is available, and a single right query with weights multiplied by the appropriate signs of $X$ finds the best embedded score. It returns the better complete sign vector. Outside $S$ the right feedback is $X$ with no designation. At position $\sigma(i)$ it uses the next input designation, multiplies the prediction by $X_{\sigma(i)}$ to predict $v_i$, and uses the true $v_i$ to simulate feedback. It needs no future right designations or signs. This preserves mistakes on designated right coordinates exactly, including for a learner that used some of its calls during the left run. Thus the right contribution is at least $b_R$. Combine the bounds.

A learner restricted to just the selected stream can be run in this protocol by ignoring all other feedback and internal rounds. It receives the ambient coordinate index at each selected round. A full-list learner can be run by ignoring the designation bits instead. In both cases the same distribution gives the claimed lower bound on the relevant mistakes. These reductions explain the difference between revealing the entire ambient pool and revealing the selected list at the start.

## 5. A recursion that keeps the leading coefficient

We prove Theorem 2. It is convenient to count class sizes in bits in this section. We use $u,L,G,H_0$ from (3). For large $D$ put
$$
 J=\left\lceil\sqrt{u/\log u}\right\rceil,\qquad
 B=(D/G)^{1/(2J)},\qquad \zeta=1/\log u ,
$$
$$
 d=\lceil B L u^6\rceil,\qquad
 q=\left\lfloor B\left(\frac{(1-\zeta)G}{d}\right)^{1/J}\right\rfloor,
 \qquad R=q/B .
 \tag{12}
$$
Here $d,q$ are integers. The expansion $B$ need not be integral. The parameters obey
$$
 B\ge\exp(\eta u/(2J)),\qquad
 R\ge u^{1/2+\epsilon/2},\qquad J/R=o(\zeta).
 \tag{13}
$$
Indeed $\log B\le H_0/2$ and
$\log((1-\zeta)G/d)\ge(1/2+\epsilon)H_0-O(\log u)$ by (3). Divide by $J=(1+o(1))H_0/\log u$ and account for the floor by losing at most $1/B$ in $R$. In particular $q\ge2$ eventually.

### The three sizes

Begin with the full cube on $d$ coordinates, every coordinate designated and the target uniform. At level $j$, combine $q$ independent copies of level $j-1$ in a left-to-right chain, appending each new right copy by (10). Every append at this level uses the same comparison set and fresh independent randomness. The ambient width $s_j$, number of designations $t_j$, and **nominal** class size $N_j$ start at $d,d,2^d$. With $r=s_{j-1}$, $m_j=\lceil Br\rceil$, define
$$
 s_j=r+(q-1)m_j,\qquad t_j=q t_{j-1},\qquad
 N_j=N_{j-1}\sum_{i=0}^{q-1}M_j^i .
 \tag{14}
$$
Here $M_j$ is (8) with $m=m_j$, $\ell=L$ and $\bar g=\log N_{j-1}$. The last expression in (14) follows by multiplying the left size by $M_j$ and adding the right size at every append. It is an upper bound before conditioning. Put $g_j=\log_2 N_j$.

First, $s_j\ge dB^j$ and
$$
 s_J\le d(qB)^J\prod_{j=1}^J\left(1+\frac1{B s_{j-1}}\right)
 \le d(qB)^J\exp(J/(Bd)).
$$
This is at most $(1-\zeta)D\exp(o(\zeta))$ since $d R^J\le(1-\zeta)G$ and $B^{2J}=D/G$. Consequently there is room for at least one extra coordinate and $L\ge\log(64m_j)$ throughout. Further,
$$
 t_J=dq^J=(1-o(1))\sqrt{DG}.
$$
The floor in (12) causes a relative loss of at most $J/q$ up to an immaterial rounding factor, and $\zeta$ tends to zero.

For the class size, $g_{j-1}\ge d$ and
$$
 \log_2 M_j\le
 \left(\sqrt{g_{j-1}/B}+8\sqrt{L/\log 2}\right)^2+1
 \le (1+O(u^{-3}))\,g_{j-1}/B.
$$
In particular, the geometric sum in (14) gives
$$
 g_j\le g_{j-1}+(q-1)\log_2 M_j+1
 \le Rg_{j-1}(1+2/R+O(u^{-3})).
$$
Thus $g_J\le dR^J\exp(O(J/R+J/u^3))\le(1-\zeta)G\exp(o(\zeta))<G$.

To check that each comparison set exists, observe that $g_0=s_0$ and inductively $g_j\le s_j$. Indeed the growth factor for $g_j$ is at most $2q/B$, while that for $s_j$ is at least $(q-1)B$. Hence $\log_2 M_j\le 2r/B<m_j$ for large $D$. All estimates can first be made using the numerical recurrences, before sampling any class. The number of nonzero query coefficients does not enter (13) or (14).

### Errors and exact cardinality

There are $q^J-1\le D$ appends in the recursive tree, since the leaves contribute $d q^J$ designated positions. Applying (11) recursively to the independent base cubes gives expected mistakes at least
$$
 \frac{t_J}2-D^2 Q e^{-L}=\frac{t_J}2-D^{-10}.
$$
An overlap at an append requires a trace $E(f)$ in $C$. Each fixed $f$ gives a uniform vector conditional on the right input. Thus the local probability is at most $2^{g_{j-1}}M_j\,2^{-m_j}\le2^{-m_j/2}$ for large $D$. The union probability is at most $D 2^{-Bd/2}$, even counting overlaps deep in the construction. Conditional on no overlap the size is exactly $N_J$. Conditioning loses at most $D$ times the probability of an overlap in the lower bound, which is $o(1)$. To justify this for learners told the size, run the same learner with the nominal size as advice before conditioning, and truncate any abnormal transcript at $Q$ calls and the fixed number of rounds. Only the no-overlap event needs correct size advice.

Finally use the exact padding method of [Wu, §7.3](https://arxiv.org/pdf/2611.28757v2#page=15). Prefix the actual class with sign $-1$, pad to width $D$ with fixed signs, and add any fixed $N-N_J$ distinct public vectors with first sign $+1$. There is space since $G\le D^{1-\eta}$. Use no designations on the padding. The new target is the padded old target. A refined objective can be simulated with one original call by comparing its result with the public optimum. Extra signs and flags can be furnished at the proper times. This last step preserves the mistake bound.

The selected list in ambient order has length $n=t_J$. Ignore the other rounds to obtain the asserted game on a stream of distinct contexts. If an algorithm could save more than the absolute error term on any selected prefix, append fair independent predictions for the rest to contradict the full bound. Conversely, showing all the coordinates in order, even without flags, cannot decrease the lower bound on the number of designated mistakes. This proves Theorem 2.

## 6. Noisy rewards on an oblivious sequence

We now prove the lower bound of Theorem 1. For $\Delta=1$ a single play reveals the sign. Each weighted regression call is simulated by one sign oracle call, so Theorem 2 already gives $\min\{T,n\}/2-o(1)$ regret with padding if necessary. Smaller gaps can be more expensive.

Fix $0<\Delta\le1$ and
$$
 b=\max\{1,\lfloor1/(64\Delta^2)\rfloor\}.
$$
Repeat each of the $n$ selected coordinates $b$ times. Take the first $T$ rounds of the resulting list if it is long enough. Otherwise append arbitrary fixed contexts. The whole schedule was determined in the initial draw. Use fresh independent Bernoulli rewards with means (2). Grant the learner the block lengths and the distribution of this construction.

We need a per-round consequence of Theorem 2. Any $Q$-call strategy for predicting just sign $i$ from the earlier true signs and the contexts through $i$ has error at least $1/2-o(1)$ under the same distribution. Indeed, predict by independent coins on the other rounds and discard those guesses. This uses the **absolute** error term of Theorem 2. That term is uniform over $i$ and over strategies.

For each $i\le n$ and each position $j\le b$ that is played within the horizon, define a separate experiment. Given the sign game, simulate the bandit learner through the $j$-th action of block $i$. Supply genuine rewards on the earlier blocks using their true signs. On the first $j-1$ plays of the current block supply independent fair coins. Use the $j$-th action as the prediction of sign $i$ and stop. This is a legal sign predictor with at most $Q$ calls. It uses no future context or sign, and needs only one simulated transcript. We use different experiments to bound the individual marginal errors of the same genuine learner. Trying to make all predictions by repeatedly replaying blocks could exceed the query budget.

For fixed class, target and schedule, compare this transcript with that of the genuine learner through the indicated action. The past block distribution is identical. Each changed observation has conditional relative entropy from a fair coin at most $\Delta^2$, by $\log x\le x-1$ applied to the density. The actions and oracle calls use the same conditional rules. The chain rule and Pinsker's inequality bound the difference in mistake probability by
$$
 \sqrt{(j-1)\Delta^2/2}\le 1/\sqrt{128}.
$$
The bound is zero for $b=1$. Thus under the distribution on instances the genuine learner errs with probability at least $1/3$ at each such position, for all large $D$. This also handles an incomplete final block or a horizon shorter than one block. Consequently
$$
 \mathbb E R_T\ \ge\ \tfrac13\Delta\min\{T,nb\}
 \ \ge\ \tfrac1{384}\min\{T\Delta,n/\Delta\},
$$
where $b\ge1/(128\Delta^2)$. The expectation includes the random instance. Choose a fixed instance attaining at least this average and apply (4). The labels on the selected coordinates need not be mutually independent conditional on the class.

## 7. One regression call per round

We prove the matching upper bound using the context perturbations of [Syrgkanis, Krishnamurthy and Schapire, §3](https://proceedings.mlr.press/v48/syrgkanis16.pdf#page=4). We give an integer implementation of the perturbations. A key point in the analysis is that a one-coordinate change affects the probability of choosing the **wrong sign** by a multiplicative factor. This lets the conditional mean gap pay for the stability error, even when the reward noise has constant variance.

Choose a dyadic $p$ with $\Delta/8<p\le\Delta/4$ and set $a_0=1-p$. Let $Z\in\mathbb Z^D$ have independent coordinates with mass proportional to $a_0^{|z|}$, each the difference of two independent geometric failure counts with success probability $p$. For a score vector $s$ let $h_s$ be the first maximizer of $s\cdot h$ in a fixed lexicographic convention.

Begin with $s_0=0$. At time $t$ draw a fresh $Z_t$, play
$$
 A_t=h_{s_{t-1}+Z_t}(x_t),
$$
and observe reward $r_t$. Draw $B_t\in\{0,1\}$ with conditional mean $r_t$ and put
$$
 Y_t=A_t(2B_t-1),\qquad s_t=s_{t-1}+Y_t e_{x_t}.
$$
Given the past, the context and the chosen action, $Y_t$ has mean $\Delta h_*(x_t)$. Only the selected reward was used. Ties on integer scores require no assumption on the regression oracle. Multiply by $2^{D+1}$ and add the lexicographic integer weights $2^{D-i}$, with the prescribed sign convention. The original maximizing set is preserved in the sense that the new unique winner belongs to it. Equation (2) implements this objective by one query of at most $D$ terms.

For the proof define
$$
 \Psi(s)=\mathbb E_Z\max_{h\in\mathcal H}(s+Z)\cdot h,\qquad
 m_x(s)=\mathbb E_Z h_{s+Z}(x),\qquad
 q_x(s)=\Pr_Z\{h_{s+Z}(x)\ne h_*(x)\}.
$$
The algorithm never needs these expectations. For $y=\pm1$, using the maximizing vector at the new score on both sides gives
$$
 \Psi(s+y e_x)-\Psi(s)\le y\,m_x(s+y e_x).
$$
The law of $Z+y e_x$ has likelihood ratio between $a_0$ and $1/a_0$ relative to the law of $Z$. Integrate over the set where the chosen sign is wrong. Since $m_x=h_*(x)(1-2q_x)$,
$$
 |m_x(s+y e_x)-m_x(s)|
 \le 2\frac{p}{1-p}\,q_x(s)\le\Delta q_x(s).
 \tag{15}
$$
In particular this holds for either realized update regardless of the action used to generate it.

Sum the potential increments and use $\Psi(s_T)\ge s_T\cdot h_*$, by centering the noise. We obtain pathwise
$$
 \sum_t Y_t(h_*(x_t)-m_{x_t}(s_{t-1}))
 \le \Psi(0)+\Delta\sum_t q_{x_t}(s_{t-1}).
$$
The expected left side equals twice the expected regret. The expected last term is the expected regret itself, since fresh perturbations are drawn after observing the context. Thus regret is at most $\Psi(0)$.

For completeness, for $0\le\lambda\le p/4$,
$$
 \log \mathbb E e^{\lambda Z_i}
 =-\log(1-2a_0(\cosh\lambda-1)/p^2)
 \le4\lambda^2/p^2.
$$
Sum the two geometric series for the identity and use $\cosh\lambda-1\le\lambda^2$ for $|\lambda|\le1$ for the inequality. Each fixed sign vector has the same moment bound with the exponent multiplied by $D$. Exponentiating the maximum, bounding by the sum of exponentials and applying Jensen gives
$$
 \Psi(0)\le\frac{\log N}{\lambda}+\frac{4D\lambda}{p^2}
 \le \frac5p\sqrt{D\log N}
$$
at $\lambda=(p/4)\sqrt{\log N/D}$, which is admissible since $N\le2^D$. Together with the direct bound $T\Delta$ this proves (1).

### Finite random bits

If $\Delta\le T^{-1/2}$, an arbitrary action already suffices up to a universal factor. Otherwise take $p$ a power of two in the interval above. For $T\ge2$ cap the number of trials for every geometric at $\lceil p^{-1}\log(2DT^3)\rceil$. By a union bound the ideal process ever reaches a failed truncation with probability at most $T^{-2}$. Couple the histories up to that time. Rounding the Bernoulli probability $r_t$ down to $\lceil3\log_2 T\rceil$ fractional bits adds at most $T^{-2}$ to the discrepancy probability. These two approximations cost at most $2\Delta/T$ in expected regret. Given rewards to this precision, the algorithm uses polynomially many bits, arithmetic operations and random bits in $D,T$ in addition to the oracle calls. The ideal one-call statement itself has no computational restriction beyond the number of calls.

## 8. The leading cost of comparison

The factor $\rho$ in front of $g$ in (8) is necessary for this type of comparison. This observation concerns the cost of a single embedding, with no assertion about optimal constants of arbitrary online algorithms.

**Proposition 6.** Suppose $r<m$, $\rho=r/m$, $g=\log N'$, $g=o(r)$ and $\log m=o(\rho g)$, with $m\to\infty$. Fix $0<\delta<1$. There are classes $\mathcal F$ of size $N'$ on $r$ coordinates for which every fixed comparison set $C$ with $1\le |C|\le\exp((1-\delta)\rho g)$ has some sign objective $w$ such that
$$
 \Pr_{S,X}\{\max_{f\in\mathcal F}w\cdot E(f)>\max_{c\in C}w\cdot c\}
 =1-o(1).
 \tag{16}
$$

**Proof.** Choose $\alpha>0$ small enough that $(1-2\alpha)^2>1-\delta$ and $2\alpha<1$. Put $t=\sqrt{2rg}$. For a uniform sign vector $U_r$ on $r$ coordinates,
$$
 \Pr\{\textstyle\sum_i (U_r)_i>(1-\alpha)t\}
 \ \ge\ \exp(-((1-\alpha/2)^2+o(1))g).
$$
Indeed apply Lemma 3 with all means $(1-\alpha/2)t/r$ and all weights one. The means tend to zero, so the series for $\phi$ gives the indicated leading term, and $\log r=o(g)$.

Choose $N'$ independent uniform vectors in dimension $r$. Even after a common independent random sign change they remain independent uniform vectors. Thus the largest sum on the $r$ active positions exceeds $(1-\alpha)t$ with probability $1-o(1)$. The chance of any repeated vector is at most $e^{2g}2^{-r}=o(1)$. By averaging there is a fixed class of exactly $N'$ vectors with this success probability over the common sign change alone. On the other $m-r$ coordinates the random signs have variance sum at most $m$, so their sum is greater than $-\alpha t$ with probability $1-o(1)$ since $t^2/m=2\rho g\to\infty$. Therefore the full maximum exceeds $(1-2\alpha)t$ with probability $1-o(1)$. This is true for every fixed sign objective by the symmetry of $X$.

Now choose a uniform random sign objective $W$. For any fixed $C$ as above, a union bound and the Rademacher tail inequality give
$$
 \Pr_W\{\max_{c\in C}W\cdot c\ge(1-2\alpha)t\}
 \le\exp\big((1-\delta-(1-2\alpha)^2)\rho g\big)=o(1).
$$
Fix an objective below this threshold. This proves (16), allowing $C$ to depend on the unembedded class. Together with (8) for $\log m\lesssim\ell=o(\rho g)$ and $\ell\ge\log(64m)$ it identifies the first-order comparison cost.

## 9. Query counts, small classes and large pools

### What enumeration costs

For sign vectors on $D$ coordinates there is a simple upper benchmark. At a node of the binary prefix tree, maximize the number of agreements with the proposed prefix. The prefix exists if and only if the maximum equals its length. Recurse on both children of each successful proper prefix. There are at most $DN$ successful proper prefixes, so at most $2DN$ queries suffice, as in [Wu, Remark 10.2](https://arxiv.org/pdf/2611.28757v2#page=18), building on [Attias et al., Lemma 4.1](https://arxiv.org/pdf/2506.00135v1#page=8). Section 11 removes the dimension factor by splitting only on observed disagreements. In the noiseless case majority elimination then makes at most $\log_2 N$ mistakes. In the noisy case use exponential weights on the enumerated sign vectors with gains $Y_t h(x_t)$, and play the sign of a drawn vector. For step size $\lambda>0$ the log-sum-exp inequalities give expected cumulative gain deficit against $h_*$ at most
$$
 \log N/\lambda+\lambda T/2 .
$$
Indeed each gain lies in $[-1,1]$, giving the one-step upper bound by Hoeffding's lemma, and the comparator contributes one term in the final sum. The deficit of the mixture has expectation twice the expected regret by the same conditional identity as in §7. This gives $O(\sqrt{T\log N})$ at $\lambda=\sqrt{2\log N/T}$.

For $D=T$ and $G=\lfloor T^\beta\rfloor$, an algorithm attaining the proposed rate up to fixed powers of $\log T$ must therefore have $\log Q$ between $G\exp(-(1+\epsilon)H_0)-12\log D$ and $O(G)$ in the following sense. Every budget at or below the first bound on its logarithm is insufficient for large $D$, and a budget with logarithm of the second order suffices on (2). This leaves a factor on the logarithmic scale. [Wu, Remark 7.1](https://arxiv.org/pdf/2611.28757v2#page=15) already reaches budgets $2^{D^{\beta-\gamma}}$ for each fixed small $\gamma>0$ in the full-list game. Condition (3) allows the exponent loss to decrease with $D$ while retaining a uniform leading mistake coefficient.

### A different regime

If context names can be longer, a small random comparison set will suffice. The following construction keeps the class polynomial in the call budget and horizon. The pool itself is much larger and remains public.

**Theorem 7.** For $T\ge2$, $Q\ge1$ integers and $0<\gamma<1/4$, there is a finite known pool, with
$$
 \log D=O(T\log(TQ/\gamma)),
$$
on which a fixed class size $N=O(TQ/\gamma)$ and deterministic two-action means as in (2) at $\Delta=1$ force expected regret at least $(1/2-\gamma)T$ for any $Q$-call learner in the worst case. Queries may list the entire pool. There is a common distribution giving the bound against all such learners.

**Proof.** Use the designated game of §4, starting with one fair bit. Add one new independent fair bit at the **left** of the existing right problem each time. The left class is the two signs. Let
$$
 M=\lceil4Q/\gamma\rceil,\qquad N_0=2+2M(T-1),\qquad
 B=\left\lceil 64N_0 Q^2/\gamma^2\right\rceil .
$$
For current right width $r$ embed it into $m=Br$ positions. Use (10) with $C$ now a **private draw of the instance**, consisting of $M$ independent uniform sign vectors, with repetitions allowed. The oracle still reveals complete winners. The size increases by at most $2M$ at each step. The new width is $1+Br$. Thus $N\le N_0$ and the asserted pool bound holds. We next bound the chance that an adaptive query before the left prediction detects the embedded branch.

For this purpose fix the right class $\mathcal F$ and any $f_0\in\mathcal F$. Replace all $f$ in the embedding by their coordinatewise products $f f_0$. This preserves the conditional distribution of the embedding by symmetry of $X$, while ensuring that $X$ itself occurs. A right simulator need not know $f_0$, since it can use the original distribution as in §4. For one fixed objective let $Y$ be the best embedded vector. For any event $A$ on the cube,
$$
 |\Pr(Y\in A)-U(A)|\le \tfrac12\sqrt{N_0/B}.
 \tag{17}
$$
Here is a short version of the random restriction calculation of [Wu, Lemma 3.1](https://arxiv.org/pdf/2611.28757v2#page=5). Conditional on $S$, the maximizing choice only depends on $X_S$, with ties resolved by the refined score. Thus $Y$ is uniform off $S$ independently of $Y_S$, whose density relative to uniform is at most $N_0$ by counting preimages. Put $a=U(A)$ and $F_S=\mathbb E_U[{\bf1}_A\mid X_S]$. Cauchy–Schwarz first at fixed $S$ and then over $S$ gives an absolute difference at most
$$
 \sqrt{(N_0-1)\mathbb E_S\operatorname{Var}_U F_S}.
$$
In the orthonormal basis of products of signs the conditional expectation keeps precisely the subsets contained in $S$. Each nonempty subset is retained with probability at most $1/B$, so the average variance is at most $a(1-a)/B$. This proves (17).

Run the learner with only the comparison branch until its first prediction in this problem. Conditional on $C$ and the tape, the resulting at most $Q$ right objectives are independent of the embedding. For any one, let $A_i$ be the strict halfspace beating $C$ and $Y_i$ the maximizing embedded vector. Since $X$ occurs in the embedded class,
$$
 \Pr(Y_i\in A_i,\ X\notin A_i\mid C,\text{tape})
 \le \tfrac12\sqrt{N_0/B}.
$$
Indeed the event that $X$ beats the threshold is contained in the event that $Y_i$ does. The probability of any discrepancy is at most $Q\sqrt{N_0/B}/2$ plus the probability that the **single** vector $X$ beats at least one of the adaptive thresholds.

The latter probability is at most $Q/(M+1)$. To see this, draw $M+1$ exchangeable rows and leave out a uniformly random index as $X$. Run the same comparison-only decision rule also on all $M+1$ rows, with unchanged size advice and a cap of $Q$ calls. Through the first query on which the omitted row would strictly win, the two runs have asked the same questions. If it strictly wins, its index must therefore appear among the at most $Q$ unique winning row indices of the run on all rows. Repetitions cannot create a strict win. Conditional on the rows and the tape, the omitted index is uniform and the run on all rows is fixed. The chance of a discrepancy is consequently at most
$$
 Q/(M+1)+Q\sqrt{N_0/B}/2\le5\gamma/16 .
$$

The first prediction under the comparison-only rule is independent of the new fair bit. The old right problem is still simulated exactly with at most one call per query. Applying the two arguments recursively gives expected designated mistakes at least $T/2-5\gamma(T-1)/16$. At an append the probability of a duplicate comparison row or an overlap with an embedded trace is at most $(M^2+M N_0)2^{-B}$. Over all appends this sums to at most $\gamma/4$. For example $N_0\ge T$, $M\le N_0$ and $B\ge64N_0/\gamma^2$ give the claim even using $2^B\ge B^4$ for $B\ge16$. Condition on no collisions with nominal size advice as in §5. The loss is at most $\gamma T/4$ and the class now has exactly $N_0$ vectors. Use only the designated stream and the deterministic encoding. This proves Theorem 7.

The use of a large pool is explicit. For polynomial $Q$ and fixed $\gamma$ the context indices have polynomial bit length, but listing the entire pool need not be computationally feasible. The lower bound counts a dense query as a single call. This construction addresses call count even when the learner is not required to write a short query.

## 10. Polynomial pools with smaller classes

There is a useful intermediate choice between (3) and Theorem 7. The class can have polylogarithmic log size on a pool only slightly larger than quadratic. This application needs only a constant factor in the exponent of (8), so the original hiding estimate of Wu would also suffice.

**Corollary 8.** Fix $\kappa>0$, $a>1/\kappa$ and a polynomial call budget $Q\ge1$ in $T$. For all sufficiently large $T$ there is a distribution on noiseless instances on a known pool of size $\lceil T^{2+\kappa}\rceil$ with
$$
 \log N=O_{a,\kappa,Q}((\log T)^{a+2}/\log\log T)
$$
and expected regret at least $T/2-o(1)$ for any $Q$-call learner. The contexts of play are distinct.

**Proof.** Use (14) with $d=\lceil\log T\rceil$, $q=\lceil(\log T)^a\rceil$,
$J=\lceil\log(T/d)/\log q\rceil$ and $B=qJ$. Use confidence parameter $\ell=\log(QT^{12+4\kappa})$ at each append. Then $T\le t_J<qT$, and the widths are integers with
$$
 s_J\le d(q^2J)^J=T^{2+1/a+o(1)}
$$
as an upper estimate, since $J\log J=(1/a+o(1))\log T$. This leaves room to pad by fixed coordinates and ensures $\ell\ge\log(64m_j)$ throughout.

The elementary bound $(\sqrt{x}+8\sqrt y)^2\le2x+128y$ gives
$$
 g_j\le(1+2/J)g_{j-1}+O(q\ell).
$$
It follows that $g_J=O(d+Jq\ell)$ as claimed. For feasibility, $s_{j-1}\ge d$, $\ell=O(d)$ and $B/q=J\to\infty$. Starting from $g_0=d$, the displayed recurrence gives $g_j\le s_j$ inductively for large $T$, since $s_j\ge(q-1)B s_{j-1}$. Thus $\log_2 M_j\le2s_{j-1}/B+O(\ell)=o(m_j)$ uniformly. As in §5, the collision loss is at most $s_J^2\,2^{-Bd/2}=o(1)$ and the composition loss is at most $s_J^2 Qe^{-\ell}=o(1)$. Condition on no collisions, use nominal size advice, and restrict to the first $T$ designated positions by appending random guesses in the proof. The deterministic encoding finishes the argument.

## 11. Different gaps, rare rewards and the price of oracle access

The two rewards need not add to one. There is a comparison for every fixed profile of unordered mean pairs. It distinguishes the cost of the feedback from the additional cost of accessing the class through fits. In both cases the learner can use the reward of **either** action.

At coordinate $i$ suppose the means are
$$
 f_h(i,a)=b_i+\tfrac12 d_i a h(i),\qquad
 0<d_i\le 2v_i,\qquad v_i=\min(b_i,1-b_i).
 \tag{18}
$$
The same pair of numbers occurs for every $h$, possibly in opposite order. The profile is the list $(b_i,d_i)_{i\le D}$. It can be public. If it is unknown, one returned table reveals it. Define a weight
$$
 w_i=v_i/d_i\ge1/2.
$$
For example if the two means are $0$ and $d_i$, the weight is only $1/2$, even for very small $d_i$. Near the middle of the reward interval the weight can instead be of order $1/d_i$.

Put $G=\log_2 N$, $2\le N\le 2^D$. For $r=1,2$ define
$$
 W_r(A)=\max\left\{\sum_{i\in A}w_i z_i:
       0\le z_i\le1,\quad \sum_{i\in A} z_i^r\le G\right\},
 \qquad
 M_r=\max_{s\in\{d_1,\ldots,d_D\}}
       \min\{Ts,W_r(\{i:d_i\ge s\})\}.
 \tag{19}
$$
These numbers use the possible contexts, without knowing which ones will occur. Each maximization in $M_r$ has at most $D$ candidates. In $W_1$, fill the largest weights first. In $W_2$, if $|A|\le G$ use all ones. Otherwise use $z_i=\min(1,cw_i)$ where $c>0$ makes $\sum z_i^2=G$. Such a $c$ exists by continuity. Optimality follows by summing
$$
 2cw_i(u_i-z_i)\le u_i^2-z_i^2
$$
for any feasible $u$. The inequality follows by expanding the square when $z_i<1$, and from $u_i\le1$ when $z_i=1$.

**Theorem 9 (profile comparison).** Fix (18) and measure worst-case expected regret over classes of exactly $N$ sign rules, a target, context sequences and rewards with the specified conditional means. The class is fixed before play. The learner knows the sizes.

1. When the whole class is available the minimax order is $M_1$, for all parameters. The same upper bound holds with at most $2N$ preprocessing calls to the oracle.
2. Using one fit per play gives an upper bound of order $M_2$, for all parameters. For the converse let $D\to\infty$ and assume only the **lower** size condition in (3),
$$
 \log(QD^{12})\exp((1+\epsilon)\sqrt{\log D\log\log D})\le G\le D .
 \tag{20}
$$
Every learner limited to $Q$ calls has worst-case expected regret at least a constant times $M_2$. Thus for $Q\ge T$ in this range the order is $M_2$.

All constants in the comparisons are universal. Sufficient largeness in (20) can depend on $\epsilon$. The upper bounds allow adaptive contexts, the lower bounds use fixed schedules and independent Bernoulli draws. The two lower bounds can use different classes. The only oracle access in part 2 is the one described in §1. This theorem does not require a distribution of contexts, a positive lower bound on the gaps that is uniform in $D$, or a bound on the precision of the profile. Its query statements use exact real arithmetic.

**Examples.** If all gaps are $d$ and all midpoints $1/2$, the two orders, respectively, are
$$
 \min\{Td,G/d\},\qquad \min\{Td,\sqrt{DG}/d\}.
$$
If every pair is $(0,d)$, they become $\min\{Td,G\}$ and $\min\{Td,\sqrt{DG}\}$. In particular small gaps alone need not make this problem expensive. Maximizing over all profiles gives orders $\min\{T,\sqrt{TG}\}$ and $\min\{T,\sqrt T(DG)^{1/4}\}$ in the respective regimes. Indeed on a superlevel set the weights are at most $1/(2s)$. Apply the two constraints in (19) and balance the resulting terms, taking a constant profile with midpoint $1/2$ and a gap at most one to attain the orders.

### A cutoff and a signed observation

For either $r$, write $M=M_r$. Ignore every coordinate with $d_i\le M/T$. They cost at most $M$ in total. For the remaining set $A$, one has $W_r(A)\le M$. If it is nonempty take its smallest gap in (19). Conversely, if some set has width at most $M'$ and every excluded gap costs at most $M'/T$ per play, then $M_r\le M'$. This follows by considering each superlevel set in (19). The cutoff therefore solves the corresponding choice of active set exactly, with the two costs combined by a maximum.

On an active play suppress $i$ in the notation. Draw independent coins $B,C$ with probabilities equal to the observed reward and $b$, respectively, conditionally on the observed data. Put $Y=a(B-C)$ for the chosen action $a$. Given the past, coordinate and action,
$$
 \mathbb E Y=\tfrac12 d h_*(i),\qquad
 \mathbb E |Y|\le 3v,\qquad Y\in\{-1,0,1\}.
 \tag{21}
$$
For $b\le1/2$ the probability of disagreement is at most the sum of the heads probabilities, at most $2b+d/2$. For $b>1/2$ count tails. Thus an observation can have a small probability of causing any update at all. This is the reason $v$ enters the answer.

Arbitrary linear objectives on signs are still available. For coefficient $u_i\ne0$ use label zero, action $-\operatorname{sign}(u_i)$ and weight $|u_i|/(b_i d_i)$. Expansion gives a constant minus $u_i h(i)$. Conversely all squared-error queries reduce to linear ones by expansion. If the profile is unknown, use the first fit to obtain any table and take an arbitrary first action. Run the known-profile algorithm on subsequent plays using the original cutoff. The extra cost is at most $2M_r$, because (19) gives $M_r\ge\min(Td_{\max},1/2)\ge d_{\max}/2$.

### Reading the whole class

We give the details for $M_1$. For $A$ selected with this width let $H$ consist of the first $\min(|A|,\lfloor G\rfloor)$ coordinates of $A$ in nonincreasing order of $w_i$. On each of these coordinates use its own exponential weights learner with the two possible signs. Use a single additional learner on the remaining set $L=A\setminus H$, with all $N$ rules. Skip empty sets. We show that on a set of weights bounded by $w$ a learner with $K$ possibilities containing the true signs pays at most $48w\log K$.

Start with all scores zero. At each relevant play sample a rule proportionally to the exponentials of its scores and add $\lambda Y h(i)$ to the score of each rule, with $\lambda=1/(24w)$. Consider the log of the sum of exponentials after subtracting the target score from every score. It starts at $\log K$ and stays nonnegative. If $q$ is the total current probability of wrong rules, its increment is
$$
 \log(1+q(e^{-2\lambda Y h_*(i)}-1)).
$$
Since $2\lambda\le1$, use $\log(1+t)\le t$ and $e^t\le1+t+t^2$ for $|t|\le1$. Conditional on the history the expected increment is at most
$$
 q(-\lambda d_i +12\lambda^2 v_i)\le -\tfrac12\lambda qd_i
$$
by (21). This proves the claim by summation. The separate learners on $H$ cost $O(\sum_H w_i)$. The learner on $L$, if present, costs $O(G\max_L w_i)=O(\sum_H w_i)$ since $G<2\lfloor G\rfloor$. Both costs are controlled by $W_1(A)$.

Here is a shorter enumeration bound than the general prefix count in §9, using dense weighted objectives. First obtain one rule, which also supplies the profile. Maintain a tree of restrictions fixing some signs. Each node has a witness satisfying its restrictions. Use one call to find a rule satisfying those restrictions and disagreeing with the witness on as many other signs as possible. This is linear in the signs. Give each required agreement weight $D+1$ and each other disagreement weight one. If there is no disagreement the witness is the unique rule at the node. Otherwise split on any disagreement, using the two rules as witnesses for the two children. The leaves partition the class into singletons. This binary tree has $2N-1$ nodes. With the initial call the total is $2N$. This count concerns calls alone. A query can have length $D$. This is an instance of the classical binary partition method reviewed by [Merino and Mütze, §1.6.1](https://tmuetze.de/papers/greedy.pdf#page=10). We make no claim here about the computational delay between outputs.

### One fit per round

Now select $A$ with $M_2$. Use the rule from §7 on the active coordinates, with parameter $p_i=1/(32w_i)$ at coordinate $i$ and signed observations from (21). Ignore the other coordinates, including their scores and perturbations. Use a fixed tie rule as in §7. At a play in $A$, write $q$ for the probability of a mistake and $m$ for the mean played sign. A unit score update changes the mean sign by at most $2p_i q/(1-p_i)\le4p_i q$ by the likelihood ratio argument. A zero update leaves it fixed.

Use a fresh perturbation for play and the potential averaged over its law. As in §7, the increment of the target score minus this potential is bounded below by
$$
 Y(h_*(i)-m)-4p_i q|Y|.
$$
The first term has conditional mean $d_i q$. The second term costs at most $12p_i q v_i\le d_iq/2$. These estimates use (21) even conditional on the chosen action, so no independence of the signed observation from that action is needed. The final target score minus potential is nonpositive. Thus the expected regret on $A$ is at most twice the initial potential.

We bound this potential in terms of (19). Sort the coordinates by weight and use $H,L$ as above. Regardless of the class, the part on $H$ costs at most $\sum_H\mathbb E|Z_i|\le64\sum_H w_i\le64W_2(A)$. For nonempty $L$ put $S=\sum_L w_i^2$ and $b=\max_L w_i$. One has $Gb\le2\sum_H w_i$. Also
$$
 \sqrt{GS}\le 2W_2(A).
$$
Indeed when $\sqrt{G/S}\,b\le1$, use $z_i=\sqrt{G/S}\,w_i$ on $L$ and zero elsewhere. In the other case $\sqrt{GS}<Gb$. For $0<\lambda\le1/(128b)$ the moment estimate from §7 gives
$$
 \mathbb E\max_h\sum_{i\in L} Z_i h(i)
 \le (\log N)/\lambda+4096\lambda S .
$$
Take $\lambda=\min(\sqrt{G/S},1/b)/128$. Each term is bounded by a constant times $W_2(A)$. This proves the upper comparison. The calculation separates large individual perturbations before applying a moment estimate to the rest.

### From a weighted sign game to a bandit lower bound

Fix a superlevel set $A=\{i:d_i\ge s\}$ at a maximizing threshold for the comparison under consideration. Write $W=W_r(A)>0$. We will construct sign games on distinct coordinates from $A$. Suppose that for some universal $a>0$ the stream has the following properties.

* Its length $n$ is fixed and the sum of its weights is at least $aW$ in every instance.
* Against every allowed predictor with true signs after each prediction, the expected number of mistakes is at least $n/2-\xi$, with $\xi\le1/8$. For the information comparison the predictor can read the entire class. For the oracle comparison it can make $Q$ arbitrary linear calls. The predictor sees each coordinate when it arrives and need not be told later coordinates.

Use a block at coordinate $i$ of length
$$
 B_i=\max\{1,\lfloor v_i/(64d_i^2)\rfloor\}.
$$
Then $B_i d_i\ge w_i/128$. Use the first $T$ plays of the concatenation, padding arbitrarily if necessary. Before padding the sum of gaps on the plays used is at least
$$
 C=\min\{Ts,aW/128\}.
$$
Indeed either all blocks fit, or the first $T$ plays have gaps at least $s$. All lengths depend only on the instance. Independent Bernoulli draws with the given means are valid.

A random location in **gap units** lets us use the absolute error guarantee just once. Draw $U$ uniform on $(0,C)$, independently. Stop at the first play at which the cumulative sum of gaps reaches $U$. The selected block and position can be determined while reading the stream. They do not depend on the learner's actions or rewards. In a sign game, guess independently at all coordinates other than the selected one. At the selected one, simulate the bandit learner from the beginning using previous true signs and real reward laws on previous blocks. For earlier rounds in the selected block give it Bernoulli feedback of mean $b_i$, independent of the true sign. Predict its action at the indicated play. The coordinates and signs required so far are available before the prediction. Only one simulated run is needed, counting all preprocessing. The error on this play in the simulation has probability at least $1/2-\xi$, since each of the other guesses has error probability $1/2$ even conditional on the instance and location.

Conditional on the instance and $U$, replacing the feedback by mean $b_i$ changes that probability by at most $1/16$. For a single observation with actual mean $r$, the relative entropy to the reference Bernoulli law is at most
$$
 (r-b_i)^2/(b_i(1-b_i))\le d_i^2/(2v_i).
$$
Here $0<b_i<1$, including when actual rewards can be deterministic. The chain rule up to the indicated action involves fewer than $B_i$ changed observations, with the same history-dependent action and query rules. When $B_i=1$ none are changed. Otherwise the total divergence is at most $1/128$ and Pinsker gives the assertion. The genuine error is therefore at least $1/4$ on average. For each fixed instance the genuine run is independent of $U$. Integrating the error over $U$ counts at most the regret on that instance because each play contributes an interval of length at most its gap. The worst-case regret is at least $C/4$, as desired.

For $W_1$ use the largest $\min(\lfloor G\rfloor,|A|)$ weights. Their sum is at least half $W_1(A)$ by the linear constraint in (19). Use the complete product of independent fair signs there and fix the other signs. Add fixed additional rules to reach $N$. The target is still uniform on the original product, so $\xi=0$ even with the full class visible. This argument also gives the $W_2$ comparison when $G\ge D/2$, up to a universal factor, since these largest weights then sum to at least a third of $\sum_A w_i$.

### A sign game on a group of comparable weights

For the rest of the proof assume (20) and $G<D/2$. To combine several games we need a version of Theorem 2 in which the ratio of the local log size to the local dimension can approach one. We only need a constant fraction of the designated count. In the following estimate $D,G,L,u,J$ are global, with $L,u,J$ as in §§1 and 5.

**Lemma 10.** Uniformly for integers $m,k$ with
$$
 G/(100\log D)\le k\le m-1,\qquad m\le D,
$$
there is a sign game of width $m$, exactly $2^k$ rules and at least $a_0\sqrt{mk}$ distinct designated positions with a fixed count. Its selected stream has absolute error loss at most $2D^{-10}$ from half against all $Q$-call learners, for some universal $a_0>0$.

**Proof.** In the recursion (12)–(14) take
$$
 B=(m/k)^{1/(2J)}>1,\quad
 d=\lceil BLu^6\rceil,\quad
 q=\lfloor B(\tau k/d)^{1/J}\rfloor,\quad
 \tau=1/128 .
$$
Start the full $d$-bit cube on width $16d$, with fixed extra signs and only the $d$ original positions designated. Again write $R=q/B$. We still have $\log B\le H_0/2$ and $\log(\tau k/d)\ge(1/2+\epsilon)H_0-O(\log u)$ by (20). In particular $R\ge u^{1/2+\epsilon/2}$ eventually and $J/R=o(1)$ uniformly. The width bound of §5 gives
$$
 s_J\le16d(qB)^J\exp(J/(Bd))\le(16\tau+o(1))m .
$$
All local comparison dimensions $m_j=\lceil B s_{j-1}\rceil$ are at most $D$. The same geometric-sum estimate gives $g_J\le(1+o(1))dR^J\le(1+o(1))\tau k$. The designated count is $dq^J=(1-o(1))\tau\sqrt{mk}$.

For clarity, the crude factor-two growth comparison from §5 must be replaced when $B$ is near one. Divide the bound for $g_j$ by $s_j\ge(q-1)B s_{j-1}$. At each step the ratio $g_j/s_j$ grows by at most
$$
 B^{-2}\frac{q}{q-1}\big(1+2/R+O(u^{-3})\big).
$$
The product is at most $1+o(1)$, since $J/R=o(1)$. Starting at $1/16$ ensures every ratio is at most $1/8$. Consequently $\log_2 M_j\le 2g_{j-1}/B\le m_j/4$ and $g_{j-1}+\log_2 M_j\le m_j/2$. Thus comparison sets exist and the collision estimate applies even in this regime. The cumulative composition loss is at most $D^{-10}$, and the cost of conditioning is at most $D^2 2^{-Bd/2}\le D^{-10}$. There is space for the public padding as $k\le m-1$. This proves the lemma.

### Allocating the log size

Return to $W=W_2(A)$. Reserve one coordinate for final padding, choosing one outside $A$ if possible, and otherwise one with smallest contribution $w_i z_i$ at an optimum. Remove it and optimize again on the remaining active set $A'$. We have $W'=W_2(A')\ge(1-1/D)W$. If $|A'|\le G$, use the full product there. Otherwise use the clipped optimum $z_i=\min(1,cw_i)$ in (19).

Take all saturated coordinates ($z_i=1$) as one group and use their independent uniform signs with a full product class. Write $w_*=\max_{A'}w_i$. Discarding unsaturated coordinates of weight below $w_*/D^2$ loses at most $w_*/D\le W'/D$. Split the remaining unsaturated coordinates by weight into at most $l=\lceil2\log_2 D\rceil+1$ dyadic intervals, of upper endpoints $2^{-j}w_*$ for $0\le j<l$. Each interval excludes its lower endpoint.

For a group $I$ in these intervals set $a_I=\sum_I z_i^2$. Its contribution to $W'$ is exactly $a_I/c$, while every saturated term contributes at least $1/c$. Thus $W'\ge G/c$. Discarding groups with $a_I<G/(8l)$ loses at most $W'/8$. In each remaining group take $k_I=\lfloor a_I\rfloor$. For large $D$ this lies between $G/(100\log D)$ and $|I|-1$, and $k_I\ge a_I/2$. Apply Lemma 10 with $m=|I|$ and $k=k_I$. The sum of weights on its selected coordinates is at least
$$
 a_0\min_{i\in I}w_i\,\sqrt{|I|k_I}
 \ \ge\ \frac{a_0}{2\sqrt{2}}\sum_{i\in I} w_i z_i .
$$
Indeed the largest weight is at most twice the smallest and the sum of $z_i$ is at most $\sqrt{|I|a_I}$. This argument gives the required fixed fraction of the weight in **every** draw, even if some coordinates in the same weight group have very different gaps.

Take the product over independent groups. Fix all unused signs. The number of bits of class size is at most $G$ by construction. Add fixed public vectors with the opposite reserved sign to reach exactly $N$, possible since $G<D/2$. The target is in the original product. Concatenate the selected streams in fixed group order. A learner for one group can sample all other groups and their targets independently. Each global linear query requires only one query on the group in question, since the other maxima can be computed and the public vectors compared separately. Use a fixed refinement of ties as in §4. Earlier group predictions and calls can be simulated even before the first local sign is presented. Later coordinates of this group are not needed in advance. Hence the expected mistake lower bounds add. The total loss from half is at most $2lD^{-10}<1/8$ for large $D$. This supplies the game required by the gap-unit argument and completes Theorem 9.

One implication is that the two comparisons can be very different even on the same horizon-sized pool. For $D=T$ and $G=\lfloor\sqrt T\rfloor$, use midpoint $1/2$ and $d=T^{-1/8}$. The information comparison has order $T^{5/8}$ while the polynomial-call comparison has order $T^{7/8}$. The benchmark $\sqrt{TG}=T^{3/4}(1+o(1))$ lies between them.

## 12. How many calls does a small class require?

The private random comparisons in Theorem 7 spend a separate budget of $Q$ at each level. Counting how far a query actually goes gives a stronger result. The following statement uses the same model of **dense** queries with the entire pool known. The conclusion concerns total calls, including those before the first play.

**Theorem 11.** For integers $T\ge2$, $Q,M\ge1$ and $0<\alpha\le1$, put
$$
 N_0=2+2M(T-1).
$$
There is a finite public pool with $\log D=O(T\log(T Q N_0/\alpha))$, and a common distribution on classes of size exactly $N_0$, targets and oblivious lists of $T$ distinct contexts in the noiseless model (2) such that every randomized strategy using at most $Q$ calls has expected regret at least
$$
 T/2-Q/M-\alpha .
 \tag{22}
$$
In particular, for each learner there is a fixed instance giving at least this regret in expectation over its tape. One can prescribe any $N\ge N_0$ by allowing $\log D=O(T\log(T Q N/\alpha))$.

Taking $M=\lceil 2Q/(\gamma T)\rceil$ and $\alpha=\min(1,\gamma T/2)$ gives regret at least $(1/2-\gamma)T$ with $N_0=O(T+Q/\gamma)$. In particular, for $N\ge 2T$ take $M=\lfloor(N-2)/(2(T-1))\rfloor\ge N/(4T)$. Achieving $o(T)$ regret uniformly as $T$ grows then requires $\Omega(N)$ calls on large enough pools. In the regime $\log N=o(T)$ this scale suffices, by the $2N$ enumeration bound in §11 and majority elimination. Pool size is essential to this conclusion. The statement does not give a linear call requirement on a pool of size $T$.

### Two finite facts

**Stopping at a strict win.** Use $M$ independent comparison rows and one extra independent row $X$ from the same law. A deterministic rule reads the best comparison reply to each request. Requests are totally ordered scores on the possible rows with distinct rows separated. Equal copies are allowed. The process ends at a time determined by these replies or when $X$ would strictly beat the comparisons, whichever happens first. Include the successful request if any. If $K$ indicates a strict win and $L$ counts requests, then
$$
 (M+2)\mathbb E K\le2\mathbb E L .
 \tag{23}
$$
In this description the rule can do arbitrary other work between requests using fixed side information independent of the rows. It must be defined also on hypothetical transcripts with the same initial advice. A strict win on the last request counts.

To prove (23) let $m=M+1$. Draw all $m$ rows and run the rule with all of them as comparisons, through its ordinary stop, with the same advice. Suppose there are $l$ requests and $r$ indices that are strict winners at least once. If the omitted index is one of those $r$, its first strict win occurs at exactly the same request in both runs. Earlier replies are unchanged. The other $m-r$ indices all use $l$ requests and never win. The $r$ first times are distinct positive integers. Conditional on the rows and averaging over the uniform omission,
$$
 m\,\mathbb E K=r,\qquad
 m\,\mathbb E L\ge r(r+1)/2+(m-r)l\ge r(m+1)/2 .
$$
This proves (23), including the possibility of zero requests. It compares expected work on the stopped runs themselves.

**A random block in a halfspace.** Partition $Br$ positions uniformly into $B$ labelled sets of size $r$. In a uniformly picked set $S$, multiply the corresponding bits of a uniform sign vector $X$ by any fixed sign vector $f$ of length $r$, in the order of the positions. Call the result $E(f)$. For any fixed strict affine halfspace $H$,
$$
 \Pr\{{\bf1}_H(X)\ne{\bf1}_H(E(f))\}\le1/\sqrt B .
 \tag{24}
$$
We adapt the reduction from noise sensitivity to average sensitivity of [Diakonikolas, Raghavendra, Servedio and Tan, Theorem 7.1 and §7.1](https://arxiv.org/pdf/0909.5011v2#page=32), inspired by [Peres](https://arxiv.org/pdf/math/0412377#page=3). See also [Kane, proof of Corollary 4](https://cseweb.ucsd.edu/~dakane/halfspaces.pdf#page=5). Here all parts have the same size and each sign acts only on positions specified by a fixed pattern.

Condition on the partition and start from a uniform base vector. In **each** part mark the positions where $f$ is negative. Multiply the marked entries of part $i$ by an independent fair sign $\sigma_i$. This gives a uniform $X$. Flipping $\sigma_i$ realizes the required change on part $i$. Given the base and partition, the indicator is a halfspace in the $B$ signs. After orienting signs by the coefficients it is monotone. For its $\{-1,1\}$ encoding $F$, the probability that flipping bit $i$ changes the output equals $\mathbb E[F(\sigma)\sigma_i]$ by conditioning on the other bits. The sum of these correlations is at most $\sqrt B$ by Cauchy–Schwarz. This proves (24) by averaging over the block. The argument is the elementary first-level influence bound for a monotone Boolean function. It does not require any coordinate of the objective to be small.

### Revealing the class one level at a time

Use the chain in Theorem 7 with
$$
 B=\left\lceil(8T^2 Q N_0/\alpha)^2\right\rceil.
$$
Number levels from the outside in, $1,\ldots,T$. At level $T$ use the two signs and a fair target bit $b_T$. At level $t<T$ let the class one level down be $\mathcal F_{t+1}$ of width $r$, and take independent data
$$
 b_t,\qquad C_t=(M\text{ uniform rows}),\qquad
 X_t\in\{-1,1\}^{Br},\qquad S_t\subseteq[Br],\quad |S_t|=r
$$
with the bit fair, the mask and subset uniform and rows drawn independently with replacement. Put
$$
 \mathcal F_t=(\{-1,1\}\times C_t)\ \cup\
   (\{b_t\}\times E_t(\mathcal F_{t+1})).
$$
The target has first entry $b_t$ followed by the embedding of the next target. Play the first coordinate of each level, transported through its ancestors, in order. The coordinate of round $t$ depends only on the subsets of the ancestors. The sign there is $b_t$ multiplied by known mask entries if those ancestors have been exposed. The width satisfies $r\mapsto1+Br$. This gives the claimed pool bound.

Refine every objective on the full cube as in §4. The restricted objective on every descendant is injective on that cube, because it is the restriction under an injective embedding with fixed prefix. The true maximizer at a level can be computed from the comparison optimum and one optimal descendant. The objective sent to the descendant is determined by the incoming objective and the current mask and subset.

Consider the following auxiliary run with the same learner, tape and nominal size advice. Exposing a level means making its data available internally to the simulation. A prefix of levels has been exposed, initially empty. Cap the learner on every transcript and supply it only the ordinary replies, contexts and feedback.

1. On a query descend through all exposed nonterminal levels, keeping the comparison candidates. At the first unexposed level $t<T$ test whether $X_t$ strictly beats every row of $C_t$ on the suffix part of the incoming objective.
2. If the test succeeds, expose this level, keep its comparison candidate and continue to the next level on **this same query**. If it fails, return the comparison optimum at this level without further descent. Whenever level $T$ is reached, use its two signs, which need no target bit. Resolve the saved comparisons going back up to produce the whole reply.
3. After prediction on round $j$, expose level $j$ if still unexposed and give the true feedback.

A failed test uses only $C_t$ to produce the local answer, since either sign is available in the comparison branch. Before feedback at $t$, if no test has exposed level $t$, the bit $b_t$ has not been used in this run. This includes decisions about **whether** to descend to $t$. At level $T$ the bit is never used before prediction. Thus if $K$ levels are exposed by tests, the expected number of mistakes is at least $(T-\mathbb E K)/2$.

To count tests fix a level $t<T$. Until it first becomes the unexposed level immediately after the exposed prefix, all actions of this auxiliary run are independent of the data at $t$ and below. In particular a successful test one level up uses the raw mask there and no value from level $t$. Fix the tape and the data of the ancestors. Starting at entry, including a possible test in the middle of a query, failed tests can be simulated from best comparison replies alone. The intervening plays through prediction at $t$ require only the data already exposed and the coordinate of $t$. Thus the ordinary stop at that prediction, or the end of the budget, obeys the rule of (23). If there are no tests, take both counts to be zero.

Let $K_t$ indicate a success at this level and $L_t$ count its tests. Equation (23) applies, with the same size advice also in the hypothetical run on all comparison rows. Every test either succeeds once at its level or is the final test of a query. Consequently
$$
 (M+2)\mathbb E K\le2\mathbb E\sum_t L_t
 \le2(Q+\mathbb E K),\qquad \mathbb E K\le2Q/M .
$$
This is where the factor of $T$ in the earlier class size is saved.

### Coupling to the exact oracle

Fix the ancestors, the tape, $C_t$ and the entire unembedded descendant problem. Until the first success at $t$, all tested suffix objectives are on the hypothetical path obtained by always using the comparison answer at $t$. This path of at most $Q$ tests is independent of $S_t,X_t$. For each objective the threshold of strictly beating the best comparison suffix defines a halfspace. If a failed test would discard a better descendant, some embedded $E_t(f)$ lies in this halfspace while $X_t$ does not. Apply (24) to each of at most $N_0$ possible $f$ and take the union bound over tests and levels. The probability that any such omission occurs is at most
$$
 TQ N_0/\sqrt B\le\alpha/(8T).
$$
This calculation uses the path with the original $M$ comparisons. The hypothetical $M+1$ comparisons in (23) are only for counting stopped requests. On successful tests the simulation compares both branches, so no assumption about the actual winning branch is needed. If no better descendant was discarded, resolving the stored comparisons returns the exact replies by backward induction. This couples all plays to a genuine run, at a cost in expected mistakes of at most $\alpha/8$.

Finally the chance of any duplicate or comparison overlap is at most
$$
 T(M^2+MN_0)2^{-B}\le2T N_0^2/B\le\alpha/(8T)
$$
by the same uniform-mask calculation as in §9. Condition on its complement **after** the expectation and coupling bounds. The cost is at most $\alpha/8$ in expected mistakes, and the size is now exactly $N_0$. For larger $N$ use the public padding and comparison of §5, adding enough fixed coordinates for distinct public rows. Extra coordinates can be added at the end, so the selected positions are translated by a fixed offset. This proves (22).

## 13. Scope and credit

* The unrestricted argument in §2 uses the previously published hidden order. The weighted least-squares conversion is elementary. The conclusions about a **finite known pool with unrestricted query length** use different constructions.
* [Wu](https://arxiv.org/pdf/2611.28757v2#page=3) introduced the comparison and embedding method used here. Designating the positions on which to count mistakes makes it possible to spend actual bandit rounds on the difficult coordinates. Repetition then produces a noisy lower bound for a public pool as small as the horizon. The entropy argument in §3, comparison-cost test in §8 and changing-depth estimates in §5 concern a stronger quantitative question than needed for a polynomial-budget separation at fixed powers. [Wu's Theorem 8.1](https://arxiv.org/pdf/2611.28757v2#page=16) already uses increasing recursion depth for smaller classes. Section 9 uses a private random comparison set to keep the class small. Section 12 charges only the tests reached in each query.
* Context perturbations and comparison of consecutive leaders appear in [Syrgkanis, Krishnamurthy and Schapire, Theorems 1–2](https://proceedings.mlr.press/v48/syrgkanis16.pdf#page=4). [Wang, Hu, Muthukumar and Abernethy, equation (2)](https://arxiv.org/pdf/2210.09385#page=5) emphasize multiplicative stability for small-loss guarantees. [Block and Shetty](https://arxiv.org/pdf/2502.10292#page=10) study strong stability via Gaussian perturbations for separated classes. Our upper argument uses this principle on mistakes relative to the unknown sign, which can have small expectation even when the best action's cumulative realized loss is large. [Wang et al., Lemma 5 and Appendix B.5](https://arxiv.org/pdf/2210.09385#page=33) already use one perturbation column per possible context and signed unit shifts. Equation (18) lets the learner implement the score using regression and extract an update with a small chance of movement near either endpoint.
* [Simchi-Levi and Xu](https://arxiv.org/pdf/2003.12699v1#page=8) obtain the stochastic-context regression reduction. [Foster, Rakhlin, Simchi-Levi and Xu](https://arxiv.org/pdf/2010.03104v1#page=19) study the role of disagreement and eluder dimension, including gap-dependent guarantees under adversarial contexts. Neither an independent sample of the future context distribution nor a structural bound on the class beyond its size is part of the lower-bound protocol.
* [Attias et al., Appendix D.2](https://arxiv.org/pdf/2506.00135v1#page=20) repeat hidden points with fair labels in an agnostic problem. Here the target induces biased feedback. We use a neutral reference law only in a simulated prefix. [Foster and Krishnamurthy](https://arxiv.org/pdf/2107.02237#page=1) give first-order contextual bandit bounds using online regression with log loss. [He and Gu](https://arxiv.org/pdf/2503.12020#page=1) study variance-dependent lower bounds. Equation (19) compares two access models for a fixed list of possible mean pairs.
* The argument supplies an oracle separation. It imposes no conjectural complexity assumption. If the class is given explicitly, or if an optimizer is allowed to return a data structure that also encodes the whole class, the information available to the learner changes. An online prediction guarantee for an explicit class cannot be transferred to this oracle merely by counting its arithmetic operations.

The proposed results await human review. Priority beyond the credited ingredients has not been established.
