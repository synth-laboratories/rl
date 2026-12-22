# How many eigenoptions are needed for termination coverage?

Sometimes no number suffices. With ternary weights and a supplied normalized basis, even the full library can miss a state. When coverage is possible, the largest minimum library on $n$ states lies between $n-1$ and $2(n-1)$. Both statements hold at every fixed discount $0<\gamma<1$. We give an exact finite test for the minimum on a specified instance.

The weight alphabet matters. In a written extension, with arbitrary real weights and the other conventions unchanged, the worst minimum is exactly $n-1$. The examples can also have distinct successor eigenvalues and positive probabilities for every primitive transition.

## 1. What it means to cover a state

Machado, Barreto, Precup and Bowling ask how many basis options a keyboard needs to cover the state space with its termination sets in [Section 9.3](https://jmlr.org/papers/volume24/21-1213/21-1213.pdf#page=40). The [archived question](../../../questions/FRL-452/v1/) fixes a particular version of that problem. The paper uses several weight conventions. We start with the ternary alphabet used in [Algorithm 4](https://jmlr.org/papers/volume24/21-1213/21-1213.pdf#page=35).

Let a finite Markov decision process have $n\ge2$ states, a nonempty finite primitive action set and discount $\gamma$. A reference policy induces an irreducible, aperiodic, reversible transition matrix $P$ with stationary law $\pi$. We are given a real eigenbasis of the successor matrix $(I-\gamma P)^{-1}$, orthonormal for the $\pi$-weighted inner product. Denote its $d=n-1$ nonconstant functions by $e_j$. These form a basis for all functions of mean zero under $\pi$. Indeed, reversibility makes the operator self-adjoint in that inner product, and irreducibility makes the constant eigenspace one-dimensional. The constant mode is omitted.

A signed entry $i=(j,\sigma)$ has potential $\sigma e_j$ with $\sigma\in\{+1,-1\}$. For a potential $b$ the reward on a transition $s\to t$ is $b(t)-b(s)$. Stopping earns zero and ends the option. The base policy of $i$ maximizes discounted return for its own potential at every state. Stop wins a tie at zero, and a fixed order breaks ties between primitive actions. The Bellman optimality map, including the stop value zero, is a contraction in the maximum norm. Monotone iteration of any stationary policy operator from the optimal fixed point can only decrease its value. A greedy stationary rule leaves that fixed point unchanged and attains it.

Write $Q_{ij}(s,a)$ for expected return under unsigned potential $e_j$ after forcing action $a$ and then following base policy $i$. With library $B$ and weights $w_i\in\{-1,0,1\}$ define the effective coefficients and potential
$$
x_j=w_{j,+}-w_{j,-},\qquad h_x=\sum_j x_j e_j,
$$
where absent entries have weight zero. Linear evaluation as in the [option keyboard](https://proceedings.neurips.cc/paper_files/paper/2019/file/251c5ffd6b62cc21c446c963c76cf214-Paper.pdf#page=4) gives
$$
Q_i^x(s,a)=\sum_j x_j Q_{ij}(s,a).
$$
The combined option stops at $s$ exactly when $Q_i^x(s,a)\le0$ for **every** $i\in B$ and every primitive $a$. A zero coefficient removes that reward term. The associated base policy still participates in the maximum. The weight vector stays fixed for an option, but may change between targets.

A library covers a target if some such option stops there and takes a primitive action somewhere. The question concerns membership in termination sets. Reaching that target from a specified start would require a separate argument.

## 2. An exact test for a given instance

For a nonempty library, a combination takes a primitive action somewhere exactly when $x\ne0$. To prove this, extend a stopped path by keeping its state fixed. For any potential $b$, including after a forced action,
$$
\sum_{k\ge0}\gamma^k\big(b(S_{k+1})-b(S_k)\big)
=(1-\gamma)\sum_{k\ge1}\gamma^{k-1} b(S_k)-b(S_0).
$$
The coefficients on future values sum to one and boundedness justifies taking expectations. A global maximum therefore belongs to the termination set. This uses the maximum argument of [Machado, Bellemare and Bowling](https://proceedings.mlr.press/v70/machado17a/machado17a.pdf#page=3).

If $x\ne0$, centered orthonormality makes $h_x$ nonconstant. Irreducibility gives a positive-probability edge from its minimum set to the complement. Some primitive action at the source has that edge. Its first step has a positive chance of going strictly above the minimum. All later values are at least the minimum. Since $1-\gamma>0$, the forced action has strictly positive expected return under every continuation. If $x=0$, every score is zero and the option stops everywhere.

Let $\mathcal G=\{-2,-1,0,1,2\}^d\setminus\{0\}$. Choose one $x_s\in\mathcal G$ for each target $s$. Form
$$
L=\bigcap_s\{i:\ \forall a,\ Q_i^{x_s}(s,a)\le0\},
\qquad m_j=\max_s |(x_s)_j|.
$$
Let $c_j(L)$ count the signs of coordinate $j$ present in $L$. Then the answer is
$$
k_*=\min_{(x_s):\ \forall j,\ m_j\le c_j(L)} \sum_{j=1}^d m_j,
$$
with an empty minimum interpreted as infinity.

Indeed, all effective coefficients at coordinate $j$ between $-c_j(B)$ and $c_j(B)$ are attainable integers. Each available sign can contribute $-1$, $0$ or $1$ to the effective coefficient, independently of the other signs. A successful library must be contained in $L$ and must supply at least $m_j$ signs for every $j$. Conversely, keep exactly $m_j$ signs of $j$ from $L$. This gives a nonempty library, realizes every chosen vector and passes every inequality. The test is finite given exact values and comparisons. It can be expensive because the tuple has one vector per state.

## 3. Realizing prescribed features and controlling continuation

Both examples use the following construction. Choose any positive probability vector $\pi$ and any centered $\pi$-orthonormal basis. Set
$$
P(s,t)=(1-\lambda)\mathbf1\{s=t\}+\lambda\pi_t,\qquad 0<\lambda<1.
$$
This matrix is positive, has row sums one and satisfies detailed balance. It acts by $1$ on constants and by $1-\lambda$ on every centered function. Our chosen functions are therefore successor eigenfunctions with eigenvalue $1/(1-\gamma(1-\lambda))$, distinct from $1/(1-\gamma)$.

Use one primitive action per destination label. At an **active** state action $a$ jumps deterministically to $a$. At a **passive** state every action follows the row of $P$. In either case choosing action $a$ with probability $P(s,a)$ induces the reference matrix $P$. The reference policy is used to define the representation. The base options optimize over the entire action set.

Two properties will be useful.

1. At an active state below a potential's unique maximum, the only optimal primitive action jumps to that maximum. It earns the full difference and the base policy stops there. Every other destination gives strictly less, by the positive weight of the first step in the identity in Section 2.
2. From a passive state $t$, the continuation return for any $b$ is bounded below by $-\lambda(b(t)-\min b)/(1-\gamma)$. Until the first actual departure from $t$ the reward is zero. At that departure the entire return in units of the departure time is at least $\min b-b(t)$. The probability of first departure at any one step is at most $\lambda$. Summing the discounted bounds proves the claim.

For finitely many potentials and strictly improving active-to-passive pairs, a single sufficiently small $\lambda>0$ makes every such forced jump have positive expected return under **every** continuation. Each required inequality is
$$
\gamma\lambda\big(b(t)-\min b\big)<(1-\gamma)\big(b(t)-b(s)\big).
$$
The right side is positive independently of $\lambda$. Finitely many pairs suffice in the ternary problem. The construction can depend on the fixed discount.

## 4. A family needing exactly one entry per coordinate

Take $d$ active states $1,\ldots,d$ and one passive hub $z$. Choose $\gamma<t<1$, for instance $t=(1+\gamma)/2$. Assign mass $t^2$ to the hub and mass $q=(1-t^2)/d$ to each active state. Put
$$
c=\frac{1-t}{td},\qquad a=\frac{1-t}{d},
\qquad f_j(i)=\mathbf1\{i=j\},\qquad f_j(z)=-c.
$$
The normalized potentials are $e_j=(f_j-a)/\sqrt q$. In fact $q-t^2c=a$ and $t^2c^2=a^2$, so the mean of $f_j$ is $a$ and the covariance matrix is $q I$. For return signs we can use the raw functions because centering cancels in differences and the scale is common and positive.

All $d$ positive entries suffice. At active state $i$ use $e_i$ alone. At the hub use $-\sum_j e_j$. Each target is a global maximum of its nonconstant potential. Conversely, suppose a nonempty library omits both signs of coordinate $j$. Every feasible vector has $x_j=0$. In raw units its potential at active state $i$ is $x_i$ and at the hub is $-cS$, where $S=\sum_i x_i$.

For $S<0$, a jump from $j$ to the hub improves the potential. Use the common small $\lambda$ of Section 3. For $S\ge0$, every nonzero vector has some $x_i=m>0$ maximal. At least one sign of $i$ is in the library. Force a jump from $j$ to $i$. With the positive base policy the continuation stops and the return is $m$. With the negative base policy it jumps to the hub and stops there, giving
$$
m+\gamma(-cS-m)
\ \ge\ (1-\gamma-\gamma cd)m
\ =\ (1-\gamma/t)m>0.
$$
We used $S\le dm$. Thus every useful combination has a strictly positive action value at $j$. A cover needs every coordinate, proving $k_*=d$. This includes $d=1$.

There are only $2d$ signed entries. Hence among all instances for which coverage is possible, the largest minimum lies in $[d,2d]$. This gives its order in $n$.

## 5. A state that no library can cover

Here state $0$ is the only active state. The passive states are divided into levels $k=0,\ldots,8$, with $4^k$ states at level $k$. Assign $a_i=2^k$ on that level. Then
$$
d=\sum_{k=0}^8 4^k=87{,}381,\qquad
\sum_i a_i^{-2}=9,\qquad \sum_i a_i^{-1}=511.
$$
Use the positive masses and features
$$
\pi_0=\frac{16}{25},\qquad \pi_i=\frac{1}{25a_i^2},
\qquad e_j(0)=-\frac1{4a_j},\qquad
e_j(i)=\frac1{a_j}-5a_i\mathbf1\{i=j\}.
$$
The masses sum to one. The mean of column $j$ vanishes because its three terms have coefficients $-4+9-5=0$ in units $1/(25a_j)$. For columns $j,l$ the constant and the two cross terms give $1+9-5-5=0$ in units $1/(25a_ja_l)$. The product of the spikes gives exactly $\mathbf1\{j=l\}$, proving orthonormality.

For $x\in\mathcal G$, put $H=\sum_i x_i/a_i$. Its potential is $-H/4$ at zero and $H-5a_i x_i$ at $i$. Some passive state always has a **strictly higher** potential than zero.

- If all $x_i\ge0$, then $H>0$ and the active value is negative. The stationary mean is zero.
- Otherwise choose a negative coefficient $x_i$ in the highest level $k$ that has one. Since all coefficients are at least $-2$,
$$
-H\le2\sum_{\ell=0}^k 2^\ell=4\cdot 2^k-2<4a_i\le -4a_i x_i.
$$
Rearrangement gives $H-5a_i x_i>-H/4$.

Choose one $\lambda$ as in Section 3 for the finite grid. For each nonzero vector, the jump to a better passive state gives positive return under every continuation. Thus no nonempty library can produce a useful combination stopping at zero. Coverage fails on $87{,}382$ states, including when every signed entry is present. We make no claim that this is the smallest possible example.

## 6. Written extension to real weights

Now allow arbitrary real weights and keep the rest of the model fixed. The largest minimum on $n$ states is exactly $d=n-1$. For an upper bound, keep one positive entry per coordinate. For any target $s$, the centered indicator $\mathbf1\{\cdot=s\}-\pi_s$ is in their span. It has its maximum at $s$ and is nonconstant, so the argument in Section 2 gives coverage.

For the lower bound use Section 4. Suppose coordinate $j$ is missing. Normalize any nonzero effective vector by $\max_i|x_i|=1$, which preserves all return signs. We give a uniform positive margin over this continuum. Let $m=\max_i x_i\ge0$. If $m\ge1/(2d)$ the jump to a maximizing $i$ gives at least $(1-\gamma/t)/(2d)$ using one available sign of $i$. The previous estimate uses only $S\le dm$.

If $m<1/(2d)$ then some coefficient is $-1$ and $S\le-1+(d-1)/(2d)\le-1/2$. A jump from $j$ to the hub pays at least $c/2$ immediately. The span is at most $2(1+cd)$ in raw units. Choose $\lambda$ so small that
$$
\frac{3\gamma\lambda(1+cd)}{1-\gamma}<c/4.
$$
Even allowing a departure probability of $3\lambda/2$ at the hub, the discounted continuation costs less than $c/4$. Thus the lower margin is at least $\min\{(1-\gamma/t)/(2d),c/4\}>0$ for every normalized nonzero combination and every library missing a coordinate.

## 7. Written extension to simple spectra and noisy actions

The two examples initially use a repeated eigenvalue. We can split it while keeping the same functions. Number the features from 1 to $d$. Define
$$
C=1+\max_{s,t}\sum_j |e_j(s)e_j(t)|,\qquad
\delta_j=\frac{\lambda j}{2C(d+1)},
$$
$$
P'(s,t)=(1-\lambda)\mathbf1\{s=t\}+
\pi_t\left(\lambda+\sum_j\delta_j e_j(s)e_j(t)\right).
$$
The sum added to the refresh probability has magnitude less than $\lambda/2$. The matrix is positive. Centering gives row sums one, and weighted symmetry gives detailed balance. On $e_j$ it acts by $1-\lambda+\delta_j$. These eigenvalues are distinct and below one, so the successor eigenvalues are also distinct. Use $P'$ for passive rows and for the reference distribution over actions. The passive departure probability is at most $3\lambda/2$. Shrinking $\lambda$ to account for that factor preserves the strict margins of Sections 4–6.

One can even give every primitive action full support. At active state $s$ replace the deterministic jump to $a$ by the distribution
$$
(1-\eta)\mathbf1\{\cdot=a\}+\eta P'(s,\cdot),\qquad 0<\eta<1.
$$
The reference policy choosing labels according to $P'(s,\cdot)$ still induces $P'$. For fixed deterministic continuation policies, the discounted values vary continuously with $\eta$. Indeed, the continuation matrix $M$ is substochastic with zero rows at stops, so the series for $(I-\gamma M)^{-1}$ converges uniformly. Optimal values also vary continuously by taking the maximum over finitely many stationary policies.

In Section 5 each positive witness works under every continuation and there are finitely many vectors and policies. In Section 4 the jump to a signed feature's unique peak from a nonmaximal active state is strictly optimal at $\eta=0$ and stays so for small $\eta$. At its peak the policy still stops by the maximum argument and the tie rule. Thus the same witnesses remain available. For the real-weight claim the fixed-policy return is linear in $x$ with continuous coefficients. On the normalized cube convergence is uniform. We may take the maximum of the error bounds over the finitely many deterministic stationary policies, so the margin of Section 6 persists even if the chosen optimizer changes. The upper bounds use only nonconstant potentials with a global maximum at the target. All statements hold for sufficiently small positive $\eta$ depending on the instance.

The [formal proof](lean/Solution.lean) covers the ternary program, both original constructions and the finite worst-case order. Sections 6 and 7 are written arguments. The [scope note](review/scope.md) maps the abstract process to the Lean definitions.
