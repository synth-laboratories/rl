# How can two eigenoptions cover three rooms, and why can a full library still fail?

Consider the three-state instance of [the paper](manuscript.md) with states $A,B,H$, discount $\gamma=1/2$, stationary masses $p=(7/32,7/32,9/16)$ and refresh probability $\rho=1/100$. The raw potential features are $f_1=(1,0,-1/6)$ and $f_2=(0,1,-1/6)$ in state order $A,B,H$. There is one action for each destination. At $A$ and $B$ each action jumps directly to its destination. At $H$ every action uses the hub row of $P=(1-\rho)I+\rho\mathbf1p^\mathsf T$. The reference policy at each state chooses destination-labelled action $a$ with probability $P(s,a)$.

## Questions

1. Check that the reference policy induces $P$ and that $p$ is stationary and reversible. Compute the weighted means and covariance matrix of $f_1,f_2$ under $p$. Find the centered, normalized eigenfunctions $e_1,e_2$ of the successor representation.
2. The library contains only the two positive entries $e_1,e_2$, with weights in $\{-1,0,1\}$. Give a useful combination that terminates at each of the three states. Show that any covering library requires at least one signed entry of each coordinate. For the latter part, use the fact that a stopped-policy continuation at the hub has absolute return at most $\rho\operatorname{span}(h)/(1-\gamma)$ for any potential $h$, where $\operatorname{span}(h)=\max h-\min h$.
3. In a general $n$-state instance of the question, let $x_s$ be the chosen nonzero effective coefficient vector for target state $s$, with each entry between $-2$ and $2$. Suppose a signed base policy is retained only if every primitive action followed by that policy has nonpositive combined return at every chosen target. Show why counting the permitted signs of each coordinate and requiring at least $\max_s|(x_s)_j|$ of them gives an exact test for the existence of a covering library for that assignment. What happens when opposite signed entries are both given weight $1$?
4. Consider the larger construction with one active state $0$ and nine groups of passive states. Group $k$ has $4^k$ states, each assigned $a_i=2^k$, for $k=0,\ldots,8$. The masses are $p_0=16/25$ and $p_i=1/(25a_i^2)$, and the normalized basis columns are
   $$
   e_j(0)=-\frac{1}{4a_j},\qquad e_j(i)=\frac1{a_j}-5a_i\mathbf1\{i=j\}.
   $$
   Compute the total number of states. For any nonzero coefficient vector $x$ with entries in $\{-2,-1,0,1,2\}$, put $D=\sum_i x_i/a_i$. Show that $0$ cannot be a global maximum of $h_x=\sum_j x_j e_j$. How does slow refresh at the passive states give an uncovered state for any fixed discount?

## Worked answers

**1.** At an active state $s$, choosing a destination with probabilities $P(s,a)$ gives the row $P(s,\cdot)$ because each such action jumps deterministically. At the hub, the row is $P(H,\cdot)$ for every action. Thus the induced chain is $P$.

All stationary masses are positive and sum to one. For distinct $s,u$, detailed balance holds because $p_sP(s,u)=\rho p_s p_u=p_uP(u,s)$. This also gives stationarity. The reference matrix has strictly positive entries, so the chain is irreducible and aperiodic.

By symmetry the two feature means agree, and
$$
\mathbb E_p[f_1]=\frac7{32}-\frac9{16}\frac16=\frac18,
\qquad
\mathbb E_p[f_1^2]=\frac7{32}+\frac9{16}\frac1{36}=\frac{15}{64}.
$$
The cross moment is $\mathbb E_p[f_1f_2]=1/64$, so the centered covariance matrix is $(7/32)I$. The normalized functions are
$$
e_i=\frac{f_i-1/8}{\sqrt{7/32}},\qquad i=1,2.
$$
Together with the constant function $1$ they form an orthonormal basis. Every centered function $e$ satisfies $Pe=(1-\rho)e$. Its successor eigenvalue is consequently $1/[1-\gamma(1-\rho)]$. The constant function has eigenvalue $1/(1-\gamma)$ for the successor representation.

**2.** A discounted return under the intrinsic reward $h(S_{t+1})-h(S_t)$ can be evaluated by extending the state constantly after stopping. Telescoping gives
$$
(1-\gamma)\sum_{t\ge1}\gamma^{t-1}h(S_t)-h(S_0).
$$
At a global maximum this is always nonpositive. At the boundary of the minimum set of a nonconstant potential, irreducibility supplies an action with positive probability of an immediate strict increase, and every later potential value is at least the minimum. That action has strictly positive expected return under any base continuation.

Normalization of the $f_i$ adds state-independent translations and a common positive scale, so we can use raw potentials for return comparisons. The combinations $(1,0)$, $(0,1)$ and $(-1,-1)$ attain their global maxima at $A,B,H$, respectively. They are nonconstant and thus give useful options.

Suppose coordinate 2 is absent, so each permissible nonzero raw potential is $x f_1$ for $x\in\{-2,-1,1,2\}$. If $x>0$, a forced jump from $B$ to $A$ earns $x$. The positive base continuation stops at $A$ if available. The negative base continuation jumps from $A$ to its unique maximum $H$ and stops. In the second case the total is $x-(1/2)(7x/6)=5x/12>0$. At least one of these continuations is selected. The strict maxima and direct jumps determine the relevant base behaviors because a jump to the maximum realizes the largest possible discounted potential-difference return.

If $x<0$, a forced jump from $B$ to $H$ immediately earns $|x|/6$. The raw potential span is $7|x|/6$, so after any selected continuation at $H$ the total return is at least
$$
\frac{|x|}{6}-\frac{\gamma\rho}{1-\gamma}\frac{7|x|}{6}
=\frac{|x|}{6}(1-7/100)>0.
$$
Thus no useful combination of that library terminates at $B$. Swapping $A$ and $B$ and swapping the two features gives the same argument if coordinate 1 is absent. A covering library contains at least two signed entries, and the two positive entries attain that minimum. The hub bound used here follows since reward differences vanish until the first departure and the probability of departing on any step at the hub is at most $\rho$. The magnitude of the return from that departure is bounded by the potential span, and summing the discounted departure bounds gives $\rho\operatorname{span}(h)/(1-\gamma)$.

**3.** A library with $b_j$ entries of coordinate $j$ realizes every integer coefficient between $-b_j$ and $b_j$. With both signs present, their weight difference lies between $-2$ and $2$. Across targets, the library must therefore contain at least $m_j=\max_s|(x_s)_j|$ entries of coordinate $j$. Every selected policy must satisfy the corresponding return inequalities at all targets, even the policies receiving weight zero for some targets. The permitted-sign count must be at least $m_j$.

Conversely, if enough permitted entries exist in every coordinate, choose exactly $m_j$ of them. Each $x_s$ can be represented by ternary weights on those entries. Their inclusion among the permitted policies gives termination at its chosen target. Each effective vector is nonzero, so answer 2 ensures there is also an initiation state. The minimum size for this coefficient assignment is $\sum_jm_j$. Minimizing that sum over all feasible assignments gives the exact global minimum, with infinity if there is no feasible assignment. Equal weights of $1$ on opposite signs cancel their combined reward coordinate. The two base policies remain available for testing termination wherever they belong to the library. If every effective coefficient cancels, the generated option stops everywhere.

**4.** The state count is
$$
1+\sum_{k=0}^{8}4^k=1+\frac{4^9-1}{3}=87382.
$$
The features at state $0$ give $h_x(0)=-D/4$, and at passive state $i$ give $h_x(i)=D-5a_i x_i$. So a maximum at $0$ would require $D\le4a_i x_i$ for every $i$. Since $\sum_i1/a_i^2=9$, summing those inequalities with weights $1/a_i^2$ yields $9D\le4D$.

If all coefficients are nonnegative, the nonzero vector has $D>0$, a contradiction. Otherwise take a negative coefficient $x_i$ from the largest group level $k$ containing a negative coefficient. The negative coefficient magnitudes are at most two. Consequently
$$
-D\le2\sum_{\ell=0}^{k}2^\ell=4\cdot2^k-2<4a_i.
$$
Yet the maximum condition for that negative coefficient requires $D\le4a_i x_i\le-4a_i$. Hence for each permissible nonzero $x$ there is a passive state with strictly greater potential than $0$.

Use the same destination-action realization as in the three-state example, with only $0$ active. The positive immediate reward for jumping from $0$ to a higher-potential passive state exceeds the greatest possible discounted loss from a sufficiently slow passive refresh. The finite number of coefficient vectors allows one positive refresh probability to be chosen in advance for all such jumps and combinations. Thus every useful combination has an available strictly positive forced-action return at $0$, for any fixed $0<\gamma<1$. The minimum is infinite for this instance.

The three-state example is the case of two active coordinates in the paper's finite family. The same family attains a minimum of $n-1$ for any $n\ge2$ at every discount. With at most $2(n-1)$ signed entries in the entire library, this gives the largest finite minimum linear order in $n$.
