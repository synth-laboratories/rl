# Discounted planning and the smallest family of optimal policies

**Yes.** With the discount supplied as input, even the arithmetic operation count can be independent of all probability, discount and reward bit lengths. This answers the general algorithm question in [Post and Ye, §5](https://arxiv.org/pdf/1208.5083v2#page=12). The affirmative result belongs to [OpenAI, Strongly polynomial linear programming, Theorem 11](https://mathcommunity.github.io/oai-math-revised/papers/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf#page=42), dated November 24, 2026. Section 9.2 of that paper already gives the MDP reduction. No bound for a specific pivot rule follows here.

This manuscript also studies a different output. Suppose the transition probabilities, rewards and discount vary polynomially with parameters. What is the **smallest list of policies** from which an optimal one can always be selected? Each choice must work from every state of its model. We prove the following results.

* On a full box, the minimum list size equals the maximum number of models with pairwise disjoint sets of optimal policies. In particular, if no single policy is optimal throughout, two models already witness failure.
* For any fixed number of parameters, there is a deterministic algorithm producing a shortest list and equally many incompatible models. Its arithmetic cost through the first $k$ outputs or exhaustion is polynomial in $k$, the dimensions and the explicit degree bounds. Intermediate bit lengths are polynomial in $k$ and the full input length. In particular, deciding whether one policy suffices and constructing one when possible take strongly polynomial time.
* With any number of additional shared affine reward coordinates, the one-policy test still takes strongly polynomial time. We give the exact largest symmetric box of such perturbations admitting a common policy.
* The list can have exponential length even with a single affine parameter, fixed discount, bounded rewards and dynamics independent of the parameter. We also give a one-parameter reachability construction.

## 1. The single input and its certificate

Write $B_{iaj}=\gamma P(j\mid i,a)$ and $r_{ia}=r(i,a)$. All the arguments about a single input allow any nonnegative rows $B_{ia}$ with row sums strictly below one. State and action sets are finite and nonempty. Put $Q_{ia}(x)=r_{ia}+B_{ia}x$ and let $T$ take the statewise maximum. With $\beta$ the largest row sum, the map is a sup norm contraction of modulus at most $\beta$. Its fixed point $v$ is unique. Consider the explicit program
\[
   \max_x -\sum_i x_i,\qquad B_{ia}x-x_i\le -r_{ia}\quad\text{for every }i,a.       \tag{1}
\]
The variables are free. For each feasible $x$, monotonicity and $x\ge Tx$ give $x\ge v$ by iteration. The fixed point itself is feasible. Thus the optimum exists and is uniquely $v$.

Apply [OpenAI, Theorem 1](https://mathcommunity.github.io/oai-math-revised/papers/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf#page=1) to (1). With $n$ variables and $m$ inequalities, setup and an exact scan cost $O(nm+n+m)$ scalar operations in addition to one strongly polynomial LP call. This uses addition, subtraction, multiplication, division by nonzero numbers and comparisons. The products with $\gamma$ and subtractions of indicators have polynomial bit size. The theorem bounds all intermediate bit sizes for rational data. It also charges the control work. There is no step rounding $\gamma$ or iterating to a numerical accuracy.

Here is an independent certificate test. Let $g_{ia}=v_i-Q_{ia}(v)$ and require
\[
 g_{ia}\ge0,\qquad y_{ia}\ge0,\qquad g_{ia}y_{ia}=0,\qquad
 \sum_a y_{ja}=1+\sum_{i,a} B_{iaj}y_{ia}.                            \tag{2}
\]
Summing after multiplication by any vector $u$ gives
\[
  \sum_i u_i=\sum_{i,a}y_{ia}(u_i-B_{ia}u).
\]
In particular (2) proves equality of the primal cost $\sum_i v_i$ and the dual reward $\sum_{i,a}y_{ia}r_{ia}$. Every state has some positive $y$ by the unit supply in (2). Any selector of zero gaps therefore evaluates to $v$. Conversely, every optimal stationary deterministic policy must choose zero gaps. The strictly complementary solution returned by Theorem 1 has $y_{ia}>0$ exactly on these actions. A merely complementary flow can miss ties.

For completeness, take any policy, even randomized with memory, and any initial state. For ordinary discounting, conditioning on each action and summing (2)'s gap definition gives
\[
 v_{s_0}-\mathbb E\left[\sum_{j=0}^{N-1}\gamma^j r_{s_ja_j}+
        \gamma^N v_{s_N}\right]
   =\mathbb E\sum_{j=0}^{N-1}\gamma^j g_{s_ja_j}.                       \tag{3}
\]
Boundedness removes the terminal term. In particular, a policy optimal from every start can put positive first-action probability only on tight actions at each state. For a family of models a list entry is one fixed rule with no model information supplied when it acts. Pick any action of positive first probability for each initial state. The resulting stationary deterministic policy works in every model covered by that entry. Thus allowing randomized history dependence cannot shrink the list. The list selector itself may know the model. For general substochastic $B$, interpret the missing mass as termination, and use survival probabilities bounded by $\beta^N$ in place of the discount.

## 2. When two models certify incompatibility

Let $\Theta$ be a full-dimensional box in $\mathbb R^p$, for example $[0,1]^p$. At every point, assume the rows satisfy the hypotheses of §1. The entries of $B$ and $r$ are polynomials with rational coefficients. Thus both $P$ and $\gamma$ may vary. Write $D\ge1$ for a common bound on the degree in each base variable of every entry of $B$ and $r$, including every reward coefficient in §5. Degree bounds count in unary, or equivalently we can use dense coefficient data for fixed $p$. No uniform numerical lower bound on the mass lost to discounting is used.

For a stationary deterministic policy $\pi$, define
\[
 L_\pi=I-B_\pi,\quad d_\pi=\det L_\pi,\quad
 b_\pi=\operatorname{adj}(L_\pi)r_\pi,\qquad
 G^\pi_{ia}=b_{\pi,i}-r_{ia}d_\pi-B_{ia}b_\pi.                         \tag{4}
\]
The determinant is positive. Scale $B_\pi$ from zero to its given value. The homogeneous equation $z=\lambda B_\pi z$ has only the zero solution for $0\le\lambda\le1$ by the maximum absolute coordinate, so the determinant keeps its initial sign. Therefore $V^\pi=b_\pi/d_\pi$ is the evaluated vector and the policy is optimal exactly where all $G^\pi_{ia}\ge0$. The degree of each numerator in (4) is at most $H=(n+1)D$ in each variable. The optimality set $C_\pi$ is relatively closed. The action sets are fixed, even where individual probabilities vanish.

Call two policies equivalent if their evaluated vectors agree everywhere. Their optimality sets then coincide. If both are optimal on the same nonempty open subbox, their vectors agree there. Clearing denominators and using the polynomial identity principle shows they are equivalent. The converse implication about optimality on a box would require at least one of them to be optimal there.

Call a class essential if its optimality set has interior. There are finitely many classes. Delete the zero sets of every nonzero polynomial $G^\pi_{ia}$ from the interior of the box, for this argument only. The remainder is dense since a finite product of nonzero polynomials is nonzero. At any remaining point choose an optimal $\pi$. Every tight action then has identically vanishing numerator relative to $\pi$. Every other action has positive numerator locally. Thus the point lies in the interior of $C_\pi$. Furthermore **every** optimal policy there belongs to the same class. Indeed, each of its selected rows evaluates to $V^\pi$ identically, so uniqueness of policy evaluation gives identical values everywhere, including points where $\pi$ is suboptimal.

Each essential class contains such a witness in its optimality set. One representative of each essential class covers the dense remainder, and hence the full box by relative closedness and finiteness. No policy can cover the witnesses of two different classes. Conversely, on any pairwise incompatible family a list covering the box must use distinct entries at every member. This proves
\[
 \min\{\text{number of covering policies}\}
 =\#\{\text{essential classes}\}
 =\max\{\text{number of pairwise incompatible models}\}.                \tag{5}
\]
The argument produces a representative from each required equivalence class in every shortest list. It allows ties everywhere, as well as optimal policies occurring only at exceptional points. It does not assume the optimality sets are connected. The conclusion can fail on arbitrary parameter sets. For three isolated one-state models with tight sets $\{a,b\},\{b,c\},\{a,c\}$, each pair is compatible but the triple is not.

## 3. A polynomial test around one point

Here is a constructive way to get a witness without listing all policies. Fix any interior point $u$ and use the curve
\[
 \theta_j(t)=u_j+t^{(H+1)^{j-1}},\qquad 1\le j\le p,\qquad t\downarrow0. \tag{6}
\]
Translating by $u$ preserves both nonzeroness and the individual degree bounds. Base-$(H+1)$ expansion separates all exponents of the translated polynomial. A gap numerator restricted to this curve vanishes identically exactly when the original polynomial does. Its univariate degree is at most $K=(H+1)^p-1$. It suffices to find one selector optimal for all sufficiently small positive $t$. For fixed $p$, the degrees remain polynomial.

One way uses the asymptotic LP construction of [OpenAI, §9.2](https://mathcommunity.github.io/oai-math-revised/papers/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf#page=45), applied to (1) on (6). We give an alternative using only ordinary discounted planning with the rows at $u$. It keeps track of ties at each order.

Write $B(t)=\sum_\ell B_\ell t^\ell$ and $r(t)=\sum_\ell r_\ell t^\ell$, padding by zeros. Start with all actions at every state. For $h=0,\ldots,K$, solve the discounted-row MDP on the actions still present, using rows $B_0$ and rewards
\[
 R_{h,ia}=r_{h,ia}+\sum_{\ell=1}^h B_{\ell,ia}v_{h-\ell}.             \tag{7}
\]
Set $v_h$ to its optimal value and keep all tight actions. The retained sets are nested and nonempty. To check correctness, take any selector surviving order $h$. Its evaluation is analytic near zero since $d_\pi(u)>0$. Comparing coefficients in the evaluation equation shows inductively that its coefficients through order $h$ equal $v_0,\ldots,v_h$. At each order one solves the nonsingular system with matrix $I-B_{0,\pi}$. Each deleted row has positive first nonzero gap at its deletion order for every final selector. Every row still present after order $K$ has zero gap through order $K$. Multiplying by the determinant preserves these zeros. The restricted numerator has degree at most $K$, so it vanishes identically, including before substitution by (6).

Choose any final selector $\pi$. Find a small positive $t$ for which the model remains in the desired open set and every deleted row still has positive gap. Only the rows of this one policy are tested. For example, in a polynomial $t^j(c+\sum_{i>0}c_i t^i)$ with $c\ne0$, taking
\[
  0<t\le\frac{|c|}{2(|c|+\sum_{i>0}|c_i|)}
\]
preserves its initial sign. Use this for the deleted rows and for a strict box of admissible displacements. At that model, the entire optimal action set is exactly the set of survivors. Every selector from those actions has the same evaluated vector throughout $\Theta$. This is the witness property needed in (5). It requires no estimate on the separation between optimality regions of other policies.

For the cost of (7), avoid multiplying the height bound of an LP output by itself at successive iterations. After each solve use any surviving selector and **recompute** its series through the current order from the input polynomial matrix. For instance, with $d(t)=d_0+\sum_{i>0}d_i t^i$, truncate
\[
     \frac{b(t)}{d_0}\sum_{j=0}^h
     \left(-\frac{d(t)-d_0}{d_0}\right)^j
\]
modulo $t^{h+1}$. This uses powers of polynomial order and a common denominator, with polynomial coefficient bit lengths on rational data. Values can be so recomputed for all lower orders using the same current selector. The coefficients in (4) can be obtained by interpolation on a tensor grid of consecutive integers using determinants, or by polynomial matrix arithmetic. A determinant of order $n$ involves at most $n!$ products of degree $n$ in its entries. Clearing input denominators together and bounding the sums of absolute coefficients of products gives polynomial log height. Interpolation uses polynomial-size grids and inverses of explicit Vandermonde matrices, also of polynomial log height. Coefficient arithmetic along (6) and (7) has the same bounds. This controls the rational case, in particular the test for one common policy starting at the midpoint of the box.

## 4. Enumeration with a matching lower certificate

For the algorithms take $\Theta=[0,1]^p$ after an affine change of variables. The same tests work with any subset of the faces omitted if the entire interior is present, using only interior centers. All complexity claims for families use rational coefficients supplied as integer numerator and positive denominator scalars. Their sizes enter the bit bounds alone. The enumeration outputs exact algebraic descriptions of the witness models. Requiring a rational point in a narrow open interval by a bounded number of field operations would be a different requirement.

Start with the empty list. Given representatives $\pi_1,\ldots,\pi_q$, test the open condition
\[
 x\in (0,1)^p,\qquad
 \bigwedge_{j=1}^q\bigvee_{i,a} G^{\pi_j}_{ia}(x)<0.                   \tag{8}
\]
If empty, stop. Relative closedness covers the boundary too. Otherwise take an interior box of positive radius in (8) and its center $u$. Use §3 within this box to obtain the next representative and witness. No old representative is optimal at the new witness. Every policy optimal there is equivalent to the new representative. So it belongs to a different class from each old one, which proves the claimed pairwise incompatibility. The algorithm must stop by finiteness. Each iteration gives one indispensable policy and one additional lower-bound witness. In particular it never searches all stationary policies to certify exhaustion.

Here are details about exact arithmetic. They matter for the stronger cost claim. In particular, a bit-polynomial solver at a sample point would not by itself give the stated step count.

**Choosing an algebraic center.** Use fixed-variable quantifier elimination as in [Basu, Theorem 2.18](https://www.math.purdue.edu/~sbasu/raag_survey2011_final.pdf#page=13). With a fixed total number of variables, its operation count in the coefficient ring and its output degrees are polynomial in the number and degrees of the polynomials. On integer coefficients it also bounds intermediate integer bit sizes polynomially. Clear denominators positively first. This applies to arbitrary Boolean combinations here. If (8) is nonempty, maximize $\delta$ over $0\le\delta\le1$, $u\in[0,1]^p$ subject to
\[
  \forall x,\quad \|x-u\|_\infty<\delta\ \Longrightarrow\ x\text{ satisfies (8)}.
\]
This feasible set is closed since a violation from a point strictly inside an open box persists under small changes to the box. It is compact with positive maximum. Among maximizers take lexicographically least $u$. A formula with a fixed number of variables defines this unique tuple by comparison to a second feasible tuple. Eliminate to each coordinate separately. Some nonzero output polynomial vanishes at that coordinate, since otherwise its singleton formula would be locally constant. Identify one by another exact truth test. Keep the tuple definition as well as these univariate equations.

**Scalar simulation.** Let $\alpha$ denote the tuple, and $f_j$ the equations just found. Divide by the leading coefficients. Work in the tensor product of the univariate quotient algebras over the rationals, with each variable reduced modulo its own monic $f_j$. Its power basis has size $N=\prod_j\deg f_j$, polynomial for fixed $p$. The polynomials need not be irreducible. Evaluation at the selected tuple is a ring homomorphism. Represent a scalar by a pair of elements $U,V$ denoting $U(\alpha)/V(\alpha)$, with $V(\alpha)>0$. Use cross multiplication and swap with sign adjustment for division by a nonzero scalar. Never invert an element of a possibly reducible quotient. Comparisons reduce to polynomial signs at the uniquely defined tuple, by the same quantifier elimination with a fixed number of variables. The selected parameters in (6) can be expressed by these pairs too, for example by taking the above sign bounds and a displacement below $\min(\delta,1)/2$.

**Height check for the LP calls.** We detail why the stronger arithmetic bound of [OpenAI, §§3.4 and 5](https://mathcommunity.github.io/oai-math-revised/papers/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf#page=13) survives this simulation. Let the size measure for the rest of this section be the bit length of the original data plus $q+1$. Each iteration regenerates (8) using just the original polynomials and policy indices. Previously chosen algebraic numbers never enter the next center computation.

* The structure constants for multiplication in the power basis have a common denominator and polynomial log height. For each of a fixed number of variables it suffices to reduce powers below twice the defining degree by the monic recurrence. At each step a common denominator acquires at most one further factor of the defining leading integer coefficient, and the numerator bound grows by at most the sum of absolute integer coefficients, including that leading coefficient. Take tensor products. The resulting table has polynomial size and bit bounds.
* For a coefficient vector use a common denominator and measure the logarithm of the largest absolute numerator or denominator, with a floor of one before taking logs. On adding or multiplying, the height is bounded by the sum of input heights plus a fixed polynomial overhead from the table and the number of terms. The same estimate applies to pairs using one common rational denominator for both vectors. Thus polynomial-size formulas preserve the bound. For example, one can implement each pair operation with integer coefficient arrays, using the same table denominator to scale both members of the result. The pair's common rational denominator then cancels.
* For linear algebra, first clear pair denominators within the given matrix as in §3.4 of the LP paper. Use its ring determinant routine, including the factorial scaling of Newton's identities, on the numerator matrix. For a homogeneous degree $j$ product in the entries, use the common input denominator to power $j$ and the structure table denominator to power $j-1$. Matrix powers, traces and the scaled recurrence can keep this alignment, treating integer multipliers as integers. In a coefficient bound each product of two positive degrees incurs at most the table factor times $N^2$. A length-$j$ matrix product contributes at most $n^{j-1}$ summands per entry for dimension $n$. The scaled recurrence adds at most $n$ terms per order, with factors bounded by $n!$. Expanding through order $n$ therefore still gives polynomial log height, also for partial sums. This permits ranks by bordered minors and exact solves by determinants without a chain of unreduced elimination fractions.
* One must also control the **numerical value of the exponents** in [the LP paper's power comparisons on p. 22](https://mathcommunity.github.io/oai-math-revised/papers/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf#page=22). Any nonzero value of a polynomial-height numerator vector at $\alpha$ has absolute log magnitude bounded polynomially. Indeed, its multiplication matrix has polynomial order and height. Its characteristic polynomial vanishes at that value by evaluation of the matrix identity on the unit. Clear denominators, remove zero roots and use the elementary leading-coefficient bound on roots and reciprocals. The same bound follows for nonzero ratios. In particular it applies to the nonzero minors used by the LP algorithm. In the proxy search the powers of two stop by twice the absolute logarithm, or one if larger. In the branch using true powers, the paper's cutoff $T$ is reached by some absolute logarithm, so even the $2T^2$ bound on the comparison exponents is polynomial in our size measure. Thus the binary powering used there has polynomial-height intermediates. The number of squarings is bounded separately by the paper's structural step bound.
* The LP program uses the original scalar matrix and short discrete data afresh in these queries. Bases during witness recovery come from the original matrix and coordinate restrictions. As in its §3.4, there are only bounded successive layers of scalar linear algebra and polynomial-size formulas, with the power tests just accounted for. The work on short explicit strings is unchanged. Each invocation in (7) uses recomputed series, so the number of orders does not compound this height argument.

These details use the LP algorithm over the real numbers with exact simulation of its scalar branch decisions. They do not infer a bound on algebraic heights from a rational-input guarantee in isolation. Every simulated scalar operation takes polynomially many rational arithmetic operations and comparisons in the structural dimensions and $q+1$, using the fixed-variable bound also for sign tests. Its rational intermediates have polynomial bit length in the size measure. This proves the incremental bound and a matching certificate at termination.

## 5. Arbitrarily many shared reward perturbations

Keep $p$ fixed and allow
\[
  r_{ia}(x,z)=r^0_{ia}(x)+\sum_{\ell=1}^b z_\ell r^\ell_{ia}(x),
  \qquad x\in[0,1]^p,\quad |z_\ell|\le\rho.                         \tag{9}
\]
The transition rows depend only on $x$. The number $b$ is input. The same $z$ affects every row. The question here asks for one policy optimal **pointwise** in all models, a stronger requirement than maximizing a worst-case value. We compute all radii for which one exists, including the endpoint, and a policy for them all when the set is nonempty.

Use (6) at the center of the base box and append $z_\ell(t)=t^{\ell(K+1)}$. Since the gaps in (4) are affine in $z$, the translated base polynomials now occupy disjoint blocks of $K+1$ coefficients. This substitution is injective on the required polynomial space. Use (7) through order $(b+1)(K+1)-1$. The resulting selector $\pi$ is optimal on the curve for all small positive $t$. For every $\rho>0$ that curve is eventually inside (9). Any common optimal policy must be optimal there, hence equivalent to $\pi$ by the coefficient test. This applies to arbitrarily small positive radii, with exactly the same selector.

The same $\pi$ also suffices for testing radius zero. The first $K+1$ orders agree exactly with the nominal calculation. Thus it is a nominal witness selector as in §3, even if later orders broke nominal ties. If some policy is nominally optimal throughout, $\pi$ is equivalent to it on the nominal box. Consequently the following one-selector test is exact at **every** radius. Write
\[
 G^\pi_{ia}(x,z)=g_{ia}(x)+\sum_{\ell=1}^b c_{ia\ell}(x)z_\ell,
 \qquad w_{ia}(x)=\sum_{\ell=1}^b|c_{ia\ell}(x)|.
\]
The required inequalities are $g_{ia}\ge\rho w_{ia}$ everywhere. Sufficiency is the triangle inequality. Necessity follows by choosing $z_\ell=-\rho\operatorname{sign}(c_{ia\ell})$ for a single offending row at a single point. Shared perturbations pose no obstacle since failure of that one constraint suffices.

If a nominal inequality fails, no radius works. Otherwise the feasible radii are the closed nonnegative interval with upper endpoint
\[
  \rho_*=\inf_{i,a,x:\ w_{ia}(x)>0}\frac{g_{ia}(x)}{w_{ia}(x)},         \tag{10}
\]
with $+\infty$ for no ratios. A finite endpoint works even if no ratio attains the infimum. Ties with nonzero sensitivity force $\rho_*=0$. Identically neutral ties have no such effect.

For the computation, enumerate the realizable sign patterns for each row's $b$ coefficients by growing prefixes and testing each of three extensions by fixed-variable quantifier elimination. At each prefix length the number realized is polynomial in $b,H$ for fixed $p$, by the sign-condition bounds in [Basu, Theorem 2.15](https://www.math.purdue.edu/~sbasu/raag_survey2011_final.pdf#page=11) applied in the whole space. This bound includes patterns with zeros. On each pattern replace the absolute values by signed polynomials. Eliminate $x$ in the finite disjunction of violation tests, leaving a formula in $\rho$. This uses polynomially many operations independent of coefficient bit lengths. A finite endpoint is specified exactly by its singleton formula, for example by feasibility and nonexistence of a larger feasible radius. This construction does not need real root extraction as a scalar operation.

A one-state check illustrates why the test must retain ties. Take discount $1/2$ and actions paying $0$ and $-(x^2+1)+xz_1$ for $0\le x\le1$. The first is optimal throughout exactly up to radius $2$. Alter the second nominal reward to $-x^2$. At zero the perturbation coefficient also vanishes, yet the radius is zero because the ratios approach zero as $x$ decreases. In both cases the second action cannot work throughout, even nominally.

## 6. An exponential family with one parameter

We describe a family with exactly $2^h$ necessary entries and a number of states linear in $h$. Three chains have values $U_i,V_i,D_i$, starting at $U_0=t$, $V_0=0$, $D_0=1$ with $t\in[0,1]$. Recursively put
\[
 D_{i+1}=D_i/8,\quad U_{i+1}=(U_i+V_i+D_i)/4,\quad
 V_{i+1}=\max\{U_i/2,\ V_i/2+D_i/4\}.                                 \tag{11}
\]
For a discounted MDP take $\gamma=7/8$. The coefficients in each row are discounted transition masses. Divide by $\gamma$ and send the remaining probability to a zero sink. At layer zero pay the displayed rewards and move to that sink. Higher layers pay zero. Only the reward at $U_0$ varies. All numerical constants in the transition rules have bounded encoding lengths.

Set $x_i=(U_i-V_i)/D_i$. The first action at $V_{i+1}$ wins for $x_i>1/2$ and the second for $x_i<1/2$. Subtraction gives
\[
 x_{i+1}=\min\{2x_i,2-2x_i\}.
\]
For any word of $h$ strict choices, start at $x_h=1/2$ and successively use $y\mapsto y/2$ or $y\mapsto1-y/2$ backwards. Each preimage lies strictly on the requested side. Each word therefore occurs with unique maximizing choices. The $2^h$ witnesses are pairwise incompatible. There are only $2^h$ stationary deterministic selectors.

For a reachability interpretation use exactly the masses in (11) as probabilities, sending the remainder to failure. Interpret $D_0,V_0$ as success and failure, and from $U_0$ go to success with probability $t$, otherwise to failure. The graph has no cycles before absorption. It has constant support for $0<t<1$, which contains every witness. A single initial state can put positive probability on starting directly at each $V_j$, $1\le j\le h$, by a chain of fair coins with a forced final choice. The initial randomization is parameter independent. Optimality from that start requires optimality conditional on each such direct start, each of positive probability. Even an adaptive rule cannot cover two different words, since the direct-start prefix has the same law in both models. This proves the same exponential result for one parameter occurring in just one binary transition. It complements [Winkler, Junges, Pérez and Katoen, Definition 16, Theorem 17 and the many-parameter lower bound](https://arxiv.org/pdf/1904.01503#page=7) on optimal scheduler sets for reachability.

## 7. Scope

The fixed-input answer is a credited literature result. The minimum-list theorem, the simultaneous radius calculation and the constructions address additional requirements. For comparison, [Tasdighi Kalat, Sankaranarayanan and Trivedi, Theorem 2](https://home.cs.colorado.edu/~srirams/papers/discount-factor-elicitation-qest24.pdf#page=9) determine the optimality intervals of a supplied policy as the discount varies. A prescribed policy, a shortest covering family and the list of all policies ever optimal can be very different outputs. Section 6 explains why the enumeration bound counts the outputs already produced. No polynomial bound solely in the model dimensions holds for printing the full list.

The formal results concern Bellman comparison, the LP certificate and extraction, polynomial policy identities, separation of witnesses, covering families and the quantitative examples. The external strongly polynomial LP and real algebraic algorithms are inputs from the literature. The step and height analysis, the generic curve algorithm and the stochastic interpretation are mathematical arguments in this manuscript.
