# How many rewards are needed, and what does using one cost?

**Independent submission · Human review pending**

For explicitly listed policies, deciding whether a given number of reward coordinates suffices is **NP-complete at every fixed budget of two or more coordinates**, for threshold acceptance, Pareto acceptance and exact product orders. The number of states and the size of the menu may grow. Dominance is evaluated within the menu. Deterministic policies in a deterministic two-action chain suffice. In the order problem this remains true for a sequence of two-element levels whose abstract order dimension is at most two.

For a single scalar reward and worst-case tie breaking there is an exact loss formula. Compare the best utility overall with the best guaranteed utility at a vertex of the occupancy polytope. With \(k\) normalized objectives and a max-min preference the sharp loss is \(1-1/k\). Without scale restrictions even a fixed level of lower-tail risk aversion can give unbounded loss. For the modal rewards of Skalse and Abate the loss in **one fixed environment** is zero.

## 1. Which questions are being answered?

[Miura, 2023, §§2–4](https://arxiv.org/pdf/2307.12184v1#page=2) uses finite lists of acceptable and unacceptable stationary policies. The paper studies threshold realization, observes that its dimension bound need not be minimal, and proposes studying algorithms, complexity, Pareto sets and more general orderings. [Skalse and Abate, UAI 2023, §7](https://proceedings.mlr.press/v216/skalse23a/skalse23a.pdf#page=8) ask how costly scalar approximation can be. We answer the catalogue's quantitative formulations. The precise Pareto comparison set, order convention and regret criterion matter.

Use a finite discounted Markov control problem with \(0\le\gamma<1\), fixed initial state, and unrestricted real state-action rewards. A policy \(\pi\) has occupancy \(x_\pi\) with coordinates \(\mathbb E_\pi\sum_{t\ge0}\gamma^t\mathbf1_{\{s_t=s,a_t=a\}}\). A vector reward gives scores \(R x_\pi\), one row per coordinate. Positive common normalization of all occupancies does not affect realizability.

For complexity the model and listed stationary policies are given explicitly as rationals in binary. Threshold and Pareto inputs label the supplied menu \(G\sqcup B\). There is no constraint on unlisted policies. Threshold acceptance means passing **every** lower bound. Strict Pareto dominance \(u\succ v\) means \(u\ge v\) componentwise and \(u\ne v\). Pareto acceptance means precisely the nondominated policies in the menu. The general order input specifies the desired dominance relation for every pair. We treat both a weak product relation and the strict relation just defined. In the latter, a noncomparison can permit a tie. An actual indifference requirement can also be imposed by equalities.

The minimum \(d^*\) is over positive integer dimensions, with infinity for impossibility. Duplicating rows preserves the specifications, so a minimum at most \(d\) is equivalent to feasibility in dimension \(d\). The catalogue assumes \(\operatorname{conv}(x_G)\cap x_B=\varnothing\). Miura calls mere disjointness of \(x_G,x_B\) consistency and proves the stronger hull condition for threshold feasibility. Our hard instances meet the stronger condition.

For scalar loss we treat both a finite menu and **all** stationary randomized policies. In the latter setting the optimization ranges over a continuum. Section 5 also explains why specifying an exact finite winning set against this continuum would change the dimension question.

## 2. Upper bounds and the source of hardness

**Proposition 1.** At dimension one the three decision problems are in P. With a dimension supplied in binary they are in NP. Threshold feasibility has the exact combinatorial formula
\[
 d^*=\min\left\{d\ge1:B=\bigcup_{j=1}^d B_j,\quad
        \operatorname{conv}(x_{B_j})\cap\operatorname{conv}(x_G)=\varnothing
                    \ \text{for all }j\right\}.
\]

Each row excludes a subset of the bad policies and separates its hull from the good hull. Conversely disjoint finite hulls admit strict separation, which gives that row. Empty sets give no constraint on the empty side. This is the polyhedral separation problem in Miura. The threshold hardness below is also a direct application of classical results on intersections of halfspaces. See [Megiddo, 1988, Proposition 2](https://theory.stanford.edu/~megiddo/pdf/polysep.pdf#page=3) and [Blum and Rivest, Boolean confinement](https://papers.neurips.cc/paper_files/paper/1988/file/3def184ad8f4755ff269862ea77393dd-Paper.pdf#page=5). Finite strict margins allow switching the weak boundary convention by moving a threshold.

Compute the occupancy of each input policy by solving rational linear equations. The discounted flow matrix is invertible and the rational solutions have polynomial bit length by determinant bounds. At one dimension use linear feasibility. The Pareto winners must tie at the maximum, and all bad policies must lie strictly below it. A nonempty menu with no winners is impossible. Scalar orders require equalities for ties and strict inequalities for comparisons. For weak product comparisons a required incomparable pair makes scalar realization impossible. A complete transitive ranking with prescribed indifferences, even in the product model, can always be scalarized if realizable, by summing its rows. Thus the hardness for **general** orders uses noncomparisons.

For a general budget and a menu of \(m\) policies it suffices to retain at most \(\max(1,m^2)\) rows. For thresholds keep one witness per rejection, or one row if there are none. For the other tasks keep a row witnessing every ordered pair for which one score is strictly greater in some coordinate. This preserves equalities, incomparabilities and strict dominance. Now guess all coordinatewise pair signs or threshold signs. Check the specified relation or winner set, and check the guessed signs by rational linear feasibility. Rescale to replace all strict margins by margins of at least one. The constraints before rescaling are homogeneous in the score coefficients and thresholds. This proves NP membership, including under the hull promise, and yields a finite exact algorithm by enumeration, including detection of impossibility.

**A common construction.** Any list of Boolean points in \(p\) dimensions can be represented by deterministic policies. Visit states \(1,\ldots,p\) in order, then enter a common absorbing state. Use discount \(1/2\), and at state \(i\) take the action encoded by bit \(i\). Use the same final action for every policy. Each score on this list is a constant plus a linear form in the bits, whose coefficient is the discounted difference of the two action rewards. Conversely any coefficients are available by multiplying by the inverse discount powers, with polynomial bit length for rational coefficients of polynomial size. A common constant can be absorbed in a threshold and disappears in pairwise comparisons. The map to occupancies is affine and injective. Every distinct Boolean point is a vertex of the hull of any such list containing it.

Let \(\mathcal H=(V,\mathcal E)\) be a finite hypergraph with at least one edge, all edges of size at least two. A coloring is proper if no edge is monochromatic. Testing proper \(d\)-colorability is NP-hard at every fixed \(d\ge2\), even with edge sizes at most four. For two colors reduce from 3-SAT. Make a vertex for each literal and a distinguished vertex for false. Put a two-element edge between a variable and its negation. For every clause use the set of its literals together with the false vertex as an edge. Opposite literals receive opposite colors. The clause edge is nonmonochromatic exactly when some literal has color different from false. For \(d>2\) attach a clique of \(d-2\) new vertices joined to every original vertex by two-element edges. Only two colors remain for the original instance.

For convenience, after this construction attach a distinct private neighbor to every vertex by a two-element edge. This changes no chromatic number of two or more, and every vertex now lies on a two-element edge. Write \(e_i\) for a unit vector and \(x_E=\sum_{i\in E}e_i\). Let \(r_i\in\mathbb R^d\) be the score difference associated with bit \(i\), so that \(x_E\) has score \(\sum_{i\in E}r_i\) relative to the origin.

## 3. Two different acceptance rules

**Theorem 2.** From this hypergraph one can construct, in polynomial time, a threshold instance and a Pareto instance each with \(d^*=\chi(\mathcal H)\). Both use the two-action chain. Thus both menu decision problems are NP-complete at every fixed budget \(d\ge2\).

**Threshold.** Take the origin and all \(x_E\) as good, all \(e_i\) as bad. Color vertex \(i\) by a coordinate on which it fails. Since the origin passes, each failure is a strictly negative difference and lies strictly below the shifted threshold. If all vertices of an edge failed on the same coordinate then their sum would fail it too, a contradiction. Conversely give each vertex score \(-1\) at its color and \(p+1\) at every other coordinate, where \(p\) is the number of vertices. Use zero thresholds. Every edge has a vertex of a different color from each fixed coordinate, so its sum passes.

**Pareto.** Now the origin and all \(e_i\) are good. For each \(E\) list as bad both \(x_E\) and every \(x_E+e_j\) with \(j\notin E\). These translations stay Boolean. Remove duplicate points.

Suppose first that these are exactly the desired winners. Every \(r_i\) is nonzero. If \(r_i=0\), choose a two-element edge \(\{i,j\}\). Its bad point ties the good point \(e_j\) in every coordinate, which is impossible. Since \(e_i\) is nondominated in the presence of the origin, its vector must be positive in some coordinate. Color it by one such coordinate.

If an edge is all positive in coordinate \(c\), let \(m\) be the largest value in that coordinate among the good points. Choose a good maximizer. It is not the origin since \(m>0\). If it is in the edge, then \(x_E\) has value strictly greater than \(m\) by the other positive terms. Otherwise \(x_E+e_j\) at that maximizing vertex \(j\) has value strictly greater than \(m\). Either case is impossible. In a finite list every dominated point is dominated by a maximal one. In particular the maximum of any coordinate is attained at a good point. This proves the coloring constraint. The translations are essential to the argument when a maximizer lies elsewhere.

Conversely assign each \(r_i\) value \(1\) at its color and \(-(p+1)\) elsewhere. At least two colors are available. These points and the origin are mutually incomparable or tied. Each edge has a strictly negative sum in **every** coordinate. Thus the origin dominates its edge point and \(e_j\) dominates the corresponding translate. A bad point cannot eliminate a good one by transitivity. This proves the claimed equality. ∎

The hull condition by itself gives no assurance of Pareto feasibility. In one dimension of occupancy variation, consider a good midpoint and two bad endpoints, as for three policies on a two-action simplex. The good hull contains neither endpoint, but the midpoint would have to dominate both strictly. Its score is their average, precluding that outcome in every dimension.

## 4. Exact policy orders

**Theorem 3.** For a prescribed order on an explicit list with scores linear in the given occupancies, deciding \(d^*\le d\) is NP-complete for every fixed \(d\ge2\), including orders of width two. This holds for both the weak and strict conventions of §1.

Use the same bit coefficients, but put each test in its own two-point level. Add one extra bit per level as a common tag for both points in that level, absent elsewhere. For vertex \(i\) the level consists of the tagged origin and tagged \(e_i\), which must be incomparable. Under just the strict comparison convention we require that neither strictly dominate the other. For edge \(E\) take the tagged origin and tagged \(x_E\). Require that the former strictly dominate the latter. Order every pair from different levels strictly according to the level index. These are ordinal sums of two-element orders. Two ordinary linear extensions, reversing every incomparable level between them, realize this abstract order.

Subtracting the tag cancels it in the comparison at each level. No \(r_i\) can be zero even under the strict convention. Otherwise the strict constraint for a two-element edge \(\{i,j\}\) would make \(r_j\le0\) and nonzero, contradicting the vertex test. Thus every \(r_i\) has a positive entry. An all-positive coordinate on any edge would violate its required comparison. This yields a coloring.

In the other direction use the Pareto scores of Theorem 2. Each vertex has both signs, and each edge sum is strictly negative in all coordinates. Give tag \(\ell\) the constant vector with every coordinate \(4(p+1)^2\ell\), making every interlevel comparison strict in all coordinates. This realizes exactly the requested relation. The dimension is again the chromatic number. The argument also works if incomparability is required to be an actual two-way tradeoff. ∎

The obstruction is the requirement that all scores be **linear in the given occupancies**. With unconstrained point assignments, dimension two is classically tractable and the general fixed-budget NP-completeness result starts at three. See [Yannakakis, 1982](https://epubs.siam.org/doi/10.1137/0603036) and [Felsner, Mustaţă and Pergel](https://arxiv.org/abs/1501.01147). The order construction above makes those two abstract extensions insufficient unless the common coefficients also pass the tests.

## 5. If all randomized policies are compared

Let \(X\) be the occupancy set of all stationary randomized policies in the given finite MDP. It is a polytope described by
\[
 x(s,a)\ge0,\qquad
 \sum_a x(s,a)=\mathbf1_{\{s=s_0\}}+
       \gamma\sum_{s',a'}P(s\mid s',a')x(s',a').
\]
Every policy satisfies the equations. Conversely normalize each nonzero state's row of \(x\) to action probabilities, choosing actions at zero-mass states arbitrarily. Uniqueness of the discounted state flow under this policy recovers \(x\). The total mass is \(1/(1-\gamma)\), so the polytope is bounded.

Its vertices are exactly the distinct deterministic stationary occupancies. Each deterministic occupancy is exposed by charging a strictly negative reward for any departure from that policy and zero for following it. At zero cost the occupancy must be the given one by uniqueness of the flow. Conversely expose any vertex by a linear functional and use the deterministic optimal policy obtained from discounted Bellman optimality. Thus every vertex is generated by such a policy. These are standard occupancy facts.

**Proposition 4.** Suppose the desired winning set is finite and nonempty and is to be exact against **all** stationary randomized policies, including policies not listed. For either acceptance rule it must be a singleton. Its occupancy \(x\) must determine a unique policy. For thresholds the exact minimum is \(1+\dim F\), where \(F\) is the minimal face of \(X\) containing \(x\). For Pareto acceptance it is necessary that \(x\) be a vertex, and then one dimension suffices.

For thresholds the winning occupancy set is convex, hence finite only if it is a singleton. For Pareto acceptance consider the maximizers of \(w^\top R x\) for strictly positive weights \(w\). These sets consist entirely of Pareto winners and are convex, hence must each be singletons. A unique maximizing vertex in a polytope remains the unique maximizer in a neighborhood of the weight, by the finite set of competing vertices. The positive weights form a connected set, so all choose the same vertex \(x\). Taking limits toward each coordinate shows that \(x\) maximizes every coordinate. A point with a different score is dominated by \(x\). An equal-score point would also maximize every positive combination. Thus \(x\) is the only winning occupancy. Exposing such a vertex suffices for Pareto acceptance. A nonempty fiber of either kind has fixed probabilities at all positive-mass states and arbitrary independent choices elsewhere. If finite, it must consist of just one policy.

To see the dimension for thresholds, write \(r=\dim F\). The point \(x\) is in the relative interior of \(F\). At most \(r\) active inequalities cannot isolate it inside that face when \(r>0\). Their linear restrictions to the direction space either have a nonzero common kernel or form an invertible square map, whose inverse sends the vector of ones to a nonzero feasible direction. Take a sufficiently small step, preserving all inactive constraints. When \(r=0\) at least one row is required by convention.

Conversely take \(r\) linear forms restricting to a basis of the dual of that direction space, with one more form equal to minus their sum. Add the same supporting form exposing \(F\) as a maximum to every row, using zero for the whole polytope if needed. Set each threshold at its score on \(x\). Summing forces membership in \(F\). There the individual inequalities force all form differences to vanish, hence select \(x\). This proves the formula. The minimal face is obtained by fixing the currently zero flow entries to zero, so its dimension and fiber test use ordinary linear algebra and support checks.

### Orders over the full polytope

For completeness, if an order on the continuum is given by an initial rational matrix \(R_0\) and the goal is to **compress the weak product order**, there is also a direct answer. Put \(L=\operatorname{span}(X-X)\), restrict the rows to \(L\) and let \(C\subset L^*\) be their conical hull. Let \(U=C\cap(-C)\), \(b=\dim U\), and let \(f\) be the number of extreme rays of the pointed quotient cone \(C/U\). The minimum is
\[
               \max\{1,\, f + b + \mathbf1_{\{b>0\}}\}.
\]
Every direction of \(L\) can be tested after positive rescaling by a difference of feasible occupancies, using a relative interior point. Equality of all weak comparisons means equality of the dual cones of directions, hence of the closed polyhedral row cones themselves. Generating \(C\) requires a generator over each extreme ray of the quotient. Since the quotient is pointed, only rows projecting to zero can generate the lineality. A nonzero \(b\)-space needs \(b+1\) positive generators, by the same kernel or basis argument used above. A basis and minus its sum suffice. Add a lift in \(C\) for each quotient ray, then correct the lineality component. This achieves the count. To obtain \(L\) without enumerating vertices, test which flow coordinates can be positive by linear programming. Average one witness per such coordinate to obtain a feasible point positive on this support. Thus \(L\) is the kernel of the flow equalities with forced zeros fixed. Test each negated row for membership in \(C\) by linear programming. The rows passing that test span \(U\), since a conical combination in \(U\) uses only rows with zero quotient image. Project to the quotient, discard zeros, merge positive multiples, then test whether each remaining image is in the cone of the others. These rational linear programs and basis calculations take polynomial time. Arbitrary compact descriptions of binary relations are outside this input model.

If only strict dominance is observed, the same answer holds when some strict comparison exists. Add a vanishing positive multiple of one strict direction to any weak direction. This shows the weak cone is recovered by closure of the strict cone. If there are no strict comparisons, a zero scalar realizes that strict relation.

## 6. Exact scalar loss

Let \(\Pi\) be the full stationary randomized class or a nonempty finite menu. Write \(X=\operatorname{conv}\{x_\pi:\pi\in\Pi\}\) for this section. Let \(U\) be a bounded real policy utility and \(U^*=\sup_\Pi U\). For any attained occupancy \(x\), let
\[
           w(x)=\inf\{U(\pi):x_\pi=x\}.
\]
The scalar designer can choose **any** state-action reward and the evaluator takes the worst scalar optimum. This criterion is weaker than requiring every preference to be represented, but the tie rule precludes winning merely by making every policy tie.

**Theorem 5.** The catalogue's minimax loss is exactly
\[
 \begin{aligned}
 \mathcal E_{\rm approx}
  &= \inf_c\ \sup_{\pi\in\arg\max_{\pi'} c^\top x_{\pi'}}
                             \big(U^*-U(\pi)\big)\\
  &= U^*-\max_{v\in\operatorname{vert} X} w(v).
 \end{aligned}
\]
The infimum is attained. Every exposed face contains an attained vertex with its entire fiber of tied policies. Thus no scalar can guarantee a utility greater than the largest vertex floor. Conversely expose a vertex having that floor. Every scalar optimum is in its fiber. This proves both inequalities and attainment.

For stationary policies with utilities determined by the trajectory law and \(0<\gamma<1\), the floor at a vertex is simply its policy utility. Stationary policies with the same occupancy agree at all positive-mass states, hence induce the same trajectory law from the specified start. For the full stationary class this gives
\[
          \mathcal E_{\rm approx}=
            \sup_{\pi\ {\rm stationary}}U(\pi)
                    -\max_{\pi\ {\rm stationary\ deterministic}}U(\pi).
\]
For \(\gamma=0\) the same reduction applies to utilities of the one-step return. Thus the cost here is precisely the utility advantage of randomization. On a menu of **stationary deterministic** policies the loss is zero if utility is constant on each occupancy fiber. Every such occupancy remains a vertex in the smaller hull. The restrictions matter. Two policies differing only at an unreachable state always tie and an arbitrary table utility can distinguish them. And for \(\gamma=1/2\) in one state, playing high once and then low forever is deterministic but nonstationary. Its normalized occupancy is the midpoint between always-high and always-low. On that three-policy menu, utility equal to the smaller action frequency gives loss \(1/2\).

## 7. Quantitative consequences

### Several objectives

Suppose \(U=\phi(J_1,\ldots,J_k)\) where the objectives are linear in occupancy, the full stationary policy class is available and objective vectors lie in a convex domain \(B\). For statements uniform over instances assume \(\phi\) is bounded on every finite convex hull in \(B\). Let \(Z\) be the finite set of objective vectors attained at deterministic occupancies. Then
\[
       \mathcal E_{\rm approx}
         =\sup_{x\in\operatorname{conv} Z}\phi(x)-\max_{z\in Z}\phi(z).
\]
Every finite nonempty \(Z\subset B\) can occur, by choosing an action at a single decision state and then terminating. Consequently the worst-case gap is **exactly** the supremum over \(1\le m\le k+1\), \(z_i\in B\) and probability vectors \(\lambda\), of
\[
              \phi\left(\sum_i\lambda_i z_i\right)-\max_i\phi(z_i).
\]
The restriction on \(m\) follows from Carathéodory applied to each candidate mixture. Dropping unused points can only lower the deterministic benchmark. In particular the loss vanishes uniformly precisely for quasiconvex \(\phi\).

For max-min welfare on \([0,1]^k\), put \(b=\max_{z\in Z}\min_i z_i\). Each \(z\) has coordinate sum at most \(k-1+b\), as does every mixture. Its minimum coordinate cannot exceed the average. Hence
\[
       \mathcal E_{\rm approx}\le(1-1/k)(1-b).
\]
Use \(k\) actions, each with one distinct coordinate equal to \(b\) and all others one. The uniform mixture meets this upper bound for every \(b\in[0,1]\). Setting \(b=0\) gives the sharp \(1-1/k\). Without scale restrictions the gap is unbounded for \(k\ge2\).

For normalized cardinal utility in \([0,1]\), even with two objectives and weak coordinatewise monotonicity, the overall upper bound one is attainable. Give the two actions values \((1,0),(0,1)\) and use \(\phi(x)=\min(1,2\min_i x_i)\). Each pure action receives zero, the balanced policy one. Preserving the full lexicographic order can be impossible while the best lexicographic value vector is attained by a deterministic policy, by successive maximization on faces. An ordinal rule alone supplies no numerical regret units.

### Risk

Here is a precise set of scale conventions. For a trajectory return \(X_\pi\in[0,W]\), take either
\[
 \operatorname{CVaR}^{\rm low}_\alpha(X)
     =\sup_t\left(t-\alpha^{-1}\mathbb E(t-X)_+\right),\quad 0<\alpha\le1,
   \qquad\text{or}\qquad
   U(X)=\mathbb E X-\lambda\operatorname{Var}(X),\quad \lambda\ge0 .
\]
The first quantity is the mean in the worst probability mass \(\alpha\), using the appropriate fraction at a tie. Theorem 5 gives the exact instance loss for either utility, including for the full stationary class. In addition, for a full class or menu,
\[
   \mathcal E_{\rm CVaR}\le (1-\alpha)W,\qquad
   \mathcal E_{\rm MV}\le \lambda W^2/4.
\]
To see this use the ordinary mean reward as the surrogate. At mean \(m\) the first criterion lies between \(\max(0,(m-(1-\alpha)W)/\alpha)\) and \(m\), by taking \(t=0,W\) for the lower bounds and using \((t-X)_+\ge t-X\) when \(t\ge m\). For the second use \(0\le\operatorname{Var}(X)\le m(W-m)\). Every maximum-mean policy therefore has utility within the stated amount of the best possible utility. For continuous concave increasing expected utility \(\mathbb E f(X)\) an analogous upper bound is the maximum vertical gap between \(f\) and its endpoint chord, by Jensen and the chord inequality.

**Sharpness over finite menus.** Use a forced first transition to one of \(q\) equiprobable persistent states, and two actions at each giving low or high payments. Scale each high payment after this transition to \(W(1-\gamma)/\gamma\), low to zero. A path always playing high has total \(W\). For \(p=j/q\in(0,1)\), choose \(q\) deterministic policies which play high in cyclic shifts of the same \(j\) states, low elsewhere. Each has return \(W\) times a Bernoulli variable of mean \(p\). The uniform occupancy mixture corresponds to a stationary policy independently playing high with probability \(p\) at every subsequent step. Add that one policy to the menu. Its occupancy is the average, so it adds no vertex. Its mean is \(pW\), its variance is \(W^2p(1-p)(1-\gamma)/(1+\gamma)\), and as \(\gamma\uparrow1\) its return converges in mean absolute deviation to \(pW\). Lower-tail CVaR changes by at most \(1/\alpha\) times that deviation, directly from the positive-part formula. The vertex values are unchanged. Taking rational \(p\) tending to \(1-\alpha\) for CVaR, \(p=1/2\) for mean–variance, or \(pW\) near a maximal chord gap proves sharpness as suprema for the stated menu bounds. The cases \(\alpha=1\) and \(\lambda=0\) are exactly the mean criterion.

These menu witnesses would fail if every policy in that environment were available, since always playing high would then be feasible. We next give separate witnesses with **all** stationary randomized policies available. They establish unbounded loss without a bound on return scale, even for a fixed nontrivial risk parameter. We do not assert that the preceding menu constants are the optimal uniform constants on the narrower class of unrestricted-policy instances with bounded returns.

**Mean–variance at fixed \(\lambda>0\).** From a forced initial transition, with probability \(1/2\) receive a fixed total \(W/2\). Otherwise enter the persistent state with high and low actions above. Deterministic policies have variance \(W^2/16\) and best mean \(3W/4\). The policy using a fair coin in the persistent state has mean \(W/2\) and variance \(W^2(1-\gamma)/(8(1+\gamma))\), by conditioning on the initial branch. At \(\gamma=3/5\), Theorem 5 gives
\[
         \mathcal E_{\rm MV}\ \ge\ \lambda W^2/32-W/4 .
\]
Thus the order \(\lambda W^2\) is necessary for large \(\lambda W\), and no finite uniform bound holds at fixed positive \(\lambda\) without controlling \(W\). A one-time mix of entire deterministic policies would retain the correlation between actions taken on successive visits. The stationary mix removes it.

**Lower-tail CVaR at fixed \(0<\alpha<1\).** Put \(b=1-\alpha\) and choose \(0<p<b/2\). There is one decision state. Action \(A\) succeeds with probability \(p\), returning to the decision state on failure. Action \(B\) succeeds with probability \(b\) and terminates even on failure. All successes terminate, paying \(\gamma^t\) on success following the decision at time \(t\), counted from zero. This is realizable by a reward \(1/\gamma\) in a one-step success state reached next, and zero otherwise. A failure that terminates pays zero.

Always choosing \(B\) has lower-tail CVaR zero. Always choosing \(A\) has CVaR at most \(\gamma^2\), since the chance of success on the first two attempts is at most \(2p<b\). Now use \(A\) with probability \(q\) on each visit and \(B\) otherwise. Its probability of success on one of the first two attempts is
\[
     (b-q(b-p))(1+q(1-p))
           = b + \underbrace{q p\alpha-q^2(b-p)(1-p)}_{\epsilon}.
\]

Choose \(q\in(0,1)\) small enough that \(\epsilon>0\). Then at least \(\epsilon\) mass of the worst \(\alpha\) receives at least \(\gamma\). Equivalently, plug \(t=\gamma\) into the positive-part formula. So the mixed policy's CVaR is at least \(\gamma\epsilon/\alpha\). Choose \(0<\gamma<\epsilon/\alpha\). This strictly beats both deterministic policies. For explicit constants take \(p=b/4\), \(q=\alpha/4\) and \(\gamma=\alpha b/128\). Then \(\epsilon=2\gamma\alpha+3\alpha^2 b^2/256\), so the gain over the better deterministic policy is at least \(\gamma^2\) on the unit scale. Scaling every payment by \(W\) multiplies the gap by \(W\). Thus for each fixed interior \(\alpha\), the worst-case dependence on \(W\) is linear even with all stationary policies. With no scale restriction the supremum is infinite. For any prescribed physical discount strictly between zero and one, inserting a fixed delay between attempts gives an arbitrarily small effective discount, with the success payment adjusted to give unit value on the first attempt.

**When revisits are absent.** In a model where no decision state is revisited on a trajectory, draw each state's action independently in advance. For every stationary randomized policy this produces a mixture over deterministic trajectory laws with the same law as that policy. Both risk utilities above are convex as functions of the return law. Lower-tail CVaR is a supremum of affine functions of the law, and the mean–variance penalty has a positive squared-mean term plus affine terms. Some deterministic policy therefore does at least as well. For the full stationary class the scalar loss then vanishes.

### Modal objectives

For the modal reward in [Skalse and Abate, Definition 7 and Theorem 3](https://proceedings.mlr.press/v216/skalse23a/skalse23a.pdf#page=6), fixing the transition function \(\tau\) gives a scalar reward \(R^\diamond_\tau(s,a)\) immediately. Thus the exact loss is zero. A single reward required to work across environments is a different quantifier order. For instance, two kernels may agree on all reachable states but differ on an unreachable one. Let the modal task use that difference to select opposite preferred actions in a single initial decision, paying one for the selected action and zero otherwise. Every fixed scalar reward induces the same optimum set in both environments. Its worst-tie loss in at least one environment is one, sharp on this normalized range.

## 8. Interpretation

The counting and approximation questions measure different properties. An arbitrarily high reward dimension may be necessary to select **exactly** a specified set of deterministic policies. Yet when only the best utility matters, a single scalar can expose a chosen deterministic occupancy. Loss arises when mixtures have higher utility than any such occupancy or when different policies in an exposed fiber have different utilities. The dependence on available policies and the tie convention is therefore substantive.
