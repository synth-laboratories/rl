# FRL-607 · The action exponent in locally observable partial monitoring

## 1. Result and quantifiers

There is a uniform \(O(m\sqrt{kn\log k})\) bound. Its exponent of \(k\) is optimal if the dependence on \(m\) is linear. A family of games forces the product of the outcome penalty and the cost of identifying one of many arms. With \(m\) fixed, the answer as \(k\) varies is different.

Write \(M(k,m,n)\) for the supremum in the question. The loss row of action \(a\) is \(x_a\in[0,1]^m\). Its deterministic feedback is \(F_a(y)\) at outcome \(y\). For a law \(v\) on outcomes, \(S_av\) is the law of that symbol. Cells are the regions of the probability simplex where an action minimizes expected loss. Every cell has full relative dimension, the rows are distinct and two cells are neighbors if their intersection has dimension \(m-2\). On every such edge \(ab\), \(x_b-x_a\) is a sum of functions of \(F_a\) and \(F_b\). These are the nondegeneracy and local observability hypotheses in the [frozen source, pp. 3–4](https://arxiv.org/pdf/1907.05772v2#page=4). We use \(m\) for the outcome count called \(d\) there. The adversary fixes a sequence before the learner plays. Regret is expected total loss minus the loss of its best fixed action. Throughout, \(k,m\ge2\), \(n\ge1\) are integers. Logarithms are natural unless a base is indicated.

**Theorem 1.** For all such triples,
\[
 M(k,m,n)\le \min\{n,\,64m\sqrt{kn\log k}\}.                 \tag{1}
\]
The learner can use a one-round convex program and a vector of \(k\) forecast probabilities. For a fixed \(m\) there are bounds
\[
 c\sqrt n \ \le M(k,m,n) \le C_m\sqrt n                    \tag{2}
\]
uniformly in \(k\), with \(c>0\) absolute. We give an explicit, large \(C_m\).

**Theorem 2.** For sufficiently large \(k\) and every \(m\ge\exp(Ck)\),
\[
 M(k,m,n)\ge c\min\{n,m\sqrt{kn}\}.                         \tag{3}
\]
Moreover for each fixed \(\epsilon>0\) there are constants \(c_\epsilon>0,B_\epsilon<\infty\) such that for all sufficiently large \(k\), all \(m\ge k^{2+\epsilon}\) and all horizons,
\[
 M(k,m,n)\ge c_\epsilon\min\{n,m\sqrt{kn}/(\log k)^{B_\epsilon}\}.   \tag{4}
\]
In particular, with a linear outcome factor the smallest uniform action power up to logarithms is \(1/2\). Even a proposed exponent below \(1/2\) multiplied by any fixed powers of \(\log(kmn)\) fails. One can take \(m=\lceil k^{2+\epsilon}\rceil\) and \(n=m^2 k\) in (4), so logarithms of the other parameters cannot hide the difference in powers. Neither of the rates in the question that omit the outcome factor can hold independently of \(m\).

This answers the uniform power question. It leaves a logarithm in (1) versus (3), and the full three-parameter order between (2) and (4) open. In particular (3) has a range of outcome counts. Extending that expression to all triples would contradict (2).

The discussion in the [frozen v2, §7 on page 15](https://arxiv.org/pdf/1907.05772v2#page=15) already gives separate \(\sqrt{kn}\) and \(m\sqrt n\) examples and speculates about \(km\sqrt n\). The locator in the catalogue says §5. The relevant statements for the upper rate there include Table 2, Proposition 11 and Lemma 13. In our proof the main steps are a bound on squared changes along a simple path and an example that prevents information about one alternative from leaking through any other action.

## 2. A comparison of two laws

For all adjacent \(a,b\), set \(\Delta=x_b-x_a\). We have
\[
 |\Delta\cdot(w-v)|\le\|\Delta\|_1(d_a+d_b),
 \qquad d_c=\|S_c w-S_c v\|_1.                             \tag{5}
\]
Indeed, make a bipartite graph with a separate copy of each action's symbols. Each outcome is an edge between its two symbols, labeled \(\Delta_y\). By local observability the labels are differences of vertex potentials, reversing the sign on one side. Subtract one constant from all potentials in each connected component so a selected vertex has value zero. Along a simple path from that vertex, each label occurs at most once when indexed by outcome. Every potential thus has magnitude at most \(\sum_y|\Delta_y|\). Integrating this representation gives (5). In particular the bound shrinks on short edges. A uniform bound by the number of symbols alone would lose this feature.

We also use the descent property. If a nonzero nonnegative vector \(u\) assigns action \(a\) strictly greater loss than some action, there is a neighbor \(b\) with \((x_b-x_a)\cdot u<0\). Normalize \(u\) to a probability law. A full-dimensional cell is the intersection of its facet half-spaces inside the affine hull. Every facet comes from a simplex inequality or from a defining comparison with another action. The law satisfies the former. A violated comparison facet gives the desired neighbor, since on the whole facet both actions minimize. This is the geometric fact behind the earlier tree argument in [Lattimore and Szepesvári, Lemmas 13 and 22–24](https://proceedings.mlr.press/v99/lattimore19a/lattimore19a.pdf).

Let \(o\) minimize \(x_a\cdot v\) and \(i\) minimize \(x_a\cdot w\). Put
\[
 g_a=(x_a-x_o)\cdot v,\qquad e_a=(x_a-x_i)\cdot w,\qquad r=e_o .
\]
Both arrays are nonnegative. For every \(z>0\),
\[
 \boxed{\displaystyle\frac{r^2}{z+r}\le
       144 m^2 \sum_b\frac{d_b^2}{z+g_b}.}                 \tag{6}
\]
The denominators charge the price of playing the action supplying the information. They matter even when the signal distances are tiny.

Suppose \(r>0\). Set \(\alpha=r/(8m)\), \(W_a=\sum_y(1-x_{ay})^2\), and let
\[
 P_a=-e_a+\alpha W_a .
\]
Start at \(o\). Stop as soon as \(e_a\le r/2\) or \(g_a\ge r\). Otherwise use the nonnegative objective \(w+2\alpha(\mathbf 1-x_a)\). Action \(i\) beats \(a\) for this objective because the correction to the difference in expected loss is at most \(2\alpha m=r/4\). Move to a neighbor \(b\) that strictly improves the objective. Expansion of the square gives
\[
 P_b-P_a=-(x_b-x_a)\cdot[w+2\alpha(\mathbf 1-x_a)]
               +\alpha\|x_b-x_a\|_2^2
            >\alpha\|x_b-x_a\|_2^2.                       \tag{7}
\]
So the path is simple and terminates. Its endpoint \(f\) satisfies \(e_f\le r+\alpha m\). Summing (7) and using \(0\le W\le m\) gives
\[
 \sum_{ab\ {\rm on\ path}}\|x_b-x_a\|_1^2
 \le m\sum_{ab\ {\rm on\ path}}\|x_b-x_a\|_2^2
 \le m(r+\alpha m)/\alpha=9m^2.                            \tag{8}
\]

Now \(A=(x_o-x_f)\cdot(w-v)=r-e_f+g_f\). If the first stopping test fires, \(A\ge r/2+g_f\). If the second fires, \(A\ge g_f-r/8\). In either case \(2A\ge r\) and every vertex on the path has \(g_b\le 2A\), including a possible last jump to an expensive action. By (5), (8) and Cauchy–Schwarz,
\[
 A^2\le 9m^2\sum_{ab\ {\rm on\ path}}(d_a+d_b)^2
      \le 36m^2\sum_{b\ {\rm on\ path}}d_b^2
      \le 36m^2(z+2A)\sum_b d_b^2/(z+g_b).
\]
Since \(s^2/(z+s)\) increases on the nonnegative half-line, this implies (6). For \(r=0\) the inequality holds directly. The path can depend on both laws. The learner will never have to guess the second law.

## 3. From comparisons to an adversarial learner

First consider an arbitrary law on a pair \((J,Y)\) of a comparator label and a current outcome. Write \(\pi_j=\Pr(J=j)\), \(v=\mathcal L(Y)\), \(w_j=\mathcal L(Y\mid J=j)\) for positive weights, and
\[
 I_b=I(J;F_b(Y)),\qquad
 r_j=x_o\cdot w_j-\min_i x_i\cdot w_j,\qquad R=\sum_j\pi_jr_j ,
\]
where \(o\) is a minimizer at \(v\). The index \(j\) need not minimize loss under \(w_j\). For any action \(b\), expected loss relative to \(J\) is at most \(R+g_b\).

If \(R=0\) play \(o\). Otherwise average (6) with \(z=R\). Cauchy–Schwarz and Pinsker's inequality in natural units give
\[
 \frac R2\le\sum_j\pi_j\frac{r_j^2}{R+r_j}
 \le 288m^2\sum_b\frac{I_b}{R+g_b}
 \le 288m^2 k\max_b\frac{I_b}{R+g_b}.                      \tag{9}
\]
Here the first inequality uses \(\sum_j\pi_j(R+r_j)=2R\). Choose a maximizing \(b\), play it with probability \(R/(R+g_b)\), and play \(o\) otherwise. This defines a mixed action \(p\) independent of the pair. Its information \(I_p=\sum p_b I_b\) is at least \(R^2/(576m^2 k)\). Thus there is always a \(p\) with
\[
 G_p=\mathbb E[x_{B,Y}-x_{J,Y}]\le 48m\sqrt{k I_p},\qquad B\sim p .   \tag{10}
\]

For clarity we give the prediction argument turning (10) into an implementable minimax strategy. This uses the information-ratio principle of [Lattimore and György](https://arxiv.org/pdf/2009.12228) and the log-score approach of [Xu and Zeevi, §3](https://www.columbia.edu/~yx2487/Bayesian_Design_Principles_for_Frequentist_Sequential_Learning.pdf). The improvement in (1) comes from (6). The following version uses a small floor so that no limiting posterior choices are required.

Start with uniform forecast \(q\) on \([k]\). Put \(\beta=1/(8n)\) and \(\eta=\sqrt{(\log k+1/4)/(576m^2kn)}\). At each step choose \(p\) and a probability forecast \(Q_{b,s}\) for every possible observation of symbol \(s\) after action \(b\), with every forecast entry at least \(\beta/k\). Minimize the maximum over \(j,y\) of
\[
 \sum_b p_b\left[x_{b,y}-x_{j,y}
       +\eta^{-1}\log(q_j/Q_{b,F_b(y),j})\right].           \tag{11}
\]
The variables are \(p_b\) and \(p_bQ_{b,s,j}\), with nonnegative \(p\) of sum one and each forecast mass vector of sum \(p_b\) and entries at least \(p_b\beta/k\). The log term is the convex perspective of a negative logarithm plus a linear term. Set the term to zero at \(p_b=0\), where the bounded log makes it continuous. The feasible set is compact and convex. Sample \(B\) from \(p\), then replace \(q\) by \(Q_{B,F_B(y)}\).

To bound (11) it suffices by convex minimax to bound its minimum averaged against an arbitrary law of \(j,y\). For that law take (10) and the conditional distribution of \(J\) given the indicated feedback, mixed with uniform mass \(\beta\). Use uniform forecasts on null events. The mean log term before division by \(\eta\) is at most
\[
 -I_p-D(\pi\Vert q)-\log(1-\beta)\le -I_p+1/(4n).
\]
This follows by the pointwise lower bound of \(1-\beta\) times the conditional distribution, and \(-\log(1-\beta)\le2\beta\). Completing a square now bounds (11) by \(576m^2 k\eta+1/(4n\eta)\). These are bounds for every comparator and outcome at that step. For a fixed sequence choose its best action \(j\). The expected log terms telescope to at least \(-\log k\), giving
\[
 576m^2kn\eta+(\log k+1/4)/\eta
     =48m\sqrt{kn(\log k+1/4)}
     \le64m\sqrt{kn\log k}.
\]
Bounded losses give the other branch in (1). The strategy uses only the specified feedback and the known game.

## 4. Fixing the number of outcomes

The uniform product bound is useful when \(m\) can grow. For a fixed \(m\), a different strategy removes all dependence on the number of actions. We give the details since this regime affects what a sharp action exponent can mean.

Consider any prior on the finite set of outcome strings and let \(J\) be a deterministically tie-broken best fixed action on the string. Use its posterior law given the past. As before \(v\) is the current outcome law, \(w_a\) the conditional law given \(J=a\), and \(\pi\) the posterior on \(J\). All constructions below are conditional on the past. Order actions by increasing \(x_a\cdot v\), breaking ties by index. Starting from the first action, process all their symbol indicators as vectors in \(\{0,1\}^m\), retaining each if it is independent of the vectors retained so far. There are at most \(m\) retained vectors. Every nonempty prefix of actions has at least one and their span is exactly the span of that prefix's indicators.

For any two actions of a prefix that includes the entire last cost group their row difference belongs to that span. For strict costs this follows by descent to the first action along neighbor edges. For ties at the minimum one needs a small qualification. **Include each equal-cost group in full whenever taking a cost prefix.** All minimizers are connected in the neighbor graph induced by them. To see this, take any sufficiently small convex relative neighborhood of \(v\) in the simplex where no other action can minimize, by the finite strict gaps. Each minimizing cell meets this neighborhood in full dimension by convexity and its full dimension. Join interior points of two such pieces by a generic segment inside the simplex, avoiding the finitely many faces of codimension at least two. The induced sequence crosses only shared facets. This proves connectivity, and strict descent joins every other action in the prefix to a minimizer. Summing edge representations proves the span assertion for these cost prefixes.

Any vector \(u\) in the span of the retained indicators of such a prefix has coefficients of total absolute value at most
\[
 B_m\|u\|_\infty,\qquad B_m=m\,m! .
\]
Indeed, restrict the \(h\) independent columns to an invertible \(h\)-row minor. The denominator in Cramer's rule is a nonzero integer. Each numerator is at most \(h!\|u\|_\infty\) in absolute value by expansion.

Sample an auxiliary action \(a\) from \(\pi\) independently of the unknown string. Choose a uniformly random retained indicator in the prefix of costs at most \(x_a\cdot v\) and play its owning action. The play law \(p\) has expected loss at most \(\sum_a\pi_a x_a\cdot v\). Thus conditional expected regret is at most
\[
 \sum_a\pi_a x_a\cdot(v-w_a).                               \tag{12}
\]
This same choice of \(p\) will work at all resolutions.

Partition \([0,1]^m\) at level \(j\) by dyadic cubes of side \(2^{-j}\) with a consistent half-open convention and the top endpoints included. Let \(C_j\) denote the cube containing \(x_J\). This random variable is a fixed function of \(J\) independent of the current ranking. In each occupied cube \(C\) choose a minimum-current-cost representative \(a_C\) from all actions there. Level zero has one representative, and sufficiently fine cubes are singletons since rows are distinct. Telescope (12) along the ancestors. The level \(j\ge1\) contribution is
\[
 \sum_C \pi_C u_C\cdot(v-w_C),\quad
 u_C=x_{a_C}-x_{a_{\mathrm{parent}(C)}},\quad
 w_C=\mathcal L(Y\mid C_j=C,\text{ past}).
\]
The root term vanishes by averaging. Here \(\pi_C\) is the posterior mass of the cube, and zero masses can be omitted. Each \(u_C\) has sup norm at most \(2^{1-j}\), and both representatives have costs at most the minimum cost in \(C\). Represent \(u_C\) in the retained basis of that cost prefix. With \(D_{Cb}=D(S_bw_C\Vert S_bv)\), Pinsker and the coefficient estimate give
\[
 |u_C\cdot(v-w_C)|\le B_m 2^{1-j}\sqrt{2D_{C,b(C)}},
\]
where \(b(C)\) maximizes this divergence among owners of retained indicators in the prefix. Every action in \(C\) qualifies for that indicator when the learner samples it as its auxiliary action. Hence
\[
 M_b=\sum_{C:\,b(C)=b}\pi_C\le m p_b .
\]
For each owner apply Cauchy–Schwarz to \(\sum_{C:\,b(C)=b}\pi_C\sqrt{D_{Cb}}\), then apply it across owners with weights \(p_b\). Since there are at most \(m\) owners with positive \(M_b\), \(\sum_{b:M_b>0}M_b/p_b\le m^2\). The absolute contribution at the level is at most
\[
 \sqrt{2}\,mB_m 2^{1-j}\sqrt{\sum_b p_b I(C_j;F_b(Y)\mid\text{past})}.
\]
At fixed \(j\), the sum of the expected informations across rounds is at most \(H(C_j)\le mj\log2\) by the entropy chain rule. Indeed the new action is independent given the past, and its observed symbol supplies exactly the indicated information. Summing over rounds by Cauchy–Schwarz and using \(\sum_{j\ge1}2^{1-j}\sqrt j\le4\) proves (2)'s upper bound with \(C_m=4m B_m\sqrt{2m\log 2}\). The argument gave a strategy against every prior. Finite minimax on contingent plans gives the adversarial bound.

For the lower bound give complete feedback. For \(p\) the probability of outcome one, group the remaining outcomes together and take the \(k\) tangent lines to \(1/2-(p-1/2)^2/2\) at \(1/4,3/4\) and any \(k-2\) distinct points of \((0,1/4)\). Use the line values at \(1,0\) as losses on the two groups. These values are in \([0,1]\) and each tangent is uniquely minimal at its own point. At \(p=1/2\) the first two tie for best since the excess of the tangent at \(u\) over the curve is \((p-u)^2/2\). Use independent fair outcomes on the first two columns. The loss of the better of those two tangents in hindsight is their common expected total loss minus \(|S_n|/8\), where \(S_n\) is the sum of \(n\) fair signs. Every learner pays at least the common expected total in expectation. Since \(\mathbb E S_n^2=n\) and \(\mathbb E S_n^4\le3n^2\), interpolation gives \(\mathbb E|S_n|\ge\sqrt{n/3}\). Some fixed sequence therefore gives regret at least \(\sqrt{n/3}/8\).

## 5. A game that multiplies the two costs

The two-action example in [Cleaning up the neighborhood, Appendix E](https://arxiv.org/pdf/1805.09247#page=19) uses a long chain of symbols. Simply making disjoint copies spends the outcome count repeatedly. Here every arm uses the same rare outcomes in its own order. For a different arm's alternative all its symbol probabilities stay exactly fixed.

### 5.1. Ingredients

Take \(K\) sufficiently large. The construction uses \(K\) main actions, called arms. Choose \(r=\lceil 32\log_2 K\rceil\) and binary words \(b_i\) of length \(r\) for \(1\le i\le K\), with every pair differing in at least \(r/4\) places. Independent fair bits work with positive probability by the union bound and the tail estimate \(\exp(-r/8)\) for a given pair. Put \(t=\lfloor r/1024\rfloor\). For large \(K\),
\[
 1/2048\le t/r\le1/1024,\qquad
 \binom rt\le (1024e)^{r/1024}\le K/2.                    \tag{13}
\]
The middle bound uses monotonicity of \(s\log(er/s)\) up to \(r\).

Use a prime \(p\) and a finite set \(V\) with maps
\[
 f_i:V\longrightarrow\mathbb F_p,\qquad h:V\longrightarrow\mathbb F_p .
\]
For each \(i\) require a partition of \(V\) into blocks of size \(p\) on which \(f_i\) is constant and each of \(h\) and the \(f_j\), \(j\ne i\), separately takes every value exactly once. The partitions can differ by arm. Section 6 gives two choices. Replacing \(V\) by any number of disjoint copies preserves this property.

There are two special outcomes and \(2p r |V|\) ordinary outcomes
\[
 (z,v,s,a)\in[r]\times V\times\{0,1\}\times\mathbb F_p .
\]
Write \(B=r|V|/p\), so the total is \(2+2p^2 B\). On ordinary outcomes the pair \((z,v)\) will be visible to a group of auxiliary actions. The remaining pair \((s,a)\) can carry an arm's identity.

### 5.2. Scores and feedback

Use rewards in \([0,1]\) and define loss as one minus reward. On the two special outcomes all rewards are zero. On the ordinary outcomes define the following rewards.

* The baseline pays \(c_0=1-1/16384\).
* For every \(t\)-subset \(U\) of \([r]\), a guard action pays
\[
 G_U=1-\tfrac12\mathbf1\{z\in U,\ h(v)\ne0\}.
\]
* Arm \(i\) pays
\[
 A_i=
 \begin{cases}
   \mathbf1\{a=f_i(v)\}, &s=b_i(z),\\
   \mathbf1\{h(v)=0\}, &s\ne b_i(z).
 \end{cases}                                                \tag{14}
\]
The second branch keeps the off-target mean exactly \(1/p\) on a whole block. It also creates tests that rule out direct adjacency of any two arms.

The baseline and guards report \((z,v)\) or the identity of the special outcome. For arm \(i\), take its partition separately for each \(z\) and enumerate the resulting \(B\) blocks of public pairs by \(j=0,\ldots,B-1\). On a member of block \(j\) the arm reports only \(j+A_i\). On the two special outcomes it reports \(0\) and \(B\), respectively. The learner receives no reward information beyond these symbols.

### 5.3. The geometric checks

For any public action (baseline or guard) and any arm the reward difference is a sum of two symbol functions. On ordinary outcomes subtract the block number and the public reward from the arm symbol. On special outcomes cancel that symbol using the public signal. Two public actions have directly observable differences.

Every row is uniquely optimal at some distribution, hence on a full-dimensional cell by strict inequalities and continuity.

* At uniform ordinary outcomes arm means are \(1/p\) and the mean guard reward is \(1-(t/(2r))(1-1/p)\le 1-1/8192\). The baseline wins.
* To favor guard \(U\), draw \(z\) uniformly outside \(U\) and \(v\) uniformly conditional on \(h(v)\ne0\), independently, with uniform independent \(s,a\). This guard earns one, every other guard loses on some \(z\), and every arm earns strictly less than one.
* To favor arm \(i\) draw \(z,v\) uniformly and put \(s=b_i(z), a=f_i(v)\). Arm \(i\) earns one. On each block of another arm \(j\), agreement of the two words at the given position selects the test \(f_i(v)=f_j(v)\). Disagreement selects \(h(v)=0\). Either test succeeds on exactly one member of the block. The other arms thus have mean \(1/p\), while every public action earns strictly less than one.

For two distinct arms choose \(U\) contained in the positions of disagreement, possible by (13). Pointwise,
\[
 (A_i+A_j)/2\le G_U.                                        \tag{15}
\]
On the event defining the penalty at least one arm must use the second branch and get zero. Elsewhere the inequality follows from the reward range or the common special rewards. If both arms maximize expected reward, the guard must also maximize. Three such rows cannot tie on a common facet. In detail, if the two tie equations have a common zero set of codimension one in the affine hull, the two affine differences are proportional there as functions on that hull. Evaluating at the outcome vertices puts the three distinct reward rows on one line. One row would be a convex combination of the others, contradicting its strict optimality somewhere. Thus the arms are never neighbors. This proves local observability for the entire game. It explains why merely checking observability of each arm against the baseline would be insufficient.

### 5.4. The statistical checks

Use iid outcomes. Each special outcome has mass \((1-\rho)/2\). Given an ordinary outcome, the null law uses the first distribution in §5.3, and alternative \(i\) uses the third distribution favoring \(i\). These laws are distributions over oblivious strings. All public feedback laws stay fixed. So does every other arm's feedback law by the one-success-per-block calculation. Under the null, on any block of arm \(i\) itself the mean of (14) is also \(1/p\), averaging both branches. Under its alternative the mean is one on **every** block.

For each interior symbol of arm \(i\), the contributions from the two consecutive blocks sum to \(\rho/B\) under both laws. At the endpoints the law changes by subtracting
\(\delta=\rho(1-1/p)/B\) at zero and adding it at \(B\). If \(0<\rho\le1/2\), both special masses are at least \(1/4\). Thus the relative entropy from null to alternative on an arm-\(i\) play is at most \(8\rho^2/B^2\), using the chi-square bound. The alternative gives arm \(i\) expected reward at least \(\rho/16384\) above every other action.

Let \(N_i\) count arm-\(i\) plays. The history likelihood ratio factors over the observed symbols, since the common learning rule has the same conditional action probabilities for every given history. Thus for the observed history laws
\[
 D(P_0\Vert P_i)\le 8\rho^2 B^{-2}\mathbb E_0 N_i .
\]
This also holds with a random seed included. Pinsker, \(0\le N_i\le n\) and Cauchy–Schwarz imply
\[
 \frac1K\sum_i\frac{\mathbb E_i N_i}{n}
 \le \frac1K+\frac{2\rho}{B}\sqrt{\frac nK}.                 \tag{16}
\]
Choose \(\rho=\frac18\min\{1,B\sqrt{K/n}\}\). For \(K\ge4\), (16) is at most \(1/2\). The expected regret relative to the designated arm under its alternative is at least \((\rho/16384)(n-\mathbb E_i N_i)\), since the current outcome is independent of the learner's play. Comparing instead to the realized best can only increase regret. Averaging over alternatives gives a deterministic oblivious string with regret at least
\[
 2^{-18}\min\{n,B\sqrt{Kn}\}.                               \tag{17}
\]
The unobserved rewards need not have the same law across alternatives. Indeed the reward of the improved arm changes on every ordinary block even though its feedback distribution changes only at the two ends.

## 6. Parameters and exact sizes

### 6.1. Two elementary partitions

For (3) take \(p=2\), \(V_0=\mathbb F_2^{K+1}\) with \(f_i(v)=v_i\) and \(h(v)=v_{K+1}\). Pair a point with its translate by the vector that has zero in coordinate \(i\) and ones everywhere else. The required properties hold.

For (4) choose \(A>0,\xi>0\) with \((1+\xi)(2+1/A)<2+\epsilon\). Put
\[
 s=\lceil(\log K)^A\rceil,\qquad
 D=\left\lceil\frac{(1+\xi)\log K}{A\log\log K}\right\rceil .
\]
The integer box \([s]^D\) has at least \(K^{1+\xi}\) points and at most \(Ds^2\) different squared norms. Since \(Ds^2\) is polylogarithmic in \(K\), choose \(K\) distinct vectors \(a_i\) of a common squared norm \(N>0\). By Bertrand's postulate take a prime \(Ds^2<p<2Ds^2\). On \(V_0=\mathbb F_p^{D+1}\) write \(v=(u,w)\) and put
\[
 f_i(v)=a_i\cdot u+w,\qquad h(v)=w .
\]
For arm \(i\) partition into cosets of the line generated by \((a_i,-N)\). Its direction is annihilated by \(f_i\) and has nonzero last coordinate. For \(j\ne i\),
\[
 f_j(a_i,-N)=a_j\cdot a_i-N=-\tfrac12\|a_j-a_i\|_2^2
\]
as integers before reduction. This is strictly negative and of magnitude at most \(Ds^2<p\). Every required nonconstant map therefore runs through the whole field on a coset. The use of a sphere here is just to give a different tangent direction for every arm. The size satisfies
\[
 \log |V_0|=(D+1)\log p
 \le\big((1+\xi)(2+1/A)+o(1)\big)\log K .
\]
This slack absorbs the \(2pr\) factor in the outcome count of one copy.

### 6.2. Rounding and padding

For any sufficiently large specified \(k\), take \(K=\lfloor k/2\rfloor\). By (13) the baseline, guards and arms use at most \(k\) actions. Let \(l\) be the deficit. Reserve \(l\) extra outcomes and take
\[
 u=\left\lfloor\frac{m-2-l}{2pr|V_0|}\right\rfloor
\]
copies of \(V_0\). Under each respective size condition in Theorem 2 the ratio inside the floor exceeds two for all sufficiently large \(k\), and \(m-2-l\ge m/2\). So \(B=ru|V_0|/p\ge m/(8p^2)\). Give each extra action its own reserved outcome on which it alone receives reward one. All other rewards on those outcomes are zero and extra actions earn zero on all original outcomes. All actions distinguish the reserved outcomes by new symbols and the extra actions use public signals on the original set. This preserves strict optimality witnesses and all comparison identities, including (15). Original alternatives are supported on the original outcomes, and the extra actions are uninformative and suboptimal under each. Fill unused columns by copying an original column with all its feedback entries. Strict witnesses, (15), observability and the lower bound persist. Substituting into (17) proves both claims, with for instance \(B_\epsilon=4A+2\) from \(p^2=O_\epsilon((\log k)^{4A+2})\).

## 7. Scope and comparison

The \(m\)-factor example for two actions and the Pareto-cell descent argument are from earlier partial-monitoring work. The log-score conversion in §3 is included to make the guarantee usable under oblivious play. Recent [work on hybrid regularizers](https://arxiv.org/pdf/2402.08321v2#page=2) uses a different notation for distinct feedback symbols and also investigates stochastic guarantees. Our result concerns the fixed-horizon adversarial question. The improvement in the upper power uses the moving nonnegative objective in (7). The lower power uses the same set of outcomes for all arm-dependent partitions and separate guard actions to certify which comparisons must be observable.

Equation (1) and the two lower regimes settle the polynomial action exponent with a linear penalty for outcomes. Equation (2) shows why even that answer cannot be read as a single matching formula for every \(m\). The intermediate regimes and the necessity of the remaining logarithms are separate questions.
