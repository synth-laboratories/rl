# How many policies does one improvement step need?

**FRL-737 · Research manuscript · Human review pending**

An agent may be able to act optimally on every task with a single skill in memory. Other environments require exponentially many skills at the same dimension-dependent accuracy. The distinction is whether committing to an initial action requires a stored policy to make several subsequent decisions correctly **before** the agent can see that the initial action is worthwhile.

This paper studies the worst-task and fixed-budget formulation in the FrontierRL catalogue. [Alegre, Bazzan and da Silva](https://arxiv.org/pdf/2206.11326v1#page=4) use an average objective in Eq. (8). Their exact transfer result from a convex coverage set supplies one of the comparisons used here.

## 1. Statements

Consider finite discounted MDPs with an initial distribution \(\mu\), \(d\)-dimensional transition features of Euclidean norm at most \(F>0\), and tasks \(w\in\Delta_{d-1}\). The reward is the inner product of the feature with \(w\). Write \(R=F/(1-\gamma)\), with \(0\le\gamma<1\). A library contains one or more stationary Markov policies, each fixed before the task is revealed. Policies in the library may randomize. Size is cardinality. We use exact discounted action values and one ordinary generalized policy improvement (GPI) step,
\[
 g_w(s)\in\arg\max_a\max_{\pi\in\Pi} Q^\pi_w(s,a).
\]
All the bounds for this operation hold for every greedy tie rule unless explicitly stated. A library policy at a shared state sees that state alone. Giving it the previous branch as extra memory changes this model.

Write \(N_{\rm GPI}\) for minimum library size giving worst-case loss at most \(\varepsilon>0\) from \(\mu\). For \(N_{\rm CCS}\), the best single policy in the library is selected for each task. Equivalently one can select from their convex hull, because the objective is linear in expected features. Suprema below allow arbitrary start distributions and finite state and action counts. Worst loss is a supremum over tasks. The optimal numeric loss is an infimum over admissible libraries. A feasibility statement always requires a library that actually satisfies the threshold, including at zero. Section 8 shows why the distinction matters.

**Theorem 1.** For fixed \(d\ge2\), uniformly over \(\gamma,F,\varepsilon\),
\[
 \sup N_{\rm GPI}
   =\Theta_d\!\left(\left[1+\min\{\sqrt{R/\varepsilon},\gamma R/\varepsilon\}\right]^{d-1}\right).
\]
Moreover the largest compression ratio satisfies the exact identity and sharp order
\[
 \sup\frac{N_{\rm CCS}}{N_{\rm GPI}}
       =\sup N_{\rm CCS}
       =\Theta_d\!\left((1+\sqrt{R/\varepsilon})^{d-1}\right).
\]
These statements also hold when library policies must be deterministic. At \(d=1\) there is only one task. At \(\gamma=0\) GPI needs just one library member. At zero error and \(d\ge2,\gamma>0\), there is no finite uniform bound as state and action counts grow.

**Theorem 2.** For a growing dimension, put \(T=\gamma R/\varepsilon\) for GPI and \(T=R/\varepsilon\) for CCS. For \(d\ge2,T\ge8\), with absolute constants,
\[
 \log\sup N =
 \Theta\!\left(T^2\log(1+d/T^2)+d\log(1+T^2/d)\right).
\]
Thus the worst case is exponential in \(d\) when \(T\) is of order \(\sqrt d\). When \(T\) is fixed, a polynomial in \(d\) suffices. The normalization of the task simplex is important here.

**Theorem 3.** Let the feature dimension be part of the rational input. For budget three, even on instances with attained optima, selecting a minimum-loss library is NP-hard. No finite multiplicative approximation guarantee valid at zero is possible in polynomial time unless \(\mathsf P=\mathsf{NP}\). The obstruction extends to every polynomial factor on strictly positive optima. Even a fixed positive additive accuracy in units of \(\gamma R\) is hard. For verification of a supplied rational library with a fixed lexicographic tie rule, deciding zero worst-case loss is coNP-complete, already for a singleton library. Deciding existence of a zero-loss deterministic singleton is \(\Sigma_2^P\)-complete with that rule. The hardness persists for an unrestricted randomized singleton.

## 2. Upper bounds and arbitrary compression

For a fixed task let \(M(s)=\max_{\pi\in\Pi} V^\pi_w(s)\). The Bellman operator for \(g_w\) satisfies
\[
      T_{g_w}M \ \ge\ \max_{a,\pi} Q_w^\pi(\cdot,a)\ \ge\ M.
\]
Iteration gives \(V_w^{g_w}\ge M\) and in particular \(V_w^{g_w}(s)\ge\max_{a,\pi}Q^\pi_w(s,a)\). Hence \(N_{\rm GPI}\le N_{\rm CCS}\). If the library includes a policy optimal from all states at task \(w'\), its loss at \(w\) from any state is at most \(2R\|w-w'\|\), by comparing both policies at the two weights. Taking an optimal first action at \(w\) followed by this library policy bounds the GPI loss by \(2\gamma R\|w-w'\|\). A mesh of the simplex thus suffices. Rounding down the first \(d-1\) components to multiples of \(1/m\) and assigning the residual to the last yields error at most \(2(d-1)/m\) and at most \((m+1)^{d-1}\) points. Take \(m=\max(1,\lceil4(d-1)\gamma R/\varepsilon\rceil)\).

Here is the other bound. The polytope \(K\) of expected discounted feature totals from \(\mu\) lies in the radius-\(R\) ball. Discounted state-action flows obey linear conservation and nonnegativity, with total mass \(1/(1-\gamma)\). Conversely, normalize a feasible flow within each state of positive mass, assigning any action probabilities at the others. For this policy the flow's state totals solve the discounted balance equations. Discount contraction in total variation gives uniqueness, hence the policy realizes the flow. Taking expected features is linear on flows. Deterministic stationary policies attain every linear support maximum. Thus \(K\) is the convex hull of their expected feature totals. Use a \(\delta\)-net on the sphere of radius \(2R\) and project its points onto \(K\). For \(0<\delta\le R\), a maximal separated set has size \(O_d((R/\delta)^{d-1})\) by putting disjoint radius-\(\delta/2\) balls in the corresponding annulus and comparing volumes. This is the classical inscribed-polytope idea. We give the error argument to track the task normalization.

At a unit direction \(u\), let \(p\) maximize its linear functional. Continue the ray \(p+t u\) to the larger sphere, with \(t\ge R\). Pick a net point \(z\) within \(\delta\) and let \(p_z\) be its projection. The projection inequality gives
\[
 t\langle u,p-p_z\rangle
 \le\delta\|p-p_z\|-\|p-p_z\|^2\le\delta^2/4 .
\]
Since \(\|w\|\le1\), setting \(\delta=\min(R,2\sqrt{R\varepsilon})\) suffices. For a deterministic library, include the at most \(d+1\) policies in a Carathéodory decomposition of each projection. At least one is as good as the projected point at each query.

The compression identity is exact. For any \(K\) above, create a one-decision process with one action for each vertex \(p\) of \(K\). That action pays \((1-\gamma)p\) immediately and at every step thereafter in a locked state. The feature bound holds. The same convex body is attainable and GPI with any one policy computes the exact optimum. For deterministic libraries one may instead include an action for **every** deterministic policy's feature total in the original model, preserving the available set exactly. This proves the reverse inequality for the two suprema.

For an elementary CCS lower bound choose many unit vectors \(u_i\) in the nonnegative orthant, separated by Euclidean distance \(\delta\), and realize the totals \(Ru_i\) in the one-decision process. The task \(w_i=u_i/\|u_i\|_1\) has norm at least \(1/\sqrt d\). A policy assigning probability at most one half to action \(i\) loses at least \(R\delta^2/(4\sqrt d)\) there. A maximal \(\delta\)-separated family has size at least \((1/(2\delta))^{d-1}\), because projecting its covering balls onto the first \(d-1\) coordinates covers the positive orthant of the unit ball of that dimension. Taking \(\delta\) a sufficiently large dimension-dependent multiple of \(\sqrt{\varepsilon/R}\) proves the claimed order for small error. One policy gives the constant lower bound for the remaining scales.

## 3. A stochastic family that makes the first decision hard

The familiar construction of a single shared decision after an entry action would give only \((\gamma R/\varepsilon)^{(d-1)/2}\) policies. For small \(\gamma\) that misses the crossover in Theorem 1. We use shared binary decisions at many thresholds, with probabilities that depend on the entry action.

Take an integer \(m\ge2\). Index tasks by \(p\in\{0,\ldots,m-1\}^{d-1}\). Normalize \(y_p=(p/m,1)\) to unit Euclidean length \(u_p\), then to unit sum \(w_p\). The vectors \(u_p\) have last coordinate at least \(1/\sqrt d\) and are separated by
\[
             \delta=1/(2\sqrt d\,m).
\]
Indeed, the ratios of their coordinates to the last coordinate recover the grid, and a change of Euclidean distance \(D\) changes any one ratio by at most \(2\sqrt d\,D\).

There is one shared decision state for every coordinate \(1\le l<d\) and threshold \(t_j=(j+1/2)/m\), \(0\le j\le m-2\). Its two choices have opposite directions \(\pm f_{lj}\), where \(f_{lj}=(e_l-t_je_d)/\sqrt2\). At task \(p\) the desired sign \(\sigma_{p,lj}\) is determined by \(p_l/m-t_j\). Define
\[
 n_{p,lj}=|p_l-j-1/2|+1/2,\qquad
 P_p(l,j)=\frac{1}{4(d-1)n_{p,lj}^2}.
\]
These are positive integers \(n_{p,lj}\). For each coordinate an integer occurs at most twice, so \(\sum_{lj}P_p(l,j)\le1\) by \(\sum_{k\ge1}1/k^2\le2\). Send any leftover mass to a zero state. Set
\[
 F_p=\sum_{lj}P_p(l,j)\sigma_{p,lj}f_{lj},\quad
 h_p(u)=\sum_{lj}P_p(l,j)|\langle f_{lj},u\rangle|.
\]
Then \(\|F_p\|\le1\), \(h_p\) is 1-Lipschitz, and \(h_p(u_p)=\langle F_p,u_p\rangle\).

For a stored policy \(\pi\), let \(m^\pi_{lj}\in[-1,1]\) be its mean sign at that state. Its normalized diagnostic loss is
\[
 L_p(\pi)=\sum_{lj} P_p(l,j)\big\langle
                  (\sigma_{p,lj}-m^\pi_{lj})f_{lj},u_p\big\rangle .
\]

**Conflict bound.** For every \(p\ne q\) and every stored policy,
\[
 L_p(\pi)+L_q(\pi)\ \ge\ \frac1{4(d-1)\sqrt{2d}\,m}.
\]
Choose a coordinate where \(p_l<q_l\), relabeling the pair if necessary, and set \(k=q_l-p_l\). At each of the \(k\) thresholds between them the desired signs disagree. Each distance index \(n\) is at most \(k\), and the absolute projection of the sign feature is at least \(n/(2m\sqrt{2d})\). The loss coefficient on a wrong choice is twice this projection times the transition weight, at least \(1/[4(d-1)mk\sqrt{2d}]\). The two wrong-choice probabilities add to one since the stored policy sees the same state in both cases. Sum over the \(k\) thresholds. Terms at all other thresholds are nonnegative.

### Realizing the scores with bounded rewards

Assume \(\gamma>0\) and put
\[
 A=R/4,\quad B=\min(\gamma R/2,R\delta/32),
 \quad \tau=\frac{B}{16(d-1)\sqrt{2d}\,m}.
\]
There are two types of root actions for each \(p\).

* **Enter \(p\).** Pay immediate feature \(c_p=(Au_p-BF_p)/R\) in units of \(F\), so the actual feature is \(F c_p\). With probability one half, move to a locked state paying \(2F c_p\) forever. Otherwise draw from \(P_p\) and go to the corresponding shared decision. Choosing sign \(\sigma\) there pays feature \(2F B\sigma f_{lj}/(\gamma R)\) from then on, with the direction locked after that decision.
* **Fallback \(p\).** Pay \(F(A-\tau)u_p/R\) from the first step onward, locked.

The feature bound holds because \(2(A+B)\le R\), \(\|f_{lj}\|\le1\) and \(2B\le\gamma R\). Immediate and locked background features together contribute \(Au_p-BF_p\) in expected discounted feature totals. The shared choice contributes the remaining diagnostic term. In the next calculations use unit task directions, multiplying losses by \(\|w_p\|\) at the end.

At \(u_p\) action Enter \(p\) has optimal value \(A\) and library score \(A-B\min_\pi L_p(\pi)\). The best fallback has value \(A-\tau\), since \(0<\tau\le B\delta\le A\delta^2/8<A\). For \(q\ne p\), with \(D=\|u_q-u_p\|\), the optimum after Enter \(q\) is bounded by
\[
 A(1-D^2/2)+B\big(h_q(u_p)-\langle F_q,u_p\rangle\big)
 \le A(1-D^2/2)+2BD
 \le A-AD^2/4 \le A-\tau.
\]
The middle inequality uses \(B\le A\delta/8\). The last uses \(D\ge\delta\) and \(\tau\le B\delta\). Thus any library achieving loss strictly below \(\tau/\sqrt d\) must give Enter \(p\) at least the score of its fallback. This requires a member with \(L_p(\pi)\le\tau/B\). A single member cannot do this at two grid points by the conflict bound. All \(m^{d-1}\) policies are necessary.

Finally \(\tau/\sqrt d\) is a positive constant depending only on \(d\) times either \(\gamma R/m\) or \(R/m^2\), taking the smaller after applying the respective constants. More precisely, write \(\tau/\sqrt d=\min(c_1\gamma R/m,c_2 R/m^2)\), with \(c_1=1/(32\sqrt2(d-1)d)\) and \(c_2=1/(1024\sqrt2(d-1)d^{3/2})\). Use \(m=\lfloor\min(c_1/2,\sqrt{c_2/2})\min\{\gamma R/\varepsilon,\sqrt{R/\varepsilon}\}\rfloor\). This gives \(\tau/\sqrt d\ge 2\varepsilon\) whenever \(m\ge2\). If that gives fewer than two grid levels use the trivial bound of one. This proves the first lower bound in Theorem 1. The argument covers equality of action scores because it only requires a necessary weak score inequality.

## 4. When dimension grows

For the upper bound use \(k=\lceil4T^2\rceil\) independent categorical samples from a task \(w\). Their empirical frequencies have mean squared Euclidean error \((1-\|w\|^2)/k\). Thus some frequency vector approximates \(w\) within \(1/\sqrt k\). Include an all-states optimal deterministic policy for every possible frequency vector. The bounds from §2 give the required accuracy, using \(2R\) for CCS and \(2\gamma R\) for GPI. The number of choices is \(\binom{d+k-1}{k}\). Writing \(H(d,b)=b\log(1+d/b)+d\log(1+b/d)\), the expansion of \((d/(d+k)+k/(d+k))^{d+k}=1\) gives \(\log\binom{d+k}{k}\le H(d,k)\). Monotonicity in both arguments gives \(H(d,k)\le H(5d,5T^2)=5H(d,T^2)\).

For the following lower bounds use a single shared decision with actions that lock in features \(F u_i\) for unit directions \(u_i\) in the positive orthant. For CCS this is simply the one-decision process. For GPI, start with a choice between entering that shared decision with zero immediate reward and taking a locked fallback for each \(i\), paying total feature \(\gamma R(1-\eta)u_i\). The fallback can be paid as a constant stream. The GPI score of entering is the best library mixture of the \(u_i\) times \(\gamma R\), evaluated at \(w\). At \(w_i=u_i/\|u_i\|_1\), if \(\eta T\|w_i\|>1\), then some library policy must have mean direction pairing at least \(1-\eta\) with \(u_i\). For CCS the same necessary condition follows immediately from the error tolerance, with \(T=R/\varepsilon\).

For \(d\ge16\) put \(s=\min(\lfloor T^2/64\rfloor,\lfloor d/16\rfloor)\). Use normalized indicators of size-\(s\) subsets, with pairwise intersections of size at most \(s/2\). There are at least \((d/(4s))^{s/2}\) such subsets in a suitable family. Indeed for a fixed subset, the fraction of subsets meeting it in at least \(\lceil s/2\rceil\) elements is at most
\[
  \binom{s}{\lceil s/2\rceil}(s/d)^{\lceil s/2\rceil}
    \le(4s/d)^{s/2}.
\]
Select one and delete its neighbors repeatedly. Put \(\eta=1/5\). The task norm is \(1/\sqrt s\) and distinct directions have inner product at most \(1/2\). A mixture pairing at least \(4/5\) must assign at least \(3/5\) mass to that specific action. Each member therefore covers at most one task. For \(2\le d<16\), use all coordinate directions. These bounds give the claimed logarithmic order when \(8\le T\le4096\sqrt d\). In detail, for \(T^2\le d\) the order is \(T^2\log(1+d/T^2)\). From there through \(4096\sqrt d\), the expression is within absolute constant factors of \(d\), and the code has logarithmic size at least a constant times \(d\).

For \(T>4096\sqrt d\), take a maximal separated family as in §2 with
\[
        \delta=4\sqrt{\sqrt d/T},\qquad \eta=\delta^2/8.
\]
Then \(\eta T\|w_i\|\ge2\). The necessary pairing requires probability at least \(3/4\) on that direction. There are at least \((1/(2\delta))^{d-1}\) directions, whose logarithm is bounded below by a constant times \(d\log(T/\sqrt d)\). This matches the remaining range in Theorem 2.

## 5. Selecting the library

Fix rational data, \(\gamma=1/2\) and \(F=1\). A policy library is an explicit list of stationary Markov tables. Output probabilities may be rational, or represented so that comparisons with fixed rational thresholds take polynomial time. An approximation algorithm must return a feasible library of size at most the given budget. No constraint is imposed on the policies' behavior outside the states used below.

Given a finite simple graph on \(n\) vertices, assign a feature coordinate to each vertex. Write \(D=\max(2,\text{maximum degree})\). Choose any rational \(0<\alpha\le1/(4D)\). At the initial state give two choices per vertex \(i\).

* Enter \(i\) pays zero, then goes to each incident edge state with probability \(1/D\). The remaining mass goes to an absorbing state paying \(e_i\) per step. Edge state \(\{i,j\}\) allows either \(e_i\) or \(e_j\) from that step onward, forever. The same edge state is reached from both endpoints.
* Fallback \(i\) pays zero and then \((1-\alpha)e_i\) forever.

All values below are in units of \(\gamma R=1\). Let \(w_{\max}=\max_i w_i\). The optimal return is \(w_{\max}\), attained by entering a maximizing vertex and selecting it at every incident edge. Every GPI library guarantees \((1-\alpha)w_{\max}\) by the fallback, so loss is at most \(\alpha\).

If the graph admits a proper \(k\)-coloring, use one policy per color. At each edge the policy chooses its endpoint of that color if there is one. The library contains an exact witness for every maximizing vertex, and GPI obtains zero loss.

Conversely, suppose loss is strictly below \(\alpha\). At \(w=e_i\) the only first action that can achieve this is Enter \(i\). Entering a different vertex has optimal return at most \(1/D\) and every fallback is at most \(1-\alpha\). To choose Enter \(i\), a single stored policy must give it score at least \(1-\alpha\). Its sum over incident edges of probabilities of choosing the wrong endpoint is at most \(\alpha D\le1/4\). Thus it selects \(i\) with probability at least \(3/4\) at every incident edge. No policy can witness two adjacent vertices. Assigning each vertex the index of a witnessing policy gives a proper coloring.

We have proved the exact gap
\[
   \operatorname{OPT}_k(G)=
      \begin{cases}
        0 & \chi(G)\le k,\\
        \alpha & \chi(G)>k.
      \end{cases}
\]
It holds for deterministic and randomized libraries, with arbitrary greedy tie-breaking. It even identifies the minimum zero-error GPI library size with the chromatic number. By [Dailey's bounded-degree hardness theorem](https://www.sciencedirect.com/science/article/pii/0012365X80902368), deciding three-colorability remains NP-complete for planar four-regular graphs. Take \(D=4\) and \(\alpha=1/16\). Any algorithm with additive error strictly less than \(1/16\) on this family would yield a coloring in the yes case. For each vertex take any policy passing all its incident-edge tests at probability at least \(3/4\), using any index at isolated vertices. Check the extracted coloring directly. This requires no general regret oracle. There are \(O(n+|E|)\) states and state-action pairs including the locks. All probabilities have polynomial bit length, so the dense encoding is polynomial too. The same argument rules out any finite multiplicative guarantee on problems including zero optimum.

**Positive optima.** Mix two disjoint copies of the construction in the initial distribution, with equal probability and disjoint feature coordinates. Use the input graph with \(\alpha=1/16\) and the four-clique with \(\alpha'=2^{-n-5}\) at budget three. For the clique, the pure-coordinate lower bound and fallback guarantee give worst loss \(\alpha'\). In the yes case combine a coloring library on the first component with any three policies on the second, so that optimal loss is exactly \(\alpha'/2\). In the no case optimal loss is \(\alpha/2\). To see the upper bounds for arbitrary tasks, each component’s fallback loss is at most its gap times its task mass, and the component masses sum to one. For the lower bounds use a pure coordinate of the offending component. Ties on the zero-mass component have no effect. Both optima are positive and the ratio grows exponentially in \(n\) while the bit length of the input is polynomial in \(n\). This rules out any polynomial multiplicative approximation factor unless \(\mathsf P=\mathsf{NP}\).

## 6. Verifying a given library

This section fixes a lexicographic greedy tie rule. With a rational library, each successor vector can be evaluated by linear equations in polynomial bit complexity. A witness of positive loss consists of an improving deterministic policy, the selected GPI action at every state, maximizing library members and a task. For the chosen indices, all score-comparison constraints on the task are linear, with strict inequalities wherever a tie would give an earlier action. So is the requirement that the improving policy have larger return from \(\mu\). A nonempty such cell has a rational witness of polynomial bit length. Maximize a common bounded slack for the strict inequalities by linear programming. For every stochastic policy transition matrix \(P\), \(I-\gamma P\) is invertible. Clearing row denominators and bounding determinants gives polynomial bit length for the successor vectors and the vertices of the bounded slack polytope. This proves coNP membership even for any rational loss threshold by requiring improvement strictly above that threshold.

Here is a reduction from unsatisfiability. Use a formula in conjunctive normal form with \(m\ge1\) nonempty clauses and \(n\ge1\) variables. Give each variable a positive and negative coordinate, with \(d=2n\). Define the score of a literal by its own coordinate minus the opposite coordinate, denoted by \(\ell(w)\). Put \(a=1/(4d)\), \(\gamma=1/2\). A constant scalar is represented by the constant feature vector. All displayed reward vectors have norm at most one. All unspecified immediate rewards are zero.

A helper state has two actions ending the episode, one with reward zero and the other with a strictly negative reward. The single library policy uses the negative action. Actual GPI takes zero. Use a common helper with negative reward \(-2a\), and for each literal use a helper with negative reward \(-3a+a\ell(w)\).

At clause \(k\) the first action quits to the common helper. Each literal in that clause gives an action going with equal probabilities to its helper or to the next clause. After the last clause use a final state where the first option goes to the common helper and a second option pays \(-a/2\) immediately and ends. The library quits at every clause and takes the first option in the final state. Thus its value is \(-a\) at every clause and at the final state. The score GPI uses for a literal is
\[
             \tfrac14(-a-3a+a\ell(w))=-a+(a/4)\ell(w).
\]
Quitting scores \(-a\), so progression is selected precisely when some literal in the clause is strictly positive. At the final state GPI selects the immediate loss. The optimal return is zero everywhere, since quitting and then choosing zero at the helper is possible.

For an unsatisfiable formula, any \(w\) supplies a partial truth assignment by the signs of coordinate differences. If each clause had a positive literal this assignment could be completed to satisfy the formula. Thus GPI quits somewhere and never reaches the final loss. For a satisfying assignment, put mass \(1/n\) on each chosen sign and zero on its opposite. All clauses pass and the final loss is reached with probability \(2^{-m}\), giving discounted loss \((a/2)4^{-m}>0\). The initial state is the first clause. This finishes the coNP-completeness proof.

At fixed \(d\) verification is polynomial. The hyperplanes comparing each pair of library-action scores at a state, together with simplex facets, cut the simplex into polynomially many relatively open faces, including all lower-dimensional ones. One explicit enumeration successively inserts hyperplanes, keeping each nonempty sign vector using the strict-slack test above. At any stage an affine hull is fixed by at most \(d\) independent equalities, and the remaining hyperplanes cut it into at most \(\sum_{j=0}^d\binom{N}{j}\) full-dimensional regions for \(N\) hyperplanes, by the usual insertion recurrence. On each face the chosen policy is fixed. Its regret is a maximum of affine functions, one per deterministic competitor. The supremum on the face is therefore the largest value at a vertex of its closure. Enumerate vertices by solving fixed-size linear systems and use discounted MDP linear programming for the optimal value. Evaluate the face's policy even at a closure vertex whose own greedy choice differs.

For deterministic library **selection**, guessing the policies followed by this verification test yields a second-level polynomial-hierarchy upper bound when the library length is polynomially bounded. For arbitrary real stationary probabilities the decision problem has a direct existential-universal formula over the reals. Existentially specify policies and their successor vectors, enforcing the Bellman equations. Universally quantify task weights, greedy choices, a competing policy and their value tables, imposing the regret bound whenever the simplex, tie and Bellman constraints hold. The description has polynomial size for explicit \(k\). Section 7 matches the deterministic upper bound. The real-probability model has a separate upper bound.

## 7. One stored policy and two quantifiers

Here the policy itself encodes existential choices. The task encodes a universal challenge. Deciding whether a **deterministic** library of size one can have zero loss is \(\Sigma_2^P\)-complete. For an arbitrary real randomized library of size one the same lower bound holds. In the negative instances there is a uniform positive gap even for randomized libraries.

Use the following form of [two-quantifier satisfiability](https://link.springer.com/article/10.1007/s10288-021-00477-y). For a CNF \(\Psi(X,Y)\), is there an \(X\) such that no \(Y\) satisfies \(\Psi(X,Y)\)? For completeness, take a deterministic polynomial-time predicate in \(\exists X\,\forall Y\,R(X,Y)\). Construct its polynomial-size circuit uniformly in polynomial time. Introduce Boolean variables for its circuit gates and use the usual constant-size clauses per gate enforcing its truth table together with a clause requiring rejection. Add the gate variables to \(Y\). For fixed \(X\) the resulting CNF is satisfiable exactly when some original \(Y\) causes rejection. This also explains why the CNF here expresses the **failure** condition.

There are \(q\) variables in \(X\), \(n\ge1\) variables in \(Y\), and \(m\ge1\) clauses. Dummy variables or tautological clauses allow these lower bounds. Use \(d=2n+1\) task coordinates, one positive and one negative per \(Y\) variable and a test coordinate \(t\). As in §6 each universal literal has signed difference \(\ell(w)\) between its two coordinates. Set
\[
 \gamma=1/2,\qquad h=1-2t,\qquad
 \lambda=1/(16n),\qquad a=1/(100d).
\]
All rewards in the construction are in units of \(a\). All displayed affine functions on the simplex are linear features by using the vector of their vertex values. Their absolute values are at most 60, so each feature norm after scaling is at most \(60a\sqrt d\le1\).

Here are the helper states. Each allows a zero reward and the listed additional actions. Every helper action terminates after paying once.

* The common helper offers \(C=-2h\). A separate guard helper offers \(B=64t-4\).
* Each universal literal has a helper offering
  \[
       U_\ell=\frac{-(2-\lambda)h+\ell(w)-8\lambda}{1-\lambda}.
  \]
* Each existential variable has two shared helpers, one per sign. At **each** the extra options are \(H=-2h+1/2\) and \(L=-2h-1/2\). All occurrences of the same signed variable lead to the same helper.

Use a chain of clauses as before. Quitting moves to the common helper. A literal action goes to its helper with probability \(1-\lambda\) and to the next clause with probability \(\lambda\). At the first clause only, add an action going to the guard. After the last clause the final state has the choice between moving to the common helper and terminating with \(-1/2\) immediately. These are the only nonzero payments outside the helpers and the tests below.

Start uniformly at one of \(J=q+3\) states. These are the first clause, two test roots for the common and guard helpers, and one test root per existential variable. The two single-helper roots can enter their respective helper or terminate with \(1/2\) immediately. The test for a variable can enter either of its two signed helpers or terminate with \(1\) immediately. All entries and clause transitions pay zero.

**A winning assignment gives a deterministic library.** At the common, guard and universal helpers, store the displayed nonzero option, meaning the specified action even where its reward happens to vanish. For each variable, store \(H\) at the sign made true by \(X\) and \(L\) at the opposite sign. Store quitting at every clause and at the final state. Complete the unused tables arbitrarily. This solves all test roots since the largest stored entry value and the fallback together always attain the true optimum there.

For \(t\ge1/8\) the guard pays at least four, strictly above any return attainable from a different first-clause successor. Indeed \(|U_\ell|\le(3+8\lambda)/(1-\lambda)<4\), and the other non-guard rewards have magnitude at most \(5/2\). The guard is valued exactly. For \(t<1/8\), \(h>3/4\) and every non-guard helper has optimal value zero. A strictly positive guard is then chosen and is optimal. Otherwise the optimum at the first clause is zero. To see why the improved policy avoids the final loss, the stored next-state value on the chain is \(-h\). In units of \(a\gamma\), subtract the quit score from a literal score. The difference is
\[
       \ell(w)-8\lambda\quad\text{or}\quad
       \lambda h\ \pm\ (1-\lambda)/2,
\]
respectively. A false existential sign gives a strictly negative difference. Any advancing universal literal has positive signed difference, even at a score tie. Such signs are consistent across the whole chain. If all clauses allowed progression, some completion of those signs would satisfy \(\Psi\) at the given \(X\). Thus a clause strictly blocks all its literal actions. Quitting or taking the guard before reaching the final loss yields the optimum.

**Every sufficiently good library yields a winning assignment.** Suppose one stored policy, even randomized, has worst-task loss strictly below
\[
             \rho=\frac{a}{2J}(\lambda/2)^m .
\]
All component regrets are nonnegative. In the test for \(C\), choose a task with \(C=1+\lambda\). For the guard test choose \(B=1+\lambda\). For a variable test choose \(H=2+\lambda\), so \(L=1+\lambda\). Each test uses a feasible \(t\) and an arbitrary split of the remaining mass. On its designated task failing to enter would incur at least \(a\lambda/(2J)\) in total regret, exceeding \(\rho\le a\lambda/(4J)\) since \(m\ge1\). Therefore an entry must score at least the fallback. In the first two tests this forces probability at least \(1/(1+\lambda)\ge1-\lambda\) on the displayed helper action. In each variable test it forces probability at least \(1-\lambda\) on \(H\) at **one** of the signs, because every other action there pays at most \(1+\lambda\). Choose any such sign for the assignment \(X\). These probabilities are fixed across tasks and entry routes.

If \(\Psi(X,Y)\) holds for some \(Y\), set \(t=0\) and put \(1/n\) on the chosen sign for every universal variable. All chain successor values of the stored policy are at least \(-4\), since there is at most one nonzero payment and \(U_\ell\ge(-3-7\lambda)/(1-\lambda)>-4\) here. This holds even if the stored policy mixes at every clause. Compare scores before the common factor \(a\gamma\). Quitting scores at most \(-2+2\lambda\) and the guard at most \(-4(1-\lambda)\). A true universal literal scores at least
\[
      -(2-\lambda)+16\lambda-8\lambda-4\lambda
       = -2+5\lambda.
\]
A true existential sign has helper expectation at least \(-3/2-\lambda\), so its literal scores at least \(-3/2-5\lambda>-2+2\lambda\). Every clause strictly prefers some literal to quitting or the guard. At the final state the immediate loss is strictly preferred to going to the common helper. All earlier exits to helpers have actual reward zero, since GPI there chooses zero. Thus the loss is exactly \(\rho\) from the first clause's share of the starting distribution alone, so the total loss is at least \(\rho\), a contradiction.

This reduction is acyclic, has polynomial explicit size and uses \(O(m\log(2n)+\log J)\) bits for the gap. It works regardless of tie conventions. With deterministic libraries and lexicographic ties, the membership argument from §6 gives completeness, for singletons and therefore for an explicitly bounded variable budget. This holds both for zero and for a positive rational threshold given as input. We use \(\rho/2\), which depends on the instance and can be exponentially small in the clause count. The same construction proves hardness under either threshold for arbitrary randomized libraries. We leave the exact upper complexity class for unbounded real probabilities unsettled.

## 8. Two distinct failures of attainment

The two examples use \(d=2\), \(w=(x,1-x)\), \(F=1\), \(\gamma=1/2\), a single stored policy and lexicographic ties.

**Over tasks.** Give the initial state a first action paying \((1/2,-1/2)\) and entering a child, and a second action terminating at zero. The child offers \((1/2,1/2)\) or zero once, and the stored policy takes zero. The entry score is \(x-1/2\), while its value with improvement at the child is \(x-1/4\). Loss is \(\max(0,x-1/4)\) below \(1/2\) and zero from \(1/2\) onward. Its supremum \(1/4\) is never attained.

**Over libraries.** Start at one of two roots with equal probability. Both have a terminating fallback ranked first, followed by a zero-reward action entering a shared child. The child pays \(e_1\) or \(e_2\) once. The fallbacks pay zero at the first root and \((3/4,1/4)\) at the second. With probability \(p\) of the first child action in the library, both entry scores are \(q_p(x)=(p x+(1-p)(1-x))/2\), while actual entry returns are \(v(x)=\max(x,1-x)/2\).

If \(p=0\), the first root loses \(1/2\) at \(x=1\). If \(p>0\), set \(x=1/4-p/16\). At the second root entry beats the fallback by \(p/16\) in true return, but the score difference is \(p/16-p/4-p^2/16<0\). Every library therefore incurs positive loss. Yet for \(0<p<1\) the first root is always solved. Any mistake at the second loses at most \(v-q_p\le p/2\) in the only range where entry is truly better, \(x<1/4\). Worst loss from the starting distribution is at most \(p/4\). Thus even with rational probabilities the infimum is zero without any zero-loss library.

## 9. What changes in a game?

The cardinality and graph constructions share an observation at which different entry actions demand incompatible continuations. GPI can choose the right continuation once there. It may never enter, because the decision to enter evaluates a whole stored continuation before comparing it with a fallback. Adding a visible label for the source branch lets one stored policy condition on that label and removes the conflict in the coloring construction. This predicts an intervention on exact transfer, holding the task and optimal values fixed. It gives no sample-complexity bound for learning those successor features or for training a neural agent.
