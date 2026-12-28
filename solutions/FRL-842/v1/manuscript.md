# What a training distribution can certify about reward optimization

**Research manuscript · Human review pending**

An exact list of linear tests for safety can require exponentially many rows even for two actions. Checking one proposed training distribution is coNP-complete. Even with a promise of unsafety, a polynomial-time oracle that returns one violated row would give a polynomial-time algorithm for satisfiable 3SAT search. These results hold with deterministic transitions, a fixed discount and full support of the behavior policy.

The lower bounds have two different causes. In a collection of independent states, a list needs many rows even though one can check a distribution by sorting. In a second family, errors at a shared successor can affect many earlier decisions. The least expensive way to induce an optimizer with high regret then encodes a graph covering problem. This second family yields hardness with constant slack, including for behavior occupancies that explore every action with probability bounded below.

## 1. What is being certified?

Use the unregularized case of [Fluri et al., ICML 2025, Definition 2.1 and Theorem 3.5](https://arxiv.org/pdf/2406.15753v3#page=5). There are \(S\) states, \(A\ge2\) actions, a rational initial law, rational transitions and rational discount \(0<\gamma<1\). Every state is reachable under some policy. The rational true state-action reward \(R\) has range \(H>0\), and its maximum and minimum discounted returns satisfy \(J^+>J^-\). Use stationary randomized policies. Fix a rational threshold \(0<L<1\).

Write \(b(D)\) for the least cost \(\sum_{s,a}D_{sa}|r_{sa}-R_{sa}|\) of a real proxy \(r\) with **some** optimal policy \(\pi\) satisfying
\[
 J_R(\pi)\le J^+-L(J^+-J^-).
\]
This definition includes ties, even at states that other optimal policies avoid. We prove attainment below. At tolerance \(\epsilon>0\), safety means precisely \(b(D)>\epsilon H\). No lower bound on the coordinates of \(D\) is needed for the upper bounds. Calling a row violated includes equality.

The paper proves a finite strict matrix characterization and asks about redundant rows, efficient construction and finding a violated row in [Appendix C.3.5](https://arxiv.org/pdf/2406.15753v3#page=39). We separate three costs.

1. An explicit matrix acting directly on \(D\) can be constructed in \((eA^2)^S\) times polynomial bit complexity. The worst-case minimum number of rows is \(A^{\Theta(S)}\). More precisely it is at least \((\lfloor A^2/4\rfloor+1)^S\), and also \(\Omega((A(A+1)/2)^S/(A\sqrt S))\).
2. For one rational input \(D,\epsilon\), unsafety is NP-complete. A canonical violated row with a polynomial witness can be found with a polynomial number of NP queries. A search oracle can be hard even when its outputs need only be valid on the behavior slice at one fixed tolerance.
3. Allowing extra variables changes the question. There are examples with no small exact linear lift. A further consequence of a recent stable-set lower bound is an exponential lower bound even for simultaneous approximate linear and semidefinite lifts. Section 9 states exactly what approximation and which external result are used.

## 2. A direct list with controlled bit complexity

For \(V\in\mathbb R^S\) write
\[
 B_{sa}=e_s^\top-\gamma P_{sa},\qquad z_{sa}=B_{sa}V .
\]
For a deterministic policy \(\pi\) meeting the regret threshold put
\[
 c^\pi_{sa}(V)=(R_{sa}-z_{sa})_+
             +\mathbf 1_{\pi(s)=a}(z_{sa}-R_{sa})_+ .
\]
The proxy with Bellman maximum \(V\) closest to \(R\) coordinatewise, subject to \(\pi\) being greedy, is \(z_{sa}\) at chosen actions and \(\min(R_{sa},z_{sa})\) elsewhere. This gives exactly the cost vector \(c^\pi(V)\).

To see why global greediness suffices, take an arbitrary proxy and an optimizer for its initial law. Each discounted occupancy times its Bellman slack is nonnegative. Their sum is zero, so the policy uses only greedy actions at visited states. Complete the policy at unvisited states with greedy actions. In the MDP restricted to these action sets, minimize the true return. The discounted Bellman equation gives a deterministic minimizing policy with at least the original true regret, globally greedy for the proxy. Conversely a globally greedy policy is optimal for the initial law. Hence it suffices to minimize \(D\cdot c^\pi(V)\) over the indicated deterministic policies and all \(V\).

**Which values need testing?** Enumerate independent sets of \(S\) equations from \(B_{sa}V=R_{sa}\). For each solution insert the cost vectors for all high-regret policies. To prove sufficiency, consider a closed cell of the hyperplane arrangement containing some proposed \(V\). The objective for fixed \(\pi,D\) is affine there, bounded below by zero. The cell contains no line, because the rows for any single policy form the nonsingular matrix \(I-\gamma P^\pi\). If the active rows fail to span, move along a nonzero direction annihilating them, choosing the sign with nonpositive cost slope. Stop at the first new wall. If this ray never meets one, its slope is zero by boundedness below, and the opposite ray must meet one by full column rank. The new active row increases rank. This gives a tested vertex at no greater cost in at most \(S\) moves. At least one high-regret policy exists and every such policy can be made greedy by a suitable proxy. Thus
\[
 b(D)=\min_{\pi,J} D\cdot c^\pi(B_J^{-1}R_J).
\]
The list is independent of \(D,\epsilon\). Vanishing data weights cause no problem in this argument.

There are at most \(A^S\binom{SA}{S}\le(eA^2)^S\) pairs before removing duplicates. Solves for \(\pi\), ranks and determinants have polynomial bit complexity, by clearing denominators and applying the determinant bound. Optimal returns can be computed by the discounted Bellman linear programs. Thus the enumeration runs in time polynomial per candidate including its output. This is a worst-case bound. It gives no polynomial-delay guarantee relative to the irredundant rows of an easy instance.

If one basis \(J\) has \(j_s\) rows at state \(s\), all \(j_s\) selected equations have zero raise cost. For this basis they produce only one action type at that state when \(j_s>0\). The number of distinct rows is therefore at most
\[
 [x^S]\left[A+\sum_{j=1}^A\binom Aj(A-j+1)x^j\right]^S
   =[x^S]\left[(1+x)^{A-1}(A+1+x)-1\right]^S .
\]
For two actions, evaluation at \(x=\sqrt2\) bounds this by \((4+2\sqrt2)^S\). This step counts tuples of action types. The algorithm can still test every policy before merging rows.

**An exact minimum list for all tolerances.** After merging identical vectors, retain just those that uniquely minimize \(c\cdot D\) somewhere inside the simplex. For each \(c\) maximize \(t\) subject to \(\sum_i D_i=1,\ D_i\ge t\) and \((c'-c)\cdot D\ge t\) for every other row. A positive optimum is equivalent to retention. The complement of finitely many equality hyperplanes is dense in the interior, so the retained list still attains the same minimum everywhere by continuity. A sole remaining vector is retained automatically. Every other finite exact list must have the same lower envelope throughout the interior, since the attack price is positive there and the safety test ranges over all positive tolerances. In a relative open region where a retained vector uniquely minimizes, some vector of the competing list must agree with it on a relative open set. Otherwise finitely many proper hyperplanes would cover that region. Agreement there forces equality on the entire simplex, hence equality of the vectors by evaluation at its vertices. This proves minimality among **all** finite lists in the specified normalization. The LPs take polynomial time in the candidate list size. They need not be efficient in the final list size.

Rational inputs matter. For a single state with rewards \(0,\sqrt{2}/2,1\) and threshold \(1/2\), only the zero action is bad. There is an open region of data where the least expensive proxy ties all three at the middle reward. For instance choose masses \(0.4,0.4,0.2\) in order. The slope switches from negative to positive at the middle threshold. The uniquely active cost vector has irrational entries, so no finite rational matrix can work for all tolerances on this real-reward example. The real-valued row formula and the counting bound still apply.

There is a useful detail for reproduction. The slack signs in [Eq. (48) and Algorithm 1](https://arxiv.org/pdf/2406.15753v3#page=37) should be checked starting **after** the value coordinates. With one-based indexing, the printed line 22 includes the last value coordinate. On a single loop with rewards \(-2,-1\), \(\gamma=1/2\) and \(L=1/2\), both candidate values are negative. Testing their signs can discard every row, even with cheaper action mass \(1/5\) and \(\epsilon=1/4\), where a tie is affordable. Our algorithm places no sign restriction on values.

## 3. Counting indispensable rows

Here is the separation argument used throughout. Suppose \(N\) distributions are unsafe at the same tolerance and the average of every distinct pair is safe. Every distribution must violate some row. If two violated the same row, their average would violate it. Thus any exact list of affine tests in the original coordinates needs at least \(N\) rows, even when the list is tailored to this tolerance. It is enough for each distribution to make one row tight and all other distinct rows strict in a particular description, with a different tight row for each distribution.

Consider isolated deterministic self-loops, discount \(1/2\) and a uniform start. Write \(d_{si}=S D_{si}\) and use only witnesses with \(\sum_i d_{si}=1\). They are discounted occupancies of full-support stationary behavior policies. Statewise conditional costs are averaged across states.

**Two actions.** Set true rewards to zero and one, \(L=1-1/(2S)\) and \(\epsilon=1/4\). An unsafe deterministic optimizer must choose the bad action in every state. At a state the least cost of inducing this choice is the smaller of the two action masses. The triangle inequality proves necessity and a tie achieves it. For each binary word give the indicated action at each state mass \(1/4\), the other \(3/4\). Every word is exactly on the unsafe boundary, and its average with a different word is safe. This proves the \(2^S\) lower bound, although checking a distribution takes a sum of minima. For general \(L\) it suffices to sort these minima and sum the cheapest \(\lceil SL\rceil\).

**Many actions.** Put \(b=\lceil A/2\rceil\), \(g=\lfloor A/2\rfloor\). Take \(b\) bad actions of reward zero and \(g\) good actions of distinct rewards \(1/2\le r_1<\cdots<r_g=1\). Use \(L=1-1/(4S)\) and \(\epsilon=1/(32A)\). Every high-regret deterministic policy still chooses a bad action everywhere. At a state, inducing bad action \(j\) at maximum proxy reward \(v\ge0\) costs at least
\[
 d_j v+\sum_i d^{\rm good}_i (r_i-v)_+ .
\]
This is attained by tying \(j\) at \(v\) and lowering rewards above it. Negative thresholds are dominated by zero. A minimum occurs at \(v=0\) or some \(r_k\). The first gives one row common to all bad choices. This gives \(bg+1\) local rows.

For \(A\ge3\) there are at least two bad actions. To isolate \((j,k)\), use provisional masses \(1\) on \(j\), \(2\) on good action \(k\), and \(1/(2g)\) on each other good action. The cost \(c\) at \(r_k\) lies in \([1/2,3/2]\). The cost curve decreases strictly up to this threshold, then increases strictly, by comparing \(1\) to the total mass above the threshold on each side. Scale these masses by \(\epsilon/c\) and distribute the remainder equally over the other bad actions. Each of those now outweighs \(j\), since at most \(7\epsilon\) has been used and \(2\epsilon(b-1)<1-7\epsilon\). Thus the specified local row alone costs \(\epsilon\). For the zero threshold use equal good masses with reward-weighted sum \(\epsilon\) and split the rest equally over bad actions. Each bad mass exceeds the entire good mass, at most \(2\epsilon\). This isolates the zero row. Combine the witnesses independently across states and use the midpoint argument. Hence at least \((bg+1)^S\) rows are necessary, including at \(A=2\) by the first example.

With one state this is the exact maximum. When \(b\) actions meet the regret threshold, all rows for maximum reward at or below the highest true reward of such an action are dominated by choosing that action at its own true reward. At each strictly higher threshold there are at most \(b\) choices, and at most \(A-b\) such levels. This also covers tied true rewards.

## 4. A larger family on one regret level

The following refinement gives the leading exponential base for fixed \(A\) within the class of independent states. Set \(r_i=(i-1)/(A-1)\) for all actions, put \(\Delta=1/(A-1)\) and take \(\epsilon=\Delta/(128A)\). At each state choose an action \(j\) and threshold \(r_k\), where \(j\le k\). The cost is
\[
 d_j(r_k-r_j)+\sum_{i>k}d_i(r_i-r_k).
\]
Thresholds below \(r_j\) cannot improve this minimum, and intermediate levels can be moved to an endpoint. Thus there are at most \([A(A+1)/2]^S\) candidates in the independent-state problem, even for nonuniform starts and other reward orders.

Take all pairs of vectors \((j_s,k_s)\) with
\[
 \frac1S\sum_s(r_{k_s}-r_{j_s})\ge\frac16.
\]
Choose a most numerous layer \(K=\sum_s(j_s-1)\) among these. Use \(L=1-(K+1/2)/(S(A-1))\). This lies strictly between zero and one, and high regret means the chosen rank sum is at most \(K\).

Fix a pair of vectors on this layer. Assign preliminary mass \(u\) to the chosen action at each state where \(j_s<k_s\), and \(u/(2A)\) to every action above \(k_s\). Divide the remainder equally among all other ranks up to \(k_s\), including \(j_s\) if it equals \(k_s\). The target cost at this state is \(u\alpha_s\), where
\[
 \alpha_s=r_{k_s}-r_{j_s}+\frac1{2A}\sum_{i>k_s}(r_i-r_{k_s}).
\]
Take \(u=\epsilon/\overline\alpha\), with the bar denoting the state average. Then \(u\le6\epsilon\). Each large mass exceeds \(1/(2A)\). For the fixed chosen action, the cost decreases strictly up to \(r_{k_s}\) when there is a lower admissible threshold, since the mass at \(k_s\) outweighs \(u\). It increases strictly above \(r_{k_s}\), since the mass of the chosen action exceeds the total above \(k_s\).

If a competing high-regret tuple downgrades the chosen rank by \(d>0\) at this state, the new rank and \(k_s\) both have large mass. Making the new action beat or tie \(k_s\) costs at least \(d\Delta/(2A)\). The original local cost was at most \(9\epsilon<\Delta/(8A)\). Thus the downgrade adds at least \(3d\Delta/(8A)\). Any upgrade can save at most \(\Delta/(8A)\). There are no more upgraded states than total downgrade units by the regret constraint. Consequently all competitors cost strictly more, except the identical tuple. The target costs exactly \(\epsilon\) on average, giving the required witnesses.

Under uniform independent choices of the \(A(A+1)/2\) local pairs, the mean gap is \(1/3\) by summation. The probability of an average gap at least \(1/6\) is at least \(1/5\), since gaps are at most one. The variance of the rank sum is at most \(S(A-1)^2/4\). Chebyshev gives probability at most \(1/16\) outside a window of radius \(2(A-1)\sqrt S\) around its mean. A constant fraction therefore lies in the required set within \(O(A\sqrt S)\) layers. The largest layer and the midpoint argument prove the second lower bound. The remaining polynomial factor and the exact base for general dynamics are separate questions.

## 5. A single input and the role of shared successors

Unsafety belongs to NP. A witness consists of a high-regret deterministic policy and \(S\) independent indices from Section 2. Verify the regret by rational planning, solve the square system and check the one inequality. A polynomial-time algorithm with an NP oracle can either certify safety or fix witness bits by prefix queries and output a violated row. This avoids building the list.

For hardness let \(G\) be a simple graph with \(n\) vertices, \(m\ge1\) edges and no isolated vertices. Each edge is a state, with zero reward and two actions leading deterministically to its endpoints. At each vertex two self-loop actions have true rewards zero and one, respectively bad and good. Start uniformly at the edges and use discount \(1/2\). Then \(J^-=0,J^+=1\) and normalized regret is the probability of taking the bad action after routing to a vertex.

Suppose the data masses of the bad and good actions at vertex \(v\) are \(d_v\le g_v\). All statements here use this ordering. For a proxy \(r\), call \(v\) flipped if \(r_{v,0}\ge r_{v,1}\). For each flipped vertex,
\[
 d_v|r_{v,0}|+g_v|r_{v,1}-1|\ge d_v.
\]
An optimizer can take a bad action only at such a vertex, except on null histories. Whatever it does on edges, its regret is bounded by the total initial mass of edges incident to the flipped set. Conversely raise the bad reward to one just on a chosen set \(C\). The optimal values at vertices all coincide. Leave edge rewards at zero, route to \(C\) whenever possible and choose the bad action there. This gives an optimizer of exactly that regret at cost \(d(C)\). The same argument holds for arbitrary initial edge masses. Thus the exact worst regret is a maximum-coverage objective. In particular covering every edge is equivalent to a vertex cover. Ties are the reason the endpoint is included.

At \(L=1-1/(2m)\), uniform \(D\) and \(\epsilon=(k+1/2)/(2(n+m))\), unsafety is equivalent to a vertex cover of size at most \(k\). The unweighted construction alone proves NP-hardness.

**Fixed constants and behavior data.** For a stronger version take a graph of maximum degree at most five with a target size \(1\le k\le m\). Add \(m\) new pairwise disjoint edges on fresh vertices. Call this the real graph. The budget in vertices becomes \(K=k+m\). Include a dummy edge, both of whose actions lead to one dummy vertex of the usual kind. The start gives the dummy edge mass \(1/2\) and each real edge mass \(1/(4m)\). Use the fixed constants
\[
 L=1/2,\quad\epsilon=1/64,\quad\gamma=1/2.
\]
Take normalized discounted behavior occupancy \(D=(1-\gamma)\sum_{t\ge0}\gamma^t\Pr(s_t,a_t)\) with uniform behavior at all edges and at the dummy vertex. The real marginal at \(v\) is \(\deg(v)/(16m)\). Assign bad mass \(a=\epsilon/K\) and good mass the remainder. Since \(m\le K\le2m\), the bad action propensity is between \(1/40\) and \(1/4\). The dummy costs \(1/8\) to flip. Thus unsafety is equivalent to covering the real graph for at most \(K\) vertices, or the original graph for at most \(k\). The reduction uses only polynomial-bit rationals.

For completeness the required bounded-degree reduction starts with a 3CNF formula. Replace multiple uses of a variable by separate copies with a cycle of implications between successive copies, padding each implication to length three by repeating its consequent. This preserves satisfiability and each copy occurs at most four times. Take one disjoint edge per variable and one disjoint triangle per clause. Join each occurrence vertex to the variable vertex labelled by its **negated** literal. An independent set has size at most the number of variables plus the number of clauses. Equality requires one vertex per edge and triangle. Selecting the true variable literal and one true occurrence in each clause attains equality, and the converse reads off a satisfying assignment. The complementary target cover size is variables plus twice clauses, at most the number of edges. The maximum degree is at most five. Instances without clauses are trivial. This proves coNP-completeness of safety under the fixed constants.

## 6. Can finding a single row be easier?

**No, in the sense of polynomial-time solvability.** Consider even a promise oracle taking only unsafe instances and returning any polynomial-bit affine function \(f\) with \(f(D)\le0\) at the query and \(f(D')>0\) on all safe points at this very tolerance. It can be restricted to testing the behavior occupancies with propensities at least \(1/64\). This is weaker than requiring the row to belong to one globally exact matrix. Here is a polynomial-query reduction from finding a satisfying assignment, with all queries promised unsafe on satisfiable inputs.

Use the formula graph above. Under the satisfiability promise the minimum cover size \(k\) is known. Work with the unpadded residual graph, deleting isolated vertices. At each stage with at least one edge, pad it afresh as in Section 5. Query at the constructed occupancy \(D\). The least attack cost is **exactly** \(\epsilon\).

Let \(z_i\) add one unit to the bad coordinate and subtract one from the good coordinate at original vertex \(i\). Write \(p_i\) for the linear part of \(f\) evaluated on \(z_i\), and \(z=\sum_i z_i\) over the \(n\) unpadded vertices. Use \(u=a/(8n)\). Two distributions suffice for the argument. Neither is queried.

* At \(D+uz\), every real cover costs at least \(\epsilon+ku\), since it takes at least \(k\) original vertices. Consequently \(f(D)+u\sum_i p_i>0\), so the largest \(p_i\) is positive.
* Choose any maximizing \(i\). If it belongs to no minimum cover of the unpadded graph, consider \(D-(a/4)z_i+uz\). Every minimum real cover omits \(i\) and still costs \(\epsilon+ku\). Every larger one costs at least \(\epsilon+3a/4\). This point is safe, yet its score is at most
\[
 f(D)-\tfrac a4 p_i+u n p_i\le-\tfrac a8p_i<0 .
\]

Both distributions are genuine occupancies since self-loop action choices preserve each marginal. The bad action retains at least three quarters of its old propensity and at most nine eighths, so every propensity exceeds \(1/64\) and bad actions remain cheaper. This proves the maximizing vertex belongs to a minimum cover. Delete the vertex and its incident edges, reduce \(k\) by one and drop isolates. The optimum drops by exactly one by restriction and extension. Continue until no edges remain. Complement the recovered minimum cover to read off an assignment. The argument requires no consistency between successive oracle responses. On unsatisfiable inputs the reduction has no oracle promise, but a polynomial-time implementation can be run with its polynomial clock and its final assignment checked. Only a satisfiable formula can pass.

**Witnessed search.** Returning a violated canonical row together with the policy and independent equations from Section 2 is FNP-complete. Here FNP means a polynomially balanced search relation with a polynomial-time verifier. The one-call reduction uses the original padded instance. A canonical proxy at the budget must flip a real cover of at most \(K\) vertices. Discarding the padding leaves a minimum cover of the formula graph. Every valid witnessed output thus decodes an assignment. The preceding proof for bare rows uses polynomially many calls.

One call also suffices for a bare row promised to be canonical, including any row of a minimum universal list from Section 2. At the tight input exactly \(K\) real vertices must flip. At each, the good mass is strictly larger than the bad mass. Equality in the local cost bound forces the good reward to remain one and the bad reward to rise to one. This uses the entire budget. Full support excludes changes elsewhere. Thus a tight canonical row has unit entries exactly on the bad cells of the selected cover, which can be read off directly. A redundant affine separator need not have this structure.

The same one-call conclusion holds if a globally valid row is returned with a certificate of its validity as follows. Let \(\mathcal C\) be the finite canonical list. Such a row \(c\) satisfies
\[
 c\in\operatorname{conv}(\mathcal C)+\mathbb R_+^{SA}.
\]
Indeed, global validity gives \(c\cdot D\ge b(D)\) for every full-support \(D\) by letting the positive tolerance approach \(b(D)/H\). Here \(b(D)>0\), since the minimum is attained and a zero-cost attack would use \(R\) itself. Extend to the boundary by continuity. If the displayed inclusion failed, strict separation from the closed upward hull would give a nonnegative linear functional contradicting this bound after normalization. The converse follows by taking a convex combination. Carathéodory and rational basic feasibility give a certificate of polynomial bit length, using at most \(SA+1\) witnessed rows and nonnegative slack for polynomial-bit \(c\). At the tight query every positive-weight constituent is tight, so one constituent suffices to decode the assignment.

## 7. Constant slack with exactly uniform data

In this section \(D\) assigns equal mass to every state-action pair. It is also the behavior occupancy under uniform random actions. The bad witness can use bounded rewards and a fixed positive gap between best and second-best actions at **every** state.

We give the gap source explicitly because a hardness ratio quoted in isolation need not specify the promise reduction. In [Chlebík and Chlebíková, TCS 2006, Theorems 2 and 17, pp. 4 and 23 of the author PDF](https://pure.port.ac.uk/ws/portalfiles/portal/1887750/3DM_JOURNAL_revision_old.pdf#page=23), fix the occurrence parameter large enough for gap \(1/8\) and fix the cubic consistency gadget from [§3.1](https://pure.port.ac.uk/ws/portalfiles/portal/1887750/3DM_JOURNAL_revision_old.pdf#page=15). Use the cyclic repetition to balance occurrences and the [3-regular construction in §5](https://pure.port.ac.uk/ws/portalfiles/portal/1887750/3DM_JOURNAL_revision_old.pdf#page=25). Their parameter \(g=M(H)/k\) is at most \(40.4\). The constructed cubic graph has order \(n=(2g+16)qk\) and independence number \(qk(g+6+\mathrm{OPT})\), where \(\mathrm{OPT}\) is a fraction of satisfiable equations. The hard cases have \(\mathrm{OPT}>7/8\) and \(\mathrm{OPT}<5/8\). Taking complements, the minimum cover size \(\tau\) therefore satisfies one of
\[
 \tau < (c-\delta)n,\qquad \tau > (c+\delta)n,
 \quad c=1-\frac{g+27/4}{2g+16},\qquad \delta=1/1000 .
\]
Indeed \(1/[8(2g+16)]>1/1000\). The gadget is fixed independently of the input. This gives a fixed rational \(c\) and a polynomial reduction.

Use the original edge construction **without** the dummy. Change the discount to \(2/5\). Now \(m=3n/2\). An edge-action cell has behavior mass \((1-\gamma)/(2m)=1/(5n)\). A vertex is reached at time one with probability \(3/(2m)=1/n\), so each vertex-action cell has mass \(\gamma/(2n)=1/(5n)\) as well. The true return range becomes \(2/3\), leaving normalized regret equal to the fraction routed to bad actions.

Set \(\epsilon=c/5\), \(L=1-\delta/4\).

* In the small-cover case, raising bad rewards on a minimum cover costs less than \(\epsilon-\delta/5\). Lower the good reward at each of these vertices by \(\delta/5\). At each edge pay \(\delta/5\) on just one action going to the cover. Since the number of altered cells in this second step is at most \(n+m=5n/2\), the additional cost is at most \(\delta/10\). All rewards are in \([0,1]\). All vertex maxima are still one. The proxy has Bellman action gaps at least \(\delta/5\) at the edges and vertices. Every proxy optimizer now has normalized regret one at error below \(\epsilon-\delta/10\). Decisions on null histories are irrelevant.
* In the large-cover case even error \(\epsilon+\delta/20\) can flip at most \((c+\delta/4)n\) vertices. If these miss \(u\) edges, adding one endpoint per missed edge completes a cover. Thus \(u>3\delta n/4\). Every proxy optimizer has normalized regret strictly below \(1-\delta/2\).

Consequently estimating worst normalized regret at the nominal budget to two-sided additive error \(\delta/4\) is NP-hard. The constants express a worst-case asymptotic obstruction. They do not estimate the safety of a given learned reward in a particular environment.

## 8. Lifts for one fixed environment and many training distributions

A decision lower bound across different graphs leaves open a very different possibility. After arbitrary preprocessing of a particular MDP, could a small system with auxiliary variables certify every distribution? We use the number of scalar inequalities for LP lifts and the total positive-semidefinite matrix order for SDP lifts. Free affine equations are allowed. A lift accepts a point if there exist values of its auxiliary variables satisfying the system.

Fix an \(n\)-vertex graph \(G\) of maximum degree at most a constant \(\Delta\ge1\). Add a private leaf \(i'\) to every vertex \(i\). The new graph has \(m'\) edges, where \(n\le m'\le(\Delta+1)n\). Use the dummy construction with discount \(1/2\), half the initial mass on the dummy and the rest uniform on the real edges. The number of states is \(2n+m'+2\). Write
\[
 \epsilon=\frac1{64(\Delta+1)},\qquad a=\epsilon/n,\qquad \rho=1/2.
\]
For \(0\le w_i\le1,\ 0\le t\le2n\), put
\[
 D(i,0)=a(1+\rho t/n),\qquad
 D(i',0)=a(1+\rho t/n-\rho w_i).
\]
As before, edge and dummy behavior is uniform. The vertex marginal \(d_j=\deg(j)/(8m')\) lies between \(8a\) and \((\Delta+1)/(8n)\). Each bad mass is between \(a/2\) and \(2a\). Thus the bad action is cheaper, and both propensities are at least \(4\epsilon/(\Delta+1)>0\). These are affine coordinates in the behavior-occupancy polytope.

Put \(\alpha(w)=\max_{I\ {\rm independent}}\sum_{i\in I}w_i\). In a minimum cover of the augmented graph one can keep exactly one member of each vertex-leaf pair. If both are present the leaf can be removed. The original vertices omitted must form an independent set. Conversely every independent set can be omitted by selecting the corresponding leaves. Thus the exact minimum cost of reaching normalized regret \(1/2\) is
\[
 b(D)=\epsilon+a\rho(t-\alpha(w)).
\]
The dummy alone costs \(1/8\), larger than even \(2\epsilon\). Hence this slice of the safe set at threshold \(1/2\) is the strict epigraph \(t>\alpha(w)\) within the box. Its closure gives the weak epigraph. Restricting the closure of the whole safe set gives the same slice by continuity of the finite minimum and approximation from above in the box.

**Exact linear lifts.** Suppose the weak epigraph has a lift with \(r\) inequalities. Consider
\[
 Y=\{y\in[0,1]^n\mid w\cdot y\le t\text{ throughout the epigraph in the box}\}.
\]
This is the stable-set polytope. It contains every stable-set indicator. Conversely, a separating linear functional against their convex hull can be made nonnegative by zeroing its negative coordinates, since any subset of a stable set is stable and \(y\ge0\). Scale it to the unit box. Evaluation at \(t=\alpha(w)\) then contradicts membership in \(Y\). LP duality expresses the universal inequality defining \(Y\) by one multiplier per lifted inequality, linear equations and a dual objective condition. With the cube constraints this costs at most \(r+2n+1\) inequalities. Restricting the original formulation to the box costs only \(2n+2\) more.

[Göös, Jain and Watson, Theorem 1 and §4.4](https://arxiv.org/pdf/1604.07062#page=10) give a bounded-degree family requiring \(2^{\Omega(n/\log n)}\) inequalities for its stable-set polytopes. This already proves the corresponding exact lower bound with fixed thresholds. For a nonempty lift with strict linear tests, relax those inequalities. Mixing any relaxed feasible point with a fixed strictly feasible one makes it a limit of originally feasible points. Projection after relaxation thus lies in the closure, and all strict points are included. The same argument for \(Y\) applies by continuity. No uniform algorithm assumption enters this size bound.

## 9. Constant-error formulations

Here is a stronger statement conditional on the stable-set theorem of [Pelleriti and Pokutta, preprint v1, Appendix B.1](https://arxiv.org/pdf/2612.35578v1#page=38). We use their fixed-graph bound **at factor two**, with instances all binary weight vectors. We do not use an approximation claim for a graph-dependent objective or assume that ordinary NP-hardness implies extension complexity.

Fix small constants \(0<\delta<1/2\) and \(\eta=\rho\delta/[16(\Delta+1)]\). In the same box, write \(b\) for the cost of full real coverage as above.

* If \(t\le\alpha(w)-\delta n\), then \(b\le\epsilon-\epsilon\rho\delta\). The optimizer with regret \(1/2\) is feasible even at that smaller budget.
* If \(t\ge\alpha(w)+\delta n\), then \(b\ge\epsilon+\epsilon\rho\delta\). An optimizer attaining regret at least \(1/2-\eta\) under error at most \(\epsilon+\epsilon\rho\delta/4\) would have to leave at most \(2m'\eta\) real edges uncovered by flipped vertices, since the dummy is unaffordable. Completing the cover by one endpoint per missed edge costs at most \(4am'\eta\le\epsilon\rho\delta/4\). This contradicts the lower bound on \(b\).

A formulation may behave arbitrarily outside these two promises. It need only reject the first group and accept the second. These cases have constant slack in both tolerance and regret around \((\epsilon,1/2-\eta/2)\). This is a simultaneous guarantee across data distributions for a fixed MDP.

Intersect its accepted set with the affine slice and the box to obtain \(K\). Then
\[
 \{t\ge\alpha(w)+\delta n\}\subseteq K
 \subseteq\{t\ge\alpha(w)-\delta n\}
\]
within the box, and both inclusions survive closure. Put
\[
 Y=\{y\in[0,1]^n\mid w\cdot y\le t+\delta n
                 \text{ for all }(w,t)\in K\}.
\]
All stable-set indicators belong to \(Y\). Since \(t=\alpha(w)+\delta n\) is in range and accepted,
\[
 \sup_{y\in Y}w\cdot y\le\alpha(w)+2\delta n.
\]

A lift for \(K\) gives one for \(Y\) of the same size plus \(O(n)\). For clarity, after including scalar nonnegativity conditions as diagonal blocks and eliminating affine equalities, write a proposed SDP as \(A_0+\sum_j u_j A_j\succeq0\) with \((w,t)\) affine in \(u\). Restrict to the minimal face containing its feasible slacks. A finite convex combination of feasible matrices has range spanning all feasible ranges, so the reduced block has a strictly feasible point. Imposing vanishing on the omitted subspace uses only equations. For fixed \(y\), write \(t+\delta n-w\cdot y=q_0(y)+\sum_j q_j(y)u_j\). Its infimum is finite because the projected box is bounded. Conic strong duality with attainment on the dual side makes validity equivalent to the existence of a matrix \(Z\succeq0\) with
\[
 \langle A_j,Z\rangle=q_j(y),\qquad \langle A_0,Z\rangle\le q_0(y).
\]
These are affine constraints in \(y,Z\). The zero-dimensional face is just a system of equalities. The same proof works for LPs with diagonal blocks via nonnegative multipliers. Ordinary strict affine or positive-definite tests may first be relaxed by mixing with a feasible point satisfying them strictly. One only needs the resulting projection to lie in the closure of the original projection. No closedness assumption on an SDP projection is necessary.

Apply the cited theorem at factor two to obtain absolute \(c_0>0,\Delta\) and, for each sufficiently large \(n\), a graph of degree at most \(\Delta\) requiring SDP matrix order or LP inequality count at least \(\exp(c_0 n)\). Choose \(0<\kappa<1/2\) with binary entropy in natural units \(h(\kappa)<c_0/2\), then choose \(0<2\delta<\kappa/(\Delta+1)\). For a binary weight \(w\) on more than \(\kappa n\) vertices, greedy coloring gives \(\alpha(w)\ge\kappa n/(\Delta+1)\). Our additive bound for \(Y\) therefore implies a factor of two. For the remaining binary weights impose the exact valid inequalities \(w\cdot y\le\alpha(w)\) directly. Their number is at most \(\exp(nh(\kappa))\), by the binomial bound obtained by summing the corresponding Bernoulli probabilities. These inequalities may be chosen nonuniformly. Every independent-set indicator is still represented by a single feasible point giving all its original objective values. This meets the precise formulation model of the cited theorem. Subtracting the additional rows still leaves an exponential lower bound. Since \(S=\Theta(n)\), it is \(2^{\Omega(S)}\).

Conversely at these binary actions Section 2 gives \(2^{O(S)}\) linear rows. Even weak tests suffice under the promise, by using the nominal budget and a regret threshold strictly between the two cases. Thus, conditional on the cited theorem, the order in the exponent is sharp. This statement concerns a **single lifted representation** for many inputs. It does not preclude small problem-specific sufficient tests that abstain on some safe distributions.

## 10. What the reductions establish

The matrix existence result, the deterministic-policy reduction and the earlier enumeration are due to Fluri et al. The direct count here comes from minimizing each off-policy coordinate before searching over value-space bases. This reduces the enumeration, especially for many actions. The proofs of row necessity, hardness and promised search use different properties of the same minimum attack cost.

A closely related predecessor is [Ben-Porat et al., AAAI 2024, Theorem 3](https://arxiv.org/pdf/2401.00298v1). There a principal has an independent payoff and can offer nonnegative bonuses to influence a best response. Here the evaluation reward is tied to the center of the signed error ball. Our hardness proof allows arbitrary signed proxy changes while the exhibited attacks can stay in the unit interval. The distinction matters for the lower bound on what *any* proxy can do.

The formal checks address selected mathematical steps as detailed in the scope record. The complexity reductions, enumeration and extension-complexity arguments also use written reasoning. No conclusion here about entropy-regularized optimization or a learner restricted to a parametric reward class follows without further work.
