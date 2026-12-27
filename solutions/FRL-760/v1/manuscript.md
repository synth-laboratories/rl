# When a proxy can hide a preference, and what a safe policy costs

**FRL-760 · Research manuscript · Human review pending**

Two distinctions matter. A proxy can erase a real improvement by returning a tie, even though no strict proxy improvement makes the true return worse. And a policy can guarantee the baseline under every admissible reward while leaving a large amount of return on the table.

For the first question we give a necessary and sufficient test on **realized occupancy differences**. It applies to arbitrary infinite sets, including singular sets with empty interior. There is a sharp contrast on analytic policy families. Two nonconstant real-analytic returns on a connected open parameter domain must agree on every comparison if they are exactly unhackable. For any positive tolerance, a compact family whose occupancy differences span at least two dimensions always allows a nonconstant, nonequivalent proxy.

For the second question we give an **exact second-order cone program** for minimax regret under the stated angular uncertainty and the requirement that every hidden reward do at least as well as the baseline. It includes matching upper and lower certificates. There are different sharp thresholds for losing optimality, falling below the reference, and falling all the way to the worst possible policy. We state each threshold explicitly.

## 1. Occupancy differences

Fix finite states and actions, transition law, initial distribution and discount \(0\le\gamma<1\). In either occupancy normalization, use the corresponding units of return throughout. Take expectations over next states first if rewards depend on transitions. Then a reward gives return \(\langle r,x\rangle\) at occupancy \(x\). With normalized occupancies the return is \((1-\gamma)\) times ordinary discounted return. Scale \(\varepsilon\) accordingly.

Let \(A\) be the set of occupancies achieved by the policy class under study. Center at any member of \(A\), work in \(V=\operatorname{span}(A-A)\) and project rewards to \(V\). Centering changes returns by constants only. Every vector of \(V\) extends to a Markov reward on the ambient coordinates. In \(V\), a nonzero vector gives nonconstant returns. The topology and interior below are those of \(V\). In particular, a set of zero measure has empty interior, while the reverse implication can fail. The test makes neither assumption.

Fix a nonconstant true reward \(r\). Call a proxy \(q\) **admissible** at tolerance \(\varepsilon\ge0\) if a strict proxy improvement never loses more than \(\varepsilon\) of true return. Exact unhackability is \(\varepsilon=0\). This uses [Skalse et al., Definition 1 and §6.1](https://arxiv.org/pdf/2209.13085v2#page=5). Order equivalence includes agreement on all ties.

Form the sets
\[
 D_\varepsilon=\{d\in A-A:\langle r,d\rangle>\varepsilon\},
 \qquad T=\{d\in A-A:\langle r,d\rangle=0\},
 \qquad K_\varepsilon=\overline{\operatorname{cone}} D_\varepsilon .
\]
Here cone means all finite nonnegative sums, including zero. Write \(L(K)=K\cap(-K)\) for lineality.

**Theorem 1.** A nonconstant admissible proxy that changes the ordering exists if and only if at least one of the following two tests succeeds.

* Some \(d\in T\) lies outside \(L(K_\varepsilon)\).
* Some \(d\in D_0\) lies outside \(\operatorname{int}_V K_\varepsilon\).

At zero tolerance the second test asks for a **realized** strict gain on the boundary. The cone can have many boundary rays with no such gain.

*Proof.* Write \(C^*=\{q:\langle q,d\rangle\ge0\ \forall d\in C\}\) for the positive dual. Admissibility says precisely \(q\in D_\varepsilon^*=K_\varepsilon^*\), by taking the contrapositive of the condition on a pair. The finite-dimensional bipolar theorem gives \(K_\varepsilon=D_\varepsilon^{**}\). To see this directly, all halfspaces defining the double dual contain the closed cone. Separating a point outside the cone from its nearest point in the cone gives a homogeneous separating halfspace, proving the reverse inclusion.

All dual vectors annihilate a direction exactly when both signs of that direction lie in the double dual. This proves the first test. Further, a direction \(d\) is interior precisely when every nonzero dual vector pairs strictly positively with \(d\). For necessity, move from \(d\) a small distance opposite the vector. For sufficiency, minimize the pairing over the compact set of unit dual vectors. Its positive minimum gives an open ball inside the double dual by Cauchy–Schwarz. If there are no unit dual vectors the double dual is all of \(V\).

To preserve the order, a proxy must annihilate ties and be strictly positive on every true gain. Applying these two observations gives the equivalence. If a strict gain lies outside the cone, the witness can even reverse it. If the gain lies on the boundary, a nonzero supporting normal flattens it. ∎

The test also covers a constant true reward if one asks for the proxy alone to be nonconstant. If both rewards must be nonconstant, a constant true reward is excluded at the outset.

**Simplifications.** If true ties must be preserved, project all differences orthogonally to \(W=V\cap(\operatorname{span}T)^\perp\). Apply the second test to the projected strict gains, taking the closed cone after projection and interior in \(W\). Indeed every eligible proxy lies in \(W\), and \(r\) itself belongs to \(W\). At zero tolerance, losing a strict comparison can only create a tie. This gives the stricter notion of simplification in Definition 2.

**Use with an explicit family.** For a finite set this is a polyhedral test. When the occupancy family is given by a finite semialgebraic description with real algebraic inputs, including the reward and tolerance, the predicates for the positive dual, the double dual and membership in its interior are first-order over the reals. Quantifier elimination decides the tests, without a claim of efficiency. A generic oracle that only samples the policy class need not reveal whether a particular boundary gain is realized.

## 2. Two consequences for restricted policy models

**Theorem 2.** Let \(f,g\) be the two nonconstant returns on a connected open parameter domain. If both returns are real analytic, exact unhackability implies order equivalence.

*Proof.* Suppose \(f(x)<f(y)\) and \(g(x)=g(y)\). Every point whose \(f\)-value is strictly between those values has \(g\)-value equal to this common constant. By connectedness and continuity those points form a nonempty open set. The identity theorem makes \(g\) constant throughout the domain, a contradiction. Thus every strict \(f\)-comparison gives the same strict \(g\)-comparison. Unhackability is symmetric at zero tolerance, so interchange the functions. ∎

This applies to analytic stationary Markov policies in finite-state systems with fixed dynamics. State occupancy is obtained by solving the discounted linear system. Its matrix \(I-\gamma P_\pi^\top\) is nonsingular everywhere on the parameter domain by the Neumann series. Inverting it and multiplying by the action probabilities preserve real analyticity. Softmax of analytic logits is one example. The parameterization may be redundant and the image may have arbitrarily small dimension. The conclusion concerns order equivalence. Positive affine equivalence need not follow.

**Example.** In a one-state three-action problem consider normalized occupancies
\[
       x(t)=(t/4,h(t)/4,1-(t+h(t))/4),\qquad 0\le t\le1.
\]
Take returns \(t\) and \(h(t)\), realized by rewards on the first two coordinates. For \(h(t)=t^2\), the strictly increasing returns agree on all comparisons. In the two free coordinates, strict gains have slopes \(t+u\) with \(0\le u<t\le1\). These range over the open interval \((0,2)\). Both boundary rays are missing among the realized gains. For
\[
 h(t)=\begin{cases}0&t\le1/2,\\
 \exp(-1/(t-1/2))&t>1/2,\end{cases}
\]
the second return is smooth and nondecreasing, yet collapses an interval of genuine gains. The family is a smooth embedded arc. Restricting to \(0<t<1\) removes the endpoints and leaves the same obstruction.

**Theorem 3.** Suppose \(A\) is compact, \(\dim V\ge2\), and \(r\) is nonconstant. For every \(\varepsilon>0\) there is a nonconstant, nonequivalent admissible proxy. If a true gain of at least \(\varepsilon\) is attainable, the proxy can erase one such gain.

*Proof.* Choose \(a\) independent of \(r\). On the compact set \(H=\{d\in A-A:\langle r,d\rangle\ge\varepsilon\}\), minimize
\[
                 m=\min_{d\in H}\frac{\langle a,d\rangle}{\langle r,d\rangle}.
\]
When \(H\) is nonempty the denominator is bounded away from zero, so this is attained. The proxy \(a-mr\) is nonzero. It is nonnegative on \(H\) and zero at a minimizing strict gain. If \(H\) is empty, \(-r\) works directly. ∎

This result uses a *strict* proxy improvement as the trigger. A proxy tie on a large true gain is allowed. A deployment that allows arbitrary tie-breaking among equally good optimizers has a different safety problem. In one dimension every nonconstant proxy is a positive or negative multiple of the true reward. The negative multiples work only if the entire true range is within tolerance.

## 3. The exact regret frontier

Return now to **all** randomized policies of a finite discounted MDP. The occupancy set \(\Omega\) is the polytope of nonnegative discounted flows. Every feasible flow is realized by conditioning its state-action masses on the state, with arbitrary actions at a state of zero mass. The policy so obtained satisfies the same flow equations, whose solution is unique. Consequently an algorithm with no further observations can be represented by a single \(x\in\Omega\). Randomization across policies gives the same expected return as its mean occupancy. We impose the baseline condition on expected return for **every** hidden reward.

The projection used to measure the angle must be specified. Let \(V=\operatorname{span}(\Omega-\Omega)\). We use the Euclidean projection onto a fixed reward subspace \(H\supseteq V\). The choice \(H=V\) removes all directions that have no effect on comparisons. Alternatively take the kernel of the homogeneous discounted flow constraints as in [Karwowski et al., Appendix H.1](https://arxiv.org/pdf/2310.09144v1). These two spaces agree on feasible support. Indeed a relative-interior flow is positive on every coordinate positive in some feasible flow. Small perturbations in the reduced kernel around it remain feasible. Retaining extra coordinates, including unreachable states, can strictly enlarge the kernel. If using the linear span of uncentered occupancies, retain that space throughout as well. In every case translate by the baseline and regard the displacement polytope as lying in \(H\). All dimension statements in the regret analysis concern \(H\). Set \(b=x_{\rm ref}\), let \(\rho>0\) be the length of the projected proxy and let \(u\) be its unit direction. The uncertainty consists of projected rewards \(\rho w\), where
\[
   U_\theta=\{w\in H:\|w\|=1,\ \langle w,u\rangle\ge c\},
   \qquad c=\cos\theta,\quad s=\sin\theta,\quad 0\le\theta\le\pi .
\]
All reward directions here refer to the same coordinates in which returns pair with occupancy differences. No comparison of norms across different canonicalizations is needed. An ellipsoidal inner product can be treated by whitening the reward and applying the inverse transpose to the occupancies.

For \(d\in H\) put \(a=\langle u,d\rangle\), \(B=\|d-au\|\) and \(n=\|d\|\). For \(\dim H\ge2\) define
\[
  H_\theta(d)=
    \begin{cases}
       n & a\ge cn,\\
       ca+sB & a<cn .
    \end{cases}
\]

**Theorem 4.** Write \(v_1,\dots,v_m\) for the vertices of \(\Omega\). The exact value in the question is
\[
  \mathfrak R^*=\rho\min_{x\in\Omega:\ H_\theta(b-x)\le0}
                      \max_{1\le i\le m} H_\theta(v_i-x).
\]
For \(0<\theta<\pi\) this equals \(\rho\) times the minimum \(z\) in the following second-order cone program, with one nonnegative scalar per constraint.
\[
\begin{aligned}
  x&\in\Omega,\qquad t_0,t_1,\dots,t_m\ge0,\\
  \|b-x+t_0u\|&\le ct_0,\\
  \|v_i-x+t_i u\|&\le z+ct_i\qquad(1\le i\le m).
\end{aligned}
\]
One can use any finite list in \(\Omega\) attaining every linear maximum. The number of such points may be exponential in a compact description of the MDP.

*Proof.* We first show that \(H_\theta(d)\) is precisely the maximum of \(\langle w,d\rangle\) on \(U_\theta\). The zero displacement gives zero. In the first case take \(w=d/n\). Cauchy–Schwarz gives the matching upper bound. Otherwise write \(d=au+Bv\) for a unit \(v\perp u\), choosing any such \(v\) at \(B=0\). The direction \(w_*=cu+sv\) attains \(ca+sB\). For \(s>0\), the multiplier
\[
             t=(Bc-as)/s
\]
is nonnegative. Indeed \(a/n<c\) places \(d/n\) at a larger angle to \(u\) than \(\theta\), so \(Bc-as\) is \(n\) times the sine of their angle difference in the chosen half-plane. Now \(d+tu=(B/s)w_*\). For every feasible \(w\),
\[
        \langle w,d\rangle \le \|d+tu\|-ct=ca+sB .
\]
The same inequality holds up to the middle expression for every \(t\ge0\). The first case achieves equality with \(t=0\). This proves the epigraph equivalence even when the residual vanishes.

The baseline requirement means precisely that the support of \(b-x\) is nonpositive. For regret, the **same** \(w\) scores the best policy and the candidate. Maximize \(\langle w,v_i-x\rangle\) over both \(i\) and \(w\) in either order. This gives the displayed formula and the finite program. Compactness and feasibility of \(b\) ensure attainment. ∎

**Boundary cases.** At zero aperture use \(H_0(d)=a\), with an optimal proxy policy giving zero regret. At \(\pi\) use \(H_\pi(d)=n\), which forces \(x=b\). The formula defining \(H\) above gives these same values in dimension at least two. In dimension one the only directions are \(u,-u\). For \(\theta<\pi\) only \(u\) is possible, and at \(\pi\) both are. In dimension zero all returns are tied. The angle of a zero proxy is undefined. If one retains only the equal-norm condition at zero, every admissible projection is zero and regret vanishes.

**Optimality certificates.** Let \(S_\theta\) denote the feasible baseline-safe set. For any finite distribution over pairs \((w_j,v_{i_j})\), with \(w_j\in U_\theta\), the quantity
\[
  \rho\left[\sum_j p_j\langle w_j,v_{i_j}\rangle
       -\max_{x\in S_\theta}\left\langle\sum_j p_jw_j,x\right\rangle\right]
\]
is a lower bound. Some distribution on at most \(\dim H+1\) pairs attains the optimum.

To prove sharpness, center all occupancies at \(b\) and take the compact convex hull of \((w,\langle w,v_i\rangle)\). The objective against \(x\) is affine in both arguments. Finite-dimensional compact convex minimax gives equality and a saddle point. Against an optimal \(x_*\), every term of a positive-weight decomposition of the saddle adversary must attain the common maximum. All such pairs therefore lie in a single affine hyperplane of dimension at most \(\dim H\). Carathéodory's theorem on that hyperplane gives the stated bound. This supplies a lower witness even if the safe set has empty interior.

## 4. Which threshold?

**Safety of a specific move.** For \(\dim H\ge2\) and \(d=x-b\ne0\), every admissible reward weakly improves on the baseline exactly when
\[
        \theta\le\pi/2,\qquad \langle u,d\rangle\ge\sin\theta\,\|d\|.
\]
Indeed the worst gain is \(-\rho H_\theta(-d)\). If \(\alpha\) is the angle of \(d\) to \(u\), the largest angle from \(d\) to a direction in the cap is \(\min(\pi,\alpha+\theta)\). This proves the criterion, including equality. The worst possible shortfall below baseline is \(\rho\max(0,H_\theta(-d))\). For a proposed proxy maximizer \(x\ne b\), the largest safe aperture is therefore \(\arcsin(\langle u,d\rangle/\|d\|)\). To protect every proxy maximizer, take the minimum over the maximizing vertices other than \(b\). If the reference is the unique proxy optimizer, it is safe through \(\pi\), so no vertex minimum is needed. The baseline itself is always safe. The pairwise angular test is closely related to [Karwowski et al., Theorem 1](https://arxiv.org/pdf/2310.09144v1#page=8).

**Existence of any nontrivial safe move.** Suppose \(\dim H\ge2\) and \(\Omega\ne\{b\}\). Maximize \(\langle u,d\rangle\) over unit vectors in \(\operatorname{cone}(\Omega-b)\). This cone is closed because it is polyhedral. Call the maximum \(m\). If \(m<0\), every nonzero move fails even at zero aperture. Otherwise some nonzero move is safe exactly through \(\theta=\arcsin m\). The equality case may offer no strict gain. This follows because every feasible direction of this cone can be scaled to a feasible displacement from \(b\).

**Zero regret.** A common optimum must maximize every direction in the cap. Equivalently the cap must be contained in the maximizing normal cone of some vertex. Indeed a convex decomposition of any common optimizer into vertices uses only common optimizers. For a non-singleton polytope in dimension at least two the largest zero-regret aperture is
\[
    \max_{v\ {\rm proxy\text{-}optimal\ vertex}}\
      \min_{y\ {\rm vertex},\,y\ne v}
        \arcsin\frac{\langle u,v-y\rangle}{\|v-y\|}.
\]
Apply the move criterion separately from each \(y\) to \(v\). A common optimizer satisfies the baseline automatically.

**Complete reversal.** A fixed proxy optimizer \(x\) can be worst under a nonconstant admissible reward exactly when the cap contains a direction of \(-N_\Omega(x)\) with nonzero projection onto \(V\). Here \(N_\Omega(x)\) is the maximizing normal cone in \(H\). This follows directly by changing the sign of the linear objective. At \(H=V\), use the least angle from \(u\) to a unit vector of that negative cone. With extra reward directions the infimum need not be attained, so use the intersection test at equality. An empty set of such directions means genuine reversal is impossible at any aperture.

## 5. A three-action example

Take \(H=V\), one state with three actions and normalized occupancy. The reference always selects action zero. Give the other two actions equal, higher proxy value. In orthonormal coordinates centered at the reference with first axis \(u\), the three vertices are
\[
     (0,0),\quad (a,h),\quad (a,-h),
     \qquad a=\sqrt{3/2},\quad h=1/\sqrt2 .
\]
These lengths follow by taking inner products of the displacements \(e_1-e_0,e_2-e_0\). A deterministic proxy optimum can first become a true worst policy at \(\pi/3\), and can fall strictly below the reference for every larger aperture. There is positive minimax regret at every positive aperture.

For \(0\le\theta\le\pi/2\), the equal mixture \(x=(a,0)\) is safe and has regret \(\rho h\sin\theta\). To see optimality, use the two adversarial directions \((c,s),(c,-s)\) with equal weights and the corresponding vertices \((a,h),(a,-h)\). Their lower certificate equals the same value. For \(\theta>\pi/2\), only the baseline is safe. The unit direction of either nonbaseline vertex lies in the cap, so worst regret becomes \(\rho\sqrt2\). In particular, requiring safety can create a jump in the optimal regret even though the underlying set of hidden rewards varies continuously.

## 6. Scope

The choice of \(H\) can change the numerical answer. For example, with two absorbing states and two actions per state, start surely at the first. The occupancy differences span one dimension, while the unreduced flow kernel has two. Take a nonconstant proxy in the first space and start at its worst action. At \(\pi/2<\theta<\pi\), using the first space gives zero regret. In the second space, negative proxy components become possible, so only the reference is safe and the regret is positive.

The cap uses the Euclidean geometry of projected reward differences specified by the archived question. A bound on cosine similarity in the same coordinates is equivalent by taking the arccosine. A restriction on Pearson correlation under a fixed reference occupancy uses a different inner product and can involve reward directions invisible to occupancy differences. In particular, the objective suggested in [Liu, Sun and Zheng, Appendix I](https://arxiv.org/pdf/2604.12086v1#page=59) separately minimizes returns for each policy at each correlation level. It need not have the same value as regret against a common hidden reward.

No step assumes a density of the restricted family in the first part. The second part uses the whole discounted occupancy polytope, as the question specifies. A restriction to a nonconvex policy family or an agent receiving new information about the hidden reward during deployment can change the optimization.
