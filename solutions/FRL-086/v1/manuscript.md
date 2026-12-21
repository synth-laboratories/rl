# A stability criterion for action-conditioned self-prediction

**Abstract.** In the action-conditioned population flow of Khetarpal et al., suppose the transition operators share a real orthonormal eigenbasis. We characterize all Lyapunov-stable suboptimal stationary feature spaces. The test uses the joint eigenvalues, their multiplicities and how much of each joint eigenspace the encoder retains. A one-direction rotation detects a zero margin even when the corresponding curvature vanishes. An overlap estimate controls all simultaneous perturbations, including those tangent to a family of equilibria. The [Lean proof](lean/Solution.lean) includes global forward existence and the equivalence for the frame equation. A separate calculation illustrates how a choice of initial distribution can turn the criterion into a prediction.

## 1. Problem and normalization

We answer [revision 1 of FRL-086](../../../questions/FRL-086/v1/), a precise version of the stability question in [Khetarpal et al., Appendix E.2](https://proceedings.mlr.press/v258/khetarpal25a.html). Their discussion covers three objectives. Here we use BYOL-AC and Lyapunov stability of the column space.

There are $n$ states, a nonempty finite action set $A$ and $0<k<n$ features. The symmetric transition matrices $T_a$ share an orthonormal eigenbasis. Training uses uniform state and action distributions. The frame $\Phi$ has orthonormal columns. The exact least-squares head for action $a$ is $\Phi^\top T_a\Phi$. Drop the positive factor $2/(n|A|)$ in Equation 27 by changing the unit of time. Writing $P=\Phi\Phi^\top$, the dynamics are

$$
\dot\Phi=(I-P)\sum_{a\in A} T_a\Phi(\Phi^\top T_a\Phi).
$$

The score is the average squared Frobenius norm of the heads. For the proof use the sum $F$ and a self-adjoint linear map $D$ on symmetric matrices,

$$
D(X)=\sum_a T_aXT_a,\qquad
F(P)=\operatorname{tr}(PD(P)),\qquad f(\Phi)=F(P)/|A|.
$$

A stationary frame has $\dot\Phi=0$. Call its column space stable when, for every $\epsilon>0$, some $\delta>0$ ensures that every orthonormal initial frame with projector within $\delta$ of $P$ has projector within $\epsilon$ of $P$ at every future time. Both distances are Frobenius distances. The definition allows a small perturbation to stay at a different stationary space.

## 2. The criterion

For each distinct joint eigenvalue profile $x=(x_a)_{a\in A}$, let $E_x$ be the joint space on which every $T_a$ acts as $x_a I$. Write $m_x=\dim E_x$. Include the zero profile if its space is nonzero.

**Theorem.** A frame is stationary, stable in the stated sense and strictly below the maximum score if and only if the following three conditions hold.

1. Its projector commutes with all $T_a$. Equivalently its range is an orthogonal sum of spaces $U_x\subseteq E_x$. Put $r_x=\dim U_x$.
2. Whenever $r_x>0$, $r_y<m_y$ and $x\ne y$,
   $$
   b(x,y):=x\cdot(x-y)>0.
   $$
3. For at least one pair with $r_x>0$ and $r_y<m_y$,
   $$
   \|x\|^2<\|y\|^2.
   $$

The first two conditions alone characterize stability among stationary spaces. The third detects the loss relative to the best score. It compares lengths, whereas the second compares a directional inner product to a squared length.

## 3. Forward paths and score growth

The field is polynomial. For $G=\Phi^\top\Phi-I$ and $C=\sum_a(\Phi^\top T_a\Phi)^2$, differentiation gives $\dot G=-GC-CG$. Along any local trajectory this is a linear homogeneous equation in the error with continuous coefficients. An initial zero error stays zero. The orthonormal frames form a compact set, so the solutions extend to all positive times.

The resulting projector satisfies

$$
\dot P=V(P):=(I-P)D(P)P+PD(P)(I-P).
$$

This polynomial field has unique paths. Every orthogonal rank-$k$ projector lifts to an orthonormal frame. Thus the projector test covers exactly the allowed initial spaces. Since $V(P)\Phi=\dot\Phi$, stationarity is equivalent in the two descriptions. The velocity consists of the two off-diagonal blocks of $D(P)$ relative to the chosen space. Consequently

$$
\frac{d}{dt}F(P(t))=2\operatorname{tr}(D(P)V(P))=2\|V(P)\|_F^2 .
$$

## 4. A non-invariant stationary point is unstable

Two steps are needed. First, lack of invariance provides nearby points with a score gain at least quadratic in distance. Second, this gain forces an orbit to escape. The second step matters because an improving perturbation by itself is a static observation.

**A perturbation.** Fix a common unit eigenvector $e_i$ of profile $x_i$ and set $p=\|Pe_i\|^2$. For $0<p<1$ let $u=Pe_i/\sqrt p$ and complete it to a frame of the selected space by vectors $w_\ell$. Each $w_\ell$ is orthogonal to $e_i$. Write

$$
u=\sqrt p\,e_i+\sqrt{1-p}\,v
$$

with $v$ a unit vector perpendicular to $e_i$ and the other columns. Replace $p$ by $t$ near $p$ in this expression to obtain a projector $Q(t)$. Set $b_a=v^\top T_av$ and $c_{a\ell}=v^\top T_aw_\ell$. The only varying part of $F$ is

$$
\|t x_i+(1-t)b\|^2+2(1-t)\sum_{a,\ell}c_{a\ell}^2.
$$

Stationarity makes its derivative at $p$ zero. If $b=x_i$, this forces all $c_{a\ell}=0$, hence $PT_aP e_i=PT_a e_i$ for every $a$. That identity also holds if $p=0$ or $1$. If it holds on the whole eigenbasis, transposition implies $PT_a=T_aP$ for every action.

Thus for a noncommuting stationary projector there is an interior choice with $b\ne x_i$. The gain equals $\|x_i-b\|^2(t-p)^2$. The path $Q(t)$ is smooth near $p$ and moves the subspace for $t\ne p$. Some $a_0>0$ therefore gives arbitrarily close projectors with

$$
F(Q)-F(P)>a_0\|Q-P\|_F^2>0.
$$

**Escape.** Follow a perturbed trajectory $Q$ and put $E=Q-P$, $r=\|E\|_F$ and $h=F(Q)-F(P)$. From $Q^2=Q$, $P^2=P$ and $V(P)=0$, expansion under the trace gives

$$
\begin{aligned}
\operatorname{tr}(E V(Q))-h
={}&-2\operatorname{tr}(E^3D(P))\\
&+\operatorname{tr}((I-2Q)E^2D(E)).
\end{aligned}
$$

To see the cancellation, use $EQ+QE=E+E^2$ and $QEQ=QE^2$. For the term paired with $D(P)$ use that $D(P)$ commutes with $P$ and $(I-2P)E^2$ is the block-diagonal part of $E$ relative to $P$. The displayed remainder is bounded in magnitude by $Cr^3$ for a constant $C\ge0$.

For $r>0$ this gives $|r'-h/r|\le Cr^2$. Also $h'=2\|V(Q)\|_F^2\ge2(r')^2$. While $r'>0$,

$$
\left(\frac h{r^2}\right)'
\ge \frac{2r'}{r^2}(r'-h/r)\ge -2Cr'.
$$

Choose $R>0$ so that $3CR<a_0/2$. Start with the preceding gain and $0<r(0)<R$. The radial bound first gives $r'>0$. As long as $r<R$ and $r'>0$, integration gives $h/r^2\ge a_0-2Cr$, hence $r'\ge (a_0/2)r$. By continuity the positive derivative cannot fail first. While inside the ball we have $r(t)\ge r(0)\exp(a_0t/2)$, so the trajectory reaches radius $R$ in finite time. Arbitrarily small perturbations can therefore escape a fixed neighborhood.

## 5. An unstable plane includes the zero-margin case

Now suppose $P$ commutes with all actions. Take a common eigenbasis adapted to $P$. Rotate a retained unit vector of profile $x$ toward an omitted one of profile $y$. Keep all other retained directions fixed. With $s=\sin^2\alpha$ for the rotation angle, the varying head entry is $(1-s)x_a+s y_a$. Consequently

$$
F(Q)-F(P)=-2s b(x,y)+s^2\|x-y\|^2.
$$

The field preserves this two-dimensional rotation family. Indeed each other column stays an eigenvector and each action preserves the plane. Substituting the moving column in the frame equation gives

$$
\dot s=2s(1-s)\big(s\|x-y\|^2-b(x,y)\big).
$$

For $x\ne y$ and $b(x,y)\le0$ the right side is strictly positive on $(0,1)$. Starting arbitrarily close to zero, the orbit reaches $1/2$ since the speed has a positive minimum on the interval from the starting point to $1/2$. The squared projector distance is $2s$. This proves necessity of the strict margin, even at equality where the score gain starts at fourth order in the angle. For $x=y$ the whole family is stationary.

## 6. Simultaneous perturbations under positive margins

Assume conditions 1 and 2. In an adapted basis write $P=\operatorname{diag}(p_i)$ with $p_i\in\{0,1\}$. Let $x_i$ be the profile at index $i$ and $b_{ij}=b(x_i,x_j)$. The action sum has entries $D(Q)_{ij}=(x_i\cdot x_j)Q_{ij}$. We prove the overlap $\operatorname{tr}(PQ)$ is nondecreasing in a neighborhood of $P$.

In the expression for $V(Q)$, expand the trace against $P$ and use $Q^2=Q$. This gives

$$
\tfrac12 \operatorname{tr}(PV(Q))
=\sum_{i,j} b_{ij}Q_{ij}
   \sum_l Q_{il}(p_l-p_j)Q_{lj}.
$$

For a direct check, the inner sum is $(QPQ-QP)_{ij}$. Its product with $Q_{ij}$ sums to zero over $j$ at fixed $i$. This cancels the $\|x_i\|^2$ part of $b_{ij}$ and leaves the claimed trace.

Set $E=Q-P$, $\rho=\max_{ij}|E_{ij}|$, and let $M$ be the largest $|E_{ij}|$ over different profiles, with value zero for an empty set. If $M=0$ then $Q$ commutes with every action and the velocity vanishes. Otherwise, for $x_i\ne x_j$,

$$
(1-p_i-p_j)E_{ij}=(E^2)_{ij},\qquad
|(E^2)_{ij}|\le n\rho M.
$$

The estimate holds because at least one factor in each product connects distinct profiles. For $n\rho<1$, a pair attaining $M$ must have opposite selection bits. By symmetry take its orientation to be $p_i=1,p_j=0$.

Expand the inner sum in the overlap identity. For different profiles it is

$$
p_i(p_i-p_j)E_{ij}+\sum_l E_{il}(p_l-p_j)E_{lj}.
$$

The last sum has absolute value at most $n\rho M$. Equal profiles contribute nothing to the identity. The leading contribution is therefore the sum of $b_{ij}E_{ij}^2$ over retained-to-omitted pairs with different profiles. Its value is at least $\beta M^2$, with $\beta>0$ the least such margin. The absolute error is at most $n\rho M^2 \sum_{i,j}|b_{ij}|$. For sufficiently small $\rho$ this proves the desired sign. If no such pair exists, the preceding maximum argument already forces $M=0$ nearby.

Since $\|Q-P\|_F^2=2k-2\operatorname{tr}(PQ)$, distance cannot increase while the trajectory stays in this neighborhood. Starting inside any smaller concentric ball, it cannot cross its boundary. This proves Lyapunov stability for a single space, including when another equilibrium is arbitrarily close. Condition 1 itself implies stationarity.

## 7. Suboptimality

For any rank-$k$ projector,

$$
F(P)=\sum_a\|PT_aP\|_F^2
\le \operatorname{tr}\left(P\sum_a T_a^2\right).
$$

The right side is a weighted sum of $\|x_i\|^2$ with weights in $[0,1]$ summing to $k$. Its maximum is the sum of the $k$ largest values, counted with multiplicity. Selecting the corresponding common eigenvectors attains equality, recovering the known global bound. For every invariant space the first inequality is an equality as well. Such a space falls strictly below the maximum exactly when a larger omitted value can replace a smaller retained value. This proves condition 3 and completes the theorem.

## 8. A prediction for a specified initialization

A two-action example separates the joint effect from negative eigenvalues. Use four states and the orthonormal vectors

$$
c=\tfrac12(1,1,1,1)^\top,\quad
u=\tfrac12(1,1,-1,-1)^\top,\quad
v=\tfrac12(1,-1,1,-1)^\top.
$$

Take $0<a<b<1$ and use

$$
T_1=cc^\top+a uu^\top,\qquad
T_2=cc^\top+b vv^\top .
$$

The matrices commute, each has strictly positive entries and unit row sums, and both are positive semidefinite. Their four profiles are $(1,1),(a,0),(0,b),(0,0)$. At rank two, retaining $c,u$ passes the stability test yet loses to $c,v$. The average scores are $1+a^2/2$ and $1+b^2/2$.

Initialize the frame with columns $c$ and $\cos\alpha\,u+\sin\alpha\,v$. It stays in this family. Write $z=\sin^2\alpha$. Section 5 gives

$$
\dot z=2z(1-z)\big((a^2+b^2)z-a^2\big),\qquad
z_*=\frac{a^2}{a^2+b^2}.
$$

For $0<z(0)<z_*$, $z$ decreases to zero. For $z_*<z(0)<1$, it increases to one. Monotonicity gives a limit, and a nonzero velocity there would contradict convergence. The endpoints and $z_*$ are fixed. If $\alpha$ is uniform on $[0,\pi)$, the chance of selecting the worse pair is

$$
\Pr(z(0)<z_*)=\frac{2}{\pi}\arctan(a/b).
$$

For $a=1/3$ and $b=2/3$ the threshold is $1/5$ and the probability is about $29.52\%$. The initialization deliberately includes $c$ and confines the second column to a plane. A uniformly sampled ambient subspace would be a different experiment.

The [scope review](review/scope.md) maps the theorem to its Lean statements. Section 8 is a worked mathematical application outside the formal certificate. The [literature review](review/literature.md) distinguishes the multi-action classification from earlier compression objectives, global solutions and one-action results.
