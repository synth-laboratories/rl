# Exercise · A rare point can still control an update

Use one feature dimension for the affine argument. Imagine two fixed virtual points bracketing a real context with weights $1-\alpha,\alpha$, $0<\alpha<1$. At all three points the true best arm is 1 and all pairwise margins from that arm are at least $\Delta/6$. The cumulative estimate of arm 2 minus that of arm 1 at the interior point is at most $g\ge0$.

1. Does at least one vertex have estimated difference at most $g$, even if $\alpha$ is arbitrarily small?
2. At that vertex let the fitted square roots be $r_1,r_2>0$ with $(L_j+z)r_j=\beta$ for a common normalization shift $z$. Prove a lower bound on the conditional probability of a mistake at the vertex.
3. Why can a point chosen after observing the current history serve as a witness, even though the comparator bound is for fixed points and fixed arms?

## Answer key

1. Yes. The difference at the interior point is a convex combination. Both endpoints being strictly greater than $g$ is impossible. The coefficient $\alpha$ is a geometric coordinate. No observation at the interior point is required.
2. Write $u=\beta/(\beta+g)$. The difference inequality implies
   $$
\beta r_1\le\beta r_2+g r_1r_2\le(\beta+g)r_2.
$$
   Thus the probability of a mistake is at least $r_2^2\ge u^2 r_1^2$. If $r_1^2<1/2$, it is already greater than $1/2$. In either case it is at least $u^2/2$. The expected excess loss at this vertex is at least $\Delta u^2/12$.

3. The sum over the entire fixed vertex set bounds the witness from above, since all terms are nonnegative under stochastic losses. Apply the potential inequality separately to each fixed comparator, then sum. Directly substituting the worst vertex chosen in hindsight in a one-point expectation bound would not be justified.

## Follow-up on the improved rule

Take one real context $x=1$ and three calibration scores $0,1/3,1/3+10^{-5}$. Form the projected list in §7 and then reverse every score's sign. What fails if the learner uses the smallest **absolute** comparison score?

The third pair is skipped because its calibration difference is below $G=1/3$. For either retained pair, every comparison vector has calibrated pair score $G/(d+1)=1/6$. After reversal both signed scores equal $-1/6$. Taking absolute values would produce a clock gap $1/6$ even though the best two real scores differ by only $10^{-5}$. Clipping at zero instead gives a valid lower bound of zero. This example tests the pathwise adversarial argument, where the calibration ordering can be wrong later.
