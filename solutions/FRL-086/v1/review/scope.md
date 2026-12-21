# What the formal proof establishes

**The proof addresses the whole of [FRL-086, revision 1](../../../../questions/FRL-086/v1/).** The paper poses a broader direction. This revision selects the action-conditioned population flow and makes stability a precise property of one column space. A model-generated assessment of the correspondence is complete. Human technical review is pending.

## The exact statement

The [last declaration](../lean/Solution.lean#L7084-L7112) is FrontierRL.Prediction.checkedClassification. Its hypotheses give finitely many real matrices, an orthogonal change of basis that diagonalizes each one, and an orthonormal initial frame. The action set is nonempty. It proves the existence of forward frame dynamics and the following equivalence for every family of paths obeying those dynamics.

- On the left, the frame velocity is zero, the feature space is Lyapunov stable and the average squared-compression score is strictly below the best attainable score.
- On the right, its projector commutes with every action matrix, all retained-to-omitted margins between distinct profiles are strictly positive, and some omitted direction has larger squared profile length than some retained direction.

The target is an equivalence, including necessity at stationary points that might mix different joint eigenspaces. The [joint-space test](../lean/Solution.lean#L2205-L2226) uses dimensions within each repeated profile. The [strict score comparison](../lean/Solution.lean#L5189-L5241) permits ties and detects an actual improvement.

## From the source to the theorem

[Khetarpal et al.](https://proceedings.mlr.press/v258/khetarpal25a.html) give the head in Equation 26 and the frame flow in Equation 27. The frozen question already removes the positive time factor $2/(n|A|)$. Multiplying time by a positive constant maps the entire forward half-line onto itself, so neither equilibria nor the all-future-times stability condition change. The assumption that the matrices share a real orthonormal eigenbasis is explicit in the question. The proof works for the larger class obtained by dropping nonnegativity and row sums. All prescribed feature dimensions are included.

[The frame formulas](../lean/Solution.lean#L5307-L5366) use the compressed symmetric heads. Their squared Frobenius norm equals the trace of the square by symmetry. [The average-score proof](../lean/Solution.lean#L6372-L6520) takes a supremum over all orthonormal frames of the same shape and proves it is attained. The score is divided by the number of actions, so the ordering agrees with the sum used in the intermediate steps.

## Why the dynamical statement has content

- [Orthonormal frame paths and distance](../lean/Solution.lean#L5722-L5776) quantify over all orthonormal perturbations and every nonnegative time. The path starts at the supplied frame, is continuous on the closed half-line and has the stated derivative at positive times. Stability measures distance between orthogonal projectors. Changing column coordinates alone costs zero.
- [Projection and uniqueness](../lean/Solution.lean#L5778-L6257) let the proof work with all fixed-rank projectors and then return to frames. Any two projector solutions with the same initial projector coincide. Different choices of frame representatives cannot change the stability test.
- [Global existence](../lean/Solution.lean#L6548-L7082) follows from invariance of the orthonormal frames, compactness and a uniform local existence argument. This rules out a vacuous universal statement over an empty collection of flows.
- [The projector classification](../lean/Solution.lean#L5243-L5303) combines the overlap estimate with two escape arguments. One handles non-invariant stationary points. The other handles a nonpositive margin, including zero. The formal proof covers arbitrarily small perturbations, beyond a linearized spectrum check.

## Review boundary

The [worked examples](../exercise.md) and the four-state probability calculation are mathematical illustrations outside the checked declarations. They help test the interpretation. For example, the two-action contrast line has a positive margin against the constant direction even though its average prediction score is $5/32$ instead of $1$.

This submission does not classify the two other flows in the original discussion, prove convergence from a random start, or establish a training-time bound. It gives no general guarantee for noncommuting actions, approximate heads, mini-batches, discrete update schedules or neural encoders. The prior-work review addresses a separate question about attribution.
