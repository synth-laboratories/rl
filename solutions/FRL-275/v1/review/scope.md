# What is checked

**No.** [FRL-275, revision 1](../../../../questions/FRL-275/v1/) asks whether every critical command retains asymptotically full mass on its deterministic optimal actions as transition noise vanishes. [The main declaration](../lean/Solution.lean#L2031-L2039) is FrontierRL.Hindsight.checkedFailure. For every positive reset ratio in this family it gives a deterministic reference and arbitrarily close kernels whose set of limiting optimal-action probabilities at the specified command is exactly $\{0\}$. At the reference the set is $\{1\}$.

## Reading the formalization

- [States and policy](../lean/Solution.lean#L18-L55). The three states are start, room and sink. Action true is action 0. A policy entry gives its probability. The first Boolean in the command distinguishes horizon two from one, and the second distinguishes goal G from B. Action choice at horizon zero plays no role.
- [Dynamics and samples](../lean/Solution.lean#L62-L158). A transition evaluates a test function of the next state. The kernel predicate checks the row probabilities and the expectation identity. The initial law has two atoms with relative weights $1,r$. The first contributes three actual segments and the second contributes one. The common normalization cancels in the conditional distribution.
- [Policy update](../lean/Solution.lean#L216-L326). The formalization expands the six relevant event counts, proves positivity where the ratios are used and obtains the three-coordinate recurrence by induction from the full tabular update. Other commands are also updated. They use the uniform fallback at zero mass.
- [Critical commands and actions](../lean/Solution.lean#L331-L417). Visit and segment probabilities have distinct denominators. The coded optimal set compares each first action and subsequent policy with all actions and all valid continuation tables. In this two-step game a deterministic choice at X achieves the best possible continuation. Both root actions and just one action at the tested command are optimal.
- [Subsequences](../lean/Solution.lean#L605-L677). A cluster policy is a limit of a strictly increasing subsequence of full tables. Compactness gives existence. The critical coordinate has the same value on every such limit. The proof uses a punctured neighborhood in which every row one-norm is below the radius, exactly the finite maximum-row convention of the question.

## What the predictions cover

[Reset score](../lean/Solution.lean#L687-L740) and [local performance](../lean/Solution.lean#L1012-L1053) are separate quantities. The former tends to its optimum for the two-start law and the latter tends to $e$ at each fixed positive noise level. Only the latter concerns starting with the tested command. This leaves open any general continuity statement solely about the reset-averaged objective.

[Training times](../lean/Solution.lean#L2059-L2097) are quantified over sequences of positive noise levels tending to zero. The hypotheses fix the reset ratio and probability threshold across the sequence. The early interval starts at update one. At exactly the critical scaled time the odds have limit zero. The corresponding probability of the reliable switch is left unspecified there.

[Modified starts](../lean/Solution.lean#L1555-L1717) add one more source of segments and [the design rule](../lean/Solution.lean#L2098-L2125) describes the new limiting behavior. The added weight $s$ gives share $s/(1+r+s)$ of all starts. Taking $s$ proportional to noise varies the training distribution and supplies an additional comparison. It is outside the fixed-reset counterexample.

The [14 target comparisons](../lean/Solution.lean#L2129-L2157) were reproduced from 20 source components by a separate model session with the pinned compiler and the same prebuilt dependencies. One of the mathematical readers contributed to the scalar recurrence proofs. A separate reader checked the correspondence without contributing to the code. Lean checks the declarations in this explicit finite model. Matching them to the published definitions and assessing priority require human review.
