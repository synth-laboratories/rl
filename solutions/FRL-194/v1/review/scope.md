# What the certificate proves

**No.** [FRL-194, revision 1](../../../../questions/FRL-194/v1/) asks for convergence of the entire action-value table for every allowed initialization and schedule. [FrontierRL.CrossEntropy.checkedFailure](../lean/Solution.lean#L1117-L1140) supplies one permitted experiment in which the table has no limit. Human technical review is pending.

## Correspondence

- [Model](../lean/Solution.lean#L18-L80). A state is a Boolean and an index modulo three. True denotes type U. Both shifts and actions use indices 0, 1, 2. Policies, rewards, logits and action values are real tables. The kernel consists of probability rows. The discount is exactly 0.9999.
- [Experiment](../lean/Solution.lean#L326-L341). This predicate requires bounded rewards, a unique optimal fixed point with strict maximizing actions, positive normalized weights, divergent cumulative effective steps, unique exact evaluations, strict greedy labels and the ordinary update. The fixed scalar step is one allowed sequence of steps. Strict comparisons make the tie rule irrelevant.
- [Logits](../lean/Solution.lean#L785-L1065) and [tables](../lean/Solution.lean#L573-L783). The two local cycles start from finite logarithms of positive rational probabilities. An intermediate value argument supplies a real step that closes each cycle exactly. The table inequalities use rational bounds. No finite-precision replay of the orbit is assumed.
- [Single environment](../lean/Solution.lean#L85-L221). A direct decomposition of a point in the cube section supplies one transition row for each state-action pair. The row is common to all phases. The table means are exact evaluations before the reward perturbation.
- [Strict optimum](../lean/Solution.lean#L345-L569). A fixed reward penalty breaks optimal ties. The proof obtains fresh evaluations in the perturbed model and bounds their displacement by contraction. Strict greedy comparisons persist. The displayed unperturbed row means need no longer hold after this change.
- [Coverage and nonconvergence](../lean/Solution.lean#L225-L324). A sum over all six local rates normalizes every phase. Strictly positive periodic weights give coverage. Two constant subsequences with opposite strict comparisons cannot converge to the same action-value table.

## Review limits

A separate model session reconstructed the 47,077-byte Lean source from eleven components. It reproduced [all ten target comparisons and axiom reports](../lean/Solution.lean#L1145-L1164) using the pinned compiler at trust level zero and the same prebuilt dependencies. The imports were not rebuilt from source. The researchers and reviewers had access to the proposed construction. Priority remains unconfirmed.

The [manuscript](../manuscript.md) separates the failed universal claim from three sufficient conditions for convergence in Sections 6–9. Those sections are written mathematics outside the formal verification. The example uses an explicitly scheduled distribution over states, a specially chosen initialization and large local steps. It leaves behavior under small steps, fixed state weights or on-policy sampling undecided.
