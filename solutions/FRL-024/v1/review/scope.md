# Scope review · FRL-024 v1

**No.** Tied optimal actions do not invalidate the sufficient condition for convergence of action values. Equivalently, the answer to the authors’ question about whether the sufficient condition survives is yes.

## Source and target

[Revision 1](../../../../questions/FRL-024/v1/) isolates sufficiency for the modified update. The [AISTATS paper, pp. 3–4](https://proceedings.mlr.press/v151/laroche22a/laroche22a.pdf#page=3) uses one greedy choice at a time. The calculation after [equation (56)](https://proceedings.mlr.press/v151/laroche22a/laroche22a.pdf#page=15) identifies the obstacle when this choice can change. Our argument permits an arbitrary sequence of choices among the current maximizers.

- [Lines 10–68](../lean/Solution.lean#L10-L68) specify the finite model, stochastic rows, exact evaluation, softmax and update. Lean indexes the actions by `Fin (m + 2)`, so the denominator `m + 1` in the negative increment counts all other actions. Nonnegative per-state weights have unbounded partial sums. This is divergence of the sum of $\eta_t d_t(s)$.
- [Lines 161–245](../lean/Solution.lean#L161-L245) check shift invariance, nonincrease of unselected action probabilities, improvement and recentering. [Lines 257–364](../lean/Solution.lean#L257-L364) show that any action which is eventually never selected loses all probability.
- [Lines 420–532](../lean/Solution.lean#L420-L532) establish the unique Bellman-optimal vector, dominance over evaluated stationary policies and convergence of values and action values. A pointwise limit on these finite sets is uniform. Discounted evaluation has a unique solution for every policy by the contraction principle. A maximizer exists at each step by finiteness, so the sequence assumptions can be met.

For example, a single self-loop state with rewards $(1,1,0)$, discount $1/2$, unit weight and any finite initial logits satisfies the assumptions. The first two actions tie throughout. The third action tends to probability zero. The two-action cycle in the [paper](../manuscript.md) is an additional illustration outside the formal endpoint.

The certificate does not settle necessity, ordinary cross-entropy, noisy values, a convergence rate or convergence of every policy vector. GPT-6.2 Sol checked the source correspondence separately from the development of the proof. Human review is pending.
