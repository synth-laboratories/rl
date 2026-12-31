# Exercise

Two states 0 and 1, two actions, γ = 1/2, no costs. Under P₀ the action a₀ goes from state 0 to state 1 with certainty. Let w(s,a) = 1{s=0} − γ P₀(0 | s,a).

1. What is Σ w μ for an occupancy μ of the source?
2. Now let a₀ in state 0 lead to state 0 with probability η and to state 1 with probability 1−η. What is Σ w μ for an occupancy μ of the new kernel?
3. Which behavior do the rewards T w and −T w favor at the new kernel when T is large?

## Answer

1. It is the flow of μ at state 0, so it is (1−γ)ν(0), the same number for every policy.
2. The flow under the new kernel at state 0 is Σ w μ − γη μ(0,a₀), and it must be (1−γ)ν(0). So Σ w μ = (1−γ)ν(0) + (η/2) μ(0,a₀).
3. T w favors policies that use a₀ in state 0 as often as possible, and −T w favors policies that never use it. At the source both rewards leave the regularized optimum unchanged. For every η > 0 a large T is enough to separate the two optima.
