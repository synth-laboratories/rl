# Group size, stale rollouts and clipping in policy optimization

For the sample-only stationarity problem, the effective batch size can be the number of prompt occurrences, the number of responses, or the smaller of the two grouping dimensions. The [manuscript](manuscript.md) gives matching powers up to logarithms, an exact comparison of sequence weighting rules, and a last-iterate convergence result for finite response trees with independent logits and no KL penalty.

## The minimax stationarity rate

The learner chooses one policy before each of \(N\) arrivals. An arrival supplies \(B\) prompt occurrences with \(G\ge2\) responses each. Prompt draws are iid conditional on the ages and past, and responses within each group are iid conditional on the prompts, ages and past. The verifier is fixed and unknown, and the learner receives its values on sampled responses. Each token's log-policy gradient is globally \(L\)-Lipschitz, at most \(T\) tokens are active, and sampling-policy ages have conditional fourth moment at most \(\tau_4\).

For the mean squared gradient of the unscaled expected reward, the minimax order up to logarithms in \(2+NBG\) is
\[
LT\min\left\{1,\frac{1+\tau_4^{1/4}}{N}+(Nb)^{-2/3}\right\}.
\]

| Prompt law | Conditional dependence across groups | \(b\) |
| --- | --- | --- |
| Arbitrary | Independent groups | \(B\) |
| Single prompt | Independent groups | \(BG\) |
| Arbitrary | Unrestricted | \(\min(B,G)\) |
| Single prompt | Unrestricted | \(G\) |

The upper bound uses paired evaluations of a fresh group, recursive gradient tracking and age-based admissions. The lower bounds use actual autoregressive policies with binary tokens and deterministic binary verifiers. They allow arbitrary updates based on observations, including updates without importance ratios. The upper bound holds at all horizons. The lower bound allows dimension to grow and requires \(T\ge C\log^3(2+NBG)\). The clock charges each declared pre-batch policy and includes waiting, while the catalogue's fixed-reuse \(NK\)-iterate criterion remains a separate problem.

## Sequence weights and clipping

For a fixed behavior and target, the manuscript gives the exact variance of a centered finite-group update and the worst-case bias over bounded rewards. A finite-group correction makes the uncapped full-trajectory estimator unbiased. Both capping and taking a length-geometric ratio change the target in general. A product example gives exponentially large trajectory-weighted variance and polynomially small geometric-weighted variance with a reversed mean direction. Another example gives constant geometric bias. The manuscript also bounds the estimation error of arbitrary procedures given data from one fixed stale policy.

Finite-group whitening preserves the ordering of the expected standardized advantage on rewards in the current support. The signed clipped update has an exact zero-direction test under a fixed behavior policy. With refreshed batches, independent finite-tree logits, positive clip widths, a fixed number of passes and deterministic square-summable but nonsummable steps, the current policy converges almost surely to optimal value. The result covers common denominators within a prompt and binary rewards with arbitrary lengths. In the nonconstant case the pathwise gap is of order reciprocal cumulative step size. A shared-logit example at a constant step has a wrong-policy limit after two clipped passes and optimal limits after one pass or two uncapped passes.

Human review is pending. The [verification scope](review/scope.md) describes what the Lean replay checks.
