# Verification scope

FRL-799 asks for the minimax query complexity of sampling from a known class with approximate prefix masses, finer complexity measures, weaker accuracy assumptions, and computation that avoids enumerating the class. The manuscript establishes a conditional-prediction reduction, an exact small-class order, a sufficient corruption condition, and an exact-oracle implementation for fixed-feature softmax. It leaves the general minimax crossover, tight capacity, and general optimization-oracle efficiency open. The pinned paper's finite-class upper bound already has $\sqrt{\log|\mathcal F|}$ dependence. [Manuscript](../manuscript.md) · [Pinned primary paper](https://arxiv.org/pdf/2606.11437v1)

The audited manuscript SHA-256 is **20eb922abc562743c3c452910bbe488f32af04f16ae1312368bcdfba5f2e7c02**. The Lean source SHA-256 is **032c49a67ac6d19d4fe51dcb360f835f043cc6f891a95c434d276f9ea69a0bf5**. The pinned macOS arm64 receipt records successful checking with Lean commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b and Mathlib commit f897ebcf72cd16f89ab4577d0c826cd14afaafc7. All 25 statement checks have dependencies contained in propext, Classical.choice, and Quot.sound. [Lean source](../lean/Solution.lean) · [Pinned verification receipt](verification.json) · [Replay receipt](../audit_replay.json)

## Catalogue correspondence

| Question element | Result and assumptions |
| --- | --- |
| Query complexity | Theorems 1 and 3 give a prediction-budget upper bound and $\Theta(S)$ for $2\le S\le n$ with fixed $R>1$, TV tolerance at most $1/4$, and a fixed alphabet. They use exact normalized leaf values. |
| Capacity for structured and infinite classes | Bounded conditional log-loss regret or finite two-sided multiplicative covers give sufficient prediction budgets. The family of mixtures also has a direct envelope alternative. |
| Relaxing uniform accuracy | Theorem 2 uses the target probability of visiting a parent with any bad child. Corruption can occur at arbitrary prefixes and replies can be incoherent. Correct root and exact leaf values are still required. |
| Computational efficiency | Section 5.4 uses feasible-region cuts for concave segment log likelihoods, evaluated in an exact-real and probability-oracle model. The complexity bound uses the cited volumetric cutting-plane theorem. |
| Scaled and instance-dependent alternatives | Leaf elimination handles a common unknown positive scale by checking zeros and cross products. Disjoint disagreement sets give one lower bound. A normalized Shtarkov envelope gives an alternative when it can be computed and sampled. |

## The 25 public Lean targets

All declarations are in namespace **ConditionalSampling**. Each proof is checked against a named statement of the same base name with suffix **_stmt**.

| Declaration | Checked proposition | Manuscript use |
| --- | --- | --- |
| **witness** | A sufficiently high oracle ratio implies a strict true conditional violation under the two-sided pointwise inequalities. | §§1–2, validity of feedback. |
| **halving** | In a finite nonnegative list, the set with value above twice the mean contains the witnessed candidate and has fewer than half the original candidates. | §5.1, finite classes. |
| **feedback_count** | A positive survivor count after $j$ successive halvings requires the initial count to be at least $2^j$. | §5.1, logarithmic mistake budget. |
| **cover_conditional** | Two multiplicative comparisons on nonzero parent masses give conditional domination at the squared factor. | §5.2, cover-center reduction. |
| **log_mistake_bound** | A nonempty list of strict factor-$\kappa$ violations with positive predictions has cumulative excess log loss above $j\log\kappa$. | §5.2, converting a regret bound into a mistake budget. |
| **trial_invariant** | Inductive exact mass and event recursions and inequalities for remaining depth and expected inspections on finite trial records. | §§3–4, local trial accounting, including reset and stop at the same node. |
| **root_drift** | Expanded trial records give exact root expectations and a cost bound in terms of depth decrease, including one preprocessing batch. | §4, root mass and cost identities. |
| **independent_transform** | A finite product of bounded exponential transforms with normalized nonnegative weights is controlled by its mean budget. | §4, conditional one-pop exponential bound. |
| **iterate_transform** | An exponential bound compounds over a fixed number of steps. | §4, padded-pop analysis. |
| **population_size** | The two lower bounds defining the initial population imply the quadratic inequality in $N$. | §4, concentration parameters. |
| **chernoff_parameters** | The chosen exponential parameter is positive, obeys the transform range, and gives the required negative exponent. | §4, population and batch-count tails. |
| **clipping** | Given a finite exponential-transform bound, both tail mass and average clipping loss satisfy the displayed estimates. | §4, acceptance and query-cap errors. |
| **normalized_tv** | An event's probability after removing acceptance mass differs from the target by at most twice the removed mass. | §4, output normalization. |
| **visit_budget** | A telescoping potential and insertion, pop, and inspection inequalities imply the per-prefix visit budget. | §6, expected child batches. |
| **corruption_transfer** | Summing parent costs and applying a TV transfer inequality gives the final error bound. | §6, adding the corruption term. |
| **scaled_elimination** | A nonzero determinant prevents both candidate pairs from satisfying the zero-pattern and proportionality test. | §7, scale-invariant elimination. |
| **scaled_truth** | Positive scaling preserves the matching test. A double-zero response demonstrates why cross products alone give too little information. | §7, retention and zero-response handling. |
| **star_bound** | Under finite weighted transcript inequalities, disjoint targets force the displayed query lower bound. | §7, transcript lower bound. |
| **marked_block** | An all-ones prefix reply is within distortion of either of its possible block masses. | §7, extending the small-class lower bound to every fixed $R>1$. |
| **smoothing** | Adding a common baseline preserves the oracle distortion and gives factor-two proximity under the stated rounding error. | §5.3, simplex mixtures including boundary weights. |
| **softmax_tangent** | The log-softmax coordinate has the stated linear upper support inequality. | §5.4, concave segment log likelihood. |
| **separation_ball** | A strict factor-two gap and a bounded gradient put a parameter ball strictly on the feasible side. | §5.4, the separation response. |
| **ellipsoid_slice** | The stated coordinate inequality ensures containment for a central ellipsoid cut. | §5.4, explicit ellipsoid fallback. |
| **ellipsoid_volume** | The real log inequality gives a decrement in ellipsoid log volume. | §5.4, explicit fallback cut count. |
| **reset_instance** | An inhabited two-child trial record evaluates to the displayed nonconstant event weight, inspection count, and depth saving. | §§3–4, a concrete check that exercises both thinning and an ordinary emission. |

## Connection between the source and the manuscript

The formal trial type models finite recursive expected weights and inspection counts. Its concrete reset example includes a strict thinning case. The manuscript constructs the records from actual sampler histories and proves the process-level claims, including the cut partition, per-round acceptance and cap coupling, independent repetitions, and the prefix-minimal bad-parent union bound. Finite weighted inequalities within Lean do not require a model of the training or inference environment. The normalized $S-1$ leaf algorithm, arbitrary-size block family, Bayes mixture over conditional predictors, and external volumetric solver are also described in the mathematical argument.

The revised numerical verifier and independent rational challenge exercised trial recursions, reachable populations, guarded corruption, zero responses in scaled elimination, a separated block family, and softmax geometry. These checks are finite examples. The volumetric complexity claim uses the cited feasibility theorem in the exact computation model, and the simulations do not supply floating-point stability or a general optimization-oracle reduction.
