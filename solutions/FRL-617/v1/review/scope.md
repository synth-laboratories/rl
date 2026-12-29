# Scope of the supervised oracle result

## Question and answer

The catalogue asks about general policy and value classes, single-policy coverage, and polynomially many standard supervised calls. With the stated black-box access this submission proposes a negative answer even at fixed discount $1/2$. The examples have finite classes, exact global policy-wise closure, and a covered optimum. They allow arbitrary output policies. A second version uses a deterministic initial state and the discounted occupancy of an actual behavior policy.

* Section 6 allows arbitrary real additive costs on whole prediction vectors at one state per example. It allows polynomially many calls, examples and samples. The learner can even know all ordinary rows. For the abstract online oracle it must work for any implementation with (4).
* Section 7 drops the bound on the number of examples per call. The learner has access to ERM with uniform tie-breaking and samples from actual uniform-prior exponential weights. This time the ordinary rows are supplied through the oracles. Full enumeration, exact Gibbs probabilities, products across states inside one cost term, and representation-specific computations are outside the claim.
* Section 3 gives a reusable bound for a fixed policy, uniform over adaptive choices in the supplied finite class. Section 4 states exactly the extra policy regret needed. Its square-root conclusion under a comparator-state regret bound is conditional. Section 5 removes that oracle under (14), global closure, and transfer for positive parts. It selects a stationary mixture of policies for use with fresh randomness at each step. The comparisons are in-class. A transfer condition on individual value functions alone need not hold for mixtures.

## What is checked

The Lean development uses finite sums with real weights. It verifies the four-role payoffs and local posterior identities, including the collapse of two equal entries for arbitrary losses on the vector. It checks how the adjusted weights solve the finite moment conditions given a solution of the linear system, and how balance implies the common continuation. The deterministic-start extension uses a finite grid and separate supervised costs.

The adaptive comparison treats an ordinary transcript and a competing one. Under conditional bounds on the component scores along the ordinary transcript and sufficient ordinary scores, disagreement requires an exceptional event. The checked bound charges those events and any defect in the probability of encountering the bad role on a fresh root. It is conditional on these inputs. The positive checks include the clipped residual inequality and the deterministic implication from the score bounds to the rate.

The high-probability construction of the tables, invertibility and concentration, total variation estimates, threshold counting, sampling and order-statistic laws, black-box interpretation, exponential weights and the complete asymptotic lower bound are in prose. So are the adaptive concentration arguments, oracle reductions and stationary-policy implementation in the positive results. No assertion of computational hardness for explicitly represented MDPs or of priority is made. Human review is pending.
