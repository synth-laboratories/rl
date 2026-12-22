# Can Howard policy iteration obey a golden-ratio iteration bound?

FRL-400 · Revision 1 · Conjecture · Posed 28 Nov 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-400.html)

Planning › Policy iteration complexity · Discounted tabular MDPs · Simultaneous updates

A planner may have two actions at each state. Howard's rule improves all currently improvable states together, yet even small action sets can lead to exponentially many policy updates.

## Formulation

Take a finite known discounted MDP with n states in total, with two actions available at each state (duplicates are allowed), arbitrary finite rewards and stochastic transition laws, and any discount γ in (0,1). Start from any stationary deterministic policy π₀. At each iteration compute V^π exactly and simultaneously switch every state's action if its other action has strictly positive advantage r(s,a)+γΣ_{s′}P(s′|s,a)V^π(s′)−V^π(s). Leave actions unchanged at zero advantage. Reevaluate the new policy and continue until no state can improve. Let N(M,π₀) be the number of updates before an optimal policy is reached. The discount need not be fixed as n grows.

$$
\sup_{M,\pi_0} N(M,\pi_0)=O(\varphi^n),\qquad\varphi=\frac{1+\sqrt5}{2}
$$

Is the stated upper bound on the number of simultaneous policy updates valid uniformly as n grows, with an absolute constant independent of the discount and all numerical data? This is Hansen and Zwick's proposed Fibonacci growth bound first posed for abstract orientations in 2012 and restated specifically for MDPs by Goenka et al. in their 2022 preprint and 2026 journal article. The target requires the literal golden-ratio bound, including its constant-factor precision.

## What the evidence establishes

- **Hollanders et al. · 28 Oct 2014** · [Theorem 1, p. 6](<https://arxiv.org/pdf/1410.7583v1#page=6>) — A bound based on improvement sets limits the number of simultaneous updates, for two available actions, to order 2ⁿ/n.
- **Gerencsér et al. · 9 Jan 2015** · [Theorem 1, p. 6](<https://arxiv.org/pdf/1407.4293v2#page=6>) — By exhaustive enumeration of abstract order-regular matrices, the authors establish a maximum of 33 rows for seven columns, below the predicted Fibonacci number of 34. This refutes the exact abstract equality and leaves the upper bound for actual MDPs unresolved.
- **Goenka et al. · Jan 2026** · [Theorem 1, p. 4](<https://www.cse.iitb.ac.in/~shivaram/papers/ggkk_moor_2025.pdf#page=4>) — For deterministic transitions, the authors prove that every policy-iteration variant terminates within O(n³φⁿ) updates when two actions are available per state.
- **Zhong & Ye · 25 Nov 2026** · [Theorem 2.1, Equation (2.8) and Section 3.2, p. 3](<https://arxiv.org/pdf/2609.40147v3#page=3>) — The 2026 construction forces exponentially many Howard updates in a deterministic MDP with at most two actions per state and a discount approaching one. The construction counts all states, including intermediate states, and its lower exponent does not exceed the conjectured golden-ratio upper rate.

Switching just one improving state, imposing a discount uniformly below one, or requiring approximate optimality leads to a separate bound.

## Source

Ritesh Goenka, Eashan Gupta, Sushil Khyalia, Shivaram Kalyanakrishnan · [Upper Bounds for All and Max-gain Policy Iteration Algorithms on Deterministic MDPs](<https://www.cse.iitb.ac.in/~shivaram/papers/ggkk_moor_2025.pdf#page=4>) · Author manuscript for Mathematics of Operations Research 51(1), 2026 · Section 1, Conjecture 1(2), p. 4.

[MDP restatement · November 2022 preprint, p. 2 (Hansen and Zwick's 2012 abstract antecedent)](<https://arxiv.org/pdf/2211.15602v1#page=2>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-400) · [All questions](../../../README.md)
