# Can robust policy comparison scale with feature dimension?

**Yes.** A learner can estimate how much better one policy is than another even when the feedback leaves the reward uncertain. For a linear model with a common strictly feasible reward, the trajectory budget and arithmetic cost can be polynomial in the specified parameters, independently of the number of states.

## Two outputs from one interval

Each compatible reward gives a possible difference in expected return. Together these differences fill an interval. Its midpoint minimizes the worst possible error. Its half-width measures the ambiguity that would remain even if the policy statistics and transitions were known exactly.

Think of two actions with rewards $w_1,w_2$ in the Euclidean unit ball. A demonstration tells us only that $w_1\ge w_2$. The gap could be anywhere from zero to $\sqrt2$. The best single estimate is $1/\sqrt2$, and even that estimate can miss by $1/\sqrt2$.

## What the learner needs

The learner requests independent trajectories from the policies named in the problem. It chooses how many to request in advance and pays for them. It also explores forward in each environment with an expert constraint. One dataset per such environment suffices for both optimization problems at a given confidence level.

The difficulty is reuse. A policy chosen from the data must supply a valid comparison even for a reward suggested by a later optimization step. The proof estimates the full expected feature vector and covers the family of possible fitted policies simultaneously.

The polynomial bound has large dimension factors. It establishes feasibility. It would give a poor practical forecast of the absolute training budget.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
