# Can one policy match an expert’s visitation probabilities at every step?

**No.** With $N$ demonstrations, one policy can be forced to miss a point on the expert’s arrival curve by order $(\log N)/N$. The learner knows every transition. The discrepancy persists after averaging over training, even if we give the learner unlimited computation.

Consider a game in which the only achievement is crossing a finish line. A random start determines a choice of routes. One route takes a fixed time. The other finishes either early or late with equal probability. The expert always chooses the same action at each start.

For one start the two routes could take four steps versus a coin flip between two and six. At a deadline of three steps the coin flip is better. At a deadline of five steps it is worse. This sign change is the building block of the proof.

## Many deadlines can share one mistake

Divide the possible deadlines in half, then divide each half again. Give each interval its own starting state and put the fast, fixed and slow finish times at the interval’s two ends and midpoint. A deadline falls in one interval of each size.

An expert's choices determine a deadline at which the expert always takes the less likely way to finish on time. At that deadline every error on the selected path increases the chance of finishing early. The errors add. Some starts are absent from the demonstrations, and two experts differing only at an absent start look identical to the learner.

For $N=2^L$ the game has $2N$ equally likely starts. Even with complete demonstrations the learner can miss a point on the curve by at least $L/(16N)$ in the worst case.

## Why a single deadline is easier

When the deadline is fixed in advance, a policy can concentrate on starts that affect this deadline. In this example it can use one relevant demonstration to estimate how often it should choose the route that raises the chance of arriving in time. Changing the deadline changes which starts matter and which route raises that chance.

A histogram can estimate the whole curve without bias. Here the output must be a policy that realizes the probabilities when run from the known start distribution.

[Full proof](manuscript.md) · [Lean certificate](lean/Solution.lean) · [Scope](review/scope.md) · [Quiz](exercise.md)
