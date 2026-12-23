# Can a delayed-feedback bandit learn with only a few tracking slots?

**Yes.** A learner can limit how many losses it is waiting for and still satisfy the proposed bound. Its one piece of advance information is how long the **current** report would take. With $K$ arms, $T$ plays, $C$ slots and total delay $D$, the expected regret against the best fixed arm satisfies

$$
R_T\le 141\sqrt{K(T+D/C)+D\log K}.
$$

The same rule works at every horizon. It can use a single slot. The constant comes from worst-case inequalities throughout the proof.

## Why even a rejected proposal matters

Suppose a slot is occupied through Friday. A report proposed on Wednesday cannot enter the slot. But the learner remembers when that report would have arrived. A positive proposal blocks later proposals until that date, even if it was rejected. This lets the learner compute a report’s admission probability by multiplying independent coin probabilities.

Assign starts cyclically to slots. Long waits that overlap many possible starts receive smaller proposal probabilities. A counting argument shows that the sum of reciprocal admission probabilities is at most $48(T+D/C)$. That controls the variance incurred by weighting observed losses by the inverse chance of admission.

## Why that calculation alone is insufficient

Conditioning on a report being admitted today changes which earlier reports were likely to arrive. Those reports can change which arm the learner plays today. The proof compares two copies of the learner that share their early history and measures how much their later decisions can diverge. This pays for selection bias even when earlier actions in other slots differ.

The target is an upper bound. The argument neither determines every minimax constant nor covers a scheduler that learns delays only when reports arrive.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
