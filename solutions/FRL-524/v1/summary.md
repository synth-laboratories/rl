# Can rewards be recovered from dynamic choices without exponential horizon cost?

**No.** With no reward labels, seeing the same action often can leave the size of its reward unresolved. In the stated error bound the multiplier must grow exponentially with horizon in the worst case. Its optimal exponential rate is $1/2$.

## A reference action almost nobody takes

Start in a live state with two choices. Go keeps the trajectory alive. The reference action ends all future reward. Every later go in the live state earns one. The two worlds differ only in the first go reward, which is zero in one and one in the other.

The demonstrator favors actions with high continuation value. When the episode is long, the demonstrator almost always chooses go at the first step in **both** worlds. Conditional on every demonstration starting that way, the full observed data have the same distribution. Even an estimator that knows the transition rules cannot use the suffix to distinguish the two first rewards.

## Why the exponent is one half

In one trajectory, the probability of taking the reference action at the first step is on the scale of $e^{-H}$. The first go feature looks well covered in the sample, so the uncertainty factor in the question shrinks like $1/\sqrt n$. With $n$ on the scale of $e^H$ the estimator can still face order-one ambiguity. This forces an exponential multiplier with exponent at least one half.

The converse argument estimates square-root probabilities and then converts them to anchored log odds. That conversion costs $e^{H/2}$ times polynomial factors. It gives the same exponent in the other direction.

The horizon here includes the undiscounted case. For a known discount below one, the effective score range is at most the geometric sum of discounts, which can stay bounded as episodes grow.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
