# Which tied actions keep positive probability under softmax gradient flow?

Among the best actions, keep only those tied for the **highest initial logit**. They divide all the limiting probability equally. The rule applies to continuous Euclidean gradient ascent on fixed rewards with at least one inferior action.

## Training reward can hide a change in behavior

Two actions earn one and a third earns zero. Give the first action a slight initial advantage over the second. Now exchange the two starting logits. Those runs have exactly the same training reward at every time. If only the first action succeeds in a held-out task, one run eventually succeeds with probability one and the other with probability zero.

## A time prediction

Start with logits $(0,-\log(1+h),0)$. How long until the first action is twice as likely as the second? As $h$ approaches zero, the time grows like $(15/8-2\log 2)/h^3$. Halving a sufficiently small advantage multiplies the wait by about eight.

| Initial offset $h$ | Time from the exact integral | Training reward at that time |
|---|---:|---:|
| $1/8$ | 287.75 | 0.997691 |
| $1/16$ | 2,135.72 | 0.999694 |
| $1/64$ | 130,127.28 | 0.999995 |

These are continuous-time predictions. Turning them into optimizer steps would require a separate analysis.

## Why the initial ordering matters

Write each reciprocal as the exponential of the negative logit. All best actions have identical reciprocal derivatives. Their differences stay fixed. The product of all reciprocals also stays fixed while every inferior reciprocal diverges. Only the smallest initial reciprocals among the best actions can tend to zero.

The proof completes the argument of Barzdukas and colleagues. Earlier work describes the selection effect and establishes a closely related allocation rule for partially labeled data.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
