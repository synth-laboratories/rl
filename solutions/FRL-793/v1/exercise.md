# Why one extra replay visit can matter

Consider the one-state construction with discount $1/3$, repeating reward $23/18$, and terminating reward $47/24$. At a copy with repeating-action prediction $8/3$, hold the new max-backup target fixed. Find the next two predictions and compare the two stationary policy values.

## Answer key

The stored target is $23/18+(1/3)(8/3)=13/6$. A simultaneous balanced row step maps $x$ to $x(1+(13/6-x)/2)^2$. At $x=8/3$ the multiplier inside the square is $3/4$, taking $x$ to $3/2$. At $x=3/2$ it is $4/3$, taking $x$ back to $8/3$. An even epoch copies the high prediction and repeats the target. An odd epoch copies the low prediction and changes the next target. The stationary policy that always repeats has value $23/12$, giving a loss of $1/24$ against terminating.

In Lean, the exact arithmetic and a witness to the strict correction criterion are available as a single checked conjunction.

```lean
example : Replay.rational_control_stmt := Replay.rational_control
```

For the varying-count result, read `Replay.copy_bad_policy` with `Replay.exact_epochs`. The former quantifies over whole lists of row visits at each epoch and the latter connects their counts with the scalar recurrence.

[Original question](../../../questions/FRL-793/v1/question.json)
