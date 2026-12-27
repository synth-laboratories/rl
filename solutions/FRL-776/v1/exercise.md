# Exercise · Safe reuse when the transition sensitivity is zero

Fix a deterministic mentor $f$. The local assumption compares the rows for actions $f(s)$ and $f(z)$ at the same current state $s$.

1. If $L=0$, what can the learner infer after observing the mentor take action $a$ at one state?
2. Construct a case where acting without such a witness leads to an irreversible loss.
3. Why can knowing the common transition row still leave a prediction cost?

## Answer key

**1.** The observation identifies some $z$ with $a=f(z)$. The local assumption makes the transition row for $a$ at every current state $s$ equal to that of $f(s)$ there.

**2.** Take a live state and an absorbing trap with a constant mentor. The mentor's action stays live and pays one, and the other action enters the trap. The local comparison concerns only the constant mentor's own action, so it holds with $L=0$. With either constant mentor possible, one must obtain a witness before using a proposed action in the first step to avoid risking the trap. A uniform reference on these two states gives the required domination at $\sigma=1/2$.

**3.** The local assumption constrains transitions. Immediate reward can depend on whether the action agrees with the label, so prediction errors can still incur regret. [Manuscript §§1, 5–6](manuscript.md)

For the lower-rate calculation, the following checked lemma combines the immediate and delayed costs under the stated clock premises.

```lean
theorem clock_rate : clock_rate_stmt := by
  intro T H r c ε m k Y R u a α ht hr ha hu hk hc h0 he hh hm hy h1 h2 hi hd
  have i := clock_immediate _ _ _ _ _ _ _ ht hr hc he hm hy hi
  have d := clock_delayed _ _ _ _ _ _ _ _ _ _ _ _ ht hr ha hu hk hc he hh hm hy h1 h2 hd
  have small : c^5*T*r ≤ c^3*T*r := by
    have cmp : c^5 ≤ c^3 := pow_le_pow_of_le_one hc h0 (by decide)
    gcongr
  have nr := le_trans (by positivity : 0 ≤ c^3*T*r) i
  linarith [transition_merge T r a (c^5) (2*R) ht (by positivity) (by linarith) d]
```
