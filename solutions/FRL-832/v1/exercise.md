# Exercise · Distance to an invalidating matrix

Fix an answer to a finite matrix game. One unilateral deviation has coefficient matrix $c$ and nonnegative slack $s$. Let $w_e>0$ be the observation budget for each entry and put $V=\sum_e c_e^2/w_e>0$. A displacement $h$ changes the deviation gain by $\sum_e c_e h_e$. Its squared distance in the budget norm is $E(h)=\sum_e w_e h_e^2$.

1. Expand a sum of squares to prove $2r\sum_e c_e h_e\le E(h)+r^2V$ for every real $r$.
2. Find the minimum of $E(h)$ subject to $\sum_e c_e h_e\ge s$.
3. What changes if invalidity requires a strict inequality?

## Answer key

**1.** Use $\sum_e (w_e h_e-r c_e)^2/w_e\ge0$. Each summand is nonnegative because its denominator is positive.

**2.** Substitute $r=s/V$ to obtain $E(h)\ge s^2/V$. Equality holds for $h_e=s c_e/(Vw_e)$, since its gain is $s$ and its energy is $s^2/V$. The Lean proof of the lower bound applies the sum-of-squares inequality, uses the gain premise, and clears the positive denominator. [Lean source](lean/Solution.lean)

```lean
theorem lower_distance : lower_distance_stmt := by
  intro I J _ _ w c s hw hv hs h t
  have a := polar_bound hw h c (s/variance w c)
  have b := mul_le_mul_of_nonneg_left t (show 0 ≤ 2*(s/variance w c) by positivity)
  have g := b.trans a
  field_simp at g ⊢
  linarith only [g]
```

**3.** Use $h_e=(s+d)c_e/(Vw_e)$ for any $d>0$ and send $d$ down to zero. The infimum is the same. Strict violations have energies arbitrarily close to the boundary value. [Manuscript §6](manuscript.md)
