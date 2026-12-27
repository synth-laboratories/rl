# Exercise · Estimating a pole from two cross moments

Suppose $|a|\le 1/2$ and $s>0$. Two population cross moments equal $s$ and $sa$. Their estimates $x$ and $y$ obey $|x-s|\le r$ and $|y-sa|\le r$ with $0\le r\le s/2$.

1. Show that $x$ is positive.
2. Bound $|y/x-a|$ in terms of $r$ and $s$.
3. In the weak-mode ordinary Hankel, verify the determinant of the leading two-by-two minor when the second pole is $a$ and the common pole is zero.

## Answer key

**1.** The first moment bound gives $x\ge s-r\ge s/2>0$.

**2.** The identity $y-ax=(y-sa)+a(s-x)$ bounds its absolute value by $3r/2$. Dividing by $x\ge s/2$ gives $|y/x-a|\le3r/s$. Clipping to $[-1/2,1/2]$ preserves this bound. The Lean proof `ScalarID.ratio_error` uses `abs_add_le` for the numerator and `div_le_div_iff₀` with positive denominators. [Lean source](lean/Solution.lean)

**3.** The determinant is $(1+s)sa^2-(sa)^2=sa^2$. Here the common contribution changes only the top-left entry. This is the checked proof. [Lean source](lean/Solution.lean)

```lean
theorem minor : minor_stmt := by
  intro s a
  norm_num [h2,h1]
  ring
```
