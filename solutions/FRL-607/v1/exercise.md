# Exercise · How an improving path pays for its edges

Let $x_a\in[0,1]^m$ be action $a$'s loss row in a locally observable finite game. For an outcome law $w$, fix a minimizing action $i$ and write $e_a=(x_a-x_i)\cdot w$. Given $\alpha>0$, define $W_a=\sum_y(1-x_{a,y})^2$, $P_a=-e_a+\alpha W_a$, and $u_a=w+2\alpha(\mathbf1-x_a)$. [Manuscript §2](manuscript.md#2-a-comparison-of-two-laws) · [Lattimore and Szepesvári, neighborhood definition](https://arxiv.org/pdf/1907.05772v2#page=4)

1. Show
   $$
   P_b-P_a=-(x_b-x_a)\cdot u_a+\alpha\|x_b-x_a\|_2^2.
   $$
   Explain why a move that strictly improves the cost under $u_a$ pays for the squared edge length.
2. Suppose such moves carry you from $o$ to $f$, where $e_o=r>0$. Use the potential to bound $\sum_{ab}\|x_b-x_a\|_1^2$ along the path when $\alpha=r/(8m)$.
3. For a second law $v$, set $d_a=\|S_aw-S_av\|_1$, where $S_a$ maps an outcome law to the law of action $a$'s feedback. Assume each traversed edge satisfies $|(x_b-x_a)\cdot(w-v)|\le\|x_b-x_a\|_1(d_a+d_b)$. Deduce a bound on $|(x_f-x_o)\cdot(w-v)|^2$ with one sum over the path's vertices.

## Answer key

**1. Expand the square.** Write $\Delta=x_b-x_a$. Then $W_b-W_a=-2\Delta\cdot(\mathbf1-x_a)+\|\Delta\|_2^2$ and $e_b-e_a=\Delta\cdot w$. Substitution gives the identity. If $\Delta\cdot u_a<0$, then $P_b-P_a>\alpha\|\Delta\|_2^2$. Lean rewrites the identity as a formula for the difference in cost under the tilted objective. Here is `Monitoring.tilt_step` from the supplied namespace. `diff_ray` expands the linear part, and the ring identity is checked coordinate by coordinate. [Lean source](lean/Solution.lean)

```lean
theorem tilt_step : tilt_step_stmt := by
  intro A Y S fy G w α a b
  rw [Game.tilt, diff_ray]
  refine congrArg (G.diff w a b + ·) ?_
  simp only [Game.diff, Game.cost, av, Game.width, Game.sqdist,
    ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun y _ => by ring
```

**2. Charge the whole path to the change in potential.** The potential strictly increases, so no action repeats. As $0\le W_a\le m$ and $e_f\ge0$, the change in potential is at most $r+\alpha m$. Telescoping from part 1 and using $\|\Delta\|_1^2\le m\|\Delta\|_2^2$ yields
$$
\sum_{ab}\|x_b-x_a\|_1^2\le \frac{m}{\alpha}(r+\alpha m)=9m^2.
$$
The Lean argument takes $\alpha=r/(5m)$ and obtains $6m^2$ as the corresponding potential budget. [Manuscript equations (7)–(8)](manuscript.md#2-a-comparison-of-two-laws) · [Verification scope](review/scope.md)

**3. Count each endpoint through its edges.** Telescope the row differences and apply Cauchy–Schwarz to the edge bounds. This gives at most $9m^2\sum_{ab}(d_a+d_b)^2$. Since $(d_a+d_b)^2\le2d_a^2+2d_b^2$ and a simple path has degree at most two at each vertex, the result is at most $36m^2\sum_{a\ {\rm on\ path}}d_a^2$. The subsequent priced comparison uses information from a vertex only after accounting for its cost under $v$. [Manuscript equations (5)–(6)](manuscript.md#2-a-comparison-of-two-laws)
