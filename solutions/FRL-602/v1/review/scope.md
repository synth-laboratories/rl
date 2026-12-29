# What the proof file checks

The paper proposes a sharp asymptotic order for the largest minimal Puiseux denominator. The proof file treats the central examples at the level of finite matrices, integer scales and formal coefficient equations. The passage to analytic discounted game values and the general upper bound are written proofs. Human technical review remains pending.

## From a game to a coefficient question

The paper uses $m$ for the action cap and $2r$ or $2r+1$ for the number of states in the two chains. In the Lean namespace `GameIndex`, set $k=m-3$ and $p=r-1$. The main constructions quantify over **every** $k,p\ge2$. The case $k=p=2$ gives $m=5$, six or seven states. No input game, solution, nonzero response or minimality certificate is required from the caller of the two branch theorems.

The coefficient grid in the even case has denominator $L=(m-2)m^{r-1}D_r$. A series on a grid of denominator $Q$ is a sequence of real coefficients. A candidate $M$ fits if $Q$ divides $Mj$ at each index $j$ with nonzero coefficient. Minimality requires that for every natural $M$ this condition is equivalent to divisibility of $M$ by $Q$, and requires $Q>0$. The test at $M=0$ adds no restriction.

## Claim map

| Paper step | Named checks in GameIndex | Scope |
| --- | --- | --- |
| Stage matrices in §3 | `path_step`, `count_formula`, `mass_identity`, `denominator_formula`, `prob_masses`, `left_by_reflection`, `constant_row`, `matrix_certificate` | For every positive size and positive parameters the explicit matrices have positive, normalized left and right equalizers. All pure opposing moves give the stated expression, even after multiplying the matrix by any real scalar. The paper uses these identities to infer the game value. |
| Scales in §§5–6 | `central_identity`, `scale_identity`, `consecutive_gap`, `primitive`, `lower_walk`, `upper_walk`, `shared_edge`, `initial_position`, `all_positions` | Integer versions of the two recurrences, their shared endpoint, coprimalities and strict ordering relative to the first power. |
| Formal lifting | `lift_one`, `lift_unique`, `formal_lift` | A system with a specified first-order law and invertible coefficient response has a unique formal solution with unit constant coefficients. The proof builds each finite truncation and shows consistency. The abstract hypotheses are discharged in the applications. |
| Actual two-chain equations | `propagate_signal`, `inverse_response`, `unique_response`, `linear_row`, `jacobian`, `positive_branch` | The equations use finite shifted products with the explicit counts of walks. The boundary variables are fixed to one and the two deepest variables must agree. The two recurrences are extended beyond the active range, where they no longer feed back. The paper identifies the first $r$ rows per side with the scaled discount equations. |
| A single visible coordinate | `visible_response`, `switch_row`, `solve_jump`, `flip_lower`, `flip_upper`, `expose_both`, `recover_index`, `switch_test`, `selected_branch` | The switch at each end of the shared edge changes the leading variable at a computed order. The choice of both switches and a formal root with minimal denominator $L$ in the first payoff are conclusions. The signal includes the factor $\mu$. |
| One more state | `tip_change`, `tip_pair`, `scalar_data`, `extra_branch`, `extra_change`, `threshold_preserved`, `new_coefficient`, `implication`, `attach_coprime`, `odd_branch` | The last coordinate from the earlier chain drives a scalar equation on the finer grid. Its displaced output includes the offset and factor $\mu$. Its minimal denominator is $(m-1)L$ for some switch settings. |
| Size comparison | `uniform_even`, `uniform_odd`, `even_witness`, `odd_witness` | For the selected branches any fitting positive denominator is at least $D_{2r}/4$ or $D_{2r+1}/10$ respectively. |

The odd proof can fix the additional payment $K$ to one. The old series on the new grid is supported in degrees divisible by $m-1$. The new shifted unit series contributes coefficient one in degree $L$, which is coprime to $m-1$. This coefficient cannot be canceled by the old series. Restricting back to the old degrees preserves the two first changes, so only the two original switches are needed. Section 6 also gives an argument allowing $K$ to vary.

## What remains in the written proof

* The determinant kernel theorem, Jacobian of the general discounted system, count of complex branches, sparse root count and the upper bounds in §2.
* The construction of a finite stochastic game from the matrices, its offset transformation, discount contraction, and the algebraic passage from its value equations to the scaled recurrences.
* Convergence of the formal series, selection of a positive real analytic branch, change of parameter between $\mu$ and $\lambda$, and the correspondence of the coefficient test with analytic ramification. The Lean proof uses formal products. It does not infer convergence from formal solvability.
* The one-chain argument, the remaining small cases, the exact two-state analysis and the separation between leading power and index.

The headline comparison is against `GameIndex.selected_branch_stmt`. Each named result has a separate statement comparison and dependency report. The checks concern the stated components of the lower construction. The full extremal theorem and its interpretation as a stochastic-game result require the paper.
