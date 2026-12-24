# Worked Example: Tracing Halting vs. Non-Halting in $\mathcal{M}_M$

To see all three mechanisms of the FRL-506 reduction in action—quadratic drift, non-decaying decrement loops, and primal check-tree compensation—consider two minimal deterministic 2-counter Minsky machines (using only counter $c_1$, with $c_2 \equiv 0$):

1. **Halting machine $M_{\mathrm{halt}}$ ($T = 2$):**
   $$q_0 : \mathrm{INC}(1, q_1), \qquad q_1 : \mathrm{DEC}(1, q_{\mathrm{halt}}, q_{\mathrm{halt}}), \qquad q_2 = q_{\mathrm{halt}}.$$
   Execution from $(q_0, 0, 0)$: $(q_0, 0, 0) \to (q_1, 1, 0) \to (q_{\mathrm{halt}}, 0, 0)$.

2. **Non-halting machine $M_{\mathrm{loop}}$ (period $3$):**
   $$q_0 : \mathrm{INC}(1, q_1), \qquad q_1 : \mathrm{DEC}(1, q_0, q_1).$$
   Execution from $(q_0, 0, 0)$: $(q_0, 0, 0) \to (q_1, 1, 0) \to (q_1, 0, 0) \to (q_0, 0, 0) \to \dots$.

Recall the scaling vectors for counter $\ell = 1$:
- $\rho^{\mathrm{inc}, 1} = (\frac{1}{4}, \frac{1}{2}, \frac{1}{4}, \frac{1}{4})$,
- $\rho^{\mathrm{dec}, 1} = (\frac{1}{2}, \frac{1}{4}, \frac{1}{2}, \frac{1}{2})$,
- $\rho^{\mathrm{s1}, 1} = (1, \frac{1}{2}, 1, \frac{1}{2})$ (Phase 1 `step1` at $q_{1,\mathrm{L1}}$),
- $\rho^{\mathrm{s2}, 1} = (\frac{1}{2}, 1, \frac{1}{2}, 1)$ (Phase 2 `step2` at $q_{1,\mathrm{L2}}$).

---

## Common Mistakes

1. **Expecting individual environments to reach $\top$ with probability $\frac{1}{2}$ on $S_{\mathrm{mach}}$ alone.**
   Even when $M$ does not halt and every `Check` transition along the honest run has zero uniform-prior drift, individual environments **do not** have equal reachability probability from $q_0$. For instance, at a `Check` testing $v_1 = v_0$, environments $(0, 1)$ and $(1, 0)$ jump to $\top$ with probability $\frac{1}{2}$, whereas $(0, 0)$ and $(1, 1)$ jump to $\bot$ with probability $\frac{1}{2}$. Without the depth-$8$ check tree at $s_0$, $\min_{e \in E} \Pr^{\sigma^*}_{P_e, q_0}(\Omega)$ would fall strictly below $\frac{1}{2}$ even for non-halting machines!
2. **Thinking a cheating controller can evade `HALT` by looping arbitrarily long in `loop1` or `loop2`.**
   If `step1` scaled every coordinate strictly below $1$, exiting after $m_1 \to \infty$ iterations would drive $v_0 \to 0$ and make the `exit1` penalty vanish in the supremum over $\sigma$. Setting $\rho^{\mathrm{s1}, 1}_0 = 1$ (and $\rho^{\mathrm{s2}, 1}_3 = 1$) prevents $v_0$ (respectively $v_3$) from decaying, and simultaneously makes environment $(0, 0)$ (respectively $(3, 3)$) stay inside the loop with probability $1$—so even looping forever ($m = \infty$) pays a uniform stay penalty $-\frac{1}{32} R_\sigma \kappa v^2$.

---

## Questions

1. **Honest trace and backward-induction gap for $M_{\mathrm{halt}}$.** Starting from $\kappa_0 = 1$, $v^{(0)} = (1, 1, 1, 1)$ at $q_0$, compute $(\kappa_t, v^{(t)})$ for $t = 0, 1, 2$, verify the counter invariant $v_1^{(t)} / v_0^{(t)} = 2^{c_1^{(t)}}$ and $v_3^{(t)} = v_0^{(t)}$, and compute the exact backward-induction constants $\delta_2, \delta_1, \delta_0$ and the universal upper bound $V_{\mathrm{uni}}(\mathcal{M}_{M_{\mathrm{halt}}}) \le \frac{1}{2} - \frac{\delta_0}{9}$.
2. **Testing every cheating move on $M_{\mathrm{halt}}$.** At $(q_1, 1, 0)$ (where $c_1 = 1$, so honest play sets $d = c_1 - 1 = 0$ and exits both loops immediately), compute the exact drift or stay penalty incurred by each of the following four lies:
   - (a) Playing action $0$ (`claim_zero`) at $q_1$;
   - (b) Playing `claim_pos`, taking $m_1 = 1$ iteration of `step1`, then `exit1`;
   - (c) Playing `claim_pos` and looping in `loop1` forever ($m_1 = \infty$);
   - (d) Exiting `loop1` honestly at $m_1 = 0$, then taking $m_2 = 1$ iteration of `step2` and `exit2`.
   Verify that every penalty is at most $-\delta_1$.
3. **Exact infinite-horizon probabilities on $M_{\mathrm{loop}}$.** Along one period of the honest strategy $\sigma^*$ on $M_{\mathrm{loop}}$—consisting of $5$ micro-steps (`INC` $1$, `claim_pos`, `exit1`, `exit2`, `claim_zero`)—compute the cycle continuation probability $p_{\mathrm{cyc}, e}$ for every $e \in E$ and verify that $\Pr^{\sigma^*}_{P_e, q_0}(E_{\mathrm{stay}}) = 0$.
4. **Why the check tree is needed on $M_{\mathrm{loop}}$.** Using the geometric series $\Pr^{\sigma^*}_{P_e, q_0}(\mathrm{Reach}(\top)) = p_{\top, e} / (1 - p_{\mathrm{cyc}, e})$, compute the exact winning probability and deviation $d_e = \Pr^{\sigma^*}_{P_e, q_0}(\mathrm{Reach}(\top)) - \frac{1}{2}$ for $e = (0, 0)$ and $e = (0, 1)$. Check $\sum_{e \in E} d_e = 0$, find $S_+ = \sum_e \max(-\frac{1}{8}d_e, 0)$, and verify that combining $\sigma^*$ with the check-tree strategy $\tau_d$ at $s_0$ raises $\min_{e \in E} \Pr^{\hat{\sigma}}_{P_e, s_0}(\Omega)$ from $\frac{36}{73}$ to **exactly $\frac{1}{2}$**.

---

## Worked answers
**1.** Trace $(\kappa_t, v^{(t)})$ on $M_{\mathrm{halt}}$:
- $t = 0$ ($q_0, c_1 = 0, c_2 = 0$): $\kappa_0 = 1$, $v^{(0)} = (1, 1, 1, 1)$.
- $t = 1$ ($q_1, c_1 = 1, c_2 = 0$), after `INC` $1$ ($\rho^{\mathrm{inc}, 1}$):
  $$\kappa_1 = 1, \qquad v^{(1)} = \left(\frac{1}{4},\; \frac{1}{2},\; \frac{1}{4},\; \frac{1}{4}\right).$$
  Check: $v_1^{(1)} / v_0^{(1)} = 2 = 2^1$, $v_2^{(1)} = v_3^{(1)} = v_0^{(1)} = \frac{1}{4}$.
- $t = 2$ ($q_{\mathrm{halt}}, c_1 = 0, c_2 = 0$), after `claim_pos` ($\rho^{\mathrm{dec}, 1}$), $0$ `step1`s, `exit1` (`Check` $1$, $\kappa \mapsto \frac{1}{2}\kappa$), $0$ `step2`s, `exit2` (`Check` $3$, $\kappa \mapsto \frac{1}{2}\kappa$):
  $$\kappa_2 = \frac{1}{4}, \qquad v^{(2)} = \left(\frac{1}{8},\; \frac{1}{8},\; \frac{1}{8},\; \frac{1}{8}\right).$$
  Check: $v_1^{(2)} / v_0^{(2)} = 1 = 2^0$ and $\sum_{i=0}^3 v_i^{(2)} = \frac{1}{2}$.

Backward-induction constants:
- $\delta_2 = \frac{1}{32} \kappa_2 \big(\sum_{i=0}^3 v_i^{(2)}\big)^2 = \frac{1}{32} \cdot \frac{1}{4} \cdot \left(\frac{1}{2}\right)^2 = \frac{1}{512}$.
- At $t = 1$ (`DEC` $1$ with $c_1 = 1$, $d = 0$):
  $$\delta_1 = \min\!\left(\delta_2,\; \frac{1}{2048 \cdot 4^0} \kappa_1 (v_0^{(1)})^2\right) = \min\!\left(\frac{1}{512},\; \frac{1}{2048} \cdot 1 \cdot \frac{1}{16}\right) = \frac{1}{32768}.$$
- At $t = 0$ (`INC` $1$): $\delta_0 = \delta_1 = \frac{1}{32768}$.

Therefore every strategy $\sigma \in \Sigma$ satisfies
$$V_{\mathrm{uni}}(\mathcal{M}_{M_{\mathrm{halt}}}) \;\le\; \frac{1}{2} - \frac{\delta_0}{9} \;=\; \frac{1}{2} - \frac{1}{294912} \;=\; \frac{147455}{294912} \;<\; \frac{1}{2}.$$

**2.** At $h^*$ reaching $q_1$ with $R_\sigma(h^*) = 1$, $\kappa_1 = 1$, $v^{(1)} = (\frac{1}{4}, \frac{1}{2}, \frac{1}{4}, \frac{1}{4})$:
- *(a) `claim_zero`:* `Check` on $\ell = 1$ gives
  $$\mathrm{drift} = -\frac{1}{64} \cdot 1 \cdot \left(\frac{1}{2} - \frac{1}{4}\right)^2 = -\frac{1}{1024} \le -\frac{1}{32768} = -\delta_1.$$
- *(b) `claim_pos`, then $m_1 = 1$ `step1`, then `exit1`:* After `claim_pos`, $v = (\frac{1}{8}, \frac{1}{8}, \frac{1}{8}, \frac{1}{8})$; after one `step1` ($\rho^{\mathrm{s1}, 1} = (1, \frac{1}{2}, 1, \frac{1}{2})$), $v = (\frac{1}{8}, \frac{1}{16}, \frac{1}{8}, \frac{1}{16})$ with $\kappa = 1$. Then `exit1` (`Check` on $\ell = 1$) gives
  $$\mathrm{drift} = -\frac{1}{64} \cdot 1 \cdot \left(\frac{1}{16} - \frac{1}{8}\right)^2 = -\frac{1}{16384} \le -\frac{1}{32768} = -\delta_1.$$
- *(c) `claim_pos`, then loop in `loop1` forever ($m_1 = \infty$):* Because $P_{(0,0)}(q_{1,\mathrm{L1}}, 0)(q_{1,\mathrm{L1}}) = 1$, environment $(0, 0)$ stays in `loop1` forever with weight $Q_{(0,0)}(h_1) = 1 \cdot (\frac{1}{8})^2 = \frac{1}{64}$, yielding the stay penalty
  $$-\frac{1}{32} Q_{(0,0)}(h_1) = -\frac{1}{2048} \le -\frac{1}{32768} = -\delta_1.$$
- *(d) `claim_pos`, immediate `exit1` ($m_1 = 0$), then $m_2 = 1$ `step2`, then `exit2`:* Entering $q_{1,\mathrm{L2}}$ gives $\kappa = \frac{1}{2}$ and $v = (\frac{1}{8}, \frac{1}{8}, \frac{1}{8}, \frac{1}{8})$. One `step2` ($\rho^{\mathrm{s2}, 1} = (\frac{1}{2}, 1, \frac{1}{2}, 1)$) updates $v$ to $(\frac{1}{16}, \frac{1}{8}, \frac{1}{16}, \frac{1}{8})$. Then `exit2` (`Check` on $\ell = 3$) gives
  $$\mathrm{drift} = -\frac{1}{64} \cdot \frac{1}{2} \cdot \left(\frac{1}{8} - \frac{1}{16}\right)^2 = -\frac{1}{32768} = -\delta_1.$$
  Notice this exact equality shows that the constant $\frac{1}{2048 \cdot 4^d}$ in Proposition 6.1 is **tight** on this branch!

**3.** Over one $5$-step cycle of $M_{\mathrm{loop}}$, the product of `INC` $1$ and `claim_pos` scaling vectors is
$$\rho^{\mathrm{inc}, 1}_i \cdot \rho^{\mathrm{dec}, 1}_i = \frac{1}{8} \qquad \text{for every } i \in \{0, 1, 2, 3\}.$$
Hence across the two scaling steps every environment $(i, j)$ continues with probability $\frac{1}{8} \cdot \frac{1}{8} = \frac{1}{64}$, and across the three `Check` steps (`exit1`, `exit2`, `claim_zero`) every environment continues with probability $(\frac{1}{2})^3 = \frac{1}{8}$. Therefore $p_{\mathrm{cyc}, e} = \frac{1}{512}$ for **all** $e \in E$, and after $m$ cycles the remaining active probability is $512^{-m} \to 0$, giving $\Pr^{\sigma^*}_{P_e, q_0}(E_{\mathrm{stay}}) = 0$.

**4.** Computing the per-cycle probability $p_{\top, e}$ of entering $\top$ across the $5$ steps and dividing by $1 - \frac{1}{512} = \frac{511}{512}$ yields exact rational winning probabilities across all $16$ environments:
- $e = (0, 0)$: $\Pr^{\sigma^*}_{P_{(0,0)}, q_0}(\mathrm{Reach}(\top)) = \frac{36}{73} = \frac{1}{2} - \frac{1}{146} \approx 0.493151$ ($d_{(0,0)} = -\frac{7}{1022}$).
- $e = (1, 1)$: $\frac{253}{511} = \frac{1}{2} - \frac{5}{1022} \approx 0.495108$ ($d_{(1,1)} = -\frac{5}{1022}$).
- $e = (3, 3)$: $\frac{509}{1022} = \frac{1}{2} - \frac{1}{511} \approx 0.498043$ ($d_{(3,3)} = -\frac{2}{1022}$).
- $e \in \{(0, 1), (1, 0)\}$: $\frac{258}{511} = \frac{1}{2} + \frac{5}{1022} \approx 0.504892$ ($d_e = +\frac{5}{1022}$).
- $e \in \{(0, 3), (3, 0)\}$: $\frac{513}{1022} = \frac{1}{2} + \frac{1}{511} \approx 0.501957$ ($d_e = +\frac{2}{1022}$).
- Remaining $9$ environments: $\frac{1}{2}$ exactly ($d_e = 0$).

Summing over all $16$ environments confirms
$$\sum_{e \in E} d_e = \frac{-7 - 5 - 2 + 2(5) + 2(2)}{1022} = 0,$$
while $\min_{e \in E} \Pr^{\sigma^*}_{P_e, q_0}(\Omega) = \frac{36}{73} < \frac{1}{2}$. Setting $x_e = -\frac{1}{8} d_e$ gives
$$S_+ = \sum_{e \in E} x_e^+ = \frac{1}{8}\left(\frac{7 + 5 + 2}{1022}\right) = \frac{14}{8176} = \frac{1}{584} \le \frac{1}{2}.$$
Hence the explicit memoryless check-tree strategy $\tau_d$ of Lemma 3.2 is well-defined and achieves $\frac{1}{2} - \frac{1}{8} d_e$ in every environment (for instance $\frac{585}{1168}$ in $(0, 0)$ and $\frac{4083}{8176}$ in $(0, 1)$). Combining $\sigma^*$ and $\tau_d$ at $s_0$ with weights $(\frac{1}{9}, \frac{8}{9})$ yields
$$\Pr^{\hat{\sigma}}_{P_{(0,0)}, s_0}(\Omega) = \frac{1}{9} \cdot \frac{36}{73} + \frac{8}{9} \cdot \frac{585}{1168} = \frac{4}{73} + \frac{65}{146} = \frac{1}{2},$$
and identically $\frac{1}{9}(\frac{1}{2} + d_e) + \frac{8}{9}(\frac{1}{2} - \frac{1}{8} d_e) = \frac{1}{2}$ for all $16$ environments.
