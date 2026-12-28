# How can a huge optimistic value still give a small bound?

Consider a decision in a finite Markov decision process with a true gain \(\rho^*\in[0,1]\), a true expected reward \(r\in[0,1]\), and an optimistic gain estimate \(g\ge\rho^*\). Let \(s\) be the current state. Suppose a value vector \(u\), a row probability vector \(q\), an upper score \(U\ge r\), and nonnegative \(D,\eta\) satisfy
\[
  \max u-\min u\le Dg,\qquad
  g-\eta\le U+q u-u(s).
\]
Write \(P\) for the true transition row.

1. Explain why \(\rho^*-r\le (g-r)/\max(1,g)\), including the case \(\rho^*<r\).
2. Find a vector \(v\) with values in \([0,D]\) such that
\[
 \frac{g-r}{\max(1,g)}
 \le \eta+U-r+\tfrac12 D\|q-P\|_1+P v-v(s).
\]
3. If \(v\) is fixed at the start of an epoch and used throughout it, how much can the last two terms \(P v-v(s)\) contribute in expectation? Assume a bounded epoch length and that the decision to take each step is made before the next state is seen.
4. In an empty room a real action gives zero and stays put. A proposed model for the same action gives it probability \(\alpha>0\) of moving to a paying room, which pays one forever. Compute its proposed average gain and the span of its bias. What breaks as \(\alpha\) decreases?

## Answer key

1. When \(g\le1\), use \(g\ge\rho^*\). When \(g>1\), the right side is \(1-r/g\ge 1-r\ge\rho^*-r\).
2. Take \(v=(u-\min u)/\max(1,g)\). Subtract \(r\) and divide the backup inequality by the normalization. Since \(\eta+U-r\ge0\), dropping its denominator only enlarges the bound. The sum of the positive coordinates of \(q-P\) is exactly half the one-norm, so \((q-P)v\le D\|q-P\|_1/2\).
3. Replace \(P v\) by the realized next value. The difference has conditional mean zero at every step, even after multiplication by the step indicator. The realized differences telescope to the final minus initial value, with absolute value at most \(D\).
4. The proposed gain is one. The Poisson equation in the empty room is \(1=\alpha(u_{\rm paying}-u_{\rm empty})\). The span grows as \(1/\alpha\). For the true process the gain from staying is zero. A guarantee only on the proposed long-run gain leaves this transient cost unbounded.

The [proof](manuscript.md) uses the first three steps to handle the statewise planner. The last step explains the counterexample to the weaker planning condition.
