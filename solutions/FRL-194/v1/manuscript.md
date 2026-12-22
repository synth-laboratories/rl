# A period-three orbit for ordinary cross-entropy policy updates

**No.** We construct a finite discounted Markov decision process in which exact action values have no limit. The teacher recomputes a strictly greedy label in every state at every iteration. A fixed positive step size and a periodic distribution over states suffice. The optimal action is unique at every state.

## Statement and strategy

Write $\pi_t(\cdot\mid s)$ for the softmax of the logit vector $\theta_t(s)$. Let $Q_t$ be the exact action values of that policy and $g_t(s)$ an action that maximizes them at $s$. With $e_i$ the unit vector for action $i$, the iteration is

$$
\theta_{t+1}(s)=\theta_t(s)+\eta_t d_t(s)\bigl(e_{g_t(s)}-\pi_t(\cdot\mid s)\bigr).
$$

Each $d_t$ is a probability distribution, each $\eta_t$ is finite and positive, and every state receives infinite cumulative weight. These are the conventions of [FRL-194](../../../questions/FRL-194/v1/). The [source discussion](review/literature.md) separates them from the authors’ modified update theorem.

**Theorem.** There is a six-state, three-action example with bounded rewards and $\gamma=0.9999$ satisfying these conditions, with $\eta_t$ constant and $d_t$ strictly positive. The logits, action values and state weights repeat every three steps. The greedy action cycles through all three actions at each state. In particular $Q_t$ does not converge to $Q^*$.

There are two obstacles. Given the sequence of labels, can gradient steps return exactly to the original logits? Given a closed sequence of policies, can a single environment make those labels greedy? We solve the first problem by tuning one scalar. For the second we prescribe three values for each state, then construct the transitions by taking convex combinations of these value profiles.

## 1. Close the three updates in one state

Number actions and phases $0,1,2$ and add phase indices modulo three. Write $\sigma$ for softmax. We use two types of state, $U$ and $W$. The phase-zero probabilities $p$ are exact rationals.

| Type | $p_0$ | $p_1$ | $p_2$ |
|---|---|---|---|
| $U$ | 0.141 | 0.00575 | 0.85325 |
| $W$ | 0.000335 | 0.00012 | 0.999545 |

For each type take $x=\log p$ componentwise. Use label zero and effective step $h_0=32$, then label one and a step $h$ to be chosen in $(0,1)$. Set

$$
y=x+32(e_0-p),\quad q=\sigma(y),\quad z=y+h(e_1-q),\quad w=\sigma(z).
$$

Both $q_0$ and $w_0$ exceed $0.999$. Indeed, $x_0-x_1>0$ and $x_0-x_2>-9$ in both rows. The first update increases each gap by at least $32(1-p_0)>27$. The second can reduce a gap by at most two. Both gaps therefore exceed sixteen after either update, and $2\exp(-16)<1/999$.

The three entries of $z-x$ sum to zero. Write them as $(A,B,-A-B)$, with

$$
A=32(1-p_0)-h q_0,\qquad B=h(1-q_1)-32p_1.
$$

A final update with label two returns to $x$ if $A/h_2=w_0$ and $B/h_2=w_1$. To obtain the correct ratio, let $\ell=32p_1/(1-q_1)$ and consider

$$
f(h)=A-B\exp(x_0-x_1+A-B).
$$

We have $0<\ell<1$. At $\ell$, $B=0$ and $A>26$. At one, $26<A<32$, $0.8<B<1$ and the exponential exceeds 64. Thus $f$ changes sign. By continuity choose $h_1$ strictly between $\ell$ and one where $f$ vanishes. Then $B>0$ and $A/B=w_0/w_1$. The positive finite choice $h_2=A/w_0$ closes the first two coordinates. Conservation of the sum closes the third. We use the three logit vectors $x,y,z$ and the three steps just constructed separately for each type.

## 2. Specify the action values

For each type we need three rows of action values. Row $i$ must have a unique maximum at action $i$. Its expectation under the local policy must be $v_u(i)$, where

$$
v_U=(0,1/2,1),\qquad v_W=(0,1,1/2).
$$

Here is the whole table $M_u(i,a)$. Each star is the unique value giving the indicated row mean under the corresponding probabilities $p,q,w$. All three probability vectors have full support.

| Type | Phase | Action 0 | Action 1 | Action 2 | Mean |
|---|---|---|---|---|---|
| U | 0 | $*$ | −0.4952 | 0.0026 | 0 |
| U | 1 | $*$ | 0.5036 | 0.5020 | 0.5 |
| U | 2 | $*$ | 0.0043 | 1.0016 | 1 |
| W | 0 | 1.496 | 0.998 | $*$ | 0 |
| W | 1 | $*$ | 1.498 | 0.498 | 1 |
| W | 2 | $*$ | 0.5 | 0.998 | 0.5 |

Two checks matter. Every row winner beats its nearest rival by more than $0.0005$. In every column of a single type each entry differs from its **unweighted column mean** by less than $\gamma/2=0.49995$.

A star in column $b$ is $(v_u(i)-\sum_{a\ne b}\pi_a M_u(i,a))/\pi_b$, using that row's probabilities. For instance the first entry is $(0.4952p_1-0.0026p_2)/p_0$. Substitution and $q_0,w_0>0.999$ give these bounds.

| Type | Phase 0 star | Phase 1 star | Phase 2 star |
|---|---|---|---|
| U | $(0.0042,0.0048)$ | $(0.499996,0.5]$ | $(0.999998,1.001)$ |
| W | $(-0.0008,-0.0005)$ | $(0.9994,1.0006)$ | $(0.4995,0.5]$ |

The row check follows by comparison. For the column check, twice any entry minus the other two lies strictly between $-1.49985$ and $1.49985$ by the intervals. For example, the most negative entry of column one of type U gives $-0.9904-0.5036-0.0043=-1.4983$. [The exact checks](lean/Solution.lean#L583-L779) use rational inequalities throughout.

## 3. Make all three evaluations exact in one environment

The states are $(u,j)$ with $u$ one of the two types and $j$ one of the three shifts. At global phase $t$ the state is at local phase $i=t+j$ modulo three. Assign to it the corresponding policy from Section 1 and value $V_t(u,j)=v_u(t+j)$. The six profiles $(V_0(s),V_1(s),V_2(s))$ are the six permutations of $(0,1/2,1)$.

Their convex hull is the part of the unit cube where the coordinates sum to $3/2$. A vertex of that section needs two cube constraints active since otherwise two interior coordinates could be moved in opposite directions. The only possible fixed pair is zero and one. This leaves $1/2$ for the third coordinate. The section is the convex hull of its vertices.

Fix $s=(u,j)$ and an action $a$. Let $b_t=M_u(t+j,a)$, with mean $\bar b$ over phases. Define

$$
r(s,a)=\bar b-\gamma/2,\qquad m_t=1/2+(b_t-\bar b)/\gamma.
$$

The column check puts $m$ inside the cube and its coordinates sum to $3/2$. Take any convex decomposition into the six profiles. Its coefficients are a distribution $P(\cdot\mid s,a)$ on successors. The same distribution works at all three times, since

$$
r(s,a)+\gamma\sum_{s'}P(s'\mid s,a)V_t(s')=r(s,a)+\gamma m_t=b_t.
$$

Doing this for the eighteen state-action pairs defines one fixed kernel and reward function. The row means give the remaining Bellman equations for all three policies. Discounted policy evaluation has a unique fixed point by contraction, so these are the actual action values. In particular, local phase $i$ really does have strict greedy label $i$.

## 4. Give the optimum a strict preference too

Choose one optimal action per state in the constructed game. Subtract $10^{-9}$ from every reward except those of the chosen actions. Applied to the old optimal state value, the new optimal Bellman operator still gives that same value, now with just one maximizing action per state. Contraction proves it remains the optimal state value.

For each fixed policy, the maximum change in an action value is at most

$$
\frac{10^{-9}}{1-\gamma}=10^{-5}.
$$

Indeed the maximum change is bounded by the reward change plus $\gamma$ times itself. Each gap can shrink by at most $2\cdot10^{-5}$, well below $0.0005$. The three policy evaluations in the perturbed environment retain all the strict recommendations. We use these recomputed values from now on.

## 5. Normalize the schedule and run the update

Write $h_{u,i}$ for the six positive steps from Section 1. Set

$$
\eta=\sum_{u,i}h_{u,i},\qquad d_t(u,j)=h_{u,t+j}/\eta.
$$

The shifts permute each type’s three rates. The weights therefore sum to one each time. Every state gets strictly positive weight on every step and the schedule repeats. Each cumulative effective step diverges.

Initialize each state at the logit vector for its local phase. Section 4 supplies the correct label and this schedule supplies exactly the corresponding step. Induction therefore gives the three phases forever. At state $(U,0)$ action zero strictly beats one at times $3n$, and one strictly beats zero at times $3n+1$. The action-value tables on these two subsequences are constant and different. No limit exists.

The construction gives an exact orbit. It makes no claim about attraction from nearby starting points, a time-invariant distribution over states, a small upper bound on steps, or weights determined by state visitation. The modified update in the source paper treats the two nongreedy logits equally, which changes the iteration.

## 6. Written supplement · when convergence is guaranteed

Sections 1–5 give the [Lean-checked counterexample](lean/Solution.lean). The remaining arguments are mathematical proofs outside that certificate. They explain three requirements for failure. Consider any finite discounted model and the update above with the same coverage requirement, allowing time-varying positive steps and state weights that can be zero. Here optimal ties are allowed.

**Recurrent labels.** Put $x_t(s)=\eta_t d_t(s)$. Let $G_s$ consist of the greedy labels selected infinitely often at times with $x_t(s)>0$. Finiteness and coverage make this set nonempty. Actions outside $G_s$ lose all probability.

To prove this, fix $s$ and an outside action $b$, suppressing the state index. Eventually $\theta_{t+1,b}=\theta_{t,b}-x_t\pi_{t,b}$. If this logit tends to minus infinity, its probability tends to zero because the sum of the logits is constant and at least one is at least their mean. Otherwise $\sum_t x_t\pi_{t,b}$ is finite. Every logit changes by at most $x_t$. The log of the softmax denominator changes by at most the same amount, so the log probability changes by at most $2x_t$.

If $\pi_{t,b}\ge\epsilon$ arbitrarily late, take the first index $k\ge t$ for which the sum of weights from $t$ through $k$ reaches $(\log 2)/2$. Up to and including the start of step $k$, the probability is at least $\epsilon/2$. That tail of the weighted probability sum is at least $\epsilon\log(2)/4$, a contradiction. Including the crossing step uses the probability **before** the step, even if the final step is very large.

Write $V_t$ for the policy value. If all within-state comparisons $Q_t(s,a)-Q_t(s,b)$ converge, every recurrent label has a gap to the best action tending to zero, since each is best along a subsequence. All other labels lose their mass. The gaps are bounded, so the Bellman residual $\|TV_t-V_t\|_\infty$ tends to zero, where $T$ takes the maximum over actions. By contraction this bounds $(1-\gamma)\|V_t-V^*\|_\infty$ from above. Hence $V_t$ and $Q_t$ converge to their optima. In particular, convergence of $V_t$ alone suffices.

## 7. Weak action effects on the future

Choose one optimal action $a^*_s$ at each state. Let $\kappa$ be the largest total variation distance between a transition row and the chosen optimal row in the same state, using half the one-norm. Then

$$
\gamma(1+\kappa)<1\quad\Longrightarrow\quad Q_t\longrightarrow Q^*.
$$

In particular $\gamma<1/2$ suffices for every environment. To prove it, put $D_t=V^*-V_t\ge0$, $M=\limsup_t\|D_t\|_\infty$ and $c(s,a)=V^*(s)-Q^*(s,a)$. When $a$ is greedy against $V_t$, comparison to $a^*_s$ gives

$$
c(s,a)\le\gamma(P_{s,a^*_s}-P_{s,a})D_t\le\gamma\kappa\|D_t\|_\infty.
$$

The last inequality uses nonnegativity of $D_t$ and the total positive mass of the row difference. Thus $c(s,a)\le\gamma\kappa M$ on recurrent labels. Averaging under $\pi_t$ and using Section 6 gives $\limsup_t\|c_{\pi_t}\|_\infty\le\gamma\kappa M$. The identity $D_t=c_{\pi_t}+\gamma P_{\pi_t}D_t$ now gives $M\le\gamma(1+\kappa)M$. The stated condition forces $M=0$.

## 8. One dimension of changing comparisons

Collect the within-state differences $Q_t(s,a)-Q_t(s,b)$ for all states and ordered pairs into one vector. If its accumulation points lie on an affine line, the values converge to the optimum. This includes every two-state model. In two states each comparison is an affine function of the single difference $V_t(1)-V_t(2)$.

For a proof, a single comparison-vector limit is covered by Section 6. Otherwise choose the two furthest endpoints of the compact set of comparison limits on the line. Take subsequences for which $V_t$ converges to $U$ and $W$, respectively, giving those endpoints. Put $D=W-U$ and $Q_Z(s,a)=r(s,a)+\gamma P_{s,a}Z$. We have $D\ne0$. Each recurrent label at state $s$ maximizes its affine score $Q_{U+zD}(s,a)$ somewhere on $0\le z\le1$, since along a subsequence of its greedy times the comparison vector converges to a point on this segment.

Among recurrent labels in a state, one with largest slope has the smallest score at zero and the largest at one. Indeed, its difference from any other recurrent label is nondecreasing and is nonpositive somewhere and nonnegative somewhere. The smallest slope gives the reverse ordering. By vanishing outside mass, $U(s)$ and $W(s)$ lie between the extreme recurrent scores at the corresponding endpoints.

Choose a state where $|D(s)|=\|D\|_\infty$. For positive $D(s)$ choose the largest-slope label $a$. Then $Q_U(s,a)\le U(s)$ and $Q_W(s,a)\ge W(s)$, giving $D(s)\le\gamma P_{s,a}D$. For negative $D(s)$ the smallest-slope choice gives the reverse inequality. Either contradicts $\gamma<1$. Thus failure requires at least two independent directions of variation in the limiting comparisons.

## 9. Two recurrent choices suffice even with many buttons

Suppose $|G_s|\le2$ for every state. Then $Q_t\to Q^*$ at every discount in $(0,1)$. This extends the known case of two legal actions to a condition on which labels actually recur.

Let $\widehat\pi_t$ be the policy conditioned in each state on $G_s$, and $\widehat V_t$ its value. All logits are finite at each finite time. Section 6 implies that the discarded mass tends uniformly to zero. Hence $\|\widehat V_t-V_t\|_\infty\to0$ by subtracting the Bellman equations. The immediate reward and transition discrepancies vanish, the values are bounded, and the inverse of $I-\gamma P_{\widehat\pi_t}$ has maximum row sum $1/(1-\gamma)$.

After a finite time every positive-weight update uses a recurrent label. Where two labels $a,b$ remain, selecting $a$ increases its logit relative to $b$ by $x_t(s)(1-\pi_t(a\mid s)+\pi_t(b\mid s))$. Thus the conditional policy moves toward the chosen label. A state with one remaining label has constant conditional policy.

Among accumulation points of $\widehat V_t$ choose $U$ maximizing the sum $S$ of its coordinates. This is possible by boundedness and compactness. Choose an arbitrarily small $\rho>0$ so that all strict action comparisons at $U$ keep their signs within $2\rho$ of it in maximum norm. Finitely many comparisons suffice. For all late times with $\|\widehat V_t-U\|_\infty<\rho$, every active label maximizes $Q_U$ among the retained actions since $V_t$ is within $2\rho$ of $U$. With at most two actions, the expected score under the conditional policy therefore cannot decrease in any state at this step. Tied actions give the same score.

In symbols the frozen backup $T_{\widehat\pi_t}U$, with entries $\sum_a\widehat\pi_t(a\mid s)Q_U(s,a)$, is componentwise nondecreasing through each such update. This includes an update that might take the value outside the neighborhood.

Choose $\delta\in(0,\rho)$ and start late enough that $\|\widehat V_t-U\|_\infty<\delta$ and every subsequent sum is at most $S(U)+\delta$. The latter bound follows from maximality on the accumulation set. At this start the frozen backup is within $(1+\gamma)\delta$ of $U$ by contraction. At the putative first exit $\tau$ from the $\rho$ neighborhood, monotonicity and the nonnegative geometric series for the inverse give

$$
\widehat V_\tau-U=(I-\gamma P_{\widehat\pi_\tau})^{-1}
 (T_{\widehat\pi_\tau}U-U)\ge -C\delta\mathbf1,\quad C=(1+\gamma)/(1-\gamma).
$$

Since the sum increased by at most $\delta$ relative to $S(U)$, each coordinate difference is at most $(1+(n-1)C)\delta$ for $n$ states. Taking $\delta$ sufficiently small rules out the exit. Arbitrarily small $\rho$ work, so $\widehat V_t\to U$ and $V_t\to U$. Section 6 gives optimality.

The orbit in Sections 1–5 has three recurrent choices in every state. Its failure needs at least three in some state, even in a model with many more legal actions. The proof above uses the true greedy labels and the direction of motion of conditional probabilities. It never assumes the conditioned policy follows a separate exact cross-entropy iteration.
