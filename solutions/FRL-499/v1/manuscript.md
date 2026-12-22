# When the action changes which past policy gets credit

**No.** A greedy choice based on the [posterior average in FRL-499](../../../questions/FRL-499/v1) can lower expected return after a single update. We exhibit a two-state system with independent uniform starts and goals. Every action has probability at least $1/8$ under the collector, and every greedy choice is strict. For every Gaussian bandwidth $\sigma>0$ the loss is
$$
 J(\pi)-J(\pi^+)=\frac{9}{64}\left(1-e^{-1/(2\sigma^2)}\right).
$$

Both component policies agree on which action is better. The posterior assigns them different weights for different actions. In this example that dependence alone reverses the ranking.

[Lean](lean/Solution.lean) verifies the counterexample and the comparison with fixed weights in Sections 1–3. Sections 4–6 give written results about varying the replay mix, the discount and the minimum action probability. Ji, Tan and Eysenbach described a related failure in route selection, as did a reviewer of Kerl. The [prior-work discussion](review/literature.md) explains the overlap.

## 1. Dynamics and discounted visits

There are two rooms $L=0$ and $R=1$. The room is also its goal coordinate. Action $a$ sends the agent to room $a$ regardless of the current room or command. The initial room and the command $C$ are independent and uniform. Keep the command fixed through the trajectory. The collector chooses action $L$ with the following probabilities and $R$ otherwise.

| Command | In room L | In room R |
| --- | --- | --- |
| L | $1/4$ | $3/4$ |
| R | $1/2$ | $1/8$ |

Set $\gamma=24/25$. The Gaussian kernel equals one on a match and $b=e^{-1/(2\sigma^2)}$ on a miss. With current reward $(1-\gamma)k(s,g)$, the discounted return is
$$
 b+(1-b)\Pr(S_I=g), \qquad
 \Pr(I=i)=(1-\gamma)\gamma^i,\quad i\ge 0,
$$
where the observation time is independent. We call the probability in this formula the match rate.

Write $u_c,v_c$ for the two entries in row $c$. Starting with left probability $x$, the probability of being on the left evolves by $x_{n+1}=v_c+(u_c-v_c)x_n$. The left occupancy at the geometric time is
$$
 D_c(x)=\frac{(1-\gamma)x+\gamma v_c}{1-\gamma(u_c-v_c)}.
$$
Indeed, multiplying the recursion by the clock weights and summing yields $D_c(x)=(1-\gamma)x+\gamma[v_c+(u_c-v_c)D_c(x)]$. All probabilities are bounded and the denominator is positive.

| Command | $D_c(1)$ | $D_c(0)$ | $D_c(1/2)$ |
| --- | --- | --- | --- |
| L | $19/37$ | $18/37$ | $1/2$ |
| R | $1/4$ | $3/16$ | $7/32$ |

Thus the original match rate is $(1/2+25/32)/2=41/64$.

## 2. The exact update

Let $d_c(L)=D_c(1/2)$ and $d_c(R)=1-d_c(L)$. The replay probability of command $c$, state $s$ and action $a$ is $p_g(c)d_c(s)\pi_c(a\mid s)$. All eight cells have positive mass. Bayes' rule gives the left-command weight
$$
 w_{sa}=\frac{p_g(L)d_L(s)\pi_L(a\mid s)}
 {\sum_c p_g(c)d_c(s)\pi_c(a\mid s)}.
$$

After the action the agent is in room $a$. Write $x_L=1,x_R=0$. The posterior average of the left occupancies from that room is
$$
 F_{sa}=w_{sa}D_L(x_a)+(1-w_{sa})D_R(x_a).
$$
For a left goal the exact critic is $(1-\gamma)k(s,L)+\gamma[b+(1-b)F_{sa}]$. For a right goal use $k(s,R)$ and $1-F_{sa}$. Therefore a left goal maximizes $F$ and a right goal minimizes it. This comparison also holds if one starts the continuation clock immediately after the action.

| State | Action | $w_{sa}$ | $F_{sa}$ |
| --- | --- | --- | --- |
| L | L | $8/15$ | $289/740$ |
| L | R | $24/31$ | $7689/18352$ |
| R | L | $96/121$ | $8221/17908$ |
| R | R | $32/207$ | $9547/40848$ |

At $L$, choosing $R$ raises $F$ by $2609/91760$. At $R$, choosing $L$ raises it by $1113809/4942608$. Both choices are strict. The new policy **switches rooms for a left goal and stays put for a right goal**. Either transformation preserves a uniform start at every time. The match rate falls to $1/2$, proving the claim.

Here is why the first row reverses. A move to the right from $L$ is evidence that the collector was pursuing $L$. It used that action with probability $3/4$ under command $L$ and $1/2$ under command $R$. The collector pursuing $L$ returns to the left much more often. The critic credits that later behavior to the action that moved away.

## 3. Controls and margins

Hold the left-command weight $w\in[0,1]$ fixed **across the two actions**. It may depend on the state and desired goal. Then $F_{sL}-F_{sR}$ becomes
$$
 w(19/37-18/37)+(1-w)(1/4-3/16)=w/37+(1-w)/16>0.
$$
Every greedy move now selects the desired room. The only possible miss is at time zero, so the match rate rises to $1-(1-\gamma)/2=49/50$. This comparison isolates the effect of action-dependent weights in this system.

The smallest original critic gap is $\gamma(1-b)2609/91760$. Any score perturbation with uniform absolute error less than half this gap preserves the losing actor. All defining inequalities are strict and the finite formulas are continuous at the example, so a neighborhood of the instance also loses return. For each fixed bandwidth, small independent changes to the probabilities need no tie convention.

## 4. Which training mixes cause the reversal?

Keep the table, discount and uniform starts. Give command $L$ probability $p\in(0,1)$ in replay by sampling whole trajectories according to that prior. Conditional on the command, nothing changes. Set $H_s=F_{sL}-F_{sR}$. Substituting $p_g(L)=p$ into Section 2 gives
$$
\begin{aligned}
 H_L&=\frac{17597p^2-16338p+1813}{592(p+7)(17p+7)},\\
 H_R&=\frac{-2919373p^2+2806650p+161875}{592(71p+25)(175-143p)} .
\end{aligned}
$$
For example, the left-state posterior weights are $8p/(7+p)$ and $24p/(7+17p)$. Both denominators in the display are positive. The numerator of $H_R$ is concave with positive endpoint values. The two roots of the numerator of $H_L$ lie in $(0.12884,0.12885)$ and $(0.79960,0.79961)$, as direct substitution shows.

**Between the roots**, the unique update switches for $L$ and stays for $R$. **Outside the closed interval**, it always goes to the goal. At either root the left-state actions tie. If evaluation uses the same command prior $p$ as collection, the match rate before the update is $p/2+(1-p)25/32$. The loss between the roots is $9(1-p)/32$ in match units. Outside the interval the new match rate is $49/50$.

One can also intervene only on the replay mix, keeping evaluation uniform. Then the initial match rate stays $41/64$. Moving the replay share of left commands from $1/2$ to $1/10$ changes the predicted post-update rate from $1/2$ to $49/50$ without changing either conditional policy. This is a population prediction for one update.

## 5. Which discounts cause the reversal?

Restore uniform commands and vary $\gamma$ in $(0,1)$, using the same discount for replay and evaluation. Put $t=1-\gamma$. Substituting the two rows into $D_c$ gives $d_L(L)=1/2$ and $d_R(L)=(4-3\gamma)/(8-3\gamma)$. Inserting these in $w_{sa}$ and subtracting the two scores in left-occupancy units gives
$$
\begin{aligned}
 H_L&=\frac{-2P(t)}{3(3-t)(5+3t)(3+5t)(19+21t)},\\
 H_R&=\frac{2Q(t)}{3(11+t)(3-t)(5+3t)(19+9t)},\\
 P(t)&=90-1043t-4411t^2-2937t^3+621t^4,\\
 Q(t)&=900+4799t+1831t^2+453t^3+81t^4 .
\end{aligned}
$$
All denominator factors are positive and $Q$ stays positive. The derivative of $P$ is negative on $[0,1]$ since $2484t^3\le 2484t^2$. Its endpoint signs are opposite. The unique critical discount $\gamma_*$ solves $P(1-\gamma_*)=0$ and lies between $0.93333$ and $0.93334$.

The original match rate is $1/2+3\gamma/[4(8-3\gamma)]$. Below $\gamma_*$ both rankings are correct and the new rate is $(1+\gamma)/2$. Above $\gamma_*$ the update gives $1/2$. At equality the actor can realize either endpoint by breaking the left-state ties accordingly. Thus an increase from $0.93$ to $0.94$ changes the sign of the update's effect. The switch depends on how much future behavior the action predicts under the collector.

## 6. How much can one update cost?

We now vary the two collector rows and the discount, keeping the same two-room dynamics and reward. Suppose every action has probability at least $\alpha$, where $0<\alpha<1/2$. Work in match units. For **uniform starts and commands**, the supremum of the loss over all such collectors, discounts and greedy choices is
$$
 B(\alpha)=\frac{\sqrt{1-\alpha}-\sqrt{\alpha}}
 {2(\sqrt{1-\alpha}+\sqrt{\alpha})}.
$$
With **arbitrary independent full-support starts and commands**, the supremum is $1-\alpha$. Both are limits of examples with strict rankings. Multiply by $1-b$ for the original kernel return.

### At least one state has the correct ranking

Write $\Delta_c=D_c(1)-D_c(0)>0$. Direct subtraction gives
$$
 H_s=w_{sL}\Delta_L+(1-w_{sL})\Delta_R
       +(w_{sL}-w_{sR})(D_L(0)-D_R(0)).
$$
Bayes' rule gives $w_{sL}-w_{sR}$ the sign of $\pi_L(L\mid s)-\pi_R(L\mid s)$. This uses only full support. If both $H_s$ were nonpositive, the two differences of action probabilities would have the same strict sign, opposite to $D_L(0)-D_R(0)$. This is impossible. The formula in Section 1 makes $D_c(0)$ increasing in both $u_c$ and $v_c$.

With uniform starts the new match rate is therefore at least $1/2$. To see this, fix the state with correct rankings. At the other state, allowing the worst move for each goal can only decrease the match rate. Indeed $D_c(1/2)$ is increasing in each row entry, including at the boundary by continuity. With both wrong moves there, one goal always switches and the other always stays. This gives exactly $1/2$ even if the original greedy choice at that state involved a tie.

### Uniform upper bound

A loss requires a nonpositive $H_s$ somewhere, since two correct rankings maximize the return. In particular $u_L<u_R$ or $v_L<v_R$. Otherwise both posterior differences and $D_L(0)-D_R(0)$ are nonnegative. It suffices to treat $u_L<u_R$, since exchanging left and right for states, actions and commands sends the other case to this one.

Write $a_c=(1-\gamma)/2+\gamma(1-u_c)$ and $b_c=(1-\gamma)/2+\gamma v_c$. Both lie in $[\alpha,1-\alpha]$, and $D_c(1/2)=b_c/(a_c+b_c)$. Since $a_L>a_R$, putting $z=a_R$ gives
$$
 D_L(1/2)-D_R(1/2)
 \le \frac{1-\alpha}{z+1-\alpha}-\frac{\alpha}{z+\alpha}
 =\frac{1-2\alpha}{1+z+\alpha(1-\alpha)/z}.
$$
The denominator is smallest at $z=\sqrt{\alpha(1-\alpha)}$ by the arithmetic–geometric mean inequality. The old match rate is $1/2$ plus half the occupancy difference, proving the bound.

### Sharpness

Set $z=\sqrt{\alpha(1-\alpha)}$ and use
$$
 (u_L,v_L)=(1-z-\varepsilon,1-\alpha),\qquad
 (u_R,v_R)=(1-z,\alpha).
$$
Fix a sufficiently small positive $\varepsilon$. As $\gamma$ tends to one, $D_c(x)$ tends to $v_c/(1-u_c+v_c)$ independently of $x$. Both limiting state masses are positive. The limiting left occupancy is greater under $L$ than under $R$, by strict inequality at $\varepsilon=0$ and continuity. The first two terms in the formula for $H_s$ vanish. Its final term has a strictly negative limit at $L$ and a strictly positive limit at $R$. Thus for high enough discounts the actor switches for $L$ and stays for $R$. Letting $\gamma$ tend to one first, then $\varepsilon$ to zero, makes the loss approach $B(\alpha)$.

For arbitrary independent full-support laws, time zero contributes no change and the old probability of matching at each subsequent step is at most $1-\alpha$. Hence the loss is at most $\gamma(1-\alpha)$. Use instead
$$
 (u_L,v_L)=(\alpha,1-\alpha),\qquad
 (u_R,v_R)=(\alpha+\varepsilon,\alpha).
$$
Give room $L$ starting probability $1-\varepsilon$ and command $L$ probability $\varepsilon$. Hold $\varepsilon\in(0,1-2\alpha)$ fixed as $\gamma$ tends to one. The limiting left occupancies are $1/2$ and $\alpha/(1-\varepsilon)<1/2$. The same strict sign argument applies. The old match rate tends to $\varepsilon/2+(1-\varepsilon)(1-\alpha/(1-\varepsilon))$. The switching policy matches half the time in this limit. The staying policy matches exactly when it starts on the right. Thus the new rate tends to $\varepsilon/2+(1-\varepsilon)\varepsilon$. Taking $\varepsilon$ to zero proves sharpness.

These suprema concern two rooms and actions that choose the next room. The fixed instance answers the universal question. It gives no empirical estimate for learned critics, finite replay buffers, entropy-regularized policies or repeated updates.
