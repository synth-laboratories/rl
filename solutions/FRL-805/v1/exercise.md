# Worked Exercises · FRL-805

Use the finite coherence model from the [manuscript](manuscript.md) to derive an exact positive log-score witness, a trajectory threshold, and a case where two notions of local rigidity differ.

*Human technical review is pending. No priority claim is made.*

## Reference Definitions

- For prompt masses $d_i$ summing to one, $K(r,q)=\sum_i d_i\,\mathrm{KL}(r_i\Vert q_i)$, and the log-score gain over $p$ is $I_r(q)=K(r,p)-K(r,q)$.
- For binary rows write $B(x;a,b)=x\log a+(1-x)\log b$, where $x$ is the truth's first-label probability and $a,b$ are the ratios of the predicted to baseline probabilities for the two labels.
- A map partitions prompts into orbits. Its coherent predictors have identical probability rows within each orbit, and its operator $M$ replaces rows in an orbit by their weighted average.
- The allocation of transformation mixture weights and the prediction being scored are distinct. With heads $q^j$ and weights $w_j$, first form $\sum_j w_j q^j$, then compute its log score.

## Common Mistakes

- The positivity check for a mixture uses the log of the mixed probability for each label. Averaging the log scores of its separately chosen heads gives a different objective, which can be $-\infty$ if a head assigns zero to a label.
- A row-probability floor $\alpha$ gives a $1/\alpha$ loss Lipschitz bound. Solving an error bound proportional to $\sqrt\eta/\alpha$ gives a sufficient threshold with $\alpha^2$.
- A bound on finitely many feature directions is pathwise. The conditional mean and second-moment bounds are separate steps needed for the high-probability statement about the loss.
- A uniform Hessian bound restricts how fast the gradient can change over a short distance. Uniform closeness of values and gradients on the simplex permits narrow smooth transitions with large curvature.

## Questions

1. With equal masses on three prompts, take positive binary baseline $p=(3/4,9/20,3/4)$, where each entry is the first-label probability. The candidate maps swap prompts $1,2$ or prompts $2,3$. Verify that the mixture $q=(147/200,47/100,147/200)$ comes from one coherent head per map. Prove a strict gain against every admissible truth, with exact rational log ratios for both labels. Show that any predictor coherent for one swap loses to some admissible truth.
2. For the same baseline and two swaps, find the smallest weighted total variation tolerance $\varepsilon$ for which the baseline belongs to the convex hull of the ambiguity sets. Here each map's set permits a truth within tolerance $\varepsilon$ of some table coherent for that map.
3. Suppose the hypotheses of Theorem 2 hold, and let $b>0$ bound all coherent-truth optimizer gains from below. Derive the gap threshold needed for uniform positive gain, and explain why controlling the gap only at time $T$ does not by itself control all later times.
4. In the five-prompt example of Section 5.2, the first two rows tie at $t=0$. Verify the safe Hessian tolerance $L\le1/3$ and the sign of the first-order change in the $t$ direction for the smooth perturbations with $\epsilon>0$.

## Worked answers

**1. An exact mixture and a single-map failure.** Use weights $1/2$ on the two heads $(47/100,47/100,1)$ and $(1,47/100,47/100)$. Each head has the required tie and their average is $q$. Relative to $p$, the two label ratios are $(49/50,53/50)$ at either outside prompt and $(47/45,53/55)$ at the middle prompt. For a truth $(x,y,z)$ the exact score is
$$
3I_{(x,y,z)}(q)
=B(x;49/50,53/50)+B(y;47/45,53/55)+B(z;49/50,53/50).
$$
Take the swap $1,2$, so $x=y\in[0,1]$ and $z\in[0,1]$. Since $49/50<53/50$, the last term is minimized at $z=1$. Substitution gives the lower bound
$$
x\log\!\left[(49/50)^2(47/45)\right]+
(1-x)\log\!\left[(49/50)(53/50)(53/55)\right].
$$
The log arguments are $112847/112500$ and $137641/137500$, both greater than one. Thus the gain is positive, including when $x$ is zero or one. For swap $2,3$, exchanging the outside prompts gives the same bound with $x$ replaced by $z$. In fact the worst gain over both sets is $\frac13\log(137641/137500)>0$, attained at $(0,0,1)$ or $(1,0,0)$. The strict inequality for the full two-swap truth set is certified by `Coherence.mixed_maps`. This rational choice is a witness of positive gain. The optimum in Theorem 3 is specified by a KL projection.

For a single-map predictor, consider $v=(3/4,1/2,3/4)$, the average of the valid truths $(1/2,1/2,1)$ and $(1,1/2,1/2)$. The best possible log score at $v$ under the first swap comes from predicting the mean $5/8$ on rows $1,2$ and $3/4$ on row $3$. The first two label-ratio pairs at that best response are $(5/6,3/2)$ and $(25/18,15/22)$. Its score at $v$ obeys
$$
12 I_v(M_1v)
=\log\!\left[(5/6)^3(3/2)\big((25/18)(15/22)\big)^2\right]
=\log(1953125/2509056)<0.
$$
The last equality is a rational calculation. The sign is certified by `Coherence.single_map_loss`. For any positive predictor tied on $1,2$, its gain at $v$ is no larger than this best response, and its gain at $v$ is the mean of its gains at the two valid truths. At least one of them must therefore give negative gain. The uniform truth also gives $-\infty$ if any predicted coordinate vanishes. Reflection gives the same conclusion for the second swap.

**2. The exact misspecification boundary.** Every exact coherent table $u$ for either swap satisfies $u_1-u_2+u_3\le1$, since the tied coordinates cancel and the remaining probability is at most one. For three equally weighted binary rows, total variation between tables is $\sum_i |r_i-u_i|/3$. Thus $r_1-r_2+r_3\le1+3\varepsilon$ for every admissible $r$ and every convex mixture of them. The baseline attains $21/20$, which requires $\varepsilon\ge1/60$. At equality take $(1/2,9/20,1)$ and $(1,9/20,1/2)$. Relative to their respective coherent witnesses $(1/2,1/2,1)$ and $(1,1/2,1/2)$ each moves only the middle probability by $1/20$, for variation $1/60$. Their average is the baseline. The supporting inequality and threshold arithmetic appear in `Coherence.bias_threshold` and `Coherence.exact_tolerance`.

**3. The tail in time.** Strong convexity in distribution space gives $\|q_t-q^\dagger\|_D\le\sqrt{2\eta_t}$. Along the segment joining the two tables the gradient norm of $K(r,\cdot)$ is at most $1/\alpha$ for every truth. Thus
$$
I_r(q_t)\ge I_r(q^\dagger)-\sqrt{2\eta_t}/\alpha>0
\quad\text{if}\quad
\eta_t<\alpha^2 b^2/2 .
$$
Since $0<\alpha\le1$ and $b\le I_r(q^\dagger)$, this also implies the catalog threshold. For the full tail, the gap is a nonnegative supermartingale under the chosen stepsize. Stop at its first crossing of $\alpha^2 b^2/2$ after $T$, first up to a finite horizon and then letting the horizon grow. The crossing probability is at most $2\mathbb E\eta_T/(\alpha^2 b^2)$. The manuscript proves this for the stochastic trajectory. `Coherence.first_crossing` certifies the corresponding finite weighted trajectory calculation and `Coherence.gain_threshold` certifies the last scalar comparison.

**4. The topology separation.** On the tied slice of the feasible set $q_0+x\mathbf1+t u$ with $u=(1,0,-1/2,0,0)$, only rows one and three contribute to the $t$ derivative. At $t=0$ their displacements from baseline are both $x\ge0$. With $1-L\le F''\le1+L$, multiplying the derivative by five gives a lower bound $(1-L)x-(1+L)x/2=(1-3L)x/2\ge0$. Strict convexity in $t$ forces the optimum to stay tied. In the source topology, the smooth perturbation of Section 5.2 has a unique tied minimizer at $x=\epsilon$. Its residual vector $(\epsilon,\epsilon,3\epsilon,-1/20-6\epsilon,1/20+\epsilon)$ sums to zero, which gives stationarity along $x$. The $t$ derivative multiplied by five is its dot product with $u$, or $-\epsilon/2<0$. Increasing $t$ is feasible and improves the objective. The scalar signs are certified by `Coherence.tie_separation`, and the manuscript constructs the smooth perturbations and proves their convergence.
