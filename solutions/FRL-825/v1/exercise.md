# Exercise · How a second PPO pass reverses the drift

A two-stage MDP starts with a choice between actions $i$ and $j$. Both lead to one-action states where the announced outcome is paid. Action $j$ pays zero. Action $i$ pays $1/2$ with probability $1/8$ and $-1/20$ otherwise. There are no other rewards and $\gamma=1$. Use one trajectory per batch, one minibatch per epoch, actor and critic steps equal to one, and symmetric clip widths $1/5$. Once each outcome has been seen, the last-layer critic is exact and the root critic is the previous return. A rare observation with signed advantage $h$ moves its action's log odds by $h$ on the first pass in the limit of small old probability. On a second active pass it adds $h e^h$. The signed clip suppresses positive-advantage motion above ratio $6/5$ and negative-advantage motion below ratio $4/5$.

1. Find the true value gap. As action $i$ becomes rare, explain which of its outcomes can act on the second pass. Compute its limiting expected log-odds jump per rare observation.
2. Exchange the roles and find the jump for rare $j$. Use the two signs to predict the limit. What happens when there is only one pass? Why can the policy gradient tend to zero at the wrong corner?
3. For two passes, let $D$ be the joint return range length and $c=2\eta_a m/(BH)$. Interpret the bound $cD\le\log(1+\epsilon_+)$. Why does a guarantee on the liminf value gap allow recurrent swings?
4. Let $A_n$ be cumulative actor step and let $r_n=1/\log(2+A_n)$ be the ratio of critic to actor steps. Compare the cumulative exposure tests for two and three layers. What does a late state expose about the difference between visiting it infinitely often and learning its value?
5. On the deterministic paying-versus-zero example in Section 8, the limiting log-odds equation in actor-step time is $\dot x=p(1-p)$, with $p=(1+e^{-x})^{-1}$ and $x(0)=0$. Compute the time to hit $z>0$. Convert this to leading-order rollout counts for one and $K$ passes under equal per-update steps and then under equal total steps per batch.

## Answer key

**1. The rare better action.** Its mean is $1/16-7/160=3/160$. After a win the second-pass ratio tends to $e^{1/2}>6/5$, so the second gradient is clipped. After a loss it tends to $e^{-1/20}>4/5$, so the loss acts twice. The mean jump is $M_i=1/16-(7/160)(1+e^{-1/20})<0$.

**2. The other corner.** The baseline of rare $j$ is the preceding $i$ outcome. Its advantages are therefore $-1/2$ and $1/20$. A large negative jump has $e^{-1/2}<4/5$ and stops after one pass. The small positive jump has $e^{1/20}<6/5$ and acts twice. Thus $M_j=-1/16+(7/160)(1+e^{1/20})>0$. The corner theorem gives almost-sure extinction of $i$. With one pass the drift signs are those of the true mean differences, $3/160$ for rare $i$ and $-3/160$ for rare $j$, so $i$ wins. The objective has gradient in the two logits proportional to $p_i(1-p_i)$, which tends to zero at either corner.

**3. The two-pass threshold.** The largest positive scaled advantage is at most $cD$. Below the threshold, its first limiting move leaves the second update active. At equality the finite-positive-probability correction for an extremal sample keeps the ratio strictly below the upper clip, using that all common samples then have nonnegative advantages and move the rare log odds weakly downward. The threshold prevents the strictly better action from being permanently lost. Arbitrarily good policies along a subsequence still give zero liminf value gap if other subsequences repeatedly approach the worse action.

**4. The two clocks.** At actor time $u=A_n$, the two-layer clock is $f_1(u)=\log(1+u)$, and the three-layer clock is $f_2(u)=\log(1+\log(1+u))$. The integrands $r f_1'$ and $r f_2'$ are respectively asymptotic to $1/(u\log u)$ and $1/[u(\log u)^2]$. The first test diverges and the second converges. In the manuscript's adverse chain, action probabilities can become small enough that the sum of critic steps at the final state is finite although the count of visits is infinite.

**5. The rollout budget.** Integrate $1/[p(1-p)]=e^x+2+e^{-x}$ over $[0,z]$ to obtain $e^z-e^{-z}+2z$. Dividing by the accumulated actor increment per batch gives leading cost $(e^z-e^{-z}+2z)/(K\eta_a)$. At a common $\eta_a$ the one-pass method uses asymptotically $K$ times as many fresh rollouts. Giving the one-pass method step $K\eta_a$ matches the leading cost, and the extra passes have no leading advantage in gradient computations in the equal-per-update comparison.

[Full argument](manuscript.md) · [Verification scope](review/scope.md)
