# When does IDS put mass on a worse arm?

Two actions have estimated gaps $a$ and $a+b$, both positive, with $b>0$. Their information gains are $u$ and $u+v$ with $u,v>0$. A learner puts probability $p$ on the second action.

1. Find the probability minimizing $(a+bp)^2/(u+vp)$ on $[0,1]$.
2. Compute the choice for $a=0.1$, $b=0.5$, $u=0.001$, $v=0.02$. What happens if the first action is certified, so its estimated gap becomes zero while the other action retains its old score?
3. Suppose at round $t$ the two actions are orthogonal unit vectors, the first has been sampled about $t$ times and the second $m=o(t)$ times with $m\to\infty$. The information is the log of one plus reciprocal regularized count. If $a\sim A\sqrt{\log t/t}$ and $b\to\Delta>0$, what order of $m$ makes the two terms in the optimizer comparable?

## Answer key

Differentiation gives
$$
 \frac{(a+bp)(2bu-av+bvp)}{(u+vp)^2}.
$$
So the optimizer is $a/b-2u/v$ projected onto $[0,1]$. The numerical choice is $0.1$. After certification the first action alone has ratio zero.

In the last part $u\sim1/t$ and $v\sim1/m$, so $2u/v\sim2m/t$. The first term is asymptotic to $(A/\Delta)\sqrt{\log t/t}$. They are comparable when $m$ has order $\sqrt{t\log t}$. This balance on one round motivates an asymptotic analysis. It does not prove how fast the actual count grows.
