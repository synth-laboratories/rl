# How much does the next observation tell you?

Let $W$ be a standard Brownian motion starting at zero. On an interval of length $\Delta=1/M$ starting at $t=i\Delta$, choose a number $v$ using observations through time $t$ and keep it fixed. The loss rate at time $t+s$ is $(v-\sin W_{t+s})^2$.

1. Find the conditional mean and variance of $\sin W_{t+s}$. Show that even a controller knowing the law incurs expected integrated loss at least $(1-e^{-1})\Delta/4$ over all $M$ intervals.
2. Give a grid policy whose expected loss over the same horizon is at most $\Delta/2$.
3. Consider another process $Y$ driven by independent Brownian noise. On each interval choose $a\in\{-1,1\}$ and keep it fixed. Its drift is $\xi a \Delta\cos(2\pi M t)$ at physical time $t$, where $\xi$ is an unknown sign. What is the law of the grid observations of $Y$? When would an observation inside the interval distinguish the laws?

## Answer key

Condition on $W_t=z$ and use the Gaussian characteristic function. The mean is $e^{-s/2}\sin z$, and the second moment is $(1-e^{-2s}\cos(2z))/2$. Subtracting the square of the mean gives
$$
 \frac{1-e^{-s}}2(1+e^{-s}\cos(2z)).
$$
No choice of $v$ can remove the conditional variance. As $\mathbb E\cos(2W_t)=e^{-2t}$, the expected variance is at least $(1-e^{-s})/2$, which is at least $(1-e^{-1})s/2$ for $s$ in $[0,1]$. Integrating and summing gives the stated bound.

Set $v=\sin W_t$. The sine function is 1-Lipschitz, so the expected squared error is at most the variance $s$ of the Brownian increment. Integration gives $\Delta/2$ over one unit of time.

For the second process with unit volatility and fixed initial state, the integral of the drift over each full step is zero, whatever the chosen action. Thus even adaptively selected actions give the same grid law for both signs. At one quarter of the way through an interval, the two conditional means differ by $\Delta^2/\pi$ in absolute value. The observation is noisy, so a difference in laws does not mean that one reading identifies the sign with certainty.
