# Why bigger batches do not save the last iterate in adaptive level sampling

Consider the one-level, one-step, two-action witness from [Theorem 1](manuscript.md#2-proof-of-theorem-1-minimal-rational-cinfty-refutation): $N = H = d = |S| = |O| = 1$, $A = \{0, 1\}$, rewards $r(1) = +1$, $r(0) = -1$, teacher simplex $\Delta_1 = \{(1)\}$, and smooth policy
$$
\pi_x(1) = \frac{1}{2} + \frac{x^2}{4(1+x^2)}, \qquad \pi_x(0) = \frac{1}{2} - \frac{x^2}{4(1+x^2)}.
$$
Recall $J(x) = \frac{x^2}{2(1+x^2)}$, $\Phi(x) = -J(x)$, and $\Phi'(x) = -\frac{x}{(1+x^2)^2}$.

## Questions

1. **Exact one-step REINFORCE calculation.** Fix $\eta_x = 1$, $K = 1$, and $b_x = 1$. Initialize at $x_0 = \frac{1}{2(1+\eta_x)^K} = \frac{1}{4}$. Compute the exact action probabilities $\pi_{1/4}(1)$ and $\pi_{1/4}(0)$, both realizations $g(1/4; 1)$ and $g(1/4; 0)$ of the score-function estimator, and verify unbiasedness $\mathbb{E}[g(1/4; A)] = J'(1/4)$.
2. **Terminal gradient on every path.** Continuing from Question 1, compute both possible terminal iterates $x_1$ and verify that $|\Phi'(x_1)| > \frac{1}{5}$ in both outcomes. What happens to the range of possible values of $x_1$ if you increase the batch size from $b_x = 1$ to $b_x = 10^6$?
3. **Average iterate versus last iterate.** Now take $\eta_x = 10^{-2}$ and $K = 1000$, initialized at $x_0 = \frac{1}{2}(1.01)^{-1000} \approx 2.38 \times 10^{-5}$. Show that the pathwise time-averaged squared gradient $\frac{1}{K}\sum_{k=0}^{K-1} |\Phi'(x_k)|^2$ is strictly less than $0.0125$, while the terminal gradient $|\Phi'(x_{1000})|$ exceeds $0.2$ on every sample path.
4. **Falsifiable prediction.** Fix the witness instance above with $\eta_x = 10^{-2}$ and $K = 1000$, initialized at $x_0 = \frac{1}{2}(1.01)^{-1000}$. Predict what happens to $\mathbb{E}\,|\Phi'(x_{\text{out}})|$ under two interventions:
   - *(a)* Increase the student batch size $b_x$ from $1$ to $10{,}000$, keeping the output at the predetermined terminal iterate $x_{\text{out}} = x_{1000}$.
   - *(b)* Keep $b_x = 1$, but replace the terminal index with a uniformly random stopping index $I \sim \mathrm{Unif}\{0, 1, \dots, 999\}$, outputting $x_{\text{out}} = x_I$.

---

## Common mistake

> *"The average-iterate bound $\frac{1}{K}\sum_{k=0}^{K-1}\mathbb{E}\|\nabla\Phi(x_k)\|^2 = O(1/(\eta_x K) + \sigma^2/b_x)$ goes to zero as $K$ and $b_x$ grow, so taking a huge batch size $b_x$ and large horizon $K$ must make the final iterate $x_K$ nearly stationary too."*

**Why this fails:** In nonconvex optimization, a vanishing time average only means that *most* iterates have small gradient—not that the *last* iterate does. When $x_0$ starts exponentially close to an unstable stationary point ($x = 0$), the trajectory spends roughly $K - O(1/\eta_x)$ steps with tiny gradient and only bursts onto the steep flank in the final $O(1/\eta_x)$ steps. Increasing $b_x \to \infty$ merely reduces the stochastic variance between the two positive score branches $g(x; 1)$ and $g(x; 0)$—which already agree to first order at $x = 0$—leaving the deterministic escape timing completely intact.

---

## Worked answers

**1.** At $x_0 = 1/4$, we have $x_0^2 = 1/16$ and $1 + x_0^2 = 17/16$, so $q(1/4) = \frac{1/16}{4(17/16)} = \frac{1}{68}$. Hence
$$
\pi_{1/4}(1) = \frac{1}{2} + \frac{1}{68} = \frac{35}{68}, \qquad \pi_{1/4}(0) = \frac{1}{2} - \frac{1}{68} = \frac{33}{68}.
$$
Using $g(x; 1) = \frac{x}{(1+x^2)(1+\frac{3}{2}x^2)}$ and $g(x; 0) = \frac{x}{(1+x^2)(1+\frac{1}{2}x^2)}$:
$$
g(1/4; 1) = \frac{1/4}{(17/16)(35/32)} = \frac{128}{595} \approx 0.215126, \qquad g(1/4; 0) = \frac{1/4}{(17/16)(33/32)} = \frac{128}{561} \approx 0.228164.
$$
Checking unbiasedness:
$$
\frac{35}{68} \cdot \frac{128}{595} + \frac{33}{68} \cdot \frac{128}{561} = \frac{128}{68 \cdot 17} + \frac{128}{68 \cdot 17} = \frac{256}{1156} = \frac{64}{289} = \frac{1/4}{(17/16)^2} = J'(1/4).
$$

**2.** With $\eta_x = 1$ and $b_x = 1$:
- If $A_0 = 1$ (probability $35/68$), $x_1 = \frac{1}{4} + \frac{128}{595} = \frac{1107}{2380} \approx 0.465126$ and $|\Phi'(x_1)| \approx 0.314383 > 0.2$.
- If $A_0 = 0$ (probability $33/68$), $x_1 = \frac{1}{4} + \frac{128}{561} = \frac{1073}{2244} \approx 0.478164$ and $|\Phi'(x_1)| \approx 0.316758 > 0.2$.

If $b_x$ increases to $10^6$, the batch mean $\bar{g}_0$ is a convex combination of $g(1/4; 1)$ and $g(1/4; 0)$, so $x_1$ concentrates tightly around its expectation $\frac{1}{4} + \frac{64}{289} \approx 0.471453$—strictly inside $[0.465126, 0.478164]$—with $|\Phi'(x_1)| \approx 0.31558 > 0.2$. Larger batches narrow the spread without lowering the terminal gradient below $0.314$.

**3.** By [Step 3 of Theorem 1](manuscript.md#2-proof-of-theorem-1-minimal-rational-cinfty-refutation), every sample path obeys $0 < x_k \le r_k = \frac{1}{2}(1.01)^{-(1000-k)}$ and $|\Phi'(x_k)| \le x_k \le r_k$. Therefore
$$
\frac{1}{1000} \sum_{k=0}^{999} |\Phi'(x_k)|^2 \le \frac{1}{1000} \sum_{k=0}^{999} r_k^2 < \frac{1}{1000 \cdot 4 (0.01)(2.01)} = \frac{1}{80.4} \approx 0.01244 < 0.0125.
$$
Yet at $k = 1000$, Theorem 1 guarantees $\frac{5}{16} < x_{1000} \le \frac{1}{2}$ and $|\Phi'(x_{1000})| > \frac{1}{5} = 0.2$ (in fact $|\Phi'(x_{1000})| \in [0.298768, 0.307140]$) on every sample path.

**4.**
- *(a)* Increasing $b_x$ from $1$ to $10{,}000$ leaves $\mathbb{E}\,|\Phi'(x_{1000})|$ **bounded above $0.2987$** (strictly $> 0.2$): variance reduction cannot prevent the deterministic escape from the plateau at step $1000$.
- *(b)* Switching to a uniformly random stopping index $I \sim \mathrm{Unif}\{0, \dots, 999\}$ causes $\mathbb{E}\,|\Phi'(x_I)|$ to **drop dramatically below $0.112$** (by Cauchy–Schwarz, $\mathbb{E}\,|\Phi'(x_I)| \le \bigl(\frac{1}{1000}\sum_{k=0}^{999}\mathbb{E}|\Phi'(x_k)|^2\bigr)^{1/2} < \sqrt{0.01244} \approx 0.1115$, and even tighter directly via $\frac{1}{1000}\sum r_k < \frac{1}{20} = 0.05$). This directly separates the average/random-iterate regime from the predetermined last-iterate regime.
