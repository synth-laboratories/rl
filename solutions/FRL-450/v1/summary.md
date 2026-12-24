# Does exact Bayesian best-arm search learn exponentially fast at almost every Gaussian instance?

**Yes.** In the three-arm unit-variance Gaussian model with an initialized improper flat prior, the exact finite-horizon Bayes optimal best-arm identification policy achieves **exponentially decaying frequentist simple regret at every mean vector $\mu \in \mathbb{R}^3$ with pairwise-distinct coordinates**, and therefore at Lebesgue-almost every $\mu \in \mathbb{R}^3$.

Specifically, for every $\mu = (\mu_1, \mu_2, \mu_3) \in \mathbb{R}^3$ with $\mu_1, \mu_2, \mu_3$ pairwise distinct, setting $\Delta_{\min} := \min_{i \ne j} |\mu_i - \mu_j| > 0$ and $\Delta_{\max} := \max_{i \ne j} |\mu_i - \mu_j| \ge 2\Delta_{\min}$, there is an explicit horizon threshold $T_0(\mu)$ such that for all integers $T \ge T_0(\mu)$,
$$R_\mu(T) \le 3 \Delta_{\max} \, T \exp\!\left(-\frac{\Delta_{\min}^4}{393216 \, \Delta_{\max}^2} \, T\right), \qquad \liminf_{T \to \infty} -\frac{1}{T} \log R_\mu(T) \ge \frac{\Delta_{\min}^4}{393216 \, \Delta_{\max}^2} > 0.$$
Since the set of mean vectors with at least two tied coordinates is the union of three hyperplanes $\{\mu_1 = \mu_2\} \cup \{\mu_1 = \mu_3\} \cup \{\mu_2 = \mu_3\}$ of $3$-dimensional Lebesgue measure zero, this settles Conjecture 9 (Section 7) of Komiyama & Gharat (arXiv:2202.05193v4; originally Conjecture 8 of v2) in the affirmative. Komiyama & Gharat's Theorem 2 showed that exponential decay fails on the measure-zero half-plane $\{\mu_1 = \mu_2 < \mu_3\}$ (and its permutations), where two tied suboptimal arms can trap the exact Bayesian policy; our theorem shows that this failure is genuinely confined to the measure-zero locus of tied means.

## How the exact 3-arm Bellman value prevents arm starvation

Analyzing the exact finite-horizon Bayes optimal policy directly is notoriously difficult because its $3$-arm Bellman recursion has no known closed form. Our proof bypasses asymptotic approximation of the $3$-arm Bellman equation by combining two exact finite-horizon structural theorems:

1. **Universal Deterministic Count-Cap Theorem (Part I):** Passing to translation-invariant difference coordinates $\theta = (m_Y - m_X, m_Z - m_X) \in \mathbb{R}^2$, the reduced terminal-maximum value function $\widetilde{W}_r(\theta; N)$ is convex in $\theta$, non-increasing in $N$, and obeys an exact **Variance-Shift Inequality** bounding the value lost from incrementing an arm's pull count by a centered Gaussian spread along that arm's coordinate axis. Decomposing the diagonal update of arm $X$ as a convex combination of axis updates for $Y$ and $Z$ and invoking strict Gaussian spreading for non-affine convex functions shows that arm $X$ is **strictly suboptimal** whenever
   $$\sqrt{N_X(N_X + 1)} > \sqrt{(N_Y + r - 1)(N_Y + r)} + \sqrt{(N_Z + r - 1)(N_Z + r)}.$$
   Applied to the final pull of any arm, this proves **deterministically** (for every $T \ge 3$, every sample path, and every tie-breaking rule) that every arm receives strictly fewer than $\frac{2}{3} T$ pulls, forcing at least two arms to receive strictly more than $\frac{1}{6} T$ pulls.

2. **One-Sided Two-Arm Bellman Reduction & Late-Window Exclusion (Part II):** Suppose on an exponentially high-probability sample-mean concentration event $\mathcal{E}_T(\eta)$ that some arm $Z$ were starved ($N_Z(T) < \alpha T$). By Part I, both remaining arms $X, Y$ (ordered with $\mu_X > \mu_Y$) have final counts $> \frac{1}{6} T$, so throughout a late time window of length $> \alpha T$ both maintain counts $> \frac{1}{12} T$ and separated empirical means $\hat{\mu}_X(t) - \hat{\mu}_Y(t) \ge \frac{1}{2}\Delta_{\min}$. Consequently, arm $Y$'s posterior expected overshoot $\varepsilon_{Y, X}(s_t) = \mathbb{E}_{\Pi_{s_t}}[(\theta_Y - \theta_X)_+]$ is exponentially small ($\le \pi^{-1/2} e^{-\Delta_{\min}^2 T / 192}$). Because $\varepsilon_{Y, X}$ is a martingale under posterior updates, a 6-line backward induction bounds the exact $3$-arm action values within $\varepsilon_{Y, X}(s_t)$ of an auxiliary **$2$-arm** Bellman problem on $\{X, Z\}$ (where pulling $Y$ is an idle step)—with zero $r$-fold error accumulation. That auxiliary $2$-arm problem admits an exact closed form, in which pulling the starved arm $Z$ strictly beats both $X$ and $Y$ by a margin much larger than $\varepsilon_{Y, X}(s_t)$. Thus the exact $3$-arm policy must pull $Z$ at every step of the window, contradicting $N_Z(T) < \alpha T$. Therefore every arm receives at least $\alpha T$ pulls on $\mathcal{E}_T(\eta)$, all sample means concentrate within $\frac{1}{4}\Delta_{\min}$ of $\mu$, and the unique optimal arm is recommended with zero loss.

## Certified Decay Rates Across Representative Instances

Because the proof separates the two heavily pulled arms $X$ and $Y$ via $\mu_X - \mu_Y \ge \Delta_{\min}$, the guaranteed exponential lower bound scales with $\Delta_{\min}^4 / \Delta_{\max}^2$ and vanishes precisely as an instance approaches a tie hyperplane:

| Instance $\mu = (\mu_1, \mu_2, \mu_3)$ | $\Delta_{\min}$ | $\Delta_{\max}$ | Starvation threshold $\alpha(\mu)$ | Certified rate lower bound $\liminf -\frac{1}{T}\log R_\mu(T)$ | Status |
| --- | --- | --- | --- | --- | --- |
| Balanced $(0, 1, 2)$ | $1.0$ | $2.0$ | $2.03 \times 10^{-5}$ | $\ge 6.36 \times 10^{-7}$ | Exponential decay (proved) |
| Asymmetric $(0, 0.5, 2)$ | $0.5$ | $2.0$ | $5.09 \times 10^{-6}$ | $\ge 3.97 \times 10^{-8}$ | Exponential decay (proved) |
| Near-tie suboptimal $(0, 0.1, 2)$ | $0.1$ | $2.0$ | $2.03 \times 10^{-7}$ | $\ge 6.36 \times 10^{-11}$ | Exponential decay (proved) |
| Tied suboptimal $(0, 0, 1)$ | $0$ | $1.0$ | — | $= 0$ (Komiyama & Gharat, Theorem 2) | Measure-zero exceptional set |

On Komiyama & Gharat's tied-suboptimal instance $(0, 0, \Delta)$, the two heavily pulled arms can be the two tied arms with $\mu_X = \mu_Y = 0$; then $\hat{\mu}_X(t) - \hat{\mu}_Y(t)$ has no positive drift, $\varepsilon_{Y, X}(s_t)$ decays only polynomially ($O(T^{-1/2})$) rather than exponentially, and the two-arm reduction no longer forces pulls on the starved arm. Pairwise distinctness is thus the exact structural condition separating exponential convergence from Komiyama & Gharat's polynomial obstruction.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
