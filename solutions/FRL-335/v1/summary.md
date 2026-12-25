# Does the finite-horizon Gittins rule attain the exact logarithmic regret?

**Yes.** For every fixed number of arms $d \ge 2$, every fixed vector of real means $\mu = (\mu_1, \dots, \mu_d) \in \mathbb{R}^d$, and every fixed choice of independent proper Gaussian priors $\mathcal{N}(\mu_{i,0}, v_{i,0})$ with $\mu_{i,0} \in \mathbb{R}$ and $v_{i,0} \in (0, \infty)$, the exact undiscounted finite-horizon Gittins index strategy attains the sharp information-theoretic asymptotic regret coefficient for unit-variance Gaussian bandits:
$$\lim_{n \to \infty} \frac{R_\mu(n)}{\log n} \;=\; \sum_{i : \Delta_i > 0} \frac{2}{\Delta_i},$$
where $\Delta_i := \max_{1 \le j \le d} \mu_j - \mu_i$ and $R_\mu(n) := \mathbb{E}_\mu\!\left[\sum_{t=1}^n \Delta_{A_t}\right]$ is the frequentist expected regret conditional on $\mu$.

This resolves the open question posed by Tor Lattimore (*Regret Analysis of the Finite-Horizon Gittins Index Strategy for Multi-Armed Bandits*, November 2015 preprint, p. 11; COLT 2016, Section 4, *Discussion — Asymptotic optimality*, p. 12) and reiterated by Emilie Kaufmann (*On Bayesian index policies for sequential resource allocation*, *Annals of Statistics* 2018 / `arXiv:1601.01190v3`, Section 4.2, p. 13). Lattimore established that the exact finite-horizon Gittins policy achieves $\limsup_{n\to\infty} R_\mu(n)/\log n \le c \sum_{i:\Delta_i>0} \Delta_i^{-1}$ for a universal constant $c > 0$, while noting that a zero-margin analysis leaves a failure probability of order $\mathrm{polylog}(n)/n$ that prevents obtaining the exact Lai–Robbins constant $c = 2$. Our proof closes the gap completely from first principles—without Brownian motion, free-boundary PDEs, or external diffusion asymptotics—and is machine-checked end to end in standalone Lean 4.24.0 (`Solution.lean`, 17 certified targets, standard axioms only).

*Human technical review is pending; no priority claim is made.*

## How the proof works

Write $\gamma(m, v, h) = m + \alpha(v, h)$ by shift invariance (Lemma 1), where $\alpha(v, h) := \gamma(0, v, h) \ge 0$ and $\alpha(v, 1) = 0$. The resolution combines four elementary ingredients:

1. **Sharp Prophet Upper Bound on $\alpha(v, h)$ (Lemmas 2–3).** For $Z_0 = \sqrt{v}\,\tilde{Z}$ with $\tilde{Z} \sim \mathcal{N}(0, 1)$, any stopping time $1 \le \tau \le h$ satisfies pointwise $(\tilde{Z} - z)\tau \le (\tilde{Z} - z) + (h - 1)(\tilde{Z} - z)_+$. Combining this with the truncated-expectation bound $\mathbb{E}[(\tilde{Z} - z)_+] \le \phi(z)/z^2$ at $z = \sqrt{2\log h}$ immediately yields
   $$0 \;\le\; \alpha(v, h) \;\le\; \sqrt{2 v \log h} \qquad (\forall v > 0,\; h \ge 1).$$
   This three-line bound already carries the sharp $\sqrt{2}$ constant needed for suboptimal pulls.

2. **Explicit Two-Stage Stopping-Time Lower Bounds on $\alpha(v, h)$ (Lemma 4).** Evaluating the concrete $\mathcal{F}_k$-adapted stopping time $\tau = k + (h - k)\mathbf{1}\{M_k > z\sqrt{v}\}$ (where $M_k = \frac{v}{1+kv}\sum_{j=1}^k Y_j$ is orthogonal to $Z_0 - M_k$) gives $\tilde{\mathbb{E}}[(Z_0 - z\sqrt{v})\tau] = \sqrt{v}\big(-kz + (h - k)\mathbb{E}[(\tilde{M}_k - z)_+]\big)$ with $\tilde{M}_k \sim \mathcal{N}(0, \frac{k}{v^{-1}+k})$. Taking $k = 1$ proves $\lim_{h\to\infty}\alpha(v, h) = +\infty$ for every fixed $v > 0$; taking $k = \lceil z^2/(2v) \rceil$ proves the uniform lower bound
   $$\frac{\alpha(v, h)}{\sqrt{v}} \;\ge\; \sqrt{2\log(v h) - 5\log\log(v h) - 11} \;\ge\; \sqrt{\tfrac{1}{2}\log(v h)} \qquad (\forall v \in (0, 1],\; v h \ge e^{18}).$$

3. **Fixed-$\varepsilon$ Regret Decomposition & $O(1)$ Optimal-Arm Under-Estimation (Lemmas 5–6, Theorem 1).** Fix an optimal arm $i^*$ ($\mu_{i^*} = \mu^*$), a suboptimal arm $i$ ($\Delta_i > 0$), and an arbitrary margin $\varepsilon \in (0, \Delta_i / 2)$, splitting $\{A_t = i\} \subseteq \{A_t = i,\; \gamma_i(t) \ge \mu^* - \varepsilon\} \cup \{\gamma_{i^*}(t) < \mu^* - \varepsilon\}$.
   - **Event B ($\gamma_i(t) \ge \mu^* - \varepsilon$):** Lemma 3 and injectivity of $t \mapsto N_i(t - 1)$ on $\{A_t = i\}$ yield at most $\frac{2\log n}{(\Delta_i - 2\varepsilon)^2} + O_{\mu, \text{prior}, \varepsilon}(1)$ expected pulls.
   - **Event A ($\gamma_{i^*}(t) < \mu^* - \varepsilon$):** Swapping $\sum_{t=1}^n \sum_{s=0}^{t-1} = \sum_{s=0}^{n-1} \sum_{h=1}^{n-s}$ partitions optimal-arm pull counts into three regimes, **each bounded by a finite constant independent of $n$**:
     - *$s = 0$:* Deterministic; vanishes for $h \ge H_0$ because $\alpha(v_{i^*,0}, h) \to +\infty$.
     - *$1 \le s < S_0$:* The proper prior precision $\lambda_{i^*,0} = v_{i^*,0}^{-1} > 0$ shrinks the frequentist variance of $m_{i^*,s}$ relative to $v_{i^*,s}$, inflating the Gaussian $z$-score by $\beta_s = \sqrt{1 + \lambda_{i^*,0}/s} > 1$ and yielding summable decay $(h/(\lambda_{i^*,0}+s))^{-(1 + \lambda_{i^*,0}/(2s))}$.
     - *$s \ge S_0$:* The fixed margin $\varepsilon > 0$ overcomes prior bias to add $\ge \frac{\varepsilon}{2}\sqrt{s}$ to the $z$-score. Squaring produces a cross-term $a\sqrt{\log x_h}$ ($a = \varepsilon/(2\sqrt{2})$) that dominates $-\frac{5}{2}\log\log x_h$ so $x^{-1}(\log x)^{5/2} e^{-a\sqrt{\log x}}$ is integrable ($\le 1440/a^7$), while $e^{-\varepsilon^2 s/8}$ sums geometrically over $s$.
   Dividing by $\log n$, taking $\limsup_{n\to\infty}$, and sending $\varepsilon \downarrow 0$ establishes $\limsup_{n\to\infty} R_\mu(n)/\log n \le \sum_{i:\Delta_i>0} 2/\Delta_i$.

4. **Self-Contained Matching Lower Bound (Lemma 7, Theorems 2–3).** Because Theorem 1 gives $R_{\mu'}(n) = O_{\mu'}(\log n)$ for every mean vector $\mu' \in \mathbb{R}^d$, perturbing a single suboptimal coordinate to $\mu'_i = \mu^* + \delta$ and applying Jensen's inequality for $\exp$ to the explicit Gaussian trajectory density on $\mathbb{R}^n$ proves $\liminf_{n\to\infty} \mathbb{E}_\mu[N_i(n)]/\log n \ge 2/\Delta_i^2$ for each suboptimal arm $i$, even though each horizon $n$ defines a distinct policy $\pi_n$. Combining upper and lower bounds yields the exact limit.

## Comparison with Prior Work

| Work | Policy & Setting | Result | Relationship to FRL-335 |
| --- | --- | --- | --- |
| Lai & Robbins (1985); Garivier, Ménard, & Stoltz (2018) | Uniformly efficient policies, parametric / unit-variance Gaussian bandits | $\liminf_{n\to\infty} R_\mu(n)/\log n \ge \sum_{i:\Delta_i>0} 2/\Delta_i$ | Establishes the sharp frequentist information-theoretic benchmark |
| Chang & Lai (1987); Lai (1987); Brezzi & Lai (2002); Yao (2006) | Discounted / approximate Gittins indices via diffusion / Brownian boundaries | Asymptotic index expansions and optimality for approximate index policies | Develops asymptotic theory for approximate/discounted rules, not exact undiscounted finite-horizon Gittins |
| Lattimore (Nov 2015 / COLT 2016, Thm. 12 & §4) | Exact finite-horizon Gittins index strategy, Gaussian bandits, arbitrary proper priors | $\limsup_{n\to\infty} R_\mu(n)/\log n \le c\sum_{i:\Delta_i>0} \Delta_i^{-1}$ for universal $c > 0$ | Proved logarithmic rate and posed exact constant $c = 2$ as open question (FRL-335) |
| Kaufmann (2017 / *Ann. Statist.* 2018, Thm. 8 & §4.2) | Tractable approximate-Gittins rules (`Bayes-UCB`, `kl-UCB+`, `kl-UCB-H+`) | Exact asymptotic optimality in exponential families | Explicitly notes exact finite-horizon Gittins optimality remains unresolved |
| Farias & Gutin (NIPS 2016 / *Oper. Res.* 2022) | Optimistic Gittins Index (OGI) approximations with increasing discount factors | Exact Lai–Robbins asymptotic optimality for OGI approximations | Covers discounted optimistic approximations, not the exact undiscounted finite-horizon rule |
| **This resolution (Theorems 1–3)** | **Exact undiscounted finite-horizon Gittins index strategy, arbitrary $d \ge 2$, real means, proper Gaussian priors** | **$\lim_{n\to\infty} R_\mu(n)/\log n = \sum_{i:\Delta_i>0} 2/\Delta_i$** | **Complete elementary resolution, machine-checked in Lean 4.24.0 (human technical review pending)** |

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
