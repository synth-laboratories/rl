# Can KL-UCB-Switch violate the usual finite-time UCB regret bound?

**Yes.** The fixed-horizon KL-UCB-Switch policy of Garivier, Hadiji, Ménard, and Stoltz can exceed the uniform finite-time sub-UCB regret benchmark by an arbitrarily large factor when the number of arms $K$ and reward laws $\nu$ vary with the horizon $T$. This confirms the double-star conjecture in Table 1 of Qin, Jun, and Zhang (NeurIPS 2023) as frozen in [FRL-468 v1](statement.md):

$$\sup_{K \ge 2,\, T \ge K,\, \nu : \exists a : \Delta_a > 0} \frac{R_T(\nu)}{\sum_{a : \Delta_a > 0} (\log T) / \Delta_a} = \infty.$$

For every even $K \ge 4$ and horizon $T = K^3$, the $K$-arm instance with one $\mathrm{Bernoulli}(1/2)$ optimal arm, one deterministic arm at $\frac{1}{2} - \frac{1}{4K}$, and $K - 2$ deterministic arms at $0$ achieves

$$R_{K^3}(\nu^{(K)}) > \frac{3 K^2}{128}, \qquad \sum_{a : \Delta_a > 0} \frac{\log T}{\Delta_a} = (6K - 4)(3 \log K) < 18 K \log K,$$

so the ratio exceeds $\frac{K}{768 \log K} > \frac{\sqrt{K}}{1536} \to \infty$ as $K \to \infty$.

## Why the $K_{\inf}$ switch does not prevent failure

KL-UCB-Switch is simultaneously minimax optimal ($R_T \le K - 1 + 23\sqrt{KT}$) and asymptotically optimal for every *fixed* instance as $T \to \infty$. To reach the $\sqrt{KT}$ minimax rate, however, it replaces the $\log T$ confidence numerator of standard UCB with the MOSS numerator $\max(0, \log(T / (K n)))$ and switches from its empirical-$K_{\inf}$ index to the MOSS index $m + \sqrt{h/2}$ once an arm's pull count exceeds $\lfloor (T/K)^{1/5} \rfloor$.

When $T = K^3$ and an arm reaches $n_0 = K^2 = T / K$ pulls:

1. **Zero exploration bonus on the optimal arm:** Because $K^2 > \lfloor K^{2/5} \rfloor$, arm 1 has already switched to the MOSS branch, and $\log(T / (K n_0)) = \log 1 = 0$ collapses its index to its raw empirical mean $\bar{X}_{1, K^2}$.
2. **Floor on the near-optimal arm in both branches:** Whether arm 2 is still in the empirical-$K_{\inf}$ branch or has switched to MOSS, its index is always at least its empirical mean $m_2 = \frac{1}{2} - \frac{1}{4K}$. In the $K_{\inf}$ branch—even under the strict-mean definition $\mathbb{E}_P[Y] > x$—perturbing $Q$ toward $\delta_1$ via $P_\varepsilon = (1 - \varepsilon) Q + \varepsilon \delta_1$ gives $K_{\inf}(Q, m) = 0$ for every law $Q$ on $[0, 1]$ with mean $m < 1$.
3. **Constant-probability trapping:** Whenever arm 1's first $K^2$ $\mathrm{Bernoulli}(1/2)$ draws average strictly below $\frac{1}{2} - \frac{1}{4K}$, arm 1 can never be pulled a $(K^2 + 1)$-st time because $U_1 < m_2 \le U_2$ strictly. An elementary central-binomial bound shows this event occurs with probability strictly exceeding $1/8$ for all even $K \ge 4$, forcing at least $K^3 - K^2$ suboptimal pulls of gap at least $1/(4K)$.

| Quantity (even $K \ge 4$, $T = K^3$) | Bound | Scaling in $K$ |
| --- | --- | --- |
| Switch threshold $\lfloor (T/K)^{1/5} \rfloor$ | $\lfloor K^{2/5} \rfloor < K^2$ | $K^{2/5}$ |
| Trapping probability $\mathbb{P}(E)$ | $> 1/8$ (approaches $\Phi(-1/2) \approx 0.309$) | $\Theta(1)$ |
| Expected regret $R_{K^3}(\nu^{(K)})$ | $> 3K^2 / 128$ | $\Omega(K^2)$ |
| Sub-UCB benchmark $\sum_{a:\Delta_a>0} (\log T)/\Delta_a$ | $(6K - 4)(3 \log K) < 18 K \log K$ | $\Theta(K \log K)$ |
| Sub-UCB ratio | $> K / (768 \log K) > \sqrt{K} / 1536$ | $\Omega(K / \log K)$ |

## Verification, prior work, and boundaries

- **Machine-checked proof:** [Lean 4](Solution.lean) checks the full measure-theoretic statement on `Measure.pi` with Mathlib's `InformationTheory.klDiv` across 7 terminal declarations (`FrontierRL.KLUCBSwitch468.Certificate.*`), replayed independently with `--trust=0 -DwarningAsError=true` and standard axioms only ([scope audit](review/scope.md)).
- **Prior work:** Tor Lattimore (JMLR 2018; *Bandit Algorithms* Ch. 9 Note 2) gave the underlying $T = K^3$ failure geometry for pure Gaussian MOSS; our proof closes the bounded-$[0,1]$ switching policy rigorously across both index branches. Praharaj and Khamaru (2025) proved Lai–Wei statistical instability (failure of CLT) for KL-UCB-Switch, a separate property from sub-UCB regret. No prior proof resolving FRL-468 was located through 2026-12-22 ([literature review](review/literature.md)).
- **Scope:** The theorem resolves fixed-horizon KL-UCB-Switch as specified in FRL-468 v1. The same mechanism works for atomless continuous Uniform laws on $(0, 1)$ ([manuscript](manuscript.md)). Anytime KL-UCB-Switch is a separate question, and independent human technical review and priority confirmation remain pending.
