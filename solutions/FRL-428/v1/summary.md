# Can a Gaussian bandit rank arms independently and attain all three regret guarantees?

**Yes.** There exists an explicit family $\{\pi_{K, T}\}_{K \ge 2,\, T \ge K}$ of deterministic measurable **true-index policies**—where each arm's score depends solely on the public parameters $(K, T, t)$ and that arm's own pull count and empirical mean, with zero dependence on the observations or pull counts of any other arm—that simultaneously achieves minimax optimality, uniform finite-time Sub-UCB, and exact Lai–Robbins asymptotic optimality for unit-variance Gaussian bandits $\mathcal{N}(\mu_i, 1)$ across every $K \ge 2$, $T \ge K$, and $\mu \in \mathbb{R}^K$ (including arbitrary ties among optimal arms):
$$R_T^{\mathrm{wc}} \;\le\; 3120\sqrt{KT}, \qquad R_T(\mu) \;\le\; 1.1 \times 10^9 \sum_{i : \Delta_i > 0} \left(\Delta_i + \frac{\log T}{\Delta_i}\right), \qquad \lim_{T \to \infty} \frac{R_T(\mu)}{\log T} \;=\; \sum_{i : \Delta_i > 0} \frac{2}{\Delta_i},$$
where $\Delta_i := \max_{1 \le j \le K} \mu_j - \mu_i$, $R_T(\mu) := \mathbb{E}_\mu[\sum_{t=1}^T \Delta_{A_t}]$, and $R_T^{\mathrm{wc}} := \sup_{\mu \in \mathbb{R}^K : \max_i \Delta_i \le 1} R_T(\mu)$.

This resolves the open question posed by Tor Lattimore (*Refining the Confidence Level for Optimistic Bandit Strategies*, *JMLR* 19(20), July 2018, Section 2, paragraph preceding Table 1, p. 4). Lattimore's `ADA-UCB` achieves all three criteria simultaneously, but its exploration level couples every arm to the full vector of pull counts $(N_1(t-1), \dots, N_K(t-1))$, placing it outside the true-index class. Prior true-index algorithms each hit a distinct barrier: `MOSS` and `KL-UCB++` scale the confidence argument by $T/(K N_i)$ and violate uniform Sub-UCB on sparse-hard instances, whereas `OCUCB` uses a fixed exploration factor greater than $2$ and misses the exact asymptotic constant. Our construction resolves all three criteria simultaneously within the pure true-index class and is machine-checked end to end in standalone Lean 4.24.0 (`Solution.lean`, 4 certified targets, standard axioms only).

*Human technical review is pending; no priority claim is made.*

## The Hybrid Clock-and-Count True-Index Policy

Set $\psi := e^2$, $\log_+(x) := \max(1, \log x)$, and $g(x) := \log_+(x) + 4\log(1 + \log_+(x))$. After playing each arm $i \in \{1, \dots, K\}$ once in rounds $t = 1, \dots, K$, the policy selects in each round $t \in \{K + 1, \dots, T\}$ the arm maximizing (with smallest-label tie-breaking)
$$I_i(t) := \hat{\mu}_i(t - 1) + \sqrt{\frac{2}{N_i(t - 1)}\, f_{K, T}\big(t, N_i(t - 1)\big)}, \qquad f_{K, T}(t, s) := g\!\left(\frac{\psi T}{\min(t, Ks)}\right) = \max\!\left\{g\!\left(\frac{\psi T}{t}\right),\; g\!\left(\frac{\psi T}{Ks}\right)\right\}.$$
Here "hybrid" refers strictly to combining the public round clock $t$ and arm $i$'s own pull count $s = N_i(t - 1)$ inside arm $i$'s own index; the policy is a pure deterministic measurable true-index rule.

## How the Proof Works

1. **Iterated-Logarithm Exploration & Sharpened Dyadic Peeling (Section 3).** The correction $+4\log(1 + \log_+ x)$ preserves the leading asymptotic factor $\lim_{T\to\infty} g(\psi T)/\log T = 1$ (securing the exact constant $2$) while supplying an extra $(1 + \log_+(\cdot))^{-3}$ factor after sharpened dyadic peeling (Lemma 3.4) over discrete Gaussian bandit martingales (Ville's inequality, Lemma 3.2).

2. **Minimax Optimality with Universal Constant $C_1 = 3120$ (Section 4).** Because $f_{K, T}(t, s) \ge g(\psi T / (Ks))$, an optimal arm $i^*$ is lower-bounded uniformly across all rounds $t \in \{K+1, \dots, T\}$ by the clock-free tape functional $Y_{i^*} := \min_{1 \le s \le T}(\hat{\mu}_{i^*, s} + \sqrt{\frac{2}{s} g(\frac{\psi T}{Ks})})$, which satisfies $\mathbb{P}(-Y_{i^*} > \varepsilon) \le (\frac{80}{e} + 2)\frac{K}{T\varepsilon^2}$ (Lemma 4.1). Suboptimal pulls with $I_i(t) > -\frac{1}{2}\Delta_i$ split into empirical-mean deviations ($\le 16\sqrt{KT}$), count-bonus pulls ($\le 128 e\sqrt{KT} < 349\sqrt{KT}$), and clock-bonus pulls bounded deterministically via an integral comparison over ordered last-pull times across dyadic gap shells ($\le 2624\sqrt{KT}$). Summing all contributions gives $R_T^{\mathrm{wc}} \le 3120\sqrt{KT}$.

3. **Uniform Finite-Time Sub-UCB with Universal Constant $C_2 = 1.1 \times 10^9$ (Section 5).** To overcome arbitrary gap profiles and arbitrary ties among optimal arms without coupling arm indices, we track the global maximum index $M(t) := \max_j I_j(t)$ through nested stopping times $\sigma_q := \min\{t \ge K + 1 : M(t) < -2^{q+1}\Delta_0\}$ and unique deterministic clock budgets $B_q^* = A_q + C_B D_q g(\frac{\psi T}{2 B_q^*})$ (Lemma 5.1). At each level $q$, the arms partition into good ($G_q$), middle ($M_q$), and bad ($B_q$) sets:
   - Pulls of $B_q$ before $\sigma_q$ overflow $7 B_q^*$ with probability at most $\psi^{-4}\cdot 16^{-q}$ via a four-class deterministic decomposition and last-exceedance MGF bounds (Lemmas 3.5 & 5.2).
   - Pulls of $G_q$ before $\sigma_q$ overflow $14 B_q^*$ with probability at most $\psi^{-4}\cdot 16^{-q}$ via a **single 1-dimensional conditionally Gaussian martingale** summed over $G_q$ (Lemma 5.3), completely eliminating dependence on the number of tied optimal arms $|G_q|$.
   - On the clean-clock event $\sigma_q \le 29 B_q^*$, the count branch protects small pull counts $s \le 29 B_q^*/K$ while the clock branch protects $s > 29 B_q^*/K$ (Lemma 5.4), yielding summable $(2 + q\log 2)^{-3}$ and $(3 + q\log 2)^{-2}$ series.
   - Finally, a **2-step backward domino reduction** relates $\{\sigma_q \le T\}$ to level $q - 2$ via $M_q \subseteq B_{q-2}$ and $M_{q-2} \subseteq G_q$, closing the uniform finite-time bound $R_T(\mu) \le 1.1 \times 10^9 W$ for all $K \ge 2$, $T \ge K$, and $\mu \in \mathbb{R}^K$.

4. **Exact Asymptotic Optimality Including Ties (Section 6).** For the upper bound, splitting dyadic peeling for $-Y_{i^*} > \varepsilon$ at $s_1 = \frac{4\log u}{\varepsilon^2}$ proves $\lim_{T\to\infty} T\,\mathbb{P}(-Y_{i^*} > \varepsilon) = 0$; combined with $g(\psi T)/\log T \to 1$, this yields $\limsup_{T\to\infty} R_T(\mu)/\log T \le \sum_{\Delta_i > 0} 2/\Delta_i$. For the matching lower bound, perturbing any suboptimal arm $i$ to $\mu'_i = \max_j \mu_j + \delta$ makes arm $i$ uniquely optimal regardless of ties in $\mu$; the exact finite-horizon Gaussian trajectory KL identity $\mathrm{KL}(\mathbb{P}_\mu \,\|\, \mathbb{P}_{\mu'}) = \frac{1}{2}(\Delta_i + \delta)^2 \mathbb{E}_\mu[N_i(T)]$, binary KL data-processing, and the Sub-UCB consistency bound on $\mu$ and $\mu'$ yield $\liminf_{T\to\infty} R_T(\mu)/\log T \ge \sum_{\Delta_i > 0} 2/\Delta_i$.

## Comparison with Prior Work

| Work | Policy Class | Minimax $O(\sqrt{KT})$ | Uniform Sub-UCB | Exact Asymptotic $\sum 2/\Delta_i$ | Separation from FRL-428 |
| --- | --- | --- | --- | --- | --- |
| Lai & Robbins (1985); Garivier, Ménard, & Stoltz (2018) | Uniformly efficient policies | — | — | Lower bound benchmark | Establishes sharp asymptotic benchmark $\sum_{\Delta_i > 0} 2/\Delta_i$ |
| Audibert & Bubeck (2009), `MOSS` | True-index | Yes | No | No | Count scaling $T/(K N_i)$ breaks Sub-UCB and exact constant |
| Garivier & Cappé (2011), `KL-UCB` | True-index | No ($O(\sqrt{KT\log T})$) | Yes | Yes | Incurs $\sqrt{\log T}$ minimax overhead |
| Lattimore (2015/2016), `OCUCB` | True-index | Yes | Yes | No | Fixed exploration parameter $> 2$ misses exact constant $2$ |
| Ménard & Garivier (2017), `KL-UCB++` | True-index | Yes | No | Yes | Count scaling $T/(K N_i)$ does not supply uniform Sub-UCB |
| Lattimore (2018), `ADA-UCB` | Non-index (joint pull-count vector) | Yes | Yes | Yes | Uses all arms' pull counts $(N_1, \dots, N_K)$; posed FRL-428 |
| Qin, Jun, & Zhang (2026), `Exp-KL-MS` | Randomized (non-index) | $O(\sqrt{KT\log K})$ | Yes | Yes | Randomized; retains $\sqrt{\log K}$ minimax factor |
| **This resolution (Theorem 1)** | **Deterministic measurable true-index** | **Yes ($C_1 = 3120$)** | **Yes ($C_2 = 1.1\times 10^9$)** | **Yes (arbitrary ties)** | **Resolves FRL-428 completely; Lean 4.24.0 verified (human review pending)** |

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
