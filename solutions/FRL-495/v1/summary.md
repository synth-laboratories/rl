# Optimal single-state expert label complexity in interactive imitation learning

**Exact minimax rate (all regimes, up to universal constants, no hidden logarithms):**
$$
\mathcal{R}(N, H, B, \mu) \;=\; \Theta\!\left(\min\!\left(H,\ \frac{H B}{N},\ \frac{\mu H \ln B}{N \ln(\mu + 1)}\right)\right),
$$
with certified universal constants $\frac{1}{427}\,\Psi(N, H, B, \mu) \le \mathcal{R}(N, H, B, \mu) \le 4\,\Psi(N, H, B, \mu)$ holding **jointly** for all integers $N, H \ge 1$, $B \ge 2$, and all real recoverability constants $\mu \in [1, H]$. Equivalently, for every target suboptimality $\varepsilon \in (0, H/427]$, the optimal number of single-state expert labels (and rollouts) is
$$
N^*(\varepsilon, H, B, \mu) \;=\; \Theta\!\left(\frac{H}{\varepsilon} \cdot \min\!\left(B,\ \frac{\mu \ln B}{\ln(\mu + 1)}\right)\right).
$$

This resolves the [archived open question FRL-495 v1](../../../../questions/FRL-495/v1/)—which specializes the general state-wise lower-bound problem posed by Yichen Li and Chicheng Zhang (NeurIPS 2025, arXiv:2412.07057v3, Appendix A)—not only up to logarithms, but to exact universal constant factors across every parameter regime.

---

## Two ways adaptive post-rollout querying beats STAGGER

Li and Zhang's **STAGGER** algorithm rolls out a policy and queries the expert at a **uniformly random** time step $h_t \sim \mathrm{Unif}(\{1, \dots, H\})$, achieving $O(\min(H, \mu H \log B / N))$. Allowing the learner to choose *which* visited state in the completed rollout to query strictly improves on STAGGER in two distinct regimes:

| Parameter Regime | STAGGER Benchmark | Exact Minimax Rate $\Theta(\Psi)$ | Optimal Algorithm | Speedup over STAGGER |
|---|---|---|---|---|
| **Small policy class** ($B \le \mu$, e.g. $B = 2, \mu = H$) | $O\!\left(\min\!\left(H,\ \frac{\mu H \log B}{N}\right)\right)$ | $\Theta\!\left(\min\!\left(H,\ \frac{H B}{N}\right)\right)$ | **Alg 1:** First-disagreement elimination | Up to factor $\mu$ (up to $H$ when $B = 2$) |
| **Low recoverability** ($\mu \in [1, e)$, $B > \mu$) | $O\!\left(\min\!\left(H,\ \frac{\mu H \log B}{N}\right)\right)$ | $\Theta\!\left(\min\!\left(H,\ \frac{H \ln B}{N}\right)\right)$ | **Alg 2:** Majority vote + uniform query | Constant factor (matches STAGGER) |
| **High recoverability, large class** ($B > \mu \ge e$) | $O\!\left(\min\!\left(H,\ \frac{\mu H \log B}{N}\right)\right)$ | $\Theta\!\left(\min\!\left(H,\ \frac{\mu H \ln B}{N \ln(\mu + 1)}\right)\right)$ | **Alg 3:** Thresholded stopping-time / uniform hybrid | **Factor $\ln(\mu + 1)$** (up to $\ln H$) |
| **Saturation** ($N \lesssim \min(B, \frac{\mu \ln B}{\ln(\mu + 1)})$) | $\Theta(H)$ | $\Theta(H)$ | Trivial / any of Algs 1–3 | Saturated at horizon $H$ |

---

## Why the $\ln(\mu + 1)$ factor appears—and why naive greedy fails

At round $t$, let $\mathcal{V}_t \subseteq \mathcal{B}$ be the remaining version space, $\pi_t$ its statewise majority-vote policy, and $q_t(s) \in [0, 1)$ the fraction of policies in $\mathcal{V}_t$ disagreeing with $\pi_t(s)$.

- **Why STAGGER leaves a $\ln \mu$ factor on the table:** Uniform querying treats every mistake as halving $|\mathcal{V}_t|$ ($\Delta_t := \ln|\mathcal{V}_t| - \ln|\mathcal{V}_{t+1}| \ge \ln 2$). Yet if a visited state has **large** minority disagreement $q_t(s) \ge \alpha := \frac{\ln \mu}{\mu}$, querying it directly shrinks $\ln|\mathcal{V}_t|$ by at least $\alpha$ *even if the expert agrees with the majority*. Conversely, if every state before stopping time $\sigma_t := \inf\{h : q_t(s_h) \ge \alpha\}$ has **tiny** disagreement $q_t(s_h) < \alpha$, any caught mistake there eliminates almost the entire version space and increases $\Delta_t$ by at least $\ln(1/\alpha) = \Omega(\ln \mu)$—a $\ln \mu$ bonus over halving!
- **Algorithm 3 (Thresholded stopping-time / uniform hybrid):** Roll out $\pi_t$, observe the trajectory, and compute $\sigma_t$. If $\sigma_t \le H$, flip a biased coin: with probability $p_{\mathrm{coin}}$, query $\sigma_t$; otherwise query uniformly in $\{1, \dots, H\}$. Paired with a new **stopping-time performance-difference lemma** (Lemma 1), this exact balance yields $\mathbb{E}[J(\pi^E) - J(\widehat\pi)] \le \frac{2e-1}{e-1}\frac{\mu H \ln B}{N \ln \mu} \le \frac{4\mu H \ln B}{N \ln(\mu+1)}$.
- **Why naive greedy $\arg\max_h q_t(s_{t,h})$ fails catastrophically:** In a deterministic decoy-chain MDP ($H = 2M$, $\mu = 1$), $M$ rewardless decoy states each have $2$ minority policies while the sole rewarding absorbing state has $1$ minority policy. Greedy querying wastes all $N \le M$ labels on decoys and suffers gap $H/2$, whereas Algorithm 3 ignores sub-threshold disagreements and finds the rewarding state in $O(1)$ rounds.
- **Matching lower bound (Needle cycles):** In Construction I, $K = \lfloor \ln B / \ln \lfloor \mu \rfloor \rfloor$ disjoint deterministic cycles of length $L = \lfloor \mu \rfloor$ each hide one rewarding "needle" state; deviating from the needle costs one full lap of length $L \le \mu$. Because each rollout visits one cycle and yields at most one label, the learner needs $\Omega(KL) = \Omega(\frac{\mu \ln B}{\ln(\mu+1)})$ rollouts to locate the needles, forcing $\mathcal{R} = \Omega(\min(H, \frac{\mu H \ln B}{N \ln(\mu+1)}))$ even against arbitrary adaptive history-dependent learners and time-dependent deployment policies.

---

## Verification and Scope

- **Lean 4 certificate:** [Solution.lean](Solution.lean) (5,388 lines) formally proves all ten target declarations (`checkedStoppingPDL` through `checkedSampleComplexity`) in Lean 4.24.0 + Mathlib with `--trust=0 -DwarningAsError=true`, zero `sorry`/custom axioms, and only `[propext, Classical.choice, Quot.sound]`. An independent read-only replay matched [verification.json](verification.json) byte-for-byte. See [review/scope.md](review/scope.md) for the exact correspondence audit and the minor modeling bridges (canonical `Fin` indexing and finite-support mixtures).
- **Prior work:** An independent literature search through 2026-12-22 ([review/literature.md](review/literature.md)) found no earlier result establishing this minimax rate. Priority remains unestablished pending independent human review.
- **Scope limits:** This theorem characterizes the exact information-theoretic rate for noiseless 1-label-per-rollout interactive imitation with unrestricted computation and reward-free rollouts. Decoupled unlabeled rollouts (simulator access), full-trajectory feedback, noisy expert labels, and computational efficiency constraints define distinct statistical problems.
