# Worked Examples: Hybrid Ada-Tsallis + Monotone Log-Barrier FTRL

To make the mechanisms behind Theorem 1 transparent in concrete arithmetic, we trace the double-exponential cap schedule $h_k(K)$, the exact KKT FTRL minimizer and variance-minimizing simplex shift $c^*$ (Lemma 4(3) & Lemma 8), the Ada-Tsallis bootstrap threshold $b_{1000}^2 > 2 U_1$ (Lemma 7), the adversarial constant budget (Theorem 1(1)), and the monotone weight ratchet decay $2^{1 - 1/(4\delta)}$ (Lemma 10 & Theorem 1(3)).

*Human technical review is pending; no priority claim is made.*

### Reference Parameters of Policy $\Pi_K$

Recall $T_0 = 0$, $T_k = 2^{2^k}$ ($k \ge 1$), $h_k(K) = \frac{\sqrt{T_{k-1}}}{4\sqrt{K}\log(T_k + 2)}$ ($k \ge 2$, $h_1(K) = 0$), $m^*(K) = \min\{k \ge 2 : h_k(K) \ge 4\}$, $c_k = \mathbf{1}\{k \ge m^*(K)\}\min(k, h_k(K))$, $b_t = \frac{\sqrt{t}}{\log\log(t+100)}$, $\varepsilon_t = \min(\frac{1}{4}, \frac{1}{t\sqrt{\log(t+10)}})$, and $U_1 = 36$.

## Common Mistakes

1. **Restarting FTRL at epoch boundaries:** A natural temptation when adapting log-barrier weights $\gamma_{k,i}$ across double-exponential epochs $T_k = 2^{2^k}$ is to reset $\hat{L} \leftarrow 0$ at the start of each epoch $k$. However, if an evaluation horizon lands just past an epoch boundary ($T = T_{k-1}^{1.01}$), the learner pays the full $\log T$ penalty inside epoch $k$ on top of the $\log T_{k-1} \approx \frac{1}{2}\log T$ regret already accumulated in epoch $k - 1$, inflating the leading constant above $1/2$! Policy $\Pi_K$ never restarts FTRL and instead enforces monotone non-decreasing $\gamma_{k,i} = \max(\gamma_{k-1,i}, \tilde{\gamma}_{k,i})$, making every epoch jump $(\gamma_{k,i} - \gamma_{k-1,i})\log p_i \le 0$ drop out pathwise (Lemma 2).
2. **Plugging a point estimate $\hat{\Delta}_{k,i}$ (instead of an upper confidence bound $\overline{\Delta}_{k,i}$) into monotone $\gamma_{k,i}$:** Because $\gamma_{k,i}$ is non-decreasing, a single noisy epoch with $\hat{\Delta}_{k,i} \ll \Delta_i$ would permanently ratchet $\gamma_{m,i}$ far above $\frac{1}{4\Delta_i}$ for all future epochs $m \ge k$. Using the *upper* confidence bound $\overline{\Delta}_{k,i}$ ensures $\overline{\Delta}_{k,i} \ge \Delta_i$ on the high-probability event $\mathcal{G}_k$, so $\tilde{\gamma}_{k,i} \le \max(4, \frac{1}{4\Delta_i})$ never overshoots on $\mathcal{G}_k$; meanwhile the linear cap $c_k \le k$ versus $\mathbb{P}(\mathcal{G}_k^c) < 2^{-k}$ makes the rare overshoot tail exponentially tiny in $1/\delta$ (Lemma 10).
3. **Keeping fixed-scale Tsallis $\beta_t \asymp \sqrt{t}$ alongside Log-Barrier:** Adding a fixed-scale $\sqrt{t}$ Tsallis regularizer adds an extra $\Theta(\frac{1}{\Delta}\log T)$ penalty in the stochastic regime, pushing the small-gap constant strictly above $1/2$. Replacing $\sqrt{t}$ with Ada-Tsallis $\beta_t = \max(\sqrt{U_t}, b_t)$ using the sub-critical floor $b_t = \frac{\sqrt{t}}{\log\log(t+100)}$ reduces the stochastic Tsallis penalty to $\eta R_T^{\mathrm{int}} + o(\log T)$ (Lemma 7) while still guaranteeing $O(\sqrt{KT})$ adversarial regret and controlling bad-event stability on $\mathcal{E}_k^c$.
4. **Omitting the variance-minimizing simplex shift $c^*$ in Log-Barrier stability (Lemma 8):** Bounding $\mathrm{Stab}_t$ with the naive shift $c = 0$ leaves the optimal arm $i^*$'s diagonal term $\frac{p_{t,i^*}}{8\gamma_{k,i^*}} \approx \frac{1}{8 c_k}$ uncancelled—which vanishes only at rate $1/k = O(1/\log\log T)$ and would integrate to $\Theta(T/\log\log T)$ regret! The variance-minimizing shift $c^* = \frac{v_{I_t}}{V}\frac{\ell_{t,I_t}-1/2}{\tilde{p}_{t,I_t}}$ cancels $i^*$ down to $\frac{p_{t,i^*}}{\gamma_{k,i^*}}(1 - \frac{v_{i^*}}{V}) \le \sum_{i \ne i^*} \frac{p_{t,i}}{2\sqrt{\gamma_{k,i}\gamma_{k,i^*}}}$ (Lemma 4(3)), which is proportional to $\sum_{i \ne i^*} p_{t,i}$ and vanishes relative to $\sum_{i \ne i^*} \frac{p_{t,i}}{\gamma_{k,i}}$ as $\gamma_{k,i^*} = c_k \to \infty$.
5. **Omitting the vanishing exploration floor $\varepsilon_t$ on degenerate stochastic instances:** Without an explicit exploration floor, a stochastic instance with $\mu_{i^*} = 0$ and $\mu_i = 1$ (or an early unlucky sequence of draws) could starve a suboptimal arm of pulls, preventing its empirical confidence radius $r_{k,i}$ from shrinking fast enough to bound $\overline{\Delta}_{k,i}$. Mixing $\varepsilon_t = \min(\frac{1}{4}, \frac{1}{t\sqrt{\log(t+10)}})$ adds only $O(\sqrt{\log T})$ regret while guaranteeing $N_i(T_{k-1}) = \Omega(2^{k/2}/K)$ with stretched-exponential probability (Lemma 9(1)).

## Questions

1. **Activation epoch $m^*(K)$ for $K = 2$ (Lemma 1(1)):** Compute $T_{k-1}$, $T_k$, $\sqrt{T_{k-1}}$, $\log(T_k + 2)$, and $h_k(2)$ for $k = 2, 3, 4, 5, 6$. Verify that $m^*(2) = 6$ and $T_{m^*(2)-1} = 2^{32} > 256 \cdot 2 = 512$.
2. **Concrete 2-arm FTRL KKT minimizer and variance-minimizing shift (Lemma 1(5) & Lemma 4(3)):** Take $K = 2$, $\hat{L} = (0, 2)$, $\beta = 6$, and $\gamma = (10, 5)$ (with $i^* = 1$).
   (a) Verify that $\lambda \approx -22.68993682$ solves $\sum_{i=1}^2 p_i(\lambda) = 1$, and compute $p = (p_1, p_2)$.
   (b) Compute $v_i = p_i^2/\gamma_i$, $V = v_1 + v_2$, the shifted quadratic stability factor $\sum_{i=1}^2 \frac{p_i}{\gamma_i}(1 - \frac{v_i}{V})$, the Lemma 4(3) upper bound $\frac{p_2}{\gamma_2}(1 + \frac{1}{2}\sqrt{\gamma_2/\gamma_1})$, and compare against the unshifted sum $\sum_{i=1}^2 \frac{p_i}{\gamma_i}$.
3. **Ada-Tsallis floor $b_t$ and bootstrap threshold (Lemma 1(4) & Lemma 7):** Evaluate $b_1$ and $b_{1000}^2$, verify $b_1 < 1 < 6 = \sqrt{U_1}$ and $b_{1000}^2 > 72 = 2 U_1$, and explain why $U_\tau > 2 U_1$ is needed to turn $U_\tau \le U_1 + \sqrt{(\tau-1) S_T}$ into $U_\tau < 4(\log\log(T+100))^2 S_T$.
4. **Adversarial constant budget (Theorem 1(1)):** Verify the numerical upper bounds on the four terms in the adversarial regret proof: exploration + discretization ($\le 4\sqrt{KT}$), log-barrier penalty ($\le 1.5\sqrt{KT}$), Ada-Tsallis penalty ($12 + 2 + \frac{2}{\log\log 101} < 16$), and Ada-Tsallis stability ($14\sqrt{37/36} < 15$). Check the total against the certified universal constant $C = 50$.
5. **Lemma 6 lower-bound threshold ($N \ge 256$):** Compute $\frac{\sqrt{\log 10}}{\sqrt{\log 256}}$ and $1 - \frac{1}{2\sqrt{2}}$, and verify directly that $\sqrt{2}(\sqrt{\log 257} - \sqrt{\log 10}) > \frac{1}{2}\sqrt{\log 256}$.
6. **Quantitative small-gap prefactor and monotone weight ratchet (Lemma 10 & Theorem 1(3)):** Evaluate $2^{1 - 1/(4\delta)}$ and the quantitative small-gap prefactor $\frac{1/4 + 2^{1 - 1/(4\delta)}}{1/2 - 2\delta}$ at $\delta \in \{0.05, 0.025, 0.01, 0.005\}$. Observe how rapidly the ratchet term vanishes relative to the $O(\delta)$ Taylor term.

## Worked answers
**1.** For $K = 2$, $4\sqrt{K} = 4\sqrt{2} \approx 5.656854$:
- $k = 2$: $T_1 = 2^2 = 4$, $T_2 = 2^4 = 16$, $\sqrt{T_1} = 2$, $\log(18) \approx 2.890372 \implies h_2(2) \approx 0.122321$.
- $k = 3$: $T_2 = 2^4$, $T_3 = 2^8 = 256$, $\sqrt{T_2} = 4$, $\log(258) \approx 5.552960 \implies h_3(2) \approx 0.127339$.
- $k = 4$: $T_3 = 2^8$, $T_4 = 2^{16}$, $\sqrt{T_3} = 16$, $\log(2^{16}+2) \approx 11.090385 \implies h_4(2) \approx 0.255034$.
- $k = 5$: $T_4 = 2^{16}$, $T_5 = 2^{32}$, $\sqrt{T_4} = 256$, $\log(2^{32}+2) \approx 22.180710 \implies h_5(2) \approx 2.040279 < 4$.
- $k = 6$: $T_5 = 2^{32}$, $T_6 = 2^{64}$, $\sqrt{T_5} = 65536$, $\log(2^{64}+2) \approx 44.361420 \implies h_6(2) \approx 261.155698 \ge 4$.
Hence $m^*(2) = 6$, and $T_{m^*(2)-1} = T_5 = 2^{32} = 4{,}294{,}967{,}296 \gg 512 = 256 K$.

**2.** With $L = (0, 2)$, $\beta = 6$, $\gamma = (10, 5)$:
- **(a)** At $\lambda \approx -22.68993682$, $A_1 = 22.68993682$ and $A_2 = 24.68993682$. Computing $\sqrt{p_i} = \frac{6 + \sqrt{36 + 4\gamma_i A_i}}{2 A_i}$ yields
  $$p_1 \approx 0.65468474, \qquad p_2 \approx 0.34531526, \qquad p_1 + p_2 = 1.00000000,$$
  with KKT residuals $\frac{\beta}{\sqrt{p_i}} + \frac{\gamma_i}{p_i} - A_i = 0$ to machine precision.
- **(b)** $v_1 = p_1^2/10 \approx 0.04286121$, $v_2 = p_2^2/5 \approx 0.02384853$, and $V = v_1 + v_2 \approx 0.06670974$. Thus:
  - Shifted stability sum: $\sum_{i=1}^2 \frac{p_i}{\gamma_i}(1 - \frac{v_i}{V}) \approx 0.06777800$.
  - Lemma 4(3) upper bound: $\frac{p_2}{\gamma_2}(1 + \frac{1}{2}\sqrt{5/10}) \approx 0.06906305 \times 1.35355339 \approx 0.09348053 \ge 0.06777800$.
  - Unshifted naive sum: $\sum_{i=1}^2 \frac{p_i}{\gamma_i} \approx 0.06546847 + 0.06906305 = 0.13453153$ (nearly double the shifted sum, and dominated by arm $1$'s $p_1/\gamma_1$ term when $p_1 \to 1$).

**3.** Evaluating $b_t = \frac{\sqrt{t}}{\log\log(t+100)}$:
- At $t = 1$: $\log(101) \approx 4.615121$, $\log\log(101) \approx 1.529338$, so $b_1 \approx 0.653878 < 1 < 6 = \sqrt{U_1}$.
- At $t = 1000$: $\log(1100) \approx 7.003065$, $\log\log(1100) \approx 1.946348 < 3$, so $b_{1000} \approx 16.247237$ and $b_{1000}^2 \approx 263.972706 > 72 = 2 U_1$.
- For $\tau \ge 1000$, $U_\tau > b_\tau^2 \ge b_{1000}^2 > 2 U_1$ lets us absorb the initial offset $U_1 < \frac{1}{2} U_\tau$ into the left-hand side of $U_\tau \le U_1 + \sqrt{(\tau-1) S_T}$, leaving the pure multiplicative inequality $\frac{1}{2} U_\tau < \sqrt{(\tau-1) S_T}$, i.e., $U_\tau < 2\sqrt{(\tau-1) S_T}$. Combining this with $\frac{\tau-1}{(\log\log(T+100))^2} < U_\tau$ eliminates $\tau - 1$ completely and yields $U_\tau < 4(\log\log(T+100))^2 S_T$.

**4.** Evaluating the four adversarial terms (each multiplying $\sqrt{KT}$):
- Exploration + discretization: $\le 4$.
- Log-barrier penalty: $\le 1.5$.
- Ada-Tsallis penalty: $12 + 2 + \frac{2}{\log\log 101} \approx 12 + 2 + 1.307755 = 15.307755 < 16$.
- Ada-Tsallis stability: $14\sqrt{37/36} \approx 14.193113 < 15$.
Summing gives $4 + 1.5 + 15.307755 + 14.193113 = 35.000868 < 36.5 < 50$, leaving generous slack below $C = 50$.

**5.** Exact numerical values at $N = 256$:
- $\frac{\sqrt{\log 10}}{\sqrt{\log 256}} \approx 0.644392 < 0.645 < 1 - \frac{1}{2\sqrt{2}} \approx 0.646447$.
- $\sqrt{2}(\sqrt{\log 257} - \sqrt{\log 10}) \approx 1.185423 > 1.177410 \approx \frac{1}{2}\sqrt{\log 256}$.

**6.** Evaluating the ratchet term $2^{1 - 1/(4\delta)}$ and prefactor $\frac{1/4 + 2^{1 - 1/(4\delta)}}{1/2 - 2\delta}$:
- $\delta = 0.05$ ($1/(4\delta) = 5$): $2^{-4} = 0.0625$, prefactor $= \frac{0.3125}{0.40} = 0.78125000$.
- $\delta = 0.025$ ($1/(4\delta) = 10$): $2^{-9} \approx 1.9531 \times 10^{-3}$, prefactor $\approx 0.55989583$.
- $\delta = 0.01$ ($1/(4\delta) = 25$): $2^{-24} \approx 5.9605 \times 10^{-8}$, prefactor $\approx 0.52083346$.
- $\delta = 0.005$ ($1/(4\delta) = 50$): $2^{-49} \approx 1.7764 \times 10^{-15}$, prefactor $\approx 0.51020408$.
As $\delta \to 0^+$, the weight-ratchet overhead vanishes super-polynomially ($2^{-1/(4\delta)}$), while the $O(\delta)$ stability Taylor remainder shrinks linearly to leave the exact Lai–Robbins limit $\frac{1/4}{1/2} = 0.5$.
