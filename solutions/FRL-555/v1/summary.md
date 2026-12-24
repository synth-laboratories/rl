# Can one dataset serve all reward weights at quadratic horizon cost?

**Yes.** A single deterministic preference-free exploration-and-planning algorithm (`PF-UCB-B`) collects at most
$$K \le \left(\frac{6 \times 10^8 \min\{d, S\} H^2 S A}{\varepsilon^2} + \frac{2 \times 10^8 H^2 S^2 A}{\varepsilon}\right) \ln^2\!\left(\frac{10^4 S A H d}{\varepsilon \delta}\right)$$
complete episodes (with $K = 1$ when $H = 1$) in any unknown stationary episodic MDP with $S$ states, $A$ actions, horizon $H$, fixed initial state $x_1$, and known stage-dependent rewards $r_h(s, a) \in [0, 1]^d$, and constructs—with no further environment interaction—a rule returning a deterministic stage-dependent policy $\pi(w)$ satisfying
$$\forall w \in \Delta_d, \qquad V_1^*(x_1; w) - V_1^{\pi(w)}(x_1; w) \le \varepsilon$$
simultaneously for every preference vector $w$ in the unit $\ell_1$ simplex $\Delta_d$, with probability at least $1 - \delta$. This holds for every admitted MDP, every reward table, and all $\varepsilon, \delta \in (0, 1)$, hiding strictly a quadratic logarithm in $S, A, d, H, 1/\varepsilon,$ and $1/\delta$.

## How `PF-UCB-B` removes a factor of $H$ without losing $\min\{d, S\}$

Wu, Braverman, and Yang (NeurIPS 2021) proved that their preference-free algorithm `PF-UCB` achieves $\widetilde{O}\!\left(\frac{\min\{d, S\} H^3 S A}{\varepsilon^2} + \frac{H^2 S^2 A}{\varepsilon}\right)$ episodes, and left open removing one factor of $H$ from the leading term (Section 4.2, Remark 3). Their extra factor of $H$ came from using preference-independent Hoeffding bonuses ($\propto H / \sqrt{N}$), which ignore the Law of Total Variance. Simply plugging empirical Bernstein bonuses into `PF-UCB`, however, runs into three coupled obstacles: union-bounding over data-dependent policies $\pi^k(w)$ breaks the $\min\{d, S\}$ rate, naive entrywise concentration inflates the lower-order $H^2 S^2 A / \varepsilon$ term by a factor of $d$, and standard Azuma–Hoeffding trajectory concentration injects an unacceptable $\sqrt{H^3 K}$ error.

`PF-UCB-B` resolves all three obstacles simultaneously via five coordinated mechanisms:

1. **Unified $\min\{d, S\}$ Bernstein value net:** Concentrate $(\widehat{P}^k - P)(s, a) \cdot V_{h+1}^*(\cdot; w)$ simultaneously across all $w \in \Delta_d$ using a single deterministic value-vector cover $\mathcal{V} \subset [0, H]^S$ of log-size $\iota_1 = \widetilde{O}(\min\{d, S\})$: the optimal-value images of a simplex grid when $d \le S$, and an $\ell_\infty$ hypercube grid on $[0, H]^S$ when $d > S$.
2. **Policy-free $V^*$-centered uncertainty domination:** Decompose the policy transition error as
   $$(\widehat{P}^k - P) \cdot V_{h+1}^{\pi^k(w)} = (\widehat{P}^k - P) \cdot V_{h+1}^* - (\widehat{P}^k - P) \cdot \left(V_{h+1}^* - V_{h+1}^{\pi^k(w)}\right).$$
   The first term is controlled by the $\min\{d, S\}$-net; the second term is nonnegative and dominated by the observable uncertainty $U_{h+1}^k$, so entrywise Bernstein concentration on $\widehat{P}^k - P$ with log-width $\iota_0 = O(\ln(S^2 A K H / \delta))$—completely **independent of $d$**—controls it while keeping the lower-order term at $\widetilde{O}(H^2 S^2 A / \varepsilon)$.
3. **Empirical-to-true variance transfer without losing $d$:** Entrywise multiplicative bounds $P \le 2\widehat{P}^k + 4\iota_0 / N^k$ and $\widehat{P}^k \le 2P + 2\iota_0 / N^k$ convert $\operatorname{Var}_P(V_{h+1}^*)$ to $\operatorname{Var}_{\widehat{P}^k}(\overline{V}_{h+1}^k)$ and back with additive error $O(H^2 S \iota_0 / N^k)$, avoiding any $d$ multiplier on $S^2$.
4. **Stationary count-splitting and Law of Total Variance:** Pooling counts across stages $h \in [H - 1]$ and splitting visits at $N^k(s, a) < H$ versus $N^k(s, a) \ge H$ bounds the small-count contribution by $2 H^2 S A$ and guarantees $N^{k+1} \le 2 N^k$ on large counts, giving harmonic sum $L_{\mathrm{har}} = 2 S A (1 + \ln(K H))$ with no $H$ factor. Pairing this with the Law of Total Variance ($\mathbb{E}_{\pi^k}[\sum_{h=1}^{H-1} \operatorname{Var}_P(V_{h+1}^{\pi^k})] \le H^2 / 4$) yields the quadratic-horizon leading rate $\sqrt{\min\{d, S\} H^2 S A K}$.
5. **Nonnegative exponential supermartingales:** Forward and reverse multiplicative supermartingale bounds for bounded nonnegative sequences replace Azuma–Hoeffding, introducing only additive $O(H^2 \ln(1/\delta))$ and $O(H^3 \ln(1/\delta))$ terms and closing the self-bounding variance recursion with no $H^3$ term anywhere.

## Comparison with Prior Exploration Bounds

| Algorithm / Reference | Transition model | Reward class | Leading term ($1/\varepsilon^2$) | Lower-order term ($1/\varepsilon$) | Matches FRL-555? |
| --- | --- | --- | --- | --- | --- |
| `PF-UCB` (Wu–Braverman–Yang 2021) | Stationary episodic | All $w \in \Delta_d$ | $\widetilde{O}(\min\{d, S\} H^3 S A / \varepsilon^2)$ | $\widetilde{O}(H^2 S^2 A / \varepsilon)$ | Extra factor of $H$ |
| `SSTP` (Zhang–Du–Ji 2021, rescaled) | Stationary episodic | Arbitrary rewards | $\widetilde{O}(S^2 A H^2 / \varepsilon^2)$ | Absorbed | Only when $d \ge S$ |
| Multi-reward RL (Chen–Zhang 2026) | Non-stationary episodic | Finite list of $M$ rewards | $\widetilde{O}(S A H^3 \log M / \varepsilon^2)$ | None | Non-stationary $H^3$ |
| Generative MORL (Wang 2026) | Discounted simulator | Convex hull of $m$ rewards | $\widetilde{\Theta}(S A H^3 \min\{S, \log(em)\} / \varepsilon^2)$ | — | Simulator model |
| **`PF-UCB-B` (this proof)** | **Stationary episodic** | **All $w \in \Delta_d$** | **$\widetilde{O}(\min\{d, S\} H^2 S A / \varepsilon^2)$** | **$\widetilde{O}(H^2 S^2 A / \varepsilon)$** | **Yes (exact)** |

The complete proof—including the finite-space martingale probability theory, Ville's inequality, self-normalized Bernstein concentration, Law of Total Variance, $\min\{d, S\}$ value nets, backward dynamic programming domination, stationary count-splitting, self-bounding variance recursion, logarithmic inversion, and the $H = 1$ case—is formalized and independently replayed in [`Solution.lean`](Solution.lean) using only standard Lean axioms.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
