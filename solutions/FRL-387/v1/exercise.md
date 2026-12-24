# Worked Example: Mixed-Sign Loops, Alternating Locks, and Second-Moment Filtering

Two compact signed-reward stochastic-path MDPs capture both halves of the sharp characterization of FRL-387:

1. **The three-state mixed-sign oscillation trap ($\mathcal{M}_-$).** Take $\mathcal{S} = \{s_{\mathrm{hi}}, s_{\mathrm{lo}}, s_{\mathrm{mid}}\}$, initial state $s_0 = s_{\mathrm{hi}}$, goal $g$, and rewards
   $$r(s_{\mathrm{hi}}, \cdot) = +1, \qquad r(s_{\mathrm{lo}}, \cdot) = -1, \qquad r(s_{\mathrm{mid}}, \cdot) = 0.$$
   Fix parameters $\varepsilon \in (0, 1/2)$ and $\delta \in (0, 1/4)$. From $s_{\mathrm{hi}}$ and $s_{\mathrm{lo}}$, every action moves to $s_{\mathrm{mid}}$ with probability $1 - \varepsilon$ and to $g$ with probability $\varepsilon$. At $s_{\mathrm{mid}}$, action $a_1$ exits directly to $g$ with probability $1$, whereas action $a_2$ transitions to $s_{\mathrm{hi}}$ with probability $\frac{1}{2} - \delta$ and to $s_{\mathrm{lo}}$ with probability $\frac{1}{2} + \delta$.
2. **The five-state alternating lock chain ($\mathcal{M}_{\mathbf{a}^\star}$).** Take $S = 5$ ($L = \lfloor (5-1)/2 \rfloor = 2$), $A = 2$ actions $\{0, 1\}$, $s_0$, lock states $u_1, u_2$, cancellation states $v_1, v_2$, and known rewards
   $$r(s_0, \cdot) = +1, \qquad r(u_1, \cdot) = r(u_2, \cdot) = -1, \qquad r(v_1, \cdot) = r(v_2, \cdot) = +1.$$
   Set $m = L A + 2 L + 1 = 9$ and $\varepsilon = \frac{1}{4 m} = \frac{1}{36}$. For each secret key $(a_1^\star, a_2^\star) \in \{0, 1\}^2$, transitions are $s_0 \to u_1$, $v_1 \to u_2$, $v_2 \to g$ deterministically; at $u_i$, action $a_i^\star$ advances deterministically to $v_i$, while the wrong action $1 - a_i^\star$ self-loops at $u_i$ with probability $1 - \varepsilon$ and exits to $g$ with probability $\varepsilon$.

## Common Mistake

A tempting approach to FRL-387 is to take standard optimistic value iteration for stochastic shortest paths and simply **clip** the optimistic value estimates to $[-R_\star, R_\star]$. That works for nonpositive rewards because the value magnitude controls the total number of non-zero cost steps. With signed rewards, clipping $|V(s)| \le R_\star$ completely misses high-variance oscillations that cancel in expectation: in $\mathcal{M}_-$, policy $\pi_2$ (choosing $a_2$ at $s_{\mathrm{mid}}$) has value $|V^{\pi_2}(s)| \le 1$ whenever $2\delta \le \varepsilon$, yet its second moment is $\Theta(\varepsilon^{-1}) \gg R_\star^2 = 1$. Any learner relying solely on value clipping keeps playing $a_2$ until it collects $\Theta(\delta^{-2})$ samples to detect the sign of $\delta$, suffering $\Theta(R_{\max}\sqrt{K})$ regret instead of $\widetilde O(R_\star\sqrt{K})$.

A second common pitfall is assuming that supplying $R_\star$ removes the need for an additive burn-in term at $K = 1$. In the alternating lock chain $\mathcal{M}_{\mathbf{a}^\star}$, alternating $+1$ and $-1$ rewards keep $V_\star(s_0) = R_\star = 1$ identically across all $2^L$ keys while planting a local unit-loss self-loop at every lock state $u_i$, forcing $\Omega(S A)$ regret already during episode $1$.

## Questions

1. In $\mathcal{M}_-$, compute $V^{\pi_1}(s)$, $W^{\pi_1}(s) = \mathbb{E}^{\pi_1}[G^2 \mid s_1 = s]$, and $\Sigma^{\pi_1}(s)$ for $\pi_1(s_{\mathrm{mid}}) = a_1$. Verify that $\pi_1$ is optimal from every state, $|V_\star(s_0)| = 1$, and $R_\star = 1$.
2. In $\mathcal{M}_-$, compute $V^{\pi_2}(s_{\mathrm{mid}})$ and $W^{\pi_2}(s_{\mathrm{mid}})$ for $\pi_2(s_{\mathrm{mid}}) = a_2$. Setting $\delta = \sqrt{\varepsilon / K}$ with $\varepsilon \ll 1/K$, determine the order of $R_{\max}$ and explain why a learner that only clips $|V| \le 1$ incurs $\Omega(R_{\max}\sqrt{K})$ regret.
3. Show how SM-OVO's constraints (C1) $V(s)^2 + \Sigma(s) \le R_\star^2 = 1$ and (C3) $\Sigma(s) - \widehat{P}_{s,\pi(s)}^\top \Sigma \ge \frac{1}{2}\operatorname{Var}_{\widehat{P}_{s,\pi(s)}}(V) - O(\text{bonus})$ eliminate $\pi_2$ in $\mathcal{M}_-$ once $\widehat{P}(\cdot \mid s_{\mathrm{mid}}, a_2)$ and $\widehat{P}(\cdot \mid s_{\mathrm{hi/lo}}, \cdot)$ are estimated to constant accuracy—long before $\delta$ is detectable.
4. In the five-state alternating lock chain $\mathcal{M}_{\mathbf{a}^\star}$, verify that $V_\star(s_0) = V_\star(v_1) = V_\star(v_2) = 1$, $V_\star(u_1) = V_\star(u_2) = 0$, and $R_\star = 1$ for all four keys $(a_1^\star, a_2^\star) \in \{0, 1\}^2$. Prove that on every sample path of episode $1$, $\operatorname{Reg}_1 = W_{\mathrm{tot}}$, where $W_{\mathrm{tot}}$ is the number of wrong actions taken at $u_1$ and $u_2$.
5. For any learner running on $\mathcal{M}_{\mathbf{a}^\star}$ for $K = 1$ episode, evaluate the exact Theorem 1B lower bound $\frac{3}{8} L (A - 1)$ at $S = 5, A = 2$, and explain why scaling $S \to \infty$ at fixed $A = 2, K = 1, R_\star = 1$ disproves $\mathbb{E}[\operatorname{Reg}_K] \le \widetilde O(R_\star \sqrt{S A K})$.

## Worked answers

**1.** Under $\pi_1(s_{\mathrm{mid}}) = a_1$:
- Starting from $s_{\mathrm{mid}}$, the trajectory is $s_{\mathrm{mid}} \xrightarrow{0} g$ deterministically, so $G = 0$, $V^{\pi_1}(s_{\mathrm{mid}}) = 0$, $W^{\pi_1}(s_{\mathrm{mid}}) = 0$, and $\Sigma^{\pi_1}(s_{\mathrm{mid}}) = 0$.
- Starting from $s_{\mathrm{hi}}$, the trajectory is either $s_{\mathrm{hi}} \xrightarrow{+1} g$ (w.p. $\varepsilon$) or $s_{\mathrm{hi}} \xrightarrow{+1} s_{\mathrm{mid}} \xrightarrow{0} g$ (w.p. $1 - \varepsilon$). In both cases $G = +1$ deterministically, so $V^{\pi_1}(s_{\mathrm{hi}}) = +1$, $W^{\pi_1}(s_{\mathrm{hi}}) = 1$, and $\Sigma^{\pi_1}(s_{\mathrm{hi}}) = 0$.
- Symmetrically, from $s_{\mathrm{lo}}$, $G = -1$ deterministically, so $V^{\pi_1}(s_{\mathrm{lo}}) = -1$, $W^{\pi_1}(s_{\mathrm{lo}}) = 1$, and $\Sigma^{\pi_1}(s_{\mathrm{lo}}) = 0$.

Checking the Bellman optimality equation at $s_{\mathrm{mid}}$: action $a_1$ yields $0 + 0 = 0$, whereas action $a_2$ yields
$$0 + \left(\frac{1}{2} - \delta\right)(+1) + \left(\frac{1}{2} + \delta\right)(-1) = -2\delta < 0.$$
Since $s_{\mathrm{hi}}$ and $s_{\mathrm{lo}}$ have action-independent transitions and rewards, $V^{\pi_1}$ satisfies the Bellman optimality equation everywhere. Hence $\pi_\star = \pi_1$, $|V_\star(s_0)| = |V_\star(s_{\mathrm{hi}})| = 1$, and $R_\star = \max_s \sqrt{W^{\pi_1}(s)} = 1$.

**2.** Under $\pi_2(s_{\mathrm{mid}}) = a_2$, each cycle from $s_{\mathrm{mid}}$ picks $X \in \{+1, -1\}$ with $\mathbb{E}[X] = -2\delta$ and $\mathbb{E}[X^2] = 1$, then exits to $g$ with probability $\varepsilon$ or returns to $s_{\mathrm{mid}}$ with probability $1 - \varepsilon$. Thus the return from $s_{\mathrm{mid}}$ is $G = \sum_{j=1}^N X_j$ where $N \sim \operatorname{Geom}(\varepsilon)$ ($\mathbb{E}[N] = 1/\varepsilon$, $\operatorname{Var}(N) = (1 - \varepsilon)/\varepsilon^2$) is independent of i.i.d. $X_j$. By Wald's identity and the law of total variance:
$$V^{\pi_2}(s_{\mathrm{mid}}) = \mathbb{E}[N]\mathbb{E}[X] = -\frac{2\delta}{\varepsilon},$$
$$\operatorname{Var}^{\pi_2}(G \mid s_{\mathrm{mid}}) = \mathbb{E}[N]\operatorname{Var}(X) + \operatorname{Var}(N)(\mathbb{E}[X])^2 = \frac{1 - 4\delta^2}{\varepsilon} + \frac{4\delta^2(1 - \varepsilon)}{\varepsilon^2},$$
$$W^{\pi_2}(s_{\mathrm{mid}}) = \operatorname{Var}^{\pi_2}(G \mid s_{\mathrm{mid}}) + V^{\pi_2}(s_{\mathrm{mid}})^2 = \frac{1 - 4\delta^2}{\varepsilon} + \frac{4\delta^2(2 - \varepsilon)}{\varepsilon^2} \ge \frac{1}{\varepsilon}.$$
When $\delta = \sqrt{\varepsilon / K}$ with $\varepsilon \ll 1/K$, we have $2\delta/\varepsilon = 2/\sqrt{K\varepsilon}$ and $R_{\max} \ge \sqrt{W^{\pi_2}(s_{\mathrm{mid}})} = \Theta(\varepsilon^{-1/2})$ (for $\delta = o(\sqrt{\varepsilon})$). Each episode executing $\pi_2$ takes $\Theta(1/\varepsilon)$ visits to $(s_{\mathrm{mid}}, a_2)$ and suffers expected regret $2\delta / \varepsilon$. Distinguishing $\operatorname{Bern}(\frac{1}{2} - \delta)$ from $\operatorname{Bern}(\frac{1}{2} + \delta)$ requires $\Omega(\delta^{-2}) = \Omega(K / \varepsilon)$ pulls of $a_2$, which occupies $\Omega(K)$ episodes and accumulates regret $\Omega(\delta \cdot \delta^{-2}) = \Omega(\delta^{-1}) = \Omega(\sqrt{K / \varepsilon}) = \Omega(R_{\max}\sqrt{K})$. Clipping $|V(s)| \le 1$ does not reject $\pi_2$ because the one-step empirical backup at $s_{\mathrm{mid}}$ is $\widehat{P}(s_{\mathrm{hi}} \mid s_{\mathrm{mid}}, a_2) - \widehat{P}(s_{\mathrm{lo}} \mid s_{\mathrm{mid}}, a_2) = -2\delta \pm O(1/\sqrt{N})$, which stays optimistic (positive) until $N = \Omega(\delta^{-2})$.

**3.** Once $(s_{\mathrm{hi}}, \cdot)$, $(s_{\mathrm{lo}}, \cdot)$, and $(s_{\mathrm{mid}}, a_2)$ have been visited $\widetilde O(S)$ times (a constant multiple of $\iota$), empirical concentrations give:
- $\widehat{P}(s_{\mathrm{mid}} \mid s_{\mathrm{hi}}, \cdot) \ge 1 - 2\varepsilon$ and $\widehat{P}(s_{\mathrm{mid}} \mid s_{\mathrm{lo}}, \cdot) \ge 1 - 2\varepsilon$,
- $\widehat{P}(s_{\mathrm{hi}} \mid s_{\mathrm{mid}}, a_2),\, \widehat{P}(s_{\mathrm{lo}} \mid s_{\mathrm{mid}}, a_2) \in [\frac{1}{4}, \frac{3}{4}]$.

For any feasible triple $(\pi_2, V, \Sigma) \in \mathcal{F}_m$, if $V(s_{\mathrm{mid}}) \approx 0$ then (C2) forces $V(s_{\mathrm{hi}}) \approx +1$ and $V(s_{\mathrm{lo}}) \approx -1$, so $\operatorname{Var}_{\widehat{P}(\cdot \mid s_{\mathrm{mid}}, a_2)}(V) \ge \frac{1}{2}$ (a constant independent of $\delta$ and $\varepsilon$!). Plugging into the lower side of (C3) yields
$$\Sigma(s_{\mathrm{mid}}) - \widehat{P}_{s_{\mathrm{mid}}, a_2}^\top \Sigma \ge \frac{1}{4} - O\!\left(\sqrt{\frac{S_+ \iota}{N}}\right), \qquad \Sigma(s_{\mathrm{hi/lo}}) - (1 - O(\varepsilon))\Sigma(s_{\mathrm{mid}}) \ge -O\!\left(\sqrt{\frac{S_+ \iota}{N}}\right).$$
Averaging the second inequality over $\widehat{P}_{s_{\mathrm{mid}}, a_2}$ and adding to the first produces $O(\varepsilon)\Sigma(s_{\mathrm{mid}}) \ge \frac{1}{8}$ once $N = \widetilde O(S)$, forcing $\Sigma(s_{\mathrm{mid}}) \ge \Omega(\varepsilon^{-1}) \gg 1 = R_\star^2$ and contradicting (C1) $V(s_{\mathrm{mid}})^2 + \Sigma(s_{\mathrm{mid}}) \le 1$. Thus SM-OVO rules out $\pi_2$ after $\widetilde O(S)$ visits regardless of how small $\delta$ is.

**4.** Under $\pi_\star(u_i) = a_i^\star$, every starting state follows a deterministic path to $g$:
- $v_2 \xrightarrow{+1} g$: return $+1$;
- $u_2 \xrightarrow{-1} v_2 \xrightarrow{+1} g$: return $0$;
- $v_1 \xrightarrow{+1} u_2 \xrightarrow{-1} v_2 \xrightarrow{+1} g$: return $+1$;
- $u_1 \xrightarrow{-1} v_1 \xrightarrow{+1} u_2 \xrightarrow{-1} v_2 \xrightarrow{+1} g$: return $0$;
- $s_0 \xrightarrow{+1} u_1 \xrightarrow{-1} v_1 \xrightarrow{+1} u_2 \xrightarrow{-1} v_2 \xrightarrow{+1} g$: return $+1$.

At $u_i$, the wrong action $1 - a_i^\star$ has Bellman backup $-1 + (1 - \varepsilon) V^{\pi_\star}(u_i) + \varepsilon \cdot 0 = -1 < 0 = V^{\pi_\star}(u_i)$, so $\pi_\star$ is optimal from every state, $V_\star(s_0) = 1$, and $R_\star = \max_s |V_\star(s)| = 1$.

Along any episode-$1$ path from $s_0$, the state $s_0$ is visited once ($+1$). Each completed pair $(u_i, v_i)$ contributes $-1 + 1 = 0$, and every wrong step at $u_i$ (whether it self-loops to $u_i$ or accidentally exits to $g$) contributes $-1$ without reaching $v_i$. Hence $G_1 = 1 - W_{\mathrm{tot}}$ in both termination modes ($v_2 \to g$ and accidental exit $u_i \to g$), giving $\operatorname{Reg}_1 = V_\star(s_0) - G_1 = W_{\mathrm{tot}}$ identically on every sample path.

**5.** At $S = 5, A = 2$, we have $L = 2$ and $\frac{3}{8} L (A - 1) = \frac{3}{4}$: every randomized learner suffers worst-case expected episode-$1$ regret at least $0.75$ over the four keys. As $S \to \infty$ with $A = 2, K = 1, R_\star = 1$, Theorem 1B gives
$$\max_{\mathbf{a}^\star \in \{0, 1\}^L} \mathbb{E}_{\mathcal{M}_{\mathbf{a}^\star}}[\operatorname{Reg}_1] \ge \frac{3}{8}\left\lfloor \frac{S - 1}{2} \right\rfloor = \Omega(S),$$
whereas $R_\star \sqrt{S A K} = \sqrt{2 S}$ and $T_{\max}, R_{\max} = O(S^2)$, so any polylogarithmic multiple $C\big(1 + \ln(2 S R_{\max} T_{\max})\big)^p \sqrt{2 S} = O(\sqrt{S}\ln^p S)$ is strictly beaten by $\Omega(S)$ for sufficiently large $S$.
