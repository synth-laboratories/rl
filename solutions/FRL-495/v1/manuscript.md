# Optimal Single-State Expert Label Complexity in Interactive Imitation Learning

For every integer budget $N \ge 1$, horizon $H \ge 1$, finite stationary policy class size $B \ge 2$, and real one-sided recoverability bound $\mu \in [1, H]$, the minimax expected imitation gap under the [one-label-per-rollout interactive protocol of FRL-495 v1](../../../../questions/FRL-495/v1/) is
$$
\mathcal{R}(N, H, B, \mu) \;=\; \Theta\!\left(\min\!\left(H,\ \frac{H B}{N},\ \frac{\mu H \ln B}{N \ln(\mu + 1)}\right)\right),
$$
with explicit universal constants
$$
\frac{1}{427}\,\Psi(N, H, B, \mu) \;\le\; \mathcal{R}(N, H, B, \mu) \;\le\; 4\,\Psi(N, H, B, \mu),
$$
where $\Psi(N, H, B, \mu) := \min\!\bigl(H,\ \frac{H B}{N},\ \frac{\mu H \ln B}{N \ln(\mu + 1)}\bigr)$. Equivalently, for every target suboptimality $\varepsilon \in (0, H/427]$, the minimax-optimal number of single-state expert labels (and rollouts) is
$$
N^*(\varepsilon, H, B, \mu) \;=\; \Theta\!\left(\frac{H}{\varepsilon} \cdot \min\!\left(B,\ \frac{\mu \ln B}{\ln(\mu + 1)}\right)\right).
$$

This settles the exact statistical rate jointly across all four parameters—including all saturation regimes and without hidden logarithmic factors. The problem specializes the general state-wise information-theoretic lower-bound direction posed by Yichen Li and Chicheng Zhang (*Interactive and Hybrid Imitation Learning: Provably Beating Behavior Cloning*, NeurIPS 2025, arXiv:2412.07057v3, Appendix A, p. 16), with the exact one-rollout-per-label minimax functional and recoverability sign convention fixed by FrontierRL. Compared with Li and Zhang's **STAGGER** benchmark $O(\min(H, \mu H \log B / N))$ (which queries a uniformly random time step per rollout), adaptive post-rollout selection of the single queried time index strictly improves the minimax rate in two distinct regimes:
1. **Small policy classes ($B \le \mu$):** First-disagreement version-space elimination (Algorithm 1) achieves $\Theta(\min(H, HB/N))$, eliminating $\mu$ completely (improving over STAGGER by a factor up to $\mu = H$ when $B = 2$).
2. **Large classes with large recoverability ($B > \mu \ge e$):** A new thresholded stopping-time / uniform hybrid query rule (Algorithm 3) achieves $\Theta\!\bigl(\min(H, \frac{\mu H \ln B}{N \ln(\mu + 1)})\bigr)$, strictly beating STAGGER by a factor of $\ln(\mu + 1)$ (up to $\ln H$).

All ten core results—Lemma 1, Propositions 1–5, the combined $4\Psi$ upper bound, the universal $\frac{1}{427}\Psi$ lower bound, Theorem 1, and the endpoint-tight sample-complexity corollary—are formally verified in [Lean 4](Solution.lean) (see [review/scope.md](review/scope.md)). Our [literature review](review/literature.md) documents the nearest prior bounds and confirms that no matching public resolution was located as of December 22, 2026.

---

## 1. Problem Formulation and Conventions

Let $N, H \ge 1$ and $B \ge 2$ be integers, and let $\mu \in [1, H]$ be real. An **admissible instance** $(M, \mathcal{B}, \pi^E)$ consists of:
1. A finite $H$-step stationary MDP $M = (S, A, P_0, P, r)$, with nonempty finite state and action spaces $S, A$, unknown fixed initial distribution $P_0 \in \Delta(S)$, unknown stationary transition kernel $P: S \times A \to \Delta(S)$, and unknown deterministic stationary reward function $r: S \times A \to [0, 1]$.
2. A supplied policy class $\mathcal{B} \subseteq A^S$ of **exact cardinality** $|\mathcal{B}| = B$ consisting of pairwise distinct stationary deterministic policies (so $B \ge 2$ forces $|S| \ge 1$ and $|A| \ge 2$).
3. An expert policy $\pi^E \in \mathcal{B}$ satisfying **one-sided reward recoverability**: for every $s \in S$, $a \in A$, and $h \in \{1, \dots, H\}$,
$$
V_h^E(s) - Q_h^E(s, a) \le \mu,
$$
where $V_{H+1}^E \equiv 0$, $Q_h^E(s, a) := r(s, a) + \sum_{s' \in S} P(s' \mid s, a) V_{h+1}^E(s')$, and $V_h^E(s) := Q_h^E(s, \pi^E(s))$. Crucially, $\pi^E$ is **not** assumed optimal ($V_h^E(s) - Q_h^E(s, a)$ may be negative).

For any randomized time-dependent Markov policy $\pi$ or episode-start mixture of Markov policies, its expected undiscounted $H$-step return is $J(\pi) := \mathbb{E}_\pi\!\left[\sum_{h=1}^H r(s_h, a_h)\right]$, with $J(\pi^E) = \sum_{s \in S} P_0(s) V_1^E(s)$ and $0 \le J(\pi) \le H$.

**One-label-per-rollout protocol.** The learner knows $(N, H, B, \mu, S, A, \mathcal{B})$ and has no knowledge of $(P_0, P, r, \pi^E)$. In each round $t = 1, \dots, N$:
1. Using all past observations and internal randomness, the learner selects any randomized behavior policy $\pi_t$, which may depend on the current within-episode state-action history.
2. One fresh $H$-step rollout $\mathbf{z}_t = (s_{t,1}, a_{t,1}, \dots, s_{t,H}, a_{t,H})$ is executed under $\pi_t$, conditionally independent of past training history given $\pi_t$. No rewards are observed.
3. After observing $\mathbf{z}_t$, the learner selects a single visited time index $h_t \in \{1, \dots, H\}$ (possibly randomized) and receives the noiseless expert action $y_t = \pi^E(s_{t, h_t})$.

After round $N$, the learner outputs a deployment policy $\widehat\pi_{\mathrm{Alg}}$ that is a randomized time-dependent Markov policy or an episode-start mixture of Markov policies. Computation is unrestricted. The minimax risk is
$$
\mathcal{R}(N, H, B, \mu) := \inf_{\mathrm{Alg}} \sup_{(M, \mathcal{B}, \pi^E)} \mathbb{E}\!\left[J(\pi^E) - J(\widehat\pi_{\mathrm{Alg}})\right].
$$

---

## 2. Stopping-Time Performance-Difference Decomposition

The key analytical bridge between adaptive post-rollout querying and reward recoverability is a stopping-time refinement of the performance-difference lemma that requires **only** one-sided recoverability $V_h^E - Q_h^E \le \mu$.

### Lemma 1 (Stopping-Time Performance-Difference Bound)

*Let $\pi: S \to A$ be any deterministic stationary policy, let $(s_1, a_1, \dots, s_H, a_H)$ be a rollout of $\pi$ in $M$ (so $a_h = \pi(s_h)$), and let $\mathcal{G}_h := \sigma(s_1, \dots, s_h)$ for $h \in \{1, \dots, H\}$. For any stopping time $\sigma \in \{1, \dots, H + 1\}$ with respect to $(\mathcal{G}_h)_{h=1}^H$ (i.e., $\{h < \sigma\} \in \mathcal{G}_h$ for all $h \in [H]$),*
$$
J(\pi^E) - J(\pi) \;\le\; \mu\,\mathbb{E}_\pi\!\left[\sum_{h=1}^H \mathbf{1}\{h < \sigma\}\,\mathbf{1}\{\pi(s_h) \ne \pi^E(s_h)\}\right] + H\,\Pr_\pi(\sigma \le H).
$$
*In particular, setting $\sigma := \min(\{h \in [H] : \pi(s_h) \ne \pi^E(s_h)\} \cup \{H + 1\})$ yields the first-disagreement bound*
$$
J(\pi^E) - J(\pi) \;\le\; H\,\Pr_\pi\!\left(\exists h \in [H] : \pi(s_h) \ne \pi^E(s_h)\right),
$$
*and setting $\sigma := H + 1$ recovers the standard performance-difference bound*
$$
J(\pi^E) - J(\pi) \;\le\; \mu\,\mathbb{E}_\pi\!\left[\sum_{h=1}^H \mathbf{1}\{\pi(s_h) \ne \pi^E(s_h)\}\right].
$$

*Proof.* Define the potential sequence $W_h := \sum_{j=1}^{h-1} r(s_j, a_j) + V_h^E(s_h)$ for $h = 1, \dots, H + 1$, with $V_{H+1}^E \equiv 0$. Then $\mathbb{E}_\pi[W_1] = J(\pi^E)$ and $\mathbb{E}_\pi[W_{H+1}] = J(\pi)$. Split
$$
W_1 - W_{H+1} = (W_1 - W_\sigma) + (W_\sigma - W_{H+1}) = \sum_{h=1}^H \mathbf{1}\{h < \sigma\}(W_h - W_{h+1}) + (W_\sigma - W_{H+1}).
$$
For each $h \in [H]$, because $\{h < \sigma\} \in \mathcal{G}_h$ and $a_h = \pi(s_h)$ is $\mathcal{G}_h$-measurable,
$$
\mathbb{E}_\pi\!\left[\mathbf{1}\{h < \sigma\}(W_h - W_{h+1}) \mid \mathcal{G}_h\right]
= \mathbf{1}\{h < \sigma\}\!\left(V_h^E(s_h) - r(s_h, a_h) - \mathbb{E}[V_{h+1}^E(s_{h+1}) \mid s_h, a_h]\right)
= \mathbf{1}\{h < \sigma\}\!\left(V_h^E(s_h) - Q_h^E(s_h, \pi(s_h))\right).
$$
When $\pi(s_h) = \pi^E(s_h)$, the right-hand difference vanishes identically; when $\pi(s_h) \ne \pi^E(s_h)$, one-sided recoverability gives $V_h^E(s_h) - Q_h^E(s_h, \pi(s_h)) \le \mu$ (valid even if $V_h^E < Q_h^E$). Taking expectations yields the first term. For the tail term, $W_\sigma - W_{H+1} = 0$ on $\{\sigma = H + 1\}$, while on $\{\sigma \le H\}$, since $r \in [0, 1]$,
$$
W_\sigma - W_{H+1} = V_\sigma^E(s_\sigma) - \sum_{j=\sigma}^H r(s_j, a_j) \le (H - \sigma + 1) - 0 \le H.
$$
Taking expectations yields $\mathbb{E}_\pi[W_\sigma - W_{H+1}] \le H\,\Pr_\pi(\sigma \le H)$. Summing the two bounds proves the main inequality; the two corollaries follow immediately from the stated stopping times. $\square$

---

## 3. Upper Bounds: Three Version-Space Algorithms

Fix any admissible $(M, \mathcal{B}, \pi^E)$. Each of the three algorithms maintains the exact version space
$$
\mathcal{V}_1 := \mathcal{B}, \qquad \mathcal{V}_{t+1} := \{\pi \in \mathcal{V}_t : \pi(s_{t, h_t}) = y_t\} \qquad (t = 1, \dots, N).
$$
Because $\pi^E \in \mathcal{B}$ and expert labels are noiseless, $\pi^E \in \mathcal{V}_t$ and $1 \le |\mathcal{V}_{t+1}| \le |\mathcal{V}_t| \le B$ deterministically for all $t$. Each algorithm plays a deterministic stationary Markov policy $\pi_t$ determined by the pre-round transcript $\mathcal{F}_{t-1}$, executes one fresh rollout $\mathbf{z}_t$, queries a single visited index $h_t$, and returns the episode-start uniform mixture $\widehat\pi = \frac{1}{N}\sum_{t=1}^N \pi_t$. By linearity of return,
$$
\mathbb{E}\!\left[J(\pi^E) - J(\widehat\pi)\right] = \frac{1}{N}\sum_{t=1}^N \mathbb{E}\!\left[J(\pi^E) - J(\pi_t)\right],
$$
and $J(\pi^E) - J(\widehat\pi) \le H$ holds trivially since $r \in [0, 1]$.

### 3.1 Algorithm 1 (First-Disagreement Version-Space Elimination)

Fix a total order on $\mathcal{B}$. At round $t$: pick the first policy $\pi_t \in \mathcal{V}_t$, roll out $\pi_t$, and define the disagreement region $\mathrm{DIS}(\mathcal{V}_t) := \{s \in S : \exists \pi, \pi' \in \mathcal{V}_t,\ \pi(s) \ne \pi'(s)\}$. If $\{h \in [H] : s_{t, h} \in \mathrm{DIS}(\mathcal{V}_t)\}$ is nonempty, query its smallest element $h_t$; otherwise query $h_t := 1$.

**Proposition 1.** *Algorithm 1 satisfies*
$$
\mathbb{E}\!\left[J(\pi^E) - J(\widehat\pi_{\mathrm{Alg1}})\right] \;\le\; \min\!\left(H,\ \frac{H(B - 1)}{N}\right).
$$

*Proof.* Let $E_t := \mathbf{1}\{\exists h \in [H] : s_{t,h} \in \mathrm{DIS}(\mathcal{V}_t)\}$. Whenever $E_t = 1$, two policies in $\mathcal{V}_t$ disagree at $s_{t, h_t}$, so at least one is eliminated by $y_t = \pi^E(s_{t, h_t})$ and $|\mathcal{V}_{t+1}| \le |\mathcal{V}_t| - 1$. Since $|\mathcal{V}_1| = B$ and $|\mathcal{V}_{N+1}| \ge 1$, $\sum_{t=1}^N E_t \le B - 1$ deterministically. Conditioned on $\mathcal{F}_{t-1}$, both $\pi_t$ and $\pi^E$ lie in $\mathcal{V}_t$, so $\{s : \pi_t(s) \ne \pi^E(s)\} \subseteq \mathrm{DIS}(\mathcal{V}_t)$. The first corollary of Lemma 1 gives
$$
J(\pi^E) - J(\pi_t) \le H\,\Pr_{\pi_t}(\exists h \in [H] : \pi_t(s_h) \ne \pi^E(s_h)) \le H\,\mathbb{E}[E_t \mid \mathcal{F}_{t-1}].
$$
Taking expectations and averaging over $t = 1, \dots, N$ gives $\mathbb{E}[J(\pi^E) - J(\widehat\pi_{\mathrm{Alg1}})] \le \frac{H}{N}\mathbb{E}[\sum_{t=1}^N E_t] \le \frac{H(B - 1)}{N}$. $\square$

### 3.2 Majority-Vote Shrinkage Properties (P1)–(P3)

Fix a total order on $A$. For Algorithms 2 and 3, at round $t$ define vote counts $c_t(s, a) := |\{\pi \in \mathcal{V}_t : \pi(s) = a\}|$, the majority-vote policy $\pi_t(s) := \arg\max_{a \in A} c_t(s, a)$ (ties broken deterministically), the minority disagreement fraction
$$
q_t(s) := 1 - \frac{c_t(s, \pi_t(s))}{|\mathcal{V}_t|} \in [0, 1),
$$
and the log-volume drop $\Delta_t := \ln|\mathcal{V}_t| - \ln|\mathcal{V}_{t+1}| \ge 0$, which telescopes deterministically to $\sum_{t=1}^N \Delta_t = \ln|\mathcal{V}_1| - \ln|\mathcal{V}_{N+1}| \le \ln B$. For any queried state $s = s_{t, h_t}$:
- **(P1) Unconditional shrinkage:** $c_t(s, \pi^E(s)) \le c_t(s, \pi_t(s)) = (1 - q_t(s))|\mathcal{V}_t|$, so $|\mathcal{V}_{t+1}| \le (1 - q_t(s))|\mathcal{V}_t|$ and thus $\Delta_t \ge \ln(1 / (1 - q_t(s))) \ge q_t(s)$ (using $\ln u \le u - 1$).
- **(P2) Disagreement-weighted mistake shrinkage:** If $\pi^E(s) \ne \pi_t(s)$, then $1 \le |\mathcal{V}_{t+1}| = c_t(s, \pi^E(s)) \le |\mathcal{V}_t| - c_t(s, \pi_t(s)) = q_t(s)|\mathcal{V}_t|$, hence $q_t(s) > 0$ and $\Delta_t \ge \ln(1 / q_t(s))$.
- **(P3) Halving on mistake:** If $\pi^E(s) \ne \pi_t(s)$, then $c_t(s, \pi^E(s)) \le c_t(s, \pi_t(s))$ and $c_t(s, \pi^E(s)) + c_t(s, \pi_t(s)) \le |\mathcal{V}_t|$, hence $2|\mathcal{V}_{t+1}| \le |\mathcal{V}_t|$.

### 3.3 Algorithm 2 (Majority Vote + Uniform Time Query)

At round $t$: roll out the majority-vote policy $\pi_t$ and sample $h_t \sim \mathrm{Unif}(\{1, \dots, H\})$ independently of $\mathcal{F}_{t-1}$ and $\mathbf{z}_t$.

**Proposition 2.** *Algorithm 2 satisfies*
$$
\mathbb{E}\!\left[J(\pi^E) - J(\widehat\pi_{\mathrm{Alg2}})\right] \;\le\; \min\!\left(H,\ \frac{\mu H \lfloor \log_2 B \rfloor}{N}\right) \;\le\; \min\!\left(H,\ \frac{\mu H \ln B}{N \ln 2}\right).
$$

*Proof.* Let $I_t := \mathbf{1}\{\pi_t(s_{t, h_t}) \ne \pi^E(s_{t, h_t})\}$. By (P3), $2^{\sum_{t=1}^N I_t} \le B / |\mathcal{V}_{N+1}| \le B$, so $\sum_{t=1}^N I_t \le \lfloor \log_2 B \rfloor$ deterministically. Conditioned on $\mathcal{F}_{t-1}$, $\mathbb{E}[I_t \mid \mathcal{F}_{t-1}] = \frac{1}{H}\mathbb{E}_{\pi_t}[\sum_{h=1}^H \mathbf{1}\{\pi_t(s_h) \ne \pi^E(s_h)\}]$. Applying the second corollary of Lemma 1 gives $J(\pi^E) - J(\pi_t) \le \mu H\,\mathbb{E}[I_t \mid \mathcal{F}_{t-1}]$. Taking expectations and averaging over $t \in [N]$ proves the proposition. $\square$

### 3.4 Algorithm 3 (Thresholded Stopping-Time / Uniform Hybrid — Beating STAGGER by $\ln \mu$)

Assume $\mu \ge e$. Set the disagreement threshold and coin probability
$$
\alpha := \frac{\ln \mu}{\mu} \in (0, 1/e], \qquad p_{\mathrm{coin}} := \frac{1/\alpha}{1/\alpha + \mu / \ln(1/\alpha)} \in (0, 1).
$$
At round $t = 1, \dots, N$:
1. Roll out the majority-vote policy $\pi_t$ to observe $(s_{t,1}, \dots, s_{t,H})$.
2. Compute the adapted stopping time $\sigma_t := \min(\{h \in [H] : q_t(s_{t,h}) \ge \alpha\} \cup \{H + 1\})$.
3. Choose $h_t$: if $\sigma_t = H + 1$, draw $h_t \sim \mathrm{Unif}([H])$; if $\sigma_t \le H$, draw $C_t \sim \mathrm{Bernoulli}(p_{\mathrm{coin}})$, set $h_t := \sigma_t$ if $C_t = 1$, and draw $h_t \sim \mathrm{Unif}([H])$ if $C_t = 0$.
4. Query $h_t$ and update $\mathcal{V}_{t+1}$.

**Proposition 3.** *For every $\mu \ge e$, Algorithm 3 satisfies*
$$
\mathbb{E}\!\left[J(\pi^E) - J(\widehat\pi_{\mathrm{Alg3}})\right] \;\le\; \min\!\left(H,\ \frac{2e - 1}{e - 1}\,\frac{\mu H \ln B}{N \ln \mu}\right) \;\le\; \min\!\left(H,\ \frac{4\,\mu H \ln B}{N \ln(\mu + 1)}\right).
$$

*Proof.* Fix round $t$, condition on $\mathcal{F}_{t-1}$ and the rollout $\mathbf{z}_t$ (which determines $\sigma_t$).
- If $\sigma_t = H + 1$, then $q_t(s_{t,h}) < \alpha$ for all $h \in [H]$ and $h_t \sim \mathrm{Unif}([H])$. Whenever $\pi_t(s_{t,h}) \ne \pi^E(s_{t,h})$, (P2) yields $\Delta_t \ge \ln(1/q_t(s_{t,h})) > \ln(1/\alpha)$. Since $\Delta_t \ge 0$ and $1 - p_{\mathrm{coin}} < 1$,
  $$
  \mathbb{E}[\Delta_t \mid \mathcal{F}_{t-1}, \mathbf{z}_t]
  \ge (1 - p_{\mathrm{coin}})\frac{\ln(1/\alpha)}{H}\sum_{h=1}^H \mathbf{1}\{h < \sigma_t\}\,\mathbf{1}\{\pi_t(s_{t,h}) \ne \pi^E(s_{t,h})\}.
  $$
- If $\sigma_t \le H$: when $C_t = 1$ (probability $p_{\mathrm{coin}}$), $h_t = \sigma_t$ satisfies $q_t(s_{t, \sigma_t}) \ge \alpha$, so (P1) gives $\Delta_t \ge \alpha$ unconditionally; when $C_t = 0$ (probability $1 - p_{\mathrm{coin}}$), $h_t \sim \mathrm{Unif}([H])$, and every $h < \sigma_t$ satisfies $q_t(s_{t,h}) < \alpha$, so (P2) gives $\Delta_t \ge \ln(1/\alpha)$ whenever $h_t = h$ and $\pi_t(s_{t,h}) \ne \pi^E(s_{t,h})$. Summing these disjoint branches gives
  $$
  \mathbb{E}[\Delta_t \mid \mathcal{F}_{t-1}, \mathbf{z}_t]
  \ge p_{\mathrm{coin}}\alpha + (1 - p_{\mathrm{coin}})\frac{\ln(1/\alpha)}{H}\sum_{h=1}^H \mathbf{1}\{h < \sigma_t\}\,\mathbf{1}\{\pi_t(s_{t,h}) \ne \pi^E(s_{t,h})\}.
  $$

Taking expectation over $\mathbf{z}_t$ given $\mathcal{F}_{t-1}$ and setting $C(\alpha) := H\!\left(\frac{1}{\alpha} + \frac{\mu}{\ln(1/\alpha)}\right)$, the choice of $p_{\mathrm{coin}}$ satisfies $C(\alpha)\,p_{\mathrm{coin}}\alpha = H$ and $C(\alpha)(1 - p_{\mathrm{coin}})\frac{\ln(1/\alpha)}{H} = \mu$. Because $\{h < \sigma_t\} = \{\forall j \le h,\ q_t(s_{t,j}) < \alpha\} \in \mathcal{G}_h$, Lemma 1 yields
$$
J(\pi^E) - J(\pi_t) \le H\,\Pr_{\pi_t}(\sigma_t \le H) + \mu\,\mathbb{E}_{\pi_t}\!\left[\sum_{h=1}^H \mathbf{1}\{h < \sigma_t\}\,\mathbf{1}\{\pi_t(s_h) \ne \pi^E(s_h)\}\right] \le C(\alpha)\,\mathbb{E}[\Delta_t \mid \mathcal{F}_{t-1}].
$$
Averaging expectations over $t = 1, \dots, N$ and using $\sum_{t=1}^N \Delta_t \le \ln B$ gives $\mathbb{E}[J(\pi^E) - J(\widehat\pi_{\mathrm{Alg3}})] \le C(\alpha)\ln B / N$.

To evaluate $C(\alpha)$, write $x := \ln \mu \ge 1$. Applying $\ln u \le u - 1$ at $u = x/e$ gives $\ln x \le x/e$, so $\ln(1/\alpha) = x - \ln x \ge \frac{e - 1}{e}\ln \mu$ and hence
$$
C(\alpha) = H\!\left(\frac{\mu}{\ln \mu} + \frac{\mu}{\ln(1/\alpha)}\right) \le \frac{2e - 1}{e - 1}\,\frac{\mu H}{\ln \mu}.
$$
Finally, $\ln(\mu + 1) = \ln \mu + \ln(1 + 1/\mu) \le \ln \mu + 1/\mu \le (1 + 1/e)\ln \mu = \frac{e + 1}{e}\ln \mu$. Using $e > 5/2$, we have $(2e - 1)(e + 1) < 4(e - 1)e$ (equivalently $2e^2 - 5e + 1 > 2(5/2)^2 - 5(5/2) + 1 = 1 > 0$), so $\frac{2e - 1}{e - 1}\frac{e + 1}{e} < 4$ and $C(\alpha) \le \frac{4\mu H}{\ln(\mu + 1)}$. $\square$

### 3.5 Combined $4\Psi$ Upper Bound

Knowing $(B, \mu)$, the learner selects:
- Algorithm 1 if $B - 1 \le \frac{4\mu \ln B}{\ln(\mu + 1)}$;
- Algorithm 3 if $B - 1 > \frac{4\mu \ln B}{\ln(\mu + 1)}$ and $\mu \ge e$;
- Algorithm 2 if $B - 1 > \frac{4\mu \ln B}{\ln(\mu + 1)}$ and $\mu \in [1, e)$.

For $\mu \in [1, e)$, since $e < 3$ gives $\mu + 1 < 4 = 2^2$, we have $\frac{\ln(\mu + 1)}{\ln 2} < 2 < 4$, so Proposition 2 gives $\frac{\mu H \lfloor \log_2 B \rfloor}{N} \le \frac{\mu H \ln B}{N \ln 2} \le \frac{4\mu H \ln B}{N \ln(\mu + 1)}$. Together with Propositions 1 and 3, for **all** $N, H \ge 1$, $B \ge 2$, and $\mu \ge 1$,
$$
\mathcal{R}(N, H, B, \mu) \;\le\; \min\!\left(H,\ \frac{H(B - 1)}{N},\ \frac{4\mu H \ln B}{N \ln(\mu + 1)}\right) \;\le\; 4\,\Psi(N, H, B, \mu).
$$

---

## 4. Lower Bounds: Two Explicit MDP Families

Both lower bounds fix $(S, A, P_0, P, \mathcal{B})$ **independently** of the unknown expert $\pi_\theta^E$ and reward $r_\theta$, with deterministic transitions $P$ and strictly optimal $\pi_\theta^E$ ($0 \le V_h^E - Q_h^E \le \mu$).

### Exact Policy-Class Padding

Given a core state set $S_0$, binary actions $A = \{0, 1\}$, and core policy class $\mathcal{B}_0 \subseteq A^{S_0}$ of size $B_0 \le B$, we pad to exact cardinality $B$ by appending $B - B_0$ unreachable absorbing dummy states $d_1, \dots, d_{B - B_0}$ (with $P_0(d_k) = 0$, $P(d_k \mid d_k, a) = 1$, $r(d_k, a) = 0$), extending every $\pi \in \mathcal{B}_0$ by $\pi(d_k) = 0$, and adding for each $k \in \{1, \dots, B - B_0\}$ the indicator policy equal to $1$ on $d_k$ and $0$ elsewhere. (Equivalently, $\lceil \log_2(B - B_0 + 1) \rceil$ binary-encoded unreachable dummy states suffice.) All resulting policies are pairwise distinct, $|\mathcal{B}| = B$ exactly, and $V_h^E(d_k) = Q_h^E(d_k, a) = 0$ everywhere on the dummy states.

### 4.1 Construction I: $K$ Disjoint Needle Cycles of Length $L$

**Parameters.** Let $L, K$ be integers satisfying $4 \le L \le \mu \le H$, $K \ge 1$, and $L^K \le B$. Set $m := \lfloor L / 2 \rfloor \ge 2$ and $p := \min\!\bigl(\frac{1}{K},\ \frac{m}{2N}\bigr) \in (0, 1/K]$.

**MDP family.**
- *Core states and actions:* $S_0 := \bigcup_{i=1}^K C_i \cup \{s_{\mathrm{agree}}\}$, where $C_i := \{s_{i,0}, \dots, s_{i, L-1}\}$ are $K$ disjoint length-$L$ cycles, and $A := \{0, 1\}$.
- *Initial law $P_0$:* $P_0(s_{i, j}) := p / L$ for all $i \in [K], j \in \{0, \dots, L-1\}$, and $P_0(s_{\mathrm{agree}}) := 1 - K p \ge 0$.
- *Deterministic transitions $P$:* Inside $C_i$, action $0$ advances around the cycle ($s_{i, j} \mapsto s_{i, (j+1) \bmod L}$) and action $1$ stays put ($s_{i, j} \mapsto s_{i, j}$); $s_{\mathrm{agree}}$ is absorbing under both actions.
- *Prior, experts, and rewards:* Draw $\theta = (j_1^*, \dots, j_K^*) \sim \mathrm{Unif}(\{0, \dots, L-1\}^K)$. Set $\pi_\theta^E(s_{i, j}) := \mathbf{1}\{j = j_i^*\}$, $\pi_\theta^E(s_{\mathrm{agree}}) := 0$, $r_\theta(s_{i, j}, a) := \mathbf{1}\{j = j_i^* \text{ and } a = 1\}$, and $r_\theta(s_{\mathrm{agree}}, a) := 0$. Pad $\mathcal{B}_0 = \{\pi_\theta^E : \theta \in \{0, \dots, L-1\}^K\}$ (size $L^K \le B$) to exact cardinality $B$.

**Proposition 4.** *Every $(M_\theta, \mathcal{B}, \pi_\theta^E)$ in Construction I is admissible with strictly optimal $\pi_\theta^E$, and every learner suffers worst-case expected gap*
$$
\sup_\theta \mathbb{E}\!\left[J_\theta(\pi_\theta^E) - J_\theta(\widehat\pi_{\mathrm{Alg}})\right] \;\ge\; \min\!\left(\frac{H}{32},\ \frac{K L H}{160 N}\right).
$$

*Proof.* By linearity over any cross-round random seed, it suffices to lower-bound the uniform prior average $\frac{1}{L^K}\sum_\theta \mathbb{E}[J_\theta(\pi_\theta^E) - J_\theta(\widehat\pi)]$ for an arbitrary randomized behavioral learner $L_{\mathrm{alg}}$ (which may use arbitrary history-dependent randomized behavior policies and post-rollout randomized query rules, and output any randomized time-dependent or episode-start mixture deployment policy).

1. **Exact value function, optimality, and recoverability.** Let $d(j, j_i^*) := (j_i^* - j) \bmod L \in \{0, \dots, L-1\}$. Following $\pi_\theta^E$ from $s_{i, j}$ with $k$ steps remaining marches $d(j, j_i^*)$ steps via action $0$ and then collects $1$ per step at $s_{i, j_i^*}$ via action $1$, yielding
   $$
   V_{H - k + 1}^E(s_{i, j}) = \max(0,\ k - d(j, j_i^*)).
   $$
   Direct inspection of Bellman equations confirms $Q_h^E(s, a) \le V_h^E(s)$ everywhere (so $\pi_\theta^E$ is optimal on every cycle $C_i$ separately and globally). At the needle $s_{i, j_i^*}$, taking action $a = 0$ earns $0$ and steps to distance $L - 1$, giving $V_h^E(s_{i, j_i^*}) - Q_h^E(s_{i, j_i^*}, 0) = \min(H - h + 1, L) \le L \le \mu$; at $j \ne j_i^*$, taking $a = 1$ wastes at most $1 \le \mu$ step; elsewhere $V_h^E = Q_h^E = 0$. Since $L \le H$, the expert return contributed by cycle $i$ is
   $$
   J_i^E := \sum_{j=0}^{L-1} \frac{p}{L}\,(H - d(j, j_i^*)) = p\!\left(H - \frac{L - 1}{2}\right).
   $$

2. **Per-cycle deployment mass conservation.** For any deployment policy $\widehat\pi$ and cycle $i$, define $W_{i, j}(\widehat\pi) := \mathbb{E}_{\widehat\pi}\!\left[\sum_{h=1}^H \mathbf{1}\{s_h = s_{i, j},\ a_h = 1\}\right]$ under the $\theta$-independent dynamics $(P_0, P)$. Because $C_i$ is closed under $P$, total probability mass inside $C_i$ equals $p$ at every step $h \in [H]$, so $\sum_{j=0}^{L-1} W_{i, j}(\widehat\pi) \le p H$. Moreover, $J_\theta(\pi_\theta^E) - J_\theta(\widehat\pi) = \sum_{i=1}^K \bigl(J_i^E - W_{i, j_i^*}(\widehat\pi)\bigr)$, with each summand nonnegative by per-cycle Bellman optimality.

3. **Coordinate-wise null-expert coupling.** Fix $i \in [K]$ and $\theta \in \{0, \dots, L-1\}^K$. Define the null-in-$C_i$ expert $\pi_{\mathrm{null}}$ matching $\pi_\theta^E$ outside $C_i$ and outputting $0$ identically on $C_i$. For any $N$-round transcript $w$, let $N_i(w)$ be the number of rounds starting in $C_i$, let $Q_i(w) := \{j : \exists t \in [N],\ s_{t, h_t}(w) = s_{i, j}\}$ be the queried indices in $C_i$, and let $U_i(w) := \{0, \dots, L-1\} \setminus Q_i(w)$.
   - *Query count bound:* Because $C_i$ is closed under $P$, any positive-probability transcript $w$ under $\pi_{\mathrm{null}}$ can query a state in $C_i$ only in rounds starting in $C_i$; since each round issues one query, $|Q_i(w)| \le N_i(w)$.
   - *Exact likelihood invariance:* For any transcript $w$ and any unqueried index $j \in U_i(w)$, the expert $\pi_{\theta[i \leftarrow j]}^E$ agrees with $\pi_{\mathrm{null}}$ at **every** state queried in $w$ (both return $0$ on all queried states in $C_i$, and agree outside $C_i$). Since $(P_0, P)$ are $\theta$-independent, the transcript probabilities are identical:
     $$
     \Pr_{\theta[i \leftarrow j]}(\mathcal{H}_N = w) = \Pr_{\mathrm{null}}(\mathcal{H}_N = w) \qquad (\forall j \in U_i(w)).
     $$
   - *Pointwise conditional gap on $\{N_i(w) \le m\}$:* Whenever $N_i(w) \le m$ and $\Pr_{\mathrm{null}}(\mathcal{H}_N = w) > 0$, we have $|U_i(w)| \ge L - m = \lceil L / 2 \rceil \ge L / 2$. Summing the nonnegative gaps over $j \in U_i(w)$ and using $\sum_{j \in U_i(w)} W_{i, j}(\widehat\pi(w)) \le p H$,
     $$
     \frac{1}{L}\sum_{j \in U_i(w)} \bigl(J_i^E - W_{i, j}(\widehat\pi(w))\bigr)
     \ge \frac{|U_i(w)|}{L}\,p\!\left(H - \frac{L - 1}{2} - \frac{H}{\lceil L/2 \rceil}\right).
     $$
     For $L = 4$ ($H \ge 4$), $H - \frac{3}{2} - \frac{H}{2} = \frac{H - 3}{2} \ge \frac{H}{8}$; for $L \ge 5$ ($H \ge L$), $\lceil L/2 \rceil \ge 3$ gives $H - \frac{L - 1}{2} - \frac{H}{3} \ge \frac{H + 3}{6} > \frac{H}{8}$. Since $|U_i(w)| / L \ge 1/2$, the right-hand side is at least $p H / 16$.
   - *Markov bound on $N_i$:* Under $\pi_{\mathrm{null}}$, each round's initial state has marginal $P_0$, so $\mathbb{E}_{\mathrm{null}}[N_i] = N p \le m / 2$. Markov's inequality yields $\Pr_{\mathrm{null}}(N_i > m) \le \frac{N p}{m + 1} \le \frac{m / 2}{m + 1} < \frac{1}{2}$, hence $\Pr_{\mathrm{null}}(N_i \le m) \ge \frac{1}{2}$.

   Multiplying the pointwise bound by $\Pr_{\mathrm{null}}(\mathcal{H}_N = w)$, applying likelihood invariance on $j \in U_i(w)$, adding the nonnegative $j \in Q_i(w)$ terms, and summing over $w$ gives
   $$
   \frac{1}{L}\sum_{j=0}^{L-1} \mathbb{E}_{\theta[i \leftarrow j]}\!\left[J_i^E - W_{i, j}(\widehat\pi)\right]
   \ge \Pr_{\mathrm{null}}(N_i \le m) \cdot \frac{p H}{16} \ge \frac{p H}{32}.
   $$

4. **Averaging over $\theta$ and summing over $i$.** Averaging the coordinate bound over $\theta \in \{0, \dots, L-1\}^K$ and summing over $i = 1, \dots, K$, and using $m = \lfloor L/2 \rfloor \ge \frac{2}{5} L$ for all integers $L \ge 4$, yields
   $$
   \frac{1}{L^K}\sum_{\theta} \mathbb{E}_\theta\!\left[J_\theta(\pi_\theta^E) - J_\theta(\widehat\pi)\right]
   \ge \frac{K p H}{32} = \frac{H}{32}\min\!\left(1,\ \frac{K m}{2N}\right) \ge \min\!\left(\frac{H}{32},\ \frac{K L H}{160 N}\right).
   $$
   By pigeonhole, some $\theta$ attains at least this expected gap. $\square$

### 4.2 Construction II: $K$ Disjoint Absorbing States

**Parameters.** Set $K := \lfloor \log_2 B \rfloor \ge 1$ (so $2^K \le B$) and $p := \min\!\bigl(\frac{1}{K},\ \frac{1}{2N}\bigr)$.

**MDP family.** Core states $S_0 := \{s_1, \dots, s_K, s_{\mathrm{agree}}\}$, actions $A := \{0, 1\}$, $P_0(s_i) := p$, $P_0(s_{\mathrm{agree}}) := 1 - K p$, and every state is absorbing ($P(s \mid s, a) = 1$). Draw $x = (x_1, \dots, x_K) \sim \mathrm{Unif}(\{0, 1\}^K)$, set $\pi_x^E(s_i) := x_i$, $\pi_x^E(s_{\mathrm{agree}}) := 0$, $r_x(s_i, a) := \mathbf{1}\{a = x_i\}$, $r_x(s_{\mathrm{agree}}, a) := 0$, and pad $\mathcal{B}_0$ (size $2^K \le B$) to exact cardinality $B$.

**Proposition 5.** *For all $N, H \ge 1$, $B \ge 2$, and $\mu \ge 1$, every $(M_x, \mathcal{B}, \pi_x^E)$ in Construction II is admissible with strictly optimal $\pi_x^E$, and every learner suffers worst-case expected gap*
$$
\sup_x \mathbb{E}\!\left[J_x(\pi_x^E) - J_x(\widehat\pi_{\mathrm{Alg}})\right] \;\ge\; \min\!\left(\frac{H}{4},\ \frac{H \lfloor \log_2 B \rfloor}{8 N}\right).
$$

*Proof.* Since all states are absorbing, $V_h^E(s_i) = H - h + 1$ and $V_h^E(s_i) - Q_h^E(s_i, a) = \mathbf{1}\{a \ne x_i\} \in [0, 1] \subseteq [0, \mu]$. For any behavioral learner $L_{\mathrm{alg}}$ and coordinate $i \in [K]$, let $N_i(w)$ count rounds starting at $s_i$. On $\{N_i(w) = 0\}$, state $s_i$ is never visited or queried, so $\Pr_{x[i \leftarrow 0]}(\mathcal{H}_N = w) = \Pr_{x[i \leftarrow 1]}(\mathcal{H}_N = w)$. Since the deployment action-0 and action-1 visitation weights at $s_i$ sum to $p H$, averaging over $x_i \in \{0, 1\}$ gives conditional gap $p H / 2$. By Markov's inequality on $\mathbb{E}[N_i] = N p \le 1/2$, $\Pr(N_i = 0) = 1 - \Pr(N_i \ge 1) \ge 1 - N p \ge 1/2$. Summing over $i \in [K]$ and averaging over $x$ yields
$$
\frac{1}{2^K}\sum_x \mathbb{E}_x\!\left[J_x(\pi_x^E) - J_x(\widehat\pi)\right] \ge \frac{K p H}{4} = \min\!\left(\frac{H}{4},\ \frac{H \lfloor \log_2 B \rfloor}{8 N}\right). \qquad \square
$$

---

## 5. Exhaustive Case Synthesis and Proof of Theorem 1

Define $M(H, B, \mu) := H \min\!\bigl(B,\ \frac{\mu \ln B}{\ln(\mu + 1)}\bigr)$, so $\Psi(N, H, B, \mu) = \min(H, M(H, B, \mu)/N)$. We prove the stronger floor $\mathcal{R}(N, H, B, \mu) \ge \min\!\bigl(\frac{H}{32},\ \frac{1}{427}\frac{M(H, B, \mu)}{N}\bigr) \ge \frac{1}{427}\Psi(N, H, B, \mu)$ across four exhaustive cases covering all $N, H \ge 1$, $B \ge 2$, $\mu \in [1, H]$:

1. **Case A: $\mu \in [1, 4)$** (automatically includes $H \in \{1, 2, 3\}$). By concavity of $\ln$ on $(0, \infty)$ applied to the convex combination $\mu + 1 = (1 - \frac{\mu}{4}) \cdot 1 + \frac{\mu}{4} \cdot 5$, we have $\ln(\mu + 1) \ge \frac{\mu}{4}\ln 5$, i.e., $\frac{\mu}{\ln(\mu + 1)} \le \frac{4}{\ln 5}$. Also $B \ge 2$ implies $B < 2^{\lfloor \log_2 B \rfloor + 1} \le 2^{2\lfloor \log_2 B \rfloor}$, so $\lfloor \log_2 B \rfloor \ge \frac{\ln B}{2\ln 2}$. Since $2^{64} < 5^{28}$ ($18{,}446{,}744{,}073{,}709{,}551{,}616 < 37{,}252{,}902{,}984{,}619{,}140{,}625$), we have $\frac{1}{28} \cdot \frac{4}{\ln 5} < \frac{1}{16\ln 2}$. Proposition 5 yields
   $$
   \mathcal{R} \ge \min\!\left(\frac{H}{4},\ \frac{H \ln B}{16(\ln 2)N}\right) \ge \min\!\left(\frac{H}{32},\ \frac{1}{28}\,\frac{M(H, B, \mu)}{N}\right) \ge \min\!\left(\frac{H}{32},\ \frac{1}{427}\,\frac{M(H, B, \mu)}{N}\right).
   $$

2. **Case B: $\mu \ge 4$ and $B \in \{2, 3\}$.** Here $\lfloor \log_2 B \rfloor = 1$ and $M(H, B, \mu) \le 3 H$. Proposition 5 yields
   $$
   \mathcal{R} \ge \min\!\left(\frac{H}{4},\ \frac{H}{8 N}\right) \ge \min\!\left(\frac{H}{32},\ \frac{1}{24}\,\frac{M(H, B, \mu)}{N}\right) \ge \min\!\left(\frac{H}{32},\ \frac{1}{427}\,\frac{M(H, B, \mu)}{N}\right).
   $$

3. **Case C: $\mu \ge 4$ and $4 \le B \le \lfloor \mu \rfloor$.** Apply Proposition 4 with $L := B$ and $K := 1$ ($4 \le B \le \mu \le H$, $L^K = B$). Since $M(H, B, \mu) \le H B$,
   $$
   \mathcal{R} \ge \min\!\left(\frac{H}{32},\ \frac{H B}{160 N}\right) \ge \min\!\left(\frac{H}{32},\ \frac{1}{427}\,\frac{M(H, B, \mu)}{N}\right).
   $$

4. **Case D: $\mu \ge 4$ and $B > \lfloor \mu \rfloor$.** Apply Proposition 4 with $L := \lfloor \mu \rfloor \ge 4$ and $K := \lfloor \ln B / \ln L \rfloor \ge 1$ ($L^K \le B$, $L \le \mu \le H$). Because $\mu \ge 4$, $L > \mu - 1 \ge \frac{3}{4}\mu$; and as in Case A, $B < L^{K + 1} \le L^{2K}$ gives $K \ge \frac{\ln B}{2\ln L} > \frac{\ln B}{2\ln(\mu + 1)}$. Thus $K L > \frac{3}{8}\frac{\mu \ln B}{\ln(\mu + 1)}$, and Proposition 4 yields
   $$
   \mathcal{R} \ge \min\!\left(\frac{H}{32},\ \frac{3}{1280}\,\frac{\mu H \ln B}{N \ln(\mu + 1)}\right) \ge \min\!\left(\frac{H}{32},\ \frac{1}{427}\,\frac{M(H, B, \mu)}{N}\right),
   $$
   since $\frac{3}{1280} > \frac{1}{427}$ ($3 \times 427 = 1281 > 1280$).

Combining this lower bound with the $4\Psi$ upper bound from Section 3.5 proves **Theorem 1**:
$$
\frac{1}{427}\,\Psi(N, H, B, \mu) \;\le\; \mathcal{R}(N, H, B, \mu) \;\le\; 4\,\Psi(N, H, B, \mu).
$$

**Proof of Sample-Complexity Corollary.** Fix $\varepsilon \in (0, H/427]$.
- If $N < \frac{1}{427} M(H, B, \mu) / \varepsilon$, then $\frac{1}{427}\frac{M(H, B, \mu)}{N} > \varepsilon$ and $\frac{H}{32} > \frac{H}{427} \ge \varepsilon$, so the strong floor gives $\mathcal{R}(N, H, B, \mu) \ge \min(\frac{H}{32}, \frac{1}{427}\frac{M(H, B, \mu)}{N}) > \varepsilon$ (holding even at the exact closed endpoint $\varepsilon = H/427$).
- If $N \ge 4 M(H, B, \mu) / \varepsilon$, then $\mathcal{R}(N, H, B, \mu) \le 4\Psi \le 4 M(H, B, \mu) / N \le \varepsilon$. $\square$

---

## 6. Discussion and Scope Boundaries

### Why Naive Greedy Disagreement Querying Fails
A natural temptation is to replace Algorithm 3's coin-flip hybridization with pure greedy querying $h_t := \arg\max_{h \in [H]} q_t(s_{t,h})$. This fails catastrophically on a **decoy-chain MDP**: consider a deterministic chain $s_0 \to s_1 \to \dots \to s_{M-1} \to s_M$ ($s_M$ absorbing) with $H = 2M$, $A = \{0, 1, 2\}$, $r(s_M, a) = \mathbf{1}\{a = 1\}$, $r(s_i, a) = 0$ ($i < M$), $\pi^E(s_i) = 0$ ($i < M$), $\pi^E(s_M) = 1$ (so $\mu = 1$), and $|\mathcal{B}| = 2M + 2$ consisting of $\pi^E$, the all-$0$ policy, and two decoy policies per $s_i$ ($i < M$) outputting $1$ and $2$ on $s_i$ and $0$ elsewhere. Along every rollout, each unqueried decoy has $q_t(s_i) = 2 / |\mathcal{V}_t|$ while $s_M$ has $q_t(s_M) = 1 / |\mathcal{V}_t|$. Greedy $\arg\max q_t$ wastes all $N \le M$ queries on rewardless decoys and suffers exact imitation gap $M = H / 2$, whereas Algorithm 2 (and Algorithm 3, whose threshold $\alpha = \frac{\ln \mu}{\mu}$ ignores tiny disagreements) queries uniformly and hits $s_M$ in $\mathrm{Geom}(1/2)$ rounds, achieving expected gap $\frac{2M}{N}(1 - 2^{-N}) \le H / N$.

### Reconciliation with Rajaraman et al. (2021)
For a stationary binary tabular class $B = 2^{|S|}$, Theorem 1 gives $O\!\bigl(\frac{\mu |S| H}{N \ln(\mu + 1)}\bigr)$, which does not contradict the $\Omega(\mu |S| H / N)$ lower bound of Rajaraman et al. (NeurIPS 2021, Theorem 2). Their construction uses a *time-inhomogeneous* (layered) MDP with $|S|$ states per layer and time-dependent policies ($B = |A|^{|S|H}$, so $\ln B = |S| H \ln |A|$) under *full-trajectory* ($H$ labels/episode) feedback. In our stationary single-label setting, forcing an adversary to keep $q_t(s) < \alpha \approx \frac{\ln \mu}{\mu}$ everywhere along a rollout while still inflicting mistakes ensures that every caught mistake collapses the version space by a factor $\ge 1/\alpha \approx \mu / \ln \mu$, yielding $\Omega(\ln \mu)$ nats per mistake rather than $\ln 2$.

### State-Only Rewards and Out-of-Scope Variants
For $H = 1$, state-only rewards $r(s)$ would make $J(\pi)$ policy-independent, so Theorem 1 uses standard state-action rewards $r(s, a) \in [0, 1]$. For all $H \ge 2$, both lower-bound constructions adapt immediately to state-only rewards $r(s) \in \{0, 1\}$ at the loss of one step: in Construction I, split each state $s_{i, j}$'s action-1 self-loop into a twin state $s_{i, j}^{(1)}$ carrying state reward $\mathbf{1}\{j = j_i^*\}$; in Construction II, split each absorbing state $s_i$ into two absorbing twin states $s_i^{(0)}, s_i^{(1)}$ reached by actions $0$ and $1$ with state reward $\mathbf{1}\{a = x_i\}$. Finally, allowing extra unlabeled rollouts / simulator access, full-trajectory annotations, offline demonstrations, noisy labels, or value-based expert oracles alters the information budget and remains outside FRL-495 v1.
