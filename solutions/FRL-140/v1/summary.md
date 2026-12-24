# Can a learner predict a long computation from polylogarithmically many state labels?

**Yes.** One explicit, uniform degree-$3$ polynomial bounds both the sample complexity $n_s$ and the oracle label complexity $n_q$ for every finite nonempty state set $S$, every measurable alphabet $(\Sigma, \mathcal{A})$, every nonempty class $\Pi \subseteq S^{S \times \Sigma}$ of measurable deterministic transition rules of finite Natarajan dimension $d$ satisfying standard PAC measurability, every horizon $T \ge 1$, every $\varepsilon, \delta \in (0, 1)$, every unknown rule $\pi^* \in \Pi$, and every probability distribution $\rho$ on $S \times \Sigma^T$, with **zero dependence on $\Sigma$ except through $d$**.

In fact, a strictly stronger guarantee holds: **proper, non-adaptive, end-to-end Empirical Risk Minimization (ERM)**—which queries the oracle **only** on the terminal states of the $m$ sampled length-$T$ inputs (making zero intermediate-state queries, zero subword queries, and zero synthetic starting-state queries)—returns a proper predictor $\hat{h} = \hat{\pi}^{(T)}$ ($\hat{\pi} \in \Pi$) achieving $L_\rho(\hat{h}) \le \varepsilon$ with probability strictly greater than $1 - \delta$ using
$$n_s = n_q = m :=
\begin{cases}
0 & \text{if } |S| = 1 \text{ or } d = 0,\\[4pt]
\displaystyle\left\lceil \frac{6}{\varepsilon}\!\left(d \ln\!\left(\frac{6 d T |S|^3}{\varepsilon}\right) + \ln\!\left(\frac{2}{\delta}\right)\right)\right\rceil & \text{if } |S| \ge 2 \text{ and } d \ge 1.
\end{cases}$$
Across every $T \ge 1$, $|S| \ge 1$, $d \in \mathbb{N}$, and $\varepsilon, \delta \in (0, 1)$, both $n_s$ and $n_q$ are bounded by the single uniform degree-$3$ polynomial
$$P\bigl(d, \log(2|S|), \varepsilon^{-1}, \log(1/\delta), \log(2T)\bigr)
:= 1 + 6\,\varepsilon^{-1}\!\Bigl(d\bigl(2 + d + \log(2T) + 3\log(2|S|) + \varepsilon^{-1}\bigr) + 1 + \log(1/\delta)\Bigr),$$
valid for both $\log = \ln$ and $\log = \log_2$. (At the degenerate zero horizon $T = 0$, returning $\hat{h}(s_0, \emptyset) := s_0$ achieves error $0$ deterministically with $n_s = n_q = 0$.)

This resolves the open question posed in Section 6.2.1 (and Problem 2.6) of Rajaraman, Huang, Dudík, Schapire, Foster, and Krishnamurthy (`arXiv:2606.27721v1`, June 2026), showing that finite one-step Natarajan dimension alone already yields $\tilde{O}(d \log(T |S|)/\varepsilon)$—in particular, logarithmic in $T$—sample and label complexity under unrestricted computation, without requiring finite online mistake bounds or finite alphabets.

## How the proof works

Previous upper bounds either paid $\exp(O(\sqrt{\log T}))$ via recursive decomposition around a black-box one-step PAC learner (`AutoLearn`) or bounded the cardinality of $\Pi$ globally over $S \times \Sigma$, introducing a fatal $\log |\Sigma|$ factor that diverges on infinite alphabets. The proof bypasses both bottlenecks in four steps:

1. **Effective-Alphabet Restriction (Lemma 1).** Fix any $n$ length-$T$ inputs $Z = (z_1, \dots, z_n) \in (S \times \Sigma^T)^n$. Across all $n$ words of length $T$, at most $n T$ distinct alphabet symbols appear; let $\Sigma_Z \subseteq \Sigma$ be this finite active alphabet and set $X_Z := S \times \Sigma_Z$, so $|X_Z| \le n T |S|$. By induction on step index $t \in \{0, \dots, T\}$, any two deterministic rules agreeing on $X_Z$ produce identical $T$-step terminal states on all of $Z$. Hence restricting $\Pi$ to $X_Z$ never increases Natarajan dimension ($\operatorname{Ndim}(\Pi|_{X_Z}) \le d$) and bounds the $n$-point rollout growth function by $|\Pi^{(T)}(Z)| \le |\Pi|_{X_Z}|$.

2. **Natarajan's Lemma and Logarithmic Dimension Growth (Lemma 2 & Corollary 3).** A self-contained inductive proof of Natarajan's lemma on the finite domain $X_Z$ gives
   $$|\Pi^{(T)}(Z)| \le |\Pi|_{X_Z}| \le \sum_{i=0}^{d} \binom{|X_Z|}{i}\binom{|S|}{2}^i \le \left(1 + \frac{n T |S|^3}{2}\right)^d \le (n T |S|^3)^d$$
   for all $n, T \ge 1$, $|S| \ge 2$, and $d \ge 1$. Taking logarithms replaces $\log |\Sigma|$ completely by $\log(n T)$ while keeping state-space dependence purely logarithmic ($3 d \log |S|$), yielding the explicit capacity bound
   $$\operatorname{Ndim}\bigl(\Pi^{(T)}\bigr) \le \left\lfloor 2 d \log_2\bigl(3 d T |S|^3\bigr)\right\rfloor.$$

3. **Realizable ERM Symmetrization and Measurable Projection (Lemmas 4–6 & Main Theorem).** Sandwiching the $\overline{\rho^{\otimes 2m}}$-measurable double-sample symmetrization event $B$ between strictly product-measurable sets $B_1 \subseteq B \subseteq B_2$ with $\rho^{\otimes 2m}(B_2 \setminus B_1) = 0$ keeps both Chebyshev ghost-sample concentration and pairing-swap symmetrization inside uncompleted product integration, giving a strictly measurable bad-sample superset $A^+ \supseteq A$ of probability at most $2(2 m T |S|^3)^d 2^{-\varepsilon m / 2} < \delta$. Complementing $A^+$ produces a measurable event $G$ with $\rho^{\otimes m}(G) > 1 - \delta$ on which **every** consistent ERM $\hat{\pi} \in \Pi$ achieves $L_\rho(\hat{\pi}^{(T)}) \le \varepsilon$. A self-contained Lean 4 proof of the Measurable Projection Theorem (Cohn, Proposition 8.4.4, via Polish-to-$[0,1]$ embedding, Suslin schemes over compact pavings, König's lemma, and Choquet inner approximation) discharges $\overline{\rho^{\otimes 2m}}$-measurability of $B$ automatically for countable $\Pi$, countable discrete $\Sigma$, and Suslin-parametrized $\Pi$.

4. **Sharpness and Infinite-Littlestone Separation (Proposition 7).** On $S = \{0, 1\}$, $\Sigma = \mathbb{R}$, the threshold-parity class $\Pi = \{\pi_\theta(s, \sigma) = s \oplus \mathbf{1}[\sigma < \theta] : \theta \in \mathbb{R}\}$ is Suslin-parametrized (Polish $\Theta = \mathbb{R}$), satisfies $\operatorname{Ndim}(\Pi) = \operatorname{VCdim}(\Pi) = 1$, has infinite Littlestone dimension $\operatorname{Ldim}(\Pi) = \infty$ (via explicit dyadic mistake trees of every depth $L$), and satisfies $\operatorname{VCdim}(\Pi^{(T)}) \ge \lfloor \log_2(T + 1) \rfloor$ for every $T \ge 1$. Thus the $\log(2T)$ dependence of Corollary 3 is tight up to constants and strictly transcends finite-Littlestone / finite-alphabet bounds.

## Scope Remarks

- **Unrestricted computation vs. restricted oracle models:** In keeping with FRL-140's specification (*allowing arbitrary computation*), End-to-End ERM minimizes empirical $T$-step error globally over $\Pi$. This does not contradict the Statistical Query lower bound of Giapitzakis–Fountoulakis–Nichani–Lee (COLT 2026) or the $\exp(O(\sqrt{\log T}))$ rate of `AutoLearn`, which restrict the learner to approximate expectation queries or black-box one-step ERM calls respectively.
- **Minimal measurability boundary:** The general case assumes $\overline{\rho^{\otimes 2m}}$-measurability of the symmetrization event $B$ (automatically proved in Lemma 6 under countable $\Pi$, countable discrete $\Sigma$, or Suslin-parametrized $\Pi$). Dropping measurability breaks ERM already at $T = 1$, $|S| = 2$, $d = 1$ under ZFC + CH via Sierpiński's well-ordering of $[0, 1]$.

## Method Comparison

| Method / Result | Model & Feedback | Alphabet $\Sigma$ | Dependence on Horizon $T$ | One-Step Capacity Required |
| --- | --- | --- | --- | --- |
| `AutoLearn` (`sequencecurriculum`, Thm. 3.4) | Interactive subword queries + black-box one-step PAC oracle | Arbitrary | $\exp(O(\sqrt{\log T}))$ | Finite one-step PAC sample complexity |
| Online-to-Batch (`sequencecurriculum`, Thm. 6.4 & Lem. F.11) | Interactive intermediate-state queries | Finite (for counting bound) | $O(\log T)$ labels per prompt | Finite Littlestone / mistake bound (incurs $\log|\Sigma|$ via counting) |
| Full CoT Trace ERM (`chaincomplexity`, Thm. 2.1) | Complete length-$T$ binary reasoning traces (growing prefix state) | Binary token stream | $O(1)$ prompts, $\Theta(T)$ state labels per prompt | Finite VC dimension |
| SQ Lower Bound (`semiautomataqueries`, Thm. 16) | Approximate expectations over uniform length-$T$ inputs | Finite | Super-polynomial SQ hardness | Polynomial-length semiautomata |
| **End-to-End ERM (this proof, Main Theorem)** | **Terminal-state labels only ($n_q = n_s = m$, non-adaptive)** | **Arbitrary measurable (zero $|\Sigma|$ dependence)** | **$O(\log(2T))$ (linear in $\log T$, bounded by uniform deg-$3$ poly)** | **Finite Natarajan dimension $d$ only (works even at $\operatorname{Ldim} = \infty$)** |

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
