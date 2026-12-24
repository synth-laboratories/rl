# Exact Top-$k$ Preference Shortlist Selection with $\log(k/\delta)$ Unconditional Expected Cost

**Yes.** There exist a single sequential randomized comparison algorithm $\mathcal{M}$ taking inputs $(n, k, \delta)$ and an explicit universal positive constant $C = 409{,}216{,}462{,}857{,}216$ such that for every pool size $n \ge 2$, every shortlist size $1 \le k \le \lfloor n/2 \rfloor$, every error tolerance $\delta \in (0, 1/2)$, and every comparison matrix $P$ satisfying Strong Stochastic Transitivity (SST) and the Stochastic Triangle Inequality (STI),
$$
\Pr_P\bigl(\widehat{U} = \{r_1, \dots, r_k\}\bigr) \ge 1 - \delta, \qquad
\mathbb{E}_P[\tau] \le C \sum_{i=1}^n g_i^{-2} \left[\log(k/\delta) + \log\log(e^e / g_i)\right],
$$
where $\widehat{U}$ is the returned unordered set and $\mathbb{E}_P[\tau]$ is the unconditional expected number of pairwise queries over all comparison outcomes and learner randomization (with $\tau = \infty$ on nontermination, and including runs that output an incorrect set).

This resolves [FRL-592](statement.md) in the affirmative, answering the open conjecture of Ren, Liu, and Shroff (ICML 2020, Section 4.3, Remark (i)). The entire five-layer algorithm and proof are formally constructed and machine-checked in Lean 4.24.0 + Mathlib in [`Solution.lean`](Solution.lean) using only standard axioms; see [the correspondence audit](review/scope.md).

---

## 1. Exact Problem Statement and Proof Architecture

Let $n \ge 2$ be the number of labelled items, identified with $[n] := \{1, \dots, n\}$, equipped with an unknown strict total order $r_1 \succ r_2 \succ \dots \succ r_n$. The learner is given only $n$, a target shortlist size $k \in \{1, \dots, \lfloor n/2 \rfloor\}$, and an error tolerance $\delta \in (0, 1/2)$.

An *admissible comparison matrix* $P = (p_{ij})_{i, j \in [n]}$ satisfies:
1. **Skew-symmetry and consistency with $\succ$:** For all distinct $i, j \in [n]$, $p_{ij} \in [0, 1]$, $p_{ij} + p_{ji} = 1$, and $p_{ij} > 1/2$ whenever $i \succ j$. Define $\Delta_{ij} := |p_{ij} - 1/2| \in (0, 1/2]$ for $i \ne j$, and $\Delta_{ii} := 0$.
2. **Strong Stochastic Transitivity (SST):** Whenever $i \succ j \succ l$, $p_{il} \ge \max(p_{ij}, p_{jl})$ (equivalently $\Delta_{il} \ge \max(\Delta_{ij}, \Delta_{jl})$).
3. **Stochastic Triangle Inequality (STI):** For all distinct $i, j, l \in [n]$, $\Delta_{il} \le \Delta_{ij} + \Delta_{jl}$.

Let $S^* := \{r_1, \dots, r_k\}$ denote the true top-$k$ set and $B^* := \{r_{k+1}, \dots, r_n\} = [n] \setminus S^*$ denote the remaining $n - k$ items. Define the per-item boundary gaps
$$
g_i := \begin{cases}
\Delta_{i, r_{k+1}} = p_{i, r_{k+1}} - \tfrac{1}{2}, & \text{if } i \in S^*, \\
\Delta_{r_k, i} = p_{r_k, i} - \tfrac{1}{2}, & \text{if } i \in B^*.
\end{cases}
$$
At each round $t = 1, 2, \dots$, a sequential learner adaptively chooses (using past observations and internal randomization) either to stop and output an unordered subset $\widehat{U} \subseteq [n]$, or to query an ordered pair $(i_t, j_t)$ of distinct items (possibly repeating earlier pairs). Given the history and $(i_t, j_t)$, the observed binary label $Y_t \in \{0, 1\}$ satisfies $\Pr_P(Y_t = 1 \mid \mathcal{F}_{t-1}, i_t, j_t) = p_{i_t, j_t}$. The learner has no access to the order $\succ$, the matrix $P$, or any positive lower bound on $\min_i g_i$. Let $\tau \in \mathbb{N} \cup \{\infty\}$ denote the total number of queried labels until output, with $\tau = \infty$ on nontermination. Throughout, $\log$ denotes the natural logarithm.

**Main Theorem.** *There exist a single sequential algorithm $\mathcal{M}$ taking inputs $(n, k, \delta)$ and a universal positive constant $C = 3096 \cdot C_0 = 409{,}216{,}462{,}857{,}216$ such that for every $n \ge 2$, every $1 \le k \le \lfloor n/2 \rfloor$, every $\delta \in (0, 1/2)$, and every admissible comparison matrix $P$,*
$$
\Pr_P\bigl(\widehat{U} = \{r_1, \dots, r_k\}\bigr) \ge 1 - \delta, \qquad
\mathbb{E}_P[\tau] \le C \sum_{i=1}^n g_i^{-2} \left[\log(k/\delta) + \log\log(e^e / g_i)\right].
$$

### Five-Layer Architecture

The proof overcomes two distinct obstacles that prevented earlier exact top-$k$ algorithms under SST + STI (such as `SEEKS` of Ren, Liu, and Shroff 2020) from resolving FRL-592:

1. **Eliminating $\log(n/\delta)$ in favor of $\log(k/\delta)$ without knowing the gaps (Layers 1–4):**
   - We construct a self-contained $(\epsilon, \delta)$-PAC top-$k$ subroutine $\mathsf{PACTopK}$ (Layer 2) with good-event expected cost $O(m \epsilon^{-2} \log(k'/\delta))$. While $|S| > 16k'$, a three-way random-pivot partition ($\mathsf{Reduce}$) replaces union bounds over all $m$ items by union bounds over only the $k'$ top items combined with Markov's inequality on the number of misclassified non-top items, shrinking $|S|$ by at least $7/8$ per phase (even when the near-pivot middle band exceeds $m/2$, via deterministic pigeonhole halving). Once $|S| \le 16k'$, $\log(|S|/\delta) = O(\log(k'/\delta))$, so noisy three-way QuickSelect ($\mathsf{QuickSelectTopK}$) finishes with zero error accumulation across rounds.
   - Each gap-elimination round $r$ (Layer 3, $\mathsf{ElimRound}$) runs at precision $\epsilon_r = 2^{-(r+1)}$ and failure budget $\delta_r = \delta'/(2r^2)$, flipping comparison outcomes whenever the remaining shortlist target $k_r$ exceeds $|S_{r-1}|/2$ so that the effective target size $\tilde{k}_r = \min(k_r, |S_{r-1}| - k_r)$ always obeys $1 \le \tilde{k}_r \le \min(k, \lfloor |S_{r-1}|/2 \rfloor)$. Using $\mathsf{PACTopK}$ and knockout extreme-item finders ($\mathsf{PACWorst1}$, $\mathsf{PACBest1}$, Layer 1), it obtains boundary anchors $\hat{a}_r$ and $\hat{b}_r$ within $\epsilon_r$ of the active rank-$\tilde{k}_r$ and rank-$(\tilde{k}_r + 1)$ items. Safety (zero false acceptances and zero false rejections) requires union bounds strictly over sets of size at most $\tilde{k}_r \le k$, while elimination progress is proved individually per item in expectation—eliminating any union bound over the $n - k$ bottom items. Repeating rounds yields Base Algorithm $\mathcal{A}$ (Layer 4).

2. **Guaranteeing unconditional $\mathbb{E}_P[\tau]$ with zero lower bound on pairwise gaps (Layer 5):**
   - On its $\delta'$-probability failure event, any stand-alone elimination algorithm risks an infinite or $\Omega(\eta^{-2})$ query tail when two items on the same side of the top-$k$ boundary have arbitrarily small pairwise gap $\eta \to 0^+$.
   - Wrapping $\mathcal{A}$ in independent doubling-budget restart phases $B_m = 2^{m-1} B_1$ with error tolerances $\delta_m = \delta/(4 m^2)$ removes this tail completely. To prevent the phase-error factor $\log(1/\delta_m) \approx \log(1/\delta) + 2\log m$ from introducing a spurious $\log\log n$ overhead, we prove an analytic convexity inequality (Lemma 7.1): letting $H = \sum_i g_i^{-2}$, $D = \log(k/\delta)$, $L = \sum_i g_i^{-2}[D + \log\log(e^e/g_i)]$, and $u = L/(4nD)$, strict convexity of $\phi(z) = z \log\log(e^e z)$ on $[1, \infty)$ forces $H \log\log(e^e u) \le 4 L$. Budgets overtake $8 T_m$ at $B_{m^*} = O(L)$, after which independent restarts abort with probability at most $1/4$ per phase, crushing the doubling budgets and yielding unconditional $\mathbb{E}_P[\tau] \le 3 B_{m^*} = O(L)$.

---

## 2. Formal Sequential Model and Structural Lemmas

### 2.1 Operational Probability Model

Fix $n \ge 2$, $1 \le k \le \lfloor n/2 \rfloor$, $\delta \in (0, 1/2)$, and an admissible matrix $P$. Realize the interaction on the product probability space $(\Omega, \mathcal{F}, \Pr_P)$ carrying mutually independent $\mathrm{Bernoulli}(p_{ij})$ variables $\{Y_{i, j, t} : i, j \in [n],\, i \ne j,\, t \in \mathbb{N}_{\ge 1}\}$ and an independent i.i.d. sequence $\{U_s : s \in \mathbb{N}_{\ge 1}\}$ of $\mathrm{Uniform}(0, 1)$ variables for internal learner randomization (drawing uniform random pivots). Every subroutine consumes strictly fresh queries to distinct pairs $(i, j)$ with $i \ne j$; when a subroutine reverses comparisons, it queries $(j, i)$ in place of $(i, j)$, observing $\mathrm{Bernoulli}(p_{ji}) = \mathrm{Bernoulli}(1 - p_{ij})$.

Because every subroutine draws strictly fresh observations and internal randomness, by exchangeability we may assign mutually independent pre-allocated randomness blocks to syntactic call sites (e.g., an independent block $\Xi_{t, j}$ per trial $(t, j)$ of $\mathsf{Reduce}$), while every algorithmic state lives in a countable discrete space, making conditioning on any finite pre-call execution transcript elementary. *(In `Solution.lean`, this exact operational law is formalized directly as a discrete-step transition system `SeqAlg n α` generating a `PMF (Option (ℕ × α))`, with `none` representing nontermination and $\tau(\mathsf{none}) = \infty$, avoiding any external measure-space bookkeeping.)*

We apply **Hoeffding's inequality** throughout: if $X_1, \dots, X_m \stackrel{\text{i.i.d.}}{\sim} \mathrm{Bernoulli}(p)$ and $\hat{p} = \frac{1}{m}\sum_{s=1}^m X_s$, then for every $\eta \ge 0$,
$$
\Pr(\hat{p} - p \ge \eta) \le \exp(-2 m \eta^2), \qquad
\Pr(p - \hat{p} \ge \eta) \le \exp(-2 m \eta^2), \qquad
\Pr(|\hat{p} - p| \ge \eta) \le 2 \exp(-2 m \eta^2).
$$

### 2.2 Structural Consequences of SST and STI

**Lemma 2.1 (Metric, Reversal, and Subset Monotonicity).** *Let $P$ be an admissible comparison matrix on $[n]$ with strict total order $\succ$. Then:*
1. *(Metric property)* $\Delta : [n] \times [n] \to [0, 1/2]$ is a metric on $[n]$: $\Delta_{ij} = \Delta_{ji}$, $\Delta_{ij} = 0 \iff i = j$, and $\Delta_{il} \le \Delta_{ij} + \Delta_{jl}$ for all $i, j, l \in [n]$.
2. *(Monotonicity along chains)* If $a \succeq b \succeq c \succeq d$ in $[n]$, then $\Delta_{ad} \ge \Delta_{bc}$.
3. *(Outcome reversal)* The reversed matrix $P^{\mathrm{rev}}$ defined by $p^{\mathrm{rev}}_{ij} := p_{ji} = 1 - p_{ij}$ is admissible for the reversed strict total order $r_n \succ^{\mathrm{rev}} \dots \succ^{\mathrm{rev}} r_1$, with identical gaps $\Delta^{\mathrm{rev}}_{ij} = \Delta_{ij}$.
4. *(Restriction to subsets)* For any subset $S \subseteq [n]$ with $|S| \ge 2$, the restriction $P|_{S \times S}$ is admissible for $\succ|_S$. Moreover, if $S = [n] \setminus (A \cup R)$ where $A \subseteq S^*$, $R \subseteq B^*$, $S_{\mathrm{top}} := S \cap S^*$ is nonempty with worst item $u^*$, and $S_{\mathrm{bot}} := S \cap B^*$ is nonempty with best item $v^*$, then:
   - $\Delta_{u, v^*} \ge \Delta_{u, r_{k+1}} = g_u$ for every $u \in S_{\mathrm{top}}$;
   - $\Delta_{u^*, v} \ge \Delta_{r_k, v} = g_v$ for every $v \in S_{\mathrm{bot}}$.

*Proof.*
(1) Skew-symmetry $p_{ji} = 1 - p_{ij}$ gives $\Delta_{ji} = \Delta_{ij}$. Consistency gives $\Delta_{ij} > 0$ for $i \ne j$. STI gives the triangle inequality for distinct triples, and it is immediate when two indices coincide.
(2) If $b = c$, $\Delta_{bc} = 0 \le \Delta_{ad}$. If $b \succ c$, applying SST at most twice gives $\Delta_{ad} \ge \Delta_{bd} \ge \Delta_{bc}$.
(3) For $i \ne j$, $p^{\mathrm{rev}}_{ij} + p^{\mathrm{rev}}_{ji} = 1$, $p^{\mathrm{rev}}_{ij} > 1/2 \iff j \succ i \iff i \succ^{\mathrm{rev}} j$, and $\Delta^{\mathrm{rev}}_{ij} = \Delta_{ij}$, preserving both STI and SST.
(4) Since $u^* \in S^*$ and $v^* \in B^*$, we have $u^* \succeq r_k$ and $r_{k+1} \succeq v^*$. For $u \in S_{\mathrm{top}}$, $u \succ r_{k+1} \succeq v^*$ yields $\Delta_{u, v^*} \ge \Delta_{u, r_{k+1}} = g_u$ by (2); for $v \in S_{\mathrm{bot}}$, $u^* \succeq r_k \succ v$ yields $\Delta_{u^*, v} \ge \Delta_{r_k, v} = g_v$. $\blacksquare$

### 2.3 $\epsilon$-PAC Top-$k$ Sets, Composition, and Anchor Approximation

For any finite subset $S \subseteq [n]$ and $1 \le k' \le |S|$, let $\mathrm{Top}_{k'}(S)$ denote the $k'$ best items of $S$ under $\succ$, and $\mathrm{Bot}_{|S|-k'}(S) := S \setminus \mathrm{Top}_{k'}(S)$.

**Definition 2.2 ($\epsilon$-PAC top-$k'$ set).** Given $S \subseteq [n]$, $1 \le k' \le |S|$, and $\epsilon > 0$, a subset $\widehat{T} \subseteq S$ with $|\widehat{T}| = k'$ is an *$\epsilon$-PAC top-$k'$ set of $S$* if
$$
\forall a \in \widehat{T}, \ \forall b \in S \setminus \widehat{T}: \qquad b \succ a \implies \Delta_{b, a} \le \epsilon.
$$
(When $k' = |S|$, $S \setminus \widehat{T} = \emptyset$ and the condition holds vacuously for $\widehat{T} = S$.)

**Lemma 2.3 (Composition of $\epsilon$-PAC Reductions).** *Let $S' \subseteq S \subseteq [n]$ with $|S'| \ge k' \ge 1$, and let $\epsilon_1, \epsilon_2 > 0$. Suppose:*
- *(P1)* $\forall u \in \mathrm{Top}_{k'}(S'), \ \forall v \in S \setminus S': \ v \succ u \implies \Delta_{v, u} \le \epsilon_1$;
- *(P2)* $\widehat{T} \subseteq S'$ *is an $\epsilon_2$-PAC top-$k'$ set of $S'$.*

*Then $\widehat{T}$ is an $(\epsilon_1 + \epsilon_2)$-PAC top-$k'$ set of $S$.*

*Proof.* Let $a \in \widehat{T}$ and $b \in S \setminus \widehat{T}$ with $b \succ a$. If $b \in S'$, then $b \in S' \setminus \widehat{T}$, so (P2) yields $\Delta_{b, a} \le \epsilon_2$. If $b \in S \setminus S'$ and $a \in \mathrm{Top}_{k'}(S')$, (P1) yields $\Delta_{b, a} \le \epsilon_1$. Otherwise $b \in S \setminus S'$ and $a \in \widehat{T} \setminus \mathrm{Top}_{k'}(S')$. Since $|\widehat{T}| = k' = |\mathrm{Top}_{k'}(S')|$, there exists $w \in \mathrm{Top}_{k'}(S') \setminus \widehat{T}$, which satisfies $w \succ a$ and $\Delta_{w, a} \le \epsilon_2$ by (P2). If $w \succeq b$, then $w \succeq b \succ a$ gives $\Delta_{b, a} \le \Delta_{w, a} \le \epsilon_2$ by Lemma 2.1(2); if $b \succ w$, then (P1) gives $\Delta_{b, w} \le \epsilon_1$ and STI gives $\Delta_{b, a} \le \Delta_{b, w} + \Delta_{w, a} \le \epsilon_1 + \epsilon_2$. $\blacksquare$

**Lemma 2.4 (Anchor Approximation from an $\epsilon$-PAC Top-$k'$ Set).** *Let $S \subseteq [n]$ have size $n' \ge 2$, let $1 \le k' \le n' - 1$, and let $u^*$ be the worst item of $\mathrm{Top}_{k'}(S)$ and $v^*$ be the best item of $\mathrm{Bot}_{n'-k'}(S)$. Suppose $\widehat{T} \subseteq S$ is an $\epsilon$-PAC top-$k'$ set of $S$, and let $\widehat{B} := S \setminus \widehat{T}$. Let $\hat{a} \in \widehat{T}$ satisfy $\Delta_{\hat{a}, a_{\min}} \le \epsilon$ (where $a_{\min}$ is the worst item of $\widehat{T}$), and let $\hat{b} \in \widehat{B}$ satisfy $\Delta_{b_{\max}, \hat{b}} \le \epsilon$ (where $b_{\max}$ is the best item of $\widehat{B}$). Then:*
1. $\Delta_{\hat{a}, u^*} \le \epsilon$ *and* $\Delta_{\hat{b}, v^*} \le \epsilon$.
2. *For every $x \in \mathrm{Bot}_{n'-k'}(S) \setminus \{\hat{b}\}$, $p_{x, \hat{b}} \le \tfrac{1}{2} + \epsilon$; for every $y \in \mathrm{Top}_{k'}(S) \setminus \{\hat{a}\}$, $p_{\hat{a}, y} \le \tfrac{1}{2} + \epsilon$.*
3. *For every $u \in \mathrm{Top}_{k'}(S)$ with $\Delta_{u, v^*} \ge 4\epsilon$, we have $u \in \widehat{T}$, $u \succ \hat{b}$, and $p_{u, \hat{b}} \ge \tfrac{1}{2} + \Delta_{u, v^*} - \epsilon$.*
4. *For every $v \in \mathrm{Bot}_{n'-k'}(S)$ with $\Delta_{u^*, v} \ge 4\epsilon$, we have $v \in \widehat{B}$, $\hat{a} \succ v$, and $p_{\hat{a}, v} \ge \tfrac{1}{2} + \Delta_{u^*, v} - \epsilon$.*

*Proof.*
(1) Since $|\widehat{T}| = k'$ and only $k' - 1$ items in $S$ strictly beat $u^*$, we have $u^* \succeq a_{\min}$. If $u^* \succ a_{\min}$, then $a_{\min} \in \mathrm{Bot}_{n'-k'}(S)$, so $\widehat{T} \ne \mathrm{Top}_{k'}(S)$ and there exists $b \in \widehat{B} \cap \mathrm{Top}_{k'}(S)$ with $b \succeq u^* \succ a_{\min}$, giving $\Delta_{u^*, a_{\min}} \le \Delta_{b, a_{\min}} \le \epsilon$ by Lemma 2.1(2) and the $\epsilon$-PAC property. Hence $\Delta_{u^*, a_{\min}} \le \epsilon$ in all cases. Now if $\hat{a} \succ u^*$, then $\hat{a} \succ u^* \succeq a_{\min}$ yields $\Delta_{\hat{a}, u^*} \le \Delta_{\hat{a}, a_{\min}} \le \epsilon$; if $u^* \succ \hat{a}$, then $u^* \succ \hat{a} \succeq a_{\min}$ yields $\Delta_{u^*, \hat{a}} \le \Delta_{u^*, a_{\min}} \le \epsilon$. The bound $\Delta_{\hat{b}, v^*} \le \epsilon$ (together with $b_{\max} \succeq v^*$ and $\Delta_{b_{\max}, v^*} \le \epsilon$) follows symmetrically via $P^{\mathrm{rev}}$ (Lemma 2.1(3)).

(2) For $x \in \mathrm{Bot}_{n'-k'}(S) \setminus \{\hat{b}\}$, we have $v^* \succeq x$ and $x \ne \hat{b}$. If $\hat{b} \succ x$, $p_{x, \hat{b}} < 1/2 < 1/2 + \epsilon$; if $x \succ \hat{b}$, then $v^* \succeq x \succ \hat{b}$ implies $\Delta_{x, \hat{b}} \le \Delta_{v^*, \hat{b}} \le \epsilon$, so $p_{x, \hat{b}} \le 1/2 + \epsilon$. The bound for $y \in \mathrm{Top}_{k'}(S) \setminus \{\hat{a}\}$ is symmetric.

(3) If $u \in \mathrm{Top}_{k'}(S)$ has $\Delta_{u, v^*} \ge 4\epsilon$, then $u \in \widehat{B}$ would force $b_{\max} \succeq u \succ v^*$ and $\Delta_{b_{\max}, v^*} \ge 4\epsilon > \epsilon$, contradiction; similarly $\hat{b} \succeq u$ would force $\Delta_{\hat{b}, v^*} \ge 4\epsilon > \epsilon$, contradicting (1). Thus $u \in \widehat{T}$ and $u \succ \hat{b}$. By STI, $\Delta_{u, v^*} \le \Delta_{u, \hat{b}} + \Delta_{\hat{b}, v^*} \le \Delta_{u, \hat{b}} + \epsilon$, so $p_{u, \hat{b}} = \frac{1}{2} + \Delta_{u, \hat{b}} \ge \frac{1}{2} + \Delta_{u, v^*} - \epsilon$.

(4) Follows identically by applying (3) to $P^{\mathrm{rev}}$. $\blacksquare$

---

## 3. Layer 1: Approximate Extreme-Item Selection ($\mathsf{PACBest1}$ and $\mathsf{PACWorst1}$)

**Algorithm $\mathsf{PACBest1}(S, \epsilon, \delta)$** (inputs: nonempty finite $S \subseteq [n]$ of size $m \ge 1$, $\epsilon \in (0, 1/2]$, $\delta \in (0, 1/2)$):
1. Set $S_0 := S$ and $t := 1$.
2. While $|S_{t-1}| > 1$:
   - Set $\epsilon_t := \frac{\epsilon}{5}\left(\frac{4}{5}\right)^{t-1}$, $\delta_t := \frac{\delta}{2^t}$, and $m_t := \left\lceil \frac{1}{2 \epsilon_t^2} \log\left(\frac{2}{\delta_t}\right) \right\rceil$.
   - Order $S_{t-1}$ in increasing label order and partition it into $\lfloor |S_{t-1}|/2 \rfloor$ disjoint pairs, leaving at most one unpaired item.
   - For each pair $(x, y)$, query $(x, y)$ independently $m_t$ times; advance $x$ to $S_t$ if $x$ wins strictly more than $m_t/2$ times, else advance $y$. Advance any unpaired item directly to $S_t$.
   - Increment $t \leftarrow t + 1$.
3. Return the unique item in $S_{t-1}$.

Define $\mathsf{PACWorst1}(S, \epsilon, \delta)$ to be $\mathsf{PACBest1}(S, \epsilon, \delta)$ run with reversed comparisons.

**Lemma 3.1 (Correctness and Deterministic Cost of $\mathsf{PACBest1}$ and $\mathsf{PACWorst1}$).** *Set $C_{\mathrm{best1}} := 391$. For any nonempty $S \subseteq [n]$ of size $m \ge 1$, $\epsilon \in (0, 1/2]$, and $\delta \in (0, 1/2)$, $\mathsf{PACBest1}(S, \epsilon, \delta)$ queries only distinct pairs, uses a deterministic query count satisfying*
$$
\tau_{\mathrm{best1}} \le C_{\mathrm{best1}} (m - 1) \epsilon^{-2} \log(1/\delta),
$$
*and outputs $\hat{b} \in S$ with $\Pr_P(\Delta_{r_1(S), \hat{b}} \le \epsilon) \ge 1 - \delta$, where $r_1(S)$ is the best item of $S$. Symmetrically, $\mathsf{PACWorst1}(S, \epsilon, \delta)$ obeys the same query bound and outputs $\hat{a} \in S$ with $\Pr_P(\Delta_{\hat{a}, r_m(S)} \le \epsilon) \ge 1 - \delta$.*

*Proof.* The case $m = 1$ is trivial ($0$ queries). Assume $m \ge 2$ and let $T \ge 1$ be the number of rounds executed.

*Correctness.* Let $b_t := r_1(S_t)$ for $0 \le t \le T$. Conditioned on $S_{t-1}$, if $b_{t-1}$ gets a bye then $\Delta_{b_{t-1}, b_t} = 0 \le \epsilon_t$. Otherwise $b_{t-1}$ faces some $y \in S_{t-1} \setminus \{b_{t-1}\}$ with $b_{t-1} \succ y$. If $\Delta_{b_{t-1}, y} \le \epsilon_t$, whichever item $w \in \{b_{t-1}, y\}$ advances satisfies $b_{t-1} \succeq b_t \succeq w$, so $\Delta_{b_{t-1}, b_t} \le \Delta_{b_{t-1}, w} \le \epsilon_t$ deterministically. If $\Delta_{b_{t-1}, y} > \epsilon_t$, then $p_{b_{t-1}, y} > \frac{1}{2} + \epsilon_t$. Under either label orientation ($b_{t-1} < y$ or $y < b_{t-1}$, setting $\hat{p}_{b_{t-1}, y} := 1 - \hat{p}_{y, b_{t-1}}$ in the latter case by skew-symmetry), $b_{t-1}$ fails to advance only if $\hat{p}_{b_{t-1}, y} \le 1/2$, which lies inside $\{p_{b_{t-1}, y} - \hat{p}_{b_{t-1}, y} \ge \epsilon_t\}$ and has conditional probability at most $\exp(-2 m_t \epsilon_t^2) \le \delta_t / 2 < \delta_t$ by Hoeffding. Union-bounding over $t = 1, \dots, T$ gives probability at least $1 - \sum_{t=1}^T \delta_t > 1 - \delta$ that $\Delta_{b_{t-1}, b_t} \le \epsilon_t$ for all $t$, whence STI yields $\Delta_{r_1(S), \hat{b}} \le \sum_{t=1}^T \frac{\epsilon}{5}(4/5)^{t-1} < \epsilon$.

*Deterministic query count.* Induction gives $|S_{t-1}| - 1 \le (m - 1)/2^{t-1}$, so round $t$ queries $\lfloor |S_{t-1}|/2 \rfloor \le (m - 1)/2^{t-1}$ pairs. Since $\epsilon \le 1/2$ and $\delta < 1/2$, we have $\epsilon_t \le 1/10$ and $\log(2/\delta_t) > \log 8 > 2$, so $\epsilon_t^{-2}\log(2/\delta_t) > 200$ and
$$
m_t < \frac{101}{200}\epsilon_t^{-2}\log\left(\frac{2}{\delta_t}\right) \le 13 \epsilon^{-2} \left(\frac{25}{16}\right)^{t-1} \log\left(\frac{2}{\delta_t}\right).
$$
Since $\log(1/\delta) > \log 2$, $\log(2/\delta_t) = \log(1/\delta) + (t + 1)\log 2 < (t + 2)\log(1/\delta)$. Summing over $t \ge 1$ with $r := 25/32 < 1$:
$$
\tau_{\mathrm{best1}} \le 13(m - 1)\epsilon^{-2}\log(1/\delta)\sum_{t=1}^\infty \left(\frac{25}{32}\right)^{t-1}(2 + t)
= \frac{19136}{49}(m - 1)\epsilon^{-2}\log(1/\delta) \le 391(m - 1)\epsilon^{-2}\log(1/\delta).
$$
The claim for $\mathsf{PACWorst1}$ follows by Lemma 2.1(3). $\blacksquare$

---

## 4. Layer 2: $(\epsilon, \delta)$-PAC Top-$k$ Selection ($\mathsf{PACTopK}$)

Given $S \subseteq [n]$ of size $m \ge 2$, $1 \le k' \le \lfloor m/2 \rfloor$, $\epsilon \in (0, 1/2]$, and $\delta \in (0, 1/2)$, $\mathsf{PACTopK}(S, k', \epsilon, \delta)$ executes Phase A ($\mathsf{Reduce}$) to shrink $|S|$ to at most $16 k'$, followed by Phase B ($\mathsf{QuickSelectTopK}$) to extract an $(\epsilon/2)$-PAC top-$k'$ subset.

### 4.1 Phase A: Three-Way Random-Pivot Reduction ($\mathsf{Reduce}$)

**Algorithm $\mathsf{Reduce}(S, k', \epsilon, \delta)$:**
1. Initialize $S_0 := S$ and $t := 1$.
2. While $|S_{t-1}| > 16 k'$:
   - Set $\epsilon_t := \frac{\epsilon}{40}\left(\frac{19}{20}\right)^{t-1}$, $\eta_t := \frac{\epsilon_t}{4}$, and $\delta_t := \frac{\delta}{4 \cdot 2^t}$.
   - Repeat for retry index $j = 1, 2, \dots$:
     - Set $\delta_{t, j} := \frac{\delta_t}{2^j}$ and $m_{t, j} := \left\lceil 8 \epsilon_t^{-2} \log\left(\frac{64 k'}{\delta_{t, j}}\right) \right\rceil$.
     - Draw a pivot $p_{t, j}$ uniformly at random from $S_{t-1}$.
     - For each $x \in S_{t-1} \setminus \{p_{t, j}\}$, query $(x, p_{t, j})$ independently $m_{t, j}$ times to obtain empirical win fraction $\hat{p}_{x, p_{t, j}}$.
     - Partition $S_{t-1}$ into $H := \{x \ne p_{t,j} : \hat{p}_{x, p_{t,j}} > \frac{1}{2} + \eta_t\}$, $L := \{x \ne p_{t,j} : \hat{p}_{x, p_{t,j}} < \frac{1}{2} - \eta_t\}$, and $M := S_{t-1} \setminus (H \cup L)$.
     - Let $m_{\mathrm{cur}} := |S_{t-1}|$ and branch into four exhaustive, mutually exclusive cases:
       - **Case 1** ($\frac{1}{4} m_{\mathrm{cur}} \le |H| \le \frac{3}{4} m_{\mathrm{cur}}$): set $S_t := H$ and exit the retry loop.
       - **Case 2** ($|H| < \frac{1}{4} m_{\mathrm{cur}}$ and $\frac{1}{4} m_{\mathrm{cur}} \le |H \cup M| \le \frac{3}{4} m_{\mathrm{cur}}$): set $S_t := H \cup M$ and exit the retry loop.
       - **Case 3** ($|H| < \frac{1}{4} m_{\mathrm{cur}}$ and $|H \cup M| > \frac{3}{4} m_{\mathrm{cur}}$): let $M'$ be the first $\lceil |M|/2 \rceil$ elements of $M$ (in increasing label order), set $S_t := H \cup M'$, and exit the retry loop.
       - **Case 4** ($|H| > \frac{3}{4} m_{\mathrm{cur}}$ or $|H \cup M| < \frac{1}{4} m_{\mathrm{cur}}$): continue to retry $j + 1$.
   - Increment $t \leftarrow t + 1$.
3. Return $S_L := S_{t-1}$.

**Lemma 4.1 (Single-Trial Analysis of $\mathsf{Reduce}$).** *Consider one trial $(t, j)$ on $S_{\mathrm{cur}}$ of size $m_{\mathrm{cur}} > 16 k'$ with $\gamma := \epsilon_t$, $\eta := \gamma/4$, and $\beta := \delta_{t, j}$.*
1. *(Deterministic size shrinkage)* *Whenever Case 1, Case 2, or Case 3 occurs (regardless of comparison outcomes), the returned set $S'$ satisfies $k' < |S'| \le \frac{7}{8} m_{\mathrm{cur}}$.*

*Moreover, conditioned on $S_{\mathrm{cur}}$ and $p = p_{t, j}$, there exists an event $\mathcal{E}_{\mathrm{trial}}(t, j)$ with $\Pr_P(\mathcal{E}_{\mathrm{trial}}(t, j)^c \mid S_{\mathrm{cur}}, p) < \beta$ such that on $\mathcal{E}_{\mathrm{trial}}(t, j)$:*
2. *(Reduction invariant)* *Whenever Case 1, Case 2, or Case 3 occurs,*
   $$
   \forall a \in \mathrm{Top}_{k'}(S'), \ \forall b \in S_{\mathrm{cur}} \setminus S': \qquad b \succ a \implies \Delta_{b, a} \le \gamma.
   $$
3. *(Non-retry on central pivots)* *If the true rank $q := |\{x \in S_{\mathrm{cur}} : x \succeq p\}|$ satisfies $\lceil 3 m_{\mathrm{cur}}/8 \rceil \le q \le \lfloor 5 m_{\mathrm{cur}}/8 \rfloor$, then Case 4 does not occur.*

*Proof.* Set $T^* := \mathrm{Top}_{k'}(S_{\mathrm{cur}})$, $W_+(p) := \{x \in S_{\mathrm{cur}} \setminus \{p\} : x \succ p\}$, $W_-(p) := \{x \in S_{\mathrm{cur}} \setminus \{p\} : p \succ x\}$, $A_{\mathrm{far}}(p) := \{x \in W_+(p) : \Delta_{x, p} > 2\eta\}$, and $B_{\mathrm{far}}(p) := \{x \in W_-(p) : \Delta_{p, x} > 2\eta\}$. Define $\mathcal{E}_{\mathrm{trial}}(t, j) := E_1 \cap E_2 \cap E_3 \cap E_4 \cap E_{5a} \cap E_{5b}$ where:
- $E_1 := \{\forall u \in T^* \cap W_+(p),\ u \notin L\}$;
- $E_2 := \{\forall u \in T^* \cap A_{\mathrm{far}}(p),\ u \in H\}$;
- $E_3 := \{|H \cap W_-(p)| < m_{\mathrm{cur}}/8\}$;
- $E_4 := \{|L \cap W_+(p)| < m_{\mathrm{cur}}/8\}$;
- $E_{5a} := \{|(H \cup M) \cap B_{\mathrm{far}}(p)| < m_{\mathrm{cur}}/8\}$;
- $E_{5b} := \{|M \cap (A_{\mathrm{far}}(p) \cup B_{\mathrm{far}}(p))| < m_{\mathrm{cur}}/8\}$.

By choice of $m_{t, j}$, $\exp(-2 m_{t, j} \eta^2) \le \beta / (64 k')$. Conditioned on $(S_{\mathrm{cur}}, p)$: union bounds over $T^*$ ($|T^*| = k'$) yield $\Pr(E_1^c), \Pr(E_2^c) \le \beta/64$; Markov's inequality on the expected count of misclassified items yields $\Pr(E_3^c), \Pr(E_4^c), \Pr(E_{5a}^c) \le \beta/(8 k') \le \beta/8$ and $\Pr(E_{5b}^c) \le \beta/(4 k') \le \beta/4$. Summing gives $\Pr(\mathcal{E}_{\mathrm{trial}}(t, j)^c \mid S_{\mathrm{cur}}, p) \le \frac{21}{32}\beta < \beta$.

Note $m_{\mathrm{cur}} \ge 17$, so $m_{\mathrm{cur}}/8 > 2 k' > k'$.

- **Case 1 ($S' = H$):** Deterministically $k' < \frac{1}{4} m_{\mathrm{cur}} \le |S'| \le \frac{3}{4} m_{\mathrm{cur}} \le \frac{7}{8} m_{\mathrm{cur}}$. On $\mathcal{E}_{\mathrm{trial}}$, $E_3$ gives $|H \cap W_+(p)| > m_{\mathrm{cur}}/8 > k'$, so every $a \in \mathrm{Top}_{k'}(H)$ has $a \succ p$. Take $b \in S_{\mathrm{cur}} \setminus H$ with $b \succ a \succ p$. If $b \in T^*$, $E_2$ gives $\Delta_{b, p} \le 2\eta$ so $\Delta_{b, a} \le \Delta_{b, p} \le \gamma/2$. If $b \notin T^*$, then $T^* \not\subseteq H$ (else $\mathrm{Top}_{k'}(H) = T^*$ contradicts $u \succ b \succ a$ for all $u \in T^*$), so some $u^* \in T^* \setminus H$ satisfies $u^* \succ b \succ a \succ p$ and $\Delta_{u^*, p} \le 2\eta$ by $E_2$, yielding $\Delta_{b, a} \le \Delta_{u^*, p} \le \gamma/2$.
- **Case 2 ($S' = H \cup M$):** Deterministically $k' < |S'| \le \frac{3}{4} m_{\mathrm{cur}} \le \frac{7}{8} m_{\mathrm{cur}}$. By $E_{5a}$, $|S' \setminus B_{\mathrm{far}}(p)| > m_{\mathrm{cur}}/8 > k'$, and by SST every item outside $B_{\mathrm{far}}(p)$ strictly beats every item in $B_{\mathrm{far}}(p)$, so every $a \in \mathrm{Top}_{k'}(S')$ satisfies $a \notin B_{\mathrm{far}}(p)$. For $b \in S_{\mathrm{cur}} \setminus S' = L$ with $b \succ a$, we must have $p \succ b$ (if $b \succ p$ and $b \in T^*$ this violates $E_1$; if $b \succ p$ and $b \notin T^*$ then $E_1$ forces $T^* \subseteq S'$ and $a \succ b$, contradiction). Thus $p \succ b \succ a$ with $a \notin B_{\mathrm{far}}(p)$, giving $\Delta_{b, a} \le \Delta_{p, a} \le 2\eta = \gamma/2$.
- **Case 3 ($S' = H \cup M'$):** Here $|M| > m_{\mathrm{cur}}/2$, so $2|M| \ge m_{\mathrm{cur}} + 1$, giving $|S'| \ge |M'| = \lceil |M|/2 \rceil > m_{\mathrm{cur}}/4 > k'$, and $8|S'| = 8(|H \cup M| - \lfloor |M|/2 \rfloor) \le 8 m_{\mathrm{cur}} - 2(m_{\mathrm{cur}} - 1) = 6 m_{\mathrm{cur}} + 2 \le 7 m_{\mathrm{cur}}$ (as $m_{\mathrm{cur}} \ge 17$), proving (1). On $\mathcal{E}_{\mathrm{trial}}$, $E_{5b}$ gives $|S' \setminus B_{\mathrm{far}}(p)| \ge |M' \setminus B_{\mathrm{far}}(p)| > m_{\mathrm{cur}}/8 > k'$, so every $a \in \mathrm{Top}_{k'}(S')$ satisfies $a \notin B_{\mathrm{far}}(p)$. For $b \in S_{\mathrm{cur}} \setminus S'$ with $b \succ a$, we have $b \notin H$ and hence $b \notin A_{\mathrm{far}}(p)$ (if $b \in A_{\mathrm{far}}(p) \cap T^*$ this contradicts $E_2$; if $b \in A_{\mathrm{far}}(p) \setminus T^*$, SST and $E_2$ force $T^* \subseteq H \subseteq S'$ and $a \succ b$, contradiction). Comparing $p$ against $b \succ a$ gives $\Delta_{b, a} \le 2\eta$ if $b \succ a \succeq p$ or $p \succeq b \succ a$, and $\Delta_{b, a} \le \Delta_{b, p} + \Delta_{p, a} \le 4\eta = \gamma$ by STI if $b \succ p \succ a$.
- **Part (3):** If $\lceil 3 m_{\mathrm{cur}}/8 \rceil \le q \le \lfloor 5 m_{\mathrm{cur}}/8 \rfloor$, then $E_3$ and $E_4$ give $|H| < \frac{5}{8} m_{\mathrm{cur}} - 1 + \frac{1}{8} m_{\mathrm{cur}} < \frac{3}{4} m_{\mathrm{cur}}$ and $|L| < m_{\mathrm{cur}} - \frac{3}{8} m_{\mathrm{cur}} + \frac{1}{8} m_{\mathrm{cur}} = \frac{3}{4} m_{\mathrm{cur}}$, so $|H \cup M| > \frac{1}{4} m_{\mathrm{cur}}$ and Case 4 does not occur. $\blacksquare$

**Lemma 4.2 (Global Guarantee for $\mathsf{Reduce}$).** *Set $C_A := 98{,}342{,}890$. For any $S \subseteq [n]$ of size $m \ge 2$, $1 \le k' \le \lfloor m/2 \rfloor$, $\epsilon \in (0, 1/2]$, and $\delta \in (0, 1/2)$, let $\mathcal{G}_A$ be the event that every executed trial $(t, j)$ of $\mathsf{Reduce}(S, k', \epsilon, \delta)$ satisfies $\mathcal{E}_{\mathrm{trial}}(t, j)$, and let $\tau_A \in \mathbb{N} \cup \{\infty\}$ be its query count. Then:*
1. $\Pr_P(\mathcal{G}_A^c) \le \delta / 4$.
2. $\mathbb{E}_P[\tau_A \cdot \mathbf{1}_{\mathcal{G}_A}] \le C_A \, m \, \epsilon^{-2} \log(k'/\delta)$.
3. *On $\mathcal{G}_A \cap \{\tau_A < \infty\}$ (which has probability $\ge 1 - \delta/4$), $\mathsf{Reduce}$ outputs $S_L \subseteq S$ satisfying $k' < |S_L| \le \min(m, 16 k')$ (or $S_L = S$ if $m \le 16 k'$), and any $(\epsilon/2)$-PAC top-$k'$ set of $S_L$ is an $\epsilon$-PAC top-$k'$ set of $S$.*

*Proof.* The case $m \le 16 k'$ is trivial. Assume $m > 16 k'$.
(1) Conditioning on the discrete pre-trial transcript $\mathcal{H}_{t, j-1}$ (which is independent of the pre-allocated block $\Xi_{t, j}$), Lemma 4.1 gives $\Pr(\text{trial } (t, j) \text{ executed and } \mathcal{E}_{\mathrm{trial}}(t, j)^c) \le \delta_{t, j}$, so $\Pr_P(\mathcal{G}_A^c) \le \sum_{t, j \ge 1} \delta_{t, j} = \delta / 4$.

(2) Let $F_{t, j} \in \mathcal{H}_{t, j-1}$ be the event that trial $(t, j)$ is executed and all preceding trials satisfied $\mathcal{E}_{\mathrm{trial}}$. For any $m_{\mathrm{cur}} \ge 17$, the number of integers in $[\lceil 3 m_{\mathrm{cur}}/8 \rceil, \lfloor 5 m_{\mathrm{cur}}/8 \rfloor]$ is at least $(m_{\mathrm{cur}} - 3)/4 > m_{\mathrm{cur}}/5$, so by Lemma 4.1(3) induction yields $\Pr_P(F_{t, j}) \le (4/5)^{j-1}$. By deterministic shrinkage (Lemma 4.1(1)), $|S_{t-1}| \le (7/8)^{t-1} m$ whenever phase $t$ is reached. Writing $m_{t, j} = \lceil 12800 \, Y_{t, j} \rceil$ with $Y_{t, j} := \epsilon^{-2} (400/361)^{t-1} \log(256 \cdot 2^{t+j} k'/\delta) > 24 > 1$, we obtain $m_{t, j} < 12801 \, Y_{t, j} < 12801 \epsilon^{-2} (400/361)^{t-1} (9 + t + j) \log(k'/\delta)$. By Tonelli's theorem with $r_A := \frac{7}{8} \cdot \frac{400}{361} = \frac{350}{361} < 1$:
$$
\mathbb{E}_P[\tau_A \cdot \mathbf{1}_{\mathcal{G}_A}]
\le 12801 \, m \epsilon^{-2} \log(k'/\delta) \sum_{t=1}^\infty r_A^{t-1} (70 + 5 t)
= 12801\left(70 \cdot \frac{361}{11} + 5 \cdot \frac{361^2}{121}\right) m \epsilon^{-2} \log(k'/\delta)
\le C_A \, m \epsilon^{-2} \log(k'/\delta).
$$

(3) Every executed trial issues at least $16$ queries, so termination is equivalent to $\tau_A < \infty$; since $\mathbb{E}_P[\tau_A \cdot \mathbf{1}_{\mathcal{G}_A}] < \infty$, $\Pr_P(\mathcal{G}_A \cap \{\tau_A = \infty\}) = 0$. On $\mathcal{G}_A \cap \{\tau_A < \infty\}$, backwards induction via Lemma 2.3 and Lemma 4.1(2) shows that any $(\epsilon/2)$-PAC top-$k'$ set of $S_L$ is an $(\frac{\epsilon}{2} + \sum_{t=1}^L \epsilon_t)$-PAC top-$k'$ set of $S$, and $\sum_{t=1}^L \epsilon_t < \frac{\epsilon}{40} \cdot 20 = \frac{\epsilon}{2}$. $\blacksquare$

### 4.2 Phase B: Three-Way Noisy QuickSelect ($\mathsf{QuickSelectTopK}$) and $\mathsf{PACTopK}$

**Algorithm $\mathsf{QuickSelectTopK}(S_L, k', \epsilon, \delta)$** (inputs: $S_L \subseteq [n]$ with $1 \le k' < |S_L| \le 16 k'$, $\epsilon \in (0, 1/2]$, $\delta \in (0, 1/2)$):
1. Set $U_0 := S_L$, $k_0 := k'$, $A_{\mathrm{acc}} := \emptyset$, $\eta_B := \epsilon/8$, and $s := 1$.
2. While $1 \le k_{s-1} \le |U_{s-1}| - 1$:
   - Set $\delta'_s := \frac{\delta}{4 s^2}$ and $q_s := \left\lceil 32 \epsilon^{-2} \log\left(\frac{2 |U_{s-1}|}{\delta'_s}\right) \right\rceil$.
   - Draw $p_s$ uniformly at random from $U_{s-1}$ and query $(x, p_s)$ independently $q_s$ times for every $x \in U_{s-1} \setminus \{p_s\}$.
   - Partition $U_{s-1}$ into $H_s := \{x \ne p_s : \hat{p}_{x, p_s} > \frac{1}{2} + \eta_B\}$, $L_s := \{x \ne p_s : \hat{p}_{x, p_s} < \frac{1}{2} - \eta_B\}$, and $M_s := U_{s-1} \setminus (H_s \cup L_s)$.
   - **Branch 1** ($|H_s| \ge k_{s-1}$): if $|H_s| = k_{s-1}$, add $H_s$ to $A_{\mathrm{acc}}$ and stop; else set $U_s := H_s$, $k_s := k_{s-1}$.
   - **Branch 2** ($|H_s| < k_{s-1} \le |H_s \cup M_s|$): add $H_s$ and the first $k_{s-1} - |H_s|$ elements of $M_s$ (by label order) to $A_{\mathrm{acc}}$ and stop.
   - **Branch 3** ($|H_s \cup M_s| < k_{s-1}$): add $H_s \cup M_s$ to $A_{\mathrm{acc}}$, set $U_s := L_s$, $k_s := k_{s-1} - |H_s \cup M_s|$.
   - Increment $s \leftarrow s + 1$.
3. Return $\widehat{T} := A_{\mathrm{acc}}$.

Since $p_s \in M_s$, $|U_s| \le |U_{s-1}| - 1$ deterministically, so $\mathsf{QuickSelectTopK}$ terminates in at most $|S_L|$ rounds with $|\widehat{T}| = k'$.

**Lemma 4.3 (Guarantee for $\mathsf{QuickSelectTopK}$).** *Set $C_B := 1848$. Let $n_L := |S_L|$ satisfy $1 \le k' < n_L \le 16 k'$, $\epsilon \in (0, 1/2]$, and $\delta \in (0, 1/2)$. Let $\mathcal{G}_B$ be the event that in every executed round $s$, $|\hat{p}_{x, p_s} - p_{x, p_s}| < \eta_B$ for all $x \in U_{s-1} \setminus \{p_s\}$. Then:*
1. $\Pr_P(\mathcal{G}_B^c) \le \frac{\pi^2}{24}\delta < \frac{1}{2}\delta$.
2. *On $\mathcal{G}_B$, $\widehat{T}$ is an $(\epsilon/2)$-PAC top-$k'$ set of $S_L$.*
3. $\mathbb{E}_P[\tau_B \cdot \mathbf{1}_{\mathcal{G}_B}] \le C_B \, n_L \, \epsilon^{-2} \log(k'/\delta)$.

*Proof.*
(1) Hoeffding and a union bound over $|U_{s-1}| - 1$ items give round-$s$ failure probability at most $\delta'_s = \delta/(4 s^2)$, summing to $\le \frac{\pi^2}{24}\delta < \frac{1}{2}\delta$ (and $\le \frac{7}{16}\delta$ via the rational bound $\sum_{s \ge 1} s^{-2} \le 7/4$ used in `Solution.lean`).

(2) On $\mathcal{G}_B$, every $x \in H_s$ satisfies $x \succ p_s$, every $x \in L_s$ satisfies $p_s \succ x$, and every $x \in M_s \setminus \{p_s\}$ satisfies $\Delta_{x, p_s} < 2\eta_B = \epsilon/4$. For any $a \in \widehat{T}$ and $b \in S_L \setminus \widehat{T}$ with $b \succ a$, consider the unique round $s$ separating $a$ and $b$: necessarily $a \in H_s \cup M_s$ and $b \in M_s \cup L_s$. If $a \in H_s$, then $b \succ a \succ p_s$ forces $b \in M_s \setminus \{p_s\}$ and $\Delta_{b, a} \le \Delta_{b, p_s} < \epsilon/4$; if $b \in L_s$, then $p_s \succ b \succ a$ forces $a \in M_s \setminus \{p_s\}$ and $\Delta_{b, a} \le \Delta_{p_s, a} < \epsilon/4$; if $a, b \in M_s$, STI yields $\Delta_{b, a} \le \Delta_{b, p_s} + \Delta_{p_s, a} < \epsilon/2$.

(3) On the partial good event $\mathcal{G}_{B, s}$, $|U_s| \le \max(q - 1, |U_{s-1}| - q)$ where $q \sim \mathrm{Unif}\{1, \dots, |U_{s-1}|\}$. Averaging over $q$ (both even and odd $|U_{s-1}| \ge 2$) gives $\mathbb{E}[|U_s|\mathbf{1}_{\mathcal{G}_{B, s}} \mid \mathcal{F}_{s-1}] \le \frac{3}{4}|U_{s-1}|\mathbf{1}_{\mathcal{G}_{B, s-1}}$, so $\mathbb{E}[|U_s|\mathbf{1}_{\mathcal{G}_{B, s}}] \le (3/4)^s n_L$. Since $|U_{s-1}| \le 16 k'$, $Y_s := \epsilon^{-2}\log(128 k' s^2/\delta) > 20 > 1$ yields $q_s < 33 Y_s < 33 \epsilon^{-2}(6 + 2s)\log(k'/\delta)$. Summing over $s \ge 1$ gives
$$
\mathbb{E}_P[\tau_B \cdot \mathbf{1}_{\mathcal{G}_B}]
\le 33 n_L \epsilon^{-2} \log(k'/\delta) \sum_{s=1}^\infty \left(\frac{3}{4}\right)^{s-1}(6 + 2s)
= 33(24 + 32) n_L \epsilon^{-2} \log(k'/\delta)
= 1848 \, n_L \epsilon^{-2} \log(k'/\delta). \quad \blacksquare
$$

Combining Lemmas 4.2 and 4.3 immediately yields:

**Proposition 4.4 (Guarantee for $\mathsf{PACTopK}$).** *Set $C_{\mathrm{topk}} := C_A + C_B = 98{,}344{,}738$. For any $S \subseteq [n]$ of size $m \ge 2$, $1 \le k' \le \lfloor m/2 \rfloor$, $\epsilon \in (0, 1/2]$, and $\delta \in (0, 1/2)$, there exists an event $\mathcal{E}_{\mathrm{topk}}$ such that:*
1. $\Pr_P(\mathcal{E}_{\mathrm{topk}}^c) \le \frac{3}{4}\delta < \delta$;
2. *On $\mathcal{E}_{\mathrm{topk}}$, $\mathsf{PACTopK}(S, k', \epsilon, \delta)$ terminates and outputs an $\epsilon$-PAC top-$k'$ set of $S$;*
3. $\mathbb{E}_P[\tau_{\mathrm{topk}} \cdot \mathbf{1}_{\mathcal{E}_{\mathrm{topk}}}] \le C_{\mathrm{topk}} \, m \, \epsilon^{-2} \log(k'/\delta)$.

---

## 5. Layers 3 & 4: Gap-Elimination Round and Base Algorithm $\mathcal{A}$

### 5.1 Single Gap-Elimination Round ($\mathsf{ElimRound}$)

**Algorithm $\mathsf{ElimRound}(S, k', \epsilon, \delta')$** (inputs: $S \subseteq [n]$ of size $m \ge 2$, $1 \le k' \le m - 1$, $\epsilon \in (0, 1/4]$, $\delta' \in (0, 1/2)$):
1. **Symmetry check:** If $k' \le \lfloor m/2 \rfloor$, set $\mathsf{flip} := \mathsf{false}$ and $\tilde{k} := k'$; otherwise set $\mathsf{flip} := \mathsf{true}$ and $\tilde{k} := m - k'$. (Thus $1 \le \tilde{k} \le \min(k', m - k') \le \lfloor m/2 \rfloor$.) If $\mathsf{flip} = \mathsf{true}$, reverse every comparison in Steps 2–6.
2. Run $\widehat{T} \leftarrow \mathsf{PACTopK}(S, \tilde{k}, \epsilon, \delta'/4)$ and set $\widehat{B} := S \setminus \widehat{T}$.
3. Run $\hat{a} \leftarrow \mathsf{PACWorst1}(\widehat{T}, \epsilon, \delta'/4)$ and $\hat{b} \leftarrow \mathsf{PACBest1}(\widehat{B}, \epsilon, \delta'/4)$.
4. Set $m_{\mathrm{test}} := \left\lceil 2 \epsilon^{-2} \log\left(\frac{16 \tilde{k}}{\delta'}\right) \right\rceil$.
5. **Test 1:** For each $x \in \widehat{T}$ (distinct from $\hat{b} \in \widehat{B}$), query $(x, \hat{b})$ independently $m_{\mathrm{test}}$ times and set $U^{\mathrm{new}} := \{x \in \widehat{T} : \hat{p}_{x, \hat{b}} \ge \frac{1}{2} + 2\epsilon\}$.
6. **Test 2:** For each $y \in \widehat{B}$ (distinct from $\hat{a} \in \widehat{T}$), query $(\hat{a}, y)$ independently $m_{\mathrm{test}}$ times and set $V^{\mathrm{new}} := \{y \in \widehat{B} : \hat{p}_{\hat{a}, y} \ge \frac{1}{2} + 2\epsilon\}$.
7. Return $(U^{\mathrm{new}}, V^{\mathrm{new}})$ if $\mathsf{flip} = \mathsf{false}$, or $(V^{\mathrm{new}}, U^{\mathrm{new}})$ if $\mathsf{flip} = \mathsf{true}$.

**Proposition 5.1 (Safety, Per-Item Progress, and Cost of $\mathsf{ElimRound}$).** *Set $C_{\mathrm{round}} := 3 C_{\mathrm{topk}} + 3 C_{\mathrm{best1}} + 15 = 295{,}035{,}402$. Given $S \subseteq [n]$ of size $m \ge 2$, $1 \le k' \le m - 1$, $\epsilon \in (0, 1/4]$, and $\delta' \in (0, 1/2)$, let $S_{\mathrm{top}} := \mathrm{Top}_{k'}(S)$ (worst item $u^*$), $S_{\mathrm{bot}} := \mathrm{Bot}_{m-k'}(S)$ (best item $v^*$), and $\tilde{g}_i := \Delta_{i, v^*}$ for $i \in S_{\mathrm{top}}$ and $\tilde{g}_i := \Delta_{u^*, i}$ for $i \in S_{\mathrm{bot}}$. There exists an event $\mathcal{E}_{\mathrm{round}}$ such that:*
1. $\Pr_P(\mathcal{E}_{\mathrm{round}}^c) \le \frac{13}{16}\delta' < \delta'$.
2. *(Safety)* *On $\mathcal{E}_{\mathrm{round}}$, $\mathsf{ElimRound}$ terminates and returns disjoint sets $A^{\mathrm{new}} \subseteq S_{\mathrm{top}}$ and $R^{\mathrm{new}} \subseteq S_{\mathrm{bot}}$.*
3. *(Good-event cost)* $\mathbb{E}_P[\tau_{\mathrm{round}} \cdot \mathbf{1}_{\mathcal{E}_{\mathrm{round}}}] \le C_{\mathrm{round}} \, m \, \epsilon^{-2} \log(\tilde{k}/\delta')$.
4. *(Per-item elimination)* *For every $i \in S$ with $\tilde{g}_i \ge 4\epsilon$,*
   $$
   \Pr_P\bigl(\mathcal{E}_{\mathrm{round}} \cap \{i \notin A^{\mathrm{new}} \cup R^{\mathrm{new}}\}\bigr)
   \le \exp\bigl(-2 m_{\mathrm{test}} (\tilde{g}_i - 3\epsilon)^2\bigr).
   $$

*Proof.* By outcome reversal (Lemma 2.1(3)), assume without loss of generality that $\mathsf{flip} = \mathsf{false}$ and $\tilde{k} = k' \le \lfloor m/2 \rfloor$. Let $\mathcal{E}_{\mathrm{anc}} := \mathcal{E}_{\mathrm{topk}} \cap \mathcal{E}_{\hat{a}} \cap \mathcal{E}_{\hat{b}}$ (declaring $\mathcal{E}_{\hat{a}}, \mathcal{E}_{\hat{b}}$ empty on $\mathcal{E}_{\mathrm{topk}}^c$). By Proposition 4.4(1) and Lemma 3.1, $\Pr_P(\mathcal{E}_{\mathrm{anc}}^c) \le \frac{3}{16}\delta' + \frac{1}{4}\delta' + \frac{1}{4}\delta' = \frac{11}{16}\delta'$.

Conditioned on Steps 2–3 under $\mathcal{E}_{\mathrm{anc}}$, every $x \in \widehat{T} \cap S_{\mathrm{bot}}$ satisfies $x \ne \hat{b}$ and every $y \in \widehat{B} \cap S_{\mathrm{top}}$ satisfies $y \ne \hat{a}$, so Lemma 2.4(2) yields $p_{x, \hat{b}} \le \frac{1}{2} + \epsilon$ and $p_{\hat{a}, y} \le \frac{1}{2} + \epsilon$. By Hoeffding, each false acceptance or false rejection occurs with probability at most $\exp(-2 m_{\mathrm{test}}\epsilon^2) \le (\delta'/(16\tilde{k}))^4 \le \delta'/(16\tilde{k})$. Crucially, **both** $|\widehat{T} \cap S_{\mathrm{bot}}| \le |\widehat{T}| = \tilde{k}$ and $|\widehat{B} \cap S_{\mathrm{top}}| \le |S_{\mathrm{top}}| = \tilde{k}$ have size at most $\tilde{k}$, so union-bounding Test 1 and Test 2 adds at most $\delta'/16 + \delta'/16 = \delta'/8$, yielding $\Pr_P(\mathcal{E}_{\mathrm{round}}^c) \le \frac{13}{16}\delta' < \delta'$ and proving (1)–(2).

For (3), using $\log(4/\delta') < 3\log(\tilde{k}/\delta')$, $Y_{\mathrm{test}} := \epsilon^{-2}\log(16\tilde{k}/\delta') > 48 > 1$ (giving $m_{\mathrm{test}} < 3 Y_{\mathrm{test}} < 15\epsilon^{-2}\log(\tilde{k}/\delta')$), Proposition 4.4(3), and Lemma 3.1 gives $\mathbb{E}_P[\tau_{\mathrm{round}} \cdot \mathbf{1}_{\mathcal{E}_{\mathrm{round}}}] \le (3 C_{\mathrm{topk}} + 3 C_{\mathrm{best1}} + 15) m \epsilon^{-2} \log(\tilde{k}/\delta')$.

For (4), fix $i \in S$ with $\tilde{g}_i \ge 4\epsilon$. Under $\mathcal{E}_{\mathrm{anc}}$, Lemma 2.4(3)–(4) places $i \in \widehat{T}$ with $p_{i, \hat{b}} \ge \frac{1}{2} + \tilde{g}_i - \epsilon$ (if $i \in S_{\mathrm{top}}$) or $i \in \widehat{B}$ with $p_{\hat{a}, i} \ge \frac{1}{2} + \tilde{g}_i - \epsilon$ (if $i \in S_{\mathrm{bot}}$). Failing to exceed $\frac{1}{2} + 2\epsilon$ therefore deviates by at least $\tilde{g}_i - 3\epsilon > 0$, occurring with conditional probability at most $\exp(-2 m_{\mathrm{test}}(\tilde{g}_i - 3\epsilon)^2)$ by Hoeffding. $\blacksquare$

### 5.2 Base Algorithm $\mathcal{A}(n, k, \delta')$

**Algorithm $\mathcal{A}(n, k, \delta')$** (inputs: $n \ge 2$, $1 \le k \le \lfloor n/2 \rfloor$, $\delta' \in (0, 1/2)$):
1. Initialize $A_0 := \emptyset$, $R_0 := \emptyset$, $S_0 := [n]$, $k_1 := k$.
2. For round $r = 1, 2, \dots$:
   - If $k_r = 0$, stop and output $A_{r-1}$; if $k_r = |S_{r-1}|$, stop and output $A_{r-1} \cup S_{r-1}$.
   - Otherwise ($1 \le k_r \le |S_{r-1}| - 1$), run $(A^{\mathrm{new}}_r, R^{\mathrm{new}}_r) \leftarrow \mathsf{ElimRound}(S_{r-1}, k_r, \epsilon_r, \delta_r)$ with $\epsilon_r := 2^{-(r+1)}$ and $\delta_r := \frac{\delta'}{2 r^2}$.
   - Update $A_r := A_{r-1} \cup A^{\mathrm{new}}_r$, $R_r := R_{r-1} \cup R^{\mathrm{new}}_r$, $S_r := S_{r-1} \setminus (A^{\mathrm{new}}_r \cup R^{\mathrm{new}}_r)$, $k_{r+1} := k - |A_r|$.
   - Safety guard: if $k_{r+1} < 0$ or $k_{r+1} > |S_r|$, stop and output $\{1, \dots, k\}$.

**Theorem 5.2 (Good-Event Guarantee for Base Algorithm $\mathcal{A}$).** *Set $C_0 := 448 \, C_{\mathrm{round}} = 132{,}175{,}860{,}096$. For every $n \ge 2$, $1 \le k \le \lfloor n/2 \rfloor$, $\delta' \in (0, 1/2)$, and admissible matrix $P$, there exists an event $\mathcal{E}_{\mathrm{safe}}$ such that:*
1. $\Pr_P(\mathcal{E}_{\mathrm{safe}}^c) < \delta'$ *(explicitly $\le \frac{91}{128}\delta'$ using $\sum_{r \ge 1} r^{-2} \le 7/4$, or $\le \frac{13\pi^2}{192}\delta'$).*
2. *On $\mathcal{E}_{\mathrm{safe}}$, $\mathcal{A}$ terminates almost surely and outputs $\widehat{U} = S^*$.*
3. *The good-event expected query count satisfies*
   $$
   \mathbb{E}_P\bigl[\tau_{\mathcal{A}} \cdot \mathbf{1}_{\mathcal{E}_{\mathrm{safe}}}\bigr]
   \le C_0 \sum_{i=1}^n g_i^{-2} \left[\log(k/\delta') + \log\log(e^e / g_i)\right].
   $$

*Proof.* Define $\mathcal{E}_{\mathrm{safe}} := \bigcap_{r=1}^\infty \mathcal{E}_r$, where $\mathcal{E}_r$ holds iff either $\mathcal{A}$ halted before round $r$ or round $r$ satisfies $\mathcal{E}_{\mathrm{round}, r}$. Induction via Proposition 5.1(2) preserves $A_{r-1} \subseteq S^*$ and $R_{r-1} \subseteq B^*$ on $\mathcal{E}_{\le r-1}$, so the safety guard never fires and any halting output on $\mathcal{E}_{\mathrm{safe}}$ equals $S^*$. Summing Proposition 5.1(1) gives $\Pr_P(\mathcal{E}_{\mathrm{safe}}^c) \le \sum_{r=1}^\infty \frac{13}{16} \frac{\delta'}{2 r^2} \le \frac{91}{128}\delta' < \delta'$.

For (3), let $q_{i, r} := \Pr_P(\mathcal{E}_{\le r-1} \cap \{\text{round } r \text{ reached}\} \cap \{i \in S_{r-1}\})$. Since $\tilde{k}_r \le k_r \le k$, Tonelli's theorem and Proposition 5.1(3) yield
$$
\mathbb{E}_P[\tau_{\mathcal{A}} \cdot \mathbf{1}_{\mathcal{E}_{\mathrm{safe}}}]
\le C_{\mathrm{round}} \sum_{i=1}^n \sum_{r=1}^\infty \epsilon_r^{-2} \log\left(\frac{k}{\delta_r}\right) q_{i, r}.
$$
Fix $i \in [n]$ and set $r_i := \lceil \log_2(2/g_i) \rceil \ge 2$. Then $4\epsilon_{r_i} \le g_i$, $\epsilon_{r_i}^{-2} = 4^{r_i + 1} < 64 g_i^{-2}$, and $\log r_i < \log 2 + L_i$ where $L_i := \log\log(e^e/g_i) > 1$. For $r = r_i + t$ ($t \ge 1$), set $s := r - 1 \ge r_i$. On $\mathcal{E}_{\le s-1}$, Lemma 2.1(4) gives active gap $\tilde{g}_i^{(s)} \ge g_i \ge 4 \cdot 2^{t-1} \epsilon_s$, so $\tilde{g}_i^{(s)} - 3\epsilon_s \ge 2^{t-1} \epsilon_s$. Since $m_{\mathrm{test}, s} > 2\epsilon_s^{-2}\log 16$, Proposition 5.1(4) gives
$$
q_{i, r_i + t} \le \exp\bigl(-4 \cdot 4^{t-1}\log 16\bigr) = 16^{-4^t} \le 16^{-t}.
$$
Setting $D' := \log(k/\delta') > \log 2$, splitting the sum at $r_i$, and using $4^{r_i + t + 1} 16^{-t} = 4^{r_i + 1} 4^{-t}$ gives
$$
\sum_{r=1}^\infty 4^{r+1} (D' + \log 2 + 2\log r) q_{i, r}
\le 4^{r_i + 1}\left[\frac{5}{3}(4 D' + 2 L_i) + \frac{8}{9} L_i\right]
< 7 \cdot 4^{r_i + 1}(D' + L_i)
< 448 \, g_i^{-2}(D' + L_i).
$$
Multiplying by $C_{\mathrm{round}}$ and summing over $i$ proves (3), which also implies $\tau_{\mathcal{A}} < \infty$ almost surely on $\mathcal{E}_{\mathrm{safe}}$ since every executed round issues at least one query. $\blacksquare$

---

## 6. Layer 5: Iterated-Logarithm Convexity, Wrapper $\mathcal{M}$, and Proof of the Main Theorem

**Lemma 6.1 (Iterated-Logarithm Convexity Bound).** *Let $n \ge 2$, $x_1, \dots, x_n \ge 4$, and $D \ge \log 2$. Set*
$$
H := \sum_{i=1}^n x_i, \qquad
L := \sum_{i=1}^n x_i \left[D + \log\log\bigl(e^e \sqrt{x_i}\bigr)\right], \qquad
u := \frac{L}{4 n D}.
$$
*Then $u > 1$ and $H \log\log(e^e u) \le 4 L$.*

*Proof.* Since $x_i \ge 4$, $\log\log(e^e\sqrt{x_i}) \ge \log(e + \log 2) > 1$, so $L > 4 n(D + 1) > 4 n D$, proving $u > 1$. Moreover, $\log(e^e z) = e + \log z \le 2(e + \frac{1}{2}\log z) = 2\log(e^e\sqrt{z})$ gives $\log\log(e^e z) \le 2\log\log(e^e\sqrt{z})$ for $z \ge 4$, hence $\sum_{i=1}^n x_i \log\log(e^e x_i) \le 2 L$.

Define $\phi(z) := z \log\log(e^e z)$ on $[1, \infty)$. Its derivatives are
$$
\phi'(z) = \log\log(e^e z) + \frac{1}{\log(e^e z)}, \qquad
\phi''(z) = \frac{\log(e^e z) - 1}{z (\log(e^e z))^2} > 0 \qquad (\forall z \ge 1),
$$
so $\phi$ is strictly convex on $[1, \infty)$. Jensen's inequality at $\bar{x} := H/n \ge 4$ yields $H\log\log(e^e H/n) = n\phi(\bar{x}) \le \sum_i \phi(x_i) \le 2 L$.
- **Case 1 ($u \le (H/n)^2$):** $\log(e^e u) \le 2\log(e^e H/n)$, so $\log\log(e^e u) \le 2\log\log(e^e H/n)$ and $H\log\log(e^e u) \le 2 H\log\log(e^e H/n) \le 4 L$.
- **Case 2 ($u > (H/n)^2$):** Then $H/n < \sqrt{u}$, so $L/H = 4 D u / (H/n) > 4(\log 2)\sqrt{u}$. Meanwhile, $\log y \le y/e$ and $\log u < \sqrt{u}$ give $\log\log(e^e u) \le 1 + \frac{\log u}{e} < (1 + 1/e)\sqrt{u} < 2\sqrt{u}$, whence $H\log\log(e^e u) < 2 H\sqrt{u} < \frac{2}{4\log 2} L < L < 4 L$. $\blacksquare$

### 6.1 Final Algorithm $\mathcal{M}(n, k, \delta)$

**Algorithm $\mathcal{M}(n, k, \delta)$** (inputs: $n \ge 2$, $1 \le k \le \lfloor n/2 \rfloor$, $\delta \in (0, 1/2)$):
1. Set $D := \log(k/\delta)$ and $B_1 := \lceil 32 C_0 \, n \, (D + 2) \rceil$, where $C_0 = 132{,}175{,}860{,}096$.
2. For phase $m = 1, 2, 3, \dots$:
   - Set $B_m := 2^{m-1} B_1$ and $\delta_m := \frac{\delta}{4 m^2} \in (0, 1/8)$.
   - Execute a fresh independent run $\mathcal{A}_m$ of $\mathcal{A}(n, k, \delta_m)$ capped at $B_m$ queries:
     - If $\mathcal{A}_m$ terminates and outputs $\widehat{U}_m$ using at most $B_m$ queries, stop and output $\widehat{U} := \widehat{U}_m$.
     - Otherwise (if $\mathcal{A}_m$ attempts a $(B_m + 1)$-th query), abort $\mathcal{A}_m$ immediately after its $B_m$-th query and proceed to phase $m + 1$.

### 6.2 Proof of the Main Theorem

Fix $n \ge 2$, $1 \le k \le \lfloor n/2 \rfloor$, $\delta \in (0, 1/2)$, and an admissible matrix $P$. Couple $\mathcal{M}$ to mutually independent executions $\mathcal{A}_1, \mathcal{A}_2, \dots$ with query counts $\tau_{\mathcal{A}, m}$ and good events $\mathcal{E}_{\mathrm{safe}, m}$, and let $Z_m := \mathbf{1}\{\tau_{\mathcal{A}, m} > B_m\}$. Set
$$
H := \sum_{i=1}^n g_i^{-2}, \qquad
D := \log(k/\delta), \qquad
L := \sum_{i=1}^n g_i^{-2}\left[D + \log\log(e^e/g_i)\right], \qquad
u := \frac{L}{4 n D}.
$$
Applying Lemma 6.1 to $x_i := g_i^{-2} \ge 4$ yields $u > 1$ and $H\log\log(e^e u) \le 4 L$; also $(1 + \log 2) H < L$. By Theorem 5.2(3), $\mathbb{E}_P[\tau_{\mathcal{A}, m}\mathbf{1}_{\mathcal{E}_{\mathrm{safe}, m}}] \le C_0(L + H\log(4 m^2)) =: T_m$.

**Step 1 (Threshold phase $m_1$):** Set $m_1 := \lceil \log_2 u \rceil + 5 \ge 6$. Since $m_1 - 1 \ge \log_2 u + 4$ and $B_1 \ge 32 C_0 n D$, we have $B_{m_1} = 2^{m_1 - 1} B_1 \ge 128 C_0 L$. Conversely, $m_1 < \frac{\log u}{\log 2} + 6 < 5\log(e^e u)$ yields $\log(4 m_1^2) < \log(100) + 2\log\log(e^e u) < 5 + 2\log\log(e^e u)$, so
$$
8 T_{m_1} < 8 C_0 (L + 5 H + 8 L) < 112 C_0 L < 128 C_0 L \le B_{m_1}.
$$
Moreover, since $D > 2/3$ implies $D + 2 < 4 D$, $B_1 \le 129 C_0 n D$, whence $B_{m_1} < 32 u B_1 \le 1032 C_0 L$.

**Step 2 (Persistence):** For every $m \ge 1$, $T_{m+1} - T_m \le C_0 H \log 4 < C_0 L \le T_m$, so $T_{m+1} < 2 T_m$. Since $B_{m+1} = 2 B_m$, induction yields $B_m \ge 8 T_m$ for all $m \ge m_1$.

**Step 3 (Almost-sure termination and correctness):** For every $m \ge m_1$, Markov's inequality and Theorem 5.2(1) give
$$
\Pr_P(Z_m = 1) \le \Pr_P(\mathcal{E}_{\mathrm{safe}, m}^c) + \frac{T_m}{B_m} < \frac{1}{8} + \frac{1}{8} = \frac{1}{4}.
$$
By independence of $\{Z_j\}$, for every $t \ge 1$, $\Pr_P(\mathcal{M} \text{ reaches phase } m_1 + t) \le 4^{-t}$, so $\Pr_P(\tau = \infty) = 0$. Any wrong output during phase $m$ requires $\mathcal{E}_{\mathrm{safe}, m}^c$, so
$$
\Pr_P(\widehat{U} \ne S^*) \le \sum_{m=1}^\infty \Pr_P(\mathcal{E}_{\mathrm{safe}, m}^c) \le \sum_{m=1}^\infty \frac{\delta}{4 m^2} \le \frac{7}{16}\delta < \delta,
$$
proving $\Pr_P(\widehat{U} = S^*) \ge 1 - \delta$.

**Step 4 (Unconditional expected cost):** Since phase $m$ uses at most $B_m$ queries deterministically, Tonelli's theorem gives
$$
\mathbb{E}_P[\tau]
\le \sum_{m=1}^{m_1} B_m + \sum_{t=1}^\infty B_{m_1 + t} \cdot 4^{-t}
< 2 B_{m_1} + B_{m_1} = 3 B_{m_1}
< 3096 \, C_0 \, L
= C \sum_{i=1}^n g_i^{-2}\left[\log(k/\delta) + \log\log(e^e/g_i)\right],
$$
with $C = 3096 \, C_0 = 409{,}216{,}462{,}857{,}216$. $\blacksquare$

---

## 7. Explicit Certified Constant Table

| Layer / Component | Symbol | Explicit Value | Certified Guarantee |
| --- | --- | --- | --- |
| $\mathsf{PACBest1}$ / $\mathsf{PACWorst1}$ | $C_{\mathrm{best1}}$ | $391$ | Deterministic $\le C_{\mathrm{best1}}(m-1)\epsilon^{-2}\log(1/\delta)$ |
| Phase A ($\mathsf{Reduce}$) | $C_A$ | $98{,}342{,}890$ | $\mathbb{E}[\tau_A \mathbf{1}_{\mathcal{G}_A}] \le C_A m \epsilon^{-2} \log(k'/\delta)$ |
| Phase B ($\mathsf{QuickSelectTopK}$) | $C_B$ | $1{,}848$ | $\mathbb{E}[\tau_B \mathbf{1}_{\mathcal{G}_B}] \le C_B n_L \epsilon^{-2} \log(k'/\delta)$ |
| $\mathsf{PACTopK}$ | $C_{\mathrm{topk}}$ | $98{,}344{,}738$ | $\mathbb{E}[\tau_{\mathrm{topk}} \mathbf{1}_{\mathcal{E}_{\mathrm{topk}}}] \le C_{\mathrm{topk}} m \epsilon^{-2} \log(k'/\delta)$ |
| $\mathsf{ElimRound}$ | $C_{\mathrm{round}}$ | $295{,}035{,}402$ | $\mathbb{E}[\tau_{\mathrm{round}} \mathbf{1}_{\mathcal{E}_{\mathrm{round}}}] \le C_{\mathrm{round}} m \epsilon^{-2} \log(\tilde{k}/\delta')$ |
| Base Algorithm $\mathcal{A}$ | $C_0$ | $132{,}175{,}860{,}096$ | $\mathbb{E}[\tau_{\mathcal{A}} \mathbf{1}_{\mathcal{E}_{\mathrm{safe}}}] \le C_0 \sum_i g_i^{-2}[\log(k/\delta') + \log\log(e^e/g_i)]$ |
| Wrapper $\mathcal{M}$ | $C$ | $409{,}216{,}462{,}857{,}216$ | Unconditional $\mathbb{E}_P[\tau] \le C \sum_i g_i^{-2}[\log(k/\delta) + \log\log(e^e/g_i)]$ |
