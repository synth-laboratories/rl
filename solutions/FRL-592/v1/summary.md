# Can adaptive preference queries make the confidence cost depend on shortlist size?

**Yes.** There exist a single sequential randomized comparison algorithm $\mathcal{M}(n, k, \delta)$ and an explicit universal positive constant $C$ (certified as $C = 409{,}216{,}462{,}857{,}216$) such that for every pool size $n \ge 2$, shortlist size $1 \le k \le \lfloor n/2 \rfloor$, error tolerance $\delta \in (0, 1/2)$, and comparison matrix $P$ satisfying Strong Stochastic Transitivity (SST) and the Stochastic Triangle Inequality (STI), $\mathcal{M}$ queries only distinct item pairs, terminates almost surely, and satisfies both
$$
\Pr_P\bigl(\widehat{U} = \{r_1, \dots, r_k\}\bigr) \ge 1 - \delta, \qquad
\mathbb{E}_P[\tau] \le C \sum_{i=1}^n g_i^{-2} \left[\log(k/\delta) + \log\log(e^e / g_i)\right],
$$
where $\mathbb{E}_P[\tau]$ is the **unconditional** expected query count over all comparison outcomes and internal randomization (including runs that output an incorrect set).

This resolves in the affirmative the open conjecture posed by Ren, Liu, and Shroff (ICML 2020, Section 4.3, Remark (i))—tightening the confidence factor for exact top-$k$ selection under SST and STI from $\log(n/\delta)$ to $\log(k/\delta)$ while upgrading the sample-complexity bound from a conditional high-probability guarantee to an unconditional expectation.

## How the proof eliminates both $\log n$ and the failure-event tail

Two distinct bottlenecks blocked prior algorithms such as `SEEKS` (Ren, Liu, and Shroff 2020):

1. **Removing $\log(n/\delta)$ without knowing the gaps:**
   - First, a self-contained $(\epsilon, \delta)$-PAC top-$k$ subroutine ($\mathsf{PACTopK}$) achieves good-event expected cost $O(m \epsilon^{-2} \log(k'/\delta))$. Whenever the active set exceeds $16k'$, a three-way random-pivot partition ($\mathsf{Reduce}$) replaces union bounds over all $m$ items by union bounds over only the $k'$ top items combined with Markov's inequality on the number of misclassified non-top items. Even when the middle band around the pivot contains more than half the items, deterministic pigeonhole halving cuts the active set by at least $7/8$ while preserving the $\epsilon$-PAC composition invariant. Once at most $16k'$ items remain, $\log(|S|/\delta) = O(\log(k'/\delta))$, so noisy three-way QuickSelect finishes with zero error accumulation across rounds.
   - Second, each gap-elimination round $r$ (precision $\epsilon_r = 2^{-(r+1)}$, error budget $\delta_r = \delta'/(2r^2)$) flips comparison outcomes whenever the remaining shortlist target $k_r$ exceeds $|S_{r-1}|/2$, ensuring the effective target size satisfies $\tilde{k}_r = \min(k_r, |S_{r-1}| - k_r) \le k$. Using $\mathsf{PACTopK}$ and knockout extreme-item finders ($\mathsf{PACWorst1}$, $\mathsf{PACBest1}$), it builds two boundary anchors $\hat{a}_r$ and $\hat{b}_r$ within $\epsilon_r$ of the active rank-$\tilde{k}_r$ and rank-$(\tilde{k}_r + 1)$ items. Testing the candidate top set $\widehat{T}_r$ against $\hat{b}_r$ and the complement $\widehat{B}_r$ against $\hat{a}_r$ requires union bounds **strictly over sets of size at most $\tilde{k}_r \le k$** for safety (zero false acceptances and zero false rejections), while elimination progress for every item $i$ with gap $g_i \ge 4\epsilon_r$ is controlled individually in expectation via $q_{i, r_i + t} \le 16^{-t}$—never taking a union bound over the $n - k$ bottom items.

2. **Converting a good-event bound into an unconditional expectation:**
   - On its $\delta'$-probability failure event, any stand-alone elimination algorithm risks an arbitrarily large or infinite query count—for instance when two items on the same side of the top-$k$ boundary have pairwise gap $\eta \to 0^+$ while every boundary gap $g_i$ stays bounded away from $0$.
   - Wrapping the base algorithm $\mathcal{A}$ in independent doubling-budget phases $B_m = 2^{m-1} B_1$ with error tolerances $\delta_m = \delta/(4m^2)$ eliminates this tail completely. The subtle hazard is that $\log(1/\delta_m) \approx \log(1/\delta) + 2\log m$ could inject an unwanted $H \log\log n$ term. A dedicated convexity inequality (Lemma 7.1)—applied to the strictly convex function $\phi(z) = z \log\log(e^e z)$ on $[1, \infty)$—proves that for $H = \sum_i g_i^{-2}$, $D = \log(k/\delta)$, $L = \sum_i g_i^{-2}[D + \log\log(e^e/g_i)]$, and $u = L/(4nD)$, one always has $H\log\log(e^e u) \le 4L$. Hence the budget overtakes $8$ times the good-event expectation by phase $m_1 = \lceil \log_2 u \rceil + 5$ at cost $B_{m_1} < 1032 C_0 L$, after which independent phases abort with probability at most $1/4$, forcing almost-sure termination and unconditional $\mathbb{E}_P[\tau] \le 3 B_{m_1} \le 3096 C_0 L$.

## Comparison with prior work

| Result | Comparison model | Exact top-$k$? | Confidence dependence | Cost guarantee |
| --- | --- | --- | --- | --- |
| Ren, Liu, & Shroff (ICML 2020, `SEEBS`) | SST + STI | $k = 1$ only | $\log(1/\delta) + \log\log(1/g_i)$ | Conditioned on subroutine success |
| Ren, Liu, & Shroff (ICML 2020, `SEEKS`) | SST + STI | General $k$ | $\log(n/\delta) + \log\log(1/g_i)$ | Conditioned on subroutine success |
| Wagde & Saha (NeurIPS OPT 2025) | Monotone aggregate bandit | General $k$ | $\log(n/\delta)$ | High probability |
| Goldberger & Rudi (ICML 2026) | Bounded latent utilities | General $k$ | Asymptotic $\delta \to 0$ ($T^*(P)\log(1/\delta)$) | Fixed instance as $\delta \to 0$ |
| **This work (`Solution.lean`, certified)** | **SST + STI** | **All $1 \le k \le \lfloor n/2 \rfloor$** | **$\log(k/\delta) + \log\log(e^e/g_i)$** | **Unconditional $\mathbb{E}_P[\tau]$, uniform in $(n, k, \delta, P)$** |

The entire five-layer algorithm and proof—from exact operational semantics over `PMF (Option (ℕ × Finset (Fin n)))` with $\tau(\text{nontermination}) = \infty$ to the convexity lemma and final theorem—are formalized and machine-checked in Lean 4.24.0 + Mathlib with only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
