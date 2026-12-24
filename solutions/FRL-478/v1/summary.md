# Can randomization halve worst-case expert mistakes to within a square-root error?

**No.** No single finite constant $C \in \mathbb{R}$ makes the inequality
$$M(n, k) \le \frac{1}{2} M_D(n, k) + C\sqrt{M_D(n, k)}$$
hold uniformly over all integers $n \ge 2$ and $k \ge 0$.

Instead, when the number of experts $n$ is fixed and the mistake budget $k$ is taken sufficiently large, the normalized gap between $M(n, k)$ and $\frac{1}{2} M_D(n, k)$ grows unboundedly with $n$:
$$\sup_{k \ge 0} \frac{M(n, k) - \frac{1}{2} M_D(n, k)}{\sqrt{M_D(n, k)}} = \Omega(\sqrt{\ln n}).$$
Explicitly, for every $C \in \mathbb{R}$, taking $C_+ = \max(C, 0)$, $A = \lceil 8 C_+ \rceil + 4$, $n = 1 + \lceil 3 \ln 2 \cdot \exp(2(A + 1)^2) \rceil$, $m = \max(4(A + 1), 2^n)$, and $k = m^2$ yields an explicit counterexample violating the inequality, and for every $n \ge 2^{130}$ there exists $k \ge 0$ with $\big(M(n, k) - \frac{1}{2} M_D(n, k)\big) / \sqrt{M_D(n, k)} \ge \frac{1}{64}\sqrt{\ln n}$.

## Why deterministic alternation collapses below Binomial Weights while randomization does not

Filmus, Hanneke, Mehalel, and Moran (Theorem 2.6) proved $M(n, k) \le \frac{1}{2} D(n, k) + O(\sqrt{D(n, k)})$, where $D(n, k)$ is the Binomial Weights deterministic upper bound, and Corollary 2.7 shows $M(n, k) = (\frac{1}{2} + o(1)) M_D(n, k)$ as $n + k \to \infty$. The question asks whether $D(n, k)$ can be replaced by the **actual** deterministic optimum $M_D(n, k)$ in the square-root error bound.

The answer is **No** because $M_D(n, k)$ and $D(n, k)$ separate by $\Theta(\sqrt{k \ln n})$ in the fixed-$n$, large-$k$ regime ($k \gg 4^n$):

1. **Deterministic collapse ($M_D(n, k) \le 2k + 2^{n-1} - 1$).** A deterministic learner only ever suffers a mistake when the adversary sets $y_t = 1 - p_t$. Grouping the $2^n$ binary advice vectors into $2^{n-1}$ complement pairs $\{x, \mathbf{1} - x\}$, a learner can predict unanimously on $\{0^n, 1^n\}$ and maintain one alternation bit per non-unanimous pair, flipping it only on learner-mistake rounds. Every two learner mistakes in the same complement class force **every** expert to make one mistake, crushing $M_D(n, k)$ down to $2k + 2^{n-1} - 1 = 2k + O_n(1)$ and wiping out the $\sqrt{k \ln n}$ term of $D(n, k)$.
2. **Randomized preservation ($M(n, k) \ge k + \Omega(\sqrt{k \ln n})$).** Against any probability-valued learner, an oblivious adversary drawing i.i.d. uniform advice $x_t \in \{0, 1\}^n$ and i.i.d. uniform labels $y_t \in \{0, 1\}$ inflicts expected loss **exact $1/2$ per round** regardless of $p_t \in [0, 1]$ (proved via a single-bit label-flip involution). Stopping at the first round $\tau$ when all $n$ experts have reached $k$ mistakes guarantees pathwise admissibility while yielding expected loss $\frac{1}{2}\mathbb{E}[\tau]$. Because $\tau$ is the maximum of $n$ independent negative-binomial hitting times of mean $2k$ and standard deviation $\sqrt{2k}$, randomization still pays $M(n, k) \ge \frac{1}{2}\mathbb{E}[\tau] = k + \Theta(\sqrt{k \ln n})$.

## Separation across expert counts at $k = 1000$

Even at moderate budgets such as $k = 1000$, the uniform stopped-game lower bound $\frac{1}{2}\mathbb{E}[\tau] \le M(n, k)$ tracks $\frac{1}{2} D(n, k) = k + \Theta(\sqrt{k \ln n})$ as $n$ grows, whereas for any fixed $n$ the complement-paired bound $M_D(n, k) \le 2k + 2^{n-1} - 1$ freezes the additive overhead at a constant in $k$:

| Experts $n$ | Budget $k$ | Binomial Weights $D(n, k)$ | Sharp deterministic bound $2k + 2^{n-1} - 1$ | Randomized lower bound $\frac{1}{2}\mathbb{E}[\tau]$ | Excess $\big(\frac{1}{2}\mathbb{E}[\tau] - k\big)/\sqrt{2k}$ |
| --- | --- | --- | --- | --- | --- |
| $2$ | $1000$ | $2001$ | $2001$ (exact) | $1012.614$ | $+0.2821$ |
| $3$ | $1000$ | $2020$ | $2003$ ($M_D = 2001$) | $1018.989$ | $+0.4246$ |
| $4$ | $1000$ | $2031$ | $2007$ | $1023.152$ | $+0.5177$ |
| $100$ | $1000$ | $2107$ | $2k + O_n(1)$ | $1057.436$ | $+1.2843$ |
| $1000$ | $1000$ | $2144$ | $2k + O_n(1)$ | $1074.890$ | $+1.6746$ |
| $10000$ | $1000$ | $2174$ | $2k + O_n(1)$ | $1089.616$ | $+2.0039$ |

For every fixed $n$, letting $k \to \infty$ washes out the $O_n(1)$ deterministic overhead while preserving the $\Theta(\sqrt{k \ln n})$ randomized excess, driving $\big(M(n, k) - \frac{1}{2} M_D(n, k)\big) / \sqrt{M_D(n, k)} \to \Omega(\sqrt{\ln n})$.

This disproof is fully compatible with all prior progress (`FRL-478-E1`–`E4`): `E1` compares $M(n, k)$ to $D(n, k)$ rather than $M_D(n, k)$; `E2` allows a relative error $o(1)$ (here $O(\sqrt{(\ln n)/k}) \to 0$); and `E3`–`E4` hold for fixed $k$ and sufficiently large $n \ge n_0(k)$, the opposite asymptotic regime from $k \gg 4^n$.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
