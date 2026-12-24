# Sharp Minimax High-Probability $\ell_p$ Estimation with Multiple Noisy Judges on a Budget

Let $K \ge 1$ queries be evaluated by $J \ge 1$ judges with known positive prices $c = (c_1, \dots, c_J) \in (0, \infty)^J$ and known positive variance array $\sigma^2 = (\sigma_{kj}^2) \in (0, R^2 / 8]^{K \times J}$ for bounded score distributions on $[0, R]$ ($R > 0$). Under a shared pathwise budget $B > 0$, we establish the sharp two-sided minimax characterization of the high-probability $\ell_p$ estimation radius $Q_{p, \delta}(B, \sigma, c, R)$ from [FRL-560](statement.md) uniformly over all $K, J \ge 1$, $p \in [1, \infty]$, $\delta \in (0, 1/4]$, $R > 0$, costs $c$, and variances $\sigma^2$, throughout an explicit nonempty large-budget range $(\star)$ free of any $R/\sigma_{kj}$ penalty.

All results in Sections 1–4 are formally certified in Lean 4.24.0 in [`Solution.lean`](Solution.lean) using standard axioms only; see [the correspondence audit](review/scope.md). Section 5 presents supplementary boundary and sharpness observations outside the formal certificate.

---

## 1. Problem Setup and Main Result

For each query $k \in [K] := \{1, \dots, K\}$ and judge $j \in [J] := \{1, \dots, J\}$, let $P_{kj}$ be a probability law supported on $[0, R]$ with common query mean $\mathbb{E}[P_{kj}] = s_k(P)$ and exact variance $\mathrm{Var}(P_{kj}) = \sigma_{kj}^2$. Let $\mathcal{P}(\sigma, R)$ denote the class of all such collections $P = (P_{kj})$. An admissible algorithm $\mathcal{A}$ receives $(K, J, R, c, \sigma^2, B, p, \delta)$, adaptively and possibly randomly chooses query–judge pairs $(k_t, j_t)$ receiving conditionally independent draws from $P_{k_t j_t}$, obeys the **pathwise budget constraint** $\sum_{t=1}^\tau c_{j_t} \le B$ on every sample path (with integer counts $N_{kj} \in \mathbb{Z}_{\ge 0}$ and deterministic step horizon $T_{\max} := \lfloor B / c_{\min} \rfloor$, where $c_{\min} := \min_j c_j > 0$), and outputs a measurable estimate $\widehat{s} \in \mathbb{R}^K$. The minimax high-probability $\ell_p$ radius is
$$
Q_{p, \delta}(B, \sigma, c, R)
:= \inf_{\mathcal{A}:\,\mathrm{cost} \le B}\;
\inf\!\left\{r \ge 0 : \sup_{P \in \mathcal{P}(\sigma, R)} \Pr_{P, \mathcal{A}}\!\left(\|\widehat{s} - s(P)\|_p > r\right) \le \delta\right\}.
$$

For each query $k \in [K]$, define the **minimum cost–variance product**, a cheapest optimal judge, and its price:
$$
w_k := \min_{j \in [J]} c_j \sigma_{kj}^2 > 0, \qquad
j^*(k) \in \arg\min\{c_j : j \in [J],\; c_j \sigma_{kj}^2 = w_k\}, \qquad
c_k^* := c_{j^*(k)} > 0.
$$
Fix any permutation $\pi$ of $[K]$ sorting $w$ in nonincreasing order: $w_{(1)} \ge w_{(2)} \ge \dots \ge w_{(K)} > 0$, where $w_{(r)} := w_{\pi(r)}$. Define $\lambda_r(p) := \min(p, \log(er))$ for $1 \le p < \infty$ and $\lambda_r(\infty) := \log(er)$. Define the **expectation functional** $\mathcal{E}_p(w)$ and the **confidence functional** $\mathcal{C}_p(w)$ by
$$
\mathcal{E}_p(w) :=
\begin{cases}
\displaystyle \left(\sum_{r=1}^K \big(w_{(r)} \min(p, \log(er))\big)^{\frac{p}{p+2}}\right)^{\frac{p+2}{2p}}, & 1 \le p < \infty, \\[12pt]
\displaystyle \left(\sum_{r=1}^K w_{(r)} \log(er)\right)^{1/2}, & p = \infty,
\end{cases}
$$
$$
\mathcal{C}_p(w) := \|\sqrt{w}\|_{\min(p, 2)} =
\begin{cases}
\displaystyle \left(\sum_{k=1}^K w_k^{p/2}\right)^{1/p}, & 1 \le p \le 2, \\[12pt]
\displaystyle \left(\sum_{k=1}^K w_k\right)^{1/2}, & 2 < p \le \infty,
\end{cases}
$$
and the combined minimax scale
$$
\Psi_{p, \delta}(B, w) := \frac{\mathcal{E}_p(w) + \sqrt{\log(1/\delta)}\,\mathcal{C}_p(w)}{\sqrt{B}}.
$$
Note that $\mathcal{E}_p(w)$ and $\Psi_{p, \delta}(B, w)$ are invariant to the choice of antitone sorting permutation $\pi$ whenever $w$ has ties.

**Theorem 1 (Sharp Minimax High-Probability $\ell_p$ Estimation Radius).** *Let $C_0 := 520$, $c_{\mathrm{lo}} := \frac{1}{1500}$, and $C_{\mathrm{hi}} := 5600$. For every $K, J \in \mathbb{N}_+$, $p \in [1, \infty]$, $\delta \in (0, 1/4]$, $R > 0$, $c \in (0, \infty)^J$, $\sigma^2 \in (0, R^2/8]^{K \times J}$, every antitone sorting permutation $\pi$ of $w$, and every budget $B$ satisfying*
$$
B \;\ge\; C_0 \sum_{r=1}^K c_{\pi(r)}^* \Big(\min(p, \log(er)) + \log(1/\delta)\Big),
\tag{$\star$}
$$
*we have*
$$
c_{\mathrm{lo}}\,\Psi_{p, \delta}(B, w)
\;\le\;
Q_{p, \delta}(B, \sigma, c, R)
\;\le\;
C_{\mathrm{hi}}\,\Psi_{p, \delta}(B, w).
$$

**Structural consequences.** Throughout $(\star)$, the minimax radius depends on $(c, \sigma^2)$ **solely through the query-wise minimum cost–variance product** $w_k = \min_j c_j \sigma_{kj}^2$; confidence enters **additively** as $\sqrt{\log(1/\delta)/B}\,\|\sqrt{w}\|_{\min(p, 2)}$ (distinct from $\mathcal{E}_p(w)$ for $1 \le p < \infty$ and saturating at $\|\sqrt{w}\|_2$ for $p \ge 2$); and robustification removes all $R/\sigma_{kj}$ dependence from the large-budget threshold $(\star)$.

---

## 2. Preliminaries and Notation

For any odd integer $M = 2h + 1$, let $\mathrm{Med}(y_1, \dots, y_M)$ be the unique $(h + 1)$-th smallest coordinate of $(y_1, \dots, y_M)$. Then $\mathrm{Med}(y_1, \dots, y_M) \le r$ if and only if $|\{b \in [M] : y_b > r\}| \le h$, and $\mathrm{Med}$ is equivariant under negation and constant shifts.

For $p \in [1, \infty]$, define the Hölder dual exponent $p^* \in [1, \infty]$ by $1/p + 1/p^* = 1$, the coordinate-restricted dual unit ball $B_{p^*}(S) := \{u \in \mathbb{R}^K : \mathrm{supp}(u) \subseteq S,\; \|u\|_{p^*} \le 1\}$ for $S \subseteq [K]$, and the **weak-variance exponent**
$$
q(p) := \begin{cases} \dfrac{2p}{2 - p}, & 1 \le p < 2, \\[8pt] \infty, & 2 \le p \le \infty. \end{cases}
$$
For $1 \le m \le K$, define the sorted head $H := \{\pi(1), \dots, \pi(m)\}$ and tail $T := \{\pi(m + 1), \dots, \pi(K)\}$, together with the slice functionals (retaining original sorted indices $r$):
$$
\mathcal{E}_\infty^{(H)}(w) := \left(\sum_{r=1}^m w_{(r)} \log(er)\right)^{1/2},
\qquad
\mathcal{E}_p^{(H)}(w) := \left(\sum_{r=1}^m \big(w_{(r)} \lambda_r(p)\big)^{\frac{p}{p+2}}\right)^{\frac{p+2}{2p}},
$$
$$
\mathcal{E}_p^{(T)}(w) := \sqrt{p}\left(\sum_{r=m+1}^K w_{(r)}^{\frac{p}{p+2}}\right)^{\frac{p+2}{2p}}.
$$
When $m = \min(K, \lfloor e^p \rfloor)$, every tail index $r > m$ satisfies $\log(er) > p$ so $\lambda_r(p) = p$, giving the exact decomposition $\mathcal{E}_p(w)^{\frac{2p}{p+2}} = \mathcal{E}_p^{(H)}(w)^{\frac{2p}{p+2}} + \mathcal{E}_p^{(T)}(w)^{\frac{2p}{p+2}}$.

---

## 3. Matching Upper Bound ($Q_{p, \delta} \le 5600\,\Psi_{p, \delta}$)

Every upper-bound algorithm below is non-adaptive (querying only judge $j^*(k)$ a deterministic integer number $n_k$ of times with $\sum_k c_k^* n_k \le B$, and using a deterministic two-stage split of those $n_k$ draws when $2 < p < \infty$).

### Lemma U1 (Weak-Variance Norm Bound)
*For every $p \in [1, \infty]$, every $S \subseteq [K]$, every $a \in \mathbb{R}^K$, and every $u \in B_{p^*}(S)$,*
$$
\left(\sum_{k \in S} u_k^2 a_k^2\right)^{1/2} \;\le\; \|a\|_{q(p),\, S}
$$
*(with equality upon taking the supremum over $u \in B_{p^*}(S)$).*

*Proof.* For $p \ge 2$, $p^* \in [1, 2]$, so $\|u\|_2 \le \|u\|_{p^*} \le 1$ and $\sum_{k \in S} u_k^2 a_k^2 \le \|a\|_{\infty, S}^2$. For $p = 1$, $p^* = \infty$ and $|u_k| \le 1$, so $\sum_{k \in S} u_k^2 a_k^2 \le \sum_{k \in S} a_k^2 = \|a\|_{2, S}^2$. For $1 < p < 2$, $r := p^*/2 = \frac{p}{2(p-1)} > 1$ has conjugate $r^* = \frac{p}{2-p} = q(p)/2$; Hölder's inequality gives $\sum_{k \in S} u_k^2 a_k^2 \le (\sum_{k \in S} |u_k|^{p^*})^{1/r} (\sum_{k \in S} |a_k|^{q(p)})^{1/r^*} \le \|a\|_{q(p), S}^2$. $\square$

### Lemma U2 (Finite-Net Lugosi–Mendelson Median-of-Means Estimator)
*Let $S \subseteq [K]$ be nonempty, $p \in [1, \infty)$, $R > 0$, $\delta' \in (0, 1/4]$, and $\varepsilon > 0$. Set $h := \lceil 16 \log(1/\delta') \rceil$ and $M := 2h + 1$. Let $Z_1, \dots, Z_M \in [0, R]^S$ be i.i.d. random vectors with coordinatewise independent entries, common mean $\mu \in [0, R]^S$, and coordinate variances $\mathrm{Var}(Z_{b, k}) \le \nu_k^2$ ($k \in S$). Fix a deterministic finite $\varepsilon$-net $\mathcal{N}_\varepsilon \subset [0, R]^S$ in $\|\cdot\|_{p, S}$, define*
$$
G(x) := \sup_{u \in B_{p^*}(S)} \mathrm{Med}_{b \in [M]} \langle u, Z_b - x \rangle,
$$
*and let $\widehat{\mu}$ be the first minimizer of $G$ over $\mathcal{N}_\varepsilon$. Then $\widehat{\mu}$ is Borel-measurable, and with probability at least $1 - \delta'$,*
$$
\|\widehat{\mu} - \mu\|_{p, S}
\;\le\; 16\,\|\nu\|_{q(p),\, S} \;+\; 64\,\mathbb{E}\!\left[\left\|\frac{1}{M}\sum_{b=1}^M \varepsilon_b (Z_b - \mu)\right\|_{p, S}\right] \;+\; \varepsilon,
$$
*where $\varepsilon_1, \dots, \varepsilon_M \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Unif}(\{-1, +1\})$ are independent of $(Z_1, \dots, Z_M)$.*

*Proof.* Because $B_{p^*}(S)$ is separable (countable dense subset $B_{p^*}(S) \cap \mathbb{Q}^S$) and $u \mapsto \mathrm{Med}_b \langle u, Z_b - x \rangle$ is continuous, $G(x)$ is Borel-measurable and $1$-Lipschitz in $\|\cdot\|_{p, S}$, and $\widehat{\mu}$ is Borel-measurable. Choosing $x_0 \in \mathcal{N}_\varepsilon$ with $\|x_0 - \mu\|_{p, S} \le \varepsilon$ gives $G(\widehat{\mu}) \le G(x_0) \le G(\mu) + \varepsilon$.

On the event $\{G(\mu) \le r\}$ ($r \ge 0$), pick $u^* \in B_{p^*}(S)$ attaining $\langle u^*, \widehat{\mu} - \mu \rangle = \|\widehat{\mu} - \mu\|_{p, S}$. Then at least $h + 1$ blocks satisfy $\langle u^*, Z_b - \mu \rangle \le r$, and applying $G(\widehat{\mu}) \le r + \varepsilon$ to $-u^*$ shows at least $h + 1$ blocks satisfy $\langle u^*, \widehat{\mu} - Z_b \rangle \le r + \varepsilon$. Since $2(h + 1) = M + 1 > M$, some block $b^*$ satisfies both inequalities, giving $\|\widehat{\mu} - \mu\|_{p, S} \le 2r + \varepsilon$.

Set $r := 8\|\nu\|_{q(p), S} + 32\,\mathbb{E}[\|\frac{1}{M}\sum_{b=1}^M \varepsilon_b (Z_b - \mu)\|_{p, S}]$. (If $r = 0$, then $\nu_k = 0$ on $S$, so $Z_b = \mu$ a.s. and $G(\mu) = 0 = r$ a.s.) For $r > 0$, define the $(2/r)$-Lipschitz ramp $\phi(t) := \min(1, \max(0, 2t/r - 1))$ satisfying $\mathbf{1}\{t > r\} \le \phi(t) \le \mathbf{1}\{t > r/2\}$, and set $W := \sup_{u \in B_{p^*}(S)} \sum_{b=1}^M \phi(\langle u, Z_b - \mu \rangle)$. Notice $W \le h \implies G(\mu) \le r$.

1. *Bounded differences (McDiarmid):* Changing one vector $Z_b$ alters $W$ by at most $1$, so with probability at least $1 - \delta'$, $W \le \mathbb{E}[W] + \sqrt{\frac{M}{2}\log(1/\delta')} < \mathbb{E}[W] + \frac{M}{8}$ (as $M > 32\log(1/\delta')$).
2. *Expectation bound:* Decompose $\mathbb{E}[W] \le I_1 + I_2$, where
   $$
   I_1 := \sup_{u \in B_{p^*}(S)} \sum_{b=1}^M \mathbb{E}[\phi(\langle u, Z_b - \mu \rangle)],
   \qquad
   I_2 := \mathbb{E}\!\left[\sup_{u \in B_{p^*}(S)} \sum_{b=1}^M \big(\phi(\langle u, Z_b - \mu \rangle) - \mathbb{E}[\phi(\langle u, Z_b - \mu \rangle)]\big)\right].
   $$
   By Chebyshev's inequality and Lemma U1, each summand in $I_1$ is at most $\Pr(\langle u, Z_b - \mu \rangle > r/2) \le 4\|\nu\|_{q(p), S}^2 / r^2 \le 1/16$, so $I_1 \le M / 16$. For $I_2$, Rademacher symmetrization gives
   $$
   I_2 \;\le\; 2\,\mathbb{E}_{Z, \varepsilon}\!\left[\sup_{u \in B_{p^*}(S)} \sum_{b=1}^M \varepsilon_b\,\phi(\langle u, Z_b - \mu \rangle)\right].
   $$
   We apply one-sided Rademacher contraction for any $L$-Lipschitz $\phi : \mathbb{R} \to \mathbb{R}$ and bounded $T \subset \mathbb{R}^M$: by induction on $b$, for any $f : T \to \mathbb{R}$ and $t, t' \in T$,
   - if $t_b \ge t'_b$, then $\phi(t_b) - \phi(t'_b) \le L(t_b - t'_b)$, so $(f(t) + \phi(t_b)) + (f(t') - \phi(t'_b)) \le (f(t) + L t_b) + (f(t') - L t'_b)$;
   - if $t_b < t'_b$, then $\phi(t_b) - \phi(t'_b) \le L(t'_b - t_b)$, so $(f(t) + \phi(t_b)) + (f(t') - \phi(t'_b)) \le (f(t') + L t'_b) + (f(t) - L t_b)$.

   In both cases the sum is at most $\sup_s(f(s) + L s_b) + \sup_{s'}(f(s') - L s'_b)$; taking $\sup_{t, t' \in T}$ and dividing by $2$ yields $\mathbb{E}_\varepsilon[\sup_{t \in T} \sum_b \varepsilon_b \phi(t_b)] \le L\,\mathbb{E}_\varepsilon[\sup_{t \in T} \sum_b \varepsilon_b t_b]$. Applying this conditionally on $Z$ with $L = 2/r$ gives
   $$
   I_2 \;\le\; \frac{4M}{r}\,\mathbb{E}\!\left[\left\|\frac{1}{M}\sum_{b=1}^M \varepsilon_b (Z_b - \mu)\right\|_{p, S}\right] \;\le\; \frac{M}{8}.
   $$

Combining all three terms gives $W \le (\frac{1}{16} + \frac{1}{8} + \frac{1}{8}) M = \frac{5}{16} M \le \frac{M - 1}{2} = h$ (since $M > 45 > 8/3$) on the high-probability event, so $\|\widehat{\mu} - \mu\|_{p, S} \le 2r + \varepsilon$. $\square$

### Lemma U3 (Gamma Factorial Bound)
*For every real $x \ge 1$, $\Gamma(x + 1) \le x^x$.*

*Proof.* By log-convexity of $\Gamma$ on $(0, \infty)$ with $\log\Gamma(2) = 0$ and $\log\Gamma(3) = \log 2$, for $x \in [1, 2]$ we have $\log\Gamma(x + 1) \le (x - 1)\log 2 \le x\log x$ (since $g(x) := x\log x - (x - 1)\log 2$ has $g(1) = 0$ and $g'(x) = \log x + 1 - \log 2 > 0$). Induction on $n \in \mathbb{N}$ via $\Gamma(x + 2) = (x + 1)\Gamma(x + 1) \le (x + 1) x^x \le (x + 1)^{x + 1}$ extends the bound to all $x \ge 1$. $\square$

### Lemma U4 (Coordinatewise Median-of-Means on Head $H$)
*Let $1 \le m \le K$, $H = \{\pi(1), \dots, \pi(m)\}$, $\delta \in (0, 1/4]$, $\delta_H \in [\delta/2, 1]$, and $B_H^{\mathrm{opt}} > 0$. For each $r \in [m]$ (writing $k = \pi(r)$), define the odd block count $M_r := 2\lceil 4\log(4r^2 / \delta_H) \rceil + 1$, fractional budget $b_k^H := B_H^{\mathrm{opt}} \frac{M_r w_k}{\sum_{i=1}^m M_i w_{(i)}}$, and integer sample count $n_k := M_r g_k$ with $g_k := 1 + \lfloor b_k^H / (M_r c_k^*) \rfloor$ drawn from judge $j^*(k)$. Letting $\widehat{s}_k$ be the median of the $M_r$ disjoint block means of size $g_k$:*
1. $\sum_{k \in H} c_k^* n_k \le \sum_{r=1}^m c_{\pi(r)}^* M_r + B_H^{\mathrm{opt}}$ and $c_k^* n_k > b_k^H$ for all $k \in H$;
2. $M_r \le 16\log(er) + 20\log(1/\delta)$ for every $r \in [m]$;
3. *With probability at least $1 - \delta_H$,*
   $$
   \max_{k \in H} |\widehat{s}_k - s_k|
   \;\le\; \frac{2}{\sqrt{B_H^{\mathrm{opt}}}}\left(4\,\mathcal{E}_\infty^{(H)}(w) + \sqrt{20\log(1/\delta)}\left(\sum_{k \in H} w_k\right)^{1/2}\right).
   $$

*Proof.* (1) follows from $x < 1 + \lfloor x \rfloor \le 1 + x$. For (2), $\delta_H \ge \delta/2$ and $\delta \le 1/4$ imply $\log(4r^2/\delta_H) \le \log(8r^2/\delta) \le 2\log(er) - 2 + 2.5\log(1/\delta)$, so $M_r < 16\log(er) + 20\log(1/\delta)$. For (3), each block mean on $k = \pi(r)$ has variance $v_k = \frac{M_r w_k}{c_k^* n_k} \le \frac{1}{B_H^{\mathrm{opt}}}\sum_{i=1}^m M_i w_{(i)} =: V_H$. Setting $r_H := 2\sqrt{V_H}$, Chebyshev gives block failure probability $\le 1/4$, so Hoeffding on $\mathrm{Bin}(M_r, 1/4)$ gives $\Pr(|\widehat{s}_k - s_k| > r_H) \le \exp(-M_r / 8) \le \frac{\delta_H}{4 r^2}$. Summing over $r \ge 1$ yields failure probability $\le \frac{\pi^2}{24}\delta_H < \delta_H$, and substituting (2) bounds $r_H$. $\square$

### Proof of the Upper Bound Across All $p \in [1, \infty]$

Assume $(\star)$ holds with $C_0 = 520$.

**Case 1 ($1 \le p \le 2$).** Set $M := 2\lceil 16\log(1/\delta) \rceil + 1 \le 35\log(1/\delta)$. Baseline cost $B^{\mathrm{base}} := M\sum_k c_k^* \le \frac{35}{520} B < B/2$. Allocate $b_k^{(1)} := \frac{B}{4} \frac{w_k^{p/(p+2)}}{\sum_r w_r^{p/(p+2)}}$ and $b_k^{(2)} := \frac{B}{4}\frac{w_k^{p/2}}{\sum_r w_r^{p/2}}$, and take $n_k := M m_k$ draws from $j^*(k)$ where $m_k := 1 + \lfloor (b_k^{(1)} + b_k^{(2)}) / (M c_k^*) \rfloor$. Total cost is $\le B^{\mathrm{base}} + B/2 \le B$, and $a_k := \sqrt{w_k / (c_k^* n_k)}$ satisfies $\|a\|_p \le \frac{2}{\sqrt{B}}\mathcal{E}_p(w)$ and $\|a\|_{q(p)} \le \frac{2}{\sqrt{B}}\mathcal{C}_p(w)$. Form $M$ block means $Z_{b, k}$ with variances $M a_k^2$ and apply Lemma U2 on $S = [K]$ with $\delta' = \delta$ and $\varepsilon = 0.01\,\Psi_{p, \delta}(B, w)$. For $V_k := \frac{1}{M}\sum_{b=1}^M \varepsilon_b(Z_{b, k} - s_k)$, $\mathbb{E}[V_k^2] = a_k^2$, so Jensen ($p \le 2$) gives $\mathbb{E}[\|V\|_p] \le \|a\|_p$, yielding $\|\widehat{s} - s\|_p \le (32\sqrt{35} + 0.01)\,\Psi_{p, \delta}(B, w) < 190\,\Psi_{p, \delta}(B, w)$ with probability $\ge 1 - \delta$.

**Case 2 ($p = \infty$).** Apply Lemma U4 with $H = [K]$, $\delta_H = \delta$, and $B_H^{\mathrm{opt}} = B/2$. Baseline cost is $\le \frac{20}{520} B < B/2$, total cost $\le B$, and with probability $\ge 1 - \delta$, $\|\widehat{s} - s\|_\infty \le 2\sqrt{2}\frac{4\mathcal{E}_\infty(w) + \sqrt{20\log(1/\delta)}\mathcal{C}_\infty(w)}{\sqrt{B}} < 14\,\Psi_{\infty, \delta}(B, w)$.

**Case 3 ($2 < p < \infty$).** Set $m := \min(K, \lfloor e^p \rfloor)$, $H = \{\pi(1), \dots, \pi(m)\}$, and $T = \{\pi(m + 1), \dots, \pi(K)\}$. For every $r \le m$, $\log(er) \le p + 1 \le \frac{3}{2} p$, so $\log(er) \le \frac{3}{2}\lambda_r(p)$ and $M_r \le 24\lambda_r(p) + 20\log(1/\delta)$, while $m^{1/p} \le e$ and $\mathcal{E}_\infty^{(H)}(w) \le \sqrt{3/2}\,\mathcal{E}_p(w)$.

- *Subcase 3a ($T = \emptyset$, i.e., $K \le e^p$):* Lemma U4 on $H = [K]$ with $\delta_H = \delta$ and $B_H^{\mathrm{opt}} = B/2$ uses cost $\le B$ and gives $\|\widehat{s} - s\|_p \le m^{1/p}\|\widehat{s} - s\|_\infty < 38\,\Psi_{p, \delta}(B, w)$.
- *Subcase 3b ($T \neq \emptyset$, i.e., $K > e^p$):* Every $r > m$ has $\lambda_r(p) = p$. Set $q := \max(p, \log(4/\delta)) \le 2(p + \log(1/\delta))$ and $N_{\min} := \lceil 128 q \rceil \le 257(p + \log(1/\delta))$. With $\delta_H := \delta/2$, the combined head/tail baseline cost satisfies $B^{\mathrm{base}} \le \frac{257}{520} B < B/2$. Allocate three budgets of $B/6$:
  - On $H$: Lemma U4 with $\delta_H = \delta/2$ and $B_H^{\mathrm{opt}} = B/6$ achieves $\|\widehat{s}_H - s_H\|_p \le e\|\widehat{s}_H - s_H\|_\infty < 66\,\Psi_{p, \delta}(B, w)$ with probability $\ge 1 - \delta/2$.
  - On $T$: allocate $b_k^{T, 1} := \frac{B}{6}\frac{w_k^{p/(p+2)}}{\sum_{i \in T} w_i^{p/(p+2)}}$, $b_k^{T, 2} := \frac{B}{6}\frac{w_k}{\sum_{i \in T} w_i}$, and $n_k := N_{\min} + \lfloor (b_k^{T, 1} + b_k^{T, 2}) / c_k^* \rfloor$ draws from $j^*(k)$. Total cost is $\le B$, and $a_k := \sqrt{w_k/(c_k^* n_k)} = \sigma_{k, j^*(k)} / \sqrt{n_k}$ satisfies $\sqrt{p}\|a_T\|_p \le \sqrt{6/B}\,\mathcal{E}_p(w)$ and $\|a_T\|_\infty \le \sqrt{6/B}\,\mathcal{C}_p(w)$.
  - Split $n_k$ into $n_{k, 1} := \lfloor n_k / 2 \rfloor$ (Stage 1) and $n_{k, 2} := \lceil n_k / 2 \rceil$ (Stage 2), with clipping threshold $\tau_k := \sigma_{k, j^*(k)}\sqrt{n_k / p} = \frac{n_k}{\sqrt{p}} a_k$.
  - *Stage 1 (Pilot MoM and $L_q$-Minkowski bias control):* Let $L := 2\lceil 2q \rceil + 1 \in [4q + 1, 5.1q]$ and let $\tilde{s}_k \in [0, R]$ be the median of $L$ disjoint block means of size $\lfloor n_{k, 1}/L \rfloor \ge n_k / (6L)$. Chebyshev + binomial counting yields $\Pr(|\tilde{s}_k - s_k| > t) \le \big(\frac{24 L \sigma_{k, j^*(k)}^2}{n_k t^2}\big)^{L/2}$ for all $t > 0$. For $W_k := |\tilde{s}_k - s_k|\mathbf{1}_{\{|\tilde{s}_k - s_k| > \tau_k\}}$, integrating the layercake identity over $t \ge \tau_k$ (using $L - q > 3q$, $n_k \ge 128 q$, $L \le 5.1q$) gives $(\mathbb{E}[W_k^q])^{1/q} \le 0.02\sqrt{p}\,a_k$. Since $q / p \ge 1$, Minkowski's inequality in $L_{q/p}$ and Markov's inequality at order $q \ge \log(4/\delta)$ yield $\Pr(\|W_T\|_p > 0.06\sqrt{p}\|a_T\|_p) \le 3^{-q} < \delta/4$, **without any union bound over $|T|$**.
  - *Stage 2 (Clipped Lugosi–Mendelson):* Conditioned on $\tilde{s}_T$, clip every Stage-2 draw $X_{k, i} \in [0, R]$ to $Y_{k, i} := \mathrm{clip}(X_{k, i}, \tilde{s}_k - 2\tau_k, \tilde{s}_k + 2\tau_k) \in [0, R]$ with conditional mean $\mu_k(\tilde{s}) \in [0, R]$. Pointwise, $|Y_{k, i} - \mu_k(\tilde{s})| \le 4\tau_k$, $\mathrm{Var}(Y_{k, i} \mid \tilde{s}) \le \sigma_{k, j^*(k)}^2$, and $|\mu_k(\tilde{s}) - s_k| \le \sqrt{p}\,a_k + 3 W_k$ (so $\|\mu(\tilde{s})_T - s_T\|_p \le 1.18\sqrt{p}\|a_T\|_p$ on the Stage-1 good event). Partition Stage 2 into $M := 2\lceil 16\log(4/\delta) \rceil + 1 \le 67\log(1/\delta)$ blocks of size $m_k := \lfloor n_{k, 2}/M \rfloor$ with $N_k := M m_k \ge n_k / 4$. Conditioned on $(\tilde{s}, \varepsilon)$, Bernstein's inequality plus Lemma U3 ($\Gamma(p/2 + 1) \le (p/2)^{p/2}$ and $\Gamma(p + 1) \le p^p$ for $p > 2$) yield the uniform bound $\mathbb{E}[\|V_T\|_p \mid \tilde{s}] \le 35\sqrt{p}\|a_T\|_p$ for **every** $\tilde{s} \in [0, R]^T$. Applying Lemma U2 conditionally on $\tilde{s}$ with $\delta' = \delta/4$ and $\varepsilon = 0.01\,\Psi_{p, \delta}(B, w)$ and integrating over $\tilde{s}$ gives $\|\widehat{s}_T - \mu(\tilde{s})_T\|_p \le 32\sqrt{M}\|a_T\|_\infty + 2240\sqrt{p}\|a_T\|_p + 0.01\,\Psi_{p, \delta}(B, w)$ with probability $\ge 1 - \delta/4$. Union-bounding the three events ($\delta/2 + \delta/4 + \delta/4 = \delta$) and applying the triangle inequality gives
    $$
    \|\widehat{s} - s\|_p \;\le\; \Big(66 + (1.18 + 2240)\sqrt{6} + 0.01\Big)\Psi_{p, \delta}(B, w) \;<\; 5600\,\Psi_{p, \delta}(B, w). \qquad \square
    $$

---

## 4. Matching Adaptive Lower Bound ($Q_{p, \delta} \ge \frac{1}{1500}\,\Psi_{p, \delta}$)

Every lower bound below holds against **all** adaptive, randomized algorithms with pathwise cost $\le B$.

### Lemma L1 (Symmetric Bernoulli-Shift Family)
*For $R > 0$, $\sigma^2 \in (0, R^2/8]$, and $\Delta \in [0, R/\sqrt{2}]$, set $d := \sqrt{\Delta^2 + 4\sigma^2}$, $q := \frac{1}{2}(1 - \Delta / d)$, $m_0 := \frac{R - d}{2}$, $m_1 := \frac{R + d}{2}$, and*
$$
P^{(-1)} := (1 - q)\delta_{m_0} + q\delta_{m_1}, \qquad P^{(+1)} := q\delta_{m_0} + (1 - q)\delta_{m_1}.
$$
*Then $0 \le m_0 < m_1 \le R$, $q \in (0, 1/2]$, $\mathbb{E}[P^{(\pm 1)}] = \frac{R}{2} \pm \frac{\Delta}{2}$, $\mathrm{Var}(P^{(\pm 1)}) = \sigma^2$, and with $\ell := \log\frac{1-q}{q}$, $\mu := (1 - 2q)\ell = \mathrm{KL}(P^{(+1)} \| P^{(-1)})$, and $v := 4q(1 - q)\ell^2$, we have uniformly in $\Delta / \sigma$:*
$$
\mu \;\le\; \frac{\Delta^2}{2\sigma^2}, \qquad v \;\le\; \frac{\Delta^2}{\sigma^2}.
$$

*Proof.* Since $d^2 = \Delta^2 + 4\sigma^2 \le R^2$, $[m_0, m_1] \subseteq [0, R]$, and direct algebra verifies the means and variance. Setting $x := (1 - q)/q \ge 1$, the inequality $\log x \le \frac{1}{2}(x - 1/x)$ (zero at $x = 1$, derivative $\frac{(x-1)^2}{2x^2} \ge 0$) gives $\mu \le \frac{(1-2q)^2}{2q(1-q)} = \frac{\Delta^2}{2\sigma^2}$ and $v \le \frac{(1-2q)^2}{q(1-q)} = \frac{\Delta^2}{\sigma^2}$. $\square$

### Lemma L2 (Fixed-Base Exact-Variance Shift Family)
*For $R > 0$ and $\sigma^2 \in (0, R^2/8]$, the fixed base law*
$$
P^{(0)} := \frac{1}{4}\delta_{R/2 - \sqrt{2}\sigma} + \frac{1}{2}\delta_{R/2} + \frac{1}{4}\delta_{R/2 + \sqrt{2}\sigma}
$$
*is supported on $[0, R]$ with mean $R/2$ and variance $\sigma^2$. For every $\Delta \in [0, R/4]$, there exists a probability law $P^{(1)}$ on $[0, R]$ with mean $R/2 + \Delta$, exact variance $\sigma^2$, and $\mathrm{KL}(P^{(0)} \| P^{(1)}) \le 3\Delta^2 / \sigma^2$.*

*Proof.*
- *If $\Delta \le \sigma/\sqrt{2}$:* set $t := \frac{\Delta}{\sqrt{2}\sigma} \in [0, 1/2]$ and reweight the three atoms of $P^{(0)}$ by $p_\pm := \frac{1}{4} \pm \frac{t}{2} + \frac{t^2}{2}$ and $p_0 := \frac{1}{2} - t^2$. Direct calculation confirms mean $R/2 + \Delta$, variance $\sigma^2$, and $\mathrm{KL}(P^{(0)} \| P^{(1)}) \le \chi^2(P^{(0)} \| P^{(1)}) \le 5t^2 = \frac{5\Delta^2}{2\sigma^2} < \frac{3\Delta^2}{\sigma^2}$.
- *If $\sigma/\sqrt{2} < \Delta \le R/4$:* set $\eta := \sigma^2/\Delta^2 \in (0, 2)$, $\alpha := \frac{2\eta}{2\eta + 1 + \sqrt{4\eta + 1}} \in (0, 1)$ (so $\frac{\alpha}{(1-\alpha)^2} = \eta$ and $1 - \alpha > 1/2$), $z := \frac{R}{2} + \frac{\Delta}{1-\alpha} \in [R/2, R]$, and $P^{(1)} := \alpha P^{(0)} + (1 - \alpha)\delta_z$. Then $\mathbb{E}[P^{(1)}] = R/2 + \Delta$, $\mathrm{Var}(P^{(1)}) = \alpha\sigma^2 + \alpha(1-\alpha)(\frac{\Delta}{1-\alpha})^2 = \sigma^2$, and $\mathrm{KL}(P^{(0)} \| P^{(1)}) \le \log(1/\alpha) < \log(4\Delta^2/\sigma^2) \le 3\Delta^2/\sigma^2$. $\square$

### Lemma L3 (Adaptive Posterior Factorization and Log-Odds Bound)
*Fix $\Delta \in [0, R/\sqrt{2}]^K$. For each $\theta \in \{-1, +1\}^K$, form $P^{(\theta)} \in \mathcal{P}(\sigma, R)$ via Lemma L1 with parameters $(R, \sigma_{kj}^2, \Delta_k)$. Under $\theta \sim \mathrm{Unif}(\{-1, +1\}^K)$ and any admissible algorithm $\mathcal{A}$ with transcript $\mathcal{H}$ and expected per-query spend $\bar{b}_k := \mathbb{E}[\sum_j c_j N_{kj}]$:*
1. $\sum_{k=1}^K \bar{b}_k \le B$;
2. *Conditioned on $\mathcal{H}$, $\theta_1, \dots, \theta_K$ are mutually independent with log-posterior odds $L_k(\mathcal{H}) = \sum_{t \le \tau:\, k_t = k} \ell_{k, j_t} \xi_t$;*
3. *The error indicators $Z_k := \mathbf{1}_{\{|\widehat{s}_k(\mathcal{H}) - s_k(\theta_k)| \ge \Delta_k / 2\}}$ are conditionally independent given $\mathcal{H}$ with $r_k(\mathcal{H}) := \Pr(Z_k = 1 \mid \mathcal{H}) \ge \frac{1}{1 + e^{|L_k(\mathcal{H})|}} \ge \frac{1}{2}e^{-|L_k(\mathcal{H})|}$;*
4. *For every $k \in [K]$, $\mathbb{E}[|L_k(\mathcal{H})|] \le \frac{\bar{b}_k \Delta_k^2}{2 w_k} + \sqrt{\frac{\bar{b}_k \Delta_k^2}{w_k}}$.*

*Proof.* (1) follows from the pathwise budget constraint. (2) and (3) follow from the finite-horizon sequential likelihood factorization over the $T_{\max}$ steps (the algorithm's query decisions depend only on the past transcript, so the Radon–Nikodym density relative to the symmetric reference law factors across $k \in [K]$). For (4), write $\theta_k L_k(\mathcal{H}) = \sum_j N_{kj} \mu_{kj} + \sum_{t=1}^{T_{\max}} D_t$, where $D_t$ is a zero-mean martingale difference sequence of conditional variance $\mathbf{1}_{\{k_t = k\}} v_{k, j_t}$; taking absolute values, applying Jensen to the martingale sum, and invoking Lemma L1 and $c_j \sigma_{kj}^2 \ge w_k$ yields (4). $\square$

### Proposition L4 (Adaptive Confidence Lower Bound, All $p \in [1, \infty]$)
*Under $(\star)$, $Q_{p, \delta}(B, \sigma, c, R) \ge 0.15\sqrt{\frac{\log(1/\delta)}{B}}\,\mathcal{C}_p(w)$.*

*Proof.* For any pair $P^{(0)}, P^{(1)} \in \mathcal{P}(\sigma, R)$ with mean shift $\Delta$, achieving failure probability $\le \delta$ at radius $r < \|\Delta\|_p / 2$ forces $\mathrm{KL}(\mathbb{P}_0 \| \mathbb{P}_1) \ge \mathrm{kl}(1 - \delta \| \delta) > \frac{1}{3}\log(1/\delta)$ (for $\delta \in (0, 1/4]$).
- *If $1 \le p \le 2$:* set $\Delta_k := 0.8\sqrt{\frac{\log(1/\delta)}{B}}\sqrt{w_k} \le R/\sqrt{2}$ (using $w_k \le \frac{R^2}{8}c_k^*$ and $(\star)$) and take $P^{(-1)}, P^{(+1)}$ from Lemma L1. The finite-horizon KL chain rule gives $\mathrm{KL}(\mathbb{P}_0 \| \mathbb{P}_1) \le \sum_{k, j} \mathbb{E}_0[N_{kj}]\frac{\Delta_k^2}{2\sigma_{kj}^2} \le 0.32\log(1/\delta) < \frac{1}{3}\log(1/\delta)$, giving $Q_{p, \delta} \ge \|\Delta\|_p / 2 = 0.4\sqrt{\log(1/\delta)/B}\,\mathcal{C}_p(w)$.
- *If $2 < p \le \infty$:* fix the base model $P^{(0)}$ via Lemma L2 **independently of $\mathcal{A}$**. Since $\sum_k \bar{b}_k^{(0)} \le B$, some coordinate $k^*$ satisfies $\bar{b}_{k^*}^{(0)} / w_{k^*} \le B / \sum_k w_k$. Shift only coordinate $k^*$ by $\Delta_{k^*} := 0.3\sqrt{\frac{\log(1/\delta)}{B}}(\sum_k w_k)^{1/2} \le R/4$ via Lemma L2 to form $P^{(1)}$. Then $\mathrm{KL}(\mathbb{P}_0 \| \mathbb{P}_1) \le \frac{3 \bar{b}_{k^*}^{(0)}}{w_{k^*}}\Delta_{k^*}^2 \le 0.27\log(1/\delta) < \frac{1}{3}\log(1/\delta)$, yielding $Q_{p, \delta} \ge \Delta_{k^*} / 2 = 0.15\sqrt{\log(1/\delta)/B}\,\mathcal{C}_p(w)$. $\square$

### Propositions L5–L7 (Adaptive Expectation Lower Bounds)

**Proposition L5 ($1 \le p \le 6$).** Set $\alpha := \frac{p}{p+2}$, $S := \sum_k w_k^\alpha$, and $\tilde{\Delta}_k := \frac{1}{4\sqrt{B}} w_k^{1/(p+2)} S^{1/2}$. Truncating to the safe subset $G := \{k : \tilde{\Delta}_k \le R/\sqrt{2}\}$ leaves $S_G := \sum_{k \in G} w_k^\alpha > S / 2$ (using $w_k \le \frac{R^2}{8}c_k^*$ and $B \ge 520\sum c_k^*$). Under Lemma L3 with $\Delta_k = \tilde{\Delta}_k \mathbf{1}_{k \in G}$, Assouad + Pinsker + concavity give $\mathbb{E}[Y] / D_G > 0.411$ for $Y := \sum_{k \in G} \Delta_k^p Z_k \in [0, D_G]$. Reverse Markov gives $\Pr(Y > D_G / 16) > 0.3485 > 1/4 \ge \delta$, proving $Q_{p, \delta} \ge \frac{1}{256\sqrt{6}}\,\mathcal{E}_p(w)/\sqrt{B}$. $\square$

**Proposition L6 (Head / $\ell_\infty$ Bound, $6 < p \le \infty$).** Let $m := \min(K, \lfloor e^p \rfloor)$ (with $m = K$ at $p = \infty$) and $H := \{\pi(1), \dots, \pi(m)\}$. Set $\Delta := 0.04\,\mathcal{E}_\infty^{(H)}(w)/\sqrt{B} \le R/\sqrt{2}$ on $H$ and $0$ outside $H$. By Lemma L3(4) and Cauchy–Schwarz, $\mathbb{E}[\sum_{k \in H} w_k |L_k|] \le 0.0408\,\mathcal{E}_\infty^{(H)}(w)^2$, so $\mathcal{G} := \{\sum_{k \in H} w_k |L_k| \le 0.1632\,\mathcal{E}_\infty^{(H)}(w)^2\}$ has probability $\ge 3/4$. On $\mathcal{G}$, sorting $|L_k|$ as $x_{(1)} \le \dots \le x_{(m)}$ shows that assuming $\sum_{k \in H} \log(1 + e^{-|L_k|}) \le 1/2$ forces $x_{(r)} \ge \log r - \log(e^{1/2} - 1) > 0.43\log(er)$ for every $r \in [m]$, whence the rearrangement inequality gives $\sum_{k \in H} w_k |L_k| \ge \sum_r w_{(r)} x_{(r)} > 0.43\,\mathcal{E}_\infty^{(H)}(w)^2$, contradicting $\mathcal{G}$. Hence $\sum_{k \in H} \log(1 + e^{-|L_k|}) > 1/2$ on $\mathcal{G}$, so conditional independence (Lemma L3(3)) yields $\Pr(\|\widehat{s} - s(\theta)\|_p < \Delta/2 \mid \mathcal{H}) < e^{-1/2}$ on $\mathcal{G}$, and unconditionally $\Pr(\|\widehat{s} - s(\theta)\|_p \ge \Delta/2) > 1 - (\frac{1}{4} + \frac{3}{4}e^{-1/2}) > 1/4 \ge \delta$. Thus $Q_{p, \delta} \ge 0.02\,\mathcal{E}_\infty^{(H)}(w)/\sqrt{B}$. $\square$

**Proposition L7 (Tail Bound, $6 < p < \infty$).** Suppose $m = \lfloor e^p \rfloor < K$ and $S_T := \sum_{k \in T} w_k^\alpha > e^p w_{(m+1)}^\alpha$ ($\alpha = \frac{p}{p+2}$). Set $\tilde{\Delta}_k := 0.04\sqrt{p/B}\,w_k^{1/(p+2)} S_T^{1/2}$ on $T$, truncate to $G_T := \{k \in T : \tilde{\Delta}_k \le R/\sqrt{2}\}$ ($S_{G_T} > S_T / 2$), and define weights $\beta_k := w_k^\alpha / S_{G_T} < 2 e^{-p}$ on $G_T$. By Lemma L3(4), $\mathbb{E}[\sum_{k \in G_T} \beta_k |L_k|] < 0.0582\,p$, so $\mathcal{G} := \{\sum_{k \in G_T} \beta_k |L_k| \le p/4\}$ has probability $> 3/4$. On $\mathcal{G}$, $W := \sum_{k \in G_T} \beta_k Z_k$ has conditional mean $\mu(\mathcal{H}) \ge \frac{1}{2}e^{-p/4}$ (Jensen) and conditional variance $\le 2 e^{-p} \mu(\mathcal{H})$ (conditional independence + $\beta_k < 2 e^{-p}$), so Chebyshev gives $\Pr(W < \frac{1}{2}\mu(\mathcal{H}) \mid \mathcal{H}) \le 16 e^{-3p/4} < 0.178$ (since $p > 6$). Thus $\Pr(W \ge \frac{1}{4} e^{-p/4}) > 0.616 > 1/4 \ge \delta$, yielding $Q_{p, \delta} \ge \frac{0.04}{2 \cdot 8^{1/6} e^{1/4}}\,\mathcal{E}_p^{(T)}(w)/\sqrt{B} > 0.011\,\mathcal{E}_p^{(T)}(w)/\sqrt{B}$. $\square$

**Combining Propositions L4–L7.** For $6 < p < \infty$, $\mathcal{E}_p(w) \le \mathcal{E}_p^{(H)}(w) + \mathcal{E}_p^{(T)}(w)$ and $\mathcal{E}_p^{(H)}(w) \le e\,\mathcal{E}_\infty^{(H)}(w)$. If $T = \emptyset$ or $S_T \le e^p w_{(m+1)}^\alpha$, then $\mathcal{E}_p^{(T)}(w) \le 2e\,\mathcal{E}_\infty^{(H)}(w)$ (since $\mathcal{E}_\infty^{(H)}(w)^2 \ge w_{(m+1)} m\log m \ge \frac{1}{4} e^p p w_{(m+1)}$), so Proposition L6 alone gives $Q_{p, \delta} \ge \frac{0.02}{3e}\,\mathcal{E}_p(w)/\sqrt{B}$. Otherwise taking the maximum of Propositions L6 and L7 gives $Q_{p, \delta} \ge \frac{0.01}{e}\,\mathcal{E}_p(w)/\sqrt{B}$. Across all $p \in [1, \infty]$, combining expectation ($\ge \frac{1}{256\sqrt{6}}\,\mathcal{E}_p(w)/\sqrt{B}$) and confidence (Proposition L4, $\ge 0.15\sqrt{\log(1/\delta)/B}\,\mathcal{C}_p(w)$) yields
$$
Q_{p, \delta}(B, \sigma, c, R) \;\ge\; \frac{1}{512\sqrt{6}}\,\Psi_{p, \delta}(B, w) \;>\; \frac{1}{1500}\,\Psi_{p, \delta}(B, w). \qquad \blacksquare
$$

---

## 5. Supplementary Boundary and Sharpness Remarks (Written Only)

The following structural observations clarify the necessity of $(\star)$ and lie outside `Solution.lean`:

1. **Why $B \gtrsim \sum_r c_{\pi(r)}^* \log(1/\delta)$ cannot be dropped:** If a query $k$ receives fewer than $O(\log(1/\delta))$ draws from an expensive ultra-precise judge $j^*(k)$ (with $\sigma_{k, j^*(k)} \ll R$), a two-point spike law with $(1 - q)^{n_k} = 2\delta$ hides its spike completely with probability $2\delta$, forcing an exponential error blowup $\sigma_{k, j^*(k)} (1/(2\delta))^{1/(2 n_k)} \gg \sqrt{w_k \log(1/\delta)/B}$.
2. **Why $B \gtrsim \sum_r c_{\pi(r)}^* \min(p, \log(er))$ cannot be dropped on the tail:** When $K > e^p$ and $\sigma \ll R$, giving only $n < p/2$ draws per coordinate lets a spike law placing probability $e^{-c}$ at $0$ produce $\approx K e^{-cn}$ all-zero coordinates, creating an $\ell_p$ error scaling as $\sigma K^{1/p} \exp(c(\frac{1}{2} - \frac{n}{p}))$, which blows up toward $R$ unless $n \gtrsim p$.
3. **Phase transition at $p \approx \log K$:** On homogeneous weights $w_k \equiv w$, $\mathcal{E}_p(w) \asymp \sqrt{w \min(p, \log(eK))}\, K^{\frac{1}{2} + \frac{1}{p}}$, smoothly connecting the $\ell_p$ tail scaling $\sqrt{w p}\, K^{\frac{1}{2} + \frac{1}{p}}$ ($p \le \log K$) to the $\ell_\infty$ head scaling $\sqrt{w K \log(eK)}$ ($p \ge \log K$).
