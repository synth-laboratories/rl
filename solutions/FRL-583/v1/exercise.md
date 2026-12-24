# Worked Example: Exchangeable Binary Worlds, Sharp CLIQUE Gaps, and Real-Algebraic Dyadic Rounding

To see every piece of Propositions 7–8 and Lemmas 3, 5, 6, and 10 in concrete exact arithmetic, we trace three small instances of the reduction $\mathcal{I}(G, k)$ alongside a real-algebraic score entry.

### Instance A: Minimal YES Graph ($n = 3, k = 2$, Single Edge)

Take $V = \{1, 2, 3\}$ and $E = \{\{1, 2\}\}$, so the non-edge set is $\overline{E} = \{\{1, 3\}, \{2, 3\}\}$ ($|\overline{E}| = 2$) and $K = \{1, 2\}$ is the unique $2$-clique. The reduction $\mathcal{I}(G, 2)$ has:
- $|\Omega| = 4(3) + 2 = 14$ signals ($1$ guard world $\Omega_G$, $3$ cap worlds $\Omega_{\mathrm{cap}, u}$, and $3$ symmetric vertex worlds $\Omega_{\mathrm{var}, v}$), $|\mathcal{T}| = 3(3) + 1 = 10$ latent states, and $d = |C| = 2(3) + 2 + 1 = 9$ cheap sources $C = V \sqcup P \sqcup \overline{E} \sqcup \{i^*\}$;
- exact parameters $\rho = \frac{1}{2}$, $\alpha = \frac{1}{40}$, $\beta = \frac{1}{120}$, giving $\rho^2 + k\beta^2 = \frac{1801}{7200}$, $\tilde{\pi}_G = \frac{1801}{432}$, $\tilde{\pi}_{\mathrm{cap}} = \frac{1801}{600}$, $Z = \frac{174679}{10800} < 18 = 6n$, integer scalings $D_Z = 2400 \cdot 9 \cdot 1 = 21600$ and $N_Z = 349358 < 14400 \cdot 3^4 = 1166400$;
- normalized world probabilities
  $$\pi_G = \frac{45025}{174679}, \qquad \pi_{\mathrm{cap}} = \frac{32418}{174679}, \qquad \pi_{\mathrm{var}} = \frac{10800}{174679};$$
- threshold and gap
  $$T_{\mathrm{YES}} = \frac{14417}{349358}, \qquad \Delta = \frac{9}{1397432} > \frac{1}{172800} = \frac{1}{9600 n^2 k} > \frac{1}{259200} = \frac{1}{9600 n^3}.$$

### Instance B: Minimal NO Graph ($n = 3, k = 2$, Edgeless Graph $\overline{K}_3$)

Take $V = \{1, 2, 3\}$ and $E = \emptyset$, so $\overline{E} = \{\{1, 2\}, \{1, 3\}, \{2, 3\}\}$ ($|\overline{E}| = 3$) and $\omega(G) = 1 < 2 = k$. Because $n$ and $k$ are unchanged, $\Omega$, $\mathcal{T}$, $\pi_G$, $\pi_{\mathrm{cap}}$, $\pi_{\mathrm{var}}$, $T_{\mathrm{YES}}$, and $\Delta$ are identical to Instance A, while $d = 2(3) + 3 + 1 = 10$ adds the non-edge source $e_{12} = \{1, 2\}$. Proposition 8 guarantees that for *every* symmetric $s \in [0, 1]^{14 \times 14}$ and *every* $r \in \Delta_{10}$ (even without $A(s) \succeq 0$),
$$\Lambda(s, r) \le T_{\mathrm{YES}} - \frac{1}{4}\Delta = \frac{14417}{349358} - \frac{9}{5589728} = \frac{230663}{5589728}.$$

### Instance C: Four-Vertex YES Graph ($n = 4, k = 2$, Single Edge)

Take $V = \{1, 2, 3, 4\}$ and $E = \{\{1, 2\}\}$, so $|\overline{E}| = 5$, $|\Omega| = 18$, $|\mathcal{T}| = 13$, $d = 14$, and $K = \{1, 2\}$ is a $2$-clique. Here $\beta = \frac{1}{160}$, $\rho^2 + 2\beta^2 = \frac{3201}{12800}$, $Z = \frac{129099}{6400}$, $\pi_G = \frac{26675}{129099}$, $\pi_{\mathrm{cap}} = \frac{6402}{43033}$, $\pi_{\mathrm{var}} = \frac{6400}{129099}$, $T_{\mathrm{YES}} = \frac{4270}{129099}$, and $\Delta = \frac{1}{258198}$. Unlike Instance A, Instance C contains both a disjoint non-edge $e_0 = \{3, 4\}$ ($|e_0 \cap K| = 0$) and a one-overlap non-edge $e_1 = \{1, 3\}$ ($|e_1 \cap K| = 1$).

## Common Mistakes

1. **Ignoring the exchangeable joint-law promise when building a bilinear game:** It is straightforward to encode $\mathrm{CLIQUE}$ into an unconstrained bilinear matrix game, but FRL-583 requires the pairwise marginals $\{P_{ij}\}$ to arise from a *single* joint probability law on $(X_0, Y_0, (X_k, Y_k, Z_k)_{k \in C})$ invariant under $X_i \leftrightarrow Y_i$ and $Y_k \leftrightarrow Z_k$. Using a conditionally independent latent-variable mixture (Lemma 2) guarantees both exchangeability invariances automatically and ensures $s \succeq 0 \implies A(s) \succeq 0$ for the diagonal $\{0, 1\}$ completeness witness.
2. **Claiming $\mathrm{lcm}(100, 9, 1600 n^2) = 14400 n^2$ in Lemma 6:** Whenever $3 \mid n$ (including the smallest valid size $n = 3$), $9$ already divides $1600 n^2$, so $\mathrm{lcm}(100, 9, 1600 n^2) = 1600 n^2 \neq 14400 n^2$. The true and sufficient statement is that each of $100$, $9$, and $1600 n^2$ *divides* $14400 n^2$, so every marginal entry's denominator divides $14400 n^2 N_Z$.
3. **Treating the guard-world upper bound $\frac{7}{25}$ in Lemma 3(4) as maximized only by $s_w = I_2$ for all $D_r$:** The coefficient of $\beta_w$ in the combined asymmetric expression is $\lambda_i (D_r - \lambda_i) = \frac{1}{5}(D_r - \frac{1}{5})$, which changes sign at $D_r = \frac{1}{5}$. When $D_r < \frac{1}{5}$, setting $\beta_w = 0$ strictly beats $\beta_w = 1$, which is why Lemma 3(4) splits into the cases $D_r \ge \frac{1}{5}$ (yielding $\le \frac{7}{25}$) and $D_r < \frac{1}{5}$ (yielding $< \frac{5}{25} < \frac{7}{25}$).
4. **Assuming constant-$\varepsilon$ NP-hardness should hold:** Because every entry $A(s^*)_{ij}$ lies in $[0, 1]$, Maurey's empirical method approximates $\Lambda^*$ to any *constant* $\varepsilon > 0$ using an $O((\log d)/\varepsilon^2)$-sparse uniform audit $\hat{r}$, yielding a quasipolynomial-time enumeration of SDPs. Thus constant-$\varepsilon$ NP-hardness would violate the Exponential Time Hypothesis, whereas the $1/\mathrm{poly}(L)$ gap $\Delta > 1/(9600 n^3)$ rules out any $\mathrm{poly}(L, 1/\varepsilon)$ algorithm under $\mathrm{P} \neq \mathrm{NP}$.

## Questions

1. **Verifying both non-edge hinge cases on Instance C:** For the Proposition 7 completeness witness $(s^*, r^*)$ on Instance C ($K = \{1, 2\}$, $r^* = (\frac{1}{2}, \frac{1}{2}, 0, 0)$ on $V$, $s^* = I_2$ on $\Omega_G, \Omega_{\mathrm{cap}, u}, \Omega_{\mathrm{var}, 1}, \Omega_{\mathrm{var}, 2}$ and $0$ elsewhere), compute the exact rational values of $A(i, 0) - A(i, i)$ and $M_i(s^*, r^*)$ for: (a) the objective source $i^*$, (b) the disjoint non-edge $e_0 = \{3, 4\}$ ($|e_0 \cap K| = 0$), (c) the one-overlap non-edge $e_1 = \{1, 3\}$ ($|e_1 \cap K| = 1$), and (d) the cap sources $p_1$ and $p_3$. Confirm that $c_i(s^*) = 0$ for all four and $\Lambda(s^*, r^*) = T_{\mathrm{YES}} = \frac{4270}{129099}$.
2. **Checking why all three natural "cheating" designs fail on Instance B ($\overline{K}_3$):** Evaluate the exact margin bottleneck on Instance B ($n = 3, k = 2, E = \emptyset$) for three diagonal $\{0, 1\}$-block designs (all using $s^{(G)} = s^{(\mathrm{cap}, u)} = I_2$):
   - **(Attempt 1 — Violating a non-edge):** $s^{(\mathrm{var}, 1)} = s^{(\mathrm{var}, 2)} = I_2$, $s^{(\mathrm{var}, 3)} = 0$ (so $x = (2, 2, 0)$), $r = (\frac{1}{2}, \frac{1}{2}, 0)$ on $V$. Compute $A(e_{12}, 0) - A(e_{12}, e_{12})$ and $M_{e_{12}} - T_{\mathrm{YES}}$.
   - **(Attempt 2 — Violating a cap):** $x = (2, 0, 0)$, $r = (1, 0, 0)$ on $V$. Compute $M_{p_1} - T_{\mathrm{YES}}$.
   - **(Attempt 3 — Respecting non-edges and caps):** $x = (2, 0, 0)$, $r = (\frac{1}{2}, \frac{1}{2}, 0)$ on $V$. Compute $M_{i^*} - T_{\mathrm{YES}}$ as an exact multiple of $\Delta$.
3. **Verifying the exact Lemma 5 balance identities on Instance A:** Substitute $\pi_G = \frac{45025}{174679}$, $\pi_{\mathrm{cap}} = \frac{32418}{174679}$, $\pi_{\mathrm{var}} = \frac{10800}{174679}$ into Lemma 5(1)–(3) for $n = 3, k = 2$, checking exact equality for $\pi_G + 3\pi_{\mathrm{cap}} + 3\pi_{\mathrm{var}} = 1$, $\frac{3}{25}\pi_G = 2\pi_{\mathrm{var}}(\rho^2 + 2\beta^2)$, and $\frac{2}{9}\pi_{\mathrm{cap}}(1 - \frac{1}{2}) = \frac{2}{25}\pi_G$, and checking strict dominance over $\frac{1}{3}\pi_{\mathrm{var}}$.
4. **Testing Lemma 3(4) across sign-change and non-PSD scores:** In an asymmetric binary world with $\lambda_i = \frac{1}{5}$, evaluate the combined quantity $F(s_w, D_r) := (B^{(w)} r)_i + A^{(w)}(i, 0) - A^{(w)}(i, i)$ at: (a) $D_r = \frac{2}{5}$ and $s_w = I_2$; (b) $D_r = \frac{1}{10}$ and $s_w = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ vs. $s_w = I_2$; and (c) $D_r = \frac{2}{5}$ and the non-PSD score $s_w = \begin{pmatrix} 1/2 & 1 \\ 1 & 1/2 \end{pmatrix}$. Verify that all four values satisfy $F(s_w, D_r) \le \frac{7}{25}$.
5. **Tracing Lemma 10 on a multiple-root, half-open real-algebraic entry:** Suppose a returned score entry is $\xi = \frac{1}{\sqrt{2}} \in [0, 1]$, encoded by $p(t) = (2t^2 - 1)^2 (2t - 1) \in \mathbb{Z}[t]$ and the half-open isolating interval $I = (\frac{1}{2}, 1]$, and we want precision $\eta = \frac{1}{5}$. Compute $T = \lceil \log_2 \lceil 1/\eta \rceil \rceil + 1$, the square-free part $q(t)$, the endpoint-cleared polynomial $\tilde{q}(t)$, the sign product $\tilde{q}(a_0)\tilde{q}(b_0)$, all $T$ bisection intervals $[a_t, b_t]$, and the final dyadic approximation $\tilde{\xi} = \lfloor 2^T a_T \rfloor / 2^T$, checking $0 \le \xi - \tilde{\xi} \le \eta$ and $2^T < 4/\eta$.

## Worked answers

**1.** On Instance C ($n = 4, k = 2$, $K = \{1, 2\}$, $x = (2, 2, 0, 0)$, $D_{r^*} = \frac{2}{5}$, $y^* = (\frac{\alpha}{2}, \frac{\alpha}{2}, 0, 0)$, $\sum_v x_v y_v^* = 2\alpha$):
- **(a) Objective source $i^*$:**
  $$A(i^*, 0) - A(i^*, i^*) = \frac{3}{25}\pi_G - 4\pi_{\mathrm{var}}\beta^2 = 2\pi_{\mathrm{var}}\rho^2 = \frac{1}{2}\pi_{\mathrm{var}} = \frac{3200}{129099} > 0,$$
  so $c_{i^*}(s^*) = 0$ and $M_{i^*}(s^*, r^*) = \frac{4}{25}\pi_G + 2\pi_{\mathrm{var}}\alpha\beta = T_{\mathrm{YES}} = \frac{4270}{129099}$.
- **(b) Disjoint non-edge $e_0 = \{3, 4\}$ ($|e_0 \cap K| = 0$):**
  $$A(e_0, 0) - A(e_0, e_0) = \frac{3}{25}\pi_G - 4\pi_{\mathrm{var}}\beta^2 = 2\pi_{\mathrm{var}}\rho^2 = \frac{3200}{129099} > 0,$$
  so $c_{e_0}(s^*) = 0$. Since $x_3 = x_4 = 0$, $M_{e_0}(s^*, r^*) = T_{\mathrm{YES}} = \frac{4270}{129099}$.
- **(c) One-overlap non-edge $e_1 = \{1, 3\}$ ($|e_1 \cap K| = 1$):**
  $$A(e_1, 0) - A(e_1, e_1) = \frac{3}{25}\pi_G - 2\pi_{\mathrm{var}}\rho^2 - 2\pi_{\mathrm{var}}\beta^2 = 2\pi_{\mathrm{var}}\beta^2 = \frac{2 \cdot 6400}{129099 \cdot 25600} = \frac{1}{258198} > 0,$$
  so $c_{e_1}(s^*) = 0$, and $M_{e_1}(s^*, r^*) = T_{\mathrm{YES}} + \pi_{\mathrm{var}}(\rho - \beta) x_1 y_1^* = T_{\mathrm{YES}} + \frac{6400}{129099}\cdot\frac{79}{160}\cdot\frac{1}{40} = T_{\mathrm{YES}} + \frac{79}{129099} > T_{\mathrm{YES}}$.
- **(d) Cap sources $p_1$ and $p_3$:** Both have $A(p_u, 0) - A(p_u, p_u) = \frac{2}{25}\pi_G + \frac{1}{9}\pi_{\mathrm{cap}} - 4\pi_{\mathrm{var}}\beta^2 = \frac{4267}{129099} > 0$, so $c_{p_u}(s^*) = 0$. For $p_1$ ($r^*_1 = \frac{1}{2}$), $M_{p_1}(s^*, r^*) = \frac{2}{25}\pi_G + \frac{2}{9}\pi_{\mathrm{cap}}(1 - \frac{1}{2}) + 2\pi_{\mathrm{var}}\alpha\beta = T_{\mathrm{YES}} = \frac{4270}{129099}$. For $p_3$ ($r^*_3 = 0$), $M_{p_3}(s^*, r^*) = T_{\mathrm{YES}} + \frac{1}{9}\pi_{\mathrm{cap}} = \frac{6404}{129099} > T_{\mathrm{YES}}$.

All vertex rows are also strictly above $T_{\mathrm{YES}}$ ($M_1 = M_2 = \frac{19210}{129099}$, $M_3 = M_4 = \frac{17072}{129099}$), confirming $\Lambda(s^*, r^*) = \min_{i \in C} M_i(s^*, r^*) = T_{\mathrm{YES}} = \frac{4270}{129099}$.

**2.** On Instance B ($n = 3, k = 2, E = \emptyset$, $T_{\mathrm{YES}} = \frac{14417}{349358}$, $\Delta = \frac{9}{1397432}$):
- **Attempt 1 ($x = (2, 2, 0)$, $r = (\frac{1}{2}, \frac{1}{2}, 0)$):** On the non-edge $e_{12} = \{1, 2\}$, both endpoints have $x_1 = x_2 = 2$, so
  $$A(e_{12}, 0) - A(e_{12}, e_{12}) = \frac{3}{25}\pi_G - 4\pi_{\mathrm{var}}\rho^2 = 2\pi_{\mathrm{var}}(2\beta^2 - \rho^2) = -\frac{5397}{174679} < 0.$$
  Even after adding the positive bilinear boost $\pi_{\mathrm{var}}(\rho - \beta)(x_1 y_1 + x_2 y_2) = 2\pi_{\mathrm{var}}\alpha(\rho - \beta)$, the negative hinge penalty dominates overwhelmingly:
  $$M_{e_{12}} = \frac{2077}{174679}, \qquad M_{e_{12}} - T_{\mathrm{YES}} = -\frac{10263}{349358} \approx -0.02938 \ll -\frac{1}{4}\Delta.$$
- **Attempt 2 ($x = (2, 0, 0)$, $r = (1, 0, 0)$):** All non-edge hinges stay nonnegative, but on cap row $p_1$ we have $\sum_{j \in C} r_j \gamma_j^{(1)} = \frac{1}{3}(1 - r_1) = 0$, killing the entire cap-world margin:
  $$M_{p_1} = \frac{2}{25}\pi_G + 0 + 2\pi_{\mathrm{var}}\alpha\beta = \frac{7213}{349358}, \qquad M_{p_1} - T_{\mathrm{YES}} = -\frac{2}{25}\pi_G = -\frac{3602}{174679} \ll -\frac{1}{4}\Delta.$$
- **Attempt 3 ($x = (2, 0, 0)$, $r = (\frac{1}{2}, \frac{1}{2}, 0)$):** Both non-edge hinges and cap constraints are respected, but $\sum_{v \in V} r_v x_v = \frac{1}{2}(2) + \frac{1}{2}(0) = 1$ drops by $1$ below $2$, reducing the objective row by
  $$M_{i^*} - T_{\mathrm{YES}} = -\pi_{\mathrm{var}}\alpha\beta = -2\Delta = -\frac{9}{698716} < -\frac{1}{4}\Delta.$$

**3.** Substituting $\pi_G = \frac{45025}{174679}$, $\pi_{\mathrm{cap}} = \frac{32418}{174679}$, $\pi_{\mathrm{var}} = \frac{10800}{174679}$ ($n = 3, k = 2$):
- **Lemma 5(1):** $\pi_G + 3\pi_{\mathrm{cap}} + 3\pi_{\mathrm{var}} = \frac{45025 + 97254 + 32400}{174679} = \frac{174679}{174679} = 1$.
- **Lemma 5(2):**
  $$\frac{3}{25}\pi_G = \frac{5403}{174679} = 2 \cdot \frac{10800}{174679} \cdot \frac{1801}{7200} = 2\pi_{\mathrm{var}}(\rho^2 + 2\beta^2),$$
  $$\frac{2}{9}\pi_{\mathrm{cap}}\left(1 - \frac{1}{2}\right) = \frac{1}{9}\cdot\frac{32418}{174679} = \frac{3602}{174679} = \frac{2}{25}\cdot\frac{45025}{174679} = \frac{2}{25}\pi_G.$$
- **Lemma 5(3):** $\frac{1}{3}\pi_{\mathrm{var}} = \frac{3600}{174679}$, while $\frac{2}{25}\pi_G = \frac{3602}{174679} > \frac{3600}{174679}$ and $\frac{2}{9}\pi_{\mathrm{cap}} = \frac{7204}{174679} > \frac{3600}{174679}$.

**4.** By Lemma 3(4), at $\lambda_i = \frac{1}{5}$ we have $F(s_w, D_r) = \frac{1}{5}\bigl[(D_r + \frac{4}{5})\alpha_w + (D_r - \frac{1}{5})\beta_w - (2 D_r + \frac{3}{5})\gamma_w\bigr]$:
- **(a) $D_r = \frac{2}{5}$, $s_w = I_2$ ($\alpha_w = \beta_w = 1, \gamma_w = 0$):** $F = \frac{1}{5}(\frac{6}{5} + \frac{1}{5}) = \frac{7}{25}$ (exact equality!).
- **(b) $D_r = \frac{1}{10}$:** Here $D_r - \frac{1}{5} = -\frac{1}{10} < 0$. At $s_w = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$, $F = \frac{1}{5}(\frac{9}{10}) = \frac{9}{50} = 0.18 < \frac{7}{25}$, strictly larger than $s_w = I_2$, which gives $F = \frac{1}{5}(\frac{9}{10} - \frac{1}{10}) = \frac{4}{25} = 0.16 < \frac{9}{50} < \frac{7}{25}$.
- **(c) $D_r = \frac{2}{5}$, non-PSD $s_w = \begin{pmatrix} 1/2 & 1 \\ 1 & 1/2 \end{pmatrix}$ ($\det = -\frac{3}{4} < 0$):** $F = \frac{1}{5}(\frac{6}{5}\cdot\frac{1}{2} + \frac{1}{5}\cdot\frac{1}{2} - \frac{7}{5}\cdot 1) = -\frac{7}{50} < \frac{7}{25}$.

**5.** For $\xi = \frac{1}{\sqrt{2}} \approx 0.707107$, $p(t) = (2t^2 - 1)^2 (2t - 1)$, $I = (\frac{1}{2}, 1]$, and $\eta = \frac{1}{5}$:
- **Step count:** $\lceil 1/\eta \rceil = 5$, $\lceil \log_2 5 \rceil = 3$, so $T = 3 + 1 = 4$, giving $2^T = 16 < 20 = 4/\eta$ and $2^{-(T-1)} = \frac{1}{8} \le \frac{1}{5} = \eta$.
- **Square-free part & excluded-endpoint removal:** $q(t) = \mathrm{pp}(p/\gcd(p, p')) = (2t^2 - 1)(2t - 1)$. Since $a = \frac{1}{2} \notin I$ and $q(\frac{1}{2}) = 0$, divide by $2t - 1$ to obtain $\tilde{q}(t) = 2t^2 - 1$. Since $b = 1 \in I$, no right-endpoint division is performed.
- **Clamping & sign change:** $[a_0, b_0] = [\max(\frac{1}{2}, 0), \min(1, 1)] = [\frac{1}{2}, 1]$, with $\tilde{q}(\frac{1}{2}) = -\frac{1}{2}$ and $\tilde{q}(1) = 1$, so $\tilde{q}(a_0)\tilde{q}(b_0) = -\frac{1}{2} < 0$.
- **Four bisection steps ($t = 0, 1, 2, 3$):**
  - $t = 0$: $m_0 = \frac{3}{4}$, $\tilde{q}(\frac{3}{4}) = \frac{1}{8} > 0 \implies [a_1, b_1] = [\frac{1}{2}, \frac{3}{4}]$.
  - $t = 1$: $m_1 = \frac{5}{8}$, $\tilde{q}(\frac{5}{8}) = -\frac{7}{32} < 0 \implies [a_2, b_2] = [\frac{5}{8}, \frac{3}{4}]$.
  - $t = 2$: $m_2 = \frac{11}{16}$, $\tilde{q}(\frac{11}{16}) = -\frac{7}{128} < 0 \implies [a_3, b_3] = [\frac{11}{16}, \frac{3}{4}]$.
  - $t = 3$: $m_3 = \frac{23}{32}$, $\tilde{q}(\frac{23}{32}) = \frac{17}{512} > 0 \implies [a_4, b_4] = [\frac{11}{16}, \frac{23}{32}]$, width $\frac{1}{32} \le \frac{1}{16} = 2^{-4}$.
- **Dyadic rounding:** $\tilde{\xi} = \lfloor 16 \cdot \frac{11}{16} \rfloor / 16 = \frac{11}{16} = 0.6875 \in [0, 1]$, satisfying $0 \le \xi - \tilde{\xi} \approx 0.019607 \le \frac{1}{5} = \eta$.
