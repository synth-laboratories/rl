# Worked Example: Surjectivity-Gated Correlated Agreement and Alternating Super-Exponential Epochs

To see every component of the $k = 5$ proof in concrete numerical terms—including why naive Correlated Agreement fails on $D = \{1, 2, 3\}$—consider the **asymmetric** full-support joint signal law $P$ on $D^2 = \{1, 2, 3\}^2$:
$$P = \begin{pmatrix} 0.28 & 0.04 & 0.04 \\ 0.05 & 0.22 & 0.05 \\ 0.03 & 0.04 & 0.25 \end{pmatrix}.$$
Its marginals are $P_X = (0.36,\, 0.32,\, 0.32)$ and $P_Y = (0.36,\, 0.30,\, 0.34)$, which are neither uniform nor identical. Checking the three admissibility clauses:
1. **Full support:** $p_{\min} = P(3, 1) = 0.03 = \frac{3}{100} > 0$.
2. **Diagonal dominance:** $\min_{i \in D} P(i, i) = P(2, 2) = 0.22 > 0.05 = \max_{i \ne j} P(i, j)$.
3. **Categorical covariance signs:** the covariance matrix $\Delta(i, j) = P(i, j) - P_X(i) P_Y(j)$ is
   $$\Delta = \begin{pmatrix} 0.1504 & -0.0680 & -0.0824 \\ -0.0652 & 0.1240 & -0.0588 \\ -0.0852 & -0.0560 & 0.1412 \end{pmatrix},$$
   which is strictly positive on the diagonal and strictly negative off the diagonal.

Evaluating the law-dependent constants of Lemma 1 on $P$:
$$c_X = 6(0.36)(0.32)(0.32) = 0.221184, \qquad c_Y = 6(0.36)(0.30)(0.34) = 0.220320, \qquad c_{\min} = 0.220320 \le \frac{2}{9},$$
$$q_0 = \frac{1}{2} c_{\min} p_{\min}^2 = \frac{1}{2}(0.220320)(0.03)^2 = \frac{12393}{125{,}000{,}000} = 9.9144 \times 10^{-5}.$$
Across the five non-identity permutations $\tau \in \operatorname{Sym}(D) \setminus \{\mathrm{id}\}$, the expected CA gaps $\sum_{i=1}^3 (\Delta(i, i) - \Delta(i, \tau(i)))$ are:
- $\tau = (1, 3, 2)$: $0.3800$,
- $\tau = (2, 1, 3)$: $0.4076$,
- $\tau = (3, 2, 1)$: $0.4592$,
- $\tau = (3, 1, 2)$: $0.6192$,
- $\tau = (2, 3, 1)$: $0.6276$.

Hence
$$\gamma_0 = 0.3800 = \frac{19}{50}, \qquad \varepsilon_0 = \frac{\gamma_0}{2(\gamma_0 + 2)} = \frac{19}{238} \approx 0.079832, \qquad \delta_0 = \frac{c_{\min} \gamma_0}{16} = 0.00523260.$$
Notice also that $\frac{24}{\delta_0} \approx 4586.63$ and $\log\!\left(\frac{26}{\varepsilon_0}\right) \approx 5.7859$, so the smallest integer $e \ge 6$ satisfying conditions (C1) and (C2) of Lemma 7(5) is $E^*(P) = 16$ (since $2^{16 - 3} = 8192 \ge 4586.63$ and $L_{16}^{1/4} = 2^{64} \approx 1.845 \times 10^{19} \gg 5.7859$), whereas `Solution.lean`'s explicit closed-form ceiling gives $E_{\text{Lean}}^*(P) = \max(6, \lceil 24/\delta_0 \rceil + 3, \lceil \log(26/\varepsilon_0) \rceil) = 4590$.

## Common Mistakes

1. **Assuming plain sequential Correlated Agreement already eliminates non-bijective equilibria on $|D| = 3$:** Under binary signals ($|D| = 2$), the only non-bijective maps are constant maps, which score $0$ under CA. On $D = \{1, 2, 3\}$, however, a $2$-to-$1$ map such as $g(1) = g(2) = 1$, $g(3) = 2$ extracts strictly positive correlation from distinguishing $\{1, 2\}$ from $\{3\}$. As Question 1 demonstrates on our concrete law $P$, $(g, g)$ is a **strict Nash equilibrium** of the static CA game, so unit-rate Hedge can become trapped at $(g, g)$ with positive probability unless non-bijections are gated out.
2. **Forgetting to shift the CA factor above zero before multiplying by the surjectivity gate:** If one naively defined $\Psi^{(1)}(\mathbf{r}) = \mathbf{1}[\{r_1^{(1)}, r_1^{(2)}, r_1^{(3)}\} = D] \cdot \operatorname{CA}(\mathbf{r})$ without the $+1$ shift, a bijection could receive negative block scores (e.g., $-\frac{1}{2}$) while non-bijections receive $0$. When the peer is temporarily misaligned or playing a collapsed map, bijections could then fall *behind* non-bijections! Shifting to $\frac{1}{2} Z_m^{(r)} (1 + \frac{1}{2}\operatorname{CA}_m^{(r)}) \in \{0, \frac{1}{4}, \frac{1}{2}, \frac{3}{4}\}$ ensures **pathwise bijection dominance** ($W_m^{(r)}(\pi) \ge \frac{1}{4} Z_m^{(r)} \ge 0 = W_m^{(r)}(h)$ for every non-bijection $h$) while cancelling identically between any two bijections.
3. **Conditioning on the future event $B_j^{\mathrm{score}}$ when bounding realized play $B_j^{\mathrm{play}}$:** In Step 4(3), the realized-play event $B_j^{\mathrm{play}}$ depends on draws $F_t, G_t$ at every round $t \in T_j$, while $B_j^{\mathrm{score}}$ depends on all blocks of epoch $j$, including blocks *after* round $t$. Conditioning directly on $G_{\mathrm{start}(j)} \cap B_j^{\mathrm{score}}$ at round $t$ would condition on future randomness and invalidate the Hedge transition law! The proof avoids this fallacy by enlarging $G_{\mathrm{start}(j)} \cap B_j^{\mathrm{score}}$ to the $\mathcal{H}_{t-1}$-measurable event $E_{j, t}^{\mathrm{gap}}$ *before* applying the round-$t$ Hedge tail bound.

## Questions

1. **Verifying the collapsed $2$-to-$1$ strict Nash equilibrium under plain CA:** On the concrete law $P$ above, consider the $2$-to-$1$ map $g = (1, 1, 2)$ (i.e., $g(1) = g(2) = 1$, $g(3) = 2$). Compute $U(g, g) = \sum_{i, j} \Delta(i, j) \mathbf{1}[g(i) = g(j)]$ explicitly, show why switching $g(1)$ or $g(2)$ to label $2$ or $3$ strictly lowers the payoff for both raters, and compare $U(g, g)$ against $U(\mathrm{id}, \mathrm{id})$.
2. **Evaluating a single $5$-round block of `peerMech`:** Suppose block $m$ lies in an odd epoch (so Rater 1 is active and Rater 2 is frozen), with realized signals $X_{5m-4..5m} = (2, 3, 1, 1, 2)$ and Rater 2's round-$(5m-1)$ public report $R_{5m-1}^{(2)} = 1$. Compute the counterfactual block score $W_m^{(1)}(f)$ for three candidate maps: (a) the identity $\mathrm{id} = (1, 2, 3)$, (b) the transposition $\sigma = (2, 1, 3)$, and (c) the collapsed map $g = (1, 1, 2)$. Verify Lemma 1(3)'s pathwise dominance and exact cancellation on these three maps.
3. **Checking Hedge bijection concentration (Lemma 2(1)):** Suppose at the start of epoch $e_0$, every bijection $\pi \in \operatorname{Sym}(D)$ has cumulative score $S(\pi) = 2.0$, while every non-bijection $h \notin \operatorname{Sym}(D)$ has cumulative score $S(h) = 0.0$. Compute the exact Hedge mass $p(\operatorname{Sym}(D))$ and verify Lemma 2(1)'s boundary value at gap $\log 7 \approx 1.945910$.
4. **Checking pairwise lattice mass and lock-in drift (Lemma 3(3b)–(3c)):** Fix an even epoch ($r = 2$, Rater 1 frozen) on our law $P$, with $\sigma_1 = \mathrm{id} = (1, 2, 3)$ and $\sigma_2 = (2, 1, 3)$.
   - (a) Taking $s^* = 1$ (so $y_1 = \sigma_1^{-1}(1) = 1$, $y_2 = \sigma_2^{-1}(1) = 2$) and assuming $p_\alpha$ puts mass $1$ on $\mathrm{id}$, compute $\Pr(\Omega_+ \mid \alpha) = c_Y P(1, 1) P_Y(2)$ and $\Pr(\Omega_- \mid \alpha) = c_Y P(1, 2) P_Y(1)$ explicitly, and verify that both exceed $q_0 = 9.9144 \times 10^{-5}$.
   - (b) Suppose $p_\alpha(\mathrm{id}) = 1 - \varepsilon_0 = \frac{219}{238}$ and the remaining $\varepsilon_0 = \frac{19}{238}$ mass is placed on the worst-case peer map $f = (2, 1, 1)$ (for which $U(f, \mathrm{id}) - U(f, \sigma_2) = -0.4368$). Compute the exact expected block drift $\mathbb{E}[W_m^{(2)}(\mathrm{id}) - W_m^{(2)}(\sigma_2) \mid \alpha]$ and verify that it exceeds Lemma 3(3c)'s uniform guarantee $2 \delta_0 = 0.0104652$.
5. **Checking the anti-concentration probability at $e_0 = E^*(P) = 16$:** Using Lemma 6 and Step 2 equation (3) at $e_0 = 16$ ($L_{16} = 2^{256}$, $L_{16}^{1/4} = 2^{64}$), evaluate the leading anti-concentration failure term $\frac{45}{\sqrt{q_0}\, L_{16}^{1/4}}$ on our law $P$ and explain why $K = L_{e_0}^{1/4}$ balances Step 2's anti-concentration denominator $\sqrt{L_{e_0}}$ against Step 4(3)'s realized-play union bound $260 L_{e_0 + 2} \exp(-\frac{1}{2} L_{e_0}^{1/4})$.

## Worked answers

**1.** Under $g = (1, 1, 2)$, the matching index pairs $(i, j)$ with $g(i) = g(j)$ are $\{1, 2\}^2 \cup \{(3, 3)\}$. Summing $\Delta(i, j)$ over these five entries gives
$$U(g, g) = (\Delta_{11} + \Delta_{12} + \Delta_{21} + \Delta_{22}) + \Delta_{33} = (0.1504 - 0.0680 - 0.0652 + 0.1240) + 0.1412 = 0.1412 + 0.1412 = 0.2824.$$
Because each row and column of $\Delta$ sums to $0$, note that $\Delta_{11} + \Delta_{12} = -\Delta_{13} = +0.0824 > 0$, $\Delta_{21} + \Delta_{22} = -\Delta_{23} = +0.0588 > 0$, and $\Delta_{33} = +0.1412 > 0$. For Rater 1 facing $g$:
- on $X = 1$, reporting $1$ earns $\Delta_{11} + \Delta_{12} = +0.0824$, reporting $2$ earns $\Delta_{13} = -0.0824$, and reporting $3$ earns $0$;
- on $X = 2$, reporting $1$ earns $\Delta_{21} + \Delta_{22} = +0.0588$, reporting $2$ earns $\Delta_{23} = -0.0588$, and reporting $3$ earns $0$;
- on $X = 3$, reporting $2$ earns $\Delta_{33} = +0.1412$, reporting $1$ earns $\Delta_{31} + \Delta_{32} = -0.1412$, and reporting $3$ earns $0$.

Thus $g$ is the **unique** best response to $g$ for Rater 1 (best strict deviation is $(1, 3, 2)$ with $U = 0.2824 - 0.0588 = 0.2236$), and symmetrically for Rater 2 (best strict deviation is $(1, 3, 2)$ with $U = 0.2824 - 0.0560 = 0.2264$). Hence $(g, g)$ is a strict Nash equilibrium of plain CA even though $U(\mathrm{id}, \mathrm{id}) = \Delta_{11} + \Delta_{22} + \Delta_{33} = 0.1504 + 0.1240 + 0.1412 = 0.4156 > 0.2824$.

**2.** Since $\{X_{5m-4}, X_{5m-3}, X_{5m-2}\} = \{2, 3, 1\} = D$, we have $Z_m^{(1)} = 1$, with $X_{5m-1} = 1$, $X_{5m} = 2$, and $R_{5m-1}^{(2)} = 1$.
- **(a) $\mathrm{id} = (1, 2, 3) \in \operatorname{Sym}(D)$:** $\operatorname{CA}_m^{(1)}(\mathrm{id}) = \mathbf{1}[1 = 1] - \mathbf{1}[2 = 1] = 1 - 0 = 1$, so $W_m^{(1)}(\mathrm{id}) = \frac{1}{2} \cdot 1 \cdot (1 + \frac{1}{2}) = \frac{3}{4}$.
- **(b) $\sigma = (2, 1, 3) \in \operatorname{Sym}(D)$:** $\operatorname{CA}_m^{(1)}(\sigma) = \mathbf{1}[2 = 1] - \mathbf{1}[1 = 1] = 0 - 1 = -1$, so $W_m^{(1)}(\sigma) = \frac{1}{2} \cdot 1 \cdot (1 - \frac{1}{2}) = \frac{1}{4}$.
- **(c) $g = (1, 1, 2) \notin \operatorname{Sym}(D)$:** $\{g(2), g(3), g(1)\} = \{1, 2\} \ne D$, so $W_m^{(1)}(g) = 0$.

Checking Lemma 1(3): both bijections dominate $g$ by at least $\frac{1}{4} Z_m^{(1)} = \frac{1}{4}$ ($\frac{3}{4} - 0 = \frac{3}{4} \ge \frac{1}{4}$ and $\frac{1}{4} - 0 = \frac{1}{4} \ge \frac{1}{4}$), while between the two bijections, $W_m^{(1)}(\mathrm{id}) - W_m^{(1)}(\sigma) = \frac{3}{4} - \frac{1}{4} = \frac{1}{2} = \frac{1}{4} \cdot 1 \cdot (1 - (-1)) \in \frac{1}{4}\{-2, -1, 0, 1, 2\}$.

**3.** At uniform bijection score $2.0$ and non-bijection score $0.0$,
$$p(\operatorname{Sym}(D)) = \frac{6 e^{2.0}}{6 e^{2.0} + 21 e^{0.0}} = \frac{6 e^2}{6 e^2 + 21} \approx \frac{44.3343}{65.3343} \approx 0.678576 > \frac{2}{3}.$$
At the exact threshold gap $\log 7 \approx 1.945910$, $e^{\log 7} = 7$, so $p(\operatorname{Sym}(D)) = \frac{6 \cdot 7}{6 \cdot 7 + 21} = \frac{42}{63} = \frac{2}{3} > \frac{1}{2}$, showing Lemma 2(1) is tight.

**4.**
- **(a)** With $c_Y = 0.220320$, $P(1, 1) = 0.28$, $P(1, 2) = 0.04$, $P_Y(1) = 0.36$, $P_Y(2) = 0.30$:
  $$\Pr(\Omega_+ \mid \alpha) = 0.220320 \times 0.28 \times 0.30 = \frac{28{,}917}{1{,}562{,}500} \approx 0.018507 \gg 9.9144 \times 10^{-5} = q_0,$$
  $$\Pr(\Omega_- \mid \alpha) = 0.220320 \times 0.04 \times 0.36 = \frac{12{,}393}{3{,}906{,}250} \approx 0.003173 \gg 9.9144 \times 10^{-5} = q_0.$$
  Even though the frozen rater puts zero weight on five of the six permutations, full support guarantees positive mass on both $+\frac{1}{2}$ and $-\frac{1}{2}$.
- **(b)** Since $U(\mathrm{id}, \mathrm{id}) - U(\mathrm{id}, \sigma_2) = 0.4076$, the exact conditional expected block drift is
  $$\mathbb{E}\big[W_m^{(2)}(\mathrm{id}) - W_m^{(2)}(\sigma_2) \;\big|\; \alpha\big] = \frac{0.220320}{4}\!\left(\frac{219}{238}(0.4076) + \frac{19}{238}(-0.4368)\right) \approx 0.018738 > 0.0104652 = 2 \delta_0.$$

**5.** At $e_0 = 16$, $L_{16}^{1/4} = 2^{64} \approx 1.844674 \times 10^{19}$ and $\sqrt{q_0} \approx 9.957108 \times 10^{-3}$, so the leading anti-concentration failure term in equation (3) is
$$\frac{45}{\sqrt{q_0}\, L_{16}^{1/4}} \approx 2.450 \times 10^{-16}$$
(while the Hoeffding term $15 \exp(-2 q_0^2 L_{16})$ is doubly exponentially negligible). Choosing threshold $K = L_{e_0}^{1/4}$ strikes the exact required two-sided balance: on the one hand, $K \ll \sqrt{L_{e_0}}$ forces the anti-concentration ratio $(2K + 1)/\sqrt{q_0 L_{e_0}} = O(L_{e_0}^{-1/4}) \to 0$; on the other hand, because $L_{e_0 + 2} = 2^{(e_0 + 2)^2}$ has logarithm $(e_0 + 2)^2 \log 2 \ll \frac{1}{4} L_{e_0}^{1/4} = \frac{1}{4} 2^{e_0^2 / 4}$ (Lemma 7(2)), the initial margin $M_{e_0 + 2} = K = L_{e_0}^{1/4}$ still completely swamps all $5 L_{e_0 + 2}$ rounds of epoch $e_0 + 2$ in the Hedge realized-play union bound $260 L_{e_0 + 2} \exp(-\frac{1}{2} M_{e_0 + 2}) \le 260 \exp(-\frac{1}{4} L_{e_0}^{1/4}) \to 0$.
