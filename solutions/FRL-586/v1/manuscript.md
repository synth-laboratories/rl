# Almost-Sure Convergence to a Common Relabeling of Three Signals Under Peer Scores

**Yes.** There exist a single finite window length $k = 5$ and an explicit deterministic sequence of scoring maps $M_t = (M_t^{(1)}, M_t^{(2)}) : (D^2)^{\min(5, t)} \to \{0, \frac{1}{4}, \frac{1}{2}, \frac{3}{4}\}^2 \subset [-1, 1]^2$ ($t = 1, 2, \dots$), chosen before the unknown signal law $P$ is revealed, such that for every admitted three-signal law $P$ on $D^2$ ($D = \{1, 2, 3\}$)—and indeed for every full-support law $P$ satisfying only the categorical covariance sign condition—two independent unit-rate Hedge learners updating on cumulative counterfactual window scores settle almost surely on the same bijection $\pi \in \operatorname{Sym}(D)$ on every round from some finite random time $T$ onward:
$$\Pr_P\!\left[\exists T < \infty\ \exists \pi \in \operatorname{Sym}(D)\ \forall t \ge T,\ F_t = G_t = \pi\right] = 1.$$

Every definition, lemma, and theorem in Sections 1–5 (including the finite-window counterfactual scoring model, the genuine Mathlib Ionescu–Tulcea infinite-horizon trajectory probability measure, pathwise bijection dominance, Hedge concentration, conditional i.i.d. epoch factorization, self-contained finite-product Hoeffding and Rademacher lattice anti-concentration bounds, super-exponential epoch growth inequalities, inductive lock-in, and the headline theorem) is completely formalized and machine-checked in standalone Lean 4.24.0 (`Solution.lean`, 6 certified targets, standard axioms only); see [the correspondence audit](review/scope.md).

---

## 1. Exact Problem Formulation and Main Theorem

We follow the frozen specification of FRL-586 (Revision 1, Edition 2026.24), derived from Section 6 (final paragraph, p. 10), Section 2 and Definition 2.3 (pp. 3–4), Section 3 (p. 5), and Section 5 and Appendix D.1 (pp. 10, 21–22) of Shi Feng, Fang-Yi Yu, and Yiling Chen, *Peer Prediction for Learning Agents* (NeurIPS 2022, `arXiv:2208.04433v4`).

Let $D := \{1, 2, 3\}$, let $\mathcal{F} := D^D$ denote the set of all $27$ functions $D \to D$, and let $\operatorname{Sym}(D) \subset \mathcal{F}$ denote the set of all $6$ bijections $D \to D$.

An **admitted signal law** is a probability distribution $P$ on $D^2$ satisfying:
1. **Full support:** $P(i, j) > 0$ for all $(i, j) \in D^2$.
2. **Diagonal dominance:** $\min_{i \in D} P(i, i) > \max_{i, j \in D,\, i \ne j} P(i, j)$.
3. **Categorical covariance sign condition:** writing the marginals $P_X(i) := \sum_{j \in D} P(i, j)$ and $P_Y(j) := \sum_{i \in D} P(i, j)$ and the covariance matrix
   $$\Delta(i, j) := P(i, j) - P_X(i) P_Y(j),$$
   we have $\Delta(i, i) > 0$ for all $i \in D$ and $\Delta(i, j) < 0$ for all $i, j \in D$ with $i \ne j$.

A **mechanism** consists of a finite integer $k \ge 1$ and a sequence of deterministic maps
$$M_t = \big(M_t^{(1)}, M_t^{(2)}\big) : (D^2)^{\min(k, t)} \to [-1, 1]^2 \qquad (t = 1, 2, \dots),$$
chosen before $P$ is revealed (so $k$ and $(M_t)_{t \ge 1}$ do not depend on $P$; $M_t$ may vary with $t$ and may differ between raters).

Given a mechanism $(k, (M_t)_{t \ge 1})$ and an admitted law $P$, the **two-rater unit-rate Hedge learning dynamics** evolve as follows on a probability space $(\Omega, \mathcal{A}, \Pr_P)$ (constructed rigorously via the Ionescu–Tulcea extension theorem on the infinite product trajectory space):
- Let $\mathcal{H}_0 := \{\emptyset, \Omega\}$ and, for $t \ge 1$, let $\mathcal{H}_t := \sigma\big((X_s, Y_s, F_s, G_s)_{1 \le s \le t}\big)$ denote the full joint history through round $t$.
- Cumulative counterfactual scores start at zero:
  $$S_0^{(1)}(f) := 0, \qquad S_0^{(2)}(g) := 0 \qquad \forall f, g \in \mathcal{F}.$$
- At each round $t \ge 1$:
  1. Before observing $(X_t, Y_t)$, Rater 1 draws $F_t \in \mathcal{F}$ and Rater 2 draws $G_t \in \mathcal{F}$ independently conditional on $\mathcal{H}_{t-1}$, using fresh private randomness independent of the signal stream, according to unit-rate Hedge:
     $$\Pr_P(F_t = f \mid \mathcal{H}_{t-1}) = \frac{\exp\big(S_{t-1}^{(1)}(f)\big)}{\sum_{f' \in \mathcal{F}} \exp\big(S_{t-1}^{(1)}(f')\big)}, \qquad \Pr_P(G_t = g \mid \mathcal{H}_{t-1}) = \frac{\exp\big(S_{t-1}^{(2)}(g)\big)}{\sum_{g' \in \mathcal{F}} \exp\big(S_{t-1}^{(2)}(g')\big)}.$$
  2. Independently of $(\mathcal{H}_{t-1}, F_t, G_t)$, the signal pair $(X_t, Y_t) \in D^2$ is drawn from $P$.
  3. The raters simultaneously submit public reports $R_t^{(1)} := F_t(X_t)$ and $R_t^{(2)} := G_t(Y_t)$.
  4. Letting $w(t) := \min(k, t)$ and $I_t := \{t - w(t) + 1, \dots, t\}$ be the round-$t$ scoring window, each rater computes the round-$t$ counterfactual score of every candidate map by substituting that map on every one of its own signals in $I_t$ while holding all peer reports in $I_t$ fixed:
     $$u_t^{(1)}(f) := M_t^{(1)}\!\left(\big(f(X_s), R_s^{(2)}\big)_{s \in I_t}\right), \qquad u_t^{(2)}(g) := M_t^{(2)}\!\left(\big(R_s^{(1)}, g(Y_s)\big)_{s \in I_t}\right),$$
     and updates cumulative counterfactual scores:
     $$S_t^{(1)}(f) := S_{t-1}^{(1)}(f) + u_t^{(1)}(f), \qquad S_t^{(2)}(g) := S_{t-1}^{(2)}(g) + u_t^{(2)}(g).$$

**Theorem 1 (Almost-Sure Convergence to a Common Relabeling).**
With window length $k = 5$ and the explicit $P$-independent mechanism $(M_t)_{t \ge 1}$ constructed in Section 3, for every full-support law $P$ on $D^2$ satisfying the categorical covariance sign condition (3)—and in particular for every admitted law $P$—the measurable event
$$\mathcal{C} := \bigcup_{T = 1}^\infty \bigcup_{\pi \in \operatorname{Sym}(D)} \bigcap_{t = T}^\infty \{F_t = \pi,\ G_t = \pi\}$$
satisfies $\Pr_P(\mathcal{C}) = 1$.

---

## 2. Proof Strategy and Intuition

Two fundamental obstructions prevent naive sequential Correlated Agreement (CA) from working on $D = \{1, 2, 3\}$:
1. **Collapsed equilibria:** Under plain CA ($\mathbf{1}[r_1^{(t-1)} = r_2^{(t-1)}] - \mathbf{1}[r_1^{(t)} = r_2^{(t-1)}]$), any shared $2$-to-$1$ map $g$ (e.g., $g(1) = g(2) = 1$, $g(3) = 2$) is a strict Nash equilibrium because $\Delta(1, 1) + \Delta(1, 2) = -\Delta(1, 3) > 0$. Thus Hedge learners can lock onto non-bijective maps with positive probability.
2. **Coupled multi-agent symmetries:** Even after restricting to $\operatorname{Sym}(D)$, symmetric coupled Hedge dynamics on the $6 \times 6$ coordination game face symmetric saddle manifolds and arbitrary unknown asymmetric marginals and correlations.

Our $k = 5$ mechanism eliminates both obstructions simultaneously via two design ideas:
1. **Surjectivity-gated Correlated Agreement (pathwise bijection dominance):** On each non-overlapping $5$-round block, we multiply the shifted CA score by the $3$-signal surjectivity indicator $\mathbf{1}[\{r^{(1)}, r^{(2)}, r^{(3)}\} = D]$, shifted so the CA factor lies in $[\frac{1}{2}, \frac{3}{2}]$:
   $$\Psi^{(1)}(\mathbf{r}) = \frac{1}{2}\mathbf{1}\big[\{r_1^{(1)}, r_1^{(2)}, r_1^{(3)}\} = D\big]\cdot\Big(1 + \frac{1}{2}\big(\mathbf{1}[r_1^{(4)} = r_2^{(4)}] - \mathbf{1}[r_1^{(5)} = r_2^{(4)}]\big)\Big) \in \left\{0, \frac{1}{4}, \frac{1}{2}, \frac{3}{4}\right\}.$$
   Every non-bijection $f \notin \operatorname{Sym}(D)$ receives score **identically $0$** on every block, whereas every bijection $\pi \in \operatorname{Sym}(D)$ receives at least $\frac{1}{4}\mathbf{1}[\{X^{(1)}, X^{(2)}, X^{(3)}\} = D]$ **pathwise** on every block. Moreover, between any two bijections $\pi_1, \pi_2 \in \operatorname{Sym}(D)$, the surjectivity indicator is identical, so their score difference is an unbiased, non-degenerate CA increment gated by an independent Bernoulli($c_X$) variable.
2. **Alternating super-exponentially growing epochs ($L_e = 2^{e^2}$):** We score only on block boundaries $t = 5m$, partitioning blocks into epochs $e = 1, 2, \dots$ of length $L_e = 2^{e^2}$. During odd epochs only Rater 1 is scored (Rater 2 is frozen); during even epochs only Rater 2 is scored (Rater 1 is frozen). Because the frozen rater's Hedge distribution is constant across the entire epoch, the updating rater's block score vectors are **exactly conditionally i.i.d.** given the finite history before the epoch.
   - For any large $e_0$, epoch $e_0 - 1$ pushes the frozen rater onto $\operatorname{Sym}(D)$ with probability $\ge \frac{2}{3} > \frac{1}{2}$.
   - In epoch $e_0$, pairwise score differences between distinct bijections are sums of $L_{e_0}$ conditionally i.i.d. $5$-point lattice variables with positive mass on $\pm \frac{1}{2}$. An elementary Rademacher mixture coupling (requiring no Berry–Esseen or Fourier analysis) proves anti-concentration: with probability $1 - O(L_{e_0}^{-1/4})$, a unique permutation $\pi^* \in \operatorname{Sym}(D)$ emerges ahead of all other $26$ maps by a margin $> L_{e_0}^{1/4}$.
   - In epoch $e_0 + 1$, the other rater updates against a peer frozen at probability $\ge 1 - 26 e^{-L_{e_0}^{1/4}}$ on $\pi^*$, where $\pi^*$ is the unique strict best response, locking onto $\pi^*$ with margin $\ge \delta_0 L_{e_0 + 1}$.
   - In all subsequent epochs $j \ge e_0 + 2$, inductive lock-in preserves margins $\ge \frac{1}{2} M_j$ at every intermediate round while growing end-of-epoch margins to $\ge \delta_0 L_j$. Because $L_j = 2^{j^2}$ satisfies $\sum_{j \ge e_0 + 2} L_j e^{-c L_{j-2}} \to 0$ as $e_0 \to \infty$, both raters play $F_t = G_t = \pi^*$ on every single round from epoch $e_0 + 2$ onward with probability $\ge 1 - \eta_{e_0} \to 1$. Taking $e_0 \to \infty$ gives $\Pr_P(\mathcal{C}) = 1$.

---

## 3. Explicit Construction of the Mechanism

Fix window length $k := 5$. Define the deterministic epoch lengths and cumulative block counts:
$$L_e := 2^{e^2} \quad (e \ge 1), \qquad N_1 := 0, \qquad N_{e+1} := N_e + L_e = \sum_{j=1}^e 2^{j^2} \quad (e \ge 1).$$
For each epoch $e \ge 1$, let
$$E_e := \{N_e + 1, \dots, N_{e+1}\}, \qquad T_e := \{5 N_e + 1, \dots, 5 N_{e+1}\}$$
be the $L_e$ block indices and $5 L_e$ round indices of epoch $e$, respectively. For every block index $m \ge 1$, let $e(m) \ge 1$ be the unique epoch index with $m \in E_{e(m)}$. Define the active-rater parity
$$r_e := \begin{cases} 1 & \text{if } e \text{ is odd}, \\ 2 & \text{if } e \text{ is even}. \end{cases}$$

Define the two deterministic base maps $\Psi^{(1)}, \Psi^{(2)} : (D^2)^5 \to [0, \frac{3}{4}]$ on $\mathbf{r} = \big((r_1^{(a)}, r_2^{(a)})\big)_{a=1}^5 \in (D^2)^5$ by
$$\Psi^{(1)}(\mathbf{r}) := \frac{1}{2}\,\mathbf{1}\!\left[\{r_1^{(1)}, r_1^{(2)}, r_1^{(3)}\} = D\right]\!\left(1 + \frac{1}{2}\Big(\mathbf{1}\big[r_1^{(4)} = r_2^{(4)}\big] - \mathbf{1}\big[r_1^{(5)} = r_2^{(4)}\big]\Big)\right),$$
$$\Psi^{(2)}(\mathbf{r}) := \frac{1}{2}\,\mathbf{1}\!\left[\{r_2^{(1)}, r_2^{(2)}, r_2^{(3)}\} = D\right]\!\left(1 + \frac{1}{2}\Big(\mathbf{1}\big[r_2^{(4)} = r_1^{(4)}\big] - \mathbf{1}\big[r_2^{(5)} = r_1^{(4)}\big]\Big)\right).$$

Now define the mechanism $(M_t)_{t \ge 1}$ as follows:
- If $5 \nmid t$, set $M_t(\cdot) := (0, 0) \in [-1, 1]^2$.
- If $t = 5m$ ($m \ge 1$, so $\min(k, t) = 5$), set for all $\mathbf{r} \in (D^2)^5$:
  $$M_{5m}(\mathbf{r}) := \begin{cases} \big(\Psi^{(1)}(\mathbf{r}),\, 0\big) & \text{if } e(m) \text{ is odd } (r_{e(m)} = 1), \\ \big(0,\, \Psi^{(2)}(\mathbf{r})\big) & \text{if } e(m) \text{ is even } (r_{e(m)} = 2). \end{cases}$$

**Admissibility of $(k, (M_t))$:**
- $k = 5 \ge 1$ is a single finite integer chosen before $P$.
- Each $M_t : (D^2)^{\min(5, t)} \to [-1, 1]^2$ is deterministic and independent of $P$.
- Since $\mathbf{1}[\{r^{(1)}, r^{(2)}, r^{(3)}\} = D] \in \{0, 1\}$ and $\mathbf{1}[\cdot] - \mathbf{1}[\cdot] \in \{-1, 0, 1\}$, we have $\Psi^{(1)}(\mathbf{r}), \Psi^{(2)}(\mathbf{r}) \in \{0, \frac{1}{4}, \frac{1}{2}, \frac{3}{4}\} \subset [-1, 1]$.

For each block $m \ge 1$ and each candidate map $f, g \in \mathcal{F}$, write the block counterfactual indicators and scores:
$$Z_m^{(1)} := \mathbf{1}\!\left[\{X_{5m-4}, X_{5m-3}, X_{5m-2}\} = D\right], \qquad Z_m^{(2)} := \mathbf{1}\!\left[\{Y_{5m-4}, Y_{5m-3}, Y_{5m-2}\} = D\right],$$
$$\operatorname{CA}_m^{(1)}(f) := \mathbf{1}\big[f(X_{5m-1}) = R_{5m-1}^{(2)}\big] - \mathbf{1}\big[f(X_{5m}) = R_{5m-1}^{(2)}\big],$$
$$\operatorname{CA}_m^{(2)}(g) := \mathbf{1}\big[g(Y_{5m-1}) = R_{5m-1}^{(1)}\big] - \mathbf{1}\big[g(Y_{5m}) = R_{5m-1}^{(1)}\big],$$
$$W_m^{(1)}(f) := \begin{cases} \frac{1}{2} Z_m^{(1)} \big(1 + \frac{1}{2}\operatorname{CA}_m^{(1)}(f)\big) & \text{if } f \in \operatorname{Sym}(D), \\ 0 & \text{if } f \notin \operatorname{Sym}(D), \end{cases}$$
$$W_m^{(2)}(g) := \begin{cases} \frac{1}{2} Z_m^{(2)} \big(1 + \frac{1}{2}\operatorname{CA}_m^{(2)}(g)\big) & \text{if } g \in \operatorname{Sym}(D), \\ 0 & \text{if } g \notin \operatorname{Sym}(D). \end{cases}$$

Observe that for every $f \in \mathcal{F}$ and every $x_1, x_2, x_3 \in D$, $\{f(x_1), f(x_2), f(x_3)\} = D$ holds if and only if $f \in \operatorname{Sym}(D)$ and $\{x_1, x_2, x_3\} = D$ (since $|D| = 3$ is finite, $f$ is surjective iff $f$ is bijective, and if $f$ is not surjective then $|\operatorname{Im}(f)| \le 2 < 3$, so $\{f(x_1), f(x_2), f(x_3)\} \ne D$ always). Hence for every $m \ge 1$:
- If $e(m)$ is odd, $u_{5m}^{(1)}(f) = W_m^{(1)}(f)$ and $u_{5m}^{(2)}(g) = 0$.
- If $e(m)$ is even, $u_{5m}^{(1)}(f) = 0$ and $u_{5m}^{(2)}(g) = W_m^{(2)}(g)$.
- For every round $t \in \{5m - 4, 5m - 3, 5m - 2, 5m - 1\}$, $u_t^{(1)} \equiv 0$ and $u_t^{(2)} \equiv 0$, so $S_{t-1}^{(r)} = S_{5(m-1)}^{(r)}$ for all $t \in \{5m - 4, \dots, 5m\}$ and $r \in \{1, 2\}$.

---

## 4. Preliminary Lemmas

Fix an arbitrary full-support law $P$ on $D^2$ satisfying the categorical covariance sign condition (3) for the remainder of the proof. All probabilities and expectations below are under $\Pr_P$.

Define the following positive constants depending only on $P$:
$$p_{\min} := \min_{i, j \in D} P(i, j), \qquad c_X := 6 P_X(1) P_X(2) P_X(3), \qquad c_Y := 6 P_Y(1) P_Y(2) P_Y(3),$$
$$c_{\min} := \min(c_X, c_Y), \qquad q_0 := \frac{1}{2} c_{\min} p_{\min}^2,$$
$$\gamma_0 := \min_{\tau \in \operatorname{Sym}(D) \setminus \{\mathrm{id}\}} \sum_{i \in D} \big(\Delta(i, i) - \Delta(i, \tau(i))\big),$$
$$\varepsilon_0 := \frac{\gamma_0}{2(\gamma_0 + 2)}, \qquad \delta_0 := \frac{c_{\min} \gamma_0}{16}.$$

Also define the bilinear expected CA payoff function $U : \mathcal{F} \times \mathcal{F} \to [-1, 1]$ by
$$U(f, g) := \sum_{i, j \in D} \Delta(i, j)\,\mathbf{1}[f(i) = g(j)].$$

### Lemma 1 (Constants and Pointwise Score Properties)
For every full-support law $P$ satisfying the categorical covariance sign condition:
1. $0 < p_{\min} \le \frac{1}{9}$, $0 < c_{\min} \le \frac{2}{9}$, $0 < q_0 \le \frac{1}{729} < \frac{1}{2}$, $0 < \gamma_0 < 2$, $0 < \varepsilon_0 < \frac{1}{4}$, and $0 < \delta_0 < \frac{c_{\min}}{8} \le \frac{1}{36}$.
2. For all $f, g \in \mathcal{F}$, $|U(f, g)| \le 1$. For all $\pi^* \in \operatorname{Sym}(D)$ and $\pi \in \operatorname{Sym}(D) \setminus \{\pi^*\}$,
   $$U(\pi^*, \pi^*) - U(\pi, \pi^*) \ge \gamma_0 \qquad \text{and} \qquad U(\pi^*, \pi^*) - U(\pi^*, \pi) \ge \gamma_0.$$
3. For every $m \ge 1$, every $r \in \{1, 2\}$, every $\pi \in \operatorname{Sym}(D)$, and every $h \in \mathcal{F}$:
   - $W_m^{(r)}(h) \in \{0, \frac{1}{4}, \frac{1}{2}, \frac{3}{4}\} \subset [0, \frac{3}{4}]$.
   - If $h \notin \operatorname{Sym}(D)$, then $W_m^{(r)}(\pi) - W_m^{(r)}(h) = W_m^{(r)}(\pi) \in [0, \frac{3}{4}]$ and $W_m^{(r)}(\pi) - W_m^{(r)}(h) \ge \frac{1}{4} Z_m^{(r)}$ deterministically.
   - If $h \in \operatorname{Sym}(D)$, then
     $$W_m^{(r)}(\pi) - W_m^{(r)}(h) = \frac{1}{4} Z_m^{(r)} \big(\operatorname{CA}_m^{(r)}(\pi) - \operatorname{CA}_m^{(r)}(h)\big) \in \left\{-\frac{1}{2}, -\frac{1}{4}, 0, \frac{1}{4}, \frac{1}{2}\right\}.$$
   - In particular, for every $h \in \mathcal{F}$, $W_m^{(r)}(\pi) - W_m^{(r)}(h)$ lies in a deterministic closed interval $[a_h, b_h]$ of length $b_h - a_h \le 1$.

**Proof.**
1. By full support, $P(i, j) > 0$ for all $9$ pairs $(i, j) \in D^2$, so $0 < p_{\min} \le \frac{1}{9} \sum_{i, j} P(i, j) = \frac{1}{9}$. Similarly $P_X(i) > 0$ and $\sum_{i=1}^3 P_X(i) = 1$, so by AM–GM, $0 < c_X = 6 P_X(1) P_X(2) P_X(3) \le 6 (\frac{1}{3})^3 = \frac{2}{9}$, and likewise $0 < c_Y \le \frac{2}{9}$; hence $0 < c_{\min} \le \frac{2}{9}$ and $0 < q_0 = \frac{1}{2} c_{\min} p_{\min}^2 \le \frac{1}{2} \cdot \frac{2}{9} \cdot \frac{1}{81} = \frac{1}{729} < \frac{1}{2}$. For any $\tau \in \operatorname{Sym}(D) \setminus \{\mathrm{id}\}$, there exists $i_0 \in D$ with $\tau(i_0) \ne i_0$; then $\Delta(i_0, i_0) - \Delta(i_0, \tau(i_0)) > 0$ while $\Delta(i, i) - \Delta(i, \tau(i)) \ge 0$ for every $i \in D$, so $\gamma_0 > 0$. Moreover,
   $$\sum_{i \in D} \big(\Delta(i, i) - \Delta(i, \tau(i))\big) = \sum_{i \in D} \big(P(i, i) - P_X(i) P_Y(i) + P_X(i) P_Y(\tau(i)) - P(i, \tau(i))\big) < \sum_{i \in D} P(i, i) + \sum_{i \in D} P_X(i) \le 2,$$
   using $P_X(i) P_Y(i) > 0$, $P(i, \tau(i)) > 0$, and $P_Y(\tau(i)) \le 1$. Thus $0 < \gamma_0 < 2$, which implies $0 < \varepsilon_0 = \frac{\gamma_0}{2(\gamma_0 + 2)} < \frac{2}{2 \cdot 4} = \frac{1}{4}$ and $0 < \delta_0 = \frac{c_{\min} \gamma_0}{16} < \frac{c_{\min}}{8} \le \frac{1}{36}$.
2. Writing $U(f, g) = \sum_{i, j} P(i, j)\mathbf{1}[f(i) = g(j)] - \sum_{i, j} P_X(i) P_Y(j)\mathbf{1}[f(i) = g(j)]$, each sum lies in $[0, 1]$, so $|U(f, g)| \le 1$. For $\pi^*, \pi \in \operatorname{Sym}(D)$ with $\pi \ne \pi^*$:
   - Setting $\tau_1 := (\pi^*)^{-1} \circ \pi \in \operatorname{Sym}(D) \setminus \{\mathrm{id}\}$, we have $\pi(i) = \pi^*(j) \iff j = \tau_1(i)$, so $U(\pi^*, \pi^*) - U(\pi, \pi^*) = \sum_{i \in D} (\Delta(i, i) - \Delta(i, \tau_1(i))) \ge \gamma_0$.
   - Setting $\tau_2 := \pi^{-1} \circ \pi^* \in \operatorname{Sym}(D) \setminus \{\mathrm{id}\}$, we have $\pi^*(i) = \pi(j) \iff j = \tau_2(i)$, so $U(\pi^*, \pi^*) - U(\pi^*, \pi) = \sum_{i \in D} (\Delta(i, i) - \Delta(i, \tau_2(i))) \ge \gamma_0$.
3. Immediate from the definition of $W_m^{(r)}$: $\operatorname{CA}_m^{(r)}(\cdot) \in \{-1, 0, 1\}$, so $1 + \frac{1}{2}\operatorname{CA}_m^{(r)}(\cdot) \in \{\frac{1}{2}, 1, \frac{3}{2}\}$, giving $W_m^{(r)}(\pi) \ge \frac{1}{4} Z_m^{(r)}$ and $W_m^{(r)}(\pi) \in \{0, \frac{1}{4}, \frac{1}{2}, \frac{3}{4}\}$. For $h \notin \operatorname{Sym}(D)$, $W_m^{(r)}(h) = 0$ so $W_m^{(r)}(\pi) - W_m^{(r)}(h) \in [0, \frac{3}{4}]$ (length $\frac{3}{4} \le 1$). For $h \in \operatorname{Sym}(D)$, the constant $\frac{1}{2} Z_m^{(r)}$ cancels, leaving $\frac{1}{4} Z_m^{(r)} (\operatorname{CA}_m^{(r)}(\pi) - \operatorname{CA}_m^{(r)}(h)) \in \frac{1}{4}\{-2, -1, 0, 1, 2\} \subset [-\frac{1}{2}, \frac{1}{2}]$ (length $1$). $\square$

---

### Lemma 2 (Hedge Concentration Under Score Gaps)
Let $S : \mathcal{F} \to \mathbb{R}$ be any function on the $27$-element set $\mathcal{F}$, and define $p(f) := \frac{e^{S(f)}}{\sum_{f' \in \mathcal{F}} e^{S(f')}}$.
1. If $A \subseteq \mathcal{F}$ has $|A| = 6$ and $S(a) - S(b) \ge \log 7$ for all $a \in A$ and all $b \in \mathcal{F} \setminus A$, then $p(A) := \sum_{a \in A} p(a) \ge \frac{2}{3} > \frac{1}{2}$.
2. If $\pi^* \in \mathcal{F}$ and $M \ge 0$ satisfy $S(\pi^*) - S(h) \ge M$ for all $h \in \mathcal{F} \setminus \{\pi^*\}$, then $1 - p(\pi^*) \le 26 e^{-M}$.

**Proof.**
1. Let $s_* := \min_{a \in A} S(a)$. Then $\sum_{a \in A} e^{S(a)} \ge 6 e^{s_*}$, while for every $b \in \mathcal{F} \setminus A$ (there are $21$ such maps), $S(b) \le s_* - \log 7$, so $\sum_{b \notin A} e^{S(b)} \le 21 e^{s_* - \log 7} = 3 e^{s_*}$. Hence
   $$p(A) = \frac{\sum_{a \in A} e^{S(a)}}{\sum_{a \in A} e^{S(a)} + \sum_{b \notin A} e^{S(b)}} \ge \frac{6 e^{s_*}}{6 e^{s_*} + 3 e^{s_*}} = \frac{2}{3} > \frac{1}{2}.$$
2. Dividing numerator and denominator by $e^{S(\pi^*)}$,
   $$1 - p(\pi^*) = \frac{\sum_{h \ne \pi^*} e^{S(h) - S(\pi^*)}}{1 + \sum_{h \ne \pi^*} e^{S(h) - S(\pi^*)}} \le \sum_{h \ne \pi^*} e^{S(h) - S(\pi^*)} \le 26 e^{-M}. \qquad \square$$

---

### Lemma 3 (Finite-Atom Conditional I.I.D. Factorization Within an Epoch)
For every epoch $e \ge 1$, let $\mathcal{G}_e := \mathcal{H}_{5 N_e}$ be the $\sigma$-algebra generated by the finite history $(X_s, Y_s, F_s, G_s)_{1 \le s \le 5 N_e} \in (D^2 \times \mathcal{F}^2)^{5 N_e}$ (with the empty-tuple convention $\mathcal{G}_1 = \mathcal{H}_0 = \{\emptyset, \Omega\}$ when $e = 1$, $N_1 = 0$). Let $r := r_e$ be the updating rater in epoch $e$ and $\bar{r} := 3 - r_e$ be the frozen rater.
1. **Frozen scores:** For every index $s \in \{5 N_e, \dots, 5 N_{e+1}\}$ and every $f \in \mathcal{F}$, $S_s^{(\bar{r})}(f) = S_{5 N_e}^{(\bar{r})}(f)$ is $\mathcal{G}_e$-measurable. In particular, this holds both for $S_{t-1}^{(\bar{r})}$ at every round $t \in T_e$ and for the end-of-epoch score $S_{5 N_{e+1}}^{(\bar{r})}$. Let $p^{(e)} \in \Delta(\mathcal{F})$ be the $\mathcal{G}_e$-measurable Hedge distribution determined by $S_{5 N_e}^{(\bar{r})}$.
2. **Conditional i.i.d. blocks:** For each block $m \in E_e$, let $H_m := G_{5m-1}$ if $r = 1$ and $H_m := F_{5m-1}$ if $r = 2$, and set
   $$\Xi_m := \big(H_m,\ (X_{5m-4}, Y_{5m-4}),\ \dots,\ (X_{5m}, Y_{5m})\big) \in \mathcal{F} \times (D^2)^5.$$
   Let $\mathcal{A}_e$ be the finite partition of $\Omega$ into atoms of $\mathcal{G}_e$ (one per realized prefix in $(D^2 \times \mathcal{F}^2)^{5 N_e}$). For every atom $\alpha \in \mathcal{A}_e$ with $\Pr(\alpha) > 0$, letting $p_\alpha := p^{(e)}(\alpha) \in \Delta(\mathcal{F})$ be the deterministic frozen distribution on $\alpha$, the random variables $(\Xi_m)_{m \in E_e}$ are conditionally i.i.d. given $\alpha$ with common finite-support product law $\mu_\alpha := p_\alpha \otimes P^{\otimes 5}$ on $\mathcal{F} \times (D^2)^5$:
   $$\Pr\big(\Xi_{N_e + 1} = \xi_1, \dots, \Xi_{N_e + L_e} = \xi_{L_e} \;\big|\; \alpha\big) = \prod_{\ell=1}^{L_e} \mu_\alpha(\xi_\ell) \qquad \forall \xi_1, \dots, \xi_{L_e} \in \mathcal{F} \times (D^2)^5.$$
   Moreover, for every $m \in E_e$, $Z_m^{(r)}$ and the score vector $(W_m^{(r)}(h))_{h \in \mathcal{F}}$ are deterministic functions of $\Xi_m$, so $(Z_m^{(r)}, (W_m^{(r)}(h))_{h \in \mathcal{F}})_{m \in E_e}$ are conditionally i.i.d. given $\alpha$.
3. **Marginal moments under $\mu_\alpha$:** Fix any atom $\alpha \in \mathcal{A}_e$ with $\Pr(\alpha) > 0$ and any $m \in E_e$:
   - **(a) Surjectivity rate:** $\Pr(Z_m^{(r)} = 1 \mid \alpha) = c_X$ if $r = 1$ and $c_Y$ if $r = 2$; in both cases $\Pr(Z_m^{(r)} = 1 \mid \alpha) \ge c_{\min}$.
   - **(b) Pairwise lattice mass:** If $p_\alpha(\operatorname{Sym}(D)) \ge \frac{1}{2}$, then for every pair of distinct permutations $\sigma_1 \ne \sigma_2 \in \operatorname{Sym}(D)$, the difference $D_m := W_m^{(r)}(\sigma_1) - W_m^{(r)}(\sigma_2) \in \frac{1}{4}\{-2, -1, 0, 1, 2\}$ satisfies
     $$\Pr\big(D_m = \tfrac{1}{2} \;\big|\; \alpha\big) \ge q_0 \qquad \text{and} \qquad \Pr\big(D_m = -\tfrac{1}{2} \;\big|\; \alpha\big) \ge q_0.$$
   - **(c) Lock-in drift:** If $\pi^* \in \operatorname{Sym}(D)$ satisfies $p_\alpha(\pi^*) \ge 1 - \varepsilon_0$, then for every $h \in \mathcal{F} \setminus \{\pi^*\}$,
     $$\mathbb{E}\big[W_m^{(r)}(\pi^*) - W_m^{(r)}(h) \;\big|\; \alpha\big] \ge 2 \delta_0.$$

**Proof.**
1. For every round $t \in T_e = \{5 N_e + 1, \dots, 5 N_{e+1}\}$, either $5 \nmid t$ (so $M_t \equiv (0, 0)$) or $t = 5m$ with $m \in E_e$ (so $e(m) = e$, hence $M_{5m}^{(\bar{r})} \equiv 0$). Thus $u_t^{(\bar{r})} \equiv 0$ for all $t \in T_e$, and induction on $s \in \{5 N_e, \dots, 5 N_{e+1}\}$ gives $S_s^{(\bar{r})} = S_{5 N_e}^{(\bar{r})}$.
2. We check the single-block conditional law given any atom $\beta$ of $\mathcal{H}_{5(m-1)}$ with $\Pr(\beta) > 0$ and $\beta \subseteq \alpha$ (where $m \in E_e$). Fix $\xi = (h, (x_1, y_1), \dots, (x_5, y_5)) \in \mathcal{F} \times (D^2)^5$. Applying the dynamics sequentially across rounds $5m-4, 5m-3, 5m-2, 5m-1, 5m$:
   - At round $s = 5m - 5 + a$ ($a \in \{1, 2, 3\}$), $(X_s, Y_s)$ is independent of $(\mathcal{H}_{s-1}, F_s, G_s)$ with law $P$, contributing factor $P(x_a, y_a)$.
   - At round $5m - 1$, $H_m$ is drawn conditional on $\mathcal{H}_{5m-2}$ from Hedge using $S_{5m-2}^{(\bar{r})} = S_{5 N_e}^{(\bar{r})}$, which equals $p_\alpha$ on $\beta \subseteq \alpha$, contributing factor $p_\alpha(h)$.
   - At round $5m - 1$, $(X_{5m-1}, Y_{5m-1})$ is independent of $(\mathcal{H}_{5m-2}, F_{5m-1}, G_{5m-1})$ with law $P$, contributing factor $P(x_4, y_4)$.
   - At round $5m$, $(X_{5m}, Y_{5m})$ is independent of $(\mathcal{H}_{5m-1}, F_{5m}, G_{5m})$ with law $P$, contributing factor $P(x_5, y_5)$.
   By the chain rule of conditional probability on finite partitions (summing out the unconditioned draws at intermediate rounds, each summing to $1$), we obtain $\Pr(\Xi_m = \xi \mid \beta) = p_\alpha(h) \prod_{a=1}^5 P(x_a, y_a) = \mu_\alpha(\xi)$. Since $\Xi_{N_e+1}, \dots, \Xi_{N_e+\ell-1}$ are $\mathcal{H}_{5(N_e+\ell-1)}$-measurable, induction on $\ell = 1, \dots, L_e$ yields $\Pr(\Xi_{N_e+1} = \xi_1, \dots, \Xi_{N_e+L_e} = \xi_{L_e} \mid \alpha) = \prod_{\ell=1}^{L_e} \mu_\alpha(\xi_\ell)$.
3. We prove (a)–(c) for $r = 2$ (so $\bar{r} = 1$, $H_m = F_{5m-1}$); the case $r = 1$ is identical with the roles of $X$ and $Y$ exchanged.
   - **(a)** Under $\mu_\alpha$, $Y_{5m-4}, Y_{5m-3}, Y_{5m-2}$ are i.i.d. with law $P_Y$, so $\Pr(\{Y_{5m-4}, Y_{5m-3}, Y_{5m-2}\} = D \mid \alpha) = \sum_{\pi \in \operatorname{Sym}(D)} P_Y(\pi(1)) P_Y(\pi(2)) P_Y(\pi(3)) = 6 P_Y(1) P_Y(2) P_Y(3) = c_Y \ge c_{\min}$.
   - **(b)** Let $\sigma_1 \ne \sigma_2 \in \operatorname{Sym}(D)$. Since $\sigma_1, \sigma_2$ are distinct bijections, there exists $s^* \in D$ such that $y_1 := \sigma_1^{-1}(s^*) \ne \sigma_2^{-1}(s^*) =: y_2$. By Lemma 1(3),
     $$D_m = \frac{1}{4} Z_m^{(2)} \Big(\mathbf{1}[\sigma_1(Y_{5m-1}) = R_{5m-1}^{(1)}] - \mathbf{1}[\sigma_1(Y_{5m}) = R_{5m-1}^{(1)}] - \mathbf{1}[\sigma_2(Y_{5m-1}) = R_{5m-1}^{(1)}] + \mathbf{1}[\sigma_2(Y_{5m}) = R_{5m-1}^{(1)}]\Big),$$
     where $R_{5m-1}^{(1)} = F_{5m-1}(X_{5m-1})$. On the event
     $$\Omega_+ := \{Z_m^{(2)} = 1\} \cap \{F_{5m-1} \in \operatorname{Sym}(D),\ F_{5m-1}(X_{5m-1}) = s^*,\ Y_{5m-1} = y_1\} \cap \{Y_{5m} = y_2\},$$
     injectivity of $\sigma_1, \sigma_2$ gives $\sigma_1(y_1) = s^* \ne \sigma_1(y_2)$ and $\sigma_2(y_2) = s^* \ne \sigma_2(y_1)$, hence $D_m = \frac{1}{4}(1 - 0 - 0 + 1) = \frac{1}{2}$. Because $(Y_{5m-4}, Y_{5m-3}, Y_{5m-2})$, $(F_{5m-1}, X_{5m-1}, Y_{5m-1})$, and $Y_{5m}$ are mutually independent under $\mu_\alpha$,
     $$\Pr(\Omega_+ \mid \alpha) = c_Y \cdot \left(\sum_{f \in \operatorname{Sym}(D)} p_\alpha(f)\, P\big(f^{-1}(s^*), y_1\big)\right) \cdot P_Y(y_2) \ge c_Y \cdot \big(p_\alpha(\operatorname{Sym}(D))\, p_{\min}\big) \cdot p_{\min} \ge \frac{1}{2} c_{\min} p_{\min}^2 = q_0,$$
     using $P_Y(y_2) = \sum_{i \in D} P(i, y_2) \ge 3 p_{\min} > p_{\min}$ and $p_\alpha(\operatorname{Sym}(D)) \ge \frac{1}{2}$. Swapping $y_1$ and $y_2$ defines the event $\Omega_-$ on which $D_m = \frac{1}{4}(0 - 1 - 1 + 0) = -\frac{1}{2}$ with $\Pr(\Omega_- \mid \alpha) \ge q_0$.
   - **(c)** Let $\pi^* \in \operatorname{Sym}(D)$ with $p_\alpha(\pi^*) \ge 1 - \varepsilon_0$.
     - If $h \notin \operatorname{Sym}(D)$, then by Lemma 1(3) and Lemma 1(1), $\mathbb{E}[W_m^{(2)}(\pi^*) - W_m^{(2)}(h) \mid \alpha] \ge \frac{1}{4} \Pr(Z_m^{(2)} = 1 \mid \alpha) \ge \frac{c_{\min}}{4} > \frac{c_{\min} \gamma_0}{8} = 2 \delta_0$.
     - If $h \in \operatorname{Sym}(D) \setminus \{\pi^*\}$, independence of $Z_m^{(2)}$ from $(F_{5m-1}, X_{5m-1}, Y_{5m-1}, Y_{5m})$ under $\mu_\alpha$ gives
       $$\mathbb{E}\big[W_m^{(2)}(\pi^*) - W_m^{(2)}(h) \;\big|\; \alpha\big] = \frac{c_Y}{4} \sum_{f \in \mathcal{F}} p_\alpha(f)\,\Big(\mathbb{E}[\operatorname{CA}_m^{(2)}(\pi^*) \mid F_{5m-1} = f, \alpha] - \mathbb{E}[\operatorname{CA}_m^{(2)}(h) \mid F_{5m-1} = f, \alpha]\Big).$$
       For every $f, g \in \mathcal{F}$, since $(X_{5m-1}, Y_{5m-1}) \sim P$ and $Y_{5m} \sim P_Y$ is independent of $(X_{5m-1}, Y_{5m-1})$,
       $$\mathbb{E}\big[\operatorname{CA}_m^{(2)}(g) \;\big|\; F_{5m-1} = f, \alpha\big] = \sum_{i, j \in D} P(i, j)\,\mathbf{1}[g(j) = f(i)] - \sum_{i, j \in D} P_X(i) P_Y(j)\,\mathbf{1}[g(j) = f(i)] = U(f, g).$$
       By Lemma 1(2), $U(\pi^*, \pi^*) - U(\pi^*, h) \ge \gamma_0$, while for every $f \ne \pi^*$, $|U(f, \pi^*) - U(f, h)| \le 2$. Hence
       $$\sum_{f \in \mathcal{F}} p_\alpha(f)\big(U(f, \pi^*) - U(f, h)\big) \ge p_\alpha(\pi^*) \gamma_0 - 2(1 - p_\alpha(\pi^*)) \ge (1 - \varepsilon_0)\gamma_0 - 2\varepsilon_0 = \frac{\gamma_0}{2},$$
       since $\varepsilon_0 = \frac{\gamma_0}{2(\gamma_0 + 2)}$. Multiplying by $\frac{c_Y}{4} \ge \frac{c_{\min}}{4}$ yields $\mathbb{E}[W_m^{(2)}(\pi^*) - W_m^{(2)}(h) \mid \alpha] \ge \frac{c_{\min} \gamma_0}{8} = 2 \delta_0$. $\square$

---

### Lemma 4 (Hoeffding's Inequality)
Let $n \ge 1$, and let $V_1, \dots, V_n$ be independent real random variables with $V_i \in [a_i, b_i]$ almost surely and $b_i - a_i \le 1$ for every $i = 1, \dots, n$. Then for every $t \ge 0$,
$$\Pr\!\left(\sum_{i=1}^n (V_i - \mathbb{E}[V_i]) \le -t\right) \le \exp\!\left(-\frac{2 t^2}{n}\right).$$

**Proof.** Standard Chernoff–Hoeffding bound: by Hoeffding's lemma, for every $\lambda \ge 0$ and $V \in [a, b]$ with $b - a \le 1$, $\mathbb{E}[e^{-\lambda(V - \mathbb{E}[V])}] \le e^{\lambda^2 (b-a)^2 / 8} \le e^{\lambda^2 / 8}$. By independence and Markov's inequality, $\Pr(\sum (V_i - \mathbb{E}[V_i]) \le -t) \le e^{-\lambda t} \prod_{i=1}^n e^{\lambda^2 / 8} = e^{-\lambda t + n \lambda^2 / 8}$. Choosing $\lambda = 4t / n \ge 0$ gives $\exp(-2 t^2 / n)$. $\square$

---

### Lemma 5 (Central Binomial Bound)
For every integer $m \ge 1$ and every integer $0 \le b \le m$,
$$\binom{m}{b} 2^{-m} \le \frac{1}{\sqrt{m}}.$$

**Proof.**
By unimodality of binomial coefficients ($\frac{\binom{m}{b+1}}{\binom{m}{b}} = \frac{m-b}{b+1} \ge 1 \iff 2b \le m - 1$), it suffices to bound $b = \lfloor m / 2 \rfloor$.
- **Even $m = 2n$ ($n \ge 1$):** Observe that $\binom{2n}{n} 4^{-n} = \prod_{j=1}^n \frac{2j - 1}{2j}$. For each $j \ge 1$, $(2j - 1)(2j + 1) = 4j^2 - 1 < 4j^2$, so $\frac{2j - 1}{2j} < \frac{2j}{2j + 1}$, and therefore
  $$\left(\binom{2n}{n} 4^{-n}\right)^2 = \prod_{j=1}^n \left(\frac{2j - 1}{2j}\right)^2 \le \prod_{j=1}^n \left(\frac{2j - 1}{2j} \cdot \frac{2j}{2j + 1}\right) = \frac{1}{2n + 1} < \frac{1}{2n} = \frac{1}{m}.$$
  Taking square roots gives $\binom{2n}{n} 4^{-n} \le \frac{1}{\sqrt{2n+1}} < \frac{1}{\sqrt{m}}$.
- **Odd $m = 2n + 1$ ($n \ge 0$):** For $n = 0$, $\binom{1}{0} 2^{-1} = \frac{1}{2} \le 1 = \frac{1}{\sqrt{1}}$. For $n \ge 1$,
  $$\binom{2n+1}{n} 2^{-(2n+1)} = \frac{2n+1}{2(n+1)} \binom{2n}{n} 4^{-n} < \binom{2n}{n} 4^{-n} \le \frac{1}{\sqrt{2n+1}} = \frac{1}{\sqrt{m}}. \qquad \square$$

---

### Lemma 6 (Elementary Anti-Concentration for $5$-Point Lattice I.I.D. Sums)
Let $D_1, \dots, D_L$ be i.i.d. random variables taking values in $\frac{1}{4}\{-2, -1, 0, 1, 2\}$ such that
$$p_+ := \Pr\big(D_1 = \tfrac{1}{2}\big) \ge q \qquad \text{and} \qquad p_- := \Pr\big(D_1 = -\tfrac{1}{2}\big) \ge q$$
for some $q \in (0, \frac{1}{2})$. Then for every $a \in \mathbb{R}$ and every $K \ge 0$,
$$\Pr\!\left(\left|a + \sum_{m=1}^L D_m\right| \le K\right) \le \frac{2K + 1}{\sqrt{q L}} + \exp(-2 q^2 L).$$

**Proof.**
If $q L < 1$, then $\frac{2K + 1}{\sqrt{q L}} > 1$ and the inequality holds trivially; assume $q L \ge 1$.
Set $Y_m := 4 D_m \in \{-2, -1, 0, 1, 2\}$, so the event is $\{|4a + \sum_{m=1}^L Y_m| \le 4K\}$. Define a residual probability distribution $\nu_{\mathrm{res}}$ on $\{-2, -1, 0, 1, 2\}$ by
$$\nu_{\mathrm{res}}(2) := \frac{p_+ - q}{1 - 2q}, \qquad \nu_{\mathrm{res}}(-2) := \frac{p_- - q}{1 - 2q}, \qquad \nu_{\mathrm{res}}(j) := \frac{\Pr(Y_1 = j)}{1 - 2q} \quad (j \in \{-1, 0, 1\}).$$
Since $0 < 2q < 1$ and $p_+, p_- \ge q$, all weights are nonnegative and sum to $\frac{(p_+ - q) + (p_- - q) + (1 - p_+ - p_-)}{1 - 2q} = 1$.

On a finite product space, let $(C_m, \varepsilon_m, \tilde{Y}_m)_{m=1}^L$ be i.i.d. triples with $C_m, \varepsilon_m, \tilde{Y}_m$ mutually independent, $C_m \sim \operatorname{Bernoulli}(2q)$, $\varepsilon_m \sim \operatorname{Unif}(\{-1, +1\})$, and $\tilde{Y}_m \sim \nu_{\mathrm{res}}$, and define
$$Y_m' := C_m \cdot (2 \varepsilon_m) + (1 - C_m) \cdot \tilde{Y}_m.$$
A direct check shows $\Pr(Y_m' = 2) = 2q \cdot \frac{1}{2} + (1 - 2q) \nu_{\mathrm{res}}(2) = p_+$, $\Pr(Y_m' = -2) = 2q \cdot \frac{1}{2} + (1 - 2q) \nu_{\mathrm{res}}(-2) = p_-$, and $\Pr(Y_m' = j) = (1 - 2q) \nu_{\mathrm{res}}(j) = \Pr(Y_1 = j)$ for $j \in \{-1, 0, 1\}$. Thus $(Y_1', \dots, Y_L') \stackrel{d}{=} (Y_1, \dots, Y_L)$.

Let $M := \sum_{m=1}^L C_m$ and $R := 4a + \sum_{m=1}^L (1 - C_m) \tilde{Y}_m$. Since $(\varepsilon_1, \dots, \varepsilon_L)$ is independent of $(C_1, \dots, C_L, \tilde{Y}_1, \dots, \tilde{Y}_L)$, conditional on any realization $(c, \tilde{y})$ with $m := \sum_{i=1}^L c_i \ge 1$, the sum $B := \sum_{i : c_i = 1} \frac{\varepsilon_i + 1}{2}$ has law $\operatorname{Binomial}(m, \frac{1}{2})$ and satisfies
$$4a + \sum_{i=1}^L Y_i' = R + 2(2B - m) = (R - 2m) + 4B.$$
Let $\mathcal{B}(R, m) := \{b \in \{0, \dots, m\} : |(R - 2m) + 4b| \le 4K\}$. For any $b_1, b_2 \in \mathcal{B}(R, m)$, $|4(b_1 - b_2)| \le 8K$, so $|b_1 - b_2| \le 2K$. Hence $\mathcal{B}(R, m)$ contains at most $\lfloor 2K \rfloor + 1 \le 2K + 1$ integers. By Lemma 5, each $b \in \{0, \dots, m\}$ has $\Pr(B = b) = \binom{m}{b} 2^{-m} \le \frac{1}{\sqrt{m}}$, so
$$\Pr\!\left(\left|4a + \sum_{i=1}^L Y_i'\right| \le 4K \;\middle|\; C = c,\, \tilde{Y} = \tilde{y}\right) \le \frac{2K + 1}{\sqrt{m}}.$$
Averaging over $(C, \tilde{Y})$ and splitting on $\{M \ge q L\}$ versus $\{M < q L\}$ gives
$$\Pr\!\left(\left|a + \sum_{m=1}^L D_m\right| \le K\right) \le \frac{2K + 1}{\sqrt{q L}} + \Pr(M < q L).$$
Since $M = \sum_{m=1}^L C_m$ with $C_m \in [0, 1]$ i.i.d. and $\mathbb{E}[M] = 2 q L$, Lemma 4 gives $\Pr(M < q L) = \Pr(M - \mathbb{E}[M] < -q L) \le \exp(-2 q^2 L)$. $\square$

---

### Lemma 7 (Elementary Growth Bounds for $L_e = 2^{e^2}$)
Recall $L_e = 2^{e^2}$ and $N_e = \sum_{j=1}^{e-1} L_j$ (with $N_1 = 0$).
1. For every integer $e \ge 2$, $N_e < 2 L_{e-1}$.
2. For every integer $e \ge 6$, $(e + 2)^2 \log 2 < \frac{1}{4} L_e^{1/4}$.
3. For every integer $j \ge 6$, $L_{j-2} \ge j^2 \cdot 2^j$.
4. For every integer $m_0 \ge 1$ and every real $a > 0$ with $a L_{m_0} \ge \log 2$,
   $$\sum_{n = m_0}^\infty \exp(-a L_n) \le 2 \exp(-a L_{m_0}).$$
5. Let $E^*(P) \ge 6$ be any integer threshold (in particular the smallest integer $e \ge 6$, or the explicit ceiling $\max(6, \lceil 24/\delta_0 \rceil + 3, \lceil \log(26/\varepsilon_0) \rceil)$ used in `Solution.lean`) such that every $e \ge E^*(P)$ satisfies the two conditions:
   $$\text{(C1)}\quad 2^{e - 3} \ge \frac{24}{\delta_0}, \qquad\qquad \text{(C2)}\quad L_e^{1/4} = 2^{e^2 / 4} \ge \log\!\left(\frac{26}{\varepsilon_0}\right).$$
   Then for every integer $e \ge E^*(P)$, all of the following hold simultaneously:
   - **(T1)** $\frac{c_{\min}}{16} L_{e-1} \ge \frac{3}{2} L_{e-2}$ and $\frac{c_{\min}}{16} L_e \ge \frac{3}{2} L_{e-1}$.
   - **(T2)** $\frac{c_{\min}}{16} L_{e-1} \ge \log 7$.
   - **(T3)** $\frac{c_{\min}}{16} L_e > L_e^{1/4}$.
   - **(T4)** $26 \exp(-L_e^{1/4}) \le \varepsilon_0$.
   - **(T5)** $\frac{1}{2} \delta_0 L_{e+1} \ge \frac{3}{2} L_e$, and for every $j \ge e + 2$, $\delta_0 L_{j-1} \ge \log(\frac{26}{\varepsilon_0})$ and $\delta_0 L_{j-1} \ge M_j$, where $M_{e+2} := L_e^{1/4}$ and $M_j := \delta_0 L_{j-2}$ for $j \ge e + 3$.
   - **(T6)** For every $j \ge e + 3$, $j^2 \log 2 \le \frac{\delta_0}{4} L_{j-2}$.
   - **(T7)** Each of $2 \delta_0^2 L_{e+1}$, $4 \delta_0^2 L_{e+1}$, $2 \delta_0^2 L_{e+3}$, and $\frac{\delta_0}{4} L_{e+1}$ is at least $\log 2$.

**Proof.**
1. Since $j \mapsto j^2$ is strictly increasing on $\{1, \dots, e - 1\}$, the powers $2^{j^2}$ are distinct elements of $\{2^0, 2^1, \dots, 2^{(e-1)^2}\}$, so $N_e = \sum_{j=1}^{e-1} 2^{j^2} \le \sum_{k=0}^{(e-1)^2} 2^k = 2 \cdot 2^{(e-1)^2} - 1 < 2 L_{e-1}$.
2. We prove $256 (e + 2)^8 \le 2^{e^2}$ by induction on $e \ge 6$. For $e = 6$, $256 \cdot 8^8 = 2^8 \cdot 2^{24} = 2^{32} \le 2^{36}$. For the induction step ($e \ge 6$), $e + 3 < 2(e + 2)$ implies $(e + 3)^8 < 2^8 (e + 2)^8$, while $2^{(e+1)^2} = 2^{2e+1} \cdot 2^{e^2} \ge 2^{13} \cdot 2^{e^2} > 2^8 \cdot 2^{e^2}$, so $256 (e+3)^8 < 2^8 \cdot 256 (e+2)^8 \le 2^8 \cdot 2^{e^2} < 2^{(e+1)^2}$. Taking fourth roots yields $4(e+2)^2 \le 2^{e^2 / 4} = L_e^{1/4}$, and since $\log 2 < 1$, $(e+2)^2 \log 2 < (e+2)^2 \le \frac{1}{4} L_e^{1/4}$.
3. First, $2^j \ge j^2$ for all $j \ge 4$ by induction: $2^4 = 16 = 4^2$, and for $j \ge 4$, $2^{j+1} \ge 2j^2 = (j+1)^2 + (j-1)^2 - 2 \ge (j+1)^2 + 7 > (j+1)^2$. Second, for $j \ge 6$, $(j-2)^2 - 2j = (j-3)^2 - 5 \ge 4 > 0$, so $(j-2)^2 \ge 2j$. Hence $L_{j-2} = 2^{(j-2)^2} \ge 2^{2j} = 2^j \cdot 2^j \ge j^2 \cdot 2^j$.
4. For every $k \ge 1$, $(m_0 + k - 1)^2 - m_0^2 = (k - 1)(2 m_0 + k - 1) \ge k - 1$, and $2^{k-1} \ge k$ for all $k \ge 1$; hence $L_{m_0 + k - 1} \ge k L_{m_0}$. Therefore
   $$\sum_{n = m_0}^\infty \exp(-a L_n) = \sum_{k=1}^\infty \exp(-a L_{m_0 + k - 1}) \le \sum_{k=1}^\infty \exp(-a L_{m_0} k) = \frac{\exp(-a L_{m_0})}{1 - \exp(-a L_{m_0})} \le 2 \exp(-a L_{m_0}),$$
   since $a L_{m_0} \ge \log 2 \implies 1 - e^{-a L_{m_0}} \ge \frac{1}{2}$.
5. Fix $e \ge E^*(P) \ge 6$ and recall from Lemma 1(1) that $0 < \delta_0 < \frac{c_{\min}}{8} \le \frac{1}{36}$.
   - **(T1):** $L_{e-1} / L_{e-2} = 2^{2e-3} > 2^{e-3} \ge \frac{24}{\delta_0} > \frac{24}{c_{\min}}$, giving $\frac{c_{\min}}{16} L_{e-1} \ge \frac{3}{2} L_{e-2}$; similarly $L_e / L_{e-1} = 2^{2e-1} > \frac{24}{c_{\min}}$.
   - **(T2):** For $e \ge 6$, $(e-1)^2 - (e-3) = e(e-3) + 4 \ge 22 > 4$, so $L_{e-1} > 16 \cdot 2^{e-3} \ge \frac{16 \cdot 24}{\delta_0} > \frac{16 \cdot 24}{c_{\min}}$, whence $\frac{c_{\min}}{16} L_{e-1} > 24 > \log 7$.
   - **(T3):** For $e \ge 6$, $\frac{3}{4} e^2 - (e - 3) = \frac{3}{4} e(e - \frac{4}{3}) + 3 > 0$, so $L_e^{3/4} > 2^{e-3} \ge \frac{24}{\delta_0} > \frac{16}{c_{\min}}$, i.e., $\frac{c_{\min}}{16} L_e > L_e^{1/4}$.
   - **(T4):** Directly equivalent to (C2).
   - **(T5):** $L_{e+1} / L_e = 2^{2e+1} > 2^{e-3} \ge \frac{24}{\delta_0} > \frac{3}{\delta_0}$, so $\frac{1}{2} \delta_0 L_{e+1} \ge \frac{3}{2} L_e$. Consequently, $\delta_0 L_{e+1} \ge 3 L_e > L_e^{1/4} \ge \log(\frac{26}{\varepsilon_0})$. Thus for $j = e + 2$, $\delta_0 L_{j-1} = \delta_0 L_{e+1} > L_e^{1/4} = M_{e+2}$ and $\delta_0 L_{j-1} \ge \log(\frac{26}{\varepsilon_0})$; for $j \ge e + 3$, $L_{j-1} > L_{j-2} \ge L_{e+1}$ gives $\delta_0 L_{j-1} > \delta_0 L_{j-2} = M_j$ and $\delta_0 L_{j-1} > \delta_0 L_{e+1} \ge \log(\frac{26}{\varepsilon_0})$.
   - **(T6):** By (C1), $2^e = 8 \cdot 2^{e-3} \ge \frac{192}{\delta_0} > \frac{4 \log 2}{\delta_0}$. For every $j \ge e + 3 \ge 9$, part 3 gives $L_{j-2} / j^2 \ge 2^j > 2^e > \frac{4 \log 2}{\delta_0}$, i.e., $j^2 \log 2 \le \frac{\delta_0}{4} L_{j-2}$.
   - **(T7):** From $2^e > \frac{4 \log 2}{\delta_0}$ we have $\delta_0 > 4 (\log 2) 2^{-e}$, so
     $$2 \delta_0^2 L_{e+1} > 2 \cdot 16 (\log 2)^2 2^{-2e} \cdot 2^{e^2 + 2e + 1} = 64 (\log 2)^2 \cdot 2^{e^2} > \log 2$$
     (as $\log 2 > \frac{1}{2}$ implies $64 \log 2 > 32 > 1$). Since $L_{e+3} > L_{e+1}$, $4 \delta_0^2 > 2 \delta_0^2$, and $\delta_0 < \frac{1}{36} < \frac{1}{8}$ implies $\frac{\delta_0}{4} > 2 \delta_0^2$, all four quantities exceed $\log 2$. $\square$

---

## 5. Proof of Theorem 1

Fix a full-support law $P$ satisfying the categorical covariance sign condition and any integer $e_0 \ge E^*(P)$ (from Lemma 7(5)). We construct a measurable event $\mathcal{E}_{e_0} \subseteq \mathcal{C}$ and prove an explicit upper bound $\Pr_P(\mathcal{E}_{e_0}^c) \le \eta_{e_0}$ with $\lim_{e_0 \to \infty} \eta_{e_0} = 0$.

Throughout, for any epoch $e \ge 2$, any $r \in \{1, 2\}$, and any $f, h \in \mathcal{F}$, since $W_m^{(r)} \in [0, \frac{3}{4}]$ on each of the $N_e$ blocks before epoch $e$, Lemma 7(1) gives the deterministic prior-history bound
$$S_{5 N_e}^{(r)}(f) - S_{5 N_e}^{(r)}(h) \ge -\frac{3}{4} N_e > -\frac{3}{2} L_{e-1}. \tag{$\star$}$$

---

### Step 1 (Epoch $e_0 - 1$: Bijection Suppression for Rater $r_{e_0 - 1}$)
Define the $\mathcal{G}_{e_0}$-measurable event
$$A_1 := \left\{\sum_{m \in E_{e_0 - 1}} Z_m^{(r_{e_0 - 1})} \ge \frac{c_{\min}}{2} L_{e_0 - 1}\right\}.$$
- **Failure probability:** Conditional on any positive-probability atom $\alpha$ of $\mathcal{G}_{e_0 - 1}$, by Lemma 3(2)–(3a), the indicators $(Z_m^{(r_{e_0 - 1})})_{m \in E_{e_0 - 1}}$ are i.i.d. in $[0, 1]$ with mean $\ge c_{\min}$. By Lemma 4,
  $$\Pr(A_1^c \mid \alpha) \le \exp\!\left(-\frac{2 (\frac{c_{\min}}{2} L_{e_0 - 1})^2}{L_{e_0 - 1}}\right) = \exp\!\left(-\frac{c_{\min}^2}{2} L_{e_0 - 1}\right).$$
  Summing over all $\alpha \in \mathcal{A}_{e_0 - 1}$ with $\Pr(\alpha) > 0$ gives
  $$\Pr(A_1^c) \le \exp\!\left(-\frac{c_{\min}^2}{2} L_{e_0 - 1}\right). \tag{1}$$
- **Consequence on $A_1$:** For every $\pi \in \operatorname{Sym}(D)$ and every $h \notin \operatorname{Sym}(D)$, combining $(\star)$ at $e = e_0 - 1$ (note $e_0 - 1 \ge 5 \ge 2$), Lemma 1(3), and Lemma 7(5)(T1)–(T2), we obtain on $A_1$:
  $$S_{5 N_{e_0}}^{(r_{e_0 - 1})}(\pi) - S_{5 N_{e_0}}^{(r_{e_0 - 1})}(h) \ge \frac{1}{4} \sum_{m \in E_{e_0 - 1}} Z_m^{(r_{e_0 - 1})} - \frac{3}{2} L_{e_0 - 2} \ge \frac{c_{\min}}{8} L_{e_0 - 1} - \frac{3}{2} L_{e_0 - 2} \ge \frac{c_{\min}}{16} L_{e_0 - 1} \ge \log 7.$$
  By Lemma 2(1), the frozen distribution $p^{(e_0)}$ of rater $r_{e_0 - 1} = 3 - r_{e_0}$ during epoch $e_0$ satisfies $p^{(e_0)}(\operatorname{Sym}(D)) \ge \frac{2}{3} > \frac{1}{2}$ on every atom $\alpha \in \mathcal{A}_{e_0}$ contained in $A_1$.

---

### Step 2 (Epoch $e_0$: Anti-Concentration Symmetry Breaking)
Set $r := r_{e_0}$ and define two $\mathcal{G}_{e_0 + 1}$-measurable events:
$$A_{2a} := \left\{\sum_{m \in E_{e_0}} Z_m^{(r)} \ge \frac{c_{\min}}{2} L_{e_0}\right\},$$
$$A_{2b} := \bigcap_{\{\sigma_1, \sigma_2\} \subset \operatorname{Sym}(D),\, \sigma_1 \ne \sigma_2} \left\{\big|S_{5 N_{e_0 + 1}}^{(r)}(\sigma_1) - S_{5 N_{e_0 + 1}}^{(r)}(\sigma_2)\big| > L_{e_0}^{1/4}\right\}.$$
Fix any atom $\alpha \in \mathcal{A}_{e_0}$ with $\Pr(\alpha) > 0$ and $\alpha \subseteq A_1$.
- **Bound on $A_{2a}^c$:** Exactly as in Step 1, Lemma 3(2)–(3a) and Lemma 4 yield $\Pr(A_{2a}^c \mid \alpha) \le \exp(-\frac{c_{\min}^2}{2} L_{e_0})$. Summing over $\alpha \subseteq A_1$ gives
  $$\Pr(A_1 \cap A_{2a}^c) \le \exp\!\left(-\frac{c_{\min}^2}{2} L_{e_0}\right). \tag{2}$$
- **Bound on $A_{2b}^c$:** For each of the $\binom{6}{2} = 15$ unordered pairs $\{\sigma_1, \sigma_2\} \subset \operatorname{Sym}(D)$ with $\sigma_1 \ne \sigma_2$, we have
  $$S_{5 N_{e_0 + 1}}^{(r)}(\sigma_1) - S_{5 N_{e_0 + 1}}^{(r)}(\sigma_2) = a_{\alpha} + \sum_{m \in E_{e_0}} D_m,$$
  where $a_\alpha := S_{5 N_{e_0}}^{(r)}(\sigma_1) - S_{5 N_{e_0}}^{(r)}(\sigma_2)$ is constant on $\alpha$, and $D_m := W_m^{(r)}(\sigma_1) - W_m^{(r)}(\sigma_2)$. Since $p_\alpha(\operatorname{Sym}(D)) \ge \frac{1}{2}$ on $\alpha \subseteq A_1$, Lemma 3(2)–(3b) shows that $(D_m)_{m \in E_{e_0}}$ are conditionally i.i.d. given $\alpha$ in $\frac{1}{4}\{-2, -1, 0, 1, 2\}$ with $\Pr(D_m = \pm \frac{1}{2} \mid \alpha) \ge q_0$. Applying Lemma 6 with $q = q_0 \in (0, \frac{1}{2})$ and $K = L_{e_0}^{1/4}$ (and noting $2 L_{e_0}^{1/4} + 1 \le 3 L_{e_0}^{1/4}$ since $L_{e_0} \ge 1$) gives
  $$\Pr\!\left(\big|S_{5 N_{e_0 + 1}}^{(r)}(\sigma_1) - S_{5 N_{e_0 + 1}}^{(r)}(\sigma_2)\big| \le L_{e_0}^{1/4} \;\middle|\; \alpha\right) \le \frac{2 L_{e_0}^{1/4} + 1}{\sqrt{q_0 L_{e_0}}} + \exp(-2 q_0^2 L_{e_0}) \le \frac{3}{\sqrt{q_0}\, L_{e_0}^{1/4}} + \exp(-2 q_0^2 L_{e_0}).$$
  Taking a union bound over all $15$ pairs and summing over $\alpha \subseteq A_1$ yields
  $$\Pr(A_1 \cap A_{2b}^c) \le 15\!\left(\frac{3}{\sqrt{q_0}\, L_{e_0}^{1/4}} + \exp(-2 q_0^2 L_{e_0})\right). \tag{3}$$
- **Consequence on $A_1 \cap A_{2a} \cap A_{2b}$:** Define the $\mathcal{G}_{e_0 + 1}$-measurable random permutation $\pi^* \in \operatorname{Sym}(D)$ to be a maximizer of $S_{5 N_{e_0 + 1}}^{(r)}(\sigma)$ over $\sigma \in \operatorname{Sym}(D)$ (unique on $A_1 \cap A_{2a} \cap A_{2b}$). On $A_1 \cap A_{2a} \cap A_{2b}$:
  - For every $\sigma \in \operatorname{Sym}(D) \setminus \{\pi^*\}$, $A_{2b}$ and maximality of $\pi^*$ give $S_{5 N_{e_0 + 1}}^{(r)}(\pi^*) - S_{5 N_{e_0 + 1}}^{(r)}(\sigma) > L_{e_0}^{1/4}$.
  - For every $h \notin \operatorname{Sym}(D)$, $(\star)$ at $e = e_0$, Lemma 1(3), $A_{2a}$, and Lemma 7(5)(T1),(T3) give
    $$S_{5 N_{e_0 + 1}}^{(r)}(\pi^*) - S_{5 N_{e_0 + 1}}^{(r)}(h) \ge \frac{c_{\min}}{8} L_{e_0} - \frac{3}{2} L_{e_0 - 1} \ge \frac{c_{\min}}{16} L_{e_0} > L_{e_0}^{1/4}.$$
  Hence for **every** $h \in \mathcal{F} \setminus \{\pi^*\}$,
  $$S_{5 N_{e_0 + 1}}^{(r)}(\pi^*) - S_{5 N_{e_0 + 1}}^{(r)}(h) > L_{e_0}^{1/4}.$$
  By Lemma 2(2) and Lemma 7(5)(T4), on every atom $\alpha \in \mathcal{A}_{e_0 + 1}$ contained in $A_1 \cap A_{2a} \cap A_{2b}$, the frozen distribution $p_\alpha$ of rater $r_{e_0}$ during epoch $e_0 + 1$ satisfies
  $$p_\alpha(\pi^*) \ge 1 - 26 \exp(-L_{e_0}^{1/4}) \ge 1 - \varepsilon_0.$$

---

### Step 3 (Epoch $e_0 + 1$: First Lock-In of Rater $r_{e_0 + 1}$ onto $\pi^*$)
Set $r' := r_{e_0 + 1} = 3 - r_{e_0}$ and define the $\mathcal{G}_{e_0 + 2}$-measurable event
$$A_3 := \bigcap_{h \in \mathcal{F} \setminus \{\pi^*\}} \left\{\sum_{m \in E_{e_0 + 1}} \big(W_m^{(r')}(\pi^*) - W_m^{(r')}(h)\big) \ge \frac{3}{2} \delta_0 L_{e_0 + 1}\right\}.$$
- **Failure probability:** Fix any atom $\alpha \in \mathcal{A}_{e_0 + 1}$ with $\Pr(\alpha) > 0$ and $\alpha \subseteq A_1 \cap A_{2a} \cap A_{2b}$. On $\alpha$, $\pi^*$ is a fixed permutation and $p_\alpha(\pi^*) \ge 1 - \varepsilon_0$. By Lemma 3(2)–(3c) and Lemma 1(3), for each of the $26$ maps $h \in \mathcal{F} \setminus \{\pi^*\}$, the increments $W_m^{(r')}(\pi^*) - W_m^{(r')}(h)$ ($m \in E_{e_0 + 1}$) are conditionally i.i.d. given $\alpha$, lie in an interval of length $\le 1$, and have conditional mean $\ge 2 \delta_0$. By Lemma 4 with $t = \frac{1}{2} \delta_0 L_{e_0 + 1}$ and a union bound over all $26$ maps $h \ne \pi^*$,
  $$\Pr(A_3^c \mid \alpha) \le 26 \exp\!\left(-\frac{2 (\frac{1}{2} \delta_0 L_{e_0 + 1})^2}{L_{e_0 + 1}}\right) = 26 \exp\!\left(-\frac{1}{2} \delta_0^2 L_{e_0 + 1}\right).$$
  Summing over all $\alpha \subseteq A_1 \cap A_{2a} \cap A_{2b}$ gives
  $$\Pr(A_1 \cap A_{2a} \cap A_{2b} \cap A_3^c) \le 26 \exp\!\left(-\frac{1}{2} \delta_0^2 L_{e_0 + 1}\right). \tag{4}$$
- **Consequence on $A_1 \cap A_{2a} \cap A_{2b} \cap A_3$:** By $(\star)$ at $e = e_0 + 1$ and Lemma 7(5)(T5), for every $h \in \mathcal{F} \setminus \{\pi^*\}$,
  $$S_{5 N_{e_0 + 2}}^{(r_{e_0 + 1})}(\pi^*) - S_{5 N_{e_0 + 2}}^{(r_{e_0 + 1})}(h) \ge \frac{3}{2} \delta_0 L_{e_0 + 1} - \frac{3}{2} L_{e_0} \ge \delta_0 L_{e_0 + 1}.$$
  Meanwhile, rater $r_{e_0} = r_{e_0 + 2}$ was frozen during epoch $e_0 + 1$ (Lemma 3(1)), so for every $h \in \mathcal{F} \setminus \{\pi^*\}$,
  $$S_{5 N_{e_0 + 2}}^{(r_{e_0 + 2})}(\pi^*) - S_{5 N_{e_0 + 2}}^{(r_{e_0 + 2})}(h) = S_{5 N_{e_0 + 1}}^{(r_{e_0})}(\pi^*) - S_{5 N_{e_0 + 1}}^{(r_{e_0})}(h) > L_{e_0}^{1/4}.$$

---

### Step 4 (Epochs $j \ge e_0 + 2$: Inductive Score Maintenance and Realized Stabilization)
Define the starting margin thresholds
$$M_{e_0 + 2} := L_{e_0}^{1/4}, \qquad M_j := \delta_0 L_{j-2} \quad (j \ge e_0 + 3).$$
For every integer $j \ge e_0 + 2$, define the $\mathcal{G}_j$-measurable **entry event** $G_{\mathrm{start}(j)}$ by:
$$G_{\mathrm{start}(j)} := A_1 \cap A_{2a} \cap A_{2b} \cap A_3 \cap \bigcap_{h \in \mathcal{F} \setminus \{\pi^*\}} \left\{S_{5 N_j}^{(r_{j-1})}(\pi^*) - S_{5 N_j}^{(r_{j-1})}(h) \ge \delta_0 L_{j-1}\right\} \cap \bigcap_{h \in \mathcal{F} \setminus \{\pi^*\}} \left\{S_{5 N_j}^{(r_j)}(\pi^*) - S_{5 N_j}^{(r_j)}(h) \ge M_j\right\}.$$
Note that by Step 3, $A_1 \cap A_{2a} \cap A_{2b} \cap A_3 \subseteq G_{\mathrm{start}(e_0 + 2)}$.

For each $j \ge e_0 + 2$, index the partial sums of epoch $j$ by $\ell \in \{1, \dots, L_j\}$:
$$T_{j, \ell}(h) := \sum_{m = N_j + 1}^{N_j + \ell} \big(W_m^{(r_j)}(\pi^*) - W_m^{(r_j)}(h)\big),$$
and define the two $\mathcal{G}_{j+1}$-measurable events
$$B_j^{\mathrm{score}} := \bigcap_{h \in \mathcal{F} \setminus \{\pi^*\}} \left(\bigcap_{\ell = 1}^{L_j} \left\{T_{j, \ell}(h) \ge -\frac{1}{2} M_j\right\} \cap \left\{T_{j, L_j}(h) \ge \delta_0 L_j\right\}\right),$$
$$B_j^{\mathrm{play}} := \bigcap_{t \in T_j} \{F_t = \pi^*,\ G_t = \pi^*\}.$$

We verify three properties for every $j \ge e_0 + 2$:

1. **Inductive preservation ($G_{\mathrm{start}(j)} \cap B_j^{\mathrm{score}} \subseteq G_{\mathrm{start}(j+1)}$):**
   On $G_{\mathrm{start}(j)} \cap B_j^{\mathrm{score}}$, at the end of epoch $j$ ($5 N_{j+1}$):
   - Rater $r_j$ (which becomes the frozen rater $r_{(j+1)-1}$ in epoch $j+1$) satisfies for all $h \ne \pi^*$:
     $$S_{5 N_{j+1}}^{(r_j)}(\pi^*) - S_{5 N_{j+1}}^{(r_j)}(h) = \big(S_{5 N_j}^{(r_j)}(\pi^*) - S_{5 N_j}^{(r_j)}(h)\big) + T_{j, L_j}(h) \ge M_j + \delta_0 L_j > \delta_0 L_j.$$
   - Rater $r_{j-1}$ (which becomes the updating rater $r_{j+1}$ in epoch $j+1$) was frozen during epoch $j$ (Lemma 3(1)), so for all $h \ne \pi^*$:
     $$S_{5 N_{j+1}}^{(r_{j+1})}(\pi^*) - S_{5 N_{j+1}}^{(r_{j+1})}(h) = S_{5 N_j}^{(r_{j-1})}(\pi^*) - S_{5 N_j}^{(r_{j-1})}(h) \ge \delta_0 L_{j-1} = \delta_0 L_{(j+1)-2} = M_{j+1}.$$
   Hence $G_{\mathrm{start}(j)} \cap B_j^{\mathrm{score}} \subseteq G_{\mathrm{start}(j+1)}$.

2. **Bound on $\Pr(G_{\mathrm{start}(j)} \cap (B_j^{\mathrm{score}})^c)$:**
   Fix any atom $\alpha \in \mathcal{A}_j$ with $\Pr(\alpha) > 0$ and $\alpha \subseteq G_{\mathrm{start}(j)}$. On $\alpha$, $\pi^*$ is fixed and the frozen rater $r_{j-1}$ has score gap $\ge \delta_0 L_{j-1} \ge \log(\frac{26}{\varepsilon_0})$ (Lemma 7(5)(T5)), so by Lemma 2(2), $p_\alpha(\pi^*) \ge 1 - \varepsilon_0$. By Lemma 3(2)–(3c) and Lemma 1(3), for each $h \in \mathcal{F} \setminus \{\pi^*\}$, the summands of $T_{j, \ell}(h)$ are conditionally i.i.d. given $\alpha$, lie in an interval of length $\le 1$, and have conditional mean $\ge 2 \delta_0$.
   - For each $\ell \in \{1, \dots, L_j\}$, $\mathbb{E}[T_{j, \ell}(h) \mid \alpha] \ge 2 \delta_0 \ell$, so Lemma 4 with $t = \frac{1}{2} M_j + 2 \delta_0 \ell$ gives
     $$\Pr\!\left(T_{j, \ell}(h) < -\frac{1}{2} M_j \;\middle|\; \alpha\right) \le \exp\!\left(-\frac{2(\frac{1}{2} M_j + 2 \delta_0 \ell)^2}{\ell}\right) = \exp\!\left(-\frac{M_j^2}{2\ell} - 4 \delta_0 M_j - 8 \delta_0^2 \ell\right) \le \exp(-4 \delta_0 M_j) \exp(-8 \delta_0^2 \ell).$$
     Summing over $\ell = 1, \dots, L_j$ and using $\sum_{\ell=1}^\infty e^{-x \ell} = \frac{1}{e^x - 1} \le \frac{1}{x}$ for $x = 8 \delta_0^2 > 0$ (as $e^x \ge 1 + x$):
     $$\sum_{\ell = 1}^{L_j} \Pr\!\left(T_{j, \ell}(h) < -\frac{1}{2} M_j \;\middle|\; \alpha\right) \le \frac{1}{8 \delta_0^2} \exp(-4 \delta_0 M_j).$$
   - For $\ell = L_j$, Lemma 4 with $t = \delta_0 L_j$ gives
     $$\Pr\!\left(T_{j, L_j}(h) < \delta_0 L_j \;\middle|\; \alpha\right) \le \exp(-2 \delta_0^2 L_j).$$
   Taking a union bound over all $26$ maps $h \ne \pi^*$ and summing over $\alpha \subseteq G_{\mathrm{start}(j)}$ yields
   $$\Pr\!\big(G_{\mathrm{start}(j)} \cap (B_j^{\mathrm{score}})^c\big) \le 26\!\left(\frac{1}{8 \delta_0^2} \exp(-4 \delta_0 M_j) + \exp(-2 \delta_0^2 L_j)\right). \tag{5}$$

3. **Bound on $\Pr(G_{\mathrm{start}(j)} \cap B_j^{\mathrm{score}} \cap (B_j^{\mathrm{play}})^c)$:**
   For each round $t \in T_j$, define the $\mathcal{H}_{t-1}$-measurable event
   $$E_{j, t}^{\mathrm{gap}} := G_{\mathrm{start}(j)} \cap \bigcap_{h \in \mathcal{F} \setminus \{\pi^*\}} \left\{S_{t-1}^{(r_j)}(\pi^*) - S_{t-1}^{(r_j)}(h) \ge \frac{1}{2} M_j\right\}.$$
   (Since $G_{\mathrm{start}(j)} \in \mathcal{G}_j \subseteq \mathcal{H}_{t-1}$ and $\pi^*$ is $\mathcal{G}_{e_0 + 1}$-measurable $\subseteq \mathcal{H}_{t-1}$, indeed $E_{j, t}^{\mathrm{gap}} \in \mathcal{H}_{t-1}$.)
   We claim $G_{\mathrm{start}(j)} \cap B_j^{\mathrm{score}} \subseteq E_{j, t}^{\mathrm{gap}}$ for every $t \in T_j$. Indeed, if $t$ lies in the $\ell$-th block of epoch $j$ ($1 \le \ell \le L_j$), then $S_{t-1}^{(r_j)} = S_{5(N_j + \ell - 1)}^{(r_j)}$; for $\ell = 1$ this equals $S_{5 N_j}^{(r_j)}$ (gap $\ge M_j \ge \frac{1}{2} M_j$ on $G_{\mathrm{start}(j)}$), and for $2 \le \ell \le L_j$ its gap for each $h \ne \pi^*$ is $(S_{5 N_j}^{(r_j)}(\pi^*) - S_{5 N_j}^{(r_j)}(h)) + T_{j, \ell - 1}(h) \ge M_j - \frac{1}{2} M_j = \frac{1}{2} M_j$ on $G_{\mathrm{start}(j)} \cap B_j^{\mathrm{score}}$.

   Moreover, on every atom $\beta$ of $\mathcal{H}_{t-1}$ contained in $E_{j, t}^{\mathrm{gap}}$:
   - The frozen rater $r_{j-1}$ has gap $\ge \delta_0 L_{j-1} \ge M_j > \frac{1}{2} M_j$ (Lemma 7(5)(T5)), so by Lemma 2(2), $\Pr(\text{rater } r_{j-1} \text{ plays } \ne \pi^* \text{ at } t \mid \beta) \le 26 e^{-\delta_0 L_{j-1}} \le 26 e^{-\frac{1}{2} M_j}$.
   - The updating rater $r_j$ has gap $\ge \frac{1}{2} M_j$, so by Lemma 2(2), $\Pr(\text{rater } r_j \text{ plays } \ne \pi^* \text{ at } t \mid \beta) \le 26 e^{-\frac{1}{2} M_j}$.
   By a union bound over the two raters, summing over $\beta \subseteq E_{j, t}^{\mathrm{gap}}$, and taking a union bound over all $|T_j| = 5 L_j$ rounds $t \in T_j$:
   $$\Pr\!\big(G_{\mathrm{start}(j)} \cap B_j^{\mathrm{score}} \cap (B_j^{\mathrm{play}})^c\big) \le \sum_{t \in T_j} \Pr\!\big(E_{j, t}^{\mathrm{gap}} \cap \{F_t \ne \pi^* \text{ or } G_t \ne \pi^*\}\big) \le 5 L_j \cdot 52 \exp\!\left(-\frac{1}{2} M_j\right) = 260 L_j \exp\!\left(-\frac{1}{2} M_j\right). \tag{6}$$

---

### Step 5 (Assembly of $\mathcal{E}_{e_0}$, Explicit Bound $\eta_{e_0} \to 0$, and Conclusion)
Define the measurable event
$$\mathcal{E}_{e_0} := A_1 \cap A_{2a} \cap A_{2b} \cap A_3 \cap \bigcap_{j = e_0 + 2}^\infty \big(B_j^{\mathrm{score}} \cap B_j^{\mathrm{play}}\big).$$

**Inclusion $\mathcal{E}_{e_0} \subseteq \mathcal{C}$:** On $\mathcal{E}_{e_0}$, take $T := 5 N_{e_0 + 2} + 1 < \infty$ and $\pi := \pi^* \in \operatorname{Sym}(D)$. Because $\{T_j : j \ge e_0 + 2\}$ partitions $\{T, T+1, \dots\}$ and $\mathcal{E}_{e_0} \subseteq \bigcap_{j \ge e_0 + 2} B_j^{\mathrm{play}}$, we have $F_t = G_t = \pi^*$ for every $t \ge T$. Thus $\mathcal{E}_{e_0} \subseteq \mathcal{C}$.

**Telescoping complement inclusion:** We claim
$$\mathcal{E}_{e_0}^c \subseteq A_1^c \cup (A_1 \cap A_{2a}^c) \cup (A_1 \cap A_{2b}^c) \cup (A_1 \cap A_{2a} \cap A_{2b} \cap A_3^c) \cup \bigcup_{j = e_0 + 2}^\infty \big(G_{\mathrm{start}(j)} \cap (B_j^{\mathrm{score}})^c\big) \cup \bigcup_{j = e_0 + 2}^\infty \big(G_{\mathrm{start}(j)} \cap B_j^{\mathrm{score}} \cap (B_j^{\mathrm{play}})^c\big).$$
Indeed, if $\omega$ does not belong to the right-hand side, then successively $\omega \in A_1$, $\omega \in A_{2a}$, $\omega \in A_{2b}$, $\omega \in A_3$, hence $\omega \in G_{\mathrm{start}(e_0 + 2)}$ by Step 3. By induction on $j \ge e_0 + 2$: $\omega \in G_{\mathrm{start}(j)}$ implies $\omega \in B_j^{\mathrm{score}}$, which implies both $\omega \in B_j^{\mathrm{play}}$ and (by Step 4(1)) $\omega \in G_{\mathrm{start}(j+1)}$. Therefore $\omega \in \mathcal{E}_{e_0}$.

**Summing the error bounds:** We bound the infinite series from (5) and (6) using Lemma 7(2), (4), (5)(T6)–(T7):
- From (5):
  - For $j = e_0 + 2$ ($M_{e_0+2} = L_{e_0}^{1/4}$): $26\big(\frac{1}{8\delta_0^2} \exp(-4 \delta_0 L_{e_0}^{1/4}) + \exp(-2 \delta_0^2 L_{e_0+2})\big)$.
  - For $j \ge e_0 + 3$ ($M_j = \delta_0 L_{j-2}$): by Lemma 7(4) and (T7) (since $4 \delta_0^2 L_{e_0 + 1} \ge \log 2$ and $2 \delta_0^2 L_{e_0 + 3} \ge \log 2$),
    $$\sum_{j = e_0 + 3}^\infty 26\!\left(\frac{1}{8 \delta_0^2} \exp(-4 \delta_0^2 L_{j-2}) + \exp(-2 \delta_0^2 L_j)\right) \le \frac{52}{8 \delta_0^2} \exp(-4 \delta_0^2 L_{e_0 + 1}) + 52 \exp(-2 \delta_0^2 L_{e_0 + 3}).$$
- From (6):
  - For $j = e_0 + 2$: since $e_0 \ge 6$, Lemma 7(2) gives $(e_0 + 2)^2 \log 2 < \frac{1}{4} L_{e_0}^{1/4}$, so
    $$260 L_{e_0 + 2} \exp\!\left(-\frac{1}{2} L_{e_0}^{1/4}\right) = 260 \exp\!\left((e_0 + 2)^2 \log 2 - \frac{1}{2} L_{e_0}^{1/4}\right) \le 260 \exp\!\left(-\frac{1}{4} L_{e_0}^{1/4}\right).$$
  - For $j \ge e_0 + 3$: by Lemma 7(5)(T6), $j^2 \log 2 \le \frac{\delta_0}{4} L_{j-2}$, so $260 L_j \exp(-\frac{\delta_0}{2} L_{j-2}) \le 260 \exp(-\frac{\delta_0}{4} L_{j-2})$. Applying Lemma 7(4) and (T7) (as $\frac{\delta_0}{4} L_{e_0 + 1} \ge \log 2$),
    $$\sum_{j = e_0 + 3}^\infty 260 L_j \exp\!\left(-\frac{\delta_0}{2} L_{j-2}\right) \le 260 \sum_{n = e_0 + 1}^\infty \exp\!\left(-\frac{\delta_0}{4} L_n\right) \le 520 \exp\!\left(-\frac{\delta_0}{4} L_{e_0 + 1}\right).$$

Combining (1)–(6) via countable subadditivity yields, for every $e_0 \ge E^*(P)$,
$$\begin{aligned}
\Pr_P(\mathcal{E}_{e_0}^c) \le \eta_{e_0} :=\;& \exp\!\left(-\frac{c_{\min}^2}{2} L_{e_0 - 1}\right) + \exp\!\left(-\frac{c_{\min}^2}{2} L_{e_0}\right) + 15\!\left(\frac{3}{\sqrt{q_0}\, L_{e_0}^{1/4}} + \exp(-2 q_0^2 L_{e_0})\right) \\
&+ 26 \exp\!\left(-\frac{1}{2} \delta_0^2 L_{e_0 + 1}\right) + \frac{26}{8 \delta_0^2} \exp(-4 \delta_0 L_{e_0}^{1/4}) + 26 \exp(-2 \delta_0^2 L_{e_0 + 2}) \\
&+ \frac{52}{8 \delta_0^2} \exp(-4 \delta_0^2 L_{e_0 + 1}) + 52 \exp(-2 \delta_0^2 L_{e_0 + 3}) \\
&+ 260 \exp\!\left(-\frac{1}{4} L_{e_0}^{1/4}\right) + 520 \exp\!\left(-\frac{\delta_0}{4} L_{e_0 + 1}\right).
\end{aligned}$$

Because $c_{\min}, q_0, \delta_0 > 0$ are fixed constants (depending only on $P$) and $L_{e_0 - 1}, L_{e_0}, L_{e_0 + 1}, L_{e_0 + 2}, L_{e_0 + 3} \to +\infty$ as $e_0 \to \infty$, every one of the ten terms in $\eta_{e_0}$ converges to $0$ as $e_0 \to \infty$, so $\lim_{e_0 \to \infty} \eta_{e_0} = 0$.

Finally, since $\mathcal{E}_{e_0} \subseteq \mathcal{C}$ for every $e_0 \ge E^*(P)$,
$$1 - \eta_{e_0} \le \Pr_P(\mathcal{E}_{e_0}) \le \Pr_P(\mathcal{C}) \le 1 \qquad \forall e_0 \ge E^*(P).$$
Letting $e_0 \to \infty$ gives $\Pr_P(\mathcal{C}) = 1$. Since $P$ was an arbitrary admitted (indeed, arbitrary full-support covariance-sign) law and $(k, (M_t))$ does not depend on $P$, this proves Theorem 1. $\square$

---

## 6. Remarks

1. **Weakest hypotheses on $P$ and general finite alphabets:** The proof never uses the diagonal-dominance condition $\min_i P(i, i) > \max_{i \ne j} P(i, j)$; it holds for every full-support law $P$ on $D^2$ satisfying $\Delta(i, i) > 0 > \Delta(i, j)$ ($i \ne j$). The same surjectivity-gated CA and alternating super-exponential epoch architecture extends verbatim to any finite signal alphabet $|D| = d \ge 2$ using window length $k = d + 2$.
2. **Self-contained probabilistic toolkit:** The proof avoids Berry–Esseen, characteristic functions, continuous-time stochastic approximation, Pemantle's saddle-avoidance theorem, and martingale maximal inequalities. Its sole probabilistic ingredients are finite-partition conditional probabilities under the Ionescu–Tulcea measure, finite-product Hoeffding's inequality (Lemma 4), the central binomial bound (Lemma 5), and countable subadditivity of $\Pr_P$.
