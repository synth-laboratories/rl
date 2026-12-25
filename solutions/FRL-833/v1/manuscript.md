# Statistical Minimax Optimality and Computational Intractability of Online Sabotaged Shortest Path

*Resolution of FrontierRL open question `FRL-833` (Wouter M. Koolen, Manfred K. Warmuth, and Dmitry Adamskiy, "Open Problem: Online Sabotaged Shortest Path", COLT 2015, JMLR W&CP / PMLR Vol. 40, pp. 1764–1766). Human technical review is pending; no priority claim is made.*

---

## Abstract

We resolve both the **statistical (range-factor)** and **computational (collapsed-algorithm)** open problems posed by Koolen, Warmuth, and Adamskiy (COLT 2015) for **Online Sabotaged Shortest Path** under adversarial edge sabotage in the **negative**, and establish a sharp dichotomy separating adversarial/correlated sabotage from independent stationary stochastic sabotage.

> *Prior-art note:* Computational hardness of minimizing per-action (specialist) regret in Online Sabotaged Shortest Path via reduction from distribution-free PAC learning of DNF formulas (Part A(A2) below) was already established by **Satyen Kale, Chansoo Lee, and Dávid Pál** (*Hardness of Online Sleeping Combinatorial Optimization Problems*, NIPS 2016, pp. 2181–2189; `arXiv:1509.03600`, September 2015); accordingly, **Part A did not remain open for 11 years** and full credit for the DNF-hardness barrier for sleeping Online Shortest Paths belongs to Kale, Lee, and Pál (2016). By contrast, **Part B — the unconditional information-theoretic $\Omega(K\sqrt{T\ln D})$ minimax lower bound proving that adversarial sabotage destroys the $\sqrt{K}$ range-factor improvement even for computationally unbounded learners — remained open for 11 years**. Here we prove Part B unconditionally with explicit universal constant $C_0 > 0.0660$, present unified treewidth-$2$ series-parallel reductions covering noisy $\Theta(\log n)$-parities, improper DNF, and noisy decision trees, prove exact structural barriers and the Neu–Valko positive dichotomy, and machine-check the full mathematical core in standalone Lean 4.24.0 (`Solution.lean`).

1. **Part B — Unconditional Statistical Minimax Lower Bound (Range Factor $\sqrt{K}$ is Unavoidable):**
   We construct an explicit family of simple, planar, series-parallel directed acyclic graphs (treewidth $2$) with $K$ stages, $D = (2m+2)^K$ source–sink paths, and $|E| = O(K m)$ edges (with $m = 100 K^2$, so $|E| = O(K^3)$). We prove **unconditionally** (for any learner, even with unbounded computation time) that for every $K \ge 2$, $m \ge 100 K^2$, and $T \ge 3 K \ln m$, there exists an oblivious (in fact i.i.d. stochastic, jointly correlated) sabotage-and-loss sequence forcing specialist regret
   $$\sup_{\text{adv}} \max_{P} \mathrm{Regret}_T(P) \;\ge\; C_0 \cdot K \sqrt{T \ln D} \;=\; \Omega\!\left(K^{3/2} \sqrt{T \ln m}\right), \qquad C_0 > 0.0660,$$
   matching the $O(D)$-time Specialist Hedge upper bound $K \sqrt{\tfrac{1}{2} T \ln D}$ up to a universal constant factor ($\approx 10.7$). Without sabotage, Component Hedge achieves $\sqrt{\tfrac{1}{2} K T \ln D} = O(K \sqrt{T \ln m})$ on $G_{K, 2(m+1)}$ (and $\sqrt{K_{\mathrm{simple}} T \ln D}$ on $\widetilde{G}_{K, 2(m+1)}$). Thus adversarial sabotage provably destroys the $\sqrt{K}$ range-factor improvement of Koolen, Warmuth, and Kivinen (2010), establishing an unconditional $\Theta(\sqrt{K})$ statistical separation between sabotaged and unsabotaged online shortest paths.

2. **Part A — Computational Intractability (Even on Treewidth-2 Series-Parallel DAGs):**
   On a simple planar series-parallel DAG $\widetilde{G}_n$ of treewidth $2$ with $|V| = 4n+4$, $|E| = 6n+4$, and $D = 2 \cdot 3^n$ paths—even under an **i.i.d. stochastic** adversary—any randomized $\mathrm{poly}(|V|, |E|, T)$-time algorithm achieving specialist regret $\mathrm{Regret}_T(P) \le \mathrm{poly}(|V|, |E|) \cdot T^{1-\gamma}$ for any constant $\gamma > 0$ implies polynomial-time algorithms for **all three** of:
   - **(A1) Exact Recovery of Noisy $\Theta(\log n)$-Parities ($k$-Sparse LPN):** recovering the exact hidden subset $S \subseteq [n]$ of size $k = \lfloor c \log_2 n \rfloor$ under arbitrary random classification noise $\eta \in [0, \tfrac{1}{2})$ with $1 - 2\eta \ge 1/\mathrm{poly}(n)$ in time $\mathrm{poly}(n, (1-2\eta)^{-1}, \log(1/\delta))$ (via online-to-batch conversion and Goldreich–Levin);
   - **(A2) Distribution-Free Improper PAC Learning of $\mathrm{poly}(n)$-Size DNF Formulas** (Valiant 1984; recovering on $\widetilde{G}_n$ the DNF barrier of Kale, Lee, & Pál 2016), which by Daniely and Shalev-Shwartz (COLT 2016) further refutes random $k$-SAT / $k$-XOR refutation hardness at sub-threshold clause density $n^{\varepsilon k}$ for small $\varepsilon > 0$ (e.g., $\varepsilon < 1/2$);
   - **(A3) Distribution-Free Improper PAC Learning of Noisy $\mathrm{poly}(n)$-Size Decision Trees** (and noisy $\Theta(\log n)$-juntas) under arbitrary random classification noise $\eta < \tfrac{1}{2}$.

3. **Structural Barriers & Sharp Tractability Dichotomy:**
   We further prove unconditionally that (i) Specialist Hedge's path weights lose edge-factorizability (rank-$1$ weight matrix / additive log-weight structure) after a **single** sabotaged round on the $4$-edge graph $G_{2,2}$ (exact log cross-ratio $-\eta \ne 0$), (ii) any decoupled per-stage learner incurs $\Omega(T)$ linear regret ($\ge T/4$) on $G_{2,2}$, whereas (iii) when sabotage is **stage-wise independent, stationary across rounds, and independent of adversarial losses** (the Neu–Valko regime), decoupled stage-wise Specialist Hedge runs in $O(|E|)$ time per round and recovers the full $\sqrt{\tfrac{1}{2} K T \ln D}$ bound.

---

## 1. Problem Protocol and Exact Formulation

We follow Figure 1 and Equation (1) of Koolen, Warmuth, and Adamskiy (2015) verbatim.

**Protocol (Online Sabotaged Shortest Path).** Fix a directed graph $G = (V, E)$ with designated source $v_{\mathrm{src}} \in V$ and sink $v_{\mathrm{snk}} \in V$. Let $\mathcal{P}_G = \{P_1, \dots, P_D\}$ denote the set of all simple directed $v_{\mathrm{src}}$–$v_{\mathrm{snk}}$ paths in $G$, and let $K := \max_{P \in \mathcal{P}_G} |P|$ be the maximum path length. In each round $t = 1, 2, \dots, T$:
1. The adversary reveals a set $A_t \subseteq E$ of *available / awake* edges (the missing edges $E \setminus A_t$ are *sabotaged / asleep*).
2. The learner plays a (possibly randomized) path $P_t \in \mathcal{P}_G$ satisfying $P_t \subseteq A_t$. (If $v_{\mathrm{src}}$ and $v_{\mathrm{snk}}$ are disconnected in $(V, A_t)$, the round is ignored; in all our constructions $v_{\mathrm{src}}$ and $v_{\mathrm{snk}}$ remain connected every round.)
3. The adversary reveals edge losses $\boldsymbol{\ell}_t \in [0, 1]^{A_t}$.
4. The learner incurs loss $P_t \cdot \boldsymbol{\ell}_t := \sum_{e \in P_t} \ell_{t, e} \in [0, K]$.

A path $P \in \mathcal{P}_G$ is *awake* at round $t$ iff $P \subseteq A_t$ (all of its edges are awake). The **specialist regret** relative to any reference path $P \in \mathcal{P}_G$ is Equation (1) of Koolen et al. (2015):
$$\mathrm{Regret}_T(P) \;:=\; \mathbb{E}\!\left[\sum_{\substack{t \in \{1, \dots, T\} \\ P \subseteq A_t}} \bigl(P_t \cdot \boldsymbol{\ell}_t - P \cdot \boldsymbol{\ell}_t\bigr)\right], \tag{1}$$
where $\mathbb{E}$ scopes the learner's internal randomness. We denote $T_P := |\{t \in [T] : P \subseteq A_t\}|$.

### 1.1 Baseline: Specialist Hedge Upper Bound

For completeness and exact constant comparison, we record the Specialist Hedge (Freund, Schapire, Singer, and Warmuth 1997; Cesa-Bianchi et al. 2012) guarantee over $\mathcal{P}_G$.

**Proposition 1 (Specialist Hedge Upper Bound).** *Initialize $w_1(P) = 1/D$ for all $P \in \mathcal{P}_G$. At round $t$, sample $P_t$ with probability $p_t(P) = \frac{w_t(P)\mathbf{1}[P \subseteq A_t]}{Z_t^{\mathrm{aw}}}$ where $Z_t^{\mathrm{aw}} = \sum_{Q \subseteq A_t} w_t(Q)$, update $w_{t+1}(P) = w_t(P) e^{-\eta (P \cdot \boldsymbol{\ell}_t)} \cdot \frac{Z_t^{\mathrm{aw}}}{Z_t^{\mathrm{new}}}$ for $P \subseteq A_t$ (with $Z_t^{\mathrm{new}} = \sum_{Q \subseteq A_t} w_t(Q) e^{-\eta(Q \cdot \boldsymbol{\ell}_t)}$), and set $w_{t+1}(P) = w_t(P)$ for $P \not\subseteq A_t$. With $\eta = \sqrt{\frac{8 \ln D}{K^2 T}}$, for every oblivious sequence and every $P \in \mathcal{P}_G$:*
$$\mathrm{Regret}_T(P) \;\le\; \frac{\ln D}{\eta} + \frac{\eta K^2 T_P}{8} \;\le\; K \sqrt{\frac{1}{2} T \ln D} \;\approx\; 0.7071 \cdot K \sqrt{T \ln D}.$$

*Proof.* By induction $\sum_{Q \in \mathcal{P}_G} w_t(Q) = 1$ for all $t$, so $w_{T+1}(P) \le 1$. Let $\hat{\ell}_t := \mathbb{E}[P_t \cdot \boldsymbol{\ell}_t] = \sum_{Q \subseteq A_t} p_t(Q)(Q \cdot \boldsymbol{\ell}_t)$. Since $Q \cdot \boldsymbol{\ell}_t \in [0, K]$, Hoeffding's lemma yields
$$\ln\!\left(\frac{Z_t^{\mathrm{new}}}{Z_t^{\mathrm{aw}}}\right) = \ln\!\left(\sum_{Q \subseteq A_t} p_t(Q) e^{-\eta (Q \cdot \boldsymbol{\ell}_t)}\right) \le -\eta \hat{\ell}_t + \frac{\eta^2 K^2}{8}.$$
For any fixed $P \in \mathcal{P}_G$, $\ln\frac{w_{t+1}(P)}{w_t(P)} = 0$ if $P \not\subseteq A_t$, and if $P \subseteq A_t$,
$$\ln\frac{w_{t+1}(P)}{w_t(P)} = -\eta (P \cdot \boldsymbol{\ell}_t) - \ln\!\left(\frac{Z_t^{\mathrm{new}}}{Z_t^{\mathrm{aw}}}\right) \ge \eta(\hat{\ell}_t - P \cdot \boldsymbol{\ell}_t) - \frac{\eta^2 K^2}{8}.$$
Summing over $t = 1, \dots, T$ and using $\ln\frac{w_{T+1}(P)}{w_1(P)} \le \ln D$ gives $\mathrm{Regret}_T(P) \le \frac{\ln D}{\eta} + \frac{\eta K^2 T_P}{8} \le K \sqrt{\frac{1}{2} T \ln D}$. $\square$

### 1.2 The Two Questions (Koolen, Warmuth, and Adamskiy 2015, p. 1766)

- **Part B (Statistical / Range Factor):** Without sabotage ($A_t = E$), Component Hedge (Koolen, Warmuth, and Kivinen 2010) improves $K \sqrt{T \ln D}$ by a factor of $\sqrt{K}$ to $O(\sqrt{K T \ln D})$ on broad graph families (e.g., series-parallel $K$-stage graphs). Under adversarial sabotage, can *any* algorithm (even ignoring computation time) improve $K \sqrt{T \ln D}$ to $o(K \sqrt{T \ln D})$ (specifically $\tilde{O}(\sqrt{K T \ln D})$)?
- **Part A (Computational / Collapsed Algorithms):** Does there exist a $\mathrm{poly}(|V|, |E|)$-time-per-round ("collapsed") algorithm achieving specialist regret $\tilde{O}(K \sqrt{T \ln D})$ (or $\tilde{O}(\sqrt{K T \ln D})$, or even $\mathrm{poly}(|V|, |E|) T^{1-\gamma}$) simultaneously for all $P \in \mathcal{P}_G$ under adversarial sabotage?

---

## 2. Resolution of Part B: Unconditional $\Omega(K \sqrt{T \ln D})$ Minimax Lower Bound

We prove that the range factor $\sqrt{K}$ **cannot** be removed under adversarial sabotage—even by an algorithm with unlimited computation time, and even on planar series-parallel DAGs of treewidth $2$ where Component Hedge without sabotage achieves $\sqrt{\frac{1}{2} K T \ln D}$ (on $G_{K, 2(m+1)}$) or $\sqrt{K_{\mathrm{simple}} T \ln D}$ (on $\widetilde{G}_{K, 2(m+1)}$).

### 2.1 The Canonical Graph Family $G_{K, 2(m+1)}$ and Its Simple Subdivision

Fix integers $K \ge 2$ and $m \ge 100 K^2$.
- **Multigraph $G_{K, 2(m+1)}$:** Vertices $v_0 = v_{\mathrm{src}}, v_1, \dots, v_K = v_{\mathrm{snk}}$ ($|V| = K+1$). For each stage $j \in \{1, \dots, K\}$, place $2(m+1)$ parallel directed edges from $v_{j-1}$ to $v_j$, indexed by $(a, b) \in \{0, 1, \dots, m\} \times \{0, 1\}$.
  - Every $v_{\mathrm{src}}$–$v_{\mathrm{snk}}$ path has exact length $K$.
  - Total number of edges: $|E| = 2K(m+1)$.
  - Total number of $v_{\mathrm{src}}$–$v_{\mathrm{snk}}$ paths: $D = (2m+2)^K$, so $\ln D = K \ln(2m+2)$.
- **Simple planar series-parallel DAG $\widetilde{G}_{K, 2(m+1)}$ (no parallel edges):** Subdivide each edge $e_{j,a,b} = (v_{j-1}, v_j)$ with an intermediate vertex $u_{j,a,b}$ into a $2$-edge path $v_{j-1} \to u_{j,a,b} \to v_j$. Then $\widetilde{G}_{K, 2(m+1)}$ is a **simple, planar, series-parallel DAG of treewidth $2$** with $|V| = K + 1 + 2K(m+1)$, $|E| = 4K(m+1)$, exact path length $K_{\mathrm{simple}} = 2K$, and identical path count $D = (2m+2)^K$.

**Unsabotaged benchmark on $G_{K, 2(m+1)}$.** When $A_t = E$ every round, the $K$ stages decouple; running $K$ independent copies of Hedge (equivalently Component Hedge on the flow polytope of $G_{K, 2(m+1)}$) achieves
$$\mathrm{Regret}_T(P) \;\le\; K \sqrt{\frac{1}{2} T \ln(2m+2)} \;=\; \sqrt{\frac{1}{2} K T \ln D}$$
for every $P \in \mathcal{P}_{G_{K, 2(m+1)}}$ (and $\sqrt{K_{\mathrm{simple}} T \ln D}$ on $\widetilde{G}_{K, 2(m+1)}$, where each of the $K$ stages consists of $2m+2$ length-$2$ chains with per-chain loss range $2$, giving $K \cdot 2\sqrt{\frac{1}{2} T \ln(2m+2)} = \sqrt{2 K T \ln D} = \sqrt{K_{\mathrm{simple}} T \ln D}$).

### 2.2 Main Theorem for Part B

**Theorem 1 (Unconditional Minimax Optimality of Specialist Hedge under Sabotage).**
*For every integer $K \ge 2$, every $m \ge 100 K^2$, and every horizon $T \ge 3 K \ln m$, on the graph $G_{K, 2(m+1)}$ (with path length $K$ and $D = (2m+2)^K$ paths), any randomized learner $\mathcal{A}$ (even with unbounded computational power) faces an oblivious sabotage-and-loss sequence $\mathcal{S} = ((A_1, \boldsymbol{\ell}_1), \dots, (A_T, \boldsymbol{\ell}_T))$ (with $v_{\mathrm{src}}$–$v_{\mathrm{snk}}$ connected every round) and a comparator path $P^* \in \mathcal{P}_{G_{K, 2(m+1)}}$ such that*
$$\max_{P \in \mathcal{P}_{G_{K, 2(m+1)}}} \mathrm{Regret}_T(P; \mathcal{S}) \;\ge\; \mathrm{Regret}_T(P^*; \mathcal{S}) \;\ge\; C_0 \cdot K \sqrt{T \ln D} \;\ge\; C_0 \cdot K \sqrt{T_{P^*} \ln D},$$
*where $C_0 := \bigl(1 - e^{-1}\bigr)\bigl(1 - \sqrt{2(e^{0.1}-1)}\bigr)\frac{1}{\sqrt{24 \cdot 1.12}} > 0.0660$. The exact same lower bound with constant $C_0 > 0.0660$ holds on the simple planar series-parallel DAG $\widetilde{G}_{K, 2(m+1)}$ of treewidth $2$ with path length $K_{\mathrm{simple}} = 2K$ (and with constant $\frac{4}{5} C_0 > 0.0528$ for every odd simple path length $K_{\mathrm{simple}} = 2K+1 \ge 5$).*

*Proof.* We use Yao's minimax principle via a **planted-path centered-bias distribution** over i.i.d. sequences $\mathcal{S}$.

**Step 1: Construction of the Bayesian environment.**
Set edge-availability probability $p := 1 - \frac{1}{K} \in [\frac{1}{2}, 1)$ and path-availability probability
$$\alpha \;:=\; p^K \;=\; \left(1 - \frac{1}{K}\right)^K.$$
For all $K \ge 2$, $\alpha$ is strictly increasing in $K$, so
$$\frac{1}{4} \;\le\; \alpha \;<\; e^{-1} \;\approx\; 0.3679, \qquad p^{-K} \;=\; \alpha^{-1} \;\le\; 4. \tag{2}$$
Set the bias parameter
$$\varepsilon \;:=\; \sqrt{\frac{K \ln m}{24 \alpha^2 T}}, \qquad \text{so that } \lambda \;:=\; 4 \varepsilon^2 \alpha^2 T \;=\; \frac{1}{6} K \ln m. \tag{3}$$
Since $T \ge 3 K \ln m$ and $\alpha \ge 1/4$, we have $\varepsilon^2 = \frac{K \ln m}{24 \alpha^2 T} \le \frac{16}{72} < \frac{1}{4}$, so $\varepsilon \in (0, \tfrac{1}{2})$.

Nature draws a hidden target $(i^*, b^*) \sim \mathrm{Unif}([m]^K \times \{0, 1\})$, and writes $\tilde{b}^* := 2b^* - 1 \in \{-1, +1\}$. Define the corresponding target path $P^* = P_{i^*, b^*}$ traversing edge $(i^*_j, b^*)$ in each stage $j = 1, \dots, K$.

In each round $t = 1, \dots, T$ independently:
1. **Sabotage mask $A_t$:** For every stage $j \in [K]$ and every $a \in [m]$ independently, mark the pair of edges $\{(j, a, 0), (j, a, 1)\}$ **awake** with probability $p = 1 - 1/K$ and **asleep** with probability $1/K$. Always mark the dummy pair $\{(j, 0, 0), (j, 0, 1)\}$ **awake** (guaranteeing $v_{\mathrm{src}}$–$v_{\mathrm{snk}}$ connectivity every round). Denote $i \subseteq A_t$ iff all pairs $(j, i_j, \cdot)$ are awake at round $t$, and define the **centered availability indicator**
   $$g_i(A) \;:=\; \mathbf{1}[i \subseteq A] - \alpha \;\in\; \{-\alpha,\, 1 - \alpha\} \qquad \text{for every } i \in [m]^K.$$
2. **Global label $y_t \in \{0, 1\}$ (equivalently $s_t = 2 y_t - 1 \in \{-1, +1\}$):** Given $A_t$, sample $s_t \in \{-1, +1\}$ with
   $$\mathbb{P}_{i^*, b^*}[s_t = s \mid A_t] \;=\; \frac{1}{2} + \varepsilon \tilde{b}^* s \, g_{i^*}(A_t), \qquad s \in \{-1, +1\}. \tag{4}$$
   Because $|g_{i^*}(A_t)| \le 1 - \alpha < 1$ and $\varepsilon < 1/2$, every probability in (4) lies strictly in $(0, 1)$.
3. **Edge losses $\boldsymbol{\ell}_t$:** For every stage $j \in [K]$ and every awake index $a \in \{0, 1, \dots, m\}$, set
   $$\ell_{t, (j, a, y_t)} := 0, \qquad \ell_{t, (j, a, 1 - y_t)} := 1.$$
   (Notice all $K$ stages share the single global bit $y_t$, so the loss range across $K$ stages is $K$, and because the dummy pair $(0, 0), (0, 1)$ is always awake, $s_\tau$ is always observable from $\boldsymbol{\ell}_\tau$.)

Let $\mathbb{P}_{i, b}$ denote the distribution of the transcript $H_{t-1} = (A_1, s_1, \dots, A_{t-1}, s_{t-1})$ under planted $(i, b)$, and let $\mathbb{P}_0$ denote the **null distribution** where $A_1, \dots, A_{t-1}$ follow the identical sabotage law and $s_1, \dots, s_{t-1} \stackrel{\text{i.i.d.}}{\sim} \mathrm{Unif}(\{-1, +1\})$ independently of $A$.

**Step 2: Exact Bayes regret reduction and measure change to $\mathbb{P}_0$.**
Let $\omega$ be the entire internal random tape of the randomized learner $\mathcal{A}$ (independent of $(i^*, b^*, \mathcal{S})$). By Fubini's theorem,
$$\mathbb{E}_{i^*, b^*, \mathcal{S}}\!\left[\mathrm{Regret}_T(P_{i^*, b^*}; \mathcal{S})\right] = \mathbb{E}_{\omega}\!\left[\mathbb{E}_{i^*, b^*, \mathcal{S}}\!\left[\mathrm{Regret}_T(P_{i^*, b^*}; \mathcal{S}, \omega)\right]\right],$$
so it suffices to lower-bound the inner expectation uniformly for every fixed deterministic strategy (fixed $\omega$).

For fixed $\omega$, at round $t$, the learner's path $P_t \subseteq A_t$ is a deterministic function of $(H_{t-1}, A_t)$. Let $p_t(H_{t-1}, A_t) \in [0, 1]$ be the fraction of stages $j \in [K]$ where $P_t$ traverses a $(\cdot, 1)$-labeled edge. Set $\varepsilon' := \varepsilon(1 - \alpha)$. Conditioned on $(H_{t-1}, A_t, i^*, b^*)$ with $i^* \subseteq A_t$, we have $g_{i^*}(A_t) = 1 - \alpha$, so $\mathbb{P}[y_t = b^* \mid A_t, i^*, b^*] = \frac{1}{2} + \varepsilon'$. Therefore:
- The expected loss of $P^* = P_{i^*, b^*}$ on round $t$ is $K(\tfrac{1}{2} - \varepsilon')$.
- The expected loss of $P_t$ on round $t$ is:
  - if $b^* = 1$ ($\tilde{b}^* = +1$): $K[(\tfrac{1}{2}+\varepsilon')(1 - p_t) + (\tfrac{1}{2}-\varepsilon') p_t] = K(\tfrac{1}{2} + \varepsilon' - 2\varepsilon' p_t)$,
  - if $b^* = 0$ ($\tilde{b}^* = -1$): $K[(\tfrac{1}{2}-\varepsilon')(1 - p_t) + (\tfrac{1}{2}+\varepsilon') p_t] = K(\tfrac{1}{2} - \varepsilon' + 2\varepsilon' p_t)$.

In both cases, subtracting the expected loss of $P^*$ gives the exact identity
$$\mathbb{E}_{y_t \mid H_{t-1}, A_t, i^*, b^*}\!\left[P_t \cdot \boldsymbol{\ell}_t - P^* \cdot \boldsymbol{\ell}_t\right] \;=\; \varepsilon' K \bigl(1 - \tilde{b}^*(2p_t(H_{t-1}, A_t) - 1)\bigr). \tag{5}$$
Taking expectation over $(i^*, b^*) \sim \mathrm{Unif}([m]^K \times \{0, 1\})$ and $(H_{t-1}, A_t)$ (noting $A_t \perp (i^*, b^*, H_{t-1})$ and $\mathbb{P}[i^* \subseteq A_t] = \alpha$), and performing an exact change of measure from $\mathbb{P}_{i, b}$ to $\mathbb{P}_0$ via the Radon–Nikodym derivative
$$L_{i, b}(H_{t-1}) \;:=\; \frac{d\mathbb{P}_{i, b}}{d\mathbb{P}_0}(H_{t-1}) \;=\; \prod_{\tau=1}^{t-1} \bigl(1 + 2\varepsilon \tilde{b} s_\tau g_i(A_\tau)\bigr),$$
we obtain for every round $t \in \{1, \dots, T\}$:
$$\begin{aligned}
\mathbb{E}\!\left[\mathbf{1}[i^* \subseteq A_t]\bigl(1 - \tilde{b}^*(2p_t - 1)\bigr)\right]
&= \alpha - \mathbb{E}_{H_{t-1} \sim \mathbb{P}_0,\, A_t}\!\left[(2p_t(H_{t-1}, A_t) - 1) \cdot \Delta_t(H_{t-1}, A_t)\right] \\
&\ge \alpha - \mathbb{E}_{H_{t-1} \sim \mathbb{P}_0,\, A_t}\!\left[|\Delta_t(H_{t-1}, A_t)|\right] \\
&\ge \alpha - \sqrt{\mathbb{E}_{H_{t-1} \sim \mathbb{P}_0,\, A_t}\!\left[\Delta_t(H_{t-1}, A_t)^2\right]},
\end{aligned} \tag{6}$$
where we used $|2p_t - 1| \le 1$, Cauchy–Schwarz, and defined
$$\Delta_t(H_{t-1}, A_t) \;:=\; \frac{1}{2 m^K} \sum_{i \in [m]^K} \mathbf{1}[i \subseteq A_t] \bigl(L_{i, 1}(H_{t-1}) - L_{i, 0}(H_{t-1})\bigr).$$

**Step 3: Exact second-moment evaluation.**
For any $i, i' \in [m]^K$, let $d(i, i') := |\{j \in [K] : i_j = i'_j\}| \in \{0, 1, \dots, K\}$ be the number of shared stages. Then $|i \cup i'| = 2K - d(i, i')$, so under the sabotage law:
$$\mathbb{P}[i \cup i' \subseteq A] = p^{2K - d(i, i')} = \alpha^2 p^{-d(i, i')}, \qquad \mathbb{E}[g_i(A) g_{i'}(A)] = \alpha^2 \bigl(p^{-d(i, i')} - 1\bigr). \tag{7}$$
Because $(A_\tau, s_\tau)$ are i.i.d. under $\mathbb{P}_0$ with $s_\tau \perp A_\tau$, $\mathbb{E}[s_\tau] = 0$, and $s_\tau^2 = 1$, for any $b, b' \in \{0, 1\}$ with signs $\tilde{b}, \tilde{b}' \in \{-1, +1\}$:
$$\mathbb{E}_{\mathbb{P}_0}\!\left[L_{i, b}(H_{t-1}) L_{i', b'}(H_{t-1})\right] = \prod_{\tau=1}^{t-1} \Bigl(1 + 4\varepsilon^2 \tilde{b}\tilde{b}' \mathbb{E}[g_i(A_\tau) g_{i'}(A_\tau)]\Bigr) = \bigl(1 + \tilde{b}\tilde{b}' c_{d(i, i')}\bigr)^{t-1},$$
where $c_r := 4 \varepsilon^2 \alpha^2 (p^{-r} - 1)$ for $r \in \{0, 1, \dots, K\}$. Consequently,
$$\frac{1}{4}\mathbb{E}_{\mathbb{P}_0}\!\left[\bigl(L_{i, 1} - L_{i, 0}\bigr)\bigl(L_{i', 1} - L_{i', 0}\bigr)\right] = \frac{1}{2}\Bigl[(1 + c_{d(i,i')})^{t-1} - (1 - c_{d(i,i')})^{t-1}\Bigr]. \tag{8}$$
**Crucial cancellation at $d(i, i') = 0$:** Because $g_i$ is centered, $c_0 = 4\varepsilon^2 \alpha^2 (p^0 - 1) = 0$, so the entire $d(i, i') = 0$ contribution vanishes **identically**.

For $r \ge 1$, note that $c_r \le c_K = 4 \varepsilon^2 \alpha(1 - \alpha) \le 4 \cdot \frac{1}{4} \cdot \frac{1}{4} = \frac{1}{4} < 1$, so $(1 - c_r)^{t-1} > 0$, whence
$$\frac{1}{2}\Bigl[(1 + c_r)^{t-1} - (1 - c_r)^{t-1}\Bigr] \;<\; \frac{1}{2}(1 + c_r)^{t-1} \;\le\; \frac{1}{2} \exp\bigl((t-1) c_r\bigr) \;\le\; \frac{1}{2} \exp\bigl(\lambda (p^{-r} - 1)\bigr).$$
Expanding $\mathbb{E}[\Delta_t^2]$ and observing that for uniform $i, i' \sim \mathrm{Unif}([m]^K)$ the overlap $R := d(i, i')$ follows $\mathrm{Binomial}(K, 1/m)$, we obtain
$$\mathbb{E}_{\mathbb{P}_0, A_t}\!\left[\Delta_t^2\right] \;=\; \frac{1}{m^{2K}} \sum_{i, i' \in [m]^K} \mathbb{P}[i \cup i' \subseteq A_t] \cdot \frac{1}{4}\mathbb{E}_{\mathbb{P}_0}\!\left[(L_{i,1}-L_{i,0})(L_{i',1}-L_{i',0})\right] \;\le\; S,$$
where
$$S \;:=\; \sum_{r=1}^K \binom{K}{r} \left(\frac{1}{m}\right)^r \left(1 - \frac{1}{m}\right)^{K-r} \cdot \alpha^2 p^{-r} \cdot \frac{1}{2} \exp\bigl(\lambda (p^{-r} - 1)\bigr). \tag{9}$$

**Step 4: Elementary analytical bound on $S$ and final constant.**
Consider the strictly convex function $\phi(x) := p^{-x} - 1$ on $[0, K]$ with $\phi(0) = 0$ and $\phi(K) = \alpha^{-1} - 1 \le 3$ (by (2)). By convexity, for every $r \in \{1, \dots, K\}$,
$$p^{-r} - 1 \;=\; \phi(r) \;\le\; \frac{r}{K}\phi(K) \;\le\; \frac{3r}{K}. \tag{10}$$
Since $\lambda = \frac{1}{6} K \ln m$, (10) gives $\exp(\lambda(p^{-r} - 1)) \le \exp(\frac{r}{2} \ln m) = m^{r/2}$. Using $p^{-r} \le p^{-K} \le 4$ and $(1 - 1/m)^{K-r} \le 1$ in (9):
$$S \;\le\; 2 \alpha^2 \sum_{r=1}^K \binom{K}{r} \left(\frac{m^{1/2}}{m}\right)^r \;=\; 2 \alpha^2 \left[\left(1 + \frac{1}{\sqrt{m}}\right)^K - 1\right] \;\le\; 2 \alpha^2 \left(e^{K/\sqrt{m}} - 1\right).$$
Since $m \ge 100 K^2$, we have $K / \sqrt{m} \le 0.1$, so
$$\sqrt{S} \;\le\; \alpha \sqrt{2(e^{0.1} - 1)} \;<\; 0.4587\,\alpha. \tag{11}$$
Substituting (11) into (6) and summing over $t = 1, \dots, T$:
$$\mathbb{E}_{i^*, b^*, \mathcal{S}}\!\left[\mathrm{Regret}_T(P_{i^*, b^*}; \mathcal{S})\right] \;\ge\; \varepsilon' K T \cdot \alpha\bigl(1 - \sqrt{2(e^{0.1}-1)}\bigr) \;=\; (1 - \alpha)\bigl(1 - \sqrt{2(e^{0.1}-1)}\bigr) \cdot \alpha \varepsilon K T.$$
Inserting $\alpha \varepsilon = \sqrt{\frac{K \ln m}{24 T}}$ from (3) and $1 - \alpha > 1 - e^{-1}$ yields
$$\mathbb{E}_{i^*, b^*, \mathcal{S}}\!\left[\mathrm{Regret}_T(P_{i^*, b^*}; \mathcal{S})\right] \;\ge\; (1 - e^{-1})\bigl(1 - \sqrt{2(e^{0.1}-1)}\bigr)\frac{1}{\sqrt{24}} \cdot K \sqrt{T \cdot K \ln m}.$$
Finally, since $m \ge 100 K^2 \ge 400$, $\ln D = K \ln(2m+2) = K\bigl(\ln m + \ln(2 + 2/m)\bigr) \le K \ln m \cdot \bigl(1 + \frac{\ln 2.005}{\ln 400}\bigr) < 1.12 K \ln m$. Thus $K \ln m > \frac{1}{1.12} \ln D$, giving
$$\sup_{\mathcal{S}} \max_{P \in \mathcal{P}_{G_{K, 2(m+1)}}} \mathrm{Regret}_T(P; \mathcal{S}) \;\ge\; \mathbb{E}_{i^*, b^*, \mathcal{S}}\!\left[\mathrm{Regret}_T(P_{i^*, b^*}; \mathcal{S})\right] \;\ge\; C_0 \cdot K \sqrt{T \ln D},$$
with $C_0 = (1 - e^{-1})(1 - \sqrt{2(e^{0.1}-1)}) / \sqrt{24 \cdot 1.12} = 0.06600535\ldots > 0.0660$. In particular, there exists a deterministic sequence $\mathcal{S}$ and a path $P^* \in \mathcal{P}_{G_{K, 2(m+1)}}$ with $\mathrm{Regret}_T(P^*; \mathcal{S}) \ge C_0 \cdot K \sqrt{T \ln D}$; since $T_{P^*} \le T$, the awake-time lower bound $C_0 \cdot K \sqrt{T_{P^*} \ln D}$ follows immediately (moreover $\mathbb{E}[T_{P^*}] = \alpha T \ge T/4$).

**Extension to simple DAGs $\widetilde{G}_{K, 2(m+1)}$.** On the subdivided graph $\widetilde{G}_{K, 2(m+1)}$ (path length $K_{\mathrm{simple}} = 2K$, same $D$), mark both edges $(v_{j-1}, u_{j,a,b})$ and $(u_{j,a,b}, v_j)$ awake/asleep identically and assign the identical loss $\ell_{t,(j,a,b)} \in \{0, 1\}$ to both edges. Every path loss doubles (scaling the regret by $2$) while the path length doubles from $K$ to $K_{\mathrm{simple}} = 2K$, leaving the constant $C_0 > 0.0660$ unchanged. For odd simple path length $K_{\mathrm{simple}} = 2K + 1 \ge 5$ ($K \ge 2$), append one always-awake $0$-loss edge to $v_{\mathrm{snk}}$; since $\frac{2K}{2K+1} \ge \frac{4}{5}$, the constant is at least $\frac{4}{5} C_0 > 0.0528$. $\square$

**Remark 1 (Refinement to $|E| = O(K^{2+\delta})$ and sharp comparison).** Choosing $\lambda = \frac{\delta}{6(1+\delta)} K \ln m$ in Step 4 yields $\Omega(\sqrt{\delta} \cdot K \sqrt{T \ln D})$ for any $\delta \in (0, 1]$ and $m \ge C_\delta K^{1+\delta}$ (so $|E| = O(K^{2+\delta})$). Conceptually, without sabotage, path losses are sums of edge losses, limiting the variance of path-loss differences to $O(K)$. Under sabotage, **even when all $K$ stages receive a single common bit $y_t$**, the sabotage mask $A_t$ acts as a combinatorial gate that binds this amplitude-$K$ global signal to a single target path $P^*$ out of $D = (2m+2)^K$ paths while keeping $P^*$ awake on $\approx T/e$ rounds and keeping distinct paths strictly uncorrelated ($\mathrm{Cov} = 0$ whenever $d(i,i') = 0$).

---

## 3. Resolution of Part A: Computational Intractability on Treewidth-2 Series-Parallel DAGs

We now prove that achieving **any** polynomial-in-$|E|$ sublinear specialist regret in $\mathrm{poly}(|V|, |E|, T)$ time is computationally hard—already on a simple series-parallel DAG $\widetilde{G}_n$ of treewidth $2$, and already under an **i.i.d. stochastic** adversary. As noted in the Abstract and Section 3.3, part (A2) recovers on $\widetilde{G}_n$ the DNF-hardness result established for sleeping Online Shortest Paths by Kale, Lee, and Pál (NIPS 2016; `arXiv:1509.03600`), while parts (A1) and (A3) establish direct reductions from exact recovery of noisy $\Theta(\log n)$-parities and distribution-free noisy decision trees on the same gadget.

### 3.1 The Conjunction-Encoding DAG $G_n$ and Its Simple Subdivision $\widetilde{G}_n$

For any integer $n \ge 1$, construct the $(n+1)$-stage series-parallel DAG $G_n$:
- Vertices: $v_0 = v_{\mathrm{src}}, v_1, \dots, v_n, v_{n+1} = v_{\mathrm{snk}}$.
- **Variable stages ($j = 1, \dots, n$):** Three parallel directed edges from $v_{j-1}$ to $v_j$:
  - $e_{j, 1}$ (literal $x_j$),
  - $e_{j, 0}$ (literal $\neg x_j$),
  - $e_{j, *}$ ("don't care", $x_j$ omitted).
- **Output stage ($j = n+1$):** Two parallel directed edges from $v_n$ to $v_{n+1}$: $e_{\mathrm{out}, 0}$ and $e_{\mathrm{out}, 1}$.
- **Simple planar series-parallel DAG $\widetilde{G}_n$ (treewidth $2$):** Subdivide each of the $3n+2$ edges with one intermediate vertex, giving $|V| = 4n+4$, $|E| = 6n+4$, max path length $K = 2n+2$, and total paths $D = 2 \cdot 3^n$.

**Encoding a labeled Boolean example $(x, y) \in \{0, 1\}^n \times \{0, 1\}$ with asymmetry parameter $\beta \in (0, 1]$:**
- **Awake set $A(x)$:** For each $j \in [n]$, mark $e_{j, x_j}$ and $e_{j, *}$ awake, and sabotage $e_{j, 1 - x_j}$. Mark both $e_{\mathrm{out}, 0}$ and $e_{\mathrm{out}, 1}$ awake. (On $\widetilde{G}_n$, mark both halves of each awake edge awake.) Notice $v_{\mathrm{src}}$ and $v_{\mathrm{snk}}$ are connected via $2^{n+1}$ awake paths on every $x \in \{0, 1\}^n$.
- **Losses $\boldsymbol{\ell}(y; \beta) \in [0, 1]^{A(x)}$:** Set loss $0$ on all variable-stage edges $j \in [n]$. On the output stage (first half of each subdivided edge in $\widetilde{G}_n$, with $0$ on the second half):
  $$\ell(e_{\mathrm{out}, 1}) = \begin{cases} 0 & \text{if } y = 1, \\ 1 & \text{if } y = 0, \end{cases} \qquad \ell(e_{\mathrm{out}, 0}) = \begin{cases} \beta & \text{if } y = 1, \\ 0 & \text{if } y = 0. \end{cases} \tag{12}$$
- **Bijection with labeled conjunctions:** Every $v_{\mathrm{src}}$–$v_{\mathrm{snk}}$ path $P_{C, b} \in \mathcal{P}_{\widetilde{G}_n}$ corresponds bijectively to a pair $(C, b)$ where $C : \{0, 1\}^n \to \{0, 1\}$ is a conjunction of literals (selecting $e_{j,1}$ for $x_j$, $e_{j,0}$ for $\neg x_j$, $e_{j,*}$ for omitted) and $b \in \{0, 1\}$ is the output edge $e_{\mathrm{out}, b}$. Crucially:
  $$P_{C, b} \subseteq A(x) \;\Longleftrightarrow\; C(x) = 1. \tag{13}$$
- **Learner's prediction:** When the learner plays path $P_t \subseteq A(x_t)$, define $\hat{y}_t \in \{0, 1\}$ as the unique $b \in \{0, 1\}$ such that $e_{\mathrm{out}, b} \in P_t$. Then $P_t \cdot \boldsymbol{\ell}_t = \ell_{t, e_{\mathrm{out}, \hat{y}_t}}$ and $P_{C, b} \cdot \boldsymbol{\ell}_t = \ell_{t, e_{\mathrm{out}, b}}$.

### 3.2 Main Computational Hardness Theorem (Part A)

**Theorem 2 (Computational Hardness of Online Sabotaged Shortest Path).**
*Suppose there exists a randomized algorithm $\mathcal{A}$ for Online Sabotaged Shortest Path on simple planar series-parallel DAGs of treewidth $2$ that runs in time $\mathrm{poly}(|V|, |E|, T)$ and achieves specialist regret*
$$\mathrm{Regret}_T(P) \;\le\; R(|V|, |E|, T) \;=\; O\!\left((|V| + |E|)^a \cdot T^{1 - \gamma}\right)$$
*simultaneously for all $P \in \mathcal{P}_G$, for some constants $a \ge 0$ and $\gamma \in (0, 1]$. Then there exist randomized polynomial-time algorithms solving all three of the following problems:*

1. **(A1) Exact Recovery of Noisy $\Theta(\log n)$-Parities ($k$-Sparse LPN):** *For any constant $c > 0$, any unknown subset $S \subseteq [n]$ of size $k \le c \log_2 n$, and any noise rate $\eta \in [0, \tfrac{1}{2})$ with $1 - 2\eta \ge 1/\mathrm{poly}(n)$, given i.i.d. samples $(x, \chi_S(x) \oplus \mathrm{Bern}(\eta))$ with $x \sim \mathrm{Unif}(\{0, 1\}^n)$ and $\chi_S(x) := \bigoplus_{i \in S} x_i$, there is an algorithm running in time $\mathrm{poly}(n, (1-2\eta)^{-1}, \log(1/\delta))$ that outputs the **exact** subset $S$ with probability at least $1 - \delta$.*
2. **(A2) Distribution-Free Improper PAC Learning of $\mathrm{poly}(n)$-Size DNF:** *For any unknown $s$-term DNF formula $f : \{0, 1\}^n \to \{0, 1\}$ and any unknown distribution $\mathcal{D}$ on $\{0, 1\}^n$, given i.i.d. examples $(x, f(x))$ with $x \sim \mathcal{D}$, there is an algorithm running in time $\mathrm{poly}(n, s, 1/\varepsilon, \log(1/\delta))$ that outputs a poly-time-evaluable hypothesis $h : \{0, 1\}^n \to \{0, 1\}$ with $\mathbb{P}_{x \sim \mathcal{D}}[h(x) \ne f(x)] \le \varepsilon$ with probability at least $1 - \delta$.*
3. **(A3) Distribution-Free Improper PAC Learning of Noisy $\mathrm{poly}(n)$-Size Decision Trees:** *For any unknown $s$-leaf decision tree $f : \{0, 1\}^n \to \{0, 1\}$, any distribution $\mathcal{D}$ on $\{0, 1\}^n$, and any random classification noise rate $\eta \in [0, \tfrac{1}{2})$, given i.i.d. noisy examples $(x, f(x) \oplus \mathrm{Bern}(\eta))$, there is an algorithm running in time $\mathrm{poly}(n, s, (1-2\eta)^{-1}, 1/\varepsilon, \log(1/\delta))$ that outputs a hypothesis $h$ with noiseless error $\mathbb{P}_{x \sim \mathcal{D}}[h(x) \ne f(x)] \le \varepsilon$ with probability at least $1 - \delta$.*

*Proof.* On $\widetilde{G}_n$ we have $|V| + |E| = 10n + 8 = O(n)$, so $\mathcal{A}$'s regret is bounded by $R(n, T) \le C n^a T^{1-\gamma}$ for a constant $C > 0$, and its total runtime over $T$ rounds is $\mathrm{poly}(n, T)$.

#### Proof of (A1) and (A3): Partitioned Conjunctions under Random Classification Noise
Let $f : \{0, 1\}^n \to \{0, 1\}$ be any function whose domain $\{0, 1\}^n$ is partitioned by $M$ disjoint conjunctions $C_1, \dots, C_M$ with constant values $f(x) = b_i \in \{0, 1\}$ whenever $C_i(x) = 1$. (For an $s$-leaf read-once decision tree, $M = s$ leaves—any redundant variable test along a root-to-leaf path can be pruned without increasing leaf count; for a $k$-parity $\chi_S$, $M = 2^k$ full assignments $a \in \{0, 1\}^k$ to the coordinates in $S$, with $b_a = \bigoplus_{r=1}^k a_r$.)

Given i.i.d. noisy samples $\mathcal{S} = ((x_1, y_1), \dots, (x_T, y_T))$ where $x_t \sim \mathcal{D}$ and $y_t = f(x_t) \oplus \xi_t$ with $\xi_t \sim \mathrm{Bern}(\eta)$ independent of $x_t$, feed $(A(x_t), \boldsymbol{\ell}(y_t; 1))$ (symmetric loss $\beta = 1$) to $\mathcal{A}$ on $\widetilde{G}_n$.

For each fixed realization $\mathcal{S}$ and each $i \in [M]$, $\mathcal{A}$'s specialist regret guarantee for path $P_{C_i, b_i}$ gives
$$\mathbb{E}_{\mathcal{A}}\!\left[\sum_{t=1}^T \mathbf{1}[C_i(x_t) = 1]\bigl(\mathbf{1}[\hat{y}_t \ne y_t] - \mathbf{1}[b_i \ne y_t]\bigr)\right] \;\le\; R(n, T).$$
Take expectation over $\mathcal{S}$. Fix $t \in [T]$ and condition on the past history $\mathcal{H}_{t-1}$, $\mathcal{A}$'s coins up to round $t$, and $x_t$. Since $\hat{y}_t$ is chosen *before* $y_t$ is revealed, $\xi_t \sim \mathrm{Bern}(\eta)$ is independent of $(\mathcal{H}_{t-1}, x_t, \hat{y}_t)$. Whenever $C_i(x_t) = 1$, we have $f(x_t) = b_i$, so:
- if $\hat{y}_t = b_i$, then $\mathbf{1}[\hat{y}_t \ne y_t] - \mathbf{1}[b_i \ne y_t] = 0$;
- if $\hat{y}_t \ne b_i$, then $\mathbf{1}[\hat{y}_t \ne y_t] - \mathbf{1}[b_i \ne y_t] = (1 - \xi_t) - \xi_t = 1 - 2\xi_t$, whose expectation is $1 - 2\eta$.

Therefore,
$$\mathbb{E}_{y_t \mid \mathcal{H}_{t-1}, x_t, \hat{y}_t}\!\left[\mathbf{1}[\hat{y}_t \ne y_t] - \mathbf{1}[b_i \ne y_t]\right] \;=\; (1 - 2\eta)\,\mathbf{1}[\hat{y}_t \ne f(x_t)]. \tag{14}$$
Summing over $i = 1, \dots, M$ and using $\sum_{i=1}^M \mathbf{1}[C_i(x_t) = 1] = 1$ yields
$$\frac{1}{T}\sum_{t=1}^T \mathbb{P}_{\mathcal{S}, \mathcal{A}}[\hat{y}_t \ne f(x_t)] \;\le\; \frac{M \cdot R(n, T)}{(1 - 2\eta)\, T} \;\le\; \frac{M C n^a}{(1 - 2\eta)\, T^\gamma}. \tag{15}$$

**Online-to-batch conversion.** Draw $t^* \sim \mathrm{Unif}([T])$, run $\mathcal{A}$ on $t^* - 1$ fresh i.i.d. samples $\mathcal{H}_{t^*-1}$ with internal coins $\omega_1$, freeze $\mathcal{A}$'s state $\sigma = (t^*, \mathcal{H}_{t^*-1}, \omega_1)$, and sample a fresh coin tape $\omega_2$ for a single round of $\mathcal{A}$. Define the deterministic $\mathrm{poly}(n, T)$-time hypothesis $h_{\sigma, \omega_2}(x) \in \{0, 1\}$ to be $\mathcal{A}$'s round-$t^*$ output $\hat{y}$ from frozen state $\sigma$ with coins $\omega_2$ on input $A(x)$. By symmetry of i.i.d. draws,
$$\mathbb{E}_{\sigma, \omega_2}\!\left[\mathrm{err}_{\mathcal{D}}(h_{\sigma, \omega_2})\right] \;=\; \frac{1}{T}\sum_{t=1}^T \mathbb{P}_{\mathcal{S}, \mathcal{A}}[\hat{y}_t \ne f(x_t)] \;\le\; \frac{M C n^a}{(1 - 2\eta) T^\gamma}.$$

- **Completing (A3) (Noisy $s$-leaf decision trees):** Set $M = s$ and choose $T = \bigl\lceil \bigl(\frac{4 s C n^a}{(1-2\eta)\varepsilon}\bigr)^{1/\gamma}\bigr\rceil = \mathrm{poly}(n, s, (1-2\eta)^{-1}, \varepsilon^{-1})$, so $\mathbb{E}[\mathrm{err}_{\mathcal{D}}(h_{\sigma,\omega_2})] \le \varepsilon/4$. By Markov's inequality, $\mathbb{P}[\mathrm{err}_{\mathcal{D}}(h_{\sigma,\omega_2}) \le \varepsilon/2] \ge 1/2$. Repeating independently $B = \lceil \log_2(2/\delta)\rceil$ times produces hypotheses $h_1, \dots, h_B$ such that with probability $\ge 1 - \delta/2$, at least one has noiseless error $\le \varepsilon/2$. Since noisy error satisfies $\mathbb{P}[h(x) \ne y] = \eta + (1-2\eta)\,\mathrm{err}_{\mathcal{D}}(h)$, picking the empirical risk minimizer among $\{h_1, \dots, h_B\}$ on $N_{\mathrm{val}} = \lceil \frac{8}{(1-2\eta)^2 \varepsilon^2} \ln(4B/\delta) \rceil$ fresh noisy samples yields $\mathrm{err}_{\mathcal{D}}(\hat{h}) \le \varepsilon$ with probability $\ge 1 - \delta$ by Hoeffding's inequality and a union bound.

- **Completing (A1) (Exact recovery of noisy $k$-parity for $k \le c \log_2 n$):** Set $M = 2^k \le n^c$, $\mathcal{D} = \mathrm{Unif}(\{0, 1\}^n)$, and $T = \bigl\lceil \bigl(\frac{8 \cdot 2^k C n^a}{1 - 2\eta}\bigr)^{1/\gamma}\bigr\rceil = \mathrm{poly}(n, (1-2\eta)^{-1})$. Then $\mathbb{E}[\mathrm{err}(h_{\sigma,\omega_2})] \le 1/8$, so by Markov's inequality with probability $\ge 1/2$, the $\pm 1$-valued deterministic poly-time function $\tilde{h}(x) := (-1)^{h_{\sigma,\omega_2}(x)}$ satisfies
  $$\widehat{\tilde{h}}(S) \;=\; \mathbb{E}_{x \sim \mathrm{Unif}(\{0,1\}^n)}\!\left[\tilde{h}(x)(-1)^{\chi_S(x)}\right] \;=\; 1 - 2\,\mathrm{err}(h_{\sigma,\omega_2}) \;\ge\; \frac{1}{2}.$$
  Repeat independently $B = \lceil \log_2(3/\delta) \rceil$ times to get $\tilde{h}_1, \dots, \tilde{h}_B$ (with probability $\ge 1 - \delta/3$, at least one has $|\widehat{\tilde{h}}_r(S)| \ge 1/2$). Because each $\tilde{h}_r$ is an explicit $\mathrm{poly}(n)$-time circuit we can query at arbitrary $x \in \{0, 1\}^n$, run the **Goldreich–Levin / Kushilevitz–Mansour** algorithm on each $\tilde{h}_r$ with threshold $\theta = 1/2$ and failure probability $\delta/(3B)$. In time $\mathrm{poly}(n, \log(1/\delta))$, this returns a combined candidate list $L \subseteq 2^{[n]}$ of size $|L| = O(B) = O(\log(1/\delta))$ containing $S$ with probability $\ge 1 - 2\delta/3$. Finally, draw $N_{\mathrm{val}} = \bigl\lceil \frac{8}{(1-2\eta)^2} \ln\frac{6|L|}{\delta}\bigr\rceil$ fresh noisy samples $(x_r, y_r)$ and output
  $$\hat{S} \;:=\; \arg\max_{S' \in L} \frac{1}{N_{\mathrm{val}}} \sum_{r=1}^{N_{\mathrm{val}}} (-1)^{y_r \oplus \chi_{S'}(x_r)}.$$
  The population mean is $1 - 2\eta$ for $S' = S$ and $0$ for every $S' \ne S$ (since $x_r \sim \mathrm{Unif}(\{0,1\}^n)$). By Hoeffding's inequality and a union bound over $L$, $\hat{S} = S$ with probability $\ge 1 - \delta$.

#### Proof of (A2): Distribution-Free Improper PAC Learning of $s$-Term DNF
Let $f(x) = \bigvee_{i=1}^s C_i(x)$ be any $s$-term DNF and $\mathcal{D}$ any distribution on $\{0, 1\}^n$. (Without loss of generality, omit any contradictory term containing both $x_j$ and $\neg x_j$, which evaluates identically to $0$, so every remaining term $C_i$ corresponds to a valid path $P_{C_i, 1}$ in $\widetilde{G}_n$.) Set asymmetry parameter $\beta := \varepsilon / 8$ (assuming without loss of generality $\varepsilon \le 1$) and choose $T = \mathrm{poly}(n, s, 1/\varepsilon)$ large enough that
$$\left(1 + \frac{s}{\beta}\right)\frac{R(n, T)}{T} \;\le\; \frac{\varepsilon}{8}.$$
Feed i.i.d. examples $(x_t, f(x_t))$ to $\mathcal{A}$ on $\widetilde{G}_n$ with asymmetric losses $\boldsymbol{\ell}(y_t; \beta)$ from (12).

1. **False-negative bound (from the $s$ DNF terms):** For each $i \in [s]$, path $P_{C_i, 1}$ is awake iff $C_i(x_t) = 1$, which implies $y_t = f(x_t) = 1$. On every such round, $P_{C_i, 1} \cdot \boldsymbol{\ell}_t = 0$ and $P_t \cdot \boldsymbol{\ell}_t = \beta\,\mathbf{1}[\hat{y}_t = 0]$. Thus $\mathcal{A}$'s regret bound for $P_{C_i, 1}$ yields
   $$\beta \sum_{t=1}^T \mathbb{P}[C_i(x_t) = 1 \land \hat{y}_t = 0] \;\le\; R(n, T).$$
   By the union bound over $i = 1, \dots, s$ (since $f(x_t) = 1 \iff \exists i,\, C_i(x_t) = 1$),
   $$\frac{1}{T}\sum_{t=1}^T \mathbb{P}[f(x_t) = 1 \land \hat{y}_t = 0] \;\le\; \frac{s \cdot R(n, T)}{\beta T}. \tag{16}$$

2. **False-positive bound (from the empty conjunction $\top$):** Path $P_{\top, 0}$ (selecting $e_{j,*}$ at all $j \in [n]$ and $e_{\mathrm{out}, 0}$) is awake on **every** round $t \in [T]$. From (12):
   - when $y_t = 0$: $P_t \cdot \boldsymbol{\ell}_t - P_{\top, 0} \cdot \boldsymbol{\ell}_t = \mathbf{1}[\hat{y}_t = 1] - 0 = \mathbf{1}[\hat{y}_t = 1]$;
   - when $y_t = 1$: $P_t \cdot \boldsymbol{\ell}_t - P_{\top, 0} \cdot \boldsymbol{\ell}_t = \beta\,\mathbf{1}[\hat{y}_t = 0] - \beta = -\beta\,\mathbf{1}[\hat{y}_t = 1]$.

   Therefore $\mathcal{A}$'s regret bound for $P_{\top, 0}$ yields
   $$\sum_{t=1}^T \mathbb{P}[f(x_t) = 0 \land \hat{y}_t = 1] - \beta \sum_{t=1}^T \mathbb{P}[f(x_t) = 1 \land \hat{y}_t = 1] \;\le\; R(n, T),$$
   and since $\mathbb{P}[f(x_t) = 1 \land \hat{y}_t = 1] \le 1$, dividing by $T$ gives
   $$\frac{1}{T}\sum_{t=1}^T \mathbb{P}[f(x_t) = 0 \land \hat{y}_t = 1] \;\le\; \beta + \frac{R(n, T)}{T}. \tag{17}$$

Adding (16) and (17):
$$\frac{1}{T}\sum_{t=1}^T \mathbb{P}[\hat{y}_t \ne f(x_t)] \;\le\; \beta + \left(1 + \frac{s}{\beta}\right)\frac{R(n, T)}{T} \;\le\; \frac{\varepsilon}{8} + \frac{\varepsilon}{8} \;=\; \frac{\varepsilon}{4}. \tag{18}$$
Applying the exact same online-to-batch conversion, $B = \lceil \log_2(2/\delta)\rceil$-fold Markov amplification, and empirical validation on $O(\varepsilon^{-2} \log(B/\delta))$ fresh examples outputs a $\mathrm{poly}(n, s, 1/\varepsilon)$-time hypothesis $\hat{h}$ with $\mathrm{err}_{\mathcal{D}}(\hat{h}) \le \varepsilon$ with probability $\ge 1 - \delta$. $\square$

### 3.3 Complexity-Theoretic Significance and Comparison with Prior Work

- **Prior Resolution of DNF Hardness (Kale, Lee, and Pál 2016):** Satyen Kale, Chansoo Lee, and Dávid Pál (*Hardness of Online Sleeping Combinatorial Optimization Problems*, NIPS 2016, pp. 2181–2189; `arXiv:1509.03600`) established that polynomial-time sublinear per-action (specialist) regret for sleeping Online Shortest Paths (as well as MST, $k$-subsets, min-cut, and bipartite matching) is at least as hard as PAC learning DNF expressions, settling the computational half of Koolen, Warmuth, and Adamskiy (2015). Part (A2) of Theorem 2 recovers this barrier cleanly on the explicit simple treewidth-$2$ series-parallel DAG $\widetilde{G}_n$ with its core reduction machine-checked in Lean 4.
- **Breaking the Noisy $\Theta(\log n)$-Parity Barrier (A1) & Noisy Decision Trees (A3):** The fastest known algorithms for learning noisy $k$-parities run in time $n^{c k}$ (Valiant 2015 achieves $n^{0.8 k}$), which is quasipolynomial $n^{\Omega(\log n)}$ for $k = \Theta(\log n)$ (Feldman et al. 2006; Valiant 2015). Parts (A1) and (A3) extend the treewidth-$2$ gadget reduction to exact parity recovery and noisy decision-tree learning under arbitrary RCN rate $\eta < \frac{1}{2}$.
- **Random $k$-SAT / $k$-XOR Refutation:** Distribution-free improper PAC learning of $\mathrm{poly}(n)$-size DNF has been open for over four decades (best known runtime $2^{\tilde{O}(n^{1/3})}$, Klivans & Servedio 2004). By Daniely and Shalev-Shwartz (COLT 2016), improper PAC learning of $\mathrm{poly}(n)$-size DNF further contradicts the hardness of refuting random $k$-SAT / $k$-XOR formulas at sub-threshold clause density $n^{\varepsilon k}$ for small $\varepsilon > 0$ (e.g., $\varepsilon < 1/2$).
- **Comparison to Kanade & Steinke (2014):** Whereas Kanade and Steinke (2014) proved hardness for Kleinberg et al.'s (2010) stronger ranking-based policy regret, both Kale, Lee, & Pál (2016) and Theorem 2 show that weakening to specialist regret (1) does **not** restore polynomial-time tractability—even on treewidth-$2$ series-parallel DAGs.

---

## 4. Structural Barriers for Collapsed Algorithms & Positive Tractability Dichotomy

Why does the classical "collapsed edge-parameter" paradigm of Takimoto and Warmuth (2003) and Koolen, Warmuth, and Kivinen (2010)—which maintains one weight per edge rather than one per path—fail under sabotage? We establish two unconditional structural barriers and then identify the exact boundary where collapsed algorithms **do** succeed.

### 4.1 Unconditional Barriers on $G_{2, 2}$

**Proposition 2 (Rank-1 Non-Factorizability of Specialist Hedge Weights).**
*Consider the $2$-stage graph $G_{2, 2}$ ($|V|=3$, $|E|=4$, $4$ paths $\{00, 01, 10, 11\}$) initialized with uniform path weights $w_1(i, j) = \frac{1}{4}$ (a rank-$1$ weight matrix with additive log-weight structure $\ln w_1(i, j) = \ln u_1(i) + \ln u_2(j)$). After a **single** sabotaged round with $A_1 = \{(1,0)\} \cup \{(2,0), (2,1)\}$ and stage-$2$ losses $\ell_{1,(2,0)} = 1$, $\ell_{1,(2,1)} = 0$, the Specialist Hedge weight matrix $w_2 \in \mathbb{R}_{>0}^{2 \times 2}$ has non-vanishing log cross-ratio*
$$\ln\frac{w_2(0, 0)\, w_2(1, 1)}{w_2(0, 1)\, w_2(1, 0)} \;=\; -\eta \;\ne\; 0,$$
*and therefore has $\operatorname{rank}(w_2) = 2$ and cannot be represented in edge-collapsed product form $w_2(i, j) = u_1(i)\, u_2(j)$ for any edge weights $u_1, u_2 : \{0, 1\} \to \mathbb{R}_{>0}$.*

*Proof.* Sleeping paths retain $w_2(1, 0) = w_2(1, 1) = \frac{1}{4}$. Awake paths update multiplicatively and renormalize within awake mass $\frac{1}{2}$ to $w_2(0, 0) = \frac{1}{2}\frac{e^{-\eta}}{1 + e^{-\eta}}$ and $w_2(0, 1) = \frac{1}{2}\frac{1}{1 + e^{-\eta}}$. Hence $\frac{w_2(0,0) w_2(1,1)}{w_2(0,1) w_2(1,0)} = e^{-\eta}$. Any product form $u_1(i) u_2(j)$ has cross-ratio $\frac{u_1(0)u_2(0) u_1(1)u_2(1)}{u_1(0)u_2(1) u_1(1)u_2(0)} = 1$, a contradiction. $\square$

**Proposition 3 (Linear Regret of Decoupled Stage-Wise Learners on $G_{2, 2}$).**
*On $G_{2, 2}$, let $\mathcal{A}_{\mathrm{dec}}$ be any learner whose stage-$2$ choice probability $q_t = \mathbb{P}[I_{t, 2} = 1 \mid \mathcal{H}_{t-1}, A_t]$ depends only on past history and $A_{t, 2}$ (ignoring $A_{t, 1}$)—which includes independent per-stage Specialist Hedge and any edge-marginal learner without cross-stage conditioning. Consider the stochastic adversary drawing $z_t \stackrel{\text{i.i.d.}}{\sim} \mathrm{Unif}(\{0, 1\})$ each round, setting $A_{t, 1} = \{0\}, A_{t, 2} = \{0, 1\}, \ell_{t, 2} = (1, 0)$ if $z_t = 0$, and $A_{t, 1} = \{1\}, A_{t, 2} = \{0, 1\}, \ell_{t, 2} = (0, 1)$ if $z_t = 1$ (with stage-$1$ loss $0$). Then*
$$\mathbb{E}\!\left[\mathrm{Regret}_T(01) + \mathrm{Regret}_T(10)\right] \;=\; \frac{T}{2}, \qquad \text{so} \qquad \sup_{\mathcal{S}} \max_{P \in \{01, 10\}} \mathrm{Regret}_T(P; \mathcal{S}) \;\ge\; \frac{T}{4}.$$
*Moreover, under the deterministic alternating sequence ($z_t = (t-1) \bmod 2$), independent stage-$2$ Specialist Hedge maintains $q_t = \frac{1}{2}$ on every odd round and $q_t = \frac{1}{1+e^{-\eta}} > \frac{1}{2}$ on every even round, incurring exact regrets $\mathrm{Regret}_T(01) = \frac{1}{2}\lceil T/2 \rceil \ge \frac{T}{4}$ and $\mathrm{Regret}_T(10) = \frac{1}{1+e^{-\eta}}\lfloor T/2 \rfloor$.*

*Proof.* Because $\mathcal{A}_{\mathrm{dec}}$ ignores $A_{t, 1}$, its stage-$2$ probability $q_t$ is independent of $z_t$. On round $t$:
- If $z_t = 0$ (prob $1/2$), path $01$ is awake with loss $0$ while the learner pays $1 - q_t$.
- If $z_t = 1$ (prob $1/2$), path $10$ is awake with loss $0$ while the learner pays $q_t$.
Therefore $\mathbb{E}[\mathrm{Regret}_T(01) + \mathrm{Regret}_T(10)] = \sum_{t=1}^T \mathbb{E}[\frac{1}{2}(1 - q_t) + \frac{1}{2} q_t] = \frac{T}{2}$, so $\max_{P \in \{01, 10\}} \mathbb{E}[\mathrm{Regret}_T(P)] \ge \frac{T}{4}$, and by the probabilistic method there exists a deterministic sequence $\mathcal{S}$ achieving $\max_{P \in \{01, 10\}} \mathrm{Regret}_T(P; \mathcal{S}) \ge \frac{T}{4}$.

For the deterministic alternating sequence $z_t = (t-1)\bmod 2$ with uniform initialization on stage $2$ (always awake): before each odd round $t = 2r - 1$ ($r \ge 1$), the two stage-$2$ edges have accrued identical cumulative losses $(r-1, r-1)$, so independent stage-$2$ Specialist Hedge plays $q_{2r-1} = \frac{1}{2}$ and suffers loss $1 - q_{2r-1} = \frac{1}{2}$ while awake path $01$ suffers $0$, yielding $\mathrm{Regret}_T(01) = \frac{1}{2}\lceil T/2 \rceil \ge \frac{T}{4}$. Before each even round $t = 2r$, the cumulative stage-$2$ losses are $(r, r-1)$, so $q_{2r} = \frac{1}{1 + e^{-\eta}} > \frac{1}{2}$ and awake path $10$ suffers $0$ while the learner suffers $q_{2r}$, yielding $\mathrm{Regret}_T(10) = \frac{1}{1 + e^{-\eta}}\lfloor T/2 \rfloor$. $\square$

### 4.2 Sharp Positive Dichotomy: When Collapsed Algorithms Succeed

In contrast to Theorems 1 and 2, the moment sabotage is stage-wise independent, stationary across rounds, and decoupled from losses (the stationary stochastic-sabotage setting of Neu and Valko 2014), **both** computational hardness **and** the $\sqrt{K}$ range-factor penalty vanish simultaneously:

**Proposition 4 (Collapsed $O(|E|)$-Time Algorithm with $\sqrt{\frac{1}{2} K T \ln D}$ Regret under Independent Stationary Sabotage).**
*Consider $G_{K, m}$ ($K$ stages, $m$ parallel edges per stage, $|E| = K m$, $D = m^K$). Suppose the loss sequence $(\boldsymbol{\ell}_1, \dots, \boldsymbol{\ell}_T)$ is arbitrary oblivious adversarial, while the sabotage sets $A_t = A_{t, 1} \times \dots \times A_{t, K}$ are mutually independent across stages $j \in [K]$ with stationary per-stage marginals $\rho_{j, a} = \mathbb{P}[a \in A_{t, j}]$ (each $A_{t, j} \ne \emptyset$), and independent of $(\boldsymbol{\ell}_1, \dots, \boldsymbol{\ell}_T)$. Running $K$ independent copies of $m$-expert Specialist Hedge—one per stage $j \in [K]$ with $\eta = \sqrt{\frac{8 \ln m}{T}}$—takes $O(|E|)$ time and space per round and guarantees for every path $P = (i_1, \dots, i_K) \in [m]^K$:*
$$\mathbb{E}_A\!\left[\mathrm{Regret}_T(P)\right] \;\le\; K \sqrt{\frac{1}{2} T \ln m} \;=\; \sqrt{\frac{1}{2} K T \ln D}.$$

*Proof.* Because stage $j$'s Specialist Hedge observes only $(A_{1, j}, \boldsymbol{\ell}_{1, j}, \dots, A_{t, j}, \boldsymbol{\ell}_{t, j})$, its choice $I_{t, j}$ is independent of $\{A_{t, r} : r \ne j\}$. By stationarity across $t$, $\rho_{-j} := \prod_{r \ne j} \mathbb{P}[i_r \in A_{t, r}] \in [0, 1]$ is independent of $t$. By linearity of expectation and stage-wise independence:
$$\begin{aligned}
\mathbb{E}_A\!\left[\mathrm{Regret}_T(P)\right]
&= \sum_{j=1}^K \rho_{-j}\, \mathbb{E}_{A_{\cdot, j}}\!\left[\sum_{t : i_j \in A_{t, j}} \bigl(\mathbb{E}[\ell_{t, j, I_{t, j}}] - \ell_{t, j, i_j}\bigr)\right] \\
&\le \sum_{j=1}^K \rho_{-j} \sqrt{\frac{1}{2} T \ln m} \;\le\; K \sqrt{\frac{1}{2} T \ln m} \;=\; \sqrt{\frac{1}{2} K T \ln D},
\end{aligned}$$
where the first inequality applies Proposition 1 to each single-stage ($K=1$, $m$-expert) Specialist Hedge learner and uses $\rho_{-j} \in [0, 1]$. $\square$

*(Remark: Stationarity in $t$ is genuinely needed in Proposition 4—if $\rho_{t, r}$ varied adversarially with $t$, the adversary could simulate the correlated alternating attack of Proposition 3. Also, whenever $K = O(1)$ or $D = \mathrm{poly}(|V|, |E|)$, exact Specialist Hedge runs in $\mathrm{poly}(|V|, |E|)$ time directly.)*

---

## 5. Summary Table of the Complete Resolution

| Question in Koolen–Warmuth–Adamskiy (COLT 2015) | Verdict | Exact Theorem / Bound | Graph Class |
| :--- | :--- | :--- | :--- |
| **Part B (Statistical):** Can any algorithm beat $K\sqrt{T\ln D}$ down to $\tilde{O}(\sqrt{KT\ln D})$ under adversarial sabotage? | **NO (Unconditional, novel)** | Minimax regret $\ge 0.0660\, K\sqrt{T\ln D}$ vs. Specialist Hedge $\le 0.7071\, K\sqrt{T\ln D}$; $\Theta(\sqrt{K})$ gap vs. Component Hedge without sabotage | Simple planar series-parallel DAGs of treewidth $2$ ($\widetilde{G}_{K, 2(m+1)}$, $m = 100 K^2$) |
| **Part A (Computational):** Does a $\mathrm{poly}(|V|, |E|)$-time algorithm exist achieving $\mathrm{poly}(|V|, |E|) T^{1-\gamma}$ specialist regret under adversarial sabotage? | **NO (Hard; A2 prior art: Kale–Lee–Pál 2016)** | Implies $\mathrm{poly}(n)$-time (A1) exact recovery of noisy $\Theta(\log n)$-parities, (A2) improper PAC learning of $\mathrm{poly}(n)$-size DNF, (A3) noisy $\mathrm{poly}(n)$-size decision trees | Simple planar series-parallel DAGs of treewidth $2$ ($\widetilde{G}_n$, $|V|=4n+4$, $|E|=6n+4$), even i.i.d. stochastic $(A_t, \boldsymbol{\ell}_t)$ |
| **Structural Barrier:** Can Specialist Hedge weights be collapsed to edge parameters? | **NO (Unconditional)** | Cross-ratio $= -\eta \ne 0$ after 1 round; decoupled learners incur $\ge T/4$ regret | $G_{2, 2}$ ($3$ vertices, $4$ edges) |
| **Positive Dichotomy:** What if sabotage is stage-wise independent, stationary, and independent of adversarial losses? | **YES ($O(|E|)$ time)** | Decoupled stage-wise Specialist Hedge achieves $\le \sqrt{\frac{1}{2} K T \ln D}$ in $O(|E|)$ time | $G_{K, m}$ with product stationary sabotage $A_t \perp \boldsymbol{\ell}_t$ |

---

## References

- J.-Y. Audibert, S. Bubeck, and G. Lugosi (2013). *Regret in online combinatorial optimization.* Mathematics of Operations Research, 39(1):31–45 (`arXiv:1204.4710v2`).
- N. Cesa-Bianchi, P. Gaillard, G. Lugosi, and G. Stoltz (2012). *Mirror descent meets fixed share (and feels no regret).* NeurIPS 25, pp. 980–988.
- A. Daniely and S. Shalev-Shwartz (2016). *Complexity theoretic limitations on learning DNF's.* COLT 2016, PMLR Vol. 49, pp. 815–830.
- V. Feldman, P. Gopalan, S. Khot, and A. K. Ponnuswami (2006). *New results for learning noisy parities and halfspaces.* FOCS 2006.
- Y. Freund, R. E. Schapire, Y. Singer, and M. K. Warmuth (1997). *Using and combining predictors that specialize.* STOC 1997, pp. 334–343.
- O. Goldreich and L. A. Levin (1989). *A hard-core predicate for all one-way functions.* STOC 1989, pp. 25–32.
- S. Kale, C. Lee, and D. Pál (2016). *Hardness of online sleeping combinatorial optimization problems.* Advances in Neural Information Processing Systems (NIPS) 29, pp. 2181–2189 (`arXiv:1509.03600`).
- V. Kanade and T. Steinke (2014). *Learning hurdles for sleeping experts.* ACM Transactions on Computation Theory, 6(3):11:1–11:16.
- R. Kleinberg, A. Niculescu-Mizil, and Y. Sharma (2010). *Regret bounds for sleeping experts and bandits.* Machine Learning, 80(2–3):245–272.
- A. R. Klivans and R. A. Servedio (2004). *Learning DNF in time $2^{\tilde{O}(n^{1/3})}$.* JCSS, 68(2):303–318.
- W. M. Koolen, M. K. Warmuth, and D. Adamskiy (2015). *Open problem: Online sabotaged shortest path.* COLT 2015, JMLR W&CP / PMLR Vol. 40, pp. 1764–1766.
- W. M. Koolen, M. K. Warmuth, and J. Kivinen (2010). *Hedging structured concepts.* COLT 2010, pp. 93–105.
- E. Kushilevitz and Y. Mansour (1993). *Learning decision trees using the Fourier spectrum.* SIAM J. Comput., 22(6):1331–1348.
- G. Neu and M. Valko (2014). *Online combinatorial optimization with stochastic decision sets and adversarial losses.* NeurIPS 27, pp. 2780–2788.
- Q. Nguyen and N. A. Mehta (2024). *Near-optimal per-action regret bounds for sleeping bandits.* AISTATS 2024, PMLR Vol. 238.
- F. Orabona (2026). *Online learning: A modern introduction using convex optimization.* `arXiv:1912.13213v10`.
- E. Takimoto and M. K. Warmuth (2003). *Path kernels and multiplicative updates.* JMLR, 4:773–818.
- G. Valiant (2015). *Finding correlations in subquadratic time, with applications to learning parities and the closest pair problem.* JACM, 62(2):13:1–13:45.
- L. G. Valiant (1984). *A theory of the learnable.* Communications of the ACM, 27(11):1134–1142.
