# Summary — FRL-583

**Question:** *Can a peer audit and its scoring rule be optimized together?*  
**Source:** Fang-Yi Yu and Yuang Zhang, *"Speakeasy: Auditing Cheap Signals in Peer Prediction"* (`arXiv:2612.31719v1`, Section 6, p. 11, 2026)  
**Verdict:** **NO (Disproof assuming $\mathrm{P} \neq \mathrm{NP}$)**

---

## Plain-Language Overview

In peer prediction with cheap signals (such as LLM-generated reviews), a principal wants to incentivize two reviewers to buy an expensive, high-quality signal rather than copy one of several cheap alternatives. Under the *Speakeasy* mechanism, the principal chooses both a symmetric bounded scoring rule $s : \Omega \times \Omega \to [0, 1]$ (with positive semidefinite expected-score matrix $A(s)$) and a randomized audit distribution $r$ over the cheap sources, aiming to maximize the strong-truthfulness cost tolerance $\Lambda(s, r)$.

When the scoring rule $s$ is fixed, finding the optimal audit distribution $r$ is a linear program and runs in polynomial time. Yu and Zhang asked whether optimizing $s$ and $r$ *together* — up to additive error $\varepsilon$ in time $\mathrm{poly}(L, 1/\varepsilon)$ — is also tractable.

We prove that the answer is **NO** unless $\mathrm{P} = \mathrm{NP}$. Jointly designing the scoring rule and audit distribution is **polynomial-gap NP-hard**, even if an algorithm is allowed to output real algebraic numbers encoded via integer polynomials and rational isolating intervals. The core mathematical obstruction is that each cheap source's incentive margin decomposes into a *bilinear* coupling $(B(s)r)_i$ between $s$ and $r$ plus a *hinge* self-comparison penalty $c_i(s) = \min\{0, A(i, 0) - A(i, i)\}$ depending only on $s$. Using an explicit exchangeable mixture of disjoint binary "worlds," these two terms encode the $\mathrm{CLIQUE}$ decision problem cleanly with an inverse-polynomial objective gap.

---

## Technical Result

For every simple undirected graph $G = (V, E)$ on $n \ge 3$ vertices and integer $2 \le k \le n - 1$, we construct in time $O(n^6 \log n)$ an explicit exchangeable latent-mixture instance $\mathcal{I}(G, k)$ with $|\Omega| = 4n + 2$, $d = 2n + |\overline{E}| + 1 \le (n^2 + 3n + 2)/2$, input bit length $L = O(n^6 \log n)$, an explicit rational threshold $T_{\mathrm{YES}} \in (0, 1) \cap \mathbb{Q}$, and an explicit rational gap $\Delta \in (0, 1) \cap \mathbb{Q}$ with $\Delta > \frac{1}{9600 n^2 k} > \frac{1}{9600 n^3}$ such that:

- **Completeness (YES case, $\omega(G) \ge k$):** There exists an *exactly admissible* rational pair $(s^*, r^*)$ with diagonal $s^* \in \{0, 1\}^{\Omega \times \Omega}$ and $A(s^*) \succeq 0$ achieving $\Lambda(s^*, r^*) = T_{\mathrm{YES}}$, so $\Lambda^* \ge T_{\mathrm{YES}}$.
- **Soundness (NO case, $\omega(G) \le k - 1$):** For *every* symmetric score $s : \Omega \times \Omega \to [0, 1]$ and *every* audit distribution $r \in \Delta_C$ — even without imposing the positive semidefiniteness constraint $A(s) \succeq 0$ — we have $\Lambda(s, r) \le T_{\mathrm{YES}} - \frac{1}{4}\Delta$, so $\Lambda^* \le T_{\mathrm{YES}} - \frac{1}{4}\Delta$.
- **End-to-end decision separation:** Invoking any $\mathrm{poly}(L, 1/\varepsilon)$-time algorithm at $\varepsilon_0 = \Delta / 8 = \Omega(1/n^3)$, rounding any rational or real-algebraic entries to precision $\eta = \varepsilon_0 / (16(d + 1))$ via $T = \lceil \log_2 \lceil 1/\eta \rceil \rceil + 1 = O(\log n)$ dyadic bisection steps (handling all four isolating-interval types), and evaluating $\tilde{\Lambda}(\tilde{s}, \tilde{r}) \in \mathbb{Q}$ against $\tau = T_{\mathrm{YES}} - \frac{3}{16}\Delta$ decides $\mathrm{CLIQUE}$ in polynomial time. (No bounded-error randomized $\mathrm{poly}(L, 1/\varepsilon)$-time algorithm exists unless $\mathrm{NP} \subseteq \mathrm{BPP}$.)

A complementary structural remark shows via Maurey's empirical method that constant-$\varepsilon$ approximation can be enumerated over $O((\log d)/\varepsilon^2)$-sparse audits in quasipolynomial time, explaining why inverse-polynomial additive hardness is the sharpest scale compatible with the Exponential Time Hypothesis.

---

## Machine Verification Receipt

- **Formal artifact:** `Solution.lean` (`4,780` lines, `249,279` bytes, strictly under the `256,000` B asset limit)
- **SHA-256:** `7dc26c222840892891263e387573d626ba006bede5813f8ec98b146b205d5b4e`
- **Lean / Mathlib:** Lean 4.24.0 (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`), Mathlib (`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`)
- **Replay command:** `lean --trust=0 -M3600 -j2 -DwarningAsError=true Solution.lean` (`exit_code = 0`, `stderr = ""`)
- **Certified targets:** `5 / 5` checked in `FrontierRL.PeerAudit583.Certificate` (`checkedModelAndWorldLemmas`, `checkedReductionInstanceAndBounds`, `checkedCompletenessYes`, `checkedSoundnessNo`, `checkedLipschitzDyadicAndCliqueReduction`)
- **Axioms:** exclusively `["propext", "Classical.choice", "Quot.sound"]`
