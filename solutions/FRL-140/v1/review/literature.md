# Literature and Novelty Audit · FRL-140

- **Audit date:** 2026-12-24
- **Question:** FRL-140 v1 (*"Can a learner predict a long computation from polylogarithmically many state labels?"*, Edition 2026.9)
- **Disposition:** **No matching prior resolution located as of December 24, 2026.** (Provisional novelty assessment; independent human peer review and priority confirmation remain pending.)

---

## 1. Primary Source and Cited Prior Literature

### Primary Source (`sequencecurriculum`)
- **Nived Rajaraman, Audrey Huang, Miroslav Dudík, Robert Schapire, Dylan Foster, and Akshay Krishnamurthy (2026).** *Learning to Reason with Curriculum II: Compositional Generalization.* `arXiv:2606.27721v1` (posted June 26, 2026; `https://arxiv.org/pdf/2606.27721v1`).
- **Companion paper (Part I):** Same authors, *Learning to Reason with Curriculum I: Provable Benefits of Autocurriculum*, `arXiv:2603.18325` and COLT 2026.
- **Exact open gap posed in Part II:**
  - *Problem 2.6 (p. 6)* introduces interactive Chain-of-Thought supervision (iSFT) for simulating length-$T$ deterministic semiautomata from a supplied one-step transition class $\Pi \subseteq S^{S \times \Sigma}$.
  - *Theorem 3.4 (pp. 13–14)* analyzes `AutoLearn`, which recursively decomposes length-$T$ sequences into shorter sub-problems via multiscale boosting around a black-box one-step PAC learner, obtaining subpolynomial complexity $\exp(\tilde{O}(\sqrt{\log T}))$ in $T$.
  - *Section 6.2.1 ("Optimality of $T$ Dependency in Theorem 3.4", pp. 29–30)* explicitly asks whether the $\exp(O(\sqrt{\log T}))$ dependence can be improved to $\operatorname{polylog}(T)$ using only i.i.d. learnability of the one-step class (finite Natarajan dimension $d$, with no alphabet-size dependence).
  - *Theorem 6.4 (p. 30) and Appendix Lemma F.11 (p. 81)* obtain logarithmic-in-$T$ labels per sampled prompt only under a **finite online mistake bound** (Littlestone-type assumption); translating Natarajan dimension into a mistake bound via counting introduces a $\log |\Sigma|$ factor that diverges for infinite alphabets.
- **Follow-up check through December 24, 2026:** Searches across arXiv, OpenReview, COLT/NeurIPS 2026 proceedings, and author publication lists confirm no revision (`v2`) or follow-up paper resolving Section 6.2.1.

### Cited Prior Sources (`chaincomplexity` and `semiautomataqueries`)
1. **Steve Hanneke, Idan Mehalel, and Shay Moran (2026; `arXiv:2604.12013v2`, April 18, 2026).** *Sample Complexity of Autoregressive Reasoning: Chain-of-Thought vs. End-to-End.* (Building on Nirmit Joshi, Gal Vardi, Adam Block, Surbhi Goel, Zhiyuan Li, Theodor Misiakiewicz, and Nathan Srebro, *A Theory of Learning with Autoregressive Chain of Thought*, COLT 2025.)
   - **Theorem 2.1 (p. 5):** For binary autoregressive next-token generators of finite VC dimension, full Chain-of-Thought traces (revealing all $T$ intermediate states per prompt) yield prompt sample complexity independent of $T$, while end-to-end supervision exhibits arbitrary growth rates between $O(1)$ and $\Theta(T)$ depending on the base class.
   - **Exact structural difference from FRL-140:** In autoregressive next-token generation, the transition at step $t$ depends on the *entire* growing prefix of length $t$, corresponding to an exponentially large state space ($\log |S| = \Omega(T)$). In FRL-140, the state space $S$ is fixed and finite, so $\log(2|S|)$ enters the polynomial budget and effective-alphabet restriction controls the $T$-step growth function directly by $(n T |S|^3)^d$ even with *end-to-end* labels only.
2. **George Giapitzakis, Kimon Fountoulakis, Eshaan Nichani, and Jason D. Lee (COLT 2026 · PMLR 336, pp. 2639–2678; `arXiv:2510.04115`).** *On the Statistical Query Complexity of Learning Semiautomata: a Random Walk Approach.*
   - **Theorem 16 (p. 12):** Establishes Statistical Query (SQ) hardness for terminal-state prediction of polynomial-length semiautomata under uniform inputs via spectral gaps of random walks on $S_N \times S_N$.
   - **Exact structural difference from FRL-140:** SQ hardness restricts the learner to approximate expectations over the input distribution (a computational/query-model barrier analogous to parity learning). Under FRL-140's unrestricted-computation setting with exact terminal-state labels, proper end-to-end ERM succeeds information-theoretically in $O(\frac{d \log(2 d |S| T / \varepsilon) + \log(2/\delta)}{\varepsilon})$ samples and labels.

---

## 2. Related 2025–2026 and Foundational Literature Audited

### Recent 2026 Autoregressive & CoT Learning-Theory Papers
1. **Ilan Doron-Arad, Idan Mehalel, and Elchanan Mossel (`arXiv:2605.06819`, May 2026; NeurIPS 2026).** *A Theory of Online Learning with Autoregressive Chain-of-Thought Reasoning.*
   - Extends Joshi et al. (2025) and Hanneke–Mehalel–Moran (2026) to the online mistake-bound setting for autoregressive CoT vs. end-to-end supervision; does not address finite-state semiautomata with finite one-step Natarajan dimension and infinite Littlestone dimension.
2. **Ilan Doron-Arad, Idan Mehalel, and Elchanan Mossel (`arXiv:2608.07224`, August 2026).** *Stochastic Autoregressive Learning.*
   - Studies binary stochastic next-token generation under KL divergence across base, CoT, and end-to-end supervision; incomparable to deterministic finite-state semiautomata PAC learning under Natarajan dimension.
3. **Ilan Doron-Arad, Idan Mehalel, and Elchanan Mossel (`arXiv:2610.36970`, October 2026).** *On the VC Dimension of Autoregressive Linear Threshold Functions.*
   - Proves that iterating a fixed $d$-bit-window deterministic linear threshold function for $T \ge d^2$ steps has VC dimension tightly $\Theta(d^2)$ (and exponential in $d$ for logistic stochastic rollouts).
   - **Mismatch with FRL-140:** Specialized to fixed-window binary linear threshold functions over $\{0, 1\}^d$ (finite binary alphabet, fixed parametric class) rather than arbitrary finite-state transition-rule classes over arbitrary measurable (possibly infinite) alphabets bounded solely by one-step Natarajan dimension $d$.
4. **Zhi-Yuan Li (`arXiv:2607.07423`, July 2026).** *The Optimal Sample Complexity of Learning Autoregressive Chain-of-Thought.*
   - Introduces the *parity dimension* (a rollout-stable refinement of the Daniely–Shalev-Shwartz dimension) to prove $T$-independent sample complexity for exact-trace full-CoT supervision.
   - **Mismatch with FRL-140:** Requires observing the complete intermediate CoT trace on every sample (linear-in-$T$ state labels per prompt), rather than $O(\log T)$ total state labels via end-to-end terminal-state supervision.

### Automata, Symbolic Automata, and Recurrent Network Capacity Literature
1. **Yoshiyasu Ishigami and Sei'ichi Tani (ALT 1993; *Discrete Applied Mathematics* 74(2):123–134, 1997).** *VC-dimensions of finite automata and commutative finite automata with $k$ letters and $n$ states.*
   - Proves $\operatorname{VCdim}(\mathrm{DFA}(n, k)) = \Theta(k n \log n)$ for $n$-state DFAs over a finite $k$-letter alphabet. Because this scales linearly in $|\Sigma| = k$, it cannot yield alphabet-independent bounds for arbitrary or infinite $\Sigma$.
2. **Bjørn Kjos-Hanssen, Clyde James Felix, Sun Young Kim, Ethan Lamb, and Davin Takahashi (`arXiv:2001.02309`; *Annals of Mathematics and Artificial Intelligence*, 2022).** *VC-dimensions of nondeterministic finite automata for words of equal length.*
   - Studies fixed-alphabet finite-state NFAs restricted to equal-length words; depends on fixed finite alphabet size and state count rather than a supplied one-step class $\Pi$ of finite Natarajan dimension over arbitrary $\Sigma$.
3. **Pascal Koiran and Eduardo D. Sontag (EuroCOLT 1997 / *Discrete Applied Mathematics* 1998).** *Vapnik–Chervonenkis dimension of recurrent neural networks.*
   - Bounds VC dimension of $w$-weight RNNs unrolled for $k$ steps ($\Omega(w \log(k/w))$ for threshold activations, $\Theta(w k)$ to $O(w^4 k^2)$ for polynomial/sigmoid activations). Applies to continuous real-valued parametric recurrent nets rather than abstract finite-state classes with finite one-step Natarajan dimension.
4. **Symbolic automata learning:** Oded Maler and Irini-Eleftheria Mens (2014), Loris D'Antoni and Margus Veanes, Samuel Drews and Loris D'Antoni (TACAS 2017), and George Argyros and Loris D'Antoni (CAV 2018, *The Learnability of Symbolic Automata*).
   - Extends Angluin's $L^*$ (1987) and Rivest–Schapire (1993) to infinite alphabets via active membership + equivalence queries (MAT*) parameterized by an algebra/predicate learner. Does not derive passive/end-to-end distribution-free PAC sample complexity governed solely by one-step Natarajan dimension $d$ and $\log(2T)$.
5. **Classical DFA learning & Transformer shortcuts:** Dana Angluin (1987, $L^*$), Ronald L. Rivest and Robert E. Schapire (1993, homing sequences), Michael Kearns and Leslie G. Valiant (1994, cryptographic hardness of passive DFA PAC learning), Bingbin Liu, Jordan T. Ash, Surbhi Goel, Akshay Krishnamurthy, and Cyril Zhang (ICLR 2023, *Transformers Learn Shortcuts to Automata*), and Eran Malach (ICML 2024, *Auto-Regressive Next-Token Predictors are Universal Learners*). None addresses the Section 6.2.1 Natarajan-dimension sample/label complexity question.

### Multiclass Capacity and Measure-Theoretic Foundations
- **B. K. Natarajan (1989)** (*On Learning Sets and Functions*, *Machine Learning* 4:67–97), **David Haussler and Philip M. Long (1995)** (*A Generalization of Sauer's Lemma*), and **Shai Ben-David, Nicolò Cesa-Bianchi, David Haussler, and Philip M. Long (1995)** (*JCSS* 50(1):74–86) establish Natarajan dimension and multiclass growth bounds.
- **Amit Daniely and Shai Shalev-Shwartz (COLT 2014)** and **Nataly Brukhim, Daniel Carmon, Irit Dinur, Shay Moran, and Amir Yehudayoff (FOCS 2022)** characterize general multiclass PAC learnability via the DS dimension and show Natarajan dimension fails for *unbounded* label sets; in FRL-140, $S$ is fixed and finite and $\log(2|S|)$ explicitly appears in the allowed bound, so Natarajan's lemma suffices with optimal $\log(2|S|)$ scaling.
- **David Pollard (1984, Appendix C)**, **Anselm Blumer, Andrzej Ehrenfeucht, David Haussler, and Manfred K. Warmuth (JACM 1989, Appendix A1)**, **Donald L. Cohn (2013, *Measure Theory*, 2nd ed., Proposition 8.4.4)**, and **Shai Ben-David, Pavel Hrubeš, Shay Moran, Amir Shpilka, and Amir Yehudayoff (*Nature Machine Intelligence* 2019)** establish the Suslin measurable-projection framework and set-theoretic measurability boundaries (Sierpiński / Continuum Hypothesis) documented in Lemma 6 and Section 5 of the manuscript.

---

## 3. Archive and Formal-Proof Registry Check

- Checked `FrontierRL-public/solutions/`: no existing `FRL-140` directory (zero overlap).
- Web searches for `FRL-140`, `LongComputation140`, and Lean 4 formalizations of Natarajan's lemma or the measurable projection theorem located no prior published resolution or formal proof of FRL-140.

---

## 4. Exact Web Search Query Log (43 Executed Queries, 42 Returning Summaries, 2026-12-24)

| # | Exact Query String | Key Findings / Disposition |
| --- | --- | --- |
| 1 | `"2606.27721" OR "Learning to Reason with Curriculum II" Rajaraman` | Confirmed primary source `arXiv:2606.27721v1` (June 26, 2026); `AutoLearn` gets $2^{O(\sqrt{\log T})}$; no `v2` or resolution. |
| 2 | `"Learning to Reason with Curriculum" Rajaraman Huang Dudik Schapire Foster Krishnamurthy` | Confirmed Part I (COLT 2026, `arXiv:2603.18325`) and Part II (June 2026, `arXiv:2606.27721`); no Part III or follow-up. |
| 3 | `"AutoLearn" "Learning to Reason with Curriculum" Rajaraman` | Confirmed `AutoLearn` multiscale boosting + recursive decomposition in Part II; no polylog resolution. |
| 4 | `"2604.12013" OR "Sample Complexity of Autoregressive Reasoning" Hanneke Mehalel Moran` | Confirmed `chaincomplexity` (`arXiv:2604.12013`); CoT $T$-independent vs. E2E arbitrary rates on unbounded prefix states. |
| 5 | `"On the Statistical Query Complexity of Learning Semiautomata" Giapitzakis Fountoulakis Nichani Lee` | Confirmed `semiautomataqueries` (COLT 2026, PMLR 336); SQ lower bound via $S_N \times S_N$ random walks. |
| 6 | `"Natarajan dimension" "iterated" OR "rollout" OR "automata" OR "transition rules" "polylogarithmic"` | No prior paper proving polylogarithmic-$T$ rollout bounds from one-step Natarajan dimension. |
| 7 | `"Natarajan dimension" "semiautomata" OR "Mealy" OR "state machine" OR "symbolic automata" sample complexity` | Generic multiclass and symbolic-automata active learning links only; no matching PAC bound. |
| 8 | `"VC dimension" "iterated" automaton OR semiautomaton "log T" OR "poly(log T)"` | General RNN/automata cascade links only; no effective-alphabet rollout theorem. |
| 9 | `"2606.27721v2" OR "2606.27721" citing OR "follows up" OR "resolves"` | Confirmed no `2606.27721v2` or citing resolution indexed. |
| 10 | `"Learning to Reason with Curriculum II" "6.2.1" OR "Problem 2.6" OR "Natarajan"` | Confirmed Section 6.2.1 (*Optimality of $T$ Dependency in Theorem 3.4*) and Problem 2.6 (iSFT) remain open in Part II. |
| 11 | `"Nived Rajaraman" OR "Audrey Huang" OR "Dylan Foster" "semiautomata" 2026` | Returned only Curriculum I (COLT 2026) and Curriculum II (`arXiv:2606.27721`). |
| 12 | `"Joshi" "COLT 2025" "Autoregressive" "Chain of Thought" sample complexity` | Confirmed Joshi et al. (COLT 2025) framework underlying Hanneke–Mehalel–Moran (2026). |
| 13 | `"Ishigami" "Tani" "VC-dimensions of finite automata" OR "VC dimension" DFA alphabet` | Confirmed Ishigami–Tani (1997) $\Theta(k n \log n)$ DFA VC dimension (linear in alphabet size $k$). |
| 14 | `"Koiran" "Sontag" "Vapnik-Chervonenkis dimension of recurrent neural networks"` | Confirmed Koiran–Sontag (1997/1998) parametric RNN VC bounds ($\Omega(w \log(k/w))$ threshold, $\Omega(w k)$ sigmoid/poly). |
| 15 | `"VC dimension" "iterated" composition "function class" "log T" OR "T-fold"` | General neural/RNN composition references; no effective-alphabet finite-state restriction theorem. |
| 16 | `"effective alphabet" "automata" OR "semiautomata" "VC dimension" OR "Natarajan"` | Stringology/NFA-length references only; no prior effective-alphabet Natarajan rollout proof. |
| 17 | `"Learning to Reason with Curriculum II" "Compositional Generalization" citations OR citing OR followup 2026` | Returned primary preprint + thematic curriculum/RLVR papers (NeurIPS/ICML 2026); none resolving Section 6.2.1. |
| 18 | `"Optimality of T Dependency" "Learning to Reason with Curriculum" OR "AutoLearn"` | Confirmed Section 6.2.1 explicitly leaves $\operatorname{polylog}(T)$ under i.i.d. one-step learnability as an open problem. |
| 19 | `"Sample Complexity of Autoregressive Reasoning" Hanneke Mehalel Moran citations OR followup 2026` | Located four 2026 follow-ups (`2605.06819`, `2608.07224`, `2610.36970`, Zhi-Yuan Li `2607.07423`), all audited individually below. |
| 20 | `"semiautomata" "PAC learning" OR "sample complexity" "polylogarithmic" OR "log T" 2025 OR 2026` | Returned Giapitzakis et al. (COLT 2026) and general state-tracking works; no matching resolution. |
| 21 | `"symbolic automata" "PAC learning" OR "sample complexity" Argyros D'Antoni OR Maler Mens` | Confirmed active MAT* / $L^*$ symbolic-automata paradigm with theory learners; distinct from FRL-140. |
| 22 | `"VC-dimensions of nondeterministic finite automata for words of equal length" OR "VC dimension" "finite automata" "length"` | Confirmed Kjos-Hanssen et al. (2020/2022) fixed-alphabet NFA VC dimensions; distinct from FRL-140. |
| 23 | `"Natarajan dimension" "composition" OR "composed" function class growth function` | Multiclass neural/tree Natarajan bounds (e.g., Jin et al. 2023); no iterated finite-state effective-alphabet bound. |
| 24 | `"Natarajan" "1989" "On learning sets and functions" lemma multiclass growth function` | Confirmed Natarajan (1989) foundational definition and growth bound. |
| 25 | `"2610.36970" OR "On the VC dimension of autoregressive linear threshold functions" Doron-Arad Mehalel Mossel` | Audited `arXiv:2610.36970` (Oct 2026): $\Theta(d^2)$ VC bound for deterministic $d$-bit-window LTFs; does not solve FRL-140. |
| 26 | `"2605.06819" OR "A Theory of Online Learning with Autoregressive Chain-of-Thought" Doron-Arad Mehalel Mossel` | Audited `arXiv:2605.06819` (NeurIPS 2026): online mistake-bound CoT model; distinct from FRL-140. |
| 27 | `"2608.07224" OR "Stochastic autoregressive learning" Doron-Arad Mehalel Mossel` | Audited `arXiv:2608.07224` (Aug 2026): binary stochastic KL autoregressive learning; distinct from FRL-140. |
| 28 | `"The Optimal Sample Complexity of Learning Autoregressive Chain-of-Thought" "parity dimension" OR "Zhi-Yuan Li"` | Audited `arXiv:2607.07423` (Jul 2026): full-trace CoT learning via parity dimension; requires all intermediate tokens. |
| 29 | `"Giapitzakis" "Semiautomata" 2026 citations OR followup OR "OpenReview"` | Confirmed COLT 2026 PMLR 336 (pp. 2639–2678) / `arXiv:2510.04115`; no PAC upper-bound follow-up solving FRL-140. |
| 30 | `"polylogarithmic" "terminal state" OR "final state" "automata" OR "semiautomata" "Natarajan" OR "VC dimension" 2026` | No paper resolving FRL-140 located. |
| 31 | `"Learning to Reason with Curriculum" "polylogarithmic" OR "polylog(T)" OR "Natarajan" 2026` | Returned only Curriculum I & II by Rajaraman et al.; Section 6.2.1 open problem confirmed unresolved. |
| 32 | `"Brukhim" "Carmon" "Dinur" "Moran" "Yehudayoff" "Characterization of Multiclass Learnability" DS dimension Natarajan` | Confirmed FOCS 2022 DS-dimension characterization and separation for unbounded label spaces. |
| 33 | `"Ben-David" "Hrubes" "Moran" "Shpilka" "Yehudayoff" "Learnability can be undecidable" continuum hypothesis` | Confirmed *Nature Machine Intelligence* (2019) CH / measurability boundary context. |
| 34 | `"FRL-140" OR "LongComputation140" OR ("Lean 4" "Natarajan" "lemma") OR ("Lean 4" "measurable projection")` | Confirmed zero prior `FRL-140` / `LongComputation140` publication or Lean 4 proof of FRL-140. |
| 35 | `("Nived Rajaraman" OR "Akshay Krishnamurthy" OR "Dylan Foster") ("2607." OR "2608." OR "2609." OR "2610." OR "2611." OR "2612.") "curriculum" OR "semiautomata" OR "compositional"` | Tool returned empty-summary error; cleanly re-executed via simplified author queries #41–#42 below. |
| 36 | `"Littlestone dimension" "semiautomata" OR "iterated" OR "curriculum" OR "AutoLearn" 2026` | Returned only Curriculum II (Rajaraman et al., June 2026); no subsequent resolution. |
| 37 | `"Blumer" "Ehrenfeucht" "Haussler" "Warmuth" "1989" "well-behaved" OR "permissible" "Pollard" "1984" Suslin` | Confirmed Blumer et al. (JACM 1989) & Pollard (1984) permissible / image-admissible Suslin measurability conditions. |
| 38 | `"Cohn" "Measure Theory" "8.4.4" "measurable projection" Suslin OR Polish` | Confirmed Cohn (2013) Proposition 8.4.4 universal measurability of Polish projections. |
| 39 | `"Haussler" "Long" "1995" "A Generalization of Sauer's Lemma" OR "Ben-David" "Cesa-Bianchi" "1995" Natarajan` | Confirmed Haussler–Long (1995) & Ben-David–Cesa-Bianchi–Haussler–Long (JCSS 1995) multiclass bounds. |
| 40 | `"Transformers Learn Shortcuts to Automata" Liu Ash Goel Krishnamurthy Zhang OR "Auto-Regressive Next-Token Predictors" Malach` | Confirmed Liu et al. (ICLR 2023) & Malach (ICML 2024); neither resolves FRL-140. |
| 41 | `"Nived Rajaraman" "2026" arxiv curriculum OR compositional OR semiautomata OR reasoning` | Confirmed only Curriculum I (`arXiv:2603.18325`) and Curriculum II (`arXiv:2606.27721`) through Dec 2026. |
| 42 | `"Audrey Huang" "Akshay Krishnamurthy" "Dylan Foster" 2026 arxiv curriculum OR semiautomata` | Confirmed no post-June 2026 curriculum/semiautomata follow-up by these authors. |
| 43 | `"Angluin" "1987" "Learning regular sets" OR "Rivest" "Schapire" "1993" "Inference of finite automata" OR "Kearns" "Valiant" 1994 DFA` | Confirmed classical active ($L^*$, homing sequences) vs. cryptographic passive DFA learning foundations. |
