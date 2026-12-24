# Formal Correspondence Audit and Scope Review: FRL-468 v1

**Review date:** 2026-12-22
**Target specification:** `FrontierRL-public/questions/FRL-468/v1/question.json` (SHA-256 `50b1ab62622311f20f425db89485f249048f947ce53b45493f706efe7af1e0d0`)
**Formal source:** `Solution.lean` (`1,599` lines, `74,662` bytes, SHA-256 `e19d6c8b3fb9396c3156721ce67c1cbace4552ad2a300f7dfaa72508a350acd9`)
**Verdict:** **PASS — Full measure-theoretic correspondence verified; independent Lean replay matches `verification.json` across every field with zero errors, zero warnings, and standard axioms only.**

---

## 1. Independent Replay and Integrity Audit

An independent read-only replay of `Solution.lean` was executed on 2026-12-22 via `publication.certificates.compile_file` (without modifying `Solution.lean`, `targets.json`, or `verification.json`):

- **Byte-for-byte hash match:** `shasum -a 256 Solution.lean` equals `e19d6c8b3fb9396c3156721ce67c1cbace4552ad2a300f7dfaa72508a350acd9`, matching `verification.json`'s `source_sha256` exactly.
- **Compiler & environment:** Lean 4.24.0 (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`), Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` (manifest SHA-256 `d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8`), command `lean --trust=0 -M3600 -j2 -DwarningAsError=true Solution.lean`.
- **Replay result:** `exit_code = 0`, `stderr = ""`, exact field-by-field match with `verification.json`.
- **Imports & options (`Solution.lean` L1–L13):** Only standard Mathlib modules (`Pow.Real`, `Finset.Powerset`, `Nat.Choose.Basic`, `KullbackLeibler.Basic`, `MeasureTheory.Constructions.Pi`, `Integral.Bochner.Basic`, and standard tactics) with `set_option autoImplicit false`.
- **Forbidden-token scan:** `0` occurrences of `sorry`, `admit`, `unsafe`, `partial`, `native_decide`, `implemented_by`, `extern`, or `trust`. The single match of `axiom` occurs inside the comment on L1585 (`-- Public target comparisons and axiom reports.`).
- **Target & axiom manifest:** All 7 declarations in `targets.json` match the `#print axioms` and `example : <target> := <name>` checks at L1586–L1599 in exact source order. Every declaration depends exclusively on `[propext, Classical.choice, Quot.sound]`.

---

## 2. Line-by-Line Correspondence with `question.json`

| Frozen specification clause (`question.json`) | Lean 4 definition (`Solution.lean`) | Audit result |
|---|---|---|
| $K \ge 2$ arms with unknown laws $\nu_a$ on $[0, 1]$ | `BanditInstance (K : ℕ)` (L23–L26): `ν : Fin K → Measure ℝ`, `IsProbabilityMeasure (ν a)`, `ν a (Set.Icc 0 1)ᶜ = 0` | **Exact.** Borel probability measures on $\mathbb{R}$ assigning mass $0$ to $[0, 1]^c$. |
| Independent IID reward streams, integer horizon $T \ge K$ | `RewardTape K T := Fin K → Fin T → ℝ` (L30); `rewardLaw inst T := Measure.pi (fun a => Measure.pi (fun _ : Fin T => inst.ν a))` (L44–L49) | **Exact** (stack-of-rewards representation; see Section 4 below). |
| $\mu^* = \max_a \mathbb{E}\nu_a$, $\Delta_a = \mu^* - \mathbb{E}\nu_a$, $\exists a : \Delta_a > 0$ | `armMean` (L32–L33), `optMean` (L35–L36), `gap` (L38–L39), `HasPositiveGap` (L41–L42) | **Exact.** Uses Bochner integral `∫ x, x ∂(inst.ν a)` and `Finset.univ.sup'`. |
| Empirical law $Q$ and empirical mean $m$ from $n$ observations | `rewardAt` (L53–L54), `empiricalLaw` (L56–L57), `empiricalMean` (L59–L60) | **Exact.** `pullCounts_le_time` (L197–L202) guarantees `c a ≤ t < T` during every adaptive step `t < T`, so `rewardAt` never hits its `else 0` fallback on active observations. |
| $h = \max(0, \log(T / (K n))) / n$ | `hLevel T K n := max 0 (Real.log ((T : ℝ) / ((K : ℝ) * (n : ℝ)))) / (n : ℝ)` (L62–L63) | **Exact** (natural logarithm `Real.log`). |
| Switch threshold $n \le \lfloor (T / K)^{1/5} \rfloor$ | `switchThreshold T K := Nat.floor (((T : ℝ) / (K : ℝ)) ^ ((1 : ℝ) / 5))` (L65–L66) | **Exact.** Nonnegative real base ensures `Nat.floor` coincides with $\lfloor \cdot \rfloor$. |
| $K_{\inf}(Q, x) = \inf\{\mathrm{KL}(Q \| P) : P \text{ on } [0, 1],\, \mathbb{E}_P[Y] > x\}$, $\inf \emptyset = +\infty$ | `kInf Q x : ℝ≥0∞` (L68–L71) using Mathlib's `InformationTheory.klDiv Q P` and strict inequality `x < ∫ y, y ∂P` | **Exact.** In `CompleteLattice ℝ≥0∞`, `sInf ∅ = ⊤ = ∞` automatically; `klDiv` equals $\int \log(dQ/dP)\, dQ$ in nats when $Q \ll P$ and $\infty$ otherwise (verified at L346–L358). |
| KL-UCB index $\sup\{x \in [0, 1] : K_{\inf}(Q, x) \le h\}$ and MOSS index $m + \sqrt{h / 2}$ | `klUcbIndex` (L73–L74), `mossIndex` (L76–L77), `klUcbSwitchIndex` (L79–L84) | **Exact.** Non-emptiness of `{x ∈ [0,1] | kInf Q x ≤ ofReal h}` for every probability law $Q$ on $[0,1]$ with mean $m < 1$ is proved in `klUcbIndex_ge_mean` (L406–L415), so `sSup` never triggers Lean's default `sSup ∅ = 0`. |
| Pull every arm once in label order; thereafter maximize index, breaking ties by smallest label | `wins`, `exists_wins`, `select`, `select_wins`, `select_eq_iff` (L87–L126); `stepAction`, `pullCounts` (L128–L137) | **Exact.** `pullCounts_init` and `pullCounts_at_K` (L170–L190) verify rounds `0, ..., K - 1` pull arms `0, ..., K - 1` once each; `select_eq_iff` proves `select` is the unique maximizer breaking ties by smallest `Fin K` index. |
| $R_T(\nu) = \sum_a \Delta_a \mathbb{E}[N_a(T)]$ and $\sum_{a : \Delta_a > 0} (\log T) / \Delta_a$ | `expectedPulls` (L142–L144), `pseudoRegret` (L146–L147), `subUcbDenominator` (L149–L151) | **Exact.** |
| $\sup_{K \ge 2,\, T \ge K,\, \nu : \exists a : \Delta_a > 0} \frac{R_T(\nu)}{\sum_{a : \Delta_a > 0} (\log T) / \Delta_a} = \infty$ | `unboundedSubUcbRatio` (L1568–L1579): both `∀ M : ℝ, ∃ ...` (with explicit `0 < subUcbDenominator`) and `⨆ ..., ENNReal.ofReal (pseudoRegret / subUcbDenominator) = ∞` | **Exact.** Both quantifier order (allowing $K, T, \nu$ to vary jointly) and strict denominator positivity at the witness family are explicitly proved. |

---

## 3. Certified Terminal Declarations (`FrontierRL.KLUCBSwitch468.Certificate`)

All 7 declarations in `Solution.lean` (L1477–L1599) are non-vacuous and machine-checked:

| Declaration | Target proposition | Mathematical content checked |
|---|---|---|
| `checkedAdmissibleFamily` | `admissibleFamily` | For all $K \ge 4$: $K \le K^3$, `counterexampleInstance K hK` is an admissible `BanditInstance K` with `HasPositiveGap`, $\mu^* = 1/2$, and exact gaps $\Delta_0 = 0$, $\Delta_1 = 1/(4K)$, $\Delta_a = 1/2$ ($a \ge 2$). |
| `checkedSwitchCollapse` | `switchCollapse` | For all $K \ge 4$: $\lfloor (K^3 / K)^{1/5} \rfloor < K^2$, $h(K^3, K, K^2) = 0$, and `klUcbSwitchIndex (K^3) K x (K^2) = empiricalMean x (K^2)` for every stream `x`. |
| `checkedKInfDominance` | `kInfDominance` | General Lemma 1 for every Borel probability measure $Q$ on $[0, 1]$ with $\int y\, dQ < 1$: $K_{\inf}(Q, \int y\, dQ) = 0$ and $\int y\, dQ \le \mathrm{klUcbIndex}(Q, h)$ for all $h \in \mathbb{R}$. Corollary: every constant stream at $m \in [0, 1)$ of length $n \ge 1$ has index $\ge m$ in both branches. |
| `checkedTrapping` | `trapping` | For all $K \ge 4$ and every tape $\omega$ with arm `1` (1-indexed arm 2) constant at $m_2 = \frac{1}{2} - \frac{1}{4K}$ and arm `0` (1-indexed arm 1) satisfying $\frac{1}{K^2} \sum_{i < K^2} X_{0, i} < m_2$: $N_0(K^3, \omega) \le K^2$ and pointwise pseudo-regret $\ge K(K - 1)/4$. |
| `checkedCentralBinomAndTail` | `centralBinomAndTail` | Exact central-binomial bound $\binom{2m}{m} 2^{-2m} \le 1/\sqrt{2m + 1}$ for all $m \in \mathbb{N}$, and $\mathbb{P}_{\nu^{(K)}}(E) > 1/8$ under the exact product measure `rewardLaw` for every even $K \ge 4$. |
| `checkedRegretAndBenchmark` | `regretAndBenchmark` | For every even $K \ge 4$: $R_{K^3}(\nu^{(K)}) > 3K^2 / 128$, exact sub-UCB denominator $(6K - 4)(3\log K) \in (0, 18 K \log K)$, and ratio $> \sqrt{K} / 1536$. (The intermediate bound $K / (768 \log K) < \text{ratio}$ is proved inside `ratio_lower_bound` at L1393–L1405.) |
| `checkedUnboundedSubUcbRatio` | `unboundedSubUcbRatio` | For every $M \in \mathbb{R}$, there exists an admissible triple $(K, T, \nu)$ with $2 \le K \le T$, $\exists a : \Delta_a > 0$, positive denominator, and ratio $> M$; equivalently, the `ENNReal` supremum over all admissible $(K, T, \nu)$ equals $\infty$. |

---

## 4. Audit of Technical Subtleties and Remaining Bridge Outside Lean

1. **Exact discrete equality avoids measurability shortcuts without weakening the model:** `rewardLaw_counterexample` (L1021–L1079) proves via `Measure.pi_eq` that the genuine product probability measure `rewardLaw (counterexampleInstance K hK) T` equals the finite uniform average of Dirac measures `discreteLaw K T` over `Fin T → Bool`. Because `RewardTape K T = Fin K → Fin T → ℝ` carries `MeasurableSingletonClass`, `integral_dirac` and `integrable_dirac` evaluate the exact Bochner integral in `pseudoRegret` without any unverified measurability axiom or discretization approximation.
2. **Prose-to-formalization translation (the sole bridge outside Lean's kernel):**
   - *Indexing:* Lean labels arms `0, 1, ..., K - 1 : Fin K` and rounds `0, ..., T - 1` (with `pullCounts` at `t = 0` equal to zero and at `t = T` giving terminal counts), corresponding bijectively to 1-indexed arms `1, 2, ..., K` and rounds `1, ..., T` in prose.
   - *Stack-of-rewards equivalence:* `RewardTape K T` pre-draws independent IID stacks $(X_{a, i})_{i < T}$ for each arm $a$ so arm $a$'s $i$-th pull receives $X_{a, i}$. By standard stochastic-bandit theory (e.g., Lattimore & Szepesvári §4.6), for independent IID reward streams this induces the exact same law on action–reward histories $(A_1, Y_1, \dots, A_T, Y_T)$ as sampling $Y_t \sim \nu_{A_t}$ sequentially at round $t$.
   - *Logarithm base:* Lean fixes the natural logarithm `Real.log`, matching standard KL divergence in nats and the MOSS coefficient $\sqrt{h/2}$.
3. **Written-only discussion outside the Lean certificate:** The following supplementary analyses in `manuscript.md` and `exercise.md` are verified mathematically (and numerically in Python) but are not part of the Lean certificate, since they are not required to resolve FRL-468 v1:
   - The atomless continuous Uniform-law counterexample family on $(0, 1)$;
   - The fixed-$K = 2$ and boundary-$T = K$ discussions and logarithm-base-$b > 1$ scaling remark;
   - The exhaustive $K = 4, T = 64$ enumeration of boundary tie-breaking ($S_{16} = 7$) and Monte Carlo simulation table across $K \in \{4, 8, 16, 40, 100, 150\}$.

No logical, definitional, or verification defects were found in `Solution.lean`.
