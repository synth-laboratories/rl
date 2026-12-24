# Formal-to-Informal Correspondence Audit · FRL-564

This review audits `Solution.lean` (`7,350` lines, `394,804` bytes, SHA-256 `c71fc48c1ac5730bedbbfb0fe508c9060c0654a27e541172b6aef87b82a9ac7f`) line-by-line against the frozen specification in `questions/FRL-564/v1/question.json` (SHA-256 `e8657b81ca553982baf2611c9c159568a02d51e6ebf6fb7bf70d57c8e8990094`).

## Independent Replay and Hygiene Verdict

**PASS (exact replay match, zero diff; size exception noted for public promotion).**

- **Replay command:** Read-only in-memory call to `publication.certificates.compile_file` invoking pinned Lean 4.24.0 (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`) with flags `--trust=0 -M3600 -j2 -DwarningAsError=true`.
- **Exit status:** `exit_code = 0`, empty `stderr`, zero warnings.
- **Receipt parity:** Exact diff `{}` against saved `verification.json` on all fields (`source_sha256`, `binary_sha256_on_review_host`, `mathlib_manifest_sha256`, `package_revisions`, `checks`, `axioms`, `stdout`, `stderr`, `exit_code`).
- **Target ordering:** All 6 certified targets in `targets.json` match the 6 `example` / `#print axioms` declarations at lines 7339–7350 of `Solution.lean` in exact order.
- **Axioms:** Strictly `["propext", "Classical.choice", "Quot.sound"]` across all 6 certified targets.
- **Hygiene & boundary content scan:**
  - `set_option autoImplicit false` (line 22); only standard Mathlib imports (lines 1–20).
  - Token scan on proof body (pre-suffix, line comments stripped): zero occurrences of `sorry`, `admit`, `unsafe`, `axiom`, `axioms`, `partial`, `extern`, `run_cmd`, `macro`, `elab`, `native_decide`, `implemented_by`, `csimp`, `#`, or block comments (`/-` / `-/`).
  - Boundary content scan against `quality.boundary.BANNED`: zero banned matches across `Solution.lean` and all 7 editorial/review files.
- **Asset size cap note (`> 256,000` B):** At `394,804` bytes (`7,350` lines), `Solution.lean` exceeds the default `256,000`-byte (`250 KiB`) asset limit in `quality/boundary.py`. Promoting `Solution.lean` to public publication will require an explicit pinned byte size (`394804`) and SHA-256 digest (`c71fc48c1ac5730bedbbfb0fe508c9060c0654a27e541172b6aef87b82a9ac7f`) entry in `quality/boundary.py`, following the established precedent for full-measure-theory certificates (`FRL-084`, `FRL-086`, `FRL-202`, `FRL-318`, and `FRL-321`).

---

## Line-by-Line Correspondence Against `question.json`

| Frozen clause (`question.json`) | Formal counterpart in `Solution.lean` | Audit verdict |
| --- | --- | --- |
| Candidates are i.i.d. draws with real score $R \sim D$ (arbitrary real score law), hidden bit $V$, and nondecreasing $h(r) = \Pr(V = 1 \mid R = r)$ with positive mean | `Env` (lines 37–43): arbitrary Borel probability measure `D : Measure ℝ` (`IsProbabilityMeasure D`), `h : ℝ → ℝ` with `Monotone h`, `∀ r, h r ∈ Set.Icc 0 1`, and `0 < ∫ r, h r ∂D`. `candLaw E` (lines 65–67) builds the exact joint law with marginal `D` (`candLaw_map_fst`, line 101) and conditional pass probability `h(r)` (`lintegral_candLaw`, line 72); `streamLaw E := Measure.infinitePi (fun _ => candLaw E)` (line 184) forms the exact infinite i.i.d. candidate stream. | **Exact match.** Covers atomic, continuous, and mixed distributions on $\mathbb{R}$, including boundary cases such as $h \equiv 1$ a.s. and atoms at $\tau^\star$. |
| Search starts with empty pool; unbounded pool retention; generating costs $g$ and reveals only the score; checking costs $v$, reveals the exact bit of a retained candidate once, and removes it from the pool | `initState` (line 283) sets `genCount = 0`, `verCount = 0`, `pool = ∅`. `stepState` (lines 292–335): `Action.gen` increments `genCount`, inserts `st.genCount` into `pool : Finset ℕ` (uncapped), and makes `(ξ n).1` visible via `obsScores` (line 280); `Action.ver i` checks `i ∈ st.pool`, increments `verCount`, removes `i` via `st.pool.erase i`, reveals `(ξ i).2` in `obsBits`, and sets `succeeded := (ξ i).2`. Attempting `ver i` for `i ∉ st.pool` transitions to `halted = true`, `succeeded = false` (cost `⊤`), preventing re-checks or ungenerated checks. `StateInv` (lines 346–408) enforces `genCount ≤ t`, `i ∈ pool → i < genCount`, and `pool.card + verCount = genCount`. | **Exact match.** Candidate indices are 0-indexed (`0, 1, ...`). Omitting an explicit `DISCARD(i)` action is without loss of generality because pool retention is uncapped and unused retained candidates impose zero cost or restriction. |
| Policy may use candidate indices, observed scores, past decisions, revealed bits, and its own randomness | `Policy` (lines 242–249): arbitrary probability space `(Ω, mΩ, μ)` (`Ω : Type`, `IsProbabilityMeasure μ`) with measurable decision rule `choose t ω acts obsScores obsBits : Action`. At step `t`, `acts : Fin t → Action` encodes all past decisions (hence all generated indices `0, ..., genCount - 1` and current `pool` via `replayAll`, line 1722), `obsScores : Fin t → ℝ` gives exact real scores `(ξ j).1` for all `j < genCount ≤ t`, and `obsBits : Fin t → Bool` records all revealed verifier bits. Causal prefix invariance (`runState_eq_of_genCount_le`, line 474) and unverified-bit invariance (`runState_eq_of_unverified`, line 553) are formally proved. | **Exact match.** Note: `Ω : Type` fixes policy randomness to universe `Type 0` (covering all standard Borel/Polish spaces, discrete/continuous random seeds, etc., while keeping `⨅ π : Policy` well-typed in `Type 1`). |
| Returns the first verified positive; $J$ is total spending including the last check, infinite if the search never succeeds | `stepState` freezes `genCount` and `verCount` permanently once `st.succeeded = true` (lines 293–300, `runState_counts_stable_of_succeeded`, line 458). `cumCost` (line 660) equals `g * genCount + v * verCount` (including the final passing check). `totalCost` (lines 695–699) equals `⨆ t, ENNReal.ofReal (cumCost ... t)` on `succeededEver` (proved equal to `ENNReal.ofReal (cumCost ... T)` at the stopping step `T` in `totalCost_eq_of_succeededAt`, line 720) and `⊤` otherwise. | **Exact match.** |
| Expectation includes both sampling and policy randomness; $J^\star$ is smallest expected cost with the same access when $D, h$ are known | `jointLaw π E := π.μ.prod (streamLaw E)` (line 735); `expectedCost g v E π := ∫⁻ p, totalCost g v π p.1 p.2 ∂(jointLaw π E)` (line 743); `JStarInf g v E := ⨅ π : Policy, expectedCost g v E π` (line 747). `JStarInf_eq` (line 2281) proves `JStarInf g v E = ENNReal.ofReal (v / tauStar g v hg hv E)` with `tauStar ∈ (0, 1)`, so `0 < JStarInf g v E < ⊤` strictly on every feasible environment. | **Exact match.** Strict positivity and finiteness of `JStarInf` guarantee zero `0 / 0` or `⊤ / ⊤` artifacts in `ℝ≥0∞` division. |
| Target $C^\star = \inf_A \sup_{g, v > 0} \sup_{D, h} \frac{\mathbb{E}_{D, h, A}[J(A(g, v))]}{J^\star(D, h; g, v)}$ where $A$ receives $(g, v)$ before starting | `competitiveRatio g v π := ⨆ E : Env, expectedCost g v E π / JStarInf g v E` (line 751); `optimalPriceRatio g v := ⨅ π : Policy, competitiveRatio g v π` (line 754); `universalRatio := ⨅ A : ((g v : ℝ) → 0 < g → 0 < v → Policy), ⨆ (g : {x : ℝ // 0 < x}), ⨆ (v : {x : ℝ // 0 < x}), competitiveRatio g.1 v.1 (A g.1 v.1 g.2 v.2)` (lines 757–760). | **Exact verbatim match.** Both `optimalPriceRatio_eq` (`1 + v / (g + v)`, line 7217) and `universalRatio_eq_two` (`2`, line 7258) are formally proved. |

---

## Certified Targets (`targets.json`, exact order)

| # | Declaration (`FrontierRL.VerifySearch564.Certificate`) | Mathematical content verified |
| --- | --- | --- |
| 1 | `checkedInformedBenchmark` (`informedBenchmark`, lines 7267–7276) | For all $g, v > 0$ and `E : Env`, `tauStar ∈ (0, 1)`, `v * ∫ r, max (E.h r - tauStar) 0 ∂E.D = g * tauStar`, and `JStarInf g v E = ENNReal.ofReal (v / tauStar)`. |
| 2 | `checkedSharpUpperBound` (`sharpUpperBound`, lines 7278–7294) | For all $g, v > 0$ and `E : Env`: `randBoM` achieves `≤ (1 + v / (g + v)) * JStarInf`; deterministic `detBoN ⌈v / g⌉₊` achieves strictly `< 2 * JStarInf`; `optimalPriceRatio g v ≤ ENNReal.ofReal (1 + v / (g + v))`; and `universalRatio ≤ 2`. |
| 3 | `checkedReciprocalAbelLaplace` (`reciprocalAbelLaplace`, lines 7296–7307) | Standalone Lemma 5: any monotone `s : ℕ → ℝ` with `∀ k, c ≤ s k` ($c > 0$) satisfying `p^2 * ∑' k, (1 - p)^k * s k ≤ A_bd` for all $p \in (0, 1)$ and `lam * ∑' k, exp (-lam * s k) ≤ B_bd * (1 + (1 + c) * lam)` for all $\lambda > 0$ obeys `1 ≤ A_bd * B_bd`. |
| 4 | `checkedSharpLowerBound` (`sharpLowerBound`, lines 7309–7319) | For all $g, v > 0$ and every `π : Policy`, `ENNReal.ofReal (1 + v / (g + v)) ≤ competitiveRatio g v π`, `ENNReal.ofReal (1 + v / (g + v)) ≤ optimalPriceRatio g v`, and `(2 : ℝ≥0∞) ≤ universalRatio`. |
| 5 | `checkedExactPriceOptimalRatio` (`exactPriceOptimalRatio`, lines 7321–7326) | For all $g, v > 0$, `optimalPriceRatio g v = ENNReal.ofReal (1 + v / (g + v))`. |
| 6 | `checkedExactUniversalRatio` (`exactUniversalRatio`, lines 7328–7332) | `universalRatio = 2` (exact frozen target of FRL-564 v1). |

---

## Remaining Bridge and Honest Scope Notes

- **Formal bridge for the frozen question:** **None.** Every quantifier, measurability condition, candidate stream measure, randomized pool-policy execution rule, informed benchmark characterization, matching upper-bound construction, analytic kernel convolution, null-environment coupling, and asymptotic lower bound in FRL-564 v1 is machine-checked inside `Solution.lean` with standard axioms only.
- **Minor technical notes:**
  1. `Policy.Ω : Type` restricts policy randomness spaces to universe `Type 0`, which encompasses every standard Borel / Polish probability space (e.g., `Unit`, `ℕ → Bool`, `[0, 1]`, `ℝ`, `ℕ → ℝ`) while avoiding universe-level inflation in `⨅ π : Policy`.
  2. Two supplementary prose remarks in `manuscript.md` (Section 5)—deterministic $\mathrm{BoN}(\lfloor v/g \rfloor + 1) < 2 J^\star$ alongside the certified $\mathrm{BoN}(\lceil v/g \rceil) < 2 J^\star$, and smooth atomless lower-bound witnesses ($\mathrm{Unif}[0, 1]$ / $\mathrm{Unif}[2, 3]$ with $C^\infty$ $h_C$) alongside the certified Borel witnesses `envB` and `envC`—lie outside the Lean certificate and are not required to establish FRL-564.
  3. At `394,804` bytes, `Solution.lean` exceeds the default `256,000`-byte asset cap in `quality/boundary.py` and will require an explicit pinned size/digest entry upon public promotion.
  4. Independent human peer review and priority confirmation remain pending.
