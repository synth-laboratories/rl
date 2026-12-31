# Scope and model review of revision 1

Question SHA-256: ba226ccc66a6d3ca1d86a21bbf988bbceae977c986236cd07e4d0e6c60782b6c

Proof SHA-256: bce1f10ca6551ca8d3edef19365ed1389210efc3009b91d0ce9b02e4d5ad3adb

Written by an AI model. The Lean names are in `Solution.lean`; the theorem is `FRL148.frl148`.

| Clause of the question | Lean | Reading |
|---|---|---|
| finite discounted CMDP | `S A K : Type` with `Fintype` | finite types. No cost at all (`K` empty) is allowed. |
| at least two states and two actions | `[Nontrivial S] [Nontrivial A]` | exact |
| fix a start law | `ν`, `ν_dist` | any probability vector, zeros allowed |
| γ in (0,1) | `γ_pos`, `γ_lt_one` | exact |
| cost matrix Ψ | `Ψ : S → A → K → ℝ` | any real table; the same at source and target, as in the boundary |
| kernels | `IsKernel` | every row is a probability vector. The target `P` is a real transition law. |
| (1−γ)-normalized discounted occupancies under P | `stateLaw`, `occupancy`, `occupancies` | (1−γ) Σₜ γᵗ Pr(sₜ=s, aₜ=a) for stationary randomized policies, as in equation (4) of the paper. Not defined by the flow equations: that these give the same set is the theorem `mem_occupancies_iff`. |
| F(P,b): Ψᵀμ ≤ b | `feasible`, `Source.F` | exact |
| some source occupancy in F(P₀,b₀) is positive and satisfies all costs strictly | `slater` | one occupancy with both properties; positive in all state-action pairs |
| f continuous and strictly convex on a closed convex domain containing the simplex | `X_closed`, `X_convex`, `simplex_subset`, `f_continuous`, `f_strictConvex` | f is a total function, but only its values on `X` have assumptions |
| differentiable in its interior | `f_differentiable` | at each point of the topological interior of `X` (paper: int X) |
| gradient norm diverges on approach from the interior to the relative boundary of the source unconstrained occupancy polytope | `f_steep` | at each point μ of `intrinsicFrontier` of `occupancies ν P₀ γ`, ‖Df(x)‖ → ∞ for x → μ inside `interior X`. The norm of the derivative is an operator norm; in finite dimension all norms diverge together. |
| expert occupancy given exactly | `μE` | a table. That it is a source occupancy follows from the next clause. |
| C nonempty | `explained` | there is a real table r whose set of maximizers is exactly {μᴱ} |
| O(P,b;r) maximizes rᵀμ − f(μ) | `optimal`, `Source.O` | the set of maximizers. The conclusion says that both sets have exactly one element, so "O" is the function of the question. |
| C: real state-action tables with O(P₀,b₀;r) = μᴱ | `Source.C` | exact, unrestricted reward class |
| ∀ ε>0 ∃ r,r'∈C, P, b | order of quantifiers in `frl148` | exact; r, r', P and b can all depend on ε |
| max(‖P−P₀‖, ‖b−b₀‖) < ε | `max (Np (P - I.P₀)) (Nb (b - I.b₀)) < ε` | the question does not name the norms. `Np` and `Nb` are arbitrary seminorms, so each norm is covered. |
| for nonempty F(P,b), same feasible target | `(I.F P b).Nonempty` | part of the conclusion |
| O(P,b;r) ≠ O(P,b;r') | `μ ≠ μ'` with both sets `{μ}`, `{μ'}` | exact |
| "for every source instance" | `(I : Source S A K)` for all types | exact |

## Choices that could be questioned

1. **The target keeps b = b₀ by choice.** The boundary says that the claim "permits both the dynamics and thresholds to vary". It does not require both to vary. `frl148_uniform` also proves the claim for all b in a neighborhood of b₀, with one P and one pair of rewards, so a reader who wants b ≠ b₀ gets it too.
2. **Policies are stationary and randomized**, as in the paper. History-dependent policies give the same occupancy set; this is a standard fact and it is not in the Lean file.
3. **Unused assumptions.** The proof of `frl148` does not use `f_differentiable`, `f_steep`, `X_closed` or `X_convex` directly. They are in the structure to keep the statement faithful. They only make the theorem weaker, never stronger.
4. **Not vacuous.** `source_example` constructs an instance with two states, two actions, uniform transitions, one cost and negative entropy on the nonnegative orthant. All assumptions are proved, also the diverging gradient. The cost binds at the expert, and the expert is in the interior of the domain, so both `frl148` and `frl148_fixed_pair` apply to it.
5. **Types live in `Type`** (universe 0). Every finite CMDP has such a copy.

## Further theorem, beyond the question

`frl148_fixed_pair` has one more assumption: the expert is in the interior of the domain (`I.μE ∈ interior I.X`). Its order of quantifiers is stronger: there is r in C such that for every distance ρ > 0 there is r' in C within ρ of r, and this one pair is separated at a feasible target within every ε. That the expert is positive is a consequence of the diverging gradient (`expert_pos`), not an assumption.

The relation of the displayed statement to footnote 5 and Definition 4.11 of the paper is explained at the start of the proof text.

## Reuse from the neighbour FRL-149

Its model is a finite-horizon MDP with terminal states and general discount weights. Here the horizon is infinite with a normalized geometric discount and costs, so the definitions are new. Only the way to call Lean and the layout of the submission are taken over.

# Model review of FRL-148

A fresh model reviewer (Claude Opus) got only the question, `Challenge.lean` and `Solution.lean`. `Challenge.lean` holds the definitions and statements without proofs; it is not part of this package, because `Solution.lean` repeats them. It has the same provider as the author, so this is not an independent human review. Both records below are condensed by the author from the reviewer's reports; only the passage in quotation marks is the reviewer's exact text.

## Round 1: accept, two optional repairs

Judged only against the question text, not against the source paper.

**Replay.** `Solution.lean` exits 0 with warnings treated as errors and `--trust=0`. All four theorems use only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, added axiom, `native_decide`, `implemented_by`, macro, notation, `set_option`, attribute or hidden Unicode character. By script, the definitions block and all four statements are word for word those of `Challenge.lean`.

**Clauses.** Finite CMDP, normalized occupancy, F(P,b), Slater point, regularizer, differentiability and diverging gradient (natural reading), exact expert, C nonempty, O(P,b;r), order of quantifiers, target and O ≠ O′: all match. The norm clause is stronger: it holds for every pair of seminorms. The second theorem is stronger: one kernel and one reward pair work for all thresholds near b₀.

**Vacuity.**
- Series: the terms are summable for every valid kernel and policy, so no junk `tsum` value enters.
- Interior, `fderiv` and frontier: if X has empty interior, the differentiability and steepness fields hold trivially, which only admits more instances. The reviewer deleted both fields, and the closedness and convexity fields of X, and both main theorems still compiled.
- Types live in `Type`, which loses nothing for finite sets.
- `source_nonempty` is a genuine instance, but its constraint never binds. The reviewer built an instance with an active cost in Lean, and it compiled.

**Mathematics.** Active costs, deterministic P₀ and a start law without full support were tried as counterexamples; all are harmless. A grid computation with deterministic P₀, a point-mass start law, an active cost, η = 0.05 and T = ±200 left the source optimum unchanged and separated the target optima (mass on (s₀,a₀) 0.96 against 0.48).

**Strongest objection.** "The result relies on C being unbounded. The reward gap T grows without limit as ε→0, and b=b₀ is always used. It therefore says nothing about bounded or normalized reward classes, or about one fixed reward pair for all ε. It also does not show that threshold changes matter. A reader may find this less than the conjecture's spirit. However, the question defines C as all real reward tables, lets r and r′ depend on ε, and only permits b to vary, so this limits the result's significance and not its correctness."

**Optional repairs.** (1) Add a source example with a binding cost. (2) State in the prose that differentiability and steepness are unused, that b = b₀ suffices, and that the reward gap may diverge as ε→0.

**What was done.** (1) `source_nonempty` was replaced by `source_example`, where the cost binds at the expert. (2) The manuscript says all three points.

## Round 2, after the repair: accept, no repairs needed

SHA-256 of the reviewed files: Challenge.lean `db3391e2af141d3aef23b8da744e0fa947d430e89cee9c410f4c241a27c829a3`, Solution.lean `4a6cda88135b5c3b91e3056fd6eda30deb96f37c26ccc99e14e251d86d4e1ca5`.

- Replay: exit 0, warnings as errors, `--trust=0`. All four theorems use only the three standard axioms. No `sorry`, added axiom, `native_decide`, macro or option.
- The difference from the first version is only the example section, its statement and its axiom print line.
- Definitions and all four statements match word for word between the files.
- `source_example` says what its text claims. The constraint truly binds: under r = 0 the uniform occupancy is better but costs 1/2, above the threshold 1/4.

The file `lean/Solution.lean` in the submission folder is this reviewed file plus closing `example` lines that repeat each statement; its own hash is in `verification.json`.

## Second, separate model reviewer: valid, with gaps (all gaps then repaired)

This reviewer (also a Claude model) wrote its own list of requirements before it opened the claim, read the source paper, and used its own script. It reviewed the version of round 2. Condensed by the author:

- The displayed statement is true for every source instance and the proof is correct. The Lean statement matches the question clause by clause. No error in the mathematics, no overclaiming.
- Definition 4.11 with footnote 5 gives exactly the displayed statement; a fixed pair or a bounded class is not asked for.
- Own exact and numerical check on an instance with zeros in P₀, a point-mass start law and a binding cost: the claimed identities and the separation hold.
- Gaps: (1) the package did not pass the archive's flags because it imported all of Mathlib; (2) no replay on the archive's pinned versions; (3) it reads as "only huge rewards"; (4) the relation to the footnote and to what the paper covers was not in one place; (5) the summary should say that the thresholds stay at b₀ by choice.
- It proposed the fixed-pair result with a proof in words, not checked in Lean.

**What was done.** (1) Eight narrow imports. (2) Replay with Lean 4.24.0 and the pinned mathlib; the record in `verification.json` is the measured one. (3) The author checked the proposed proof, simplified the step that both optima stay near the expert, showed that the expert's positivity follows from the diverging gradient, and proved the result in Lean as `frl148_fixed_pair`. (4) and (5) are in the manuscript and the summary.

## Round 3 of the first reviewer: accept, one optional wording repair

SHA-256 of the reviewed files: Challenge.lean `90cec495a90678b236737fac7199bbc55e5a9713abac70f6dad99f16cb3ecf29`, Solution.lean `3e33aac71564b7f29f2ea78af695e258642f0f63a34cd8bf84c33355858cb28d`. Condensed by the author:

- Replay: exit 0, warnings as errors, `--trust=0`; five theorems, only the three standard axioms; no `sorry` or tricks. Definitions and statements match word for word. The definitions, `frl148`, `frl148_uniform` and `mem_occupancies_iff` with their proofs are byte for byte those of round 2.
- `frl148_fixed_pair`: r is chosen first; r' depends on the reward norm and the distance; both come before the kernel and threshold norms and ε. The comment in the file is correct.
- Not vacuous: `source_example` meets the assumption with a binding cost, and the theorem was applied to it in Lean.
- No counterexample found by hand.
- Strongest objection: r is one special reward, the gradient at the expert, and not any r in C. The version for every r is false (expert at a corner given by two active costs). The interior assumption also excludes domains such as the simplex itself. So the theorem supplements `frl148` and does not replace it.

**What was done.** The manuscript now says that the first reward is the gradient at the expert and why not every reward works. The Lean file was not changed for this. Later, the replay on Lean 4.24.0 needed two type annotations, `δ • (fun _ => 1 : K → ℝ)`, inside the proof of `frl148_fixed_pair`; no statement or definition changed.

## Final check by the second reviewer

The second reviewer read the final package with proof SHA-256 `bce1f10ca6551ca8d3edef19365ed1389210efc3009b91d0ce9b02e4d5ad3adb` on 31 December 2026. Its gaps in the mathematics, the replay and the text were closed. `frl148_fixed_pair` says what the text says, its one extra assumption is stated, and step 5 of the manuscript is correct. It read the log of the pinned replay (5 declarations) and did not repeat the replay. It had proposed the fixed-pair result, so it is not independent of that part.

## Audit by a model from another provider

On 31 December 2026 a fresh OpenAI GPT-6.3 Astra reader, which wrote no part of the work, read the question, the main parts of the Lean file and the manuscript.

- Verdict: `frl148` holds and matches the question. `frl148_fixed_pair` holds with its stated extra assumption. No blocking flaw was found.
- It checked that the first theorem never uses that the expert is positive or interior, that the quantifiers are in the right order, and that the assumptions can be satisfied, with an example of its own.
- It asked for three more precise sentences in the manuscript: the bound on the gradient in step 5, the independence of the two costs in the corner example, and genuine norms in the remark on convergence. All three were changed. No Lean statement changed.
- It did not run Lean and did not check earlier work.
