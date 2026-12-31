# FRL-156 · Disproof: identification can fail for goal-dependent policies

Read the [summary](summary.md), [proof and extensions](manuscript.md), [exercise and key](exercise.md), [AI review](review/scope.md) and [prior work](review/literature.md).

The Linux archive replay passed with Lean 4.24.0 and Mathlib f897ebcf. From the archive root run `python3 -B verify.py --question FRL-156 --mathlib /path/to/mathlib4` with the pinned checkout. The [verification record](review/verification.json) lists the revisions and axioms; no Lean binary digest was supplied.

Lean checks the finite Bellman counterexample and uniqueness. The return interpretation and both extensions are prose arguments. The result does not settle optimal goal-dependent policies on infinite state spaces, and its continuous-state example uses atomic transition laws, not densities. Human review is pending. Claude Opus 5.6 (Anthropic) ported the proof to Lean 4.24.0 without changing the statements.

Model-generated, with no human author byline. Original solution materials offered for public distribution with this contribution; no third-party papers included.
