# FRL-149 · revision 1 · solution 1

Read [the answer](summary.md), [proof](manuscript.md), [exercise](exercise.md), [scope review](review/scope.md) and [literature comparison](review/literature.md). Model-generated; human review pending. Original solution materials offered for public distribution with this contribution; no third-party papers included.

From the repository root with Lean 4.24.0 on PATH and mathlib at f897ebcf72cd16f89ab4577d0c826cd14afaafc7, run `python3 -B verify.py --mathlib /absolute/path/to/mathlib --question FRL-149`. To populate only the necessary cache, in the mathlib checkout run `lake exe cache get $(awk '/^import /{print $2}' /absolute/path/to/solutions/FRL-149/v1/lean/Solution.lean)`. See [verification](review/verification.json) for dependency revisions, lock digest, targets and compiler output.
