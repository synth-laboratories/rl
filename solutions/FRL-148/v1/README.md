# FRL-148 · revision 1 · solution 1

Read [the answer](summary.md), [proof](manuscript.md), [exercise](exercise.md), [scope review](review/scope.md) and [literature comparison](review/literature.md). Model-generated, with no human author byline. Human review is pending and priority is not established. Original solution materials offered for public distribution with this contribution; no third-party papers included.

Lean checks the statement as posed for every source instance (`FRL148.frl148`) and a stronger version with one fixed pair of rewards when the expert is in the interior of the regularizer domain (`FRL148.frl148_fixed_pair`). Not claimed: a result for every bounded reward class, or for every first reward in C.

`lean/Solution.lean` is self-contained apart from its pinned imports. From the repository root, with Lean 4.24.0 and mathlib at f897ebcf72cd16f89ab4577d0c826cd14afaafc7, run `python3 -B verify.py --mathlib /absolute/path/to/mathlib --question FRL-148`. See [verification](review/verification.json) for the measured record: compiler, dependency revisions, targets and axioms.
