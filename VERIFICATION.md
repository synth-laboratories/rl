# Checking the evidence

FrontierRL keeps two kinds of records. [The catalogue](data/catalogue.json) freezes the literature review as of its edition date. The [submissions index](data/submissions.json) lists FrontierRL proofs against exact revisions of those questions. Both the dated question and the later submission remain citable. A Git timestamp records when the archive changed.

## Integrity

From a clean checkout, the following command checks the root manifest, each submission manifest and agreement between the index and the individual records. It uses Python 3.12 and the standard library.

~~~sh
python3 -B verify.py
~~~

The root `SHA256SUMS` covers all tracked files except itself. Each submission has an independent manifest for its own directory. The root hashes can also be checked with `shasum -a 256 -c SHA256SUMS`. Compare the Git revision with the one linked on the site. Checksums authenticate files relative to that revision.

## Replaying the proof

Use a system with Git, Python 3.12 and [elan](https://github.com/leanprover/elan) on the path. The following commands fetch the pinned mathlib source and its compiled dependencies, then check every submission. Run them in a fresh archive checkout.

~~~sh
git clone --filter=blob:none --no-checkout https://github.com/leanprover-community/mathlib4.git mathlib4
git -C mathlib4 checkout --detach f897ebcf72cd16f89ab4577d0c826cd14afaafc7
(cd mathlib4 && lake exe cache get)
python3 -B verify.py --mathlib mathlib4
~~~

For one proof, append `--question FRL-025` to the final command. An existing build of that same mathlib revision also works. By default elan reads the toolchain file next to each source. The verifier accepts an absolute path to an installed compiler with `--lean`.

Each `lean/Solution.lean` is self-contained apart from Lean 4.24.0 and its pinned imports. Its closing examples check the type of each named declaration against the listed target. The script checks the Lean commit, mathlib commit, dependency lock and package revisions, sets the library search path and invokes Lean at trust level zero with warnings as errors. It requires a clean exit, matches the declared targets and checks the axiom reports against `review/verification.json`. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The recorded compiler binary digest identifies the original review machine's build. Binaries for other platforms can differ.

Use trusted, unmodified dependencies. A replay relies on the Lean toolchain, imported modules, Git checkout and execution environment. It does not independently rebuild every imported module or establish that a definition captures the intended informal question.

## Scope and attribution

Read the original source and `question.json`, compare definitions with the proof, and check `review/scope.md` for the bridge between them. The scope review identifies any mathematical steps outside the Lean certificate. `review/literature.md` records closest results and limits of the priority search. `traces/` documents the research process and exclusions. Human technical review is pending for these submissions. A successful Lean check establishes a proposition as formalized. Originality, the match to the paper and the usefulness of that proposition are separate judgments.

The historical answers credited to other researchers cite their own papers. Those entries document published work and do not enter the FrontierRL submission count. Their Git links point to the date we archived the evidence. A paper's original date, page number and version are given in its question record, with a hash of the PDF reviewed.
