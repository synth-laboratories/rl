# Independent AI review of the finite witness

Two earlier AI reviewers made a mathematical audit (model not recorded) and a definition audit with a successful Lean 4.36 replay. A Claude AI reviewer independently reported exact rational checks and a 4.36 replay on 31 December. No human review is recorded.

Verdict: valid, nonvacuous disproof. Three distinct real coordinates and three actions give finite discrete Borel spaces. IsPolicy imposes measurable normalized probabilities; IsKernel has no goal argument. The discount is 1/2 and width 1. The strict inequalities defining the open goal set hold at −1/10. IsActionValue uses the successor reward and sums over subsequent actions only. The common solution covers all nine rows, including (0,2), where the two point masses differ. Both targets used only propext, Classical.choice and Quot.sound. These early replays do not certify the prose extensions. The later replay of the ported proof on the archive toolchain is in [verification.json](verification.json).

## Review of the pinned proof

FRL-156, question revision 1; `lean/Solution.lean` SHA-256 `d2e06b0d52892aca49bc9f475857ec3520084f9c5a7e37cbc2468ac415f7a6cb`. A fresh AI reader did not author or edit the proof. No other conflict was reported. This was a scope review, not a new build or priority assessment.

The strongest objection is that Lean checks Bellman solutions rather than expectations over trajectories. The manuscript supplies the bridge: the discounted tail after n rewards is at most 2^(1−n), conditioning on the first step gives the Bellman equation, and finite-model uniqueness identifies the return.

The reader checked whether finite states were excluded (only the goal set needs interior), tested the mixture at −0.1 (about 0.369), and forced the disputed first action. Its destination returns agree because r₁ + (4r₀ − 2r₁)/2 = 2r₀ despite different transition probabilities. The disproof holds. The real-state extension uses atomic kernels; the five-state mixture also works at goal zero. Both extensions are prose only.
