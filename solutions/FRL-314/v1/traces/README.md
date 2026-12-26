# Research record · FRL-314

[Question, revision 1](../../../../questions/FRL-314/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Use an equal pilot, shorten one arm according to the second-largest pilot count, then compare all empirical means. The error exponent strictly improves at every unique-best instance. On [δ, 1−δ] the relative improvement is at least δ/[8(K−1)]. No positive percentage holds over the full open interval. The worst-case price against an oracle that chooses static weights is exactly K.

Lean proves strict improvement, the compact-interval guarantee and the Bernoulli price with a randomized rule represented by its probabilities on observed prefixes. The comparison concerns asymptotic exponents. A particular finite budget can favor equal allocation. The manuscript proves the allocation-menu threshold and the general exponential-family results.

Independent checks compared the two-batch experiment with fixed-prefix calculations, including tied pilots and zero transfers. The proof keeps the hard instance fixed on a subsequence. The sharp compact coefficient refers to the exponential bound and does not assert optimality among sampling rules.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.
