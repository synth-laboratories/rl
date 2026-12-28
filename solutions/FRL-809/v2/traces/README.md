# Research record · FRL-809

[Question, revision 1](../../../../questions/FRL-809/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Exact projections onto polyhedral cones can have mean squared error of order log²(k)/k at unit initial norm. Unit-margin classification from zero also incurs the logarithmic penalty. Near instability, the paper gives matching orders for quadratic SGD and a joint time and stepsize law for smooth interpolating SGD.

Lean checks finite components of the proofs, including projection and separation conditions, the centered waiting-time energy bound and its fixed-time consequence, smooth interpolation at the prescribed points and deletion estimates. The paper constructs the asymptotic families and connects the finite bounds to the sampling laws.

[Previous submission and its proof](../../v1/) · 2026-12-26 · [Original credits](../../v1/provenance.json)

The result distinguishes cones through zero from classification with positive margins. The quadratic bound permits noncommuting Hessians. The earlier submission supplies the matching quadratic lower examples. Zhong and Zhou proved the greedy smooth logarithm obstruction and developed the history construction used here.

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission. Human technical review is pending. We make no priority claim.
