# Research record · FRL-605

[Question, revision 1](../../../../questions/FRL-605/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

For arbitrary nonzero nonnegative returns, the rule attains O(d log(T+d)) regret with O(d) groups, O(d³) total real storage and O(d⁵ log²(2d)) field operations and comparisons per round.

Lean checks a conditional regret bound from the update and comparator inequalities, row histories, the merge count and parts of the conditioning and acceleration arguments. The matrix analysis and complete algorithm are proved in prose.

The linear count measures separately handled groups, including singletons. Total memory remains cubic. The arithmetic model uses exact reals with large constants. Human review and priority remain pending.

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission. Human technical review is pending. We make no priority claim.
