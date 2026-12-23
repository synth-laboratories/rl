# Can the log K screening factor be removed against an adaptive opponent?

FRL-593 · Revision 1 · Open question · Adapted from the formulation of 23 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-593.html)

Exploration › Sequential selection · Adaptive opponent and group-dependent deterioration · Practice games

Practice reveals how well a strategy plays and lets the opponent adapt. How many games suffice to find a strategy that will still meet a win probability target on its next play?

## Formulation

Fix K≥2 strategies, a practice budget N≥1, a win probability target q∈(1/2,1), and an error tolerance ε∈(0,1/16]. Each strategy is a fixed rule for playing one game. The player chooses Aₙ in game n and observes the public record Oₙ, which includes Aₙ and reveals the win or loss. Given the player's history, private seed and next choice j, the law of the next record is the environment's kernel at the public history and j. The opponent can infer information from the public record. It receives no direct access to the seed or separate signal that practice has ended. Let Vₙ(j) be the next-game win probability from this kernel at choice j, after n games. The player stops at time τ≤N and recommends a strategy or abstains. Call an environment persistent if under every procedure, almost surely, whenever games t+1 through t+k all play j, Vₜ₊ᵣ(j) strictly below q implies Vₜ₊ₛ(j)≤q for all indices r and s between 0 and k with r strictly smaller than s. For positive Δ≤(1−q)/8, λ≥0 and a partition G of the strategies, the success class further requires some V₀(j)≥q+Δ. Under every procedure, almost surely, each Vₙ(j) can decrease by at most λ per game played in j’s group and cannot decrease on other games. Let Kₘₐₓ be the largest group size, B = q(1−q)/Δ² and M = log(1/ε)+log log B.

$$
N\ge CB\bigl(KM+1/\varepsilon\bigr),\qquad \Delta/\lambda\ge CB\bigl(K_{\max}M+1/\varepsilon\bigr).
$$

Is there a universal constant C and a family of adaptive rules given only K, N, q and ε with the following guarantees? In every persistent environment, the probability of recommending a strategy whose next-game win probability at stopping is below q is at most ε. For every Δ, λ and partition G satisfying both displayed conditions, in every environment in the success class the rule recommends a strategy whose next-game win probability at stopping is at least q with probability at least 1−ε. Take Δ/λ to be infinite at λ=0.

## What the evidence establishes

- **Lyu & Xu · 23 Nov 2026** · [Section 4.2, Theorem 4.1 and equations (4.1)–(4.2), p. 13](<https://arxiv.org/pdf/2611.30006v1#page=13>) — Screen-then-SPAR gives both guarantees with log(K/ε)+log log B in place of M in both conditions, without knowing the margin, deterioration rate or partition.
- **Lyu & Xu · 23 Nov 2026** · [Section 4.3, Theorem 4.2 and equation (4.3), p. 14](<https://arxiv.org/pdf/2611.30006v1#page=14>) — In a two-round game the practice budget must be at least (B/32)(K log(1/ε)+1/ε). No finite budget suffices in that game if Δ/λ is below (B/32)(Kₘₐₓ log(1/ε)+1/ε). The minimax comparator may know Δ, λ and the partition.

The adaptation isolates log K in both screening conditions while retaining the iterated logarithm for the unknown margin. Validity includes environments in which every strategy falls below the target. Abstention counts as failure for success. Performance is the conditional win probability immediately after the final practice game. The procedure selects among existing strategies.

## Source

Zhongyuan Lyu, Xiaocong Xu · [Sequential Selection against an Adaptive Opponent](<https://arxiv.org/pdf/2611.30006v1#page=18>) · arXiv 2611.30006v1 · Section 7, first paragraph, p. 18. Definition 1.1 and Sections 2.1–2.3, pp. 2–3 and 7–9, define the experiment. Theorems 4.1 and 4.2, pp. 13–14, give the bounds.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-593) · [All questions](../../../README.md)
