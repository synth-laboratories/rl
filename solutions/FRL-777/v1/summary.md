# FRL-777 · Safety before reaching the next state

Under the printed preprint assumptions the worst-case regret is linear in $HK$, even with known supports, known rewards and a known safe seed. A singleton-support construction uses the printed normalization. The conference paper's strict contraction excludes that singleton interpretation when normalizers are nonzero. A separate stochastic construction satisfies strict contraction under the specified ordered-array interpretation. [Manuscript §§2–3](manuscript.md)

Under a separate repair and visibility assumption, the manuscript gives matching rates up to logarithms. With $J$ parameter groups, visibility $\rho$ and margin $\Delta$, the rate is $H\min\{K,(d/\Delta)\sqrt{JK/\rho}\}$. The margin multiplies the statistical term even with one shared group. Allowing a different group at every stage adds a square-root horizon factor. Without sufficient visibility the worst case can be linear despite repair by interpolation. A separate finite-family criterion uses common viable continuations and safely distinguishable observation laws. [Manuscript §§4–8](manuscript.md)

See the [formal scope](review/scope.md), [exercise](exercise.md) and [literature review](review/literature.md). Human technical review is pending. Priority remains unestablished.
