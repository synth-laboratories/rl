# Exercise: cancel an arrival reward

In the [three-state example](manuscript.md), compute the probability of H at +1 for g = −1/10. Show that forcing b cannot distinguish the kernels. Could one constant probability work on G?

## Answer key

The rewards at −1, +1, 0 respectively are exp(−81/200), exp(−121/200), exp(−1/200). Dividing numerator and denominator by the second gives p = (exp(1/5)−1)/(exp(3/5)−exp(1/5)) ≈ 0.368565.

F(+1) = r₁ + (1−p)r₀ + p r₂ = 2r₀ = F(−1), so even the changed b row has equal value. This equality forces p = (r₀−r₁)/(r₂−r₀). As g approaches zero from below the numerator tends to zero and the denominator to 1−exp(−1/2) > 0, so those nearby goals belong to G and p tends to zero. No constant matches both this limit and the positive value above.
