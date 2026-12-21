# What does a perfect spherical representation predict?

Imagine an agent walking around a ring. It is more likely to end up nearby than on the opposite side. Can it put the present and the future on a circle so that a dot product gives exactly the right prediction score?

The shape of the transition law decides the answer. Write $\theta$ for the turn from present to future. Start uniformly on the ring.

- **An exponential of cosine fits.** Give each turn weight $\exp(t\cos\theta)$ for $t>0$ and normalize. The ordinary unit vectors at the two positions have dot product $\cos\theta$.
- **One plus a cosine fails.** Give each turn weight $1+\lambda\cos\theta$ for $0<\lambda<1$. This law has the same rotational symmetry and also favors nearby positions. No dimension of at least two works.

## A fast way to rule out a fit

Compare the likelihood of each pair with the likelihood if the two observations were independent. Take the log of this ratio. Subtract its average under independent draws.

For almost every present observation, an exact model needs the resulting scores to fill the **same symmetric interval** $[-t,t]$. Every open subinterval has positive probability under the future marginal. A finite list of scores fails immediately. The second ring law fails because its mean log score lies above the midpoint of its range.

There is only one possible dimension. Divide $t^2$ by the variance of the log ratio under independent draws. If this fails to give an integer of at least two, stop.

## How to check the remaining cases

Choose $d$ present observations for dimension $d$. For each future observation, collect its centered scores against these $d$ references and divide by $t$. That gives a list of $d$ numbers. A second list describes a new present observation by how its scores correlate with each reference.

The [test](manuscript.md) asks whether one matrix applied to both lists yields unit vectors, uniform future directions and exactly the observed scores. Whenever a solution exists, these lists suffice. The only freedom in the resulting encoders is a common rotation or reflection, apart from null sets.

This is a population result. A finite game can still benefit from a spherical embedding. The theorem says the ideal score and a continuously uniform future direction cannot both hold exactly on a finite alphabet. It gives no bound on the return of a trained policy.

[Proof and examples](manuscript.md) · [Check your understanding](exercise.md) · [Formal scope](review/scope.md)
