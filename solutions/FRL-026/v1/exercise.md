# What can the observations rule out?

1. The centered log ratios have essential range $[-3,3]$ in almost every row. Their variance under independent draws is $3/2$. Is dimension four possible? Which dimension remains?
2. Suppose the same quantities give an integer dimension and every row has the right interval. Has existence been established?
3. On the exponential circle walk use reference angles $0$ and $\pi$. Will the two rows reconstruct both coordinates? What changes with $0$ and $\pi/2$?
4. The future observation takes only 10,000 distinct values. Could a deterministic encoder satisfy the exact requirements by using 10,000 dimensions?
5. For the linear walk with $\lambda=1/2$, compare the midpoint of the log range to the mean. Does the model fit?
6. Can two exact representations share the same data law while using different orthogonal transformations on the present and future sides?

## Answer key

1. No. The precision must be $3$ and the dimension must be $9/(3/2)=6$. Six still needs to pass the reconstruction checks.
2. No. The interval and variance are necessary conditions. The reconstructed directions must have unit norm, the required future law and the correct score on almost every pair.
3. No. With the opposite references the readings are $\cos y$ and $-\cos y$, so their Gram matrix is singular. A quarter turn gives $\cos y$ and $\sin y$ and the normalized Gram matrix is the identity.
4. No. Every row has at most 10,000 values. An interval of positive length cannot be its essential range. An approximate representation may still be useful.
5. No. The midpoint is $\frac12\log(3/4)$. The average of $\frac12\log(1-\frac14\cos^2\Theta)$ is strictly larger, so centering leaves unequal distances to the two endpoints.
6. No. One common orthogonal transformation must relate the two pairs almost everywhere. Both images span the space on every full-measure set, so two distinct orthogonal maps cannot agree there.

[Return to the proof](manuscript.md)
