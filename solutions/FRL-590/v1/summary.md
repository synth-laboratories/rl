# Can repeated votes reveal the better rater without any ground truth?

**Yes.** When the number of binary reports per rater and item is Poisson with mean $\lambda$, the worst expected loss of the best ranking rule has order $\min(d,\sqrt d/\lambda)$ for $d$ items. At fixed positive intensity the loss per item vanishes. A different design that allows at most one report per cell can leave a loss of order $d$.

A useful comparison comes from the same rater answering the same item twice. Multiply the two signs. Whether the hidden answer was positive or negative, the mean product is the square of that rater's ability on the item. Near zero intensity, exactly two reports arrive with probability about $\lambda^2/2$. This explains the threshold at $\lambda$ of order $1/\sqrt d$.

The conclusion requires a common ranking across items and independent repeats given the parameters. A wrong ordering costs twice the squared Euclidean distance between the two rows of abilities. At small gaps the risk can be low even if the ranking is often wrong. Learning the true answers is a separate problem.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
