# FRL-611 · Why a high rank can still give a poor prediction

**No.** Consider just one active coordinate. Feed the learner rows of independent fair signs. The label is the sign in that coordinate. On each round the learner fits minimum-norm least squares on all earlier rows, multiplies each feature by its fitted coefficient and fits least squares again on those same rows.

Even after clipping predictions to the label range, the expected loss in the first $T$ rounds is at least $T/4$ whenever $4T^2\le d$. This holds for every fixed target coordinate. At $d=40{,}000$ this gives at least $25$ expected loss in the first hundred rounds. Summing a sharper inequality in the paper raises that lower bound to $58\tfrac13$. A penalty chosen separately from each history cannot remove the bound. A positive lower bound on the penalty extends the obstruction to longer histories.

The first fit may rank the right feature very highly. What matters in the next fit is how much of the label all the other features can explain together. For one unit coordinate the [paper](manuscript.md) proposes that the total expected loss without clipping or penalty is asymptotic to
\[
 \frac{\pi\sqrt 3}{4}\sqrt d
\]
on independent signs or standard Gaussians. A fixed positive penalty on top of summed squared errors raises the order to $d^{2/3}$.

A different second fit discards features below a cutoff in that same ranking. It achieves logarithmic loss to leading order for each fixed sparse target given a fixed bound on sparsity. For one Gaussian coordinate the paper calculates the best loss under the ranking constraint through its additive constant. These claims concern predictions on new examples.

[Xu and coauthors](https://arxiv.org/pdf/2608.17573#page=4) already prove a stronger worst-case obstruction on adversarial sequences and cover adaptive penalties on paired examples. The [formal scope](review/scope.md) explains the finite sign result and a separate optimality statement for a known coordinate. The asymptotic results, including the limiting clipped-loss curve under a penalty floor, are in prose. See the [exercise](exercise.md) and [earlier work](review/literature.md). Human review and priority remain pending.
