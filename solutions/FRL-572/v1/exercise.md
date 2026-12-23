# How much information is in a run of repeated choices?

An arm has been absent from the last $M$ choices. Pull it $n\le M$ times in succession. The report at each pull is the true mean times the fraction of the preceding $M$ actions that chose this arm, plus independent standard normal noise.

## Questions

1. Which multipliers occur, and what is their squared sum $J_n$?
2. If the true mean differs by $2\Delta$ between two hypotheses, what is the relative entropy of the two laws of this block?
3. In the range $2\le n\le M$, at what scale of $n$ does the relative entropy reach order one? What changes if the noise is multiplied by the same factor as the mean?

## Answer key

The multipliers are $0,1/M,\ldots,(n-1)/M$. Thus $J_n=(n-1)n(2n-1)/(6M^2)$. The first report contains no information about the mean.

Two unit-variance normals with means separated by $h$ have relative entropy $h^2/2$. The independent reports contribute a total of $2\Delta^2 J_n$.

Within this range $J_n$ has order $n^3/M^2$, so the scale is $(M/\Delta)^{2/3}$ if it falls within the block. With both signal and noise multiplied by the same positive factor, division recovers ordinary unit-variance samples. Only the first observation is lost in that version.
