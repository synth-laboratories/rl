# Can a learner choose batches as efficiently with many arms as with two?

**Yes.** For $T\ge2$ pulls, a limit of $1\le B\le T$ batches and any finite number of arms, a learner with control over the timing of feedback can guarantee
$$
R_T\le 36(T/\log T)^{1/B}\log T\sum_{\Delta_i>0}\frac{1}{\Delta_i}.
$$

The change is small. Begin the geometric schedule for each surviving arm at a logarithmic scale. This allows a smaller ratio between consecutive cumulative targets while still reaching $T$ on the last one. The first batch may be larger. What matters is how many more pulls an arm can receive after its last successful comparison.

The targets are fixed in advance. The total length of a batch depends on how many arms survive. That freedom distinguishes this question from regret with an imposed release schedule.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
