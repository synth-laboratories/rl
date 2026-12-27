# FRL-407 · Learning when payments arrive without labels

**Yes.** A learner in a communicating Markov decision process can keep expected regret on the square-root time scale, up to logarithms, even when payments overlap and carry no information about which visit produced them. The result assumes independent potential reward vectors, independence from transition noise and a known bound on payment lag. Planning may be expensive.

Count visits to each state-action pair during one block. If the count vector is \(v\) and the unknown mean rewards are \(r\), the total generated reward concentrates around \(v^\top r\). What arrives can differ from what was generated. The difference is exactly the unpaid balance at the start minus the balance at the end. A lag cap of \(L\) and unit-bounded rewards limit its magnitude to \(L\).

This produces one noisy linear measurement per block. The learner ends a block when a visit count doubles or its particular mixture of visits has enough statistical leverage. The first test limits errors in the transition model. The second makes sure the learner collects a measurement before uncertainty about that mixture becomes too costly. At fixed numbers of states and actions, only logarithmically many block sums are needed. The learner observes the full sequence of states throughout.

For fixed state and action counts and diameter, the upper bound scales as \(\sqrt T+L\) up to logarithms and the trivial cap \(T\). An ordinary two-arm bandit forces the square-root term. Withholding payments until lag \(L\) forces the other term. [Paper §§1–6](manuscript.md)

[Proof scope](review/scope.md) · [Earlier algorithms](review/literature.md) · [Exercise](exercise.md)

Human technical review is pending. Priority is unestablished.
