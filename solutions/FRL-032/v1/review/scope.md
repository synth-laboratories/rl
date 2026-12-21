# Scope review · FRL-032 v1

**No.** The finite family refutes the demonstration bound in [revision 1](../../../../questions/FRL-032/v1/) for every empirical log-loss minimizer.

## Which reading of the paper?

Foster, Block and Misra ask about ordinary recoverability in [v1, footnote 14](https://arxiv.org/pdf/2407.15007v1#page=12), [v2, footnote 13](https://arxiv.org/pdf/2407.15007v2#page=12) and [NeurIPS, footnote 9](https://proceedings.neurips.cc/paper_files/paper/2024/file/da84e39ae51fd26bb5110d9659c06e13-Paper-Conference.pdf#page=9). The listed formulation takes the learner from [equation (5)](https://arxiv.org/pdf/2407.15007v2#page=6) and the high-probability criterion from [Corollary 3.1](https://arxiv.org/pdf/2407.15007v2#page=10). It permits logarithmic factors. The precise quantifiers on confidence, finite classes and ties are part of the listed formulation.

The sign in [Definition 1.1](https://arxiv.org/pdf/2407.15007v2#page=4) is essential. A positive deviation is a loss from intervening once and then returning to the expert. The proof bounds that loss at every state and time. A negative deviation can have arbitrarily large magnitude as $H$ grows.

## From Lean to the learning experiment

- [Lines 13–55](../lean/Solution.lean#L13-L55) specify the bit, actions, transition, deterministic reward, expert, rival, expected value and deviation. The policy class has two elements for each $H$. The numerical probabilities vary with $H$. The initial state is false. A common final symbol may be appended after computing the last reward without changing any observed action or payoff.
- [Lines 56–101](../lean/Solution.lean#L56-L101) form the ordered state-action records, resetting after every $H$ actions. The learner sees no rewards. Both policies draw independently of state and time. Splitting the $nH$ draws into $n$ blocks therefore gives independent full demonstrations, including every action after the first hit.
- [Lines 208–253](../lean/Solution.lean#L208-L253) certify valid, distinct policies, the reward and loss bounds and the strict gap, then identify the likelihood of the observed record with the action product. The transition factors on the observed path are one. Positivity makes maximizing this product equivalent to minimizing empirical log loss.
- [Lines 298–403](../lean/Solution.lean#L298-L403) pair words after interchanging hits and misses. [Lines 404–519](../lean/Solution.lean#L404-L519) transfer a strict likelihood error to the expert law. The symmetric reference law is only an integration device.
- [Lines 520–544](../lean/Solution.lean#L520-L544) bound failure for every rule selecting a likelihood maximizer. The rule gives the probability of choosing the rival conditional on the record. On ties it can take any value in $[0,1]$. Any rule specified only on feasible records can be extended to the others by choosing a maximizer there.

## Extent of the certificate

The three Lean statements cover the game, the strict ordering probability and failure at fixed accuracy and confidence. The [manuscript](../manuscript.md) explains why a uniform near-linear bound would contradict those finite statements for large $H$. The reading of the source, the asymptotic comparison and the [priority search](literature.md) require separate judgment.

The construction gives no lower bound for every learning algorithm. A policy that always hits achieves the maximum possible return here. The theorem also leaves the deterministic-expert case and the stronger absolute-deviation guarantee intact.
