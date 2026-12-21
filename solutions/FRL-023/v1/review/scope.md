# Scope review · FRL-023 v1

**No.** A predetermined common scalar schedule cannot avoid the lower bound. The corresponding existence claim in [revision 1](../../../../questions/FRL-023/v1/) is true. There is one fixed instance for each discount, valid for every allowed budget and schedule.

## Which rates are covered?

The [source, Theorem 3 and Remark 8](https://arxiv.org/pdf/2102.06548v4#page=10), leaves the generality of the lower bound for future work. The revision separates the predetermined case from rates chosen by observing the samples. The theorem covers $[0,1]$, including the endpoints, and drops the logarithmic loss. It does not resolve the broader adaptive case.

## Comparing the formal experiment

- [Lines 560–665](../lean/Solution.lean#L560-L665) give the three states, two actions, rewards and synchronous table. [Lines 779–820](../lean/Solution.lean#L779-L820) check the unique Bellman optimum. [Lines 952–1200](../lean/Solution.lean#L952-L1200) link the sampled recursion to the mean estimates, their difference and the risk.
- [Lines 1209–1240](../lean/Solution.lean#L1209-L1240) define a finite product of Bernoulli draws indexed by round and action. Only the risky state uses those draws. The safe and empty successors are constants, so including them leaves the whole collection independent. [Lines 1368–1410](../lean/Solution.lean#L1368-L1410) provide the product process and realization.
- The stopped-sum argument culminates at [line 501](../lean/Solution.lean#L501-L535). The [counting lemma](../lean/Solution.lean#L1513-L1531) and [terminal error lemma](../lean/Solution.lean#L1790-L1815) use the looser numerical constants carried through the stated theorem.
- [Lines 1972–2046](../lean/Solution.lean#L1972-L2046) both prove a bound for every admissible run and exhibit a run with the required schedule, exact product law, observed history and samples. Thus the existential formulation cannot select a favorable outcome or invent a noise law. The risk is the largest of the statewise mean squares in the final table.

The model depends on $\gamma$ alone. Both actions in each state have the same distribution. The formal result concerns estimation, with no claim about action selection, a high-probability lower bound, averaging, changing the estimator or using separate per-entry rates. GPT-6.2 Sol performed an additional read-only comparison of these definitions with the original paper. Human review remains pending.
