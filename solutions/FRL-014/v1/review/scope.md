# What the proof establishes

**Yes.** The upper rate in [FRL-014, revision 1](../../../../questions/FRL-014/v1/) is sharp at every fixed positive guarantee below one. The proposed lower bound combines a Lean proof for a finite family with a written argument identifying the finite process with the scheduled partially observed model. **Human technical review is pending.**

## What is quantified

Fix a sensor threshold $0<\rho<1$ and an additive error $\varepsilon>0$. Pick the integers $d,C,R$ before the size cap $K$. For **every** large enough $K$, choose one process before the controller, its message alphabet, the random seed or the initial message. That process satisfies all three sensor requirements at once. It has two actions and observation rewards in $[0,1]$. If $\varepsilon<1$, one final reward suffices. For arbitrary larger fixed errors, the model permits a fixed number of terminal rewards because the objective sums them.

The clock is free. Memory means the maximum number of bits needed to identify the retained message at any decision. Message sets that differ by stage may be relabeled into one alphabet of the largest size. Independent random coins and arbitrary model-specific tables are allowed. A readable full history or a mutable pointer into a random tape can carry information about the past and would change the memory accounting.

## Guide to the formal proof

The [main target and proof](../lean/Solution.lean#L1727-L1804) end with FrontierRL.ExecutionMemory.checkedAllFixedErrors. For each fixed threshold and error they give choices of the constants, the size bounds, an explicit controller with normalized value one and, for every controller within tolerance, the strict inequality

$$
(\lfloor\log_2 K\rfloor+1)^2<4(5d+4)^2 B.
$$

The other targets connect this statement to the model.

- [Sensor and transition laws](../lean/Solution.lean#L792-L1049) check finite rows, decoding, recovery of the ordinary signal, both norm bounds and the law of the displayed word and index.
- [Binary readout and quiet rounds](../lean/Solution.lean#L1070-L1318) link the physical answer bits to a sequential query and bound success after averaging over presentations and tag patterns. The proof uses the earlier [counting bound](../lean/Solution.lean#L177-L237) and [finite controller reduction](../lean/Solution.lean#L437-L545).
- [Repeated play](../lean/Solution.lean#L1325-L1469) passes the actual message to the next round, integrates its fresh inputs, averages over deterministic table sequences and exhibits the controller that saves every symbol. The main result derives its own survival bound. It requires no hypothesis that success probabilities multiply.
- [Individual stages](../lean/Solution.lean#L1505-L1574) check the interpretation of a uniform digit, the distinct signal slots, entry and restart identities and the reward for one terminal observation. [Size arithmetic](../lean/Solution.lean#L1624-L1712) bounds all four sizes and chooses the round parameter for every large cap.
- [The final comparisons](../lean/Solution.lean#L1808-L1870) match 31 declarations to their targets and report axiom dependencies. A separate AI session compiled the same source with the pinned Lean compiler and matched all 31 reports. Both checks used prebuilt library dependencies.

## Written steps and limits

[Sections 3 and 5 of the paper](../manuscript.md) give the global schedule, the induction matching independent draws to the physical trajectory law, the interpretation of the initial action and repeated terminal rewards, and the reduction of external randomness to a finite mixture. The Lean file works directly with this finite process. It contains no general equivalence theorem for arbitrary POMDP implementations.

The upper bound comes from [Dobson, Jog and Shiu](https://arxiv.org/pdf/2611.09778v1#page=12). The arguments for a perfect sensor and a separately available previous action are written. The theorem fixes the error and sensor quality as $K$ grows. It does not determine the joint dependence as these parameters vary. It concerns execution with a known model. It gives no bound on the training data required to discover the controller or the memory needs of a typical game.
