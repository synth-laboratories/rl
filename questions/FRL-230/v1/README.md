# How far must expert histories extend to rule out incompatible reward machines?

FRL-230 · Revision 1 · Open question · Posed Oct 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-230.html)

Learning theory › Reward-machine inference · Exact expert policies · Sufficient prefix depth

A reward machine can remember events that the current state alone cannot reveal. How much of the expert’s history must a learner inspect to rule out every incompatible memory transition?

## Formulation

Take a known finite MDP with S states, a known start distribution and a proposition label at each state. The expert’s policy is maximum-entropy optimal on the product with a non-stuttering deterministic reward machine of at most u nodes. Observe its exact action distribution at each pair of feasible label prefix and reachable endpoint through depth ℓ, counting the first state’s label. A candidate is a total deterministic u-node transition table with a designated start node and the same non-stuttering condition. Once a label is read, immediately repeating it leaves the new node unchanged. Keep a candidate if any two observed prefixes with different expert action distributions at a common endpoint reach different candidate nodes.

$$
d_*(S,u)=\min\{\ell:\mathcal C_\ell=\mathcal C_\infty\ \text{for every admissible labeled MDP and expert}\}
$$

Here Cℓ is the set of candidate tables that pass all the depth-ℓ constraints, with their reward and action outputs still unassigned. The authors ask whether the sufficient depth Su² can be improved. The quantity shown specifies their question through Proposition 2 by asking for the sharp depth for stabilizing the entire feasible set.

## What the evidence establishes

- **Shehab et al. · 22 Oct 2025** · [Proposition 2 and Theorem 1, p. 8](<https://arxiv.org/pdf/2502.03762v3#page=8>) — Depth equal to the number of environment states times the square of the node budget stabilizes the feasible transition tables and suffices to recover the expert policy throughout the prefix tree.
- **Shehab et al. · 8 Apr 2026** · [Proposition 1, with the learning procedure in Section 5, p. 7](<https://arxiv.org/pdf/2604.07480v1#page=7>) — In the unknown-label model, synchronizing the candidate and true memory processes gives the same sufficient worst-case depth. Active queries can reduce the number of examples inspected.
- **Hierons & Mousavi · Apr 2026** · [Proposition 11, p. 17](<https://eprints.whiterose.ac.uk/id/eprint/236622/1/FSM_Testing_Without_Apartness__FoSSaCS.pdf#page=17>) — For a specified finite-state machine with pairwise strongly separable states, the length of a shortest separating test is at most n(n−1)/2 for n states. Here candidate transitions must admit some consistent assignment of action outputs on feasible histories.

Testing a machine with specified outputs is a different problem from deciding which transition tables can be assigned outputs consistent with the expert.

## Source

Mohamad Louai Shehab, Antoine Aspeel, Necmiye Ozay · [Learning Reward Machines from Partially Observed Policies](<https://arxiv.org/pdf/2502.03762v3#page=13>) · arXiv 2502.03762v3, TMLR author version · Section 6, sufficient depth for negative examples, p. 13.

[Author formulation · October 2025 v3, p. 13](<https://arxiv.org/pdf/2502.03762v3#page=13>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-230) · [All questions](../../../README.md)
