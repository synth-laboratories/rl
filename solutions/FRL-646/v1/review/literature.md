# Literature and attribution

## The comparison being made

The reference is the pinned version of [Freund, Lykouris and Weng, pp. 7–10](https://arxiv.org/pdf/2308.07817v1#page=7). Definition 2 uses an additive margin on each queue. For their bipartite specialization the scheduling coordinates represent queue–worker links. In equation (6) a second policy's backlog is subtracted. The catalogue asks for the total backlog in the displayed formula. Its wording also leaves open how many workers may try one queue. The manuscript distinguishes both choices.

The authors already achieve inverse-slack dependence up to logarithms. [Theorem 4 and Lemmas 5.1–5.3](https://arxiv.org/pdf/2308.07817v1#page=19) give a network bound involving the maximum schedule size and the number of queues. [Appendix C](https://arxiv.org/pdf/2308.07817v1#page=39) applies the hidden-best-arm lower-bound method to a single queue. The proposed network lower bound uses the same information inequality. The added step is to keep enough total service feasible at every row while hiding the useful assignments.

[Krishnasamy et al.](https://arxiv.org/pdf/1604.06377v1#page=5) compare with a matching benchmark. [Bae and Lee](https://arxiv.org/pdf/2606.09668v1#page=1) give a rate for contextual queue-length regret at a horizon. [Huang, Golubchik and Huang](https://arxiv.org/abs/2303.01745) use adversarial bandits in a queue-weighted drift argument. [Liu, Tan and Xu](https://arxiv.org/pdf/2506.18278v1#page=1) study finite-time minimax scheduling with a second-order Lyapunov policy. These are related to different parts of the analysis.

## Decision and information methods

[Information-directed sampling](https://arxiv.org/abs/1403.5556), [first-order Bayesian regret](https://proceedings.mlr.press/v117/bubeck20a.html), and [mirror descent and the information ratio](https://proceedings.mlr.press/v134/lattimore21b.html) supply relevant precedents for the square-root potential, coordinate information and the use of a Bayesian calculation to prove existence of a decision rule. The proposed quantity in §2 is the successful service along a feasible static allocation. Sparsely successful links are important when many workers can attempt jobs from one row. The scale derived from past arrivals makes the weighted bound simultaneous across different admissible margins.

The Lean proof of the finite decision step uses the squared distance to the nonpositive orthant. This is the classical approachability method of [Blackwell](https://msp.org/pjm/1956/6-1/pjm-v6-n1-p01-s.pdf#page=4). The construction then combines the proposed updates using their activation probabilities.

No priority is claimed for the quadratic interval certificate, processor sharing, change of measure, Lyapunov drift, or regenerative methods. The manuscript proposes a pair potential for a discrete Bernoulli server and an explicit approximation bound for the all-prefix game. The computed horizons can be very large. Human technical review and priority are pending.
