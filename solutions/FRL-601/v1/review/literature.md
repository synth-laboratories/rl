# Earlier results and the support question

Reviewed on 29 December 2026. Human technical review is pending. Priority is unestablished.

## The prior answer

The [original Gimbert–Horn paper, pp. 16–17](https://arxiv.org/pdf/0712.1765v1#page=16) uses Theorem 3 on progressive and self-consistent permutations to derive its factorial runtime in Theorem 4. The conclusion suggests a permutation update. The explicit single-exponential target belongs to the catalogue formulation. The later [journal version](https://arxiv.org/pdf/0712.1765) presents liveness, permutation enumeration and permutation improvement.

[Chatterjee, de Alfaro and Henzinger, Theorem 7 and the comparison on page 19](https://arxiv.org/pdf/0809.4017#page=19) already give a single-exponential result by strategy improvement when the probability encoding per random row has bounded size. This covers fair coins.

[Ibsen-Jensen and Miltersen, Theorem 1](https://arxiv.org/pdf/1112.5255#page=2) give the fair-coin bound, including the case with possible nontermination. Their page 3 raises the dependence on the encoding lengths in a generalized model. [Auger, Coucheney and Strozecki, pp. 2–3](https://arxiv.org/pdf/1901.05316v1#page=3) describe a randomized expected bound polynomial in the single-exponential parameter and probability bit length. Their Theorem 9 on page 5 concerns comparisons of strategies. The frozen progress entry should not be used to infer a deterministic runtime from that theorem.

[OpenAI, Theorem 11](https://mathcommunity.github.io/oai-math-revised/papers/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf#page=42) gives deterministic polynomial bit time for games with rational binary input. The absorbing-target reduction is explicit on page 43. The present article invokes that result as stated. It makes no independent verification claim about the proof of Theorem 11.

## Which models have been compared?

* [Le Roux and Pérez](https://arxiv.org/pdf/1710.07903#page=1) give a graph characterization and coNP-completeness for a never-worse relation under full support in reachability MDPs. [Weighted and parametric extensions](https://arxiv.org/pdf/2305.05739#page=1) include a real-algebraic hardness result for more general parameter sharing. The article treats independently varying distributions, two players, all weak orders and a binary acyclic comparison reduction.
* [Winkler, Junges, Pérez and Katoen, Definition 16 and following results](https://arxiv.org/pdf/1904.01503#page=7) introduce optimal scheduler sets, verification results and exponential examples for parametric MDPs. [FRL-598](https://frontierrltheory.com/questions/frl-598.html) gives a related packing argument for discounted policies. Here the list covers pairs, with simultaneous guarantees from all positions. The reduction to equality partitions of regular paths uses independence and the support-based conditions for exit from positive states.
* The single-exponential subset test exploits the attractor structure of the original permutation argument. The probability-floor question additionally requires one set of strictly ordered levels realizing all means. The two opposite ladders test both a comparison and the number of strategies needed. The counting reduction uses the classical [Brightwell–Winkler result](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/BrightwellGraham/brightwelllinext.pdf#page=1).

The search included permutation algorithms, stochastic reachability with real or rational transition probabilities, never-worse comparisons, parametric scheduling, optimal policy coverage, bounded probabilities and robustness of value orders. The proposed results concern the whole set of laws on one graph. They do not improve the known scalar complexity for a specified rational input.
