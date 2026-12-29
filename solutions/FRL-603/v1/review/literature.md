# Literature and attribution

Checked on 29 December 2026. Human review is pending. Priority remains unestablished.

## The two reward criteria

[Azizzadenesheli, Lazaric and Anandkumar, COLT 2016, pp. 3–4](https://proceedings.mlr.press/v49/azizzadenesheli16b.pdf#page=3) and [the catalogue's pinned preprint, pp. 3–4](https://arxiv.org/pdf/1608.04996v1#page=3) use a stationary average reward. They ask for performance close to optimum. The fixed multiplicative factor for a discounted objective is the catalogue's formulation. Its fixed-discount hardness result in §2 works equally for the usual unnormalized return. The additive statements use scores normalized to $[0,1]$.

The positive-transition construction addresses the paper's stationary objective with a unique stationary law. When several recurrent classes are possible, §4 explicitly uses a specified starting law and the expected Cesàro average. This is a separate extension. A stationary law alone need not be unique.

## Which hardness results are already available?

[Lusena, Goldsmith and Mundhenk, §4](https://arxiv.org/pdf/1106.0242#page=10) give important inapproximability and amplification precedents for policy classes including deterministic stationary policies. A deterministic impossibility proof alone would leave open both the comparator and the performance of a planner allowed to randomize at each visit.

[Bose, Ibsen-Jensen and Totzke, Theorem 3.4 and §4.1](https://arxiv.org/pdf/2405.09406#page=8) give a hardness gap even with randomization in a one-player reachability problem. They hide a randomly chosen clause and expose a variable index. The gap already suggests the general negative answer by repetition and equal-length paths. We do not claim priority for general randomized hardness. Their signal can correspond to many hidden clauses. The proposed restriction here is two hidden states per signal, with binary actions, deterministic acyclic motion off the sinks and fixed discount in the first reduction. The second construction trades acyclicity and fixed discount for strictly positive rows and an inverse-polynomial common minorization.

## Precision and verification

[Asadi, Chatterjee, Saona and Shafiee, UAI 2025](https://proceedings.mlr.press/v286/asadi25b.html) characterize the complexity of deciding whether reachability can be arbitrarily close to one with bounded memory. Their [rank policies and polynomial-size witnesses, Lemmas 6–7](https://arxiv.org/pdf/2412.00941#page=21), describe limiting behavior. A finite target fraction and the number of bits in an ordinary probability are different questions. [Hansen, Koucký and Miltersen](https://iuuk.mff.cuni.cz/~koucky/papers/purge.pdf#page=1) exhibit doubly exponential patience in concurrent reachability games. The pair chain in §4 has one decision maker and ties the two draws through a shared observation.

[Bose, Ibsen-Jensen and Totzke, §§7.1–7.3](https://arxiv.org/pdf/2405.09406#page=26) already use small floating-point representations and approximate verification, including state and loop elimination, in a more general game setting. A polynomial bound on the number of bits of an exponent allows a much larger exponent than $2^{O(n)}$ times a polynomial in the input length. The manuscript gives a direct quantitative argument for the dependence on the hidden-state count, an endpoint formula at every accuracy, and a verification method using orders of vanishing in a common reset chain.

The [Markov chain tree theorem](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch9.S2.html) and [Edmonds' optimum branching algorithm](https://nvlpubs.nist.gov/nistpubs/jres/71b/jresv71bn4p233_a1b.pdf) are classical. Section 5 counts leading trees using the reset order, then keeps all small excess costs by limiting shared action exponents through a laminar family of cuts. The dimension bound depends on eliminating the entry variables before using the determinant estimate.

The search covered memoryless randomized approximation, signal ambiguity, average reward, limit-sure reachability, patience, probability precision and state elimination. I did not locate the combined restrictions of §2 or the quantitative pair-chain and general exponent bounds of §§4–5 in these sources.
