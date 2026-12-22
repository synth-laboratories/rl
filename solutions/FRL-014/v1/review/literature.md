# Earlier work and the scope of the contribution

**The question and upper bound belong to Dobson, Jog and Shiu.** Their [November 2026 preprint, §6](https://arxiv.org/pdf/2611.09778v1#page=13) asks for a matching lower bound on memory during execution, with constant sensor parameters, fixed additive error and a common size cap. Their [equation (9)](https://arxiv.org/pdf/2611.09778v1#page=12) counts states of a sufficient finite controller. Their Theorem 5 gives constant decoding quality from either of the two norm conditions.

## Two ingredients with precedents

**Classical random access codes.** One party sees a word and sends a short message. Another party is asked for one uniformly chosen symbol. This is a standard communication problem. See [Farkas, Miklin and Tavakoli, equation (1)](https://arxiv.org/pdf/2312.14142v3#page=2) for the setup and [Saha et al., equation (18)](https://arxiv.org/pdf/2209.14582v3#page=4) for related classical bounds. The counting argument in §4 of the [paper](../manuscript.md) is an elementary converse for this problem. The proof also has to realize the game with a small hidden state and show that a sequence of binary actions with failure feedback has the same success test as one guess.

**Rare intervals without a revelation.** [Golowich, Moitra and Rohatgi, §6.1](https://arxiv.org/pdf/2201.04735v2#page=32) already repeat trials and record failure to amplify the effect of rare uninformative intervals. Their [remark on page 35](https://arxiv.org/pdf/2201.04735v2#page=35) discusses the reveal or erasure variant of [Example B.1](https://arxiv.org/pdf/2201.04735v2#page=49). Their Theorem 6.4 gives a conditional planning-time lower bound. A planner given unlimited time can hard-code a satisfying assignment in a positive instance. Our controller must respond to a new random word generated during play. The large collection of reachable beliefs in their Example B.2 also concerns a different quantity. Many beliefs can admit a common good decision.

## Other memory lower bounds

[Kutay, Eryilmaz and Shroff, Theorem 1](https://arxiv.org/pdf/2611.03414v1#page=4) lower-bound discounted value loss from missing information about a decision, with a margin for taking the wrong action. See their [tracking example](https://arxiv.org/pdf/2611.03414v1#page=5) and [multi-stage corollary](https://arxiv.org/pdf/2611.03414v1#page=17). In the present construction the ultimate response takes many binary actions. The number of possible hidden answers to a single fixed query would by itself only force a message large enough to store one symbol. The location of the later query is what forces a message informative about many symbols.

[Belly et al., Remark 2](https://arxiv.org/pdf/2412.12063v1#page=5) and [Appendix E](https://arxiv.org/pdf/2412.12063v1#page=16) address large strategy memory for a qualitative infinite-horizon objective under weak revelation. Their condition concerns recurrent revelations over time. Here the sensor condition holds separately at every observation stage, and the test is additive expected loss over a bounded horizon.

## Status of the search

The proposed contribution is the matching order of retained bits under the four simultaneous size bounds. No new coding converse, reveal mechanism or amplification principle is claimed. The review covered the authors' formulation, related finite-memory and observable-control papers, preprints and targeted searches for public AI answers and formal proofs through 22 December 2026. We found no earlier proof of the same combined result. The question is recent. Indexing delays, unavailable manuscripts and different terminology can hide matching work. Priority remains unconfirmed. Human technical review is pending.
