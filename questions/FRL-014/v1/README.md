# How many bits must a controller remember?

FRL-014 · Revision 1 · Open question · Posed 6 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-014.html)

Partial observability › Finite-state control · Known POMDP · Memory in bits

A planner knows the model and has unlimited time. How much information about the past must its policy retain while acting?

## Formulation

Bound the horizon H and the numbers of hidden states S, actions A and observations O by K. Kernels may depend on the stage. Rewards in [0,1] depend on observations and are summed from stage 2 through H. Fix a positive additive tolerance ε. The first decision has no observation. At each later stage a possibly randomized decoder identifies every state from its observation with conditional probability at least a fixed ρ above zero. Consider also the separate ℓ₁ and ℓ₂ observability variants.

$$
B=\left\lceil\log_2 |M|\right\rceil,\qquad V^\star-V^\pi\le\varepsilon
$$

For each sensor condition, what is the worst-case minimum B? A finite controller has an internal message in M between decisions. It can use the stage, current observation and randomization. The benchmark may use the whole history. Is the known upper bound of order (log K)² tight?

## What the evidence establishes

- **Dobson et al. · 6 Nov 2026** · [§4.3 and equation (9), p. 12](<https://arxiv.org/pdf/2611.09778v1#page=12>) — The number of states of the constructed controller implies an O((log K)²) bound on the number of bits at fixed error and decoding parameter. Appendix A.10 on p. 20 derandomizes the controller.
- **Dobson et al. · 6 Nov 2026** · [Theorem 5 and §6, p. 13](<https://arxiv.org/pdf/2611.09778v1#page=13>) — The preprint relates observability to decoding and states the memory question separately from the time needed to plan.

The memory limit applies to information carried between decisions. A read-only copy of the full history would remove that restriction. Computational hardness for finding a policy alone gives no lower bound on its memory.

## Source

Oliver Dobson, Varun Jog, Chun Hei Michael Shiu · [Quasipolynomial-Time Planning for Decodable POMDPs](<https://arxiv.org/pdf/2611.09778v1#page=13>) · arXiv 2611.09778v1 · §6 · memory requirements, p. 13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-014) · [All questions](../../../README.md)
