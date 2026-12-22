# Can a one-pass learner identify the best arm at the instance-sensitive sample rate?

FRL-311 · Revision 1 · Open question · Posed Nov 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-311.html)

Exploration › Streaming bandits · Random-order pure exploration · Sample complexity

When actions must be considered one by one, finding the truly best action can be much harder than unrestricted exploration. With a random presentation order and helpful information about the instance, an existing algorithm nearly recovers the usual sample count.

## Formulation

There are n≥2 stochastic arms with independent fresh rewards and a unique best mean μ*. The arms arrive in a uniformly random permutation. A learner can pull the arriving arm and keep at most one earlier arm available for future sampling. Advancing past an unretained arm loses access forever. Write Δ₍ᵢ₎ for the positive mean gap of the i-th best arm from μ*, i=2,…,n. For confidence δ in (0,1), the learner knows n, δ, Δ₍₂₎ and H₂^δ defined below. Specialize the source’s sub-Gaussian model to rewards supported on [0,1/4] using natural logarithms in H₂^δ. This support convention keeps the logarithmic factors positive. After one pass the learner returns its retained arm, which must be the true best with probability at least 1−δ over the arrival order, reward draws and its own randomness.

$$
N\le C H_2^\delta,\qquad H_2^\delta=\sum_{i=2}^n\frac{\log(\delta^{-1}\log(1/\Delta_{(i)}))}{\Delta_{(i)}^2}
$$

Let N be the total number of pulls. Is there a universal constant C and a single-pass algorithm with this memory limit such that N satisfies the bound on every execution and the output meets the required confidence for every instance and δ? This is the authors’ question of removing the additive sample cost.

## What the evidence establishes

- **Assadi & Wang · Nov 2022** · [Theorems 3 and 4, p. 7](<https://proceedings.neurips.cc/paper_files/paper/2022/file/d5e9cf50dc182447a916bc56d4d42942-Paper-Conference.pdf#page=7>) — In the original reward model, lower bounds hold for random arrival when only the smallest gap is known, and for arbitrary arrival when all gaps are supplied. The open question allows the combination of random order and known instance complexity.
- **Assadi & Wang · Nov 2022** · [Theorem 5, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2022/file/d5e9cf50dc182447a916bc56d4d42942-Paper-Conference.pdf#page=8>) — With random arrival, the instance complexity and the smallest gap supplied, a one-past-arm algorithm achieves the desired confidence using the target sample scale plus an additive term proportional to the inverse seventh power of the smallest gap times logarithmic factors.
- **Karpov & Wang · 3 Feb 2025** · [Theorem 1, p. 18](<https://arxiv.org/pdf/2502.01067v1#page=18>) — With only the smallest gap supplied, expected pulls of order log(n) times the sum of inverse squared gaps and success probability at least 1999/2000 can require order log(n)/log log(n) passes for memory o(n/log³ n) on general ordered streams.
- **Assadi & Wang · Nov 2022** · [Section D.2, Lemma D.1 and Lemma D.2 on PDF page 10, p. 9](<https://proceedings.neurips.cc/paper_files/paper/2022/file/d5e9cf50dc182447a916bc56d4d42942-Supplemental-Conference.pdf#page=9>) — The analysis gives a deterministic upper bound on total arm pulls that includes the additive overhead. It separately guarantees successful best-arm identification with probability at least 1−δ.

Supplying the best mean or allowing unlimited passes over all arms changes the information and access assumptions.

## Source

Sepehr Assadi, Chen Wang · [Single-pass Streaming Lower Bounds for Multi-armed Bandits Exploration with Instance-sensitive Sample Complexity](<https://proceedings.neurips.cc/paper_files/paper/2022/file/d5e9cf50dc182447a916bc56d4d42942-Paper-Conference.pdf#page=10>) · NeurIPS 2022 · Section 6, Discussion and Conclusion, question on removing the additive term from Theorem 5, p. 10.

[Earlier anonymous NeurIPS submission, PDF page 9](<https://openreview.net/references/pdf?id=VoGfcBOsBp#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-311) · [All questions](../../../README.md)
