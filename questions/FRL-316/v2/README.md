# Does the original LUCB1 stopping time have an exponential tail?

FRL-316 · Revision 2 · Open question · Posed 14 Jun 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-316.html)

Exploration › Sequential pure exploration · Fixed confidence · Stopping-time tail

A reliable best-arm algorithm can still take surprisingly long to decide. The shape of its stopping-time distribution matters when costly decisions must be made quickly.

## Formulation

Take K independent Bernoulli reward streams, where K is at least two, with unknown means and a unique best arm. Choose a confidence level δ∈(0,1). Run LUCB1 for exact best-arm identification. In the first K rounds, sample the arms once each in label order. Starting at round t=K+1 let h be the empirical best arm and let l maximize the upper confidence bound among its competitors. For an arm observed u times use radius β(u,t)=√(log(5Kt⁴/(4δ))/(2u)). Stop and recommend h if its lower confidence bound strictly exceeds the upper bound of l. Otherwise pull both once and advance t. Use a fixed label rule for ties. Let τ count the stopping round.

$$
\Pr(\tau\ge t)\le\exp\left(-\frac{t}{C_I(1+\log t)^b}\right)\qquad(t\ge t_0)
$$

Does there exist a universal finite nonnegative b such that the inequality holds on every fixed instance I and at every confidence level δ? The positive constant C_I may depend on the instance but is independent of δ and t. The initial round t₀ may depend on the instance and δ. This is the source’s exponential stopping-tail property up to powers of logarithms in time. Fixed label tie-breaking is an editorial convention.

## What the evidence establishes

- **Kalyanakrishnan et al. · Jun 2012** · [Section 3.3, Lemma 5, Theorem 6 on p. 6, p. 5](<https://www.cse.iitb.ac.in/~shivaram/papers/ktas_icml_2012.pdf#page=5>) — The original analysis provides a polynomial upper tail in the round count beyond an instance-dependent threshold and a finite expected stopping time.
- **Balagopalan et al. · Jul 2025** · [Theorem 3.2, explicit version on p. 15, p. 5](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/balagopalan25a/balagopalan25a.pdf#page=5>) — A different method based on doubling sequential halving has an exponential stopping tail.
- **Balagopalan et al. · Jul 2025** · [Theorem 4.2, p. 7](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/balagopalan25a/balagopalan25a.pdf#page=7>) — A restart and voting wrapper converts a suitable fixed-confidence algorithm into one with an exponential stopping tail up to a logarithm.
- **Balagopalan et al. · Jul 2026** · [Appendix E, LUCB1 and Property 6, p. 20](<https://raw.githubusercontent.com/mlresearch/v306/main/assets/balagopalan26a/balagopalan26a.pdf#page=20>) — The 2026 follow-up still states that an exponential stopping-tail guarantee for unmodified LUCB1 is unknown.

Restarting or wrapping LUCB1, changing its confidence radius, or permitting a known positive recommendation slack defines a different algorithm.

## Source

Kapilan Balagopalan, Tuan Ngo Nguyen, Yao Zhao, Kwang-Sung Jun · [Fixing the Loose Brake: Exponential-Tailed Stopping Time in Best Arm Identification](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/balagopalan25a/balagopalan25a.pdf#page=42>) · ICML 2025, PMLR 267 · Appendix D.3, observations after the experiments, with Table 1 on p. 3 and Definition 2.8 on p. 4, p. 42.

[Original explicit question · June 2025 preprint, p. 42](<https://arxiv.org/pdf/2411.01808v2#page=42>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-316) · [All questions](../../../README.md)
