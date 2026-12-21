# Can a learner predict a long computation from polylogarithmically many state labels?

FRL-140 · Revision 1 · Open question · Posed 26 Jun 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-140.html)

Learning theory › Interactive process supervision · Learning sequential state updates · State labels and inputs

A teacher can reveal individual states during a computation. How many such labels does a learner need to predict the final state on new inputs when the same unknown rule is applied at each step?

## Formulation

Fix a finite state set S, an arbitrary alphabet Σ and a supplied class Π of transition rules S×Σ→S of finite Natarajan dimension d. An unknown deterministic rule π* in Π maps the current state and next input symbol to the next state. The learner can draw independent length-T inputs from an arbitrary unknown distribution ρ on starting states and words. A query may specify any starting state and any finite word and returns its true terminal state at unit label cost. The learner returns a predictor whose error on a new length-T input from ρ is at most ε, with probability at least 1−δ over training. Let nₛ count draws from ρ and n_q count oracle calls.

$$
n_s,\ n_q\le \operatorname{poly}\!\big(d,\log(2|S|),\varepsilon^{-1},\log(1/\delta),\log(2T)\big)
$$

Can one uniform polynomial bound both costs for every T and ε and δ in (0,1), with dependence on the alphabet only through d? The authors ask whether i.i.d. learnability of the one-step class suffices for polylogarithmic dependence on T. The displayed bound makes that question quantitative and allows arbitrary computation.

## What the evidence establishes

- **Rajaraman et al. · 26 Jun 2026** · [Theorem 3.4, continued on p. 14, p. 13](<https://arxiv.org/pdf/2606.27721v1#page=13>) — AutoLearn adaptively divides instances into shorter ones. Its label and sample costs are subpolynomial in T at fixed accuracy, with a factor exponential in roughly the square root of log T.
- **Rajaraman et al. · 26 Jun 2026** · [Theorem 6.4 and Appendix Lemma F.11 on p. 81, p. 30](<https://arxiv.org/pdf/2606.27721v1#page=30>) — With a finite one-step online mistake bound, the expected-error guarantee uses logarithmically many labels per sampled input. For finite alphabets, the counting bound controls the mistake parameter with a factor that grows with the log of the alphabet size.
- **Hanneke et al. · 18 Apr 2026** · [Theorem 2.1, p. 5](<https://arxiv.org/pdf/2604.12013v2#page=5>) — For binary autoregressive generators of finite VC dimension, complete reasoning traces suffice for a prompt sample count independent of T. Each such trace supplies all of its state labels.
- **Giapitzakis et al. · Jun 2026** · [Theorem 16, p. 12](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/giapitzakis26a/giapitzakis26a.pdf#page=12>) — Long-word terminal-state prediction has a lower bound for statistical queries on uniformly drawn inputs. Access in that result is through approximate expectations over the input distribution. The present oracle answers individually chosen inputs exactly.

The oracle reveals one correct state per request. A verifier that only judges a guess supplies weaker feedback.

## Source

Nived Rajaraman, Audrey Huang, Miroslav Dudík, Robert Schapire, Dylan Foster, Akshay Krishnamurthy · [Learning to Reason with Curriculum II: Compositional Generalization](<https://arxiv.org/pdf/2606.27721v1#page=29>) · arXiv 2606.27721v1 · Section 6.2.1, first paragraph continuing onto p. 30, and Problem 2.6 on p. 6, p. 29.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-140) · [All questions](../../../README.md)
