# Must a uniquely ergodic filter have a rank-one observation limit?

FRL-205 · Revision 1 · Open question · Posed 19 Oct 2009 · [FrontierRL](https://frontierrltheory.com/questions/frl-205.html)

Markov chains › Nonlinear filter stability · Countable hidden Markov models · Unique invariant law

Observations can eventually erase the effect of the prior in a hidden Markov model. On a finite hidden state space, uniqueness of the filter’s invariant law also forces an algebraic property of observation sequences.

## Formulation

Let X be an irreducible positive recurrent Markov chain on a countably infinite discrete set E, with a countable observation alphabet F. For each y in F, let M(y) give the joint next-state and observation probabilities from each current state, so their sum is the signal transition matrix. The filter is the conditional hidden-state law given observations. Suppose the filter kernel on probability laws on E has exactly one invariant probability law. For a finite, nonempty observation word w, let M(w) be the ordered product and let its norm be the supremum, over initial states, of the row sums. Let δₓ be unit mass at x.

$$
\exists(w_k),u,\rho:\quad\forall x\in E,\quad\left\|\frac{\delta_x M(w_k)}{\|M(w_k)\|}-u(x)\rho\right\|_1\longrightarrow0
$$

Must there be one sequence of words with nonzero products, a nonnegative function u with supremum one, and a probability law ρ on E, such that the displayed limit holds for every fixed x? This is the necessity of Condition (B1). The norm on each row difference is its ℓ₁ norm.

## What the evidence establishes

- **Chigansky & Handel · 15 Nov 2010** · [Theorems 2.6 and 2.7, p. 9](<https://arxiv.org/pdf/0910.3603v2#page=9>) — Condition (C) characterizes uniqueness with countable hidden states and observations. Condition (KR) gives the rank-one characterization on finite hidden state spaces. Lemma 6.1 on p. 19 proves sufficiency of Condition (B1) in the countable setting.
- **Kaijser · 12 Nov 2010** · [Proposition 9.1 and Theorem 1.1 on p. 6, p. 24](<https://arxiv.org/pdf/0907.4502v2#page=24>) — The rank-one condition implies another mixing condition that gives asymptotic stability for an irreducible, positive recurrent and aperiodic hidden chain.
- **Demirci & Yüksel · 13 Sept 2025** · [Theorem 2, p. 6](<https://arxiv.org/pdf/2307.15764v4#page=6>) — Under regularity and a reachability condition on compact hidden state spaces, the filter converges weakly to its unique invariant law. The theorem supplies sufficient conditions in that setting.

The common normalization uses the largest row mass in the sense of a supremum, and convergence is required for each fixed row.

## Source

Pavel Chigansky, Ramon van Handel · [A complete solution to Blackwell's unique ergodicity problem for hidden Markov chains](<https://arxiv.org/pdf/0910.3603v2#page=20>) · arXiv 0910.3603v2 · Section 6.1, paragraph after Lemma 6.2, and Condition (B1) on p. 18, p. 20.

[Original rank-one converse · October 2009 preprint, p. 19](<https://arxiv.org/pdf/0910.3603v1#page=19>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-205) · [All questions](../../../README.md)
