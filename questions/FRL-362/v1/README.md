# When can greedy learning succeed with infinitely many possible reward models?

FRL-362 · Revision 1 · Open question · Posed 6 Mar 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-362.html)

Exploration › Greedy exploration · Structured stochastic bandits · Expected regret

Greedy learning exploits its current best prediction. The geometry of the reward-model class can determine whether this gathers enough information to improve or becomes trapped on a suboptimal arm.

## Formulation

There are K finite arms and a known infinite class F of functions from the arms to [0,1], containing the true mean f*. Every model has a unique best arm. Each observation of arm a is an independent Gaussian draw with mean f*(a) and variance one. Take any fixed finite exogenous warm-up sequence w of at least one arm, with rewards drawn from that same model. After the warm-up the learner fits a least-squares minimizer in F using all observations so far and selects its best arm. Assume there is a measurable rule g for selecting a minimizer on each finite history. Define R(T) as the cumulative mean-reward shortfall against the true best arm.

$$
\text{Characterize }(f^\star,\mathcal F,g)\text{ with }\mathbb E_w[R(T)]=o(T)\text{ for every fixed }w.
$$

Find a structural necessary and sufficient condition for the stated greedy learner to succeed. Expectation includes all warm-up rewards and subsequent samples. Specifying the regression-minimizer selection rule g is an editorial convention to handle observationally indistinguishable models. The target asks for the complete fixed-unit-variance characterization, including cases beyond the positive-margin condition and the source’s small-noise interior-decoy proof.

## What the evidence establishes

- **Slivkins et al. · Dec 2025** · [Theorem 1(a) and Definition 1, p. 5](<https://papers.neurips.cc/paper_files/paper/2025/file/c498a8ede0ab4f3dae0c6e84346334d9-Paper-Conference.pdf#page=5>) — For finite model classes, the self-identifiability condition says that fixing a suboptimal arm’s mean rules out its optimality under any consistent model. This gives logarithmic regret for any warm-up design.
- **Slivkins et al. · Dec 2025** · [Theorem 4(a)–(b) and Appendix H.2, p. 39, p. 10](<https://papers.neurips.cc/paper_files/paper/2025/file/c498a8ede0ab4f3dae0c6e84346334d9-Paper-Conference.pdf#page=10>) — For infinite classes, a positive identification margin gives logarithmic regret. The proof of part (b) constructs a permanent suboptimal-arm trap for an interior decoy with an appropriately small Gaussian noise variance.
- **Saravanan & Salla · Aug 2026** · [Theorem 6.7 and Assumptions 5.3, 6.6, p. 8](<https://rlj.cs.umass.edu/2026/papers/Paper118.pdf#page=8>) — For episodic linear Bellman-complete RL, under a model-class closure condition, bounded optimal parameters and finite feature leverage, the absence of decoys yields sublinear regret for greedy least-squares value iteration.

Context arrivals, deliberate random exploration and finite discretization of the reward class change the question.

## Source

Aleksandrs Slivkins, Yunzong Xu, Shiliang Zuo · [Greedy Algorithm for Structured Bandits: A Sharp Characterization of Asymptotic Success / Failure](<https://papers.neurips.cc/paper_files/paper/2025/file/c498a8ede0ab4f3dae0c6e84346334d9-Paper-Conference.pdf#page=10>) · NeurIPS 2025 · Sections 6 and 7, p. 10.

[Original infinite-class extension question · March 2025 preprint, Section 8, p. 20](<https://arxiv.org/pdf/2503.04010v1#page=20>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-362) · [All questions](../../../README.md)
