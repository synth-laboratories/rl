# When does softmax policy gradient find the best action?

FRL-049 · Revision 1 · Open question · Posed Dec 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-049.html)

Optimization › Policy gradient · Linear action scores · Global convergence

Two actions can share features, so raising the score of one can raise the score of the other. Which feature and reward pairs make exact gradient ascent converge to the best action from every starting point?

## Formulation

There are K actions with distinct expected rewards r and a fixed K by d feature matrix X. At parameters θ, the action probabilities are softmax of Xθ. Write J(θ) for the resulting expected reward. At every step, add η times the exact gradient of J to θ. Use a constant positive step size.

$$
J(\theta)=r^\top\mathrm{softmax}(X\theta),\qquad \lim_{t\to\infty}J(\theta_t)=\max_i r_i
$$

Give necessary and sufficient conditions on X and r for this limit from every finite initialization. For precision, require it for every sufficiently small constant step size, with a threshold that can depend on X and r. The criterion should be stated in terms of the instance, without running the iteration.

## What the evidence establishes

- **Mei et al. · Dec 2023** · [Algorithm 1, p. 3](<https://proceedings.neurips.cc/paper_files/paper/2023/file/61c00c07e6d27285e4b952e96cc65666-Paper-Conference.pdf#page=3>) — The update uses the exact gradient of the expected reward. Algorithm 2 preconditions the gradient and defines a different iteration.
- **Lin et al. · 1 Oct 2026** · [Lemma 3 and equation 5, p. 8](<https://arxiv.org/pdf/2505.03155v2#page=8>) — If the features can rank all actions by reward, an explicit step bound gives increasing value and convergence to some action. This need not be the best one.
- **Lin et al. · 1 Oct 2026** · [Theorem 4, p. 10](<https://arxiv.org/pdf/2505.03155v2#page=10>) — For three actions, a positive inner product between two feature differences suffices together with reward ordering.
- **Lin et al. · 1 Oct 2026** · [Theorem 6, p. 12](<https://arxiv.org/pdf/2505.03155v2#page=12>) — With more actions, related inequalities on feature differences and reward ordering suffice for global convergence.
- **Lin et al. · 1 Oct 2026** · [Remark 7 and Example 6 on p. 35, p. 13](<https://arxiv.org/pdf/2505.03155v2#page=13>) — Lin and coauthors report a counterexample to the original Theorem 1. They strengthen its geometric assumption.
- **Lin et al. · 1 Oct 2026** · [Appendix B.1, discussion of necessity, p. 31](<https://arxiv.org/pdf/2505.03155v2#page=31>) — Dropping a hypothesis can allow a bad example. That leaves open which individual instances still converge when that hypothesis fails.

The target is the highest action reward, even if the scores cannot express a policy that approaches it. The question concerns convergence in value. The parameters need not have a finite limit. Sampling noise, entropy regularization and natural gradients would change the problem.

## Source

Jincheng Mei, Bo Dai, Alekh Agarwal, Mohammad Ghavamzadeh, Csaba Szepesvári, Dale Schuurmans · [Ordering-based Conditions for Global Convergence of Policy Gradient Methods](<https://proceedings.neurips.cc/paper_files/paper/2023/file/61c00c07e6d27285e4b952e96cc65666-Paper-Conference.pdf#page=10>) · NeurIPS 2023 · Section 7, first open direction, p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-049) · [All questions](../../../README.md)
