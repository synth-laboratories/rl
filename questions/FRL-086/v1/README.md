# Which predictive features can remain stable despite being suboptimal?

FRL-086 · Revision 1 · Open question · Posed 4 Jun 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-086.html)

Representation learning › Predictive representation learning · Finite Markov dynamics · Lyapunov stability

A learner builds a few features by predicting how each action changes them. The best features for this objective are known, but a stable representation with a worse score could keep the learner from finding them.

## Formulation

Take n finite states and a finite action set A. For each action a, let T_a be its symmetric Markov transition matrix. All the matrices share an orthonormal eigenbasis. The data law is uniform over states and actions. A linear encoder is an n-by-k matrix Φ with orthonormal columns, where k is positive and smaller than n. Each action's linear prediction head is always at its exact least-squares optimum ΦᵀT_aΦ. Use the population stop-gradient representation flow in Equation 27, rescaling time by its positive constant. Write f(Φ) for the average across actions of the squared Frobenius norm of ΦᵀT_aΦ. Let f_max be its maximum over all orthonormal k-column encoders.

$$
\dot\Phi=(I-\Phi\Phi^\top)\sum_{a\in A} T_a\Phi(\Phi^\top T_a\Phi),\qquad \dot\Phi=0,\quad f(\Phi)<f_{\max}
$$

Which stationary representations with score below the global maximum are locally stable? Use Lyapunov stability of the column space as an editorial convention, with perturbations measured by the Frobenius distance between orthogonal projectors. The action kernels can differ and their eigenvalues can have either sign or repeat. The question selects the action-conditioned flow from the three flows considered by the authors.

## What the evidence establishes

- **Khetarpal et al. · May 2025** · [Lemma 4 and Theorem 2, p. 4](<https://raw.githubusercontent.com/mlresearch/v258/main/assets/khetarpal25a/khetarpal25a.pdf#page=4>) — The score is nondecreasing along the exact flow. Eigenvectors associated with the largest eigenvalues of the average squared transition matrix give a maximizing representation.
- **Voelcker et al. · Aug 2024** · [Proposition 1 and Appendix D, p. 6](<https://rlj.cs.umass.edu/2024/papers/RLJ_RLC_2024_197.pdf#page=6>) — For one real-diagonalizable transition matrix with positive eigenvalues, invariant subspaces outside the leading eigenspaces are unstable under the stated conditions.
- **Bagatella et al. · Apr 2026** · [Appendix C.2, Theorem 5 and discussion, p. 21](<https://proceedings.iclr.cc/paper_files/paper/2026/file/3d158f054ff0cb83397367234899db07-Paper-Conference.pdf#page=21>) — A related flow decreases a loss for approximating several successor measures. The same appendix recovers the global score maximization result for the action-conditioned objective.
- **Senge · 1 Dec 2026** · [Section 10.37.5, continued on p. 157, p. 156](<https://arxiv.org/pdf/2612.01141v1#page=156>) — For a single symmetric transition matrix, this report derives sign conservation for the predictor and gives a conditional formal result for invariant limits. The classification uses a single predictor.

A guarantee of convergence from random initialization would be a separate question about the same population flow.

## Source

Khimya Khetarpal, Zhaohan Daniel Guo, Bernardo Avila Pires, Yunhao Tang, Clare Lyle, Mark Rowland, Nicolas Heess, Diana L Borsa, Arthur Guez, Will Dabney · [A Unifying Framework for Action-Conditional Self-Predictive Reinforcement Learning](<https://raw.githubusercontent.com/mlresearch/v258/main/assets/khetarpal25a/khetarpal25a.pdf#page=20>) · AISTATS 2025, PMLR 258 · Appendix E.2, On convergence, with Equation 27 on p. 22, p. 20.

[Original formulation · 4 June 2024 preprint, p. 17](<https://arxiv.org/pdf/2406.02035v1#page=17>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-086) · [All questions](../../../README.md)
