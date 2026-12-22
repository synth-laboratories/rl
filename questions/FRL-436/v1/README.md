# Can single-goal contrastive RL reach a goal after polynomially many steps?

FRL-436 · Revision 1 · Open question · Posed 15 Oct 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-436.html)

Exploration › Emergent exploration · Deterministic tabular goal-reaching · Steps to first goal

A contrastive learner can explore by repeatedly attempting a single difficult goal. Its tabular version can learn a preference for unvisited states without external exploration rewards.

## Formulation

Use deterministic transitions f on finite state set S and action set A. Episodes have H steps and reset to a fixed start. Given a reachable goal g within H steps, maintain unit vectors ψ(s)∈ℝᵈ, initializing ψ(g) by normalized standard Gaussian and other vectors by normalizing ψ(g)+0.1 independent standard Gaussian noise. The action distribution is proportional to exp(ψ(f(s,a))·ψ(g)/τ). Keep the most recent R complete training trajectories (including the initial state as well as each subsequent state). Every U episodes, if at least two exist, sample a batch of B trajectories independently with replacement, draw a uniform anchor time i in 0,…,H−1, and a future time j≥i with probability proportional to γ^(j−i) up to H. Take a gradient step of size η on the summed backward InfoNCE loss for the tied state embeddings, using batch anchors as negatives for each positive future, then renormalize each nonzero row. No other exploration or planning is allowed.

$$
\Pr\!\left(\inf\{t\ge0:S_t=g\}\le\operatorname{poly}(|S|,|A|,H)\right)\ge 2/3
$$

Do a universal polynomial bound and a schedule of dimension d, temperature τ, stepsize η, replay capacity R, update interval U, batch B and discount γ∈(0,1), chosen only from the state and action counts and H, give this bound for every such environment? Count primitive steps along training trajectories, with the one-step transition map used only to compute action scores as in the authors’ tabular model. The first-visit criterion, fixed confidence and exact unit normalization make the authors’ polynomial sample-complexity question concrete. State-pair replay and the tied update follow their tabular implementation.

## What the evidence establishes

- **Liu et al. · 11 Aug 2024** · [Algorithm 1 and Section 4.1, p. 5](<https://arxiv.org/pdf/2408.05804v1#page=5>) — The original single-goal method achieves first successes in difficult robotic and navigation tests while collecting data toward one fixed commanded goal.
- **Eysenbach et al. · Dec 2022** · [Lemma 4.2, p. 6](<https://proceedings.neurips.cc/paper/2022/file/e7663e974c4ee7a2b475a4775201ce1f-Paper-Conference.pdf#page=6>) — An ideal tabular Bayes-optimal critic gives an approximate one-step policy improvement guarantee when trajectories are filtered to control goal relabeling. This does not yield an online exploration bound.
- **Bastankhah et al. · Apr 2026** · [Theorem 2, detailed in Appendix B, p. 6](<https://proceedings.iclr.cc/paper_files/paper/2026/file/cbaffeeda13dbd8bf9489feb3f198ff4-Paper-Conference.pdf#page=6>) — A fixed-dataset analysis in a simplified embedding regime predicts removal of the shared goal component in unsuccessful regions. It does not bound steps in an adapting, online replay process.
- **Bastankhah et al. · Apr 2026** · [Section 5.1 and Figure 3, p. 8](<https://proceedings.iclr.cc/paper_files/paper/2026/file/cbaffeeda13dbd8bf9489feb3f198ff4-Paper-Conference.pdf#page=8>) — Experiments with tabular vectors show changing correlations between visitation and goal similarity before and after goal discovery. Replacing the vectors with a table of scalar pair scores slows exploration.

This asks about the single-goal replay update and softmax collector with one-step model access. Explicit optimism bonuses, graph search, changing commanded goals or knowing a successful trajectory change the procedure.

## Source

Mahsa Bastankhah, Grace Liu, Dilip Arumugam, Thomas L. Griffiths, Benjamin Eysenbach · [Demystifying the Mechanisms Behind Emergent Exploration in Goal-conditioned RL](<https://proceedings.iclr.cc/paper_files/paper/2026/file/cbaffeeda13dbd8bf9489feb3f198ff4-Paper-Conference.pdf#page=10>) · ICLR 2026 · Section 6.1, Limitations, p. 10.

[Original formulation · October 2025 preprint, p. 9](<https://arxiv.org/pdf/2510.14129v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-436) · [All questions](../../../README.md)
