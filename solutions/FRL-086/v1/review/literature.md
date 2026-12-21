# Earlier results and the scope of the contribution

**No claim of priority.** We found the same objective and stationary equation in older signal-processing work, earlier examples of nonoptimal local solutions and substantial results for one action. The contribution submitted here is the joint criterion for arbitrary feature dimension and several commuting action matrices. It shows that every non-invariant stationary space is unstable. The criterion accounts for repeated joint profiles and vanishing margins between different profiles.

## The research question

[Khetarpal et al., June 2024 preprint, Appendix D.2](https://arxiv.org/pdf/2406.02035v1#page=17) discuss critical points and convergence. The [AISTATS 2025 paper](https://proceedings.mlr.press/v258/khetarpal25a.html) gives the population objective, monotonicity and a globally maximizing choice in Lemma 4 and Theorem 2. Appendix E.2 raises stability of suboptimal critical points across several objectives. FrontierRL selected the action-conditioned one, fixed the column-space Lyapunov convention and recorded the hypotheses before this submission.

[Bagatella et al., TD-JEPA, Appendix C.2](https://proceedings.iclr.cc/paper_files/paper/2026/file/3d158f054ff0cb83397367234899db07-Paper-Conference.pdf#page=21) give a related multi-kernel representation objective and recover the known global optimizer when contexts index actions. The question here asks which worse spaces can persist.

## The objective has a longer history

- [Kawanabe, ICANN 2005](https://link.springer.com/chapter/10.1007/11550907_25), Equations 6 and 7 on printed page 154, uses symmetric cumulant slices and the same sum of squared compressions with the transposed frame convention. The constrained stationary equation already appears there.
- [Kawanabe and Theis, ICA 2006](https://link.springer.com/chapter/10.1007/11679363_20), Section 3.2, Equations 8–11, and their [journal article](https://doi.org/10.1016/j.sigpro.2007.01.033) study joint low-rank approximation. The ICA theorem gives global recovery in a model whose slices vanish outside a common signal block.
- [Wang, Banerjee and Boley, KDD 2011](https://www-users.cse.umn.edu/~boley/publications/papers/KDD11.pdf#page=2), Lemma 1 and Equations 2–4, eliminate the covariance cores to obtain the same shared-subspace objective. Proposition 2 concerns a diagonal compression at a solution. [Figure 7](https://www-users.cse.umn.edu/~boley/publications/papers/KDD11.pdf#page=8) already illustrates a local trap in covariance approximation. Existence of a bad optimum alone would be an inadequate novelty claim.
- [Seghouane and Saad, Section 3.2](https://arxiv.org/pdf/2409.02005v1#page=9) give the squared-compression functional for general real symmetric inputs. Equation 3.15 separates energy and the invariance residual. The next objective, Equation 3.16, changes the targeting term.

## Closest stability comparisons

[Voelcker et al., Proposition 1 and Appendix D](https://rlj.cs.umass.edu/2024/papers/RLJ_RLC_2024_197.pdf#page=23) study a single transition operator and give instability results under additional spectral assumptions. [Senge, LAIF, Section 10.37.5](https://arxiv.org/pdf/2612.01141v1#page=156) and the [archived convergence project](https://github.com/ssenge/LAIF/blob/b30c3de3e63d740212806207e9f5c686e6dde484/laif/self-predictive-rl-convergence/README.md) go further in the signed one-matrix setting. Their Theorem 3 treats invariant subspaces with nonsingular compression, including multiplicities. The project also gives a formal one-plane score identity. For several actions, each direction carries a vector of multipliers and it is their joint inner product that determines the sign. Even positive semidefinite actions can give a worse stable choice.

[Ayral et al., Propositions 1 and 6](https://arxiv.org/pdf/2603.17080v2#page=9) give a closely related projector Hessian and global analysis for a linear term plus one quadratic compression term. For rank one, squaring coordinates leads to quadratic optimization on the simplex. [Bomze and Palagi](https://doi.org/10.1007/s10898-004-2701-z) and [Still and Ahmed, Lemma 3](https://ris.utwente.nl/ws/files/5090726/memo2034.pdf#page=6) explain relevant local-optimality tests. For a whole subspace, the retained directions must remain mutually orthogonal.

## Search limits

The December 2026 review covered the authors and citations, joint low-rank approximation, common component analysis, symmetric matrix compression, Grassmann optimization, joint diagonalization, successor prediction, public model-generated answers and formal proofs. We found no prior result giving the entire stated test for the summed flow. Terminology varies across fields, and the search can miss an equivalent result. A correction should identify the source and compare its input class, multiplicity assumptions, stability definition and conclusion with the [formal target](../lean/Solution.lean#L7084-L7112).
