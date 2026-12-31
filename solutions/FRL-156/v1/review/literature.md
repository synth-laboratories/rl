# Prior work and limits

Source paper: Letcher, Fellows, Goldie, Richens, Foerster and Richardson, *Inverting the Bellman Equation: From Q-Values to World Models*. We used [arXiv:2606.21173v1](https://arxiv.org/pdf/2606.21173v1), Proposition 8 and Appendix C.5; [v2, 30 December 2026](https://arxiv.org/pdf/2606.21173v2), Proposition 9, Limitations p. 10 and Appendix D.3. Version details and the literature search below come from an AI review of 31 December 2026 (Claude, Anthropic) that compared both versions.

The question was still open in v2: its stochastic, continuous-state results cover unconditional policies only, and the authors leave the extension to future work (Limitations, p. 10; Appendix D.3). The real-line remark gives an obstruction for arbitrary measurable goal-dependent policies with atomic transition laws.

Appendix C.5 exhibits rank deficiency for three states, indicator goals and γ = 1/√2. Its null direction (−√2,1,1) sums to 2−√2, not zero. No nonzero multiple is the difference of two probability rows. That singularity alone therefore does not exhibit two stochastic kernels with the same values. Here distinct normalized rows actually agree in value for Gaussian rewards throughout an open set.

Proposition 8 (v1) / 9 (v2) gives generic finite-state identification from at least |S| Gaussian goals for policies fixed per slot before drawing goals. Our mixing probability instead varies with the realized goal. The proposition also covers optimal policies: under its finite-model hypotheses the optimal-policy case is positive, since an open ball of goals admits a tuple outside the exceptional null set. Our policy at −1 takes L worth 2r₀ instead of H worth 2r₂ > 2r₀.

An outside AI review on 31 December 2026 read three related papers. Batra (arXiv:2608.07301v1, read in full) studies finite discounted MDPs in which only optimal actions are observed, not Q-values. Theorem 3.4 describes exactly which transition kernels give the same optimal actions for every state–action reward; near a strictly positive kernel they form an n(n−1)-dimensional family (Prop. 3.6). Gaussian goal rewards and goal-dependent policies do not occur.

Lin et al. (arXiv:2612.02901v2, §3.3 and §7.2) recover a finite-state transition row from the Q-functions of finitely many tasks. Proposition 2 (p. 12) shows that every row is identified exactly when a rank condition on the task measurements holds; otherwise two distinct probability rows give identical measurements. This is a general finite-task statement. It does not give two kernels that agree for Gaussian goals throughout an open set, and it does not treat a policy that varies with the realized goal.

Gonzalez Laiz & Schneider (arXiv:2610.37588v2) test experimentally whether learned latent world models follow the true dynamics (Definition 1, p. 2; results, §5). The paper contains no identification theorem from Q-values and no result of the present kind.

Non-identification of a kernel from value or decision data is therefore not new in finite models. We found no earlier proof of the present Gaussian, goal-dependent example in the texts read. An earlier author draft reportedly mentioning a goal-conditioned counterexample was unavailable; its relationship to C.5 is unknown. **Priority unestablished.**
