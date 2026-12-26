# Target-network stability and clipped projected Bellman dynamics

FRL-828 has a partial answer. Fixed-behavior linear policy evaluation admits exact stability tests in two population models. The clipped projected Bellman equation may have several fixed points, and even a unique fixed point does not guarantee convergence. A common contraction gives a sufficient condition for uniqueness and convergence, including almost-sure convergence with a specified stochastic schedule.

## Linear target networks

Let $C=\Phi^\top D\Phi\succ0$, $B=\gamma\Phi^\top DP_\pi\Phi$, and $M_\eta=(C+\eta I)^{-1}B$, with fixed target and behavior policies. The unprojected two-timescale Polyak ODE is globally exponentially stable exactly when every eigenvalue of $M_\eta$ has real part below $1$. The exact fitted hard-copy map converges geometrically to a unique point exactly when $\rho(M_\eta)<1$. At zero ridge these tests depend only on the feature subspace. The corresponding ridge stability sets have exact polynomial sign tests and can be disconnected.

In one two-state example both stability sets start strictly above ridge $1/5$, and zero ridge is unstable at every finite ratio of target to online time scales in the coupled mean ODE. In another, zero ridge is stable for the Polyak mean ODE while exact hard copies require ridge above $9/10$. A third full-rank example is stable at zero ridge, unstable over an intermediate interval and stable again for large ridge. Baird's state-value example has the same disconnected pattern on its identifiable subspace. Its coupled mean ODE at zero ridge has an imaginary-axis crossing at target-to-online ratio $(-399+\sqrt{155587201})/5978\approx2.0198$.

A common quadratic condition suffices for the unprojected, fixed-behavior linear control ODE. The exact evaluation tests leave the general control threshold and stability with active projections or changing behavior unresolved. [Zhang, Yao and Whiteson, §7](https://arxiv.org/pdf/2101.08862v10)

## Clipped projected Bellman iteration

For $T_r(Q)=\operatorname{clip}_r(\Pi_DH(Q))$, an explicit two-state example with strictly positive rewards has three fixed points and two locally attracting value fixed points with different greedy actions at $s_1$. A one-state example with a unique fixed point has an attracting two-cycle reached by exact iteration from zero. On that same one-state example, the sampled iteration with fixed positive admissible step size and fixed inner length almost surely fails to converge. A separate increasingly accurate schedule can also track the two-cycle with positive probability.

If $\max_{\pi}\gamma\|\Pi_D P_\pi\|_{v,p}<1$ in some positive weighted $\ell_p$ norm, $T_r$ has a unique fixed point. Exact iteration converges geometrically. Under the Markovian assumptions and the [mixing-adjusted step-size and block-length conditions](manuscript.md) of §3, the expected error to this fixed point admits a $\widetilde O(\varepsilon^{-2})$ sample bound for fixed problem constants. A continuing run with decaying inner step sizes and increasing block lengths can converge almost surely. A single-point approximation bound gives zero fixed-point bias under realizability and this contraction, even when Bellman completeness fails. The separate zero-reward example allows a fixed point at the largest possible distance from the realizable optimum $Q^\star=0$. The period-two example has $Q^\star\notin W$. [Chen, Clarke and Maguluri, Appendix D.1](https://arxiv.org/pdf/2203.02628v2#page=20)

## Neural DQN

Existing work gives restricted affirmative finite-sample guarantees for neural DQN with gradient inner updates, realizability, and additional local and sampling assumptions. The linear analysis does not settle what can be guaranteed under broader neural initialization, optimization, and data conditions. [Zhang et al., NeurIPS 2023](https://proceedings.neurips.cc/paper_files/paper/2023/file/2a91de02871011d0090e662ffd6f2328-Paper-Conference.pdf)

[Full argument](manuscript.md) · [Verification scope](review/scope.md) · [Literature](review/literature.md) · [Worked exercise](exercise.md)
