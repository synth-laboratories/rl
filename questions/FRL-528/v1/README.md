# Do particle updates for joint returns approach a stationary set?

FRL-528 · Revision 1 · Open question · Adapted from the formulation of 31 Aug 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-528.html)

Successor representations › Distributional reinforcement learning · Finite Markov reward process with vector-valued cumulants · Almost-sure convergence to a stationary set

Several future rewards can depend on the same events. A critic represents their joint distribution by moving a fixed number of equally weighted points. Do its temporal-difference updates settle?

## Formulation

Fix a finite Markov reward process with transition kernel P, deterministic bounded reward vectors r(x) of dimension at least two and discount γ in (0,1). At each state x keep m ≥ 2 points θᵢ,ₖ(x) with uniform empirical law μ. At iteration k, independently across states given the past, draw one fresh successor X′ from P given x. Let ν be uniform on the m target points r(x)+γθⱼ,ₖ(X′), counting multiplicities. Use the discrepancy L(μ,ν)=2 E h(U,V)−E h(U,U′)−E h(V,V′), where h(u,v)=√(1+‖u−v‖²), U and U′ are drawn from μ, V and V′ are drawn from ν, and all four draws are independent. Evaluate these finite sums exactly. At every state simultaneously subtract 1/(k+1) times the gradient of L with respect to the current points. Hold the target points fixed in differentiation, even for a self-transition. Assume the table iterates remain almost surely bounded.

$$
\operatorname{dist}\!\left(\theta_k,\{\theta:g(\theta)=0\}\right)\longrightarrow0\quad\text{almost surely}
$$

Does the distance tend to zero from every deterministic initial table satisfying the boundedness assumption? Here g(θ) is the expected table of these gradients given the current points, averaging over the sampled successors. Distance is Euclidean in the labelled tables. The set can contain several stationary configurations.

## What the evidence establishes

- **Wiltzer et al. · Dec 2024** · [Theorem 3 and Proposition 1, with Equation (5), p. 5](<https://papers.nips.cc/paper_files/paper/2024/file/b76bec34ef5e0c0ceedff6edfbefc9f5-Paper-Conference.pdf#page=5>) — A dynamic-programming method that resamples particles from the Bellman target has a finite-iteration, high-probability approximation bound for power-distance kernels. It replaces particle locations as a batch, using a different update.
- **Wiltzer et al. · Dec 2024** · [Theorem 6 and Equations (11)–(13), p. 9](<https://papers.nips.cc/paper_files/paper/2024/file/b76bec34ef5e0c0ceedff6edfbefc9f5-Paper-Conference.pdf#page=9>) — The signed-categorical TD algorithm converges almost surely. It holds support points fixed and updates their weights.
- **Rowland et al. · May 2024** · [Theorem 8 and Equation (13), p. 18](<https://jmlr.org/papers/volume25/23-0154/23-0154.pdf#page=18>) — Scalar quantile TD converges almost surely to the set of fixed points of projected Bellman operators. Its update uses the order of scalar returns.
- **Haußmann & Kandemir · 13 Oct 2026** · [Theorem 4, with Lemmas 4–5 on pp. 13–14, p. 4](<https://arxiv.org/pdf/2610.17925v1#page=4>) — A separately trained score field yields an error bound for a reverse-diffusion sampler. The bound for Stein particles pays for their measured discrepancy from that sampler. Its particle transport rule differs from the MMD semi-gradient recursion.
- **Rosenzweig et al. · 2 Aug 2026** · [Theorem 1.5, p. 6](<https://arxiv.org/pdf/2608.01182v1#page=6>) — With a fixed target density, energy kernels, distinct initial points and the stated integrability assumptions, a continuous-time particle flow approaches the critical set. Here the target changes with the particles at other states.

This version tests the authors’ convergence question for a smooth discrepancy, a reciprocal step size and a fixed particle count. The published experiments use Euclidean energy distance and a different step schedule. Convergence to the stationary set would leave the quality of the joint return approximation to be determined.

## Source

Harley Wiltzer, Jesse Farebrother, Arthur Gretton, Mark Rowland · [Foundations of Multivariate Distributional Reinforcement Learning](<https://papers.nips.cc/paper_files/paper/2024/file/b76bec34ef5e0c0ceedff6edfbefc9f5-Paper-Conference.pdf#page=10>) · NeurIPS 2024 proceedings · Section 7, final paragraph, and Section 4, equation (3) on p. 4, p. 10.

[Original formulation · August 2024 preprint, p. 14](<https://arxiv.org/pdf/2409.00328v1#page=14>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-528) · [All questions](../../../README.md)
