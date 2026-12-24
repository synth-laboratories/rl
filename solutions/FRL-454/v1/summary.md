# Do TD-learned features converge to the leading transition subspace?

**No.** Even when the transition matrix is real-diagonalizable with a strict spectral gap and the exact least-squares TD head is invertible everywhere, the continuous-time feature ODE of [FRL-454](../../../questions/FRL-454/v1) can converge to a **non-leading** invariant subspace from a positive-measure open set of initializations.

We construct a three-state Markov chain ($n = 3$, $d = 2$, $\gamma = 4/5$) whose transition matrix has distinct real eigenvalues $1 > 19/20 > 0$. Along every trajectory, the feature Gram matrix $\Phi(t)^T \Phi(t)$ is conserved, so solutions exist globally and never lose rank. Yet an explicit nonempty open neighborhood $\mathcal{U} \subset \mathbb{R}^{3\times 2}$ of the orthonormal frame $[e_1, e_2]$ — spanning the non-leading eigenspace $V$ for eigenvalues $\{19/20, 0\}$ — is positively invariant and exponentially attracted to $V$. Every trajectory starting in $\mathcal{U}$ remains at Euclidean operator-norm distance $\sqrt{761/762} \approx 0.9993$ from the leading eigenspace $U$.

## Why a non-leading subspace can attract

Two features of the exact LSTD update interact only when the transition matrix is non-normal ($P \ne P^T$) and the feature dimension is at least $d = 2$:

1. **LSTD preconditioning bends the flow.** On orthonormal frames ($Q^T Q = I_d$), the standard Oja flow moves along $-(I_n - Q Q^T) L Q$, which always repels non-leading invariant subspaces whenever a spectral gap exists. The exact LSTD head multiplies on the right by the state-dependent factor $(Q^T L Q)^{-1}(Q^T L Q)^{-T}$. At a $2$-dimensional non-leading invariant subspace $V$ with Schur coupling $\alpha$, this preconditioning adds a negative term $-\mu_1 \alpha^2 / (\mu_2^2 \mu_3^2)$ to the trace of the normal linearization. When $P$ is sufficiently non-normal, both normal eigenvalues cross into the left half-plane while their product stays positive, turning $V$ into an attracting spiral.
2. **Stability depends on the conserved Gram matrix.** Because $\Phi(t)^T \Phi(t) = M_0$ is an invariant of motion, different bases of the *same* subspace $V$ experience different normal Jacobians. That resolves the apparent tension with Theorem 1 of Le Lan et al. (2023):

| Basis of the same non-leading subspace $V = \operatorname{span}(e_1, e_2)$ | Conserved Gram matrix $M_0 = \Phi^T \Phi$ | Normal Jacobian eigenvalues | Local stability |
| --- | --- | --- | --- |
| Eigenvector basis $[v_3, v_2 / 20]$ (Le Lan et al., Theorem 1) | $\begin{pmatrix} 1 & 1 \\ 1 & 761/400 \end{pmatrix}$ | $+1.4484,\; +0.1889$ | Unstable (repelling) |
| Orthonormal basis $[e_1, e_2]$ | $I_2$ | $-0.2426 \pm 0.4337\,i$ | Exponentially attracting |

[Lean](lean/Solution.lean) verifies the $(3, 2)$ model, Assumption 1, Gram conservation, global rank-preserving existence, positive 6D Lebesgue measure of $\mathcal{U}$, exponential Lyapunov decay to $V$, and non-convergence to $U$; see the [scope review](review/scope.md). The [literature audit](review/literature.md) records no prior resolution through December 22, 2026. The [manuscript](manuscript.md) additionally proves that $d = 1$ always converges (making $(3, 2)$ strictly minimal), demonstrates persistence for strictly positive ergodic chains $P_\varepsilon$, and derives an exact discount-factor stability threshold $\gamma_* \approx 0.5919$.
