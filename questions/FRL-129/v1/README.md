# Can one noisy record identify an explosive system’s input response?

FRL-129 · Revision 1 · Open question · Posed 12 Sept 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-129.html)

Partial observability › System identification · Unstable linear dynamics · Finite-sample identification

A hidden system can amplify its motion and its noise at the same time. What must be true of that system to learn its response to inputs from a single record?

## Formulation

An unknown linear plant has known finite state dimension d, x_{t+1}=Ax_t+Bu_t+w_t and y_t=Cx_t+v_t, starting from zero. At least one pole of the input-to-output transfer has modulus greater than one. The learner observes one sequence of inputs and outputs with no resets or output feedback. The inputs are i.i.d. standard Gaussian. The process and measurement noises are independent centered Gaussian white noises with positive definite covariances, independent of the inputs. For a supplied fixed m≥2d, the target is the first m deterministic response coefficients G_j=CA^jB.

$$
\Pr\!\left[\max_{0\le j<m}\|\widehat G_j-CA^jB\|_{\rm op}\le\varepsilon\right]\ge 1-\delta
$$

Which conditions on this class allow one estimator to satisfy the bound for every system, every positive ε and every δ in (0,1) at all sufficiently large record lengths? The threshold may depend on the true system, ε and δ. The finite-prefix error and Gaussian experiment specify a reading of the authors’ identification question.

## What the evidence establishes

- **Sarkar et al. · Jan 2021** · [Theorem 5.1, p. 11](<https://www.jmlr.org/papers/volume22/19-725/19-725.pdf#page=11>) — For a stable plant, a single noisy trajectory suffices to estimate finite Hankel blocks even when the hidden dimension is unknown.
- **Zheng & Li · 8 Nov 2020** · [Theorem 3.1, p. 6](<https://arxiv.org/pdf/2009.00739v3#page=6>) — With independent restarted trajectories, least squares estimates forward input responses even for an explosive plant. The bound captures the amplification of process noise.
- **Zhang et al. · Dec 2025** · [Theorem 5.3 and Assumptions 5.1–5.2, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2025/file/d242dafdb2c5407ae420bc54c9325fdf-Paper-Conference.pdf#page=8>) — A controller can stabilize some partially observed systems after estimating just the unstable component from multiple independent rollouts. The theorem assumes a robustness condition on the unlearned stable part.
- **Al-Tawaha et al. · 23 May 2026** · [Theorem 3.2, with Assumption 2.1 on p. 3, p. 8](<https://arxiv.org/pdf/2605.24393v1#page=8>) — With one trajectory collected under unknown stabilizing feedback and known injected excitation, a finite-sample bound controls two-sided Laurent coefficients under instrument and concentration conditions.

The only observations are noisy outputs and independently generated inputs. The target is the forward response to inputs.

## Source

Anastasios Tsiamis, Ingvar Ziemann, Nikolai Matni, George J. Pappas · [Statistical Learning Theory for Control: A Finite-Sample Perspective](<https://georgejpappas.org/papers/J149.pdf#page=17>) · IEEE Control Systems 43(6), 2023 · Open Problem 3, Partially Observed Systems, printed p. 82, p. 17.

[Original formulation · September 2022 preprint, p. 14](<https://arxiv.org/pdf/2209.05423v1#page=14>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-129) · [All questions](../../../README.md)
