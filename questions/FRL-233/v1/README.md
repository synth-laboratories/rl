# Can a controller designed from sampled sensors achieve near-optimal average cost?

FRL-233 · Revision 1 · Open question · Posed 20 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-233.html)

Partial observability › Sampled partial sensing · Controlled diffusion · Average-cost gap

A controller can be designed for a model that reads its sensor at discrete times. If those reads become more frequent, does the controller approach the best long-run average cost of the continuous system?

## Formulation

Take a known partially observed controlled diffusion on Euclidean space from state x, with compact controls. The bounded, jointly continuous drift is globally Lipschitz in state uniformly over controls. State noise has a bounded, globally Lipschitz, uniformly nondegenerate state-dependent coefficient. The sensor has bounded Lipschitz drift in the hidden state and independent Brownian noise. Running cost is bounded, continuous and uniformly Lipschitz in state. At mesh h, use Euler–Maruyama recursions (18)–(19). The stage cost is the expected running cost over one interval under constant action, starting from the model’s current state, divided by h. When deployed, the same policy observes only true sensor samples and holds each action until the next sample.

$$
J^{\rm EM}_{{\rm av},h}(x,\gamma_h)-\inf_\gamma J^{\rm EM}_{{\rm av},h}(x,\gamma)\to0,\qquad J_{\rm av}(x,\gamma_h)-J_{\rm av}^*(x)\to 0\quad(h\downarrow0)
$$

Can one select policies γₕ that meet both limits for every such diffusion and initial state? Average cost takes the limit superior of expected time averages. The model optimum ranges over policies using its sampled signals. The true optimum uses the paper’s continuous-observation wide-sense class, with relaxed controls and nonanticipation under the reference law. These mesh-model and optimization conventions specify one version of the authors’ question.

## What the evidence establishes

- **Demirci et al. · 20 Oct 2026** · [Theorem 6, p. 14](<https://arxiv.org/pdf/2610.28377v1#page=14>) — A policy from the same time discretization approaches optimality for infinite-horizon discounted cost as the mesh shrinks.
- **Bayraktar et al. · 13 Mar 2026** · [Theorem 9, Section 3.4.2 on p. 21 and Section 4.2 on p. 22, p. 19](<https://arxiv.org/pdf/2603.13155v1#page=19>) — For fully observed diffusion control with Lyapunov stability, the authors obtain near-optimal ergodic policies through vanishing discount. Their direct average-cost finite approximation discussion distinguishes convergence of values from near-optimality of deployed policies.
- **Demirci et al. · 30 Jul 2024** · [Theorem 3.4 and Section 3.2, p. 16](<https://arxiv.org/pdf/2312.14111v3#page=16>) — For an already discrete-time POMDP, filter regularity lets near-optimal discounted policies yield near-optimal average cost. The time grid is fixed.
- **Pradhan & Rathia · 8 Jul 2026** · [Theorem 5.3, with the discrete-time Theorem 6.3 on p. 24, p. 17](<https://arxiv.org/pdf/2607.07896v1#page=17>) — For a fully observed state and regime with Lyapunov stability, stationary feedback that is piecewise constant in the state can achieve near-optimal ergodic cost. The separate Euler value-convergence theorem is finite horizon.

Allowing the deployed controller to see the hidden state gives a stronger feedback model.

## Source

Yunus Emre Demirci, Somnath Pradhan, Serdar Yüksel · [Near Optimal Finite Model POMDP Approximation of Controlled Diffusion with Partial Information](<https://arxiv.org/pdf/2610.28377v1#page=14>) · arXiv 2610.28377v1 · Remark 1 immediately after Theorem 6, p. 14.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-233) · [All questions](../../../README.md)
