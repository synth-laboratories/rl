# Can hindsight training stay near optimal when deterministic moves become slightly noisy?

FRL-275 · Revision 1 · Open question · Posed 8 Feb 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-275.html)

Optimization › Hindsight training dynamics · Finite goal-reaching MDPs · Limiting optimal-action mass

Hindsight training can use the goal a rollout reached as a new label. Štrupl and colleagues ask whether a little transition noise can make the eventual policy put substantial weight on actions that were suboptimal in the deterministic environment.

## Formulation

Take a finite MDP with transition law P, a fixed goal label for each state and a finite maximum horizon. A reset draws a command x=(s,h,g) from a fixed distribution with h positive, and gives success if the label after exactly h actions is g. Fix a fully supported tabular policy for the initial iterate, common to all P. Each population update uses all contiguous nonempty segments of the current policy's rollouts, with weights proportional to their expected occurrence counts. At x the new policy is the distribution of first actions conditional on a segment starting at s, lasting h steps and ending with label g. Use a uniform action distribution when that event has probability zero. Vary only P about a deterministic reference P0, and let L(P) be the set of accumulation points of the policy iterates.

$$
\lim_{P\to P_0}\ \inf_{\pi\in L(P)}\pi\bigl(O_{P_0}(x)\mid x\bigr)=1
$$

Does this hold for every such environment, fixed initialization and critical command x? At P0, x is critical when the initial policy visits the command with positive probability and the separate segment conditioning event has positive probability. O contains all actions that can start an optimal policy for x at P0. The transition laws converge in the maximum one-norm over state-action pairs. The formula groups tied actions and takes the long-run limit for each P before reducing the noise.

## What the evidence establishes

- **Štrupl et al. · 11 Nov 2025** · [Section 7, Theorem 25 and Theorem 31 on p. 64, p. 49](<https://arxiv.org/pdf/2502.05672v2#page=49>) — The limit holds if the reset distribution covers every critical command. It also holds if each critical command has just one optimal action.
- **Štrupl et al. · 11 Nov 2025** · [Section 6.2, Theorem 16, p. 34](<https://arxiv.org/pdf/2502.05672v2#page=34>) — The optimal-action mass is continuous at deterministic kernels after each fixed positive number of updates, without reset coverage or uniqueness. The theorem fixes the iteration count before varying the transition law.
- **Štrupl et al. · 11 Nov 2025** · [Section 8, Theorem 34, p. 73](<https://arxiv.org/pdf/2502.05672v2#page=73>) — Mixing each update with a fixed positive share ε of uniform action choice gives continuity without either assumption. The reference optimal-action mass is 1−ε(1−|O|/|A|).
- **Štrupl et al. · 13 May 2022** · [Sections 4–5, Lemma 4.1 and following example, p. 4](<https://arxiv.org/pdf/2205.06595v1#page=4>) — At a fixed stochastic kernel, the same idealized update can fail to distinguish goals enough to approach an optimal policy. This result gives nonoptimality at nonzero noise without determining how the gap behaves as the noise vanishes.

A guarantee for every fixed iteration or convergence to one particular policy would answer a different question.

## Source

Miroslav Štrupl, Oleg Szehr, Francesco Faccio, Dylan R. Ashley, Rupesh Kumar Srivastava, Jürgen Schmidhuber · [On the Convergence and Stability of Upside-Down Reinforcement Learning, Goal-Conditioned Supervised Learning, and Online Decision Transformers](<https://arxiv.org/pdf/2502.05672v2#page=84>) · arXiv 2502.05672v2 · Section 10.2, relative continuity beyond the special cases of Theorems 25 and 31, p. 84.

[Original formulation · February 2025 preprint, p. 84](<https://arxiv.org/pdf/2502.05672v1#page=84>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-275) · [All questions](../../../README.md)
