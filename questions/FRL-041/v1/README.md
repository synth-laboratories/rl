# When is a fading memory enough to predict future rewards?

FRL-041 · Revision 1 · Open question · Posed Jul 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-041.html)

Partial observability › Memory traces · Hidden Markov model · Prediction error

Two paths through a maze can look almost identical now but call for different predictions because of a cue many steps ago. Can the environment tell us whether one exponentially weighted memory will preserve that cue?

## Formulation

Fix the policy. A finite hidden Markov chain generates one-hot observations y and a bounded reward r determined by the observation. Consider a stationary history through time zero. The target is the conditional mean of the discounted sum of rewards starting at the next observation, given the entire history. The predictor sees only the vector below.

$$
z_\lambda=(1-\lambda)\sum_{k=0}^{\infty}\lambda^k y_{-k},\qquad 0\le\lambda<1
$$

Which conditions on the transition and emission probabilities characterize exact prediction by a Lipschitz function of this trace? For fixed decay λ, discount, reward and Lipschitz bound L, exact prediction means attaining the same population squared error as the full history.

## What the evidence establishes

- **Eberhard et al. · Jul 2025** · [Theorems 5.5 and 5.6, p. 6](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/eberhard25a/eberhard25a.pdf#page=6>) — For decay below one half a sufficiently sensitive readout can match a fixed observation window. Conversely a long enough window can approximate a Lipschitz readout.
- **Eberhard et al. · Jul 2025** · [Theorem 5.8, p. 7](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/eberhard25a/eberhard25a.pdf#page=7>) — In a T-maze family an accurate trace predictor can have much lower function-class complexity than a window predictor.
- **Zhao et al. · Jul 2026** · [Theorem 4.4, p. 4](<https://raw.githubusercontent.com/mlresearch/v306/main/assets/zhao26j/zhao26j.pdf#page=4>) — Deterministic hidden dynamics admit a structured linear recurrence for belief logits. Its transition matrix can move information among coordinates.

A trace might encode an entire history but put two histories with different expected returns arbitrarily close together. A predictor with bounded sensitivity must respect distances. Irreducible randomness in future rewards is allowed.

## Source

Onno Eberhard, Michael Muehlebach, Claire Vernade · [Partially Observable Reinforcement Learning with Memory Traces](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/eberhard25a/eberhard25a.pdf#page=9>) · ICML 2025 · PMLR 267 · Section 7, final paragraph, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-041) · [All questions](../../../README.md)
