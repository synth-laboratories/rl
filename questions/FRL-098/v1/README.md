# Can random tie-breaking still make double oracle take exponential time?

FRL-098 · Revision 1 · Open question · Posed 10 May 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-098.html)

Optimization › Equilibrium computation · Fully observable stochastic games · Expected oracle rounds

Double oracle starts with a few strategies and repeatedly adds best responses. Can uniform tie-breaking still leave it taking exponentially many rounds in a fully observable game?

## Formulation

Let Gₖ be a finite, acyclic, fully observable two-player zero-sum stochastic game on at most k states, with a pure equilibrium, terminal payoffs in [−1,1], and a common constant bound on the number of actions per player. A pure policy maps observed state sequences to actions. Merge policies of a player if their expected payoffs agree against every pure opponent policy. Start each player with an independent uniform draw of one policy class. Each round solves the restricted game exactly, with a unique equilibrium required on every reached round. Stop when neither player can gain more than ε by deviating. Otherwise, each player independently draws and adds one uniformly random exact best-response class to the opponent’s restricted-equilibrium mixture, using fresh draws each round.

$$
\exists (G_k)_{k\ge1},\,\varepsilon,c>0\quad \mathbb{E}\,\tau_\varepsilon(G_k)\ge 2^{ck}\quad\text{for all sufficiently large }k.
$$

Can this rule take exponentially many rounds on some family at one fixed accuracy ε? The expectation of the round count τ is over initialization and response draws. The payoff quotient, uniform draws, and requirement of unique restricted equilibria specify a narrower editorial reading of the authors’ nonadversarial question.

## What the evidence establishes

- **Zhang & Sandholm · Aug 2024** · [Table 1 and Theorems 3.2–3.3, p. 4](<https://ijcai.org/proceedings/2024/0336.pdf#page=4>) — Exponential iteration lower bounds already hold with hidden states and unique best responses, or with full observation and adversarial best-response choices.
- **Dziwoki & Horčík · 14 Mar 2026** · [Lemmas 4–5 and Theorems 6–7, p. 5](<https://ojs.aaai.org/index.php/AAAI/article/download/38731/42693#page=5>) — The perturbed algorithm finds equilibrium in O(log n) expected rounds on both bigger-number matrices with n pure strategies per player. In the weak example, the specified perturbations select uniformly among the exact ties analyzed in the proof.
- **Murthy et al. · 3 Dec 2026** · [Lemmas 3.1 and 3.3, p. 8](<https://arxiv.org/pdf/2612.05665v1#page=8>) — A different strategy-admission method terminates finitely on matrix games. Its optimal full-information admission policy uses at most the rounds of its double-oracle baseline.

Payoff perturbations that change which responses are optimal, and rules that choose which candidate responses to admit, change the expansion rule.

## Source

Brian Hu Zhang, Tuomas Sandholm · [Exponential Lower Bounds on the Double Oracle Algorithm in Zero-Sum Games](<https://ijcai.org/proceedings/2024/0336.pdf#page=7>) · IJCAI 2024 · Section 5, first question, fully observable case, p. 7.

[Original formulation · May 2024 preprint, p. 7](<https://arxiv.org/pdf/2405.06797v1#page=7>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-098) · [All questions](../../../README.md)
