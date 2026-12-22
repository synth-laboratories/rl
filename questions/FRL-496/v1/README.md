# Can double oracle be slow on game trees even with the best tie-breaking?

FRL-496 · Revision 1 · Open question · Posed 10 May 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-496.html)

Optimization › Game-theoretic learning · Finite zero-sum game trees · Best tie-breaking outer iteration lower bound

Even if each player needs just two pure policies at equilibrium, could adding a best response each round take exponentially many rounds for every way of breaking ties?

## Formulation

In a finite two-player zero-sum stochastic game, each player observes a deterministic signal of the current nonterminal state and simultaneously chooses from a fixed finite nonempty action set. Only the terminal state pays, with opposite rational payoffs in [−1,1]. Each player maximizes expected payoff. Initial and transition laws are rational. Connect a chance root to each positive-mass initial state. For every joint action at each nonterminal state, draw one edge per positive-probability successor. Require the reachable multigraph to be a directed rooted tree, counting parallel edges separately. A pure policy maps the player’s observation history to an action, with arbitrary defaults on impossible histories. Each player independently draws one such policy from its mixture at the start. For each k require a game Gₖ with O(k) states, uniformly bounded action-set sizes, explicit rational game description of length bounded by a fixed polynomial in k, and an exact Nash equilibrium supported on at most two pure policies per player. Choose one specified pure initial policy for each player in each game. At every round of ordinary double oracle, select any exact mixed equilibrium of the normal form restricted to the current populations, then calculate an arbitrary exact pure best response in the full game for each player. Stop if neither player's unilateral improvement over its current equilibrium payoff exceeds ε. Otherwise admit both response policies and retain all previously admitted policies. Let τ be the first successful solving round, counting the initial call as round 1. All legal selections may use the entire game and past choices.

$$
\exists c,c'>0,\ (G_k,\pi^0_{1,k},\pi^0_{2,k})_{k\ge1}\quad\inf_{\mathrm{legal\ choices}}\tau_{c'/k}(G_k;\pi^0_{1,k},\pi^0_{2,k})\ge 2^{ck}\quad\text{for all sufficiently large }k
$$

Does such a family and choice of starting policies exist? The same starting pair in each game must work for every legal restricted-equilibrium and best-response selection, including selections that help the solver. This takes the tree-form branch of the authors’ question. The compactness, support, accuracy and action-count restrictions are editorial choices matched to their Theorem 3.5, and the initial policies are chosen by the lower-bound construction.

## What the evidence establishes

- **Zhang & Sandholm · Aug 2024** · [Theorem 3.5, p. 6](<https://ijcai.org/proceedings/2024/0336.pdf#page=6>) — At inverse-linear accuracy, a zero-sum fully observable tree-form game with O(k) states and equilibrium support two can take exponentially many rounds when initial strategies and tie selections are adversarial.
- **Zhang & Sandholm · Aug 2024** · [Theorems 3.2–3.3, pp. 3–4, and Table 1, p. 3](<https://ijcai.org/proceedings/2024/0336.pdf#page=3>) — For uniformly random starting policies, the authors establish exponential expected rounds in compact non-tree games with a pure equilibrium. The partially observed example has unique restricted equilibria and best responses along the run. The fully observed example requires adversarial best-response selection.
- **McAleer et al. · Dec 2021** · [Propositions 2–3, p. 6](<https://papers.nips.cc/paper/2021/file/c2e06e9a80370952f6ec5463c77cbace-Paper.pdf#page=6>) — Adding information-state actions in an extensive-form restricted game can avoid the large worst-case iteration count of normal-form double oracle. This changes the population expansion rule.
- **Dziwoki & Horčík · 14 Mar 2026** · [Theorems 6–7, pp. 5–6, p. 5](<https://ojs.aaai.org/index.php/AAAI/article/download/38731/42693#page=5>) — The authors report logarithmic expected rounds for perturbed responses on two specific bigger-number matrix families, with the response and restricted-equilibrium selections analyzed there. These perturbations alter the algorithm.

The reachable multigraph with its initial chance root is a genuine tree. Arbitrary state-graph merges, exponentially large unfoldings of compact DAGs, approximate responses, random utility perturbations and information-state-action expansion change the model. A related question concerns a randomized ordinary solver on fully observable games which need not be trees.

## Source

Brian Hu Zhang, Tuomas Sandholm · [Exponential Lower Bounds on the Double Oracle Algorithm in Zero-Sum Games](<https://ijcai.org/proceedings/2024/0336.pdf#page=7>) · IJCAI 2024 · Section 5, first question, tree-form case, with Table 1 p. 4 and Theorem 3.5 p. 6, p. 7.

[Original formulation · May 2024 preprint, p. 7](<https://arxiv.org/pdf/2405.06797v1#page=7>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-496) · [All questions](../../../README.md)
