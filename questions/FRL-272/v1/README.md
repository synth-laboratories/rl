# Can entropy-regularized policy identification pay only a quadratic horizon cost?

FRL-272 · Revision 1 · Conjecture · Posed 14 Mar 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-272.html)

Exploration › Entropy-regularized exploration · Online tabular MDP · Episodes for policy identification

Entropy regularization can make an approximately correct policy much easier to identify. Can a learner retain that advantage while paying only quadratic dependence on episode length and linear dependence on the number of states?

## Formulation

Use a finite episodic Markov decision process with S states, A actions, H stages, a fixed start s₁ and unknown stage-dependent transitions. A deterministic stage reward table taking values in [0,1] is supplied. At each episode the learner chooses a policy using its previous observations and obtains a trajectory from s₁. A Markov policy’s regularized value is its expected total reward plus λ times the expected sum of Shannon entropies of its action distributions at visited states. For positive accuracy ε, failure probability δ∈(0,1) and positive weight λ, return a policy within ε of the optimal regularized value at s₁. Count all completed training episodes.

$$
N=\widetilde O\!\left(\frac{H^2 S A}{\lambda\varepsilon}\right)
$$

Can the learner stop within this many episodes with a policy meeting the value guarantee, jointly with probability at least 1−δ? The expression concerns the regularized objective. The fixed reward table follows the planning protocol in the authors’ treatment of that objective.

## What the evidence establishes

- **Tiapkin et al. · Jul 2023** · [Theorem E.5 and the reward scale on p. 29, p. 43](<https://proceedings.mlr.press/v202/tiapkin23a/tiapkin23a.pdf#page=43>) — The two-phase bound has H⁸S⁴A/(λε) multiplied by a squared reward-scale factor, up to logarithms. For Shannon entropy the scale includes λ log A.
- **Tiapkin et al. · May 2024** · [Theorem 5, with the model and sampling rule on pp. 36–37, p. 41](<https://proceedings.iclr.cc/paper_files/paper/2024/file/7b5d3047939b63ed97fcbbee23f8eb77-Paper-Conference.pdf#page=41>) — For λ in (0,H], an episodic algorithm needs order H⁵S²A/(λε) episodes up to logarithms. A uniform KL reference makes its value gaps equal to those of the Shannon-entropy objective.
- **Domingues et al. · Mar 2021** · [Theorem 7, p. 9](<https://proceedings.mlr.press/v132/domingues21a/domingues21a.pdf#page=9>) — For ordinary unregularized policy identification in stage-dependent MDPs, the worst-case expected episode count has a cubic horizon and quadratic inverse-error lower bound in the theorem’s parameter range.
- **Liu · 10 Nov 2026** · [Corollary 1 and Theorem 2, with the online question on p. 8, p. 3](<https://arxiv.org/pdf/2611.13480v1#page=3>) — In discounted tabular MDPs with a known reward table, generative queries achieve a sharp cubic effective-horizon rate with inverse-linear accuracy at fixed temperature. This rate counts separately queried transitions.

Using a simulator to choose the state and action of every transition changes how the learner obtains its data.

## Source

Daniil Tiapkin, Denis Belomestny, Daniele Calandriello, Éric Moulines, Rémi Munos, Alexey Naumov, Pierre Perrault, Yunhao Tang, Michal Valko, Pierre Ménard · [Fast Rates for Maximum Entropy Exploration](<https://proceedings.mlr.press/v202/tiapkin23a/tiapkin23a.pdf#page=9>) · ICML 2023 · Section 7, Optimal rate for entropy-regularized RL. Remark 4.3 on p. 7 defines the objective., p. 9.

[Original formulation · March 2023 arXiv v1, p. 8](<https://arxiv.org/pdf/2303.08059v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-272) · [All questions](../../../README.md)
