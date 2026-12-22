# Can a learner handle changing transition steps without enumerating every block policy?

FRL-433 · Revision 1 · Open question · Posed 1 Jun 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-433.html)

Exploration › Partially adversarial dynamics · Known consecutive adversarial block · High-probability Markov regret

If only a short consecutive segment of an episode has changing dynamics, statistical regret can depend exponentially on that segment's length without also growing exponentially in the number of states. Can the per-episode computation have the same advantage?

## Formulation

An agent plays K episodes of an H-step tabular MDP with S states, A actions and fixed start. Of H−1 transition steps, a known consecutive block has length Λ. Outside that block the unknown kernels may vary by stage but are fixed across episodes. Within the block the kernels may change arbitrarily between episodes. Losses in [0,1] may change at every stage between episodes. The sequence of kernels and loss tables is fixed in advance and unknown to the learner. At the start of each episode the learner specifies a randomized policy πₖ whose decisions may use the current trajectory prefix of states and actions. It sees only its trajectory states, actions, and their individual losses. Let Rᴹ_K sum the episode expected losses of the learner’s policies in the actual episode models minus the minimum such sum over one time-dependent randomized Markov policy used in every episode. Take 1≤Λ≤H−1 and A≥2.

$$
R_K^{\mathcal M}\leq\widetilde O(H\sqrt{KS^3A^{\Lambda+1}}+H^3S^2A+H^2S\sqrt{AK})
$$

Can an algorithm obtain this Markov-regret guarantee of Theorem 5.1 with probability at least 1−δ and total computational cost polynomial in S,H,K,A^Λ and 1/δ? Requiring advance commitment of the episode sequence and permitting polynomial dependence on inverse confidence make the adversary and computational conventions explicit. The rate may suppress logarithms of the parameters. Runtime should count planning, policy representation and policy execution.

## What the evidence establishes

- **Schlisselberg et al. · 1 Jun 2026** · [Theorem 5.1, p. 11](<https://arxiv.org/pdf/2602.09474v2#page=11>) — An algorithm meeting the displayed Markov-regret rate enumerates deterministic Markov sub-policies across the adversarial block.
- **Schlisselberg et al. · 1 Jun 2026** · [Theorem 4.1, p. 8](<https://arxiv.org/pdf/2602.09474v2#page=8>) — A different algorithm controls regret even against history-dependent policies, but its run time and regret can have exponential dependence on Λ through the number of states.
- **Schlisselberg et al. · 1 Jun 2026** · [Theorem A.4, p. 21](<https://arxiv.org/pdf/2602.09474v2#page=21>) — With fully changing dynamics and only trajectory feedback, policy-based exploration gives a regret bound exponential in the horizon through the number of actions.

The contiguous block is supplied in advance, and the performance benchmark is a fixed Markov comparator rather than an unrestricted history-dependent comparator.

## Source

Ofir Schlisselberg, Tal Lancewicki, Yishay Mansour · [Online Learning in MDPs with Partially Adversarial Transitions and Losses](<https://arxiv.org/pdf/2602.09474v2#page=12>) · arXiv:2602.09474v2 · Section 7, Computational considerations, second question, with Theorem 5.1, p. 12.

[Earlier computational question · February 2026 preprint, p. 13](<https://arxiv.org/pdf/2602.09474v1#page=13>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-433) · [All questions](../../../README.md)
