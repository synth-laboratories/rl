# Can maximum trajectory entropy be learned at a cubic horizon rate?

FRL-273 · Revision 1 · Conjecture · Posed 3 Dec 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-273.html)

Exploration › Maximum entropy exploration · Reward-free episodic MDP · Episodes for entropy accuracy

The joint entropy of whole trajectories rewards randomness in both decisions and transitions. How much experience does an agent need to identify a policy that nearly maximizes it?

## Formulation

Use a finite episodic Markov decision process with S states, A actions, H stages, a fixed start and unknown stage-dependent transitions. Each episode starts at the fixed state. The learner chooses a policy from past data and observes the resulting sequence of states and actions, without rewards. The score of a policy is the Shannon entropy of the joint law of the sequence ending with the Hth action. For positive accuracy ε and failure probability δ∈(0,1), the learner must return a policy whose score is at most ε below the maximum over policies. Count all completed training episodes.

$$
N=\widetilde O\!\left(\frac{H^3 S A}{\varepsilon}\right)
$$

Can the learner stop within this many episodes and satisfy the accuracy guarantee, jointly with probability at least 1−δ? The trajectory ends before any stochastic terminal observation. The source uses a deterministic reset for the last transition in its Bellman formula.

## What the evidence establishes

- **Tiapkin et al. · Jul 2023** · [Theorem E.7, also Theorem 4.2 on pp. 6–7, p. 44](<https://proceedings.mlr.press/v202/tiapkin23a/tiapkin23a.pdf#page=44>) — A two-phase learner achieves the desired inverse-linear accuracy dependence, with the larger horizon and state factors H⁸S⁴A.
- **Tiapkin et al. · Jul 2023** · [Theorem D.2, with the full bound in Theorem D.10 on p. 40, p. 30](<https://proceedings.mlr.press/v202/tiapkin23a/tiapkin23a.pdf#page=30>) — The online UCBVI-Ent algorithm uses order H³SA/ε² plus H³S²A/ε episodes up to logarithms, attaining the proposed horizon factor with extra state or accuracy costs.
- **Tiapkin et al. · May 2024** · [Theorem 5, with the reward model and sampling rule on pp. 36–37, p. 41](<https://proceedings.iclr.cc/paper_files/paper/2024/file/7b5d3047939b63ed97fcbbee23f8eb77-Paper-Conference.pdf#page=41>) — Gives a faster bound for an entropy-regularized control objective with a supplied reward table. In the trajectory-entropy Bellman equations, the reward is the entropy of a transition law that the learner has to estimate.

Changing the score to a sum of stagewise marginal entropies, or supplying the exact transition-entropy table, changes the learning problem.

## Source

Daniil Tiapkin · [Sample-Efficient Reinforcement Learning: Exploration, Imitation, and Online Learning](<https://theses.fr/2025IPPAX069/abes#page=39>) · PhD dissertation, Institut Polytechnique de Paris, HAL v1 · Section 1.2.4, Optimality of the Achieved Sample Complexity. Section 2.4 on pp. 62–63 defines the objective., p. 39.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-273) · [All questions](../../../README.md)
