# Can policy iteration visit all 27 policies?

FRL-047 · Revision 1 · Open question · Posed 8 Oct 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-047.html)

Optimization › Policy iteration · Three states and three actions · Policies visited

An agent picks one of three actions in each of three states. Can a sequence of strict improvements take it through every possible policy before it reaches the best one?

## Formulation

Choose a single discounted Markov decision process with three decision states, three actions per state, finite real rewards and a discount strictly between zero and one. Transitions may be random and may end the episode at a zero-value terminal state. Policies are stationary and deterministic. At each step, evaluate the current policy exactly and switch one state to an action with positive advantage.

$$
\pi_0,\ldots,\pi_{26}\ \mathrm{distinct},\qquad Q^{\pi_i}(s_i,\pi_{i+1}(s_i))>V^{\pi_i}(s_i)
$$

Can one choose the process, starting policy and 26 switches so the inequality holds every time? Here sᵢ is the sole state where consecutive policies differ. The action value evaluates one move followed by the old policy.

## What the evidence establishes

- **Hollanders et al. · 28 Oct 2014** · [Figure 1 and proof on the next page, p. 7](<https://arxiv.org/pdf/1410.7583v1#page=7>) — The abstract ordering includes all 27 policies. Only a subsequence has the specified improvement properties, and the construction does not give a Markov decision process that visits them all.
- **Goenka et al. · 8 Oct 2023** · [Proposition 2, p. 24](<https://arxiv.org/pdf/2211.15602v2#page=24>) — For two states, a suitable policy iteration rule can visit every policy for any number of actions.
- **Agarwal et al. · 16 Sept 2025** · [Section 2.2, Proposition 2, p. 3](<https://ojs.aaai.org/index.php/ICAPS/article/download/36095/38249#page=3>) — When policy values are distinct, a strict simultaneous improvement can be broken into single-state improvements. A sequence visiting every policy already gives distinct value vectors.
- **Agarwal et al. · 16 Sept 2025** · [Theorem 3, p. 5](<https://ojs.aaai.org/index.php/ICAPS/article/download/36095/38249#page=5>) — The two-state construction works at every fixed discount strictly between zero and one.
- **Agarwal et al. · 16 Sept 2025** · [Section 6, printed p. 9, p. 8](<https://ojs.aaai.org/index.php/ICAPS/article/download/36095/38249#page=8>) — The authors single out the three-state, three-action case as unresolved after their general lower bound.

The switching rule can choose any improving action. A bound for a particular greedy rule leaves other choices available. A positive answer needs one set of transition probabilities and rewards that realizes the whole path.

## Source

Ritesh Goenka, Eashan Gupta, Sushil Khyalia, Pratyush Agarwal, Mulinti Shaik Wajid, Shivaram Kalyanakrishnan · [Upper Bounds for All and Max-gain Policy Iteration Algorithms on Deterministic MDPs](<https://arxiv.org/pdf/2211.15602v2#page=31>) · arXiv 2211.15602v2 · Section 6, Hamiltonian path question, p. 31.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-047) · [All questions](../../../README.md)
