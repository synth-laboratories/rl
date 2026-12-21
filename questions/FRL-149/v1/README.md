# Which shifts of time-dependent choice scores can a stationary reward realize?

FRL-149 · Revision 1 · Open question · Posed 15 Dec 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-149.html)

Imitation learning › Reward identifiability · Boltzmann-resolute choice · Exact policy equivalence

With general discounting, the model’s action scores depend on when the agent reaches a state. Two stationary rewards can yield the same choice probabilities. The question asks which score changes a stationary reward can produce while preserving those probabilities.

## Formulation

Fix a finite MDP with known dynamics and a terminal state that every policy reaches from any state within a common bound almost surely. Fix d on the nonnegative integers with d(0)=1 and values in [0,1], and inverse temperature positive β. Rewards R(s,a,s′) are time independent. In Definition 7, Qᴿ(s,t,a) averages the unweighted immediate reward and the optimal continuation value from the successor, whose successive reward weights start at d(t+1). The Boltzmann-resolute choice probabilities are proportional to exp(βQᴿ) over actions. For any given R and shift Φ on nonterminal states and nonnegative time offsets, use the full score map and ask when a single time-independent R′ realizes Φ.

$$
\exists R'\quad Q^{\rm res}_{R'}(s,t,a)=Q^{\rm res}_{R}(s,t,a)+\Phi(s,t)\quad\text{for all }s,t,a.
$$

At a fixed state and time, two score vectors yield the same action probabilities exactly when they differ by a common shift. Give conditions on the given reward, potential, dynamics and discount for which the displayed equality can be attained by one reward table across the whole score map. The immediate reward has coefficient one in the printed definition.

## What the evidence establishes

- **Skalse & Abate · 11 Apr 2025** · [Theorems 5–7, p. 6](<https://ojs.aaai.org/index.php/AAAI/article/download/34977/37132#page=6>) — State-only shifts characterize the ambiguity of the Boltzmann-naïve and Boltzmann-sophisticated policies. In a bounded episodic model, every state-only potential can be realized for each of those two choice rules.
- **Skalse et al. · Jul 2023** · [Theorem 3.3, p. 6](<https://proceedings.mlr.press/v202/skalse23a/skalse23a.pdf#page=6>) — For exponential discounting with fixed dynamics, an exact Boltzmann policy determines rewards up to potential shaping and redistribution across successors that leaves expected immediate rewards unchanged.
- **Cao et al. · Dec 2021** · [Theorem 4, p. 7](<https://proceedings.neurips.cc/paper/2021/file/671f0311e2754fcdd37f70a8550379bc-Paper.pdf#page=7>) — In a finite-horizon exponentially discounted MDP, full access and full action rank identify a stationary running reward up to a constant from a time-varying entropy-regularized expert policy and known terminal reward.

The equation uses the full score map. Restricting observation to state-time pairs reached from a fixed reset law changes the ambiguity that can be measured.

## Source

Joar Max Viktor Skalse, Alessandro Abate · [Partial Identifiability in Inverse Reinforcement Learning for Agents with Non-Exponential Discounting](<https://ojs.aaai.org/index.php/AAAI/article/download/34977/37132#page=7>) · AAAI 2025 · Discussion and Further Work, Boltzmann-resolute model, p. 7.

[Original shift formulation · December 2024 preprint, p. 17](<https://arxiv.org/pdf/2412.11155v1#page=17>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-149) · [All questions](../../../README.md)
