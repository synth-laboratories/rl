# How many samples recover the feasible set of optimal action values?

FRL-512 · Revision 1 · Open question · Adapted from the formulation of 25 Apr 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-512.html)

Imitation learning › Inverse reinforcement learning · Generative access with a known expert · Hausdorff distance in optimal action values

Many rewards can make the same expert policy optimal. How much data is needed to recover the entire set of optimal action-value functions those rewards imply?

## Formulation

Consider an episodic tabular MDP with S states, A actions, H stages and unknown stage-dependent transitions P. The expert policy is known at every state and stage. A query at any chosen state, action and stage returns an independent next-state draw. Let R be the set of stage-dependent state–action reward tables with entries in [−1,1] that make the expert optimal from every state and stage. The learner can choose queries adaptively and stop at a data-dependent time τ. Its estimate R̂ is the same feasible-set construction with the empirical transition kernel in place of P, taking an unsampled transition row to be uniform. Both Q functions in the loss use the true kernel P and are optimal for their respective rewards.

$$
d_Q(r,\hat r)=\max_{s,a,h}|Q^*_{P,r,h}(s,a)-Q^*_{P,\hat r,h}(s,a)|,\quad\Pr[\mathsf{H}_{d_Q}(R,\hat R)\le\epsilon]\ge 31/32
$$

What is the minimax worst-instance expected number of queries to meet this guarantee, up to logarithmic factors in S, A, H and 1/ε, for S≥9, A≥2, H≥12 and ε in (0,1/64]? Optimize only over query and stopping rules with the fixed empirical output above. The Hausdorff distance takes the larger of two directed errors. Each error finds the closest match in the other set for every reward, then takes the supremum over rewards in its own set. The target is the sharp dependence on the horizon. The formulation selects the action-value loss, stage-dependent dynamics, known expert and fixed confidence from the authors’ broader lower-bound question.

## What the evidence establishes

- **Metelli et al. · Jul 2023** · [Theorems 4.1 and 5.1 and Theorem 6.1 on p. 8, p. 6](<https://proceedings.mlr.press/v202/metelli23a/metelli23a.pdf#page=6>) — For Hausdorff loss on reward tables in sup norm, Theorem 5.1 lower bounds the expected sample count. Theorem 6.1 gives a high-probability upper bound of the same order up to logarithms. Theorem 4.1 transfers a reward accuracy guarantee to optimal action values at a cost of a factor H.
- **Metelli et al. · Jul 2021** · [Definition 5.1 and Theorem 5.1 on p. 6, p. 5](<https://proceedings.mlr.press/v139/metelli21a/metelli21a.pdf#page=5>) — The result bounds the distance from a specified reference reward in each set to its closest action-value match in the other set. It uses a discounted target with known transitions. The question here takes a supremum over each full set.
- **Lindner et al. · Nov 2022** · [Theorem 7 and Definition 2 on p. 4, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2022/file/26d01e5ed42d8dcedd6aa0e3e99cffc4-Paper-Conference.pdf#page=6>) — The generative-model rate assumes time-homogeneous dynamics and compares two policies under one reward in the true MDP. The present loss compares the optimal action values of two rewards in the true MDP.
- **Zhao et al. · Jul 2024** · [Theorems 8 and 10, p. 7](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/zhao24m/zhao24m.pdf#page=7>) — The upper and lower bounds concern offline estimation of a reward mapping with a value-function loss averaged under an evaluation policy. The current guarantee uses a generative model and worst-state action-value matching between complete feasible sets.

The expert policy is supplied exactly. Each sample is one transition, and the query budget is measured in expectation. The target is set recovery under the action-value loss.

## Source

Alberto Maria Metelli, Filippo Lazzati, Marcello Restelli · [Towards Theoretical Understanding of Inverse Reinforcement Learning](<https://proceedings.mlr.press/v202/metelli23a/metelli23a.pdf#page=6>) · ICML 2023 · Section 4.3, paragraph after Theorem 4.1, p. 6.

[Original formulation · April 2023 preprint, p. 6](<https://arxiv.org/pdf/2304.12966v1#page=6>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-512) · [All questions](../../../README.md)
