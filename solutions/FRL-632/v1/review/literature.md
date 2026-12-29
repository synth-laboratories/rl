# Literature comparison

## Which safety event?

The target in the frozen record combines several requirements. [Wei, Liu and Ying, pp. 1–4](https://arxiv.org/pdf/2106.01577v1#page=2) motivate the model-free rate question. Their Triple-Q guarantee uses the aggregate constraint. [Müller et al., pp. 1 and 13](https://arxiv.org/pdf/2402.15776v1#page=13) address the difficulty of summing positive violations. [Peng et al., ICML 2026](https://proceedings.mlr.press/v306/peng26o.html) obtain model-free square-root bounds for regret and strong violation in linear constrained MDPs without requiring the strict-feasibility gap as input. Such a bound still allows episodes whose policy values exceed budget. FRL-632 asks that **every** one of those positive parts vanish on the success event.

## What was known about the baseline?

[Liu et al., Theorem 3.1](https://arxiv.org/pdf/2106.02684v1#page=5) establish episode-wise safety with square-root regret and use a mixture in the analysis. Their [Appendix E, pp. 24–25](https://arxiv.org/pdf/2106.02684v1#page=24) specifically describes learning the unknown cost of an available safe policy by running it until it has a certified gap. The brief description of the main guarantee in the question omits this extension. The margin-estimation idea is prior work. We use confidence radii for episode totals.

[Yu et al., pp. 1–3](https://arxiv.org/pdf/2410.10158#page=3) give stronger model-based bounds. [Kitamura et al., Theorem 4](https://arxiv.org/pdf/2502.10138#page=9) already prove exact episode-wise safety and square-root regret in a linear model. [Assumption 3 and Algorithm 2](https://arxiv.org/pdf/2502.10138#page=6) use a supplied slack bound and least-squares value estimation with slack-dependent parameters. This theorem does not establish the joint unknown-margin and $O(SAH)$ storage requirements in the frozen tabular problem. [Li, Huang, Shen and Yang, p. 2](https://proceedings.mlr.press/v202/li23k/li23k.pdf#page=2) use interpolation with a baseline for an episode-wise constraint on reward. Here the signals for cost and reward are separate. [Li, Shu, Gao, Qiu and Jiang, §§3–4](https://arxiv.org/pdf/2610.39409#page=5) address safety for multiple objectives using transition confidence sets.

## Regret and the price of strict feasibility

An inverse-margin cost is already visible in sample complexity. [Vaswani, Yang and Szepesvári, Theorem 8](https://arxiv.org/pdf/2206.06270#page=10) give a strict-feasibility lower bound in the discounted generative-model setting. [Chang Liu, Yunfan Li and Lin F. Yang, Theorem 6 and discussion](https://arxiv.org/pdf/2602.15076#page=9) give an episodic bound of order $SAH^5/(\epsilon^2\zeta^2)$ up to logarithms for returning a feasible near-optimum. They discuss the episodic interpretation of the discounted lower bound. Safety of the returned policy alone does not constrain every training episode. Conversely, a regret guarantee and simultaneous feasibility would give a feasible near-optimum by averaging over episodes. The powers in the leading term of (2) are consistent with this comparison. Section 9 gives a direct finite-horizon construction for cumulative regret at constant probability, including a cap for small $K$. We do not claim the inverse-margin phenomenon as new.

## Which part of the method is proposed here?

Low switching and stage updates have precedents in [Bai et al.](https://arxiv.org/pdf/1905.12849#page=2) and [Zhang, Zhou and Ji](https://arxiv.org/pdf/2004.10019#page=4). See also [Q-EarlySettled-LowCost, Theorems 4.1 and 4.2](https://arxiv.org/pdf/2506.04626#page=9). In this reduction a change of the proposal can restart reward and cost estimation. Both the number of blocks and the scalar regret enter the bound.

The proposed mechanism stores two policies with reward guarantees at different prices. A failed retention test pays for the cost of using the corresponding partner, weighted by the probability of actually training. This gives the direct lottery result. Sections 12–15 supply a separate construction for state-and-time decisions using observations of successive state and label frequencies. Equality of the occupancies of an ideal mixture and some Markov policy is insufficient by itself because the learner lacks the required state laws.

The comparison concerns the simultaneous requirements of the record. It establishes no priority. Human review is pending.
