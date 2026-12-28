# Prior work and comparison

[Liu, Sun and Zheng](https://arxiv.org/pdf/2604.12086v1#page=4) give the worst-case occupancy objective with known correlation. Their [Appendix I](https://arxiv.org/pdf/2604.12086v1#page=59) describes different ways to handle uncertainty. One is to enlarge the adversary’s reward set. The objective studied here instead compares the policy to the best robust policy **separately at each correlation**.

[Regan and Boutilier](https://www.cs.toronto.edu/~cebly/Papers/Regan_Boutilier_aaai10.pdf#page=2) study minimax regret with uncertain linear rewards. Their comparison uses a common adverse reward. [Liu, Wu, Summa and Zheng](https://arxiv.org/pdf/2608.03562v1#page=3) give a broader framework for uncertain utilities. The present calculation exploits the specific geometry of the Pearson-correlation uncertainty set. It reduces an interval to two active scenarios and explains why an endpoint-only rule can fail.

## Gradients

The source already gives a formula using occupancy probabilities, and [asks about avoiding explicit occupancy estimates](https://arxiv.org/pdf/2604.12086v1#page=60). [Naskar and Aggarwal](https://arxiv.org/pdf/2610.24880v2#page=8) estimate a surrogate reward from trajectories using a dual critic under regularity assumptions. Their results address an important form of the approximation question. Randomized multilevel estimation of nonlinear functions of expectations is established, including the treatment by [Blanchet, Glynn and Pei](https://arxiv.org/abs/1904.09929).

The supplementary claim concerns exact unbiasedness in a particular finite simulator model, including treatment of a vanishing residual and explicit limits on work and variance. It requires independent reference-policy samples and permits an unbounded random sample count. It does not establish that occupancy information can be eliminated.

A review through 27 December 2026 found no public proof of the specific two-scenario construction or of the stated combination of gradient guarantees under these access restrictions. This review does not establish priority.
