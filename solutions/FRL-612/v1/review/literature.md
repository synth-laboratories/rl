# Comparing privacy definitions and regret costs

## Where the question occurs

[Azize and Basu, COLT 2024, p. 2](https://proceedings.mlr.press/v247/azize24a/azize24a.pdf#page=2) present the adversarial-context question and a definition in terms of a context and a single reward at each time. They display future actions as the output. The catalogue asks for all other actions. [Page 4](https://proceedings.mlr.press/v247/azize24a/azize24a.pdf#page=4) compares the privacy cost in two rates. Our scalar interpretation fixes the listed numbers in advance and runs the policy. Conditioning on a realized interaction can change the distribution of the policy's coins and defines a different experiment.

[Shariff and Sheffet](https://arxiv.org/pdf/1810.00068v1#page=2) use private regression statistics for linear contextual bandits. The input conventions warrant special attention even among recent papers. [Saha et al., Definition 5](https://arxiv.org/pdf/2611.40126v1#page=5) display scalar entries and all other actions. [Zhou, Definition 2.2 and the preceding paragraph](https://arxiv.org/pdf/2612.04644v1#page=3) include one response per possible action. We use both mathematical experiments and do not infer what a particular application intends.

[Basu, Dimitrakakis and Tossou](https://arxiv.org/abs/1905.12298) and [Azize and Basu](https://arxiv.org/pdf/2309.00557#page=16) discuss the significance of privacy conventions in bandits. In particular Azize and Basu give both View JDP and Table JDP in Definitions 7–8 with future outputs. [Chen et al., Definition 7](https://arxiv.org/pdf/2502.13115#page=20) write the product law on fixed context and reward entries with all other actions as output. These definitions predate this submission. Here we propose a quantitative separation under joint privacy with the user's own choice excluded.

## How to read the earlier lower bound

[He, Zhang and Zhang, §2](https://proceedings.mlr.press/v162/he22e/he22e.pdf#page=3) use histories containing played features and outcomes. Their [Proposition 4.3](https://proceedings.mlr.press/v162/he22e/he22e.pdf#page=8) uses privacy for estimation on records including both arms and a model allowing sub-Gaussian features. In particular the one-dimensional fixed-scalar calculation in this submission is not a counterexample to an estimation bound under those assumptions. It rules out importing the additive lower bound unchanged into the bounded-feature scalar experiment.

## Which rates are new candidates?

The qualitative question about avoiding a multiplicative penalty has already received positive answers. [Saha et al., Corollary 20](https://arxiv.org/pdf/2611.40126v1#page=17) give an additive $d^2/\varepsilon$ term and [Zhou, Theorem 3.3](https://arxiv.org/pdf/2612.04644v1#page=8) gives a $d^{5/2}/\varepsilon$ term, up to logarithms. Both works allow stronger menu adaptivity in their regret analyses. We use their ideas of geometry-dependent noise and weighted updates and the layered independence argument from [Chu et al.](https://proceedings.mlr.press/v15/chu11a.html).

There is a numerical overlap in a special case. [Chen et al., Theorem 6.2 and the discussion below](https://arxiv.org/pdf/2502.13115#page=23) obtain $\sqrt{dT}+d^{3/2}/\varepsilon$ up to logarithms at bounded action span dimension under their [stochastic context model](https://arxiv.org/pdf/2502.13115#page=4). The proposed table bound allows arbitrary predetermined menus and has no multiplier for the span in its privacy term.

Our proposed results are the fixed-scalar testing rate and a matching lower bound up to logarithms in the stated regime, the exact-privacy policy comparisons, and a table upper bound with separate normalization of the two sides of a matrix and fresh regression releases. The matching statement is for fixed scalar rewards in the privacy test, oblivious menus, large horizons and small privacy parameters. The stochastic reward model still permits different conditional means for different actions. The overall minimax question remains unresolved here. These comparisons do not establish priority. Human technical review is pending.
