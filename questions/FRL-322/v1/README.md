# Can feedback graphs give small-loss regret bounds with high probability?

FRL-322 · Revision 1 · Open question · Posed 4 Oct 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-322.html)

Exploration › Graph feedback · Adversarial bandits · High-probability regret

Side observations let a bandit learner infer the losses of several actions each round. Can the learner exploit a low-loss best action with a reliable guarantee even against an adversary that reacts to earlier decisions?

## Formulation

Take K≥2 arms, T≥2K rounds and a fixed known directed graph. Playing Iₜ incurs its loss and reveals exactly the losses at vertices j with edges Iₜ→j. Every vertex has a self-loop or receives an edge from every other vertex. The adversary chooses ℓₜ∈[0,1]^K before the current draw and may depend on previous actions. Let κ be the number of cliques in a supplied partition of the vertices with self-loops, with edges in both directions between each pair in a clique. The empty partition has κ=0. Let m count vertices without self-loops. Write L_* = min_i ∑ₜ ℓₜ,i and R_T = ∑ₜ ℓₜ,Iₜ − L_* for realized best-arm loss and regret. The learner knows T and δ∈(0,1).

$$
\Pr\{R_T\le\widetilde O(\sqrt{(\kappa+1)L_*}+(\kappa+m)^2)\}\ge 1-\delta
$$

Can one algorithm satisfy the bound for every such graph, supplied partition, horizon, δ and adaptive adversary without knowing L_*? Both L_* and R_T can be random. The constants are universal and the hidden factors are logarithmic in K, T and 1/δ. This version takes the authors’ proposed high-probability extension and retains the additive term and horizon convention of the earlier expected-regret theorem.

## What the evidence establishes

- **Lykouris et al. · 26 Jul 2021** · [Theorem 4.6, p. 19](<https://arxiv.org/pdf/1711.03639v5#page=19>) — For fixed undirected graphs where each action reveals its own loss, a high-probability small-loss guarantee is known against adaptive losses.
- **Lee et al. · Jul 2020** · [Theorem 4 and following paragraph on p. 10, p. 9](<https://proceedings.mlr.press/v125/lee20a/lee20a.pdf#page=9>) — For strongly observable directed graphs and oblivious losses, an expected-regret bound has the displayed dependence on κ, m and best-arm loss, with an adaptive variant for unknown best-arm loss.
- **Luo et al. · Feb 2023** · [Theorem 3, p. 10](<https://proceedings.mlr.press/v201/luo23a/luo23a.pdf#page=10>) — For general strongly observable graphs, the authors attain a high-probability worst-case rate depending on the independence number and horizon.
- **Zhang et al. · 29 Oct 2026** · [Theorem 4.3, p. 14](<https://arxiv.org/pdf/2610.40861v1#page=14>) — An October 2026 AI-assisted preprint claims an expected-regret bound for oblivious losses of order √(αL_*)+α up to logarithmic factors, where α is the independence number. The claim uses neither advance knowledge of α nor of best-arm loss.

Weakly observable graphs and losses chosen after seeing the current action change the model.

## Source

Haipeng Luo, Hanghang Tong, Mengxiao Zhang, Yuheng Zhang · [Improved High-Probability Regret for Adversarial Bandits with Time-Varying Feedback Graphs](<https://proceedings.mlr.press/v201/luo23a/luo23a.pdf#page=12>) · ALT 2023 · Section 5, Conclusions and Open Problems, p. 12.

[Original formulation · October 2022 preprint, p. 12](<https://arxiv.org/pdf/2210.01376v1#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-322) · [All questions](../../../README.md)
