# Does nested UCB keep logarithmic regret with three or more hidden arm types?

FRL-319 · Revision 1 · Open question · Posed Nov 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-319.html)

Exploration › Stochastic bandits · Countable arm reservoir · Expected cumulative regret

A learner keeps a group of arms from an unlimited supply and discards the group if it detects duplicate types. With two possible types this rule learns efficiently, but with more types rarely sampled inferior arms can delay detection.

## Formulation

There are K hidden arm types, where K is at least three, with distinct unknown means μ₁,…,μ_K in descending order in [0,1] and unknown fixed positive type proportions αᵢ summing to one. The learner knows only K. Each new arm independently receives a hidden type from α. Conditional on types, the reward laws ν may vary across arms and pulls, with independent rewards in [0,1] and a fixed mean for each type. Run Algorithm 4. Each epoch queries K fresh arms, pulls each once, draws independent standard normals Z_ab for each unordered pair, and resets its local clock t. Put m equal to the lowest local pull count N_a. Discard all arms and restart if any pair has absolute difference |Z_ab+Σ_{j≤m}(X_aj−X_bj)| strictly below 4√(m log m). Otherwise pull the arm of highest sample mean plus √(2 log(t−1)/N_a), using a fixed tie order.

$$
R(n)=O_{K,\alpha,\mu,\nu}(\log n)
$$

Let R(n) be the expected cumulative reward deficit across the first n total pulls relative to always obtaining mean μ₁. For every fixed allowed instance, does the displayed logarithmic bound hold for this horizon-free algorithm? Constants may depend on the reward laws ν, proportions, means and K. The fixed order for initialization and ties gives an operational convention. The authors ask both about discarding unsuitable groups within logarithmically many pulls and the full logarithmic regret rate.

## What the evidence establishes

- **Kalvit & Zeevi · Feb 2023** · [Appendix B, Theorem 9, p. 18](<https://proceedings.mlr.press/v201/kalvit23a/kalvit23a.pdf#page=18>) — The exact nested-UCB algorithm for general K is guaranteed sublinear regret, with a leading logarithmic term plus a potentially larger o(n) remainder.
- **Kalvit & Zeevi · Feb 2023** · [Theorem 8, p. 12](<https://proceedings.mlr.press/v201/kalvit23a/kalvit23a.pdf#page=12>) — The two-type version of nested UCB achieves logarithmic expected regret for arbitrary positive reservoir proportions and the stated reward assumptions.
- **Kalvit & Zeevi · Feb 2023** · [Theorem 7, p. 11](<https://proceedings.mlr.press/v201/kalvit23a/kalvit23a.pdf#page=11>) — An explore-then-commit algorithm using the horizon achieves logarithmic fixed-instance regret with any finite number of types.
- **Kalvit & Zeevi · Dec 2020** · [Theorem 4(i)–(ii), Section 4, p. 8](<https://papers.neurips.cc/paper_files/paper/2020/file/5dbc8390f17e019d300d5a162c3ce3bc-Paper.pdf#page=8>) — With two arms of equal mean, UCB1 has a concentration bound for the fraction of pulls devoted to either arm, and this fraction converges in probability to one half. This property underlies analysis of the two-type reservoir learner.

The algorithm draws fresh arms from a stationary reservoir and discards its whole current group upon a failed pairwise separation test.

## Source

Anand Kalvit, Assaf Zeevi · [Complexity Analysis of a Countable-armed Bandit Problem](<https://proceedings.mlr.press/v201/kalvit23a/kalvit23a.pdf#page=13>) · ALT 2023 · Section 4.3, Technical issues with generalizing ALG3 to K types; Appendix B, Algorithm 4, p. 13.

[Earlier explicit formulation · NeurIPS 2022, supplement p. 28, Remark 1](<https://proceedings.neurips.cc/paper_files/paper/2022/file/82d3258eb58ceac31744a88005b7ddef-Supplemental-Conference.pdf#page=28>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-319) · [All questions](../../../README.md)
