# Prior work check · FRL-572

[Faw, Caramanis and Hoffmann](https://arxiv.org/pdf/2503.05662v1#page=12) propose restricting the evaluator to a finite history. Their [main results](https://arxiv.org/pdf/2503.05662v1#page=8) concern weights computed from the full history. In the formulation here a choice ages out completely after $M$ rounds. We specify a frequency response, Gaussian observations, a revealed starting history, comparable gaps and the benchmark on underlying means.

[Awasthi and colleagues](https://proceedings.mlr.press/v162/awasthi22a/awasthi22a.pdf#page=4) already study bandits with congestion, including additive noise and a recent count. [Tallying bandits](https://proceedings.mlr.press/v178/malik22a/malik22a.pdf#page=10) and [weighted tallying bandits](https://proceedings.mlr.press/v202/malik23a/malik23a.pdf#page=5) also use finite histories. Their cumulative benchmarks score the losses induced by a sequence of actions. In the present question a bad arm stays costly even if its reported mean is attenuated. Repetition changes only the quality of the information.

[Lattimore, Theorem 19](https://arxiv.org/pdf/1507.07880v3#page=20) supplies an important ordinary Gaussian comparison and the template for changing one suboptimal mean. Here the information per pull depends on when the arm was last selected. The proposed calculation uses a stopped comparison and a block tournament to give matching rates, including the horizon logarithm, for known nondecreasing response functions.

Our search through 23 December 2026 included preprints and public proof claims. We found no matching rate for this full specification. The comparison is an adaptation. Priority remains unverified.
