# Prior work on aggregate and delayed rewards

[Mondal and Aggarwal, §§2 and 4.2–5](https://arxiv.org/pdf/2305.02527v2#page=9) distinguish payments labeled by the state of origin from a single scalar received each round. Their Equation (13) explains the mixture that obstructs separate statewise estimates. The question in this archive specifies expected regret, bounded lag and a continuing communicating model.

[Efroni, Merlis and Mannor, §3](https://arxiv.org/pdf/2008.06036v2#page=3) already use a linear measurement of rewards through visit counts. [Cassel et al.](https://proceedings.mlr.press/v235/cassel24a.html) study linear MDPs with aggregate bandit feedback. In an episodic trajectory sum the identity of each contributing episode is known. A block in this submission can pay part of the preceding block's bill and leave part of its own unsettled.

[Azar, Lazaric and Brunskill, Algorithm 1 and Theorem 1](https://arxiv.org/pdf/1305.1027v2#page=4) give a continuing square-root regret guarantee against a supplied policy set. Their within-run totals credit generated rewards to the active policy. [Jaksch, Ortner and Auer](https://www.jmlr.org/papers/volume11/jaksch10a/jaksch10a.pdf) supply the transition-confidence and diameter methods for communicating MDPs. These comparisons motivate the policy blocks and optimistic planning here.

[Pike-Burke et al.](https://proceedings.mlr.press/v80/pike-burke18a.html) and [Wang, Wang and Huang](https://ojs.aaai.org/index.php/AAAI/article/view/17224) study anonymous payments in bandits, where arms can be repeated without having to navigate an unknown state process. [Dinis J. et al.](https://ecmlpkdd-storage.s3.eu-central-1.amazonaws.com/preprints/2024/lncs14946/lncs14946389.pdf#page=6) discuss policy control with aggregate window feedback. The present bound allows overlapping time-dependent payment splits, subject to the stated independence conditions.

The contribution claimed here is the joint stopping and confidence argument under those conditions. Priority is unestablished.
