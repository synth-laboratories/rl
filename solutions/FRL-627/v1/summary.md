# FRL-627 · What does a fallback cost?

A learner has $n$ chances to choose among $K$ arms. The arms have features that might predict their rewards. If the features are reliable, the learner can do well without trying every arm. If one neglected arm is better than its features suggest, that strategy can be expensive.

**The proposed answer is no.** A learner cannot always achieve both rates in the question, even with a fixed list of arms. For two features and $K$ of order $n^{2/3}$, matching the linear guarantee up to logarithms can force regret of order $n$ on another reward vector. Treating the arms separately would cost only order $n^{5/6}$. [Ghosh, Ray Chowdhury and Gopalan](https://arxiv.org/pdf/1704.06880#page=3) already established a single-arm obstruction. The [manuscript](manuscript.md) quantifies the compromise across error levels.

## The tradeoff

Let $B$ be the regret the learner can afford when the features are exactly right. Suppose it lies between the usual linear guarantee and the guarantee for separate arms. Let $e$ be the largest error of a best linear fit and $r$ the smaller of the feature count and the arm count. Up to logarithms, the proposed guarantee is
$$
 \min\{n,\ B+\min(e\sqrt r\,n,\ Kn/B)\}.
$$
The learner chooses $B$ in advance. It never needs $e$. Reducing $B$ makes the learner more vulnerable to an unexpectedly good arm. The lower bound uses nearly perpendicular feature vectors to hide a large reward gap inside a small error budget. The upper bound combines a learner that relies on features with one option per arm. Each starts with a fixed allowance and pays a different price per play.

The paper also determines the smallest factor by which the two targets in the question must be relaxed together. This comparison uses the specific logarithm displayed in the question. The sharp logarithmic factors of the true minimax rates for every list size remain open.

## What changes when the menu changes?

There are separate guarantees when every choice is drawn from one known dictionary. If only the number of visible choices is limited, two fresh arms each round can already defeat a fallback measured by that number. The [scope note](review/scope.md) gives the assumptions and the [literature review](review/literature.md) describes prior results. Human review and priority assessment are pending.
