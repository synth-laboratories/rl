# Prior work check · FRL-567

[Bachoc, Cesa-Bianchi, Cesari and Colomboni, Remark 2](https://arxiv.org/pdf/2508.05844v3#page=7) discuss the gap between a squared logarithm and a logarithm. They already supply an [interiority result](https://arxiv.org/pdf/2508.05844v3#page=20) and a [quadratic estimate for the cost of plugging in estimated parameters](https://arxiv.org/pdf/2508.05844v3#page=22). The proposed argument uses these principles with a different allocation rule. The additional step is an expectation bound for an estimate from a fresh block, even after an inaccurate estimate in the previous block.

The lower bound in [Theorem 2](https://arxiv.org/pdf/2508.05844v3#page=8) concerns a learner observing only a sum. Our learner uses the labeled contributions. Another [allocation result with censoring, Theorem 4.6](https://arxiv.org/pdf/2602.06565v3#page=7), uses smoothness and interiority assumptions different from those of the power curves here.

[Hazan and Kale](https://jmlr.org/papers/volume15/hazan14a/hazan14a.pdf#page=17) use Bernoulli mean estimation for a logarithmic lower bound in strongly convex optimization. The original allocation paper also mentions special cases with logarithmic lower bounds. The two-task computation here makes explicit the feedback, fixed minimum mean and minimax quantifiers. No claim is made about the exact regret of the source paper's particular algorithm.

The search through 23 December 2026 included preprints and public claims. We found no matching proof under all the stated conditions. This is a provisional literature assessment. Priority remains unverified.
