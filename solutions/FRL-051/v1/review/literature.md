# Which part of reward recovery was unresolved?

[Schlaginhaufen and Kamgarpour, v2, §4.4](https://arxiv.org/pdf/2605.14599v2#page=9) ask about computationally tractable, statistically optimal inverse reinforcement learning under stochastic dynamics. [Schlaginhaufen's thesis, §5.3.4, printed p. 62](https://infoscience.epfl.ch/bitstreams/9c2131bf-f6f0-41bd-9eb9-16c540bce68f/download#page=80) repeats the question. [FRL-051](../../../../questions/FRL-051/v1/) specifies a finite-sample target, the arithmetic model to report and the allowed dependencies in the sample threshold.

## What the source paper already gives

[Lemma A.10 and Corollary A.12](https://arxiv.org/pdf/2605.14599v2#page=19) supply the score and derivative identities used here. [Proposition D.8 and Remark D.9](https://arxiv.org/pdf/2605.14599v2#page=32) separate action and dynamics variance and explain why likelihood can have the right effective dimension. Under stochastic transitions, the convex fit in [Theorem 4.4](https://arxiv.org/pdf/2605.14599v2#page=7) can still pay for the dynamics in its leading term. [Villin et al., Lemma 3.1](https://arxiv.org/pdf/2611.03296v1#page=4) study accumulated information as the experimenter selects environments.

## Subtracting chance has a long history

[Zinkevich, Bowling, Bard, Kan and Billings](https://cdn.aaai.org/AAAI/2006/AAAI06-092.pdf#page=2) construct unbiased performance estimates using changes of value at chance events. [White and Bowling, §2.3 and §3](https://ijcai.org/proceedings/2009/0326.pdf#page=2) learn values for variance reduction. The correction in the [manuscript](../manuscript.md) applies this principle to each feature, using the accumulated features plus the pilot's expected remaining features for the history value. At a chance event, the accumulated part cancels. With the pre-draw value set to the known conditional mean, the change in value is exactly the state residual we subtract. Those papers concern evaluation of performance. Learning reward weights additionally requires an inverse map from moments to parameters with a quantitative error bound.

## Efficient estimation in economics and inverse learning

[Aguirregabiria and Mira, Propositions 2 and 4](https://doi.org/10.1111/1468-0262.00340) show why a policy estimate can initialize asymptotically efficient estimation in dynamic discrete choice. [Dearing and Blevins, Theorem 1](https://arxiv.org/pdf/1912.10488v6#page=12) study sequential estimation in dynamic games. [Rawat and Rust, Eq. 30](https://arxiv.org/pdf/2608.24362v1#page=17) discuss orthogonality to first-stage errors. These precedents make it important to distinguish the statistical question here from the established idea of improving a pilot.

[Van der Laan, Bibaut and Kallus, Theorem S3](https://arxiv.org/pdf/2512.24407v3#page=30) give an efficiency result with sample splitting for structural coefficients under a reward normalization. Their model is stationary with an infinite horizon. Their [discussion](https://arxiv.org/pdf/2512.24407v3#page=22) includes finite horizons among possible extensions. [GenPQR, Theorems 3–4](https://arxiv.org/pdf/2509.21172v3#page=9) gives finite-sample reward guarantees involving policy and regression errors, coverage and normalization. These results address different losses or observation models.

## Scope of this submission

The proposed result is a high-probability squared error of order $\beta(d+\log(1/\delta))/n$ in the true Hessian norm for known finite dynamics. It includes an explicit polynomial threshold, a constrained fit and a polynomial real-arithmetic algorithm. It does not establish the sharp minimax constant. The variance decomposition, removal of chance variation and use of a preliminary estimator all have substantial precedent.

Searches through 21 December 2026 covered versions of the source paper, the thesis, related author publications, policy evaluation, discrete choice, one-step estimation, active inverse learning, corrected moments and indexed AI and formal proof claims. We found no earlier theorem with this full combination of guarantees. The search can miss results and short consequences of existing theorems. Priority remains unestablished.
