# Can learning a policy robust to small dynamics shifts avoid an extra horizon factor?

FRL-282 · Revision 1 · Conjecture · Posed 30 Sept 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-282.html)

Learning theory › Robust transfer · Online linear MDP · Average robust suboptimality

A policy trained in a simulator may need to perform well when its deployment dynamics differ. For small transition uncertainties, the known upper bound under the stated coverage assumption has quadratic horizon dependence.

## Formulation

Take a finite-state, finite-action H-stage MDP with known simplex-valued features φ(s,a)∈ℝᵈ and known rewards rₕ=φᵀθₕ in [0,1], with ‖θₕ‖₂≤√d. The unknown nominal transition is Σᵢφᵢ(s,a)μₕ,ᵢ for probability laws μₕ,ᵢ. For each stage and state-action pair independently, a deployment kernel may replace each factor law with any probability law within total variation distance ρ, defined as half the one-norm distance. This permits new support. A known fail state is absorbing with zero reward in the nominal MDP. The learner knows ρ and uses K episodes only in the nominal MDP. It chooses each stage-dependent Markov policy from prior data, then observes an independent draw from a fixed common initial-state law and executes the policy. Under this law, every nominal Markov policy at every stage has uncentered feature second moment at least c₀I/d in the positive semidefinite order, for a fixed absolute c₀ positive throughout the class. Take d≥H≥6 and ρ in (0,1/H].

$$
\mathrm{AveSubopt}(K)\le\widetilde O\!\left(\frac{dH^{3/2}}{\sqrt K}+\frac{d^{15}H^{13}}K\right)
$$

Can an algorithm guarantee the displayed bound uniformly over this covered class with probability at least 1−δ for every δ in (0,1), with constants allowed to depend on the fixed c₀? Average suboptimality is the mean over the K episodes of the optimal robust value minus the executed policy’s robust value at that episode’s initial state. Robust values take the infimum over the stated deployment kernels, and optimality is over stage-dependent Markov policies. The authors conjecture the leading horizon rate H³ᐟ² for small uncertainty. The finite model, independent-start convention and retained d¹⁵H¹³/K transient are editorial specifications.

## What the evidence establishes

- **Liu & Xu · May 2024** · [Corollary 5.3, p. 7](<https://proceedings.mlr.press/v238/liu24d/liu24d.pdf#page=7>) — Under uniform lower covariance coverage, the earlier algorithm gives average suboptimality of order d²H²/√K up to logs.
- **Liu et al. · Aug 2026** · [Theorem 5.2 and Remark 5.3, p. 10](<https://rlj.cs.umass.edu/2026/papers/Paper40.pdf#page=10>) — For the same all-policy covariance condition, variance-weighted regression gives a leading rate dH min(1/ρ,H)/√K up to logs when d≥H, with a transient term of order d¹⁵H¹³/K. Thus the leading bound has H² dependence for small shifts.
- **He et al. · Jul 2023** · [Theorem 5.1 and Remark 5.2, p. 6](<https://proceedings.mlr.press/v202/he23d/he23d.pdf#page=6>) — For ordinary linear MDPs, the variance-aware LSVI-UCB++ achieves average regret of order dH³ᐟ²/√K up to logs and a lower-order term.
- **Lu et al. · Dec 2024** · [Theorem 4.3, p. 10](<https://papers.neurips.cc/paper_files/paper/2024/file/170dc3e41f2d03e327e04dbab0fccbfb-Paper-Conference.pdf#page=10>) — For the tabular state-action rectangular model under the vanishing minimal value assumption, the authors give a bound with leading H³ᐟ² dependence for small total variation radius and tabular state-action complexity.

Access to the unknown deployment environment or independently resetting to arbitrary nominal states would change the available learning information.

## Source

Zhishuai Liu, Weixin Wang, Pan Xu · [Near-Optimal Reinforcement Learning for Linear Distributionally Robust Markov Decision Processes](<https://rlj.cs.umass.edu/2026/papers/Paper40.pdf#page=12>) · Reinforcement Learning Journal 7, 2026 · Remark 6.2, discussion of the conjectured upper bound for small uncertainty, p. 12.

[Original conjecture · September 2024 preprint, Section 6, PDF page 12](<https://arxiv.org/pdf/2409.20521v1#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-282) · [All questions](../../../README.md)
