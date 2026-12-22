# How much does near-optimal repetition help in a memory bandit?

FRL-504 · Revision 1 · Open question · Posed 4 May 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-504.html)

Learning theory › History-dependent bandits · Weighted finite-memory bandits with approximate repeated-exposure optimality · Expected minimax complete policy regret

Suppose that after enough repetition, one action costs at most α more than the best cost any action can achieve under any history. How does the cost of learning a good schedule change as α grows?

## Formulation

Let K≥2, m≥1 and T≥100mK be integers, and fix α∈[0,1]. Each arm x∈[K] has an unknown fixed weight vector wₓ∈(0,1]^m and an unknown fixed loss function hₓ from ℝ to [0,1]. For any action sequence u, define y_{t,x}(u) as the binary m-vector whose jth entry is 1{u_{t−j+1}=x} when t−j+1≥1 and zero otherwise. For any complete sequence u put ℓₜ(u)=h_{uₜ}(w_{uₜ}ᵀy_{t,uₜ}(u)). A causal randomized learner chooses aₜ from past actions, observed losses and its randomness. It observes a fresh loss in [0,1] drawn from the fixed law for aₜ and its current weighted tally, conditionally on the history and the chosen action, with mean ℓₜ(a). Require α-repeated-exposure optimality (α-REO), meaning that some x* satisfies h_{x*}(‖w_{x*}‖₁)≤hₓ(wₓᵀy)+α for all arms x and every binary m-vector y with first coordinate 1. The learner knows K,m,T,α and the model class. Define L(u)=∑ₜℓₜ(u). Both learner and comparator start from empty history. Let R*α(K,m,T) be the infimum over these learners of the supremum over admissible fixed weights, loss maps and feedback laws of the expected complete policy regret L(a)−min_{u∈[K]^T}L(u).

$$
R^*_\alpha(K,m,T)\le\widetilde O\!\left(\sqrt{KT}+mK+\alpha T\right)
$$

Determine the order of the expected minimax regret uniformly across the stated ranges of K,m,T and α, up to universal constants and fixed logarithmic powers of K,m,T. In particular, when is the αT term in the known upper bound sharp, and when can it be improved? Malik, Igoe, Li and Singh explicitly ask about this optimality. They establish sharpness at α=0 and identify a positive-α regime. The supplied α is an upper bound on the possible violation of exact repeated-exposure optimality. The known m, known α and non-saturation horizon restriction are editorial conventions that isolate the statistical question. Computation is unrestricted.

## What the evidence establishes

- **Maillard & Munos · Apr 2011** · [Theorem 1 and Eq. (1), p. 3, p. 4](<https://proceedings.mlr.press/v15/odalric11a/odalric11a.pdf#page=4>) — With known history classes, Φ-UCB gives square-root regret in the horizon and the product of the action and history-class counts. The comparator evaluates a greedy choice at the learner’s realized history.
- **Warlop et al. · Dec 2018** · [Theorem 1 and Eq. (6), with Eq. (1) on p. 2, p. 5](<https://proceedings.neurips.cc/paper_files/paper/2018/file/210f760a89db30aa72ca258a3483cc7f-Paper.pdf#page=5>) — In a shift-register MDP with mean rewards that are bounded-parameter polynomials of a known recency statistic and sub-Gaussian noise, LINUCRL yields square-root-horizon regret against the optimal average reward, plus a lower-order memory cost. The bound depends on the degree through d+1-dimensional reward features.
- **Malik et al. · Jul 2022** · [Counterexample 2, §2.2, p. 5](<https://proceedings.mlr.press/v178/malik22a/malik22a.pdf#page=5>) — General stationary bounded-memory bandits without the tallying constraint can have worst-case complete policy regret of exponential order in the memory, up to horizon saturation and polynomial memory factors.
- **Malik et al. · Jul 2022** · [Proposition 1 and Appendix C, pp. 28–29, p. 7](<https://proceedings.mlr.press/v178/malik22a/malik22a.pdf#page=7>) — In the deterministic lower-bound construction for sufficiently large K, even an unweighted instance satisfying exact REO requires order mK regret in the minimax sense.
- **Malik et al. · Jul 2022** · [Theorem 2 and Appendix B, pp. 25–27, p. 11](<https://proceedings.mlr.press/v178/malik22a/malik22a.pdf#page=11>) — Their stochastic unweighted construction gives a √(mKT) lower scale for sufficiently large m in its stated horizon regime.
- **Clerici et al. · 25 May 2023** · [Theorem 1, with §2 and Appendix A.4, p. 7](<https://arxiv.org/pdf/2302.08345v2#page=7>) — For linear rewards under a known power of the past-action outer-product memory matrix, OFUL-memory yields a T^(3/4) regret bound against the optimal action sequence with dimension and memory factors, in the theorem’s horizon regime.
- **Malik et al. · Jul 2023** · [Proposition 2.2 and Appendix C, p. 17, p. 4](<https://proceedings.mlr.press/v202/malik23a/malik23a.pdf#page=4>) — For K=2 with unrestricted weighted losses and no effective REO restriction, the authors give a worst-case expected regret lower bound of order min(2^m,T)/m up to logarithms.
- **Malik et al. · Jul 2023** · [Theorem 3.1 and Statistical Optimality In Various Regimes, with §2.1, p. 2, p. 5](<https://proceedings.mlr.press/v202/malik23a/malik23a.pdf#page=5>) — Successive elimination obtains the displayed upper bound with high probability for known m. The authors cite the ordinary stochastic-bandit and deterministic mK lower scales for α=0, and the 2022 stochastic construction for a regime with α of order √(mK/T) up to logarithms. When m=1 the weighted model is an ordinary stochastic bandit for every α.
- **Malik · Nov 2024** · [§4.3.1 after Eq. (7), also §4.6, p. 56, p. 49](<https://ml.cmu.edu/research/phd-dissertation-pdfs/dhruvm_phd_mld_2024.pdf#page=49>) — The dissertation repeats the unresolved optimality question for the αT term and retains the positive-α regime already identified by the 2023 paper.
- **Ann et al. · 16 Aug 2026** · [Theorem 1 and Appendix F, with Theorem 2 on p. 8, p. 5](<https://arxiv.org/pdf/2608.15848v1#page=5>) — For the specified memory matrix and a bounded shared linear parameter, a sharper OFUL-memory analysis replaces T^(3/4) by √T, with dimension and memory factors. The generalized-linear extension also attains square-root horizon scaling under its link-function and warm-up assumptions.
- **Hwang et al. · 1 Oct 2026** · [Theorem 1 and §2, pp. 3–4, p. 7](<https://arxiv.org/pdf/2610.00911v1#page=7>) — For stable controlled latent linear dynamics with bilinear rewards and the open-loop sequence benchmark, block optimism improves the expected-regret horizon dependence from T^(2/3) to √T, with stability and dimension factors.
- **Liu & Jia · 5 Oct 2026** · [Theorems 1–2, pp. 8–9 and Eq. (1), p. 4, p. 8](<https://arxiv.org/pdf/2610.05659v1#page=8>) — With a known bounded matrix-valued memory map, d-dimensional unknown linear reward parameter and conditionally sub-Gaussian noise, RSM-LinUCB attains a high-probability bound of order dRS(M+1)+σd√T up to logarithms. The matching lower bound ranges over admissible action sets. R and S bound the map and parameter norms. The result retains a full d factor in the statistical term.

The question is joint in all four parameters. For m=1, the model is an ordinary stochastic bandit and α is immaterial. For α=1, the condition permits every weighted tallying instance. General finite-state MDP regret bounds can depend exponentially on the memory length through the number of history states. Prescribed linear memory features have their own dimension-dependent bounds. Neither smoothness of the loss functions nor monotone or distinct weights are required here. Unknown memory and computational efficiency are separate questions.

## Source

Dhruv Malik, Conor Igoe, Yuanzhi Li, Aarti Singh · [Weighted Tallying Bandits: Overcoming Intractability via Repeated Exposure Optimality](<https://proceedings.mlr.press/v202/malik23a/malik23a.pdf#page=5>) · ICML 2023 · Section 3.1, Statistical Optimality In Various Regimes, after Theorem 3.1, also Section 6, p. 8, p. 5.

[Original formulation · May 2023 preprint, p. 8](<https://arxiv.org/pdf/2305.02955v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-504) · [All questions](../../../README.md)
