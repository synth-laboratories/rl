# Can state-only logs separate trace and reset learning exponentially?

FRL-482 · Revision 1 · Open question · Posed 11 Jun 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-482.html)

Learning theory › State-only hybrid learning · Finite-horizon MDP · Online sample complexity separation

A dataset containing only states can reveal where a good policy goes, even if no policy could have generated the whole dataset. Can finding a good policy still require exponentially more interaction from the ordinary start of each episode than from arbitrary states?

## Formulation

For each horizon H consider a common family of fully observed finite episodic MDPs with a bounded number of actions, known state labels and a known common initial distribution. The transition probabilities and deterministic reward tables rₕ(s,a) ∈ [0,1] are unknown. The learner is given common finite stagewise classes Fₕ containing Qₕ^π for all deterministic Markov policies π on every model, with log |Fₕ| polynomial in H. Both learners receive the exact same stagewise state distributions μₕ for the instance being learned. These distributions may vary across models and contain no action, reward or linked transition data. Suppose some optimal deterministic Markov policy π* satisfies dₕ^π*(s) ≤ C μₕ(s) for an absolute constant C at every stage and state. The collection μ must be inadmissible, meaning there is no policy that induces all its marginals. A trace learner can start fresh episodes from the initial distribution and observe the rewards and successor states along each trajectory. A reset learner can additionally request a fresh one-step reward and successor from any queried stage, state and action. Both may use arbitrary adaptive randomization, computation and final policies. Count each observed environment transition as one online interaction.

$$
N_{\mathrm{reset}}(H,\varepsilon)\le H^{O(1)},\qquad N_{\mathrm{trace}}(H,\varepsilon)\ge 2^{\Omega(H)}
$$

Do there exist such families and a fixed positive accuracy ε for which one reset algorithm guarantees ε-optimal expected return on every member with probability at least 3/4 after polynomially many online interactions, while every trace algorithm with the same guarantee requires exponentially many online interactions in the worst case? The constant accuracy and confidence, exponential horizon dependence, finite common value classes and exact marginal laws make the authors’ information-theoretic separation question quantitative. Exact laws strengthen the information available to both learners compared with a finite dataset. The polynomial reset bound must be independent of state-space size.

## What the evidence establishes

- **Song et al. · Jul 2024** · [Propositions 5.1 and 5.2, pp. 5–6, p. 5](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/song24a/song24a.pdf#page=5>) — Their examples show that reproducing inadmissible state distributions can demand exponentially many ordinary trajectories, and that a policy chosen to match them can miss valuable states. The authors identify a separation for unrestricted policy learning as a further question.
- **Song et al. · Jul 2024** · [Theorem 5.2 and Remark 5.1, p. 7](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/song24a/song24a.pdf#page=7>) — FOOBAR matches reset-based learning up to policy-class complexity under discriminator-relative admissibility and completeness, with finite all-policy value classes and a suitable policy class.
- **Mhammedi et al. · 26 Apr 2024** · [Theorem 3.1, p. 5](<https://arxiv.org/pdf/2404.15417v2#page=5>) — Local simulator access suffices for sample-efficient learning with all-policy coverability and optimal Q-function realizability. The observation-only logged coverage condition here concerns an optimal policy.
- **Weisz et al. · Dec 2023** · [Theorem 4.1, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2023/file/b973a107336177a274069cefb011244c-Paper-Conference.pdf#page=6>) — Linear all-policy Q realizability permits polynomial sample complexity using ordinary online access alone. The proposed separation allows general finite value classes without a supplied low-dimensional linear representation.
- **Li · 7 Aug 2026** · [Theorems 1–3 and proof-scope discussion on p. 3, p. 2](<https://arxiv.org/pdf/2608.07772v1#page=2>) — An August 2026 preprint reports exponential hardness for proper deterministic learners under policy-class realizability and reset-distribution access. The supplied representation is a policy class, and reset queries sample from given distributions. These lower bounds leave arbitrary learners supplied with all-policy value classes and arbitrary state resets outside their scope.
- **Ke et al. · 28 Feb 2026** · [Theorem 1 and Assumption 1, p. 7](<https://arxiv.org/pdf/2603.00716v1#page=7>) — Frozen Policy Iteration gives computationally and statistically efficient ordinary online learning with deterministic transitions and a supplied low-dimensional linear representation of policy values. Its extension to bounded eluder dimension also requires more structure than finite class cardinality alone.

A trace lower bound with exact marginals would also apply to learners who only receive samples of those marginals. Trace efficiency with exact marginals alone would leave the finite-data case open. Known positive results use discriminator-relative admissibility and completeness, or a supplied low-dimensional linear representation of all policy values.

## Source

Yuda Song, J. Andrew Bagnell, Aarti Singh · [Hybrid Reinforcement Learning from Offline Observation Alone](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/song24a/song24a.pdf#page=9>) · ICML 2024, PMLR 235 · Section 7, first open problem, following Propositions 5.1 and 5.2 on pp. 5–6, p. 9.

[Original formulation · June 2024 preprint, p. 11](<https://arxiv.org/pdf/2406.07253v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-482) · [All questions](../../../README.md)
