# Does an oblivious adversary force optimal-order regret in bandits with expert advice?

FRL-346 · Revision 1 · Conjecture · Posed 31 Oct 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-346.html)

Learning theory › Bandit expert advice · Oblivious adversary · Expected regret

In a bandit game, several advisors recommend actions before the learner chooses. Can a loss and advice schedule fixed in advance force as much regret as one that responds to the learner’s past actions?

## Formulation

Fix K≥3 arms, N≥2K experts and T≥K ln(N/K) rounds. An oblivious adversary fixes all expert recommendations e_t(j)∈[K] and binary arm losses ℓ_t(i)∈{0,1} before play. On round t the learner sees all N current recommendations and chooses any arm I_t using those recommendations, past observations and private randomness. It observes only the loss ℓ_t(I_t). Regret is the learner’s cumulative loss minus the least cumulative loss of any fixed expert following its own recommendations. Define R*_{obl}(T,K,N) as the infimum over randomized learners of the supremum over fixed advice and loss tables of expected regret. The learner knows K, N and T.

$$
R^*_{\mathrm{obl}}(T,K,N)=\Omega\!\left(\sqrt{TK\log(N/K)}\right)
$$

Does a universal positive constant give this lower bound for every admissible triple T,K,N? The authors conjecture their adaptive lower bound also holds when advice and losses are committed in advance. They specifically propose the distribution used by Ito as a possible witness. K≥3 follows the corrected formulation of their adaptive theorem in the public Lean companion and is an editorial restriction here.

## What the evidence establishes

- **Chase et al. · Jun 2026** · [Theorem 5, p. 11](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/chase26a/chase26a.pdf#page=11>) — The paper establishes the displayed order of lower bound against an adaptive adversary. Its public Lean companion lists a corrected adaptive pseudo-regret theorem for K≥3 and leaves the oblivious conjecture outside its statement.
- **Ito · Dec 2024** · [Theorem 2 and Section 2.1, p. 5](<https://papers.neurips.cc/paper_files/paper/2024/file/7169e48889a07662f4168e3911c4a69e-Paper-Conference.pdf#page=5>) — A lower bound of the same order is established against a restricted learner that selects an expert before seeing current advice. The conjecture concerns a learner allowed to use that advice.
- **Seldin & Lugosi · Dec 2016** · [Theorem 1, p. 3](<https://ewrl.wordpress.com/wp-content/uploads/2016/11/ewrl13-2016-submission_13.pdf#page=3>) — For N a power of K and a suitable horizon, fixed expert advice and a distribution over losses give a lower bound of order √(KT log N / log K) even when the learner can use current advice.
- **Kale · Jun 2014** · [Theorem 2 (all N expert recommendations queried), p. 6](<https://proceedings.mlr.press/v35/kale14a.pdf#page=6>) — With all advice visible, PolyINF achieves an upper bound of order √(KT log(N/K)) on regret in the precommitted adversary model when N≥2K.

Allowing the adversary to revise future expert recommendations and losses in response to earlier actions gives a different minimax game.

## Source

Zachary Chase, Shinji Ito, Idan Mehalel · [A Tight Lower Bound for Non-stochastic Multi-armed Bandits with Expert Advice](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/chase26a/chase26a.pdf#page=12>) · COLT 2026, PMLR 336 · Section 7, first paragraph, p. 12.

[Original formulation · 2025 preprint, p. 11](<https://arxiv.org/pdf/2511.00257v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-346) · [All questions](../../../README.md)
