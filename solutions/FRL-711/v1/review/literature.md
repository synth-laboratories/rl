# Literature review · FRL-711

Asadi et al. establish strongly polynomial fixed-discount results for box and total-variation uncertainty. Zhong and Ye give fixed-discount algorithms and LP representations. These results provide the baseline for arithmetic bounds under the two norms. The input-discount claim here uses the ability to add mass anywhere in the full simplex. [Box uncertainty](https://arxiv.org/abs/2601.23229) · [Total variation](https://arxiv.org/abs/2605.07459) · [Zhong and Ye](https://arxiv.org/abs/2610.02131)

Suilen and Pérez give exact polynomial bit complexity for substantially more general row polyhedra with a binary discount. The manuscript seeks a dimension-only arithmetic bound with polynomial intermediate rational bit lengths on the stated subclasses. [Suilen and Pérez](https://arxiv.org/abs/2612.22698)

The symbolic simulation relies on OpenAI's strongly polynomial LP algorithm and its pricing and compression results. An ordinary LP solver at each explicit payment gives the direct comparison oracle. The additional work is to simulate the relevant LP comparisons at the hidden payment while bounding both arithmetic steps and bit sizes. General LP bounds alone do not certify that simulation. [OpenAI, Theorem 1 and §3.4](https://mathcommunity.github.io/oai-math-revised/papers/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf#page=13) · [December LP refinement](https://arxiv.org/abs/2612.15390)

Fresh searches covered full-simplex robust planning with variable discount, fixed-discount algorithms, exact rational complexity, and scalar simulation of strongly polynomial LP. Human technical review is pending. Priority remains unestablished.
