# FRL-347 · Deterministic Top Two explores every arm

## The exploration transient

Yes. For independent unit-variance Gaussian arms with pairwise distinct means, the empirical-best leader and transportation-cost challenger give sufficient exploration under the strict BOLD balance rule. Pull each arm once, then run the rule without scheduled exploration. At a fixed instance there are $\alpha,c,C>0$ such that the first time after which the empirical leader is always correct and each arm always has at least $\alpha t$ samples has tail bounded by $Ce^{-ct}$, with $t$ the number of pulls already made. The source round is $t+1$. Thus the first permanent round $N_0$ for the count floor $\sqrt{(t+1)/K}$ has finite expectation and an exponential tail. The linear bound also holds with any fixed nonnegative logarithmic penalty on the challenger count. [Manuscript §§1–2](manuscript.md#1-the-precise-rule-and-the-answers) · [Jourdan, §2.3.3](https://pepite-depot.univ-lille.fr/LIBRE/EDMADIS/2024/2024ULILB011.pdf#page=69)

With a unique winner and tied inferior means, the unpenalized rule still reaches permanent linear exploration almost surely, and the transient has no finite positive moment. With penalty $\lambda\log N_i$ for $\lambda>0$, let $r$ count the arms strictly above the highest tied inferior mean. The mean transient is finite exactly when $r\lambda\ge1$. Gaussian tail factors determine the higher-moment criteria and the pair-tie cases admit sharper tail estimates. [Manuscript §§3–5](manuscript.md#3-a-long-interval-without-a-large-challenger) · [AT2 and IAT2, p. 10](https://proceedings.neurips.cc/paper_files/paper/2024/file/7aebeabf3c031ab5395db836e0b73473-Paper-Conference.pdf#page=10)

## Allocation and stopping

The count error relative to the design fitted to the current means is tight at deterministic times and $O(\log t)$ almost surely. The estimated means and the allocation proportions obey a joint normal limit. The manuscript's pairwise likelihood test is $\delta$-correct at every fixed unique-winner instance. With $L=\log(1/\delta)$ and Gaussian characteristic time $c(\mu)$, its expected stopping time is $c(\mu)[L+\tfrac12\log L]+O(1)$ for distinct means or $r\lambda\ge1$. The half-log coefficient is sharp in the minimax sense on compact sets of distinct-mean vectors with interior. [Manuscript §§6–8](manuscript.md#6-how-closely-does-the-rule-follow-the-estimated-design)

The test attains the optimal pointwise normal stopping-time quantiles, including under the unpenalized rule with inferior ties. It also attains the two moderate-deviation rates unmodified for distinct means. With arbitrary inferior ties the attainment proof for those rates uses a balanced initial batch sized to the deviation scale. [Manuscript §9](manuscript.md#9-which-procedures-can-finish-early)

## Evidence

The [verification scope](review/scope.md) identifies 166 Lean theorems, including the finite mean and exponential tail for the exact $N_0$ in the frozen question. It describes the stochastic extensions proved in the manuscript and the supporting steps checked in Lean. The [exercise](exercise.md) derives the count comparison and its role in the exploration proof. The [literature review](review/literature.md) traces the preceding exploration, design and testing results. Human technical review is pending. Priority remains unestablished.
