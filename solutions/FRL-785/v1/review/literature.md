# Literature and Novelty Review · FRL-785

**Audit date** 2026-12-26
**Status** No matching analytic separation or combined characterization was located in the targeted search. Human technical review is pending. No priority claim is made.

---

## 1. Primary Source and Exact Open Question

Marlos C. Machado, André Barreto, Doina Precup, and Michael Bowling, *Temporal Abstraction in Reinforcement Learning with the Successor Representation*. The preprint first appeared on 12 October 2021. The reviewed edition is JMLR 24(80), February 2023, §6.2, pp. 19–20, with Fig. 9. In ten four-room start–goal tasks, primitive Q-learning used fixed ε-greedy exploration and selected uniformly from the available primitives and options when exploring. It credited primitive actions executed during a call. Four eigenoptions accelerated learning in these tasks, whereas the point-initiation covering options did not yield an improvement in the reported comparison. Section 6.2 conjectures that eigenoptions improve the effectiveness of random walks and links the explanation to sparse initiation and Liu–Brunskill. The paper does not state the catalog's explicit exponential and polynomial rates or its polylogarithmic option budget. Appendix E treats online discovery empirically, Appendix F discusses asymmetric successors, and Theorem 2's SR–normalized-Laplacian correspondence is scoped to symmetric deterministic dynamics. [2021 preprint v1](https://arxiv.org/abs/2110.05740v1) · [2023 journal PDF](https://jmlr.org/papers/volume24/21-1213/21-1213.pdf)

Section 6.1 already observes that frequent broad option calls can pull a random walk away from states far from option termination sites. It measures this through diffusion time, including the impact of hard-to-reach state pairs on the mean. The reset theorem here quantifies that mechanism for a missing primitive action and gives an exponential covering-length example. [Journal PDF, pp. 18–19](https://jmlr.org/papers/volume24/21-1213/21-1213.pdf#page=18)

Yao Liu and Emma Brunskill, *When Simple Exploration is Sample Efficient: Identifying Sufficient Conditions for Random Exploration to Yield PAC RL Algorithms*, 2018, Definition 1 and Theorems 2–3. Their definition uses a joint covering event for **all** pairs, from any initial pair. Their primitive random-walk theorem bounds this quantity using stationary mass and a directed Laplacian, and the learning-rate theorem connects joint coverage to a Q-learning guarantee for a specified schedule. The frozen question instead writes a per-pair median, which the manuscript relates to the joint event by decision-block repetition. Neither the Liu–Brunskill kernel nor its theorem uses a library of call-and-return options. [EWRL paper](https://arxiv.org/pdf/1805.09045)

---

## 2. Core Cited Evidence in question.json

| Source | Dated comparison |
| --- | --- |
| **FRL-785-E1** · Machado et al. (2021 / 2023), §6.2, pp. 19–20 | Gives the primitive-only value table, exploration setup and empirical motivation summarized above. It does not prove a state–action covering-length separation or specify a transition family. [Journal PDF, §6.2](https://jmlr.org/papers/volume24/21-1213/21-1213.pdf#page=19) |
| **FRL-785-E2** · Jinnai, Park, Abel, and Konidaris (June 2019), §4 and Theorem 2 | Installs a virtual graph edge between Fiedler extrema and realizes it as two opposite point options. Theorem 2 improves a bound on **expected state cover time** on the augmented graph under a uniform neighbor walk and a simple second eigenvalue. Its printed bound includes $n^2\ln n$. The algorithm and its bound do not analyze primitive actions visited during options under a biased MDP's actual transitions. [ICML paper, §4](https://proceedings.mlr.press/v97/jinnai19b/jinnai19b.pdf#page=4) |
| **FRL-785-E3** · Klissarov, Bagaria, Luo, Konidaris, Precup, and Machado (September 2026), §§4.2, 4.9.1 | Surveys spectral and exploration objectives. Distinguishes approximation guarantees on known graphs, online incremental discovery, and unresolved exploration guarantees. It separately describes regret with fixed options and PAC-style transfer. [Survey v2, pp. 61–64](https://arxiv.org/pdf/2506.14045v2#page=61) |

---

## 3. Related Spectral and Sample-Complexity Literature

| Work | Verified relevance and difference |
| --- | --- |
| **Even-Dar and Mansour (December 2003)**, *Learning Rates for Q-learning* | Proves convergence bounds with specified learning-rate schedules and coverage. The resulting rate depends on the schedule, so it does not identify the performance of the constant-rate experiment or prove that options improve coverage. [JMLR PDF](https://jmlr.csail.mit.edu/papers/volume5/evendar03a/evendar03a.pdf) |
| **Chen and Saloff-Coste (May 2013 preprint)**, *Spectral Computations for Birth and Death Chains*, Lemma 2.1 and Proposition 2.2 | Establishes strict monotonicity for the eigenfunction corresponding to the first positive eigenvalue of the weighted path Laplacian. The same property underlies the positive witness. The paper does not derive eigenoption policies, an initiation-set threshold, or a call-and-return covering-length comparison. [Primary preprint](https://arxiv.org/pdf/1305.0353) |
| **Brunskill and Li (June 2014)**, *PAC-inspired Option Discovery in Lifelong Reinforcement Learning* | Analyzes option discovery and PAC sample complexity across a distribution of tasks. The object is lifelong transfer with a sufficient option set and assumptions about its usefulness across tasks. This does not imply a random-walk visitation threshold on a single MDP. [ICML paper](https://proceedings.mlr.press/v32/brunskill14.pdf) |
| **Fruit and Lazaric (April 2017)**, *Exploration–Exploitation in MDPs with Options* | Gives regret bounds for an optimistic SMDP learner with fixed options and compares MDP versus SMDP performance. Its learning controller, regret objective, and SMDP horizon differ from uniformly sampled options and primitive-pair cover events. [AISTATS paper](https://proceedings.mlr.press/v54/fruit17a/fruit17a.pdf) |
| **Machado, Bellemare, and Bowling (August 2017)**, *A Laplacian Framework for Option Discovery in Reinforcement Learning* | Introduces Laplacian eigenpurpose options and uses state diffusion time for exploration. Broad reach and different timescales motivate the method. The path separation in the manuscript concerns finite-time worst-pair primitive coverage. [ICML paper](https://proceedings.mlr.press/v70/machado17a/machado17a.pdf) |
| **Jinnai, Park, Machado, and Konidaris (April 2020)**, *Exploration in Reinforcement Learning with Deep Covering Options* | Extends cover-time-based discovery to learned Laplacian eigenfunctions and reports online deep-RL exploration gains. The results concern learned abstractions and exploration performance rather than a marginal or joint primitive state–action covering guarantee for point options. [ICLR author PDF](https://cs.brown.edu/people/gdk/pubs/deep_covering_options.pdf) |
| **Klissarov and Machado (July 2023)**, *Deep Laplacian-based Options for Temporally-Extended Exploration* | Studies online representation and option discovery under function approximation and empirically evaluates deep variants. Does not give the tabular signed-mode versus point-option exponential separation. [ICML paper](https://proceedings.mlr.press/v202/klissarov23a/klissarov23a.pdf) |
| **Theophilou and Şimşek (December 2025)**, *Novel Exploration via Orthogonality* | Uses visitation-dependent spectral directions and discusses asymmetric environments. Its modified Laplacian and exploration rule differ from fixed plain SR or combinatorial eigenoptions; the present counterexamples do not rule out the modified construction. [NeurIPS proceedings record](https://doi.org/10.52202/085713-4322) · [Author PDF](https://openreview.net/pdf/4b70763075bfd009be48bc0c87730c8241eb0087.pdf) |

---

## 4. Search Coverage Summary

Targeted searches on 2026-12-26 used public web and arXiv full-text search. Queries included the following.

- **eigenoptions "covering length" Machado Liu Brunskill polynomial exponential initiation set options reinforcement learning proof**
- **"covering length" "eigenoptions" "exponential" reinforcement learning**
- **"eigenoptions" "combination lock" exploration successor representation theoretical counterexample**
- **spectral eigenoptions exploration exponential polynomial cover time birth death chain covering options initiation set**
- **"covering length" options eigenoptions site:arxiv.org OR site:openreview.net OR site:proceedings.mlr.press polynomial exponential Machado**
- **strictly monotone second eigenvector birth death chain monotonic eigenfunction spectral gap path Chen Saloff Coste**
- **"Novel Exploration via Orthogonality" Theophilou Simsek arxiv NeurIPS 2025**
- **Fruit Lazaric 2017 exploration exploitation options regret UCRL SMDP ICML primary pdf**

The search included the primary papers' conjecture, definitions, and references, relevant PMLR and NeurIPS records, and searches for cited subsequent work on spectral options. The reviewed evidence already contains the birth–death monotonicity ingredient, the option construction, the original qualitative conjecture, and the distinct augmented-graph cover bound. No matching proof of the biased-path state–action separation, optimal multiwell initiation budget, or combined reset and fixed-leading-mode obstructions was located. The search is finite and the results are limited to the explicitly stated option and controller models.
