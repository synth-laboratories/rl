# Literature review · FRL-767

Chen et al. give episodic variance-based regret analysis with known structure and a logarithm involving the flat state and action counts. Tian, Qian and Sra identify structure-dependent lower bounds including under influence-loop hypotheses. The manuscript retains the flat logarithm in its leading upper bound and gives a separate lower example with acyclic dependencies. [Chen et al.](https://arxiv.org/abs/2008.13319) · [Tian, Qian and Sra](https://arxiv.org/abs/2006.13405)

Rosenberg and Mansour give oracle-efficient learning with unknown structure in continuing average-reward factored MDPs, as well as a known-structure lower bound. Their oracle allows enlarged instances. The episodic comparison here specifies an exact first-action oracle on auxiliary instances and uses the configuration-reachability verifier to implement its queries. The same argument does not establish efficiency for approximate or graph-preserving planners. [Rosenberg and Mansour](https://arxiv.org/abs/2009.05986) · [Liberatore](https://cdn.aaai.org/AAAI/2002/AAAI02-041.pdf)

Foster, Han, Qian and Rakhlin already prove an uncapped adaptive Hellinger estimate in Lemma F.2. Here the checked tree argument also controls the divergence by the expectation of a pathwise clipped sum, a distinction used in the unknown-scope accounting. [Foster et al., Lemma F.2](https://papers.neurips.cc/paper_files/paper/2024/file/4b6908c6695009dd84846e273d6c2607-Paper-Conference.pdf#page=28)

The search covered known and unknown factor scopes, graph-dependent lower bounds, exact planning oracles and adaptive trajectory divergences. Human technical review is pending. Priority remains unestablished.
