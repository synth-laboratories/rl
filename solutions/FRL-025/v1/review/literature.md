# Prior work · FRL-025 v1

**Assessment on 21 December 2026.** No prior disproof of this precise comparison was located in the sources checked. Priority is unestablished. The elementary ingredients of the construction are standard.

## Closest claims

- **Original question.** Bastien Dubail, Stefan Stojanovic and Alexandre Proutière, [arXiv 2509.05193v1, Appendix G.2, pp. 55–56](https://arxiv.org/pdf/2509.05193v1#page=56), [NeurIPS 2025, pp. 54–55](https://papers.nips.cc/paper_files/paper/2025/file/68c5d2f918adf5638071fd4191c91145-Paper-Conference.pdf#page=54) and [v3, pp. 45–46](https://arxiv.org/pdf/2509.05193v3#page=45). Lemma 15 treats normal operators. The authors ask how far the comparison extends. Revision 1 tests its transition inequality for general stationary chains. The counterexample rules out all constant factors. The paper’s discounted statement uses a shifted row norm and its proof ends with a transition row norm. We tested both separately.
- **Potential positive result.** [Theorem 2](https://arxiv.org/pdf/2509.05193v3#page=7) bounds the mixing statistic. [Equations 11–12](https://arxiv.org/pdf/2509.05193v3#page=18) express the weighted norm identities. Bounding that statistic alone cannot control the left singular functions of a different power. The counterexample keeps the statistic fixed.
- **Neighboring matrix estimates.** [Arizmendi and Arizmendi, Lemma 7](https://arxiv.org/pdf/2106.16044v1#page=5) compare vertex energies with degrees for one directed graph. This is a different comparison from relating a weighted row of one power to the modulus of the next. The [TrureTuring six-vertex path](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/SpectralGraph/GuerreroVertexEnergyDegreeBounds.html) concerns adjacency and normalized Laplacian energies of symmetric matrices. Its six vertices alone do not give this example.

## Search record

GPT-6.3 Astra checked the arXiv version history, NeurIPS and indexed OpenReview material, arXiv full text, public web results, author and seminar listings, and indexed GitHub, Lean and AI proofs. Searches included the title, paper identifier, “Lemma 15”, “shifted successor measures”, “nonnormal Markov chains”, “singular concentration”, “row norm”, “left singular functions” and “vertex energy”. Searches over non-indexed discussions and recent work are incomplete. An earlier separation under the stated stationary inner product, even in a paper using different terminology, would warrant a prior-solution credit.
