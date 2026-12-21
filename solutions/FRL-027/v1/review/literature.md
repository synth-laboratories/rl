# Prior work · FRL-027 v1

**Assessment on 21 December 2026.** No earlier matching counterexample was located for the specified update and comparator. The original authors discuss possible extra assumptions. This search cannot establish priority.

## Closest claims

- Thomas Rupf, Marco Bagatella, Marin Vlastelica and Andreas Krause, [Optimistic Task Inference for Behavior Foundation Models, v1](https://arxiv.org/pdf/2510.20264v1#page=5), [v2, Section 7](https://arxiv.org/pdf/2510.20264v2#page=10) and [ICLR 2026, Proposition 5](https://proceedings.iclr.cc/paper_files/paper/2026/file/6a616eeef41984f3bb23f81c3b9cb689-Paper-Conference.pdf#page=16). The procedure updates after rewards. The regret proof holds the selected task for an episode. The later discussion identifies the extension to stepwise selection.
- The [ICLR review](https://openreview.net/forum?id=m5byThUSNE&noteId=9Hf9a1RnIC) requests that extension. The [authors’ response](https://openreview.net/forum?id=m5byThUSNE&noteId=2lMT6zY7TO) discusses the gap and extra conditions. The date in the library refers to creation of the response. Direct reading can be challenge-gated. We also checked the [archived public review record](https://huggingface.co/datasets/MlouisBE/iclr-rebuttal-analysis/blob/4af715e4725ecd57cc95684b465114958b83f625/data/raw/ICLR.cc_2026.json).
- [Exploration and Online Transfer with Behavioral Foundation Models, Lemma 3.1 and Eqs. 1–6](https://arxiv.org/pdf/2606.29980v2#page=5) controls gaps evaluated as if a selected policy continued from each visited state. It uses an infinite horizon and next-state rewards. Those evaluated gaps differ from actual returns of a switching policy up to reset.

## Search record

GPT-6.3 Astra compared the two arXiv versions, conference paper, indexed OpenReview material, author publication listings, arXiv full text and web results, and indexed GitHub and AI proof archives. Queries combined the title and identifier with “replanning”, “linear regret”, “every step”, “within episode”, “optimistic task inference”, “successor features” and “counterexample”. Coverage of private correspondence, search-gated and newly posted material is incomplete. An earlier result for the same current-state reward, full moving window, per-action inference and actual episodic return would trigger a reassessment.
