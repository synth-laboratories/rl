# Can self-directed apple tasting remove the logarithmic mistake penalty?

FRL-489 · Revision 1 · Open question · Posed 4 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-489.html)

Learning theory › Self-directed learning · Adaptive ordering with one-sided label feedback · Expected total classification mistakes

A learner can choose which example to classify next and learns its true label only when predicting 1. A randomized algorithm achieves a bound without the extra logarithmic factor when the true concept is fixed in advance. Can this bound also hold when the adversary chooses labels in response to the selected examples?

## Formulation

Let X be a nonempty instance space and H a nonempty class of total binary functions on X. Let d=VC(H) be finite and positive. Assume H has infinite empty-set-centered star number, meaning that for every positive integer m there is an m-point subset on which H realizes the all-zero labeling and each labeling with exactly one positive point. The learner knows H and receives a finite multiset S of at most n instances from an adversary. In each round the learner samples a remaining occurrence using its observed history of selected instances and feedback, then samples a binary prediction using that history and the selected instance. The adversary samples the true label using only the previously selected instances with all their true labels, including concealed ones, and the current instance. The adversary receives no separate history of learner predictions and its label kernel has no argument for the current sampled prediction. The current label and prediction are sampled independently conditional on both parties’ histories and the selected instance. Both parties may randomize. Every possible history of true labels must be consistent with a single member of H, so repeated occurrences of a point have the same true label within that history. The learner receives the true label only on predicting 1, records a missing-label symbol otherwise, incurs one mistake for either kind of wrong prediction, and removes the selected occurrence. All occurrences must be predicted. Let M_opt(H,n) be the supremum over S of the infimum over randomized learners of the supremum over consistent adaptive adversaries of the expected total mistakes.

$$
\exists C>0\;\forall H\;\forall n\geq\max\{2,d\},\quad M_{\mathrm{opt}}(H,n)\leq C\sqrt{dn}
$$

Does the randomized learner have a uniform bound of order √(dn) against the adaptive adversary defined above? Here C is universal and d=VC(H). The authors ask more broadly whether the extra square-root logarithmic factor comes from adversary adaptivity, learner determinism, or both. This formulation selects the randomized-learner and adaptive-adversary branch, restricts attention to classes with infinite empty-set-centered star number, and takes n≥max{2,d}.

## What the evidence establishes

- **Raman et al. · Jun 2024** · [Theorem 9, Corollary 10 and Lemma 11 on pp. 7–8, p. 7](<https://proceedings.mlr.press/v247/raman24a/raman24a.pdf#page=7>) — With adversary-chosen example order, effective width determines the possible rates for realizable randomized learning. In particular the authors give an upper bound of order √(L(H)n) for finite Littlestone dimension L(H). Finite VC dimension alone need not imply finite Littlestone dimension.
- **Chase & Mehalel · 4 Jun 2025** · [Theorem 1.2, p. 5](<https://arxiv.org/pdf/2410.10404v2#page=5>) — For adversary-chosen example order, deterministic learners can require order √(dn log n) mistakes on classes of Littlestone dimension O(d). Randomized learners have an upper bound of order √(dn) for those classes. This establishes a logarithmic separation in the model with adversary-chosen order.
- **Devale et al. · 4 Nov 2026** · [Theorem 4.4 and Theorems 4.11–4.12 (pp. 14–16), p. 8](<https://arxiv.org/pdf/2611.06677v1#page=8>) — The deterministic self-directed algorithm gives at most 2√(dn log n)+1 mistakes against consistent adaptive adversaries. Theorems 4.11–4.12 state a square-root lower bound for infinite empty-set-centered star number. A publicly available automated review on Pith questions the justification of the strategy reductions in Theorem 4.11.
- **Devale et al. · 4 Nov 2026** · [Theorems 6.1–6.2 and Section 8 (p. 20), p. 18](<https://arxiv.org/pdf/2611.06677v1#page=18>) — With the true concept fixed in advance, randomized self-directed learning has at most 2√(dn)+1 expected mistakes. The authors acknowledge that Opus 5.5 produced the upper bound of Theorem 6.1. Their order-√(dn) lower-bound claim for a family of classes uses Theorem 4.11 and shares its proof-completeness caveat.
- **Wang · 15 Dec 2026** · [Theorem 1, p. 2](<https://zenodo.org/records/25238900/files/Rueco-Leaf-Testing.pdf?download=1#page=2>) — A December 2026 preprint claims a square-root logarithmic lower bound on excess mistakes even with a known pool and adaptive ordering, for a fixed countable class and noisy labels. Its agnostic guarantee concerns regret relative to a comparator.

The target is total mistakes under realizable labels on the supplied multiset. Agnostic regret with noisy labels, full label feedback, and games in which the adversary selects the example order have different guarantees.

## Source

Tanmay Devale, Reed Phillips, Arvind Ramaswami · [Self-Directed Apple Tasting](<https://arxiv.org/pdf/2611.06677v1#page=20>) · arXiv 2611.06677v1 · Section 9, second paragraph, question following the oblivious upper bound, p. 20.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-489) · [All questions](../../../README.md)
