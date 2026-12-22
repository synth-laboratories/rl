# Can an adaptive bandit-feedback adversary multiply realizable mistakes by the label count?

FRL-477 · Revision 1 · Open question · Posed 12 Feb 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-477.html)

Learning theory › Bandit-feedback classification · Weakly realizable online prediction · Expected mistake ratio

A learner receiving only correctness feedback may face a more difficult adversary when the data are determined during play. Can this cost reach a factor proportional to the number of labels even for learning ordinary functions?

## Formulation

Let H be a known class of total functions X→[k], k≥2, with some x supporting all k labels across H. In each round the learner sees xₜ, announces a distribution πₜ determined by xₜ and the past inputs, predictions and correctness bits, draws its label and gets only its correctness bit. An oblivious adversary fixes a finite labeled sequence realized by a single h∈H. An adaptive adversary chooses xₜ from past inputs, predictions and correctness bits, sees πₜ and chooses a true-label law before the current prediction is sampled. The two labels are sampled independently given the announced distributions. At every realizable feedback history and for every πₜ, each supported true label y must satisfy h(xₜ)=y for some h∈H that agrees with every past correctness bit. The witness may depend on the history and y. Define M_obl(H) and M_adap(H) as the respective minimax expected total mistakes, without a fixed horizon.

$$
\exists c>0\ \forall k\ge2\ \exists\mathcal H:\quad 0<M_{\rm obl}(\mathcal H)<\infty,\quad M_{\rm adap}(\mathcal H)\ge ckM_{\rm obl}(\mathcal H)
$$

Can a sequence of ordinary total-function classes with k labels witness this linear adaptivity gap with one universal c? The adaptive game uses the weak realizability and distribution reveal order of Appendix A, with consistency of every supported label against past correctness feedback, even for histories off the realized play. The positive finite denominator specifies a nontrivial separation.

## What the evidence establishes

- **Filmus et al. · Dec 2024** · [Theorem 1.2, p. 4](<https://proceedings.neurips.cc/paper_files/paper/2024/file/ea2f5244b30cefefa66f1813693ca2dc-Paper-Conference.pdf#page=4>) — For all concept classes the adaptive mistake bound is at most a universal constant times k log k times the oblivious one.
- **Filmus et al. · Dec 2024** · [Theorem E.1, p. 25](<https://proceedings.neurips.cc/paper_files/paper/2024/file/ea2f5244b30cefefa66f1813693ca2dc-Paper-Conference.pdf#page=25>) — For general pattern classes the lower bound gives a linear-in-k adaptivity gap. Its construction uses a class of constant functions with an allowance for inconsistent examples.
- **Filmus et al. · Dec 2024** · [Theorem 1.5, p. 5](<https://proceedings.neurips.cc/paper_files/paper/2024/file/ea2f5244b30cefefa66f1813693ca2dc-Paper-Conference.pdf#page=5>) — A known separation using an ordinary concept class concerns deterministic versus randomized learning and therefore does not establish the adaptive-versus-oblivious separation.
- **Raman et al. · Feb 2024** · [Theorem 2, p. 3](<https://proceedings.mlr.press/v237/raman24a/raman24a.pdf#page=3>) — Finite bandit Littlestone dimension gives a sublinear agnostic regret rate against an oblivious adversary as a function of the horizon. It does not compare the two realizable unbounded-horizon mistake bounds.

Allowing general pattern classes or even a budget of disagreements with a concept changes the class of available adversary strategies.

## Source

Yuval Filmus, Steve Hanneke, Idan Mehalel, Shay Moran · [Bandit-Feedback Online Multiclass Classification: Variants and Tradeoffs](<https://proceedings.neurips.cc/paper_files/paper/2024/file/ea2f5244b30cefefa66f1813693ca2dc-Paper-Conference.pdf#page=10>) · NeurIPS 2024 · Section 4.1, The price of adaptivity for concept classes; Theorem 1.2 and Appendix E.1, p. 10.

[Original formulation · February 2024 preprint, p. 30](<https://arxiv.org/pdf/2402.07453v1#page=30>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-477) · [All questions](../../../README.md)
