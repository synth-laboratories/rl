# Can perturbed double oracle reach equilibrium in logarithmically many rounds?

FRL-498 · Revision 1 · Open question · Posed 16 Nov 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-498.html)

Optimization › Game-theoretic learning · Expanding-population zero-sum matrix games · Expected iterations

A game solver grows its policy population by adding responses to the current restricted equilibrium. Can random utility perturbations make this population grow efficiently even in the worst case?

## Formulation

Take a square two-player zero-sum matrix game M of order n≥2 with entries in [0,1]. The row player minimizes and the column player maximizes. For each fixed ε in (0,1/4), choose a family of atomless scalar perturbation laws Dₙ,ε for n≥2, and deterministic measurable restricted-equilibrium selectors, all before the particular game or starting pair is given. Each selector uses the current indexed restricted matrix only, including the admitted strategy indices. The law is common to both players and fixed throughout a run. Start with one arbitrary pure strategy for each player. On every round compute the selected exact mixed Nash equilibrium (p,q) of the restricted matrix. Stop if the unperturbed full-game gap maxⱼ(pᵀM)ⱼ−minᵢ(Mq)ᵢ is at most ε. Otherwise draw fresh independent vectors u and v with independent coordinates having the chosen law, independently of earlier rounds. Over all rows and columns, including those already admitted, admit one row minimizing (Mq)ᵢ−uᵢ and one column maximizing (pᵀM)ⱼ+vⱼ. Retain all admitted strategies. Let τ be the first successful solving round, counting the initial call as round 1 and counting rounds even when the drawn policies were already admitted. Set τ infinite if none succeeds.

$$
\sup_{M\in[0,1]^{n\times n},\,\mathrm{start}}\mathbb E[\tau_\varepsilon]\le C_\varepsilon(1+\log n),\quad n\ge2
$$

For each fixed ε, do there exist a finite Cε and the families of perturbation laws and selectors described above that satisfy this bound for all n≥2? The author-posed logarithmic-iteration question leaves these uniformity and tie-selection conventions implicit. The gap is checked before the perturbation draw, so a successful round requires no further draw. This editorial specialization treats full-vector perturbed-response access and the unperturbed gap check as available each round.

## What the evidence establishes

- **Hazan & Koren · 27 Jan 2016** · [Theorems 3–4 and Section 5 (pp. 7 and 22), p. 22](<https://arxiv.org/pdf/1504.02089v4#page=22>) — Under the ordinary unperturbed best-response and value-oracle model the worst-case runtime lower bound is Ω(√n/log³ n) at accuracy 1/4. Perturbing the whole vector of utilities provides a different form of oracle access.
- **Zhang & Sandholm · Aug 2024** · [Theorems 3.2–3.3, pp. 3–4, and Table 1, p. 3](<https://ijcai.org/proceedings/2024/0336.pdf#page=3>) — The bigger-number constructions give exponential expected rounds in compact non-tree game representations from random starts. One example has unique best responses and restricted equilibria on the reached rounds.
- **Dziwoki & Horčík · 14 Mar 2026** · [Theorems 6–7, pp. 5–6, and Theorem 3 p. 3, p. 5](<https://ojs.aaai.org/index.php/AAAI/article/download/38731/42693#page=5>) — The authors report logarithmic expected rounds for two specific bigger-number matrix families with differing uniform perturbations and the response and restricted-equilibrium selections analyzed there. Their Theorem 3 gives a logarithmic-in-n expected bound for restarted stochastic fictitious play using empirical averages.
- **Murthy et al. · 3 Dec 2026** · [Lemmas 3.1 and 3.3, p. 8](<https://arxiv.org/pdf/2612.05665v1#page=8>) — Learning strategy admission in a different matrix-game solver preserves finite termination. Its optimal full-context policy improves on classical double oracle in the stated sense and is not a logarithmic worst-case guarantee for perturbed responses.

The response vectors may use utilities of every pure action. The perturbation law is fixed independently of the game and the selector uses the current restricted indexed matrix. Unperturbed best-response access, adaptive or game-dependent noise laws, empirical-average play and alternative admission rules change the question.

## Source

Adam Dziwoki, Rostislav Horčík · [Perturbing Best Responses in Zero-Sum Games](<https://ojs.aaai.org/index.php/AAAI/article/download/38731/42693#page=7>) · AAAI 2026 · Conclusions, with perturbed response definitions on p. 2 and Algorithm 2 on p. 4, p. 7.

[Original formulation · November 2025 preprint, p. 7](<https://arxiv.org/pdf/2511.12523v1#page=7>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-498) · [All questions](../../../README.md)
