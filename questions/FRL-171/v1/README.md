# Is safety decidable when a state distribution must avoid the boundary?

FRL-171 · Revision 1 · Conjecture · Posed 9 Jul 2018 · [FrontierRL](https://frontierrltheory.com/questions/frl-171.html)

Planning › Distributional control · Finite MDP · Decidability

A controller can sometimes keep an entire state distribution in a safe region indefinitely. Does an exact decision procedure survive if the safe region excludes some boundary points? The authors expect decidability to extend to mixed boundaries.

## Formulation

The input is a known finite MDP with rational transition probabilities and a convex region H in the state probability simplex. Finitely many rational linear inequalities, which may be strict or weak, define H. The controller may choose the initial distribution in H. At each integer time t it may choose a stochastic rule π_t with separate action probabilities at each state. Multiplying the current distribution by the transition matrix induced by π_t gives the next distribution. The objective is membership in H at every time. A strict inequality may have positive slack that tends to zero.

$$
\exists\mu_0\in H,\, (\pi_t)_{t\ge0}\quad \forall t\ge0,\qquad \mu_{t+1}=\mu_tP_{\pi_t}\in H
$$

Decide whether an initial distribution and an infinite sequence of rules with this property exist for a given input. This is the existential case of the authors’ proposed extension to regions with strict and weak boundaries.

## What the evidence establishes

- **Akshay et al. · 9 Jul 2018** · [Theorem 3.1, p. 5](<https://hal.science/hal-01933978v1/file/AGV18.pdf#page=5>) — For a closed convex safe region described by linear inequalities, deciding whether there is some safe initial distribution is P-complete.
- **Akshay et al. · 9 Jul 2018** · [Theorem 4.1, p. 6](<https://hal.science/hal-01933978v1/file/AGV18.pdf#page=6>) — With strict and weak boundaries and no access to the current state when choosing actions, the corresponding question for probabilistic finite automata is undecidable.
- **Akshay et al. · 26 May 2023** · [Theorem 4 and Section 6, uninitialized case, p. 15](<https://arxiv.org/pdf/2305.16796v1#page=15>) — Affine invariant synthesis is complete relative to the stated certificate and policy classes. The method can also search for an initial distribution.
- **Akshay et al. · Aug 2024** · [Section 5, Theorem 3, and Section 6, p. 6](<https://ijcai.org/proceedings/2024/0001.pdf#page=6>) — The reach-avoid synthesis method allows strict safe-set constraints. Completeness for memoryless policies requires an affine certificate, and the extension to distribution-dependent policies is sound and incomplete.

Initialized safety supplies the initial distribution as part of the input, which changes the quantifiers even for a closed safe region.

## Source

S. Akshay, Blaise Genest, Nikhil Vyas · [Distribution-based objectives for Markov Decision Processes](<https://hal.science/hal-01933978v1/file/AGV18.pdf#page=11>) · LICS 2018, HAL copy · Section 8, final paragraph before References, p. 11.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-171) · [All questions](../../../README.md)
