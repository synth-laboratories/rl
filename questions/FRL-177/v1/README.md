# Which finite return statistics have exact Bellman recursions?

FRL-177 · Revision 1 · Open question · Posed 11 Mar 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-177.html)

Representation learning › Distributional policy evaluation · Known finite MDP, undiscounted · Exact recursion

A Bellman backup can update the mean return or the worst possible return from the corresponding values at successor states. Which finite vectors of return statistics admit this kind of exact update?

## Formulation

Evaluate a fixed Markov policy in a known undiscounted MDP with finite state and action spaces and any finite horizon. Rewards are deterministic given the state, action and successor. Write F for the finitely supported probability laws on the real line and τᵣν for the law of X+r when X has law ν. Let U map F into ℝᵐ for a fixed finite m, independent of the model and horizon. A one-step return law mixes shifted successor laws νᵢ with probabilities pᵢ given by the policy and transitions and real rewards rᵢ.

$$
U\!\left(\sum_i p_i\tau_{r_i}\nu_i\right)=\Phi_{p,r}\bigl(U(\nu_1),\ldots,U(\nu_n)\bigr)
$$

Characterize the maps U such that for every n≥1, every probability vector p of length n and every r∈ℝⁿ, there is an update Φₚ,ᵣ for which the identity holds for all ν₁,…,νₙ in F. The thesis asks for a closed-form update and leaves the allowed operations unspecified. The display uses the algebraic closure condition from Garivier’s later talk specialized to these return laws and rewards.

## What the evidence establishes

- **Marthe · 11 Mar 2026** · [Equations (3.2)–(3.3) and Proposition 3.2, p. 73](<https://amarthe.github.io/files/manuscrit.pdf#page=73>) — The minimum and maximum over successors of positive probability give exact updates for both support endpoints. The lower endpoint determines whether the return is nonnegative almost surely.
- **Rowland et al. · Jun 2019** · [Theorem 4.3 and Lemma 4.4, p. 6](<https://proceedings.mlr.press/v97/rowland19a/rowland19a.pdf#page=6>) — For discounted policy evaluation, exactly closed vectors of expected-utility coordinates span successive moments once the constant is adjoined. The particular categorical and quantile vectors studied there fail exact closure.
- **Garivier · 5 Nov 2026** · [Slide 37, Theorem (Bellman-closed families), with the general definition on PDF p. 37, p. 41](<https://perso.ens-lyon.fr/aurelien.garivier/talks/2611_Garivier_WIAS.pdf#page=41>) — For vectors of continuous expected utilities in the undiscounted setting, closure holds exactly when the integrands and the constant span a translation-invariant space. Its functions are exponential polynomials, including real sine and cosine pairs.
- **Miranda et al. · 11 Dec 2026** · [Proposition 4 and Proposition 5 on p. 20, p. 6](<https://arxiv.org/pdf/2612.18265v1#page=6>) — In a discounted model, normalized moment iteration updates support endpoints and normalized return moments exactly at each step. The resulting finite vector supports approximate reconstruction of the full return law.

The question concerns exact evaluation of a fixed policy. Algebraic closure alone allows lossless encodings of the entire law and puts no bound on storage or computation.

## Source

Alexandre Marthe · [Risk-Sensitive Planning in Markov Decision Processes: Distributional Perspective and Entropic Front](<https://amarthe.github.io/files/manuscrit.pdf#page=73>) · ENS de Lyon doctoral thesis, author copy · Section 3.1.1, Other Bellman Closed statistics, with Definition 3.1 on p. 70, p. 73.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-177) · [All questions](../../../README.md)
