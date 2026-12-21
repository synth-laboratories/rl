# How precisely can one trajectory reveal the average mixing time?

FRL-180 · Revision 1 · Open question · Posed 7 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-180.html)

Markov chains › Statistical mixing estimation · One stationary trajectory · Sample complexity

A single trajectory may reveal how quickly a chain forgets a typical starting point. The general upper bound has an inverse-fourth precision factor, and the known lower bound has an inverse-square factor.

## Formulation

Observe one length-n stationary trajectory from an unknown irreducible, aperiodic, positive recurrent chain P with stationary law π on a countable state space. Write β(s)=Σₓπ(x)‖Pˢ(x,·)−π‖TV and t(u)=min{s≥1:β(s)≤u}. For threshold ξ, relative tolerance ε and failure probability δ, the output must lie in [t(ξ(1+ε)),t(ξ(1−ε))] with probability at least 1−δ. Set q=ξε, T=t(ξ(1−ε)), Δ=δ/[2t(ξ)] and T₀=t(q²Δ/[c log(8/Δ)]), where c is the universal constant from the known bound. For finite p≥1, let Bₚ(n)=Σ₀≤ⱼ≤ₙ₋₂ β(j)^(1/p) and let Jₚ be the maximum over lags 1≤s≤T of the squared sum of [π(x)Pˢ(x,y)]^((1−1/p)/2) over pairs of positive mass. Put C(n)=infₚ Bₚ(n)Jₚ.

$$
n-1\;\gtrsim\;\frac{(T+T_0)(1+C(n))}{q^2}\log\frac{4t(\xi)}{\delta}
$$

Is there an estimator that takes only the trajectory and requested ξ, ε and δ and meets the guarantee for every such chain whenever the displayed bound holds with a universal constant? This benchmark replaces the explicit inverse-fourth factor in Wolfer and Alquier’s Theorem 3.5(1). The remaining controls can depend on precision. Take ξ, ε and δ in (0,1), with ξ(1+ε) below 1 and Bₚ(n)Jₚ finite for some p.

## What the evidence establishes

- **Wolfer & Alquier · 17 Sept 2026** · [Theorem 3.5(1), p. 16](<https://arxiv.org/pdf/2402.10506v5#page=16>) — The general countable-state upper bound gives the stated threshold band with an explicit inverse-fourth factor in q and the remaining controls shown here.
- **Wolfer & Alquier · 17 Sept 2026** · [Theorem 3.5(2), p. 16](<https://arxiv.org/pdf/2402.10506v5#page=16>) — The uniformly ergodic upper bound has an inverse-square factor, together with worst-case mixing and an effective-support term for lagged state pairs.
- **Judd & Esposito · 7 Oct 2026** · [Theorem 4.1, p. 6](<https://arxiv.org/pdf/2610.10860v1#page=6>) — Finite delayed-register chains give an inverse-square lower bound times worst-case mixing and a confidence factor, for ξ and ε at most 1/4 and δ below 1/4.

The general benchmark retains average mixing and a truncated dependence sum as its time and dependence controls. The uniformly ergodic result uses worst-case mixing.

## Source

Nathan A. Judd, Amedeo Roberto Esposito · [On the Impossibility of Estimating the Average Mixing Time](<https://arxiv.org/pdf/2610.10860v1#page=4>) · arXiv 2610.10860v1 · Section 1, final paragraph, p. 4.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-180) · [All questions](../../../README.md)
