# Can short optimal plans require superpolynomially many conjunctions?

FRL-238 · Revision 1 · Conjecture · Posed 22 Jun 2014 · [FrontierRL](https://frontierrltheory.com/questions/frl-238.html)

Planning › Classical planning · Finite-domain goal planning · Number of fact conjunctions

Delete relaxation estimates the distance to a goal by keeping facts that actions undo. Adding selected conjunctions can remove false shortcuts. How many must be tracked to recover the true plan length when that length is already short?

## Formulation

Use a finite-domain planning task Π with a fixed initial assignment, a conjunctive goal and unit-cost actions. Let h*(Π) be the shortest plan length from that initial assignment. For a set C of fact conjunctions, form Π^C by adding one Boolean fact per conjunction. Each action has a copy per subset of C whose members intersect, and are consistent with, the action’s effects. The copy preserves the original preconditions and effects, adds those conjunction facts, and requires the supporting facts left unchanged by the action. Annotate these augmented preconditions, the initial assignment and the goal with the conjunctions they imply. Then h⁺(Π^C) is the shortest plan length when action effects only add facts.

$$
\min\{\,|C|:h^+(\Pi_n^C)=h^*(\Pi_n)\,\}=n^{\omega(1)}
$$

Do families of solvable tasks of size polynomial in n exist for which the optimal length is polynomial in n but exactness at the start requires a superpolynomial number of conjunctions? The authors also ask whether this can occur when the optimal length itself can be computed in polynomial time.

## What the evidence establishes

- **Hoffmann et al. · 22 Jun 2014** · [Propositions 1–2, p. 32](<https://icaps14.icaps-conference.org/proceedings/hsdip/HSDIP_proceedings.pdf#page=32>) — Whenever the compiled relaxed distance is finite, its increase over ordinary delete relaxation is at most the number of tracked conjunctions. Exponentially long true plans can therefore require exponentially many.
- **Hoffmann et al. · 22 Jun 2014** · [Theorem 3, p. 35](<https://icaps14.icaps-conference.org/proceedings/hsdip/HSDIP_proceedings.pdf#page=35>) — Taking all pairs of facts makes the relaxation exact on the paper's simple fork tasks with binary leaves, giving a polynomial-size conjunction set for that family.
- **Fickert et al. · 29 Jun 2016** · [Corollary 1 and Discussion on p. 46, p. 16](<https://jair.org/index.php/jair/article/download/11012/26172/20516#page=16>) — For STRIPS tasks, adding enough conjunctions makes the corresponding delete-relaxation heuristic exact. The theorem leaves the size of that set unspecified for short plans.
- **Steinmetz & Hoffmann · Jul 2018** · [Theorem 5, p. 4](<https://ijcai.org/proceedings/2018/0672.pdf#page=4>) — In transition normal form, a different heuristic can give exact distances below a cost threshold by using every state as a conjunction. Its feature count can be exponential even for short plans.

The cost counts tracked fact conjunctions in the specified compilation for solvable tasks. It differs from the time to compute the exact relaxed distance.

## Source

Jörg Hoffmann, Marcel Steinmetz, Patrik Haslum · [What Does it Take to Render h⁺(Π^C) Perfect?](<https://icaps14.icaps-conference.org/proceedings/hsdip/HSDIP_proceedings.pdf#page=33>) · ICAPS 2014 Workshop on Heuristics and Search for Domain-Independent Planning · Open Question 1, with Definition 1 on PDF p. 32, p. 33.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-238) · [All questions](../../../README.md)
