# Does the Lee–Bareinboim test find every observation that can always be dropped?

FRL-513 · Revision 1 · Open question · Adapted from the formulation of 13 Jul 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-513.html)

Partial observability › Value of information · Causal influence diagrams with sequential decisions · Maximum expected utility after an observation is removed

Can the Lee–Bareinboim test identify every observation whose removal leaves the best attainable utility unchanged in every compatible model, after reoptimizing all decisions?

## Formulation

Fix a finite acyclic causal graph G with the exogenous roots and their arrows supplied explicitly. Exogenous roots are mutually independent and can be shared parents. Compatible structural causal models M use this structure, with finite domains, root distributions and structural functions allowed to vary. Let G_S be the scope graph, obtained by replacing all arrows entering each decision X with arrows from its designated contexts Cₓ. Require G_S to be acyclic. The real-valued outcome Y lies outside the decisions and contexts. Apply Lee and Bareinboim’s Theorem 1 non-redundancy check to the endogenous projection of G_S. Each decision must be an ancestor of Y, and each C in Cₓ must be d-connected to Y given the other contexts of X in the induced graph with X deleted. Policies use one rule per decision with private randomness. For a selected edge e from Z to X, let S∖e remove Z only from Cₓ. V_M(T) is the maximum expected Y in scope T, after jointly reoptimizing all decision rules in the same M.

$$
\mathsf{Cert}(G,S,e)\quad\Longleftrightarrow\quad\left[\forall M\sim G,\ V_M(S)=V_M(S\setminus\{e\})\right]
$$

Cert means that a single application of Lee and Bareinboim’s Theorem 2 certifies a set of context deletions containing e. Choose the target decisions, retained contexts, auxiliary set of endogenous variables 𝒵 containing Z, subset U′ of the supplied roots, and an ordering as in Lemma 1. Here V′ is the union of the selected decisions, retained contexts of the lemma and 𝒵. Make all choices before choosing M. For each W in 𝒵, form P_W from the predecessors of W in V′ together with U′. Choose an inclusion-minimal V_W within P_W for which the graph implies Q(W given V_W) = Q(W given P_W), where Q is the law under a deterministic policy in S. Certify that equality by d-separating W from the omitted members of P_W conditional on V_W closed under implied decisions, using the policy-induced graph for the deterministic rules. For each selected decision, start from its retained contexts, close under implied decisions and add any W whose V_W outside U′ is already included. Repeat until stable and require the result to contain the original context set. The certificate is sufficient. Is it also necessary? Equivalently, if no certificate exists for e, must some compatible M have strictly lower maximum utility without e?

## What the evidence establishes

- **Lee & Bareinboim · Dec 2020** · [Lemma 1 and Theorem 2, p. 7](<https://proceedings.neurips.cc/paper/2020/file/61a10e6abb1149ad9d08f303267f9bc4-Paper.pdf#page=7>) — A factorization and fixing certificate suffices for equality of maximum expected utility after the specified context deletions. This supplies the implication from the certificate to immateriality.
- **van Merwijk et al. · Jun 2022** · [Theorem 7, printed p. 10036, p. 3](<https://cdn.aaai.org/ojs/21242/21242-13-25255-1-2-20220628.pdf#page=3>) — In soluble influence diagrams, a chance observation has positive value in some compatible model exactly when its edge survives minimal d-reduction. This tests a narrower class of diagrams and observations with a separate criterion.
- **Carey et al. · 13 Jul 2024** · [Section 4.1, Theorem 8 (pp. 13–14), p. 14](<https://arxiv.org/pdf/2407.09883v1#page=14>) — If every decision is ancestral to the outcome and all contexts meet the theorem’s two d-connection conditions, then each target edge admits some compatible model with strictly positive value of information. The hypotheses apply across the whole scope.
- **Carey et al. · 13 Jul 2024** · [Section 5.2 and Figure 11, p. 31](<https://arxiv.org/pdf/2407.09883v1#page=31>) — A model built from the authors’ candidate construction can retain the same maximum expected utility after losing the observation. Figure 11 concerns that model. Graphical immateriality requires equality across the entire compatible class.

The single-edge comparison, the explicit graph of independent latent roots and the requirement to choose one graph-based witness before M are editorial specifications. A context can be a chance variable or an earlier decision. Graphical tests use the scoped graph with the same fixed latent-root structure and the auxiliary policy nodes of Lemma 1. Closing under implied decisions adds decisions whose full context set is already included, iterating to a fixed point. The question concerns exactly equal utility and has no runtime requirement.

## Source

Ryan Carey, Sanghack Lee, Robin J. Evans · [Toward a Complete Criterion for Value of Information in Insoluble Decision Problems](<https://ora.ox.ac.uk/objects/uuid:c95e947c-c546-425b-9068-428694cdc46c/files/s7d278w106#page=3>) · TMLR 2024 accepted manuscript · Section 1, paragraph on completeness of Lee and Bareinboim’s Theorem 2, p. 3.

[Original formulation · July 2024 preprint, p. 4](<https://arxiv.org/pdf/2407.09883v1#page=4>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-513) · [All questions](../../../README.md)
