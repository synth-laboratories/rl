# What earlier voting results establish

[Ge et al., Definitions 2.1, 2.2, 4.1 and C.1](https://arxiv.org/pdf/2405.14758v2) supply the domain and axioms. Section 5 asks about their compatibility broadly. The exact universal triple and the variant in this submission are the catalogue's formulation of that direction.

The proofs in [the NeurIPS paper](https://proceedings.neurips.cc/paper_files/paper/2024/file/9328208f88ec69420031647e6ff97727-Paper-Conference.pdf) show specific tradeoffs. Their LCPO rule satisfies Pareto and both majority requirements but can fail ranking separability. Linear Kemeny with consistent selection has pairwise majority consistency and separability but can violate Pareto. Pareto-constrained Kemeny also has limitations. A list of rules with incompatible strengths leaves the existence of a different rule unsettled.

The [AppliedModelingLib specification](https://github.com/nikhgarg/AppliedModelingLib/blob/d4f3a99c7598a092689e2c087e2431000b9f8b76/papers/GeEtAl2024AlignmentAxioms/PaperInterface.lean) and [declaration interface](https://github.com/nikhgarg/AppliedModelingLib/blob/d4f3a99c7598a092689e2c087e2431000b9f8b76/papers/GeEtAl2024AlignmentAxioms/ProofInterface.lean) document formal work on those results. The comparison here is with the published statements. We did not rerun that library.

[Hollender and Kraiczy](https://arxiv.org/pdf/2611.13369v1) analyze Pareto performance of loss-based procedures and data conditions. [Halpern et al., §5](https://arxiv.org/pdf/2606.21550v2) survey alignment through social choice. The finite obstruction in this submission quantifies over all single-ranking rules on the displayed domain, including procedures with no loss function. No priority claim is made.
