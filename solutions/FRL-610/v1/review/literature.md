# The radius gap and one-step experiments

Reviewed on 29 December 2026. Priority is unestablished. Human technical review is pending.

## The question and a prior characterization

[Foster, Golowich and Han, equations (7) and (9)](https://arxiv.org/pdf/2301.08215v1#page=5) distinguish a coefficient relative to a reference from the global quantity with the reference added to the class. The paper here compares both global conventions. [Theorem 2.2](https://arxiv.org/pdf/2301.08215v1#page=8) and [Theorem 3.2](https://arxiv.org/pdf/2301.08215v1#page=21) include additional terms and hypotheses beyond the schematic radius comparison. Our examples concern the information retained by the global curves. They do not purport to violate these bounds.

[Xuyang Peng, Theorem 2.1](https://hexagonmath.org/pdf/2612.02871v1#page=3) already characterizes minimax regret using one-step experiments. His upper value comes from sequential experimentation followed by a terminal decision. He proves a sharp comparison with factor $1-(1-1/T)^T$, gives a finite cutoff, handles zero costs, and extends the characterization to dominated classes. The reduction to lower envelopes of linear functions, telescoping arguments and the use of random termination in this setting all have direct precedent there.

The [submission](../manuscript.md) asks how badly the *same* global coefficient and estimation curves can mislead when the correspondence between experiments and reward rows changes. Its separate one-step calculation approximates regret from below at prescribed relative accuracy using finitely many phases. The one-phase result carries the same numerical factor as Peng's comparison. The claim of optimal timing is restricted to a class of independent absorption clocks and makes no claim about the number of rows needed by other methods.

## Fractional covers and the cost of estimation

[Foster and Rakhlin, §8.6](https://arxiv.org/pdf/2312.16730v3#page=154) discuss why the need to pay for estimation depends on the model class. [Chen, Foster, Han, Qian, Rakhlin and Xu, §4.1](https://arxiv.org/pdf/2410.05117v2#page=19) give lower and upper bounds via fractional covering numbers. Their [Appendix G and Algorithm 2](https://arxiv.org/pdf/2410.05117v2#page=52) are direct precedents for the relative entropy comparison and for sampling a list of actions from a cover before learning on that list. Section 5 of this submission transfers a cover between two games, includes a one-step minimax fallback and optimizes the resulting ratio. Its lower examples keep the stated curves fixed across the two games.

[Chen et al., §4.3, Theorems 18–19 and Remark 20](https://arxiv.org/pdf/2410.05117v2#page=24) also combine fractional covers with a coefficient on the convexified class. Allowing all mixtures as contenders changes the class being compared. Augmentation in (2) here adds only the chosen reference. The proposed equalities of global curves do not assert equality for the convexified class.

## Related probability and learning arguments

For continuous phase-type distributions, [Aldous and Shepp](https://escholarship.org/uc/item/7w51x4rb) proved a minimum-variance property of the Erlang law and [O'Cinneide](https://doi.org/10.1214/aoap/1177005935) proved the stronger convex-order comparison. [Gottlieb and coauthors, §3.1](https://arxiv.org/pdf/2611.07981#page=11) connect discrete absorption times and continuous holding times in a variance calculation. The comparison in §7 here is directly for discrete absorption times and all positive-part losses. Maturity randomization in control goes back to earlier work discussed by [Bouchard, El Karoui and Touzi](https://arxiv.org/abs/math/0602462).

The estimation argument uses standard information bounds, including Fano's inequality and its use with adaptive samples as reviewed by [Scarlett and Cevher](https://arxiv.org/pdf/1901.00555#page=17). Section 5 uses the importance-weighted exponential weights method in the tradition of [Auer, Cesa-Bianchi, Freund and Schapire](https://doi.org/10.1137/S0097539701398375). The argument for sampling a list of actions only requires a guarantee for each fixed reward row.

Searches covered constrained and offset DEC, fractional covering numbers, regret with one-step experiments, the estimation-radius gap, phase-type majorization, discrete absorption-time variance and convex ordering, Erlang clocks and maturity randomization. The supplied proofs are proposals for the specific comparisons above. A search cannot certify absence of overlapping work.
