# Scope review · FRL-025 v1

**Accept the disproof and unbounded-factor extension.** A single value of $k$ refutes the universal assertion in [revision 1](../../../../questions/FRL-025/v1/). Both certificates use six states and $k=1$.

## The most serious objection

Switching left and right singular functions would change the result. The coordinate adjoint in [Section 3.2 of the revised source](https://arxiv.org/pdf/2509.05193v3#page=4) is inconsistent with the defining inner-product identity in [Appendix A.1](https://arxiv.org/pdf/2509.05193v3#page=17). Multiplying out the identity forces $D_\nu^{-1}P^\top D_\nu$. The question gives this convention explicitly. The concentration uses unsquared singular weights and left functions, as in Definition 3. The example’s normalized right direction has magnitude one, whereas its left direction reaches $1/t$.

## Correspondence

- [Solution.lean, lines 20–43](../lean/Solution.lean#L20-L43) defines composition, row norms, probability, stationarity, centering, normalization, the exact two-term kernel and an attained maximum. The positive centered singular pair and the constant pair are orthonormal on their respective sides. Equality for every entry gives the whole kernel. Any additional singular value is zero. The manuscript derives the induced norm by exhibiting a maximizing row.
- [Lines 46–63](../lean/Solution.lean#L46-L63) specify both targets. `checkedSixState` at line 225 gives row maximum two and concentration $5/2$. The third power has each row equal to the positive invariant law. The disproof needs no reducibility or transient states.
- `checkedNoConstant` at line 296 supplies a witness for every nonnegative multiplier and every fixed discount below one. The simultaneous resolvent equations determine the discounted matrices uniquely because $\gamma P$ contracts the supremum norm. Setting the discount to zero gives the transition comparison.
- The Lean certificate uses finite sums and explicit weighted decompositions. The manuscript explains how they realize the abstract operator definitions. Nothing requires claiming a counterexample at every shift or a uniform stationary law.

A fresh GPT-6.2 Sol reader accepted the statement match and independently derived the six-state family on 21 December 2026. GPT-6.3 Astra checked the released source and exposition. These assessments are AI-generated. Human technical review is pending.
