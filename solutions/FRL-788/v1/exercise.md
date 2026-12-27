# Exercise · Ordered scan and the information in a reward

Let $D(a)$ send a state to its successor after letter $a$. Let $b$ be a balanced binary tree whose leaves in order form a word $w$. At termination the reward is one exactly when the action bit and the membership bit agree.

1. How do you combine two blocks that read words $u$ and $v$ to track the state after reading $uv$?
2. Prove that a balanced grouping computes the same transformation as ordinary left-to-right evaluation.
3. Recover the membership bit from the action and reward. What implication does this have for exploration in the original POMDP?

## Answer key

**1.** Apply the transformation of $u$ first and the transformation of $v$ second. The combined function is the transformation of $v$ composed with the transformation of $u$.

**2.** Induct on the binary block tree. Each leaf reads its own symbol. At a branch, the two induction hypotheses and the concatenation rule prove the same pointwise output as reading the branch word. Function extensionality gives the public function equality. [Lean source](lean/Solution.lean)

```lean
theorem scan_function : scan_function_stmt := by
  intro X Q D b
  exact funext (scan_exact D b)
```

**3.** If reward is one, the membership bit equals the action. If reward is zero, it is the opposite bit. Either action reveals the label, and preterminal actions do not control the exogenous word. The learner can therefore prune its candidate tables after each observed termination. [Manuscript](manuscript.md)
