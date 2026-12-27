# Exercise · Testing a candidate payment

Fix a destination $b$. Let $v$ be the self-consistent value vector for the smaller model. For a fixed payment $t$, let $F(t)$ be the $b$ coordinate of its exactly solved value vector. Suppose $F(v_b)=v_b$ and $F$ is Lipschitz with constant strictly less than one.

1. Determine the sign of $F(t)-t$ when $t<v_b$ or $t>v_b$.
2. Explain how an exact fixed-payment solver answers an affine sign test on the unknown $v_b$.
3. Explain why solving a whole parametric LP still requires more than this affine comparison.

## Answer key

**1.** When $t<v_b$, the difference $F(v_b)-F(t)$ is strictly less than $v_b-t$, so $F(t)>t$. The other inequality is symmetric, and equality holds at the root. Lean checks the signed equivalences in `RobustPayment.root_test`. [Lean source](lean/Solution.lean)

**2.** For a nonconstant affine expression, solve at its root. The sign of $F(t)-t$ tells which side the unknown value lies on. Multiplication by a positive coefficient preserves the sign comparison, as in this checked lemma. [Lean source](lean/Solution.lean)

```lean
theorem sign_scale : sign_scale_stmt := by
  intro x y a h
  simp only [sameSign,mul_nonpos_iff,mul_nonneg_iff,h.1,h.2,and_self,iff_self]
```

**3.** Internal LP tests can depend on products and magnitude ratios of matrix minors. The manuscript handles those tests through a bank of affine factors and a separate logarithmic price search. [Manuscript](manuscript.md)
