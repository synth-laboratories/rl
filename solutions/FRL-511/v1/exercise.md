# How much ambiguity survives an exact comparison?

A one-stage task has two actions with feature vectors $(1,0)$ and $(0,1)$. Reward is linear and the coefficient vector $w$ has Euclidean norm at most one. The only evidence is $w_1\ge w_2$. The target is the difference $w_1-w_2$.

## Questions

1. Does the strict slack assumption hold for $\xi=1$?
2. Determine the smallest and largest possible target values. What are the minimax point estimate and its worst error?
3. Suppose both endpoints of any nonempty interval are estimated within $\epsilon$. What are the worst errors in the midpoint and the nonnegative half-width?
4. If exploration identified the transition law exactly in this example, how much would the ambiguity shrink?

## Answer key

1. Yes. The vector $(1,0)$ gives slack one.
2. The minimum is zero, attained at $w=0$. By Cauchy–Schwarz the maximum is $\sqrt2$, attained at $(1,-1)/\sqrt2$. The midpoint and worst error both equal $1/\sqrt2$.
3. At most $\epsilon$ for each. The sum and difference each incur at most $2\epsilon$ error before division by two. Truncating a negative half-width at zero cannot increase error relative to a nonnegative truth.
4. It would stay unchanged. Each target value depends only on the unknown reward for the single action taken.
