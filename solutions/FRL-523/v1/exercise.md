# A tie on training data

Four actions have fixed rewards $(1,1,1,0)$ and initial logits $(0,0,-\log 2,5)$. Evaluation scores are $(1,0,0,0)$. The dynamics follow continuous Euclidean gradient ascent on the training reward.

## Questions

1. What are the limiting action weights and evaluation score? What happens to the reciprocal of the third action?
2. How does the limit change if the first logit is decreased by $0.001$? What if the second is decreased instead?
3. In the original four-action problem, what are the leading training reward error and the decay exponent of the third weight?
4. If the last reward becomes one too, does the rule still apply?

## Answer key

1. The highest initial logit among the three optimizers is zero, shared by actions one and two. The limit is $(1/2,1/2,0,0)$, with score $1/2$. The third reciprocal tends to $2-1=1$ even though its weight vanishes.
2. If the first logit falls, only the second action survives and the evaluation score tends to zero. Lower the second logit instead and the score tends to one. Swapping those labels preserves the entire training reward trajectory.
3. There are $k=2$ winners and $m=1$ inferior action. The training error is asymptotic to $2/(3t)$, whereas the third weight decays as a positive constant times $t^{-1/3}$.
4. No. The reward is then constant, its gradient vanishes and all weights stay at their initial values.
