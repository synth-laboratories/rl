# What does one final score reveal?

A game has two stages. A player always reaches the same junction at stage two and flips a fresh fair coin to choose left or right. The first reward has mean 0.5. The second reward has mean 0.7 on the left and 0.3 on the right. Each reward is in $[0,1]$. Only the sum is visible.

## Questions

1. What is the expected final score after each choice? How much better is left than the coin flip?
2. Suppose both rewards are deterministic given the path. Give a different allocation of rewards to the stages that produces exactly the same observations. Which quantity in your first answer survives this ambiguity?
3. A fitted model predicts 0.4 for stage one and 0.5 for either choice at stage two. What are the two mean residuals after subtracting this model? What extra advantage does the left decision have beyond the fit?
4. Change the game. Stage one starts in one of two equally likely visible states. It pays one in the first state and zero in the second. Both lead to the same junction, and both final actions pay zero. A player who remembers the starting state goes left in the first case and right in the second. What would the difference of conditional mean totals say? What is the real gain from changing the final action?
5. Consider a fixed path of length $H$. Compare the variance of a sum of independent fair binary rewards with the variance when the same fair bit is paid at every stage. Which model does the theorem cover?
6. Why might an accurate prediction of training totals fail to identify a good policy? Which part of the learner addresses this?

## Answer key

1. Left has mean 1.2 and right has mean 0.8. The coin flip has mean 1. Left gains 0.2 over the coin flip and 0.4 over right.
2. Pay 0.4 first, then 0.8 or 0.4. Each path has the same total as before. The expected scores and both differences survive. The individual stage rewards are ambiguous.
3. The model predicts 0.9 on either route. The mean residuals are 0.3 and $-0.1$, with average 0.1. The residual advantage of left is $0.3-0.1=0.2$. The fitted model alone assigns both choices the same value.
4. The difference is one, although switching the final action gains zero. The groups have different pasts. A fresh random action at the shared junction would give both groups the same expected past.
5. The independent sum has variance $H/4$. Paying the same bit $H$ times gives variance $H^2/4$. The first case obeys the conditional independence assumption. For $H>1$ the second violates it.
6. Unvisited routes can have arbitrarily wrong predictions. The calibration and design steps bound how much a competing policy can rely on choices that were rare under the data-collection policy. The proof combines that coverage with the residual comparison on a fresh batch.
