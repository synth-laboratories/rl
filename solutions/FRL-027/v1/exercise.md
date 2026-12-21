# Count the rewards before reset

An episode pays for three states, beginning with the root, at discount $1/2$. In the example the plus policy sees root, left and delayed, with features $1,1/16,0$. The minus policy sees root, right and bonus, with features $1,0,1/4$. From right, plus leads to delayed and then high, with features $0,0,1$.

1. Which task wins at the root if the same positive optimistic weight can be used for either forecast?
2. Does a steadily shrinking confidence interval force the correct total return? Assume weight one always remains feasible.
3. Recompute the forecasts after taking the first action. Which reward is included in the forecast but excluded from the episode?
4. What is the expected regret after 96 episodes? Could a different last action reduce it?
5. **Change the clock.** At each step forecast only the states left to be rewarded in this episode. Which route does the learner take now? Does the example still rule out the proposed rate for this changed rule?

## Answer key

1. The minus score is proportional to $17/16$, the plus score to $33/32$. Minus wins.
2. No. Both predictions are nonnegative, so the upper endpoint multiplies both scores. Its sign remains positive.
3. The new plus forecast is $1/4$ and the minus forecast is $1/8$. High appears in the new plus forecast. It would arrive one transition beyond the last rewarded state if the episode continued. Reset prevents that payoff.
4. It is $96/32=3$. The last action affects only states after the current reward window.
5. The root decision stays the same. At right the two-state plus forecast is zero and the minus forecast remains $1/8$. The learner takes the bonus and earns $17/16$. The counterexample disappears. This calculation gives no general bound for the changed rule.
