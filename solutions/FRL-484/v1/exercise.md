# A hidden coin changes the game

The probability of success for A has distribution $\mathrm{Beta}(5,1)$, and the probability for B has distribution $\mathrm{Beta}(1,5)$. Draw them independently. There is one useful choice. The comparator knows both probabilities.

## Questions

1. A learner knows the prior. Which action should it choose? How much does a fair policy lose relative to the comparator, at a minimum?
2. Does this imply that nature can force more than $1/4$ regret if it commits to this prior first?
3. Suppose nature tosses a hidden fair coin and on heads interchanges the two distributions before drawing the probabilities. What are the new means and covariance? Is this an admissible independent-row prior?

## Answer key

1. The mean of $\mathrm{Beta}(a,b)$ is $a/(a+b)$. A has mean $5/6$ and B has mean $1/6$. The learner should pick A. The fair policy earns $1/2$ and the informed comparator earns at least $5/6$, so the loss is at least $1/3$.
2. No. The fair policy is a particular policy. A learner responding to this prior can choose A every time. The difference between the comparator and that best response is bounded by $1/4$.
3. Each mean is $1/2$. Conditional on the coin the product has expectation $5/36$ in either case. The covariance is $5/36-1/4=-1/9$. This violates independence.
