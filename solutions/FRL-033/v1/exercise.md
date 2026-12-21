# Two rooms and two actions

1. From the left room, what is the chance of landing on the left under the behavior policy?
2. Suppose the robot starts and finishes in the left room. What is the conditional probability that the action was left? What if the robot started in the right room and finished in the left?
3. Replace the behavior policy by uniform independent actions and keep the controlled transitions. Would an optimal encoder be allowed to merge the rooms?
4. Restore the original behavior. What upper bound on the affinity follows from a deficit of $0.001$ nats? Does observing this deficit on a training batch certify the bound?
5. Suppose a grid at resolution $N=100$ fails to separate the marked boxes. What conclusion follows?

## Answer key

1. $(5/8)(7/10)+(3/8)(1/6)=1/2$. The same computation applies from the right room, with the roles of the actions reversed.
2. The posterior probabilities are $(5/8)(7/10)/(1/2)=7/8$ and $(3/8)(1/6)/(1/2)=1/8$. Knowing the starting room changes what the transition tells us.
3. No. Under uniform behavior the posterior probabilities for those transitions are $21/26$ and $5/26$. They disagree inside the merged rectangle. With independent action priors the pair test applies immediately. The new behavior law has identical transition rows $(13/30,17/30)$, which also give its stationary probabilities.
4. The affinity is at most $\sqrt{192(0.001)/7}<0.166$. This needs the population objective and its optimum. A batch estimate alone gives no guarantee.
5. That resolution provides no certificate. A finer grid may separate them. On a negative instance the test fails at every resolution.

[Return to the proof](manuscript.md)
