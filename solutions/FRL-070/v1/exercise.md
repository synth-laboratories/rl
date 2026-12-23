# What can a winning streak reveal?

For $0<q<1/4$ a model predicts that A beats O with probability $1-q$. The truth assigns probability $1-2q$. Both give probability $1/2$ to any self-comparison. The reference assigns probability $q$ to B.

## Questions

1. What is the likelihood ratio of the model to the truth after $m$ wins by A against O and any number of self-comparisons?
2. Can a maximum-likelihood tie rule pick the truth after these observations with $m\ge1$ and no other comparisons?
3. In $\lfloor1/(16q)\rfloor$ independent draws from the reference, how many appearances of B should we expect? Bound the probability of at least one.
4. Why does that last calculation alone fail to prove high regret?

## Answer key

1. The self-comparisons cancel. The ratio is $[(1-q)/(1-2q)]^m$.
2. No. This ratio exceeds one, so there is no likelihood tie.
3. The expectation is $q\lfloor1/(16q)\rfloor\le1/16$. Markov’s inequality gives the same upper bound on seeing B at least once in the second position.
4. B could still appear in the first position, an upset on a common comparison could change the fitted model, or the poor fit might be harmless. The proof controls all three possibilities, including the cost a best response pays to move away from the reference.
