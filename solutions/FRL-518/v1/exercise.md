# When the closest comparison is a distraction

One judge orders $1\succ2\succ3$. The probabilities of the first item in a pair winning are $p_{12}=1/2+\varepsilon$, $p_{23}=3/4$, $p_{13}=1$, with $0<\varepsilon<1/4$.

## Questions

1. Check strong stochastic transitivity. For items 1 and 2, what square-root separation does opponent 3 give?
2. Bound the sum $W$ independently of $\varepsilon$ by also testing items 2 and 3 against item 1.
3. What fails if each direct comparison need only be on the correct side of one half?
4. In a two-item problem with one accurate judge among many, why might a single learner pay more than the pointwise guarantee?

## Answer key

1. The outside win probability 1 dominates both adjacent win probabilities. The loss probabilities against 3 are 0 and $1/4$, giving separation $1/2$.
2. Against item 1 the smaller probabilities for items 2 and 3 are $1/2-\varepsilon$ and 0. Thus $W\le 4+1/(1/2-\varepsilon)<8$. The expected cost bound stays finite at fixed confidence even as $\varepsilon$ tends to zero.
3. A second model could reverse 1 and 2 by changing just their direct comparison. The games against 3 would then provide no evidence about that reversal.
4. A procedure can start by checking a guessed label. It stays correct by running a general fallback. The best such procedure for each instance guesses well, but the same first guess cannot favor every possible label. The manuscript gives a lower bound linear in the number of judges for the search on some instances.
