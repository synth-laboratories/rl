# Timing a learning problem with two successes

A learner faces the same unknown model each round. The action determines the one-step observation law. Losses have fixed means $c_{iz}\in[0,1]$ in model $i$ at action $z$. The learner may randomize and use the entire past. Write $R_T$ for the minimax expected cumulative loss over exactly $T$ rounds.

Instead of stopping at round four, toss a fair coin after each round and stop at the second head. Denote the random length by $N$ and the minimax value by $W$. Coin tosses are independent of the experiments and model. The learner observes them as they happen.

1. Compute $\mathbb E N$ and $q=\mathbb E\min(N,4)/4$.
2. Starting from a four-round policy, design a policy with length $N$ that has the same expected cost in every model. Overtime actions may ignore new observations.
3. Starting from a policy for length $N$, construct a four-round policy with expected cost at most $1/q$ times its cost, model by model. You may privately simulate a clock with a different law.
4. Does a geometric clock with mean four give the same lower guarantee?

## Answer key

1. Each head takes two tosses in expectation, so $\mathbb E N=4$. The only early ends have probabilities $\Pr(N=2)=1/4$ and $\Pr(N=3)=1/4$. The expected shortfall is $3/4$ of a round, so $q=13/16$.
2. Use the given policy through round $\min(N,4)$. Rounds three and four are missed with probabilities $1/4$ and $1/2$. The expected overtime is $3/4$ of a round. For each overtime draw, repeat the action from round three with probability $1/3$ and round four with probability $2/3$. Independence makes the expected total number of uses of each original action index exactly one. Fresh observations on the repeats can be discarded.
3. Reweight each full clock record by $\min(N,4)/(4q)$ and sample it before play. Feed the policy only the coin outcomes due so far. For $N\ge4$ use its first four actions and discard later ones. For $N<4$ use all $N$ actions and fill the remaining rounds by uniformly resampling those actions. In the latter case the conditional expected cost grows by $4/N$. After reweighting, the multiplier is $1/q$ in both cases, with a possible saving from discarded rounds. Nonnegative costs give $qR_4\le W\le R_4$ by taking worst cases and infima.
4. For a geometric length on the positive integers with success probability $1/4$, the lower factor is $1-(3/4)^4=175/256$. This is smaller than $13/16$. The [paper](manuscript.md) proves sharpness over decision problems and handles clocks with cycles.
