# Which position will matter?

A machine shows three independent fair bits in order. It then names a uniformly random position, independent of the bits, and asks for that bit. A correct answer earns one. The player sees the clock and retains a single bit between decisions. Start without any extra signals.

## Questions

1. If the player saves the first bit and guesses on either other question, what is the expected score?
2. Imagine an encoder that can see all three bits at once before sending its one-bit message. It sends the majority bit. What score does that give? Does this specify a one-bit streaming implementation?
3. For any fixed deterministic strategy, write down what the decoder can do with a message. Why do two possible messages suffice for a perfect answer on at most two of the eight input strings, counting a string only if all three queries would be answered correctly?
4. Suppose a flash reveals the hidden state independently at each of the three presentations and the one query. Each flash has probability $1/2$. How often is a round completely free of flashes?
5. In a longer version, suppose every incoming memory and fixed controller seed give failure probability at least $1/4$ conditional on no flash. If the no-flash probability is $1/16$, bound the probability of passing 64 consecutive rounds. Must successive successes be independent?
6. Suppose a sensor reports the entire current state with certainty and the model is known. Why can the player in a finite-horizon control problem choose optimally with no retained history if the clock is free?

## Answer key

1. The first position is right with probability one and each other position with probability one half. The mean is $2/3$.
2. Two constant strings give three correct answers each. The other six give two each. The score is $(2\cdot3+6\cdot2)/24=3/4$. The encoder has access to the whole input. In a stream, after the first two bits, the prefixes 00, 01 and 11 would require three different response functions of the final bit. A single retained bit cannot compute this majority exactly.
3. For a fixed message the decoder has a three-bit vector of answers, one per possible position. Only the identical string can match the whole vector. The two vectors can cover at most two strings perfectly. The paper counts **approximate** matches too, since the target allows an error.
4. The probability is $(1/2)^4=1/16$. The flash on the query matters because it could reveal the answer before the action.
5. The one-round failure probability is at least $1/64$ at every surviving entry. Iterated conditioning gives at most $(63/64)^{64}\le e^{-1}$. This uses a uniform conditional bound. A player may carry information between rounds, so independence of successes would need a separate justification.
6. The optimal continuation after the current reward depends on the stage and the current state. Backward induction gives a lookup table using just those inputs. The first action, before any observation, uses the known initial law.
