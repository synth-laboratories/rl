# A veto that outlives an occupied slot

A scheduler assigns each new round to one of $C=3$ slots in cyclic order. Consider starts at times $1,4,7$ in the first slot. Their delays are $6,3,0$. There are no earlier starts. All three rounds participate in the proposal rule.

The length of a round is $a=1+\lfloor d/C\rfloor$. Its load $H$ sums $1/a_s$ over earlier overlapping starts in that slot of length at least $a$. It proposes independently with probability $1/[2a(2+H)^2]$. Any earlier positive proposal vetoes a start through the earlier release round, even if that proposal was itself vetoed.

## Questions

1. What are the three lengths, loads and proposal probabilities?
2. What is the probability that the last report enters the tracking set?
3. Suppose both earlier coins are positive. How many reports from this slot are tracked just before the round-seven releases? Which earlier proposals block the last proposal?
4. If an admitted loss is divided by its marginal admission probability, why can its expected contribution still differ from the learner’s actual expected loss?

## Answer key

1. The lengths are $3,2,1$. The loads are $0,1/3,5/6$. Substitution gives $1/24,9/196,18/289$.
2. The last coin must be positive and both earlier coins negative. Independence gives $(18/289)(23/24)(187/196)$.
3. One. The first blocks the second, and both would block the last. All three endpoints coincide at time seven. Admission happens before any release.
4. Dividing by the marginal probability recovers the conditional expectation given admission. Conditioning forces earlier conflicting coins to zero. In general this changes which updates occur before the current action, and therefore its distribution. The proof bounds the resulting discrepancy separately.
