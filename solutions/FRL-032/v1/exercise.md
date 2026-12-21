# What can a missed opportunity cost?

1. Take $H=2$. What are the expert's hit, miss and wait probabilities? What happens to the return after a hit on the first move?
2. For one two-step demonstration, which action sequences strictly favor the rival? What is their total probability under the expert?
3. Compute the difference between the policies’ expected returns in that game.
4. Would a uniform bound on the absolute change in value after one forced move allow this construction for all horizons?
5. A learner always breaks likelihood ties in the expert’s favor. Does it avoid the lower bound? What if the learner can output any policy?

## Answer key

1. The probabilities are $9/64$, $7/64$ and $3/4$. A first-step hit earns two points whatever the second action.
2. Miss–miss, miss–wait and wait–miss. If $p=7/64$, their probability is $p^2+2p(3/4)=721/4096$. One hit and one miss give a tie.
3. With hit probability $u$, the expected number of points is $u+1-(1-u)^2=3u-u^2$. The gap is $(q-p)(3-p-q)=11/128$, where $q=9/64$.
4. No. Forcing a first-step hit gains at least $H/2$ in expectation. A one-sided bound restricts only losses.
5. No. Every word used in the probability lower bound gives the rival strictly greater likelihood. A learner unconstrained by the two-policy class can always hit and earn $H$ in this particular game.

[Return to the proof](manuscript.md)
