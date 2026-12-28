# When the test state is rare

There are two steps. Start in \(g\), which pays \(1/2\) under either action. In \(b\) the agent must guess a hidden fair bit. A correct guess pays \(1/2\) and a wrong guess pays zero. Every transition goes to \(b\) with probability \(P\), independently given the model, and to \(g\) otherwise. The bit and \(P\) are independent. An agent acts according to a fresh independent guess.

1. Explain why the optimal action values identify the bit and leave \(P\) unspecified.
2. Let \(P\) equal \(1/2\) with probability \(1/10\) and \(1/10\) otherwise. How much information about the bit does a real episode supply on average, in bits?
3. A compressed model retains the bit but sets \(P=1/2\). What loss does it predict for the guessing agent? Compare with the true expected loss.
4. Change the compression to \(P=1/10\). Does this fix the regret comparison?

## Answer key

The best final reward is \(1/2\) in both states, so the first-step optimal action values add \(1/2\) to the immediate rewards. The reward for action 1 at \(b\) identifies the bit. All of this is independent of \(P\).

The probability of a visit at the decision is \(0.05+0.09=0.14\). A visit reveals exactly one bit and otherwise the trajectory supplies none. Information is \(0.14\) bits. The expected loss conditional on a visit is \(1/4\). The first model predicts \(0.125\) against an actual \(0.035\). The second predicts \(0.025\), an underestimate. Both compressions have zero optimal-table distortion and require just the one hidden bit. [General argument](manuscript.md)
