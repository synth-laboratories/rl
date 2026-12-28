# How hard is it to certify a reward model’s training distribution?

Checking one proposed distribution is coNP-complete. An exact list of linear safety tests can require exponentially many inequalities. These two barriers are distinct.

Suppose an agent stays in its starting state forever and has two actions there, one worth zero and one worth one. To make the bad action optimal, a learned reward need only change the less frequently sampled action until the two rewards tie. Checking safety then amounts to sorting the costs of these ties. Yet with \(S\) possible starts, one can construct \(2^S\) unsafe training distributions whose pairwise averages are all safe. A linear test can rule out at most one of them.

Now let each starting state offer a choice between two successors. Each successor can be shared by several starts. A single reward error there can change the outcome of many decisions. We show that finding the cheapest such collection of errors encodes vertex cover. Hardness persists when the data put **equal mass on every state-action pair**, the proxy stays between zero and one in the bad example, and every greedy choice there has a strictly positive action gap.

Even when a distribution is known to be unsafe, obtaining a single violated inequality in polynomial time would let one solve satisfiable 3SAT search in polynomial time. The proof works for any valid returned row. The manuscript also studies what happens when the tests can use auxiliary variables or tolerate constant error.

[Full argument](manuscript.md) · [What was known](review/literature.md) · [What Lean checks](review/scope.md) · [Exercise](exercise.md)

Human technical review is pending. Priority is unestablished.
