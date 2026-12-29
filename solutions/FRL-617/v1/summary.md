# FRL-617 · What can a supervised learner see?

Can an offline learner match the best policy covered by its data using a polynomial number of calls to supervised learning oracles?

**For general policy classes we propose a negative answer under two black-box models.** The example has four actions. One of them leads to a fixed reward of one half. The other three lead to states where a learner can earn one. Which action is the bad one varies unpredictably from state to state. The optimal policy always avoids it.

The optimal policy coordinates its actions at two successive states. In an idealized experiment its predictions at each state separately look just like those of many ordinary policies. The proof bounds the difference from a genuine Markov decision process and shows why adaptive supervised queries can miss the relationship.

With a fixed starting state, data from a behavior policy and an optimal policy whose discounted occupancy is at most four times that of the behavior, the proposed worst-case expected loss is at least $1/32-o(1)$. The learner can output a policy outside the supplied class. The lower bound concerns access through supervised examples. It leaves open what a learner might do with an explicit description or an oracle optimizing joint predictions at two states.

**There is also a positive result.** Suppose the policy class can choose actions greedily for averages of the supplied value functions. Under the stated closure and coverage conditions a supervised learner can then reach the inverse square root rate. It trains a pessimistic critic, uses the observed errors to quantify how cautious to be, and combines policies using a second supervised problem. The resulting policy draws again at each decision.

[Cheng and colleagues](https://arxiv.org/pdf/2202.02446v2#page=5) already distinguish the policy oracle in their analysis from ordinary supervised learning. Both the scope of the two lower bounds and the additional assumption in the positive result matter. The formal check covers finite parts of the arguments. The complete statistical proofs await human review. Priority is unestablished.
