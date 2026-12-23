# Passive coverage can hide the value of one query

No. Even conditional coverage of every triple of transitions, actions and rewards fails to control the change in full-trajectory total variation by any polynomial of the specified arguments. The same example gives an exponential sample cost for estimating the value of a fixed policy to fixed absolute accuracy under the unnormalized sum of rewards.

The comparison in FRL-571 was motivated by the question in Section 5 of Kwon et al. about evaluating a policy from a single history-dependent logger. Their positive theorem uses interventions. Here all data come from the unmodified logger. We keep the initial distribution and dynamics fixed even across the two hidden contexts. The example shows why measuring coverage on short pieces of a trajectory can miss a dependence on the entire history.

## Construction

Let $L=2b-1$ be a positive odd integer. Set $H=L+7$. There are two actions, zero and one, and binary rewards. Each episode draws an independent context $U$ uniformly from $\{0,1\}$. This bit is constant within the episode. The observed states are six numbered initial states, counters $0,\ldots,b-1$, a query state and an absorbing state. Thus $S=b+8$. The initial state is the first numbered state. All transitions below are known, deterministic and common to all contexts and models. All reward draws are conditionally fresh, even at histories the policies rarely visit.

* The first six steps visit the numbered states in order and enter counter zero. The rewards $R_i$ in these states are independent given $U$, equal to $U$ with probability $2/3$. The action has no effect.
* From a counter, action zero stays in place and action one increases the count by one. The $b$th increment enters the query state. Rewards here are zero.
* In the query state the reward in model $j\in\{0,1\}$ is the indicator that the action equals $U\oplus j$, with $\oplus$ denoting addition modulo two. Either action enters the absorbing state. All further rewards are zero.

Both policies use uniform independent actions in the six initial states and in the absorbing state. At the query both play $R_1$ with probability $3/4$, the other action with probability $1/4$. Each uses fresh action randomness. In the counter states the target plays one with probability $3/4$. The behavior policy does this when $E=\{\sum_{i=1}^6 R_i=3\}$ occurs and plays one with probability $1/4$ otherwise. Use uniform draws for malformed off-support histories. Both policies assign probability at least $1/4$ to every action, so $\lambda=1/2$ works.

An episode includes a query action exactly if at least $b$ of the first $L$ potential counter actions are increments. Conditional on the early reward string, these potential actions are independent Bernoulli draws at the policy's rate. The unused draws are ignored after entry into the query state. Denote the two binomial probabilities by $p_+$ and $p_-$ for probabilities of increment $3/4$ and $1/4$ respectively. Complementing all bits gives $p_++p_-=1$ since $L$ is odd. Monotonicity in the success probability implies $p_+\ge 1/2$. Each successful binary word under the smaller parameter has probability at most $(\sqrt{3}/4)^L$ since it has at least $L/2$ ones. Consequently $p_-\le (\sqrt{3}/2)^L$.

For the sharper bound used below write $t=b-1$, so $L=2t+1$. On a successful tape every string under the smaller parameter has probability at most $(1/4)^{t+1}(3/4)^t$. Summing over at most $2^{2t+1}$ strings gives
$$
p_-\le \tfrac12(3/4)^t,\qquad p_+=1-p_-.
$$
The identity follows by complementing all the bits. The odd tape length excludes a tie.

The tape decides whether there is time to **act** in the query state. If there were too few increments, there is one last counter action at time $H$. Sample that action with the same bias as before. It may enter the query state as the terminal next state, but there is no query reward in this case. The action's conditional distribution depends only on the observed past. It supplies no extra information about the model given those observations.

## Why every short tuple is covered

Fix the model, context and a set $I$ of at most three times. Use the target probability space. Let $Y$ be any specified atom of $(X_h)_{h\in I}$, where $X_h$ includes the state, action, reward and next state. If all selected times are among the initial six, the two policies have identical probabilities. Otherwise, $Y$ is determined by the independent random coins and by the early reward coordinates in
$$
J=(I\cap\{1,\ldots,6\})\cup\{1\}.
$$
Indeed at most two early times can have been selected. Apart from the selected initial rewards, the target uses only $R_1$ in any later decision. The early transitions ignore their rewards. This argument also covers a selected transition entering the query state or a later observation of the absorbing state.

Enlarge $J$ to exactly three of the six early coordinates. Conditional on these coordinates and all independent coins other than the early rewards, one assignment to the three remaining reward bits makes their total together with the fixed bits equal three. Its probability is at least $1/27$ in every context. Hence $P_j^\pi(Y\cap E\mid U)\ge P_j^\pi(Y\mid U)/27$. On $E$ the policies coincide, including their chance of entering the query. Thus
$$
P_j^\psi(Y\mid U)\ge P_j^\psi(Y\cap E\mid U)
=P_j^\pi(Y\cap E\mid U)\ge P_j^\pi(Y\mid U)/27 .
$$
This proves the required domination with $C=27$, independently of $L$. Matching action probabilities one step at a time is unnecessary.

## Why the logged laws are close

All observable histories up to a query reward have the same law in both models under either fixed policy. Under the logger and conditional on the early bit string, whether a query occurs, when it occurs and the action chosen there carry no further information about $U$. On $E$ the likelihood of that particular ordered string is $(2/3)^3(1/3)^3$ under both contexts. Thus the posterior on $U$ is fair and the query reward conditional on the prefix and action is fair in both models. After this reward the laws use the same fixed kernel. Without a query the full path law agrees too.

The laws can differ only on $E^c$ and a query. This observable event has the same mass in both laws, at most $p_-$. Therefore
$$
\operatorname{TV}(P_0^\psi,P_1^\psi)\le p_-\le(\sqrt3/2)^L .
$$
One must integrate out the latent context here. Giving the logger a context label would change the argument.

## Why the target values differ

Under the target, reaching the query is independent of $U$ and the six early rewards. Given a query, the action matches $U$ with probability $(3/4)(2/3)+(1/4)(1/3)=7/12$. Conditional query reward therefore has expectation $7/12$ in model zero and $5/12$ in model one. The probability of the observable event that the query pays one differs by $p_+/6\ge1/12$. This lower bounds target total variation. It equals the difference in expected cumulative return because all earlier expected rewards agree and later rewards vanish.

The proposed factor $K_2(SAHZC/\lambda)^{p_2}$ is polynomial in $L$ for any fixed finite constants, whereas $(\sqrt3/2)^L$ decays exponentially. The claimed inequality fails.

For $n$ independent logged episodes a product coupling gives total variation at most $np_-$. An estimator accurate to $1/36$ on both models with probability at least $3/4$ would yield a midpoint test with error at most $1/4$ under each. This requires product total variation at least $1/2$. Therefore $n\ge 1/(2p_-)\ge (4/3)^t$. The result concerns passive data with the latent context hidden. It is consistent with exact identification from an infinite log by likelihood reweighting. The value statement uses cumulative return. The total-variation conclusion is independent of return normalization.

## Extension to longer tuples

For any prescribed fixed tuple length $d\ge1$, replace six by $2d$, balance by exactly $d$ matches to the value one, and $H$ by $L+2d+1$. With a late time in the tuple, at most $d-1$ early rewards are observed, and the query uses at most one additional bit. The same proof gives $C=3^d$ with two latent contexts and constant action support. The barrier persists at every fixed order of passive coverage.

## Exact prediction for this pair of models

The preceding inequalities suffice for the counterexample. The same family gives a closed expression for the testing error at any sample size. In this section the learner knows the pair of possible models. Only the choice between them is unknown.

Write $K$ for the number of ones in the six early rewards. If the agent acts in the query state it learns which action $W$ would pay one. A reward of zero reveals that the other action pays one. Define $X=(2W-1)(K-3)$ on a query and $X=0$ otherwise. The likelihood ratio of model zero to model one on the complete observed trajectory is $4^X$. Indeed, a query implies $U=W$ in model zero and $U=1-W$ in model one. The ordered early string has likelihoods $2^K/3^6$ and $2^{6-K}/3^6$ under $U=1$ and $U=0$. The policy factors cancel, even when its decisions depend on that string. In the absence of a query the two observable laws agree.

Set $p=p_-$. Under model zero, the probability of $X=r$ for $r\ne 0$ is
$$
a_r=\frac{p}{729}\binom{6}{3+r} 2^{3+r},\qquad r\in\{-3,-2,-1,1,2,3\}.
$$
For $W=1$ this comes from $K=3+r$, and for $W=0$ it comes from $K=3-r$. The two half-weight contributions are equal. On either branch the early string is unbalanced. Consequently the slow counter is used. Balanced strings contribute only to the zero score, so their query probability does not enter the nonzero masses.

The six integer weights are $1,12,60,240,192,64$ in increasing order of $r$. The remaining mass $a_0=1-569p/729$ is uninformative. Under model one the distribution is reflected, with probabilities $a_{-r}$. This gives an exact logged total variation of $47p_-/81$, by summing the three positive differences. For the target the same calculation gives $47p_+/81$. The reward at the query and the probability of seeing it do different jobs. Only the latter changes between these two calculations.

Let $P(z)=\sum_{r=-3}^{3}a_r z^r$. After $n$ independent episodes, choose model zero if the sum of the scores $X$ is positive, choose model one for a negative sum and use a fair coin at zero. This minimizes the average error under a uniform prior by the likelihood ratio. Reflection gives equal error in both models, so the test is minimax. Its error is exactly
$$
e_n=\sum_{r<0}[z^r]P(z)^n+\tfrac12[z^0]P(z)^n .
$$
An estimator can return the value of the chosen model, and conversely a value estimate accurate to $1/36$ identifies the true model by the midpoint rule. Thus $e_n$ is also the smallest worst-case probability of an estimation error greater than $1/36$ for the known pair.

The first $n$ with $e_n\le 1/4$ is 5 at horizon 8, 13 at horizon 12, 26 at horizon 16, 53 at horizon 20 and 104 at horizon 24. These numbers follow from rational polynomial multiplication. They are predictions for the specified experiment.

For bounds at larger horizons, all scores may equal zero. The two models assign the same likelihood to every such transcript. For the upper bound use $\min(a,b)\le\sqrt{ab}$ on the two product laws. Their one-episode affinity is $a_0+2\sum_{r=1}^3\sqrt{a_ra_{-r}}=1-217p/729$. Hence
$$
\tfrac12(1-569p/729)^n\le e_n\le\tfrac12(1-217p/729)^n.
$$
The first binomial term in $p$ is $\binom{2t+1}{t+1}3^t/4^{2t+1}$. Successive terms have ratios at most $1/3$ and each fixed ratio tends to $1/3$. Dominated convergence for the resulting geometric majorant and Stirling's formula give
$$
p_-\sim\frac{3}{4\sqrt{\pi t}}(3/4)^t.
$$
For fixed confidence $3/4$ the cost therefore has order $\sqrt{t}(4/3)^t$ as $t$ tends to infinity. This sharp rate concerns the known pair. The lower bound carries over to a larger model class containing both models.

## Connection to the formal statement

The finite formal experiment reveals both early words, the auxiliary tape, and the rewarded action on a successful approach. From this record a common random rule generates the actual log. Draw independent initial actions. If the tape succeeds, follow it to the first $b$ increments, draw the query action and compare it with the rewarded action. If the tape falls short, follow it completely. At time $H$ draw one extra counter action with the bias determined by the early string and record its next state. In this branch the last bit in the formal record is a placeholder. Fill any absorbing steps with fair actions. None of these steps requires the hidden model label. A test on logs therefore induces a $[0,1]$-valued test on records with the same success probabilities. When no query occurs, the unused rewarded action is suppressed. The proof of tuple coverage uses a separate reordering of the early coordinates for each tuple. These mappings and the exact risk calculation are written arguments.
