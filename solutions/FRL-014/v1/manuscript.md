# Sharp execution memory for partially observed control

**Yes.** At every fixed positive sensor guarantee below one, the squared logarithm in the known upper bound is necessary. This answers the tightness question in [Dobson, Jog and Shiu, §6](https://arxiv.org/pdf/2611.09778v1#page=13) under the memory convention of [FRL-014](../../../questions/FRL-014/v1/). The lower bound holds with two actions. The same hard instance satisfies all three sensor conditions.

## 1. Model and result

The planner knows a finite, possibly stage-dependent partially observable Markov decision process. At stage 1 it takes an action without an observation. At stages $2,\ldots,H$ it receives an observation and a reward in $[0,1]$ determined by that observation and the stage. It acts through stage $H-1$. The value is the expected **sum** of rewards. Write $V^\star$ for the optimum with full access to the past.

Let $K$ bound each of $H$, the number of states, the number of actions and the number of observations. At every decision the current observation, when present, and the stage are free. Between decisions all retained information about the past must pass through a message in a set $M$ with $|M|\le 2^B$. At any stage a controller can compute the action and next message jointly. We allow arbitrary tables tailored to the model, unlimited computation and independent randomization. The size of a table is free. A record of past observations or actions counts toward the retained information.

At each observation stage write $Q$ for the channel with one column per state. Fix $0<\rho\le 1$. Consider the following three requirements separately.

- A possibly randomized decoder recovers each state with conditional probability at least $\rho$.
- For all state distributions $p,q$, we have $\|Q(p-q)\|_1\ge\rho\|p-q\|_1$.
- The same inequality holds in the Euclidean norm.

**Theorem.** For fixed additive tolerance $\varepsilon>0$, take the worst case over the models in one class of the minimum integer $B$ allowing $V^\star-V^\pi\le\varepsilon$. In each class this quantity is $\Theta_{\rho,\varepsilon}((\log_2 K)^2)$ for $0<\rho<1$ and zero for $\rho=1$. When $\varepsilon<1$ the lower bound uses only a single binary terminal reward.

**Upper bound.** [Dobson, Jog and Shiu, §4.3, equation (9)](https://arxiv.org/pdf/2611.09778v1#page=12) bound the number of planner states by a polynomial in the model sizes and inverse accuracy raised to a power of order $1+\log(H/\varepsilon')$ at fixed decoding quality. Use $\varepsilon'=\min(\varepsilon,1/2)$. A state label costs $O((\log K)^2)$ bits. [Appendix A.10](https://arxiv.org/pdf/2611.09778v1#page=20) also gives a deterministic controller. For the two norm conditions, [Theorem 5](https://arxiv.org/pdf/2611.09778v1#page=13) supplies decoding guarantees of $\rho^2/9$ and $\rho^2/6$, respectively, for $\rho<1$.

**The endpoint.** Perfect decoding requires disjoint supports of distinct columns. Unit expansion in the first norm forces the distance between any two such columns to be two, again requiring disjoint supports. In the second norm their squared distance must be at least two. Each column has squared norm at most one and their inner product is nonnegative, so their inner product must vanish. In all cases the state is determined by the current observation on its support. The one-state case is immediate. Backward induction now chooses each continuation action from the current state and clock. The first action uses the known initial law. One possible message suffices.

## 2. One round of recall

Fix $0<\rho<1$ and choose positive integers $d,C,R$ so that

$$
\lambda=1-2^{-d}\ge\rho,\qquad R(1-e^{-C})>\varepsilon.
$$

For $\varepsilon<1$ take $R=1$ and increase $C$. For larger tolerances take $C=1$ and increase $R$. These choices precede the choice of $K$.

Take an integer $t\ge5$. Write $n=4t$ and $m=2^t$. A live round has $n$ presentations and $t$ queries. In the ordinary observations the controller sees a word $X$ of $n$ symbols in $\{0,\ldots,m-1\}$, one at a time. Then the same index $J$ appears on every query. The controller must output the bits of $X_J$, least significant first. Any wrong bit makes failure permanent.

The environment stores very little of the word. It draws $J$ uniformly from the $n$ positions and a target $U$ uniformly from the $m$ symbols. Independently it draws fresh uniform symbols $F_i$. It shows

$$
X_i=\begin{cases} U & i=J,\\ F_i & i\ne J.\end{cases}
$$

Thus $U=X_J$. Conditional on any $J=j$, the probability of a specified word is $m^{-n}$, since exactly $n$ independent symbols are prescribed and $F_j$ is unused. In particular $X$ and $J$ are independent. A controller that sees only the presentations has no clue which symbol will matter.

## 3. Realization as a small Markov model

Take $L=4C\,2^{5dt}$ rounds and $H=1+5tL+R$. The states are a start state, an absorbing dead state and triples $(j,u,x)$ holding the index, target and current symbol. Actions are bits. The initial state is start. Ignore its first action and enter the first presentation of a fresh round.

For round $\ell$ let $b_\ell=2+5t(\ell-1)$. Its presentation slots start at $b_\ell$, its queries at $b_\ell+n$, and its last query is at $b_\ell+5t-1$.

- Live entry samples $J,U$ and the first symbol by the rule in §2. Each presentation action is ignored. The next presentation retains $J,U$ and generates its own symbol. After the last presentation set the current symbol to zero.
- On query $k$, counting from zero, compare the action with bit $k$ of $U$. A wrong answer goes to dead. A correct answer keeps the live state until the last bit. At that bit, success enters a fresh first presentation for the next round or keeps the live state if the round was the last. There is no extra observation between rounds.
- During the last $R$ stages the state stays fixed. Actions before the last observation in this tail have no effect. Complete unused rows by keeping start fixed after stage 1, applying the same live rules to all live states and restarting any unused live row at stage 1. Dead stays dead everywhere.

The ordinary signal gives $x$ on a live presentation, $j$ on a live query and a success symbol on a live terminal stage. Start and dead have their own symbols. All these alphabets are disjoint. Independently at each observation, replace the ordinary signal with a tagged copy of the full current state with probability $\lambda$. A tagged signal and the clock still determine the ordinary signal. Each terminal observation pays one for ordinary success or a tagged live state. Every other reward is zero.

Write $P_h$ for the ordinary observation matrix. In the two disjoint sets of output coordinates the channel is

$$
Q_h v=(\lambda v,(1-\lambda)P_h v).
$$

Keeping the first coordinates proves $\|Q_hv\|_r\ge\lambda\|v\|_r$ for $r=1,2$ on every signed vector. Reading the tag and decoding arbitrarily otherwise succeeds with probability at least $\lambda$ for **each** state. This includes all unreachable rows.

A full-history policy can recover the word, then return the requested bits correctly, even on a round with no tags. In fact $nt=4t^2$ bits suffice, overwriting each position in order each round. As at most $R$ rewards can be nonzero, $V^\star=R$.

## 4. Why a small message fails

Fix a controller and all its random choices independently of the environment. Every decision is now a table from current observation and message to action and next message, indexed by stage. Fix any incoming message while still alive **before** a fresh round is sampled.

Call the round quiet when all $5t$ signals are ordinary. We may sample even the flags for slots after a possible error. The event has probability $p=2^{-5dt}$, independently of the word, index and past. Condition on this event. The message at the end of the presentations is then a function of the word alone, with the fixed inputs suppressed.

For each possible message, simulate the controller on each possible query index $j$. Supply the live ordinary query signal $j$ for all $t$ bits, even after a simulated mistake. The resulting $t$ bits define a symbol $y_j$. This gives one vector $y$ of answers per message. For a real quiet round, success occurs exactly when $X_J=y_J$ for the chosen message. Indeed, until the first wrong bit both the simulated and actual observations and messages agree by induction. The first discrepancy from the correct answer is therefore fatal in the actual round. Feedback after death cannot help.

For one fixed vector $y$, agreement at any specified set of $2t$ positions has probability $m^{-2t}$. There are at most $2^{4t}$ such sets. If $B\le t^2$, a union bound over all sets and all possible messages gives

$$
\Pr\{\text{some answer vector matches at least }2t\text{ positions}\}
\le 2^{B+4t}m^{-2t}
\le 2^{4t-t^2}\le \tfrac14.
$$

Outside this event even the chosen message gives fewer than half the symbols correctly. The index is still uniform given the word. Thus the quiet-round success probability is at most $1/4+1/2=3/4$. Even if the controller always succeeds when at least one tag appears, the unconditional failure probability is at least $p/4$.

## 5. Carrying the message across rounds

We give the correspondence between the physical process and the finite averages in the [Lean source](lean/Solution.lean#L1143-L1193). This step matters because a surviving controller may use everything its retained message says about earlier rounds.

For each round presample an independent record $(J,U,F_1,\ldots,F_n)$ as in §2 and an independent word of $5t$ uniform digits from $\{0,\ldots,2^d-1\}$. Digit zero produces the ordinary signal. Every other digit produces the tag. The terminal tail uses fresh digits. On a uniform finite product, prescribing any coordinates leaves the product of the remaining alphabet sizes many completions. Hence untouched coordinates have the required fresh conditional laws.

Induct on the slots up to failure. The initial transition uses the first record. At the next presentation the only new input used is the current independent symbol, unless the index forces the target. Both cases give precisely the transition in §3. Query transitions use no new symbol. Each signal uses one previously untouched digit, and the controller acts by its fixed table. This reproduces the joint law of the observation, action, next message and hidden state at each step. At the final bit, correctness is determined by the old state and action. The fresh record used upon success is independent of those variables, even though checking the bit and restarting constitute a single transition. Thus the cut in §4 precedes any information about that record. After failure every payoff is zero, so unused future records can be ignored.

For fixed tables let $W_\ell(a)$ be the probability of surviving rounds $\ell$ through $L$ from an incoming live message $a$. Let $I$ be the current success indicator and $a'$ the actual message after the last answer. By the preceding law and the absorbing failure state,

$$
W_{L+1}(a)=1,\qquad W_\ell(a)=\mathbb E[I\,W_{\ell+1}(a')].
$$

The expectation is over the current record and digits. This is the [finite recursion](lean/Solution.lean#L1325-L1331) used by the certificate. The terminal tail pays $R$ times the final survival indicator on every sample path. A uniform continuation bound $W_{\ell+1}\le c$ therefore gives $W_\ell(a)\le c(1-p/4)$ for **every** incoming message. Induction yields

$$
W_1(a)\le(1-p/4)^L\le e^{-Lp/4}=e^{-C}.
$$

There is no independence assumption on the success events and no reset of the controller's message.

For randomized strategies, condition on an external seed chosen independently of the environment. For a randomized response rule, sample a pair consisting of an action and next message from its joint distribution for each stage, observation and incoming message. Independent draws for these table entries implement fresh randomness because at most one entry of a given stage is used. If the controller also uses shared randomness independent of the environment, first condition on that randomness and then draw from the conditional response tables. Once the seed is fixed, the controller must still respect the message interface. For instance, a tape pointer determined by the past must be counted if it affects a later choice. There are finitely many possible sequences of such finite tables and initial messages, so pushing the seed law onto them gives the [finite mixture](lean/Solution.lean#L1367-L1384) used in the proof. The ignored first action can be absorbed into the initial message. Unused actions in the terminal tail do not affect value. Averaging the bound over the mixture gives $V^\pi\le R e^{-C}$. Hence $B\le t^2$ would entail a loss strictly greater than $\varepsilon$.

## 6. Fitting every sufficiently large cap

The state count is $nm^2+2$. Adding the ordinary alphabet to the tagged states gives $nm^2+m+n+5$ observations. There are two actions. Set

$$
a=5d+4,\qquad K\ge2^{(5+C+R)a},\qquad
t=\left\lfloor\frac{\lfloor\log_2 K\rfloor}{a}\right\rfloor.
$$

Then $t\ge 5+C+R$. Since $t\le2^t=m$ and $m\ge32$, the observation count is at most $10m^3\le m^4$. Also

$$
H=1+20tC\,2^{5dt}+R
\le 2^{5dt}(1+20tC+R)\le2^{5dt}m^4.
$$

The last inequality follows from $C,R\le t$ and $22m^2\le m^4$. All four sizes are bounded by $2^{at}\le K$. Finally $\lfloor\log_2 K\rfloor+1\le a(t+1)\le 2at$. Every controller meeting the tolerance consequently satisfies

$$
B>t^2,\qquad
B>\frac{(\lfloor\log_2 K\rfloor+1)^2}{4(5d+4)^2}.
$$

This gives the claimed order for every sufficiently large integer cap. If the preceding binary action is supplied separately for free, include that bit in the carried message and apply the same inequality to $B+1$.

## 7. What makes the example hard

The word contains many independent answers while the environment only needs to check one. A rare stretch of ordinary observations turns the choice into a classical random access problem. Repetition makes the cost of those stretches visible in expected reward. Both the coding argument and repetition have extensive precedents, as detailed in the [prior-work review](review/literature.md). The proposed contribution is the sharp execution-memory bound with the four size constraints and the three sensor guarantees. The [scope review](review/scope.md) distinguishes the formal results from the written correspondence.
