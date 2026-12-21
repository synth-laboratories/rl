# A lower bound for matching an expert’s arrival curve

**No.** There is no universal $C$ giving bias at most $C/N$ for one learned policy across all states and all times in the formulation of [FRL-031](../../../questions/FRL-031/v1/). We give a finite example with known dynamics, two actions, full demonstrations and deterministic Markov experts. A single absorbing state suffices to witness the failure.

## A game of deadlines

Fix $N\ge1$, $L\ge1$, $M=2^L$ and $B\ge M$. Form the complete binary tree of intervals obtained by halving $[0,M)$ down to unit intervals. Each of the $M-1$ internal intervals $I=[a,b)$ has an integer midpoint $c$.

The $B$ initial states are equally likely. Assign one to each internal interval and leave the rest unused. There are $M+1$ additional states $w_0,\ldots,w_M$. At $w_k$ both actions lead to $w_{\max(0,k-1)}$. At the start for $I$, action zero leads to $w_c$ and action one leads to $w_a$ or $w_b$ with equal probabilities. Unused starts lead to $w_M$ under either action. The horizon is $M+2$. All rewards may be zero. No expert actions are revealed in advance.

The expert $\theta$ takes action $\theta_I\in\{0,1\}$ at the start for $I$ and zero elsewhere. The learner gets $N$ independent demonstrations, including later states and actions. Its one output may randomize. Let $d^\pi_t$ be the state distribution at time $t$ under policy $\pi$, counting the initial state as time 1. Define the signed bias at offset $j$ by

$$
D_\theta(j)=\mathbb E[d^{\hat\pi}_{2+j}(w_0)]-d^{\pi_\theta}_{2+j}(w_0), \qquad 0\le j<M.
$$

The expectation integrates the sample and learning randomness. For these goal coordinates we claim the exact identity

$$
\inf_{\text{learner}}\max_{\theta,j}|D_\theta(j)|
=\frac{L}{4B}\left(1-\frac1B\right)^N.
$$

The learner on the left must use the same output for every $j$. The maximum over every state and time in the question is at least this large.

## Reducing a demonstration to what it reveals

Write $p_I(\theta)$ for the chance of choosing action one at a fresh start for $I$, averaged over demonstrations, learner randomness and the learner's action selection. Subsequent actions cannot affect the countdown, even when chosen using the full history.

Given the ordered starts and the bits seen at those starts, we can simulate every demonstration by tossing an independent fair coin for each first transition. Unobserved bits can be set to zero without changing any trajectory. Consequently, if no demonstration starts at $I$, the distributions of the entire input are identical for two experts differing only at $I$.

An arrival at $w_k$ at time 2 reaches $w_0$ by time $2+j$ exactly when $k\le j$. Define the contrast

$$
h_I(j)=\mathbf 1_{\{a\le j<c\}}-\mathbf 1_{\{c\le j<b\}}.
$$

The conditional difference between taking actions one and zero is $h_I(j)/2$. Averaging over the known initial law gives

$$
D_\theta(j)=\frac1{2B}\sum_I (p_I(\theta)-\theta_I)h_I(j).
$$

## One deadline aligns all the signs

Starting at the root, go left at bit zero and right at bit one. Let $P_\theta$ be the $L$ internal nodes visited and $j_\theta$ the unit interval’s left endpoint. This deadline depends on the expert alone. Every off-path contrast vanishes, while on the path $h_I(j_\theta)=1-2\theta_I$. Hence

$$
D_\theta(j_\theta)=\frac1{2B}\sum_{I\in P_\theta}|p_I(\theta)-\theta_I|.
$$

Crucially, each $p_I$ already averages over the data. The derivation works for bias even if an estimator tries to compensate for its unobserved inputs by deliberately deviating on observed ones.

Fix $I$ and all bits except its own, and call the two completions $\theta^0,\theta^1$. The chance of missing this start is $\alpha=(1-1/B)^N$. The common conditional mean probability of action one on that event is some $u$ in $[0,1]$. On the complementary event both errors are nonnegative, so

$$
p_I(\theta^0)+1-p_I(\theta^1)\ \ge\ \alpha u+\alpha(1-u)=\alpha.
$$

Membership of $I$ in $P_\theta$ depends only on strict ancestors. The two completions therefore have identical membership at $I$. Average the preceding inequality over uniform independent expert bits and sum over $I$. Since each path has exactly $L$ nodes,

$$
\mathbb E_\theta D_\theta(j_\theta)
\ge\frac{\alpha}{4B}\sum_I\Pr_\theta(I\in P_\theta)
=\frac{\alpha L}{4B}.
$$

Some fixed expert and fixed deadline attain at least the average. They can be selected before any training observations.

## Matching the bound and ruling out a universal constant

A learner can copy each observed initial action and use probability $1/2$ at every unseen start. Its absolute error in the mean action probability is $\alpha/2$ at each node. At any deadline there are exactly $L$ nonzero contrasts. The triangle inequality yields the claimed upper bound on the goal coordinates.

Take $B=2N$ and $2^L\le2N$. A union bound gives $\alpha\ge1/2$. The worst bias is at least $L/(16N)$. For any putative constant $C$, choose a positive integer $L>16C$ and take $N=2^L$. Every learner fails the proposed guarantee on this finite game. The state count and horizon grow along this sequence.

## What if a deadline is announced?

For one fixed $j$, exactly $L$ starts affect the goal probability. At each such start call the action increasing arrival probability the positive action. The first relevant demonstration, conditional on one existing, comes from a uniform relevant start. Its indicator of a positive action has mean equal to the fraction of relevant starts with positive expert actions. Use that indicator as the probability of the positive action at every relevant start. Default to one half if no relevant demonstration occurs. The resulting absolute bias is at most

$$
\frac{L}{4B}\left(1-\frac{L}{B}\right)^N\le \frac{1}{4eN}.
$$

The inequality uses $(1-x)^N\le e^{-Nx}$ and the maximum of $x e^{-Nx}$. This calculation illustrates the difference in quantifiers. It supplies a separate policy for each deadline. The problem of matching every state at a single preannounced layer of an arbitrary MDP remains outside the proof.

[Lean proof](lean/Solution.lean) · [Scope and correspondence](review/scope.md) · [Prior work](review/literature.md)
