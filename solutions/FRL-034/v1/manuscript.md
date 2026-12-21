# An exact test for control after passive prediction

## Abstract

When can a representation trained on states alone preserve all optimal action values? We give a finite test for every exact maximizer of lagged mutual information with a shared stochastic encoder and enough symbols to encode the state. Under a stationary data law, compare both forward and reverse conditional distributions at the chosen lag. For every pair agreeing in both directions, require equality of the controlled one-step rows separately for each action. This condition is necessary and sufficient for all real rewards paid on arrival. Applying the test requires the controlled model as well as the data law. We also establish that the sets of maximizing encoders grow with lag and stabilize by the number of states minus one.

## Problem and criterion

Let $S,A$ be nonempty finite sets of states and actions. Action $a$ has row-stochastic matrix $P_a$. A stationary behavior policy $\pi$ induces $B(i,j)=\sum_a\pi(a\mid i)P_a(i,j)$. Let $\mu$ be its invariant probability with all coordinates positive. At lag $k\ge1$ define

$$
K=B^k,\qquad R(i,j)=\frac{\mu_j K(j,i)}{\mu_i}.
$$

Use the same encoder $E$ at both endpoints, with independently sampled codes given the states. Its alphabet has at least $|S|$ symbols. The objective is the mutual information of these codes. A merge means equality of the two complete rows of $E$. Use a fixed discount $0<\gamma<1$. For a real state reward $r$, the initial action is fixed, the next state pays $r$ with weight one, and future actions maximize the expected discounted return in the original process.

**Theorem.** Every maximizing encoder merges only states with equal optimal values for every initial action and every such reward if and only if, for all $i,j$,

$$
\begin{aligned}
K(i,\cdot)&=K(j,\cdot),\quad R(i,\cdot)=R(j,\cdot)\\
&\Longrightarrow P_a(i,\cdot)=P_a(j,\cdot)\quad\text{for all }a.
\end{aligned}
$$

We call the two equalities on the left a match. No requirement on the policy beyond the stated data law is needed for this implication. In particular the theorem covers the question’s full-support behavior policies.

## 1. Which states may share a symbol?

Write $L_{ij}=K(i,j)/\mu_j$. This is the joint state-pair density relative to two independent draws from $\mu$. For code symbols $x,y$, give a state pair weight

$$
w_{ij}^{xy}=\mu_i\mu_j E(i,x)E(j,y).
$$

The sum of these weights is the product of the code marginal masses. When this sum is positive, the weighted average of $L_{ij}$ is the analogous density ratio for the code pair. Apply Jensen’s inequality to $t\log t$, continuously extended by zero at zero. Summing over codes bounds their mutual information by that of the original endpoints. The bound is attained by an injective deterministic encoder.

Strict convexity implies equality precisely when each rectangle of positive weights has constant $L_{ij}$. Empty rectangles contribute nothing. Zero transition probabilities within a rectangle still enter this equality test.

If two states share an output symbol with positive probability, hold the other endpoint at any state and choose one of its possible symbols. The equality test first gives equal rows of $L$, then equal columns by reversing the roles. These are exactly the equalities of $K$ and $R$ in the theorem. Conversely, if sharing implies both equalities, any two entries in a positive rectangle agree by changing one endpoint at a time.

Thus every maximizer satisfies a stronger property than the specified merge test. For necessity, every matching pair can actually be merged by a maximizer. Give the pair one symbol and every other state a distinct symbol. This is possible at the stated alphabet size.

## 2. Which states may be merged for control?

Put $Mf(i)=\max_a(P_a f)(i)$. The map $f\mapsto r+\gamma Mf$ contracts the maximum norm. Write $v$ for its unique fixed point. The optimal value after choosing $a$ at $i$ is

$$
Q_r^\star(i,a)=(P_a v)(i).
$$

To see the timing, fix the initial action and let $w_n(j,b)$ be the probability of state $j$ and action $b$ at time $n+1$ under any continuation. Summing over actions gives $P_a(i,j)$ at $n=0$. At the next step it gives $\sum_{\ell,b}w_n(\ell,b)P_b(\ell,j)$. These equations hold for arbitrary randomized history-dependent continuations by total probability.

The Bellman inequality $r(j)+\gamma(P_bv)(j)\le v(j)$ summed against these masses telescopes after discounting. The terminal term vanishes by boundedness. The omitted reward tail after $n$ payments is bounded by $\|r\|_\infty\gamma^n/(1-\gamma)$, justifying evaluation by the series of expected rewards. One deterministic policy choosing a maximizing action at every state makes all inequalities equalities. Thus even the larger optimization over all nonnegative flows with these marginal equations gives exactly the same value.

Equality of controlled rows plainly suffices for equality of all such action values. In the reverse direction choose any vector $f$ and the legitimate state reward

$$
r=f-\gamma Mf.
$$

The unique fixed point is now $f$. Taking $f$ to be each coordinate indicator in turn recovers every coordinate of every controlled row. Combining this equivalence with the possible merges in Section 1 proves the theorem.

## 3. How changing the lag affects the answer

A forward row equality persists after multiplication by $B$. The reverse kernel is the corresponding power of $D_\mu^{-1}B^\top D_\mu$, so the reverse equality also persists. The sharing criterion therefore makes the set of maximizing encoders nested with increasing lag. The information scores themselves can change.

Let $n=|S|$. A row difference evolves in the $(n-1)$-dimensional zero-sum subspace. If it first vanishes at step $m>0$, its first $m$ iterates, starting at step zero, are linearly independent. In any relation multiply by the power that carries its earliest nonzero term to step $m-1$. All later terms vanish, a contradiction. Thus $m\le n-1$. Apply this separately in both directions. By lag $n-1$ the maximizing sets have stabilized.

## What is required to apply the test?

Two states and two actions illustrate the distinction. Under uniform behavior, independent fair transitions under both actions and the pair of actions “stay” and “flip” yield identical passive observations. A constant encoder maximizes prediction in both worlds. Only the first world passes the controlled-row check. The theorem requires those rows as inputs. It does not assume that the agent is given them during representation learning.

[Rakelly’s dissertation, Section 2.6](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2020/Archive/EECS-2020-224.pdf#page=25) poses a broader direction. The [prior-work comparison](review/literature.md) credits results on sufficient statistics, lagged information and optimal values. [Solution.lean](lean/Solution.lean) proves the exact equivalence in `checkedAtLag`, the nesting and cutoff in `checkedNesting` and `checkedCutoff`, and the flow interpretation in `checkedVerification`. [Scope review](review/scope.md) · [Version and credits](README.md)
