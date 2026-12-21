# A two-state lower bound for maximum likelihood imitation

**No.** The one-sided recoverability condition in [FRL-032](../../../questions/FRL-032/v1/) permits a rare action that improves the expert’s return by order $H$. We use this asymmetry to separate the likelihood of observed actions from the value of taking them.

## Theorem

For every integer $H\ge1$ there is an $H$-step MDP with deterministic transitions, two nonterminal states, three actions, rewards in $\{0,1\}$ and a class of two stationary stochastic policies. One policy is the expert. Its value minus the value of any forced action with expert continuation is at most one at every state and step.

For each $1\le n\le H^2$, with probability at least $1/512$ over $n$ independent expert demonstrations, the unique maximizer of likelihood in this class has expected total reward more than $1/128$ below the expert’s. A demonstration includes all states and actions. In particular every choice among maximizers fails with probability greater than $1/1024$ at accuracy $1/128$.

## A rare opportunity

Every episode starts in state 0. Action **hit** moves to state 1. Actions **miss** and **wait** leave the state unchanged. State 1 is absorbing. The reward for an action is the resulting bit, so the first hit earns one immediately and once at each subsequent step. After paying the last reward we may send both states to a common terminal symbol.

Put $r=1/(4H)$, $q=r+r^2$ and $p=r-r^2$. Use the following action probabilities at every step in both states, with fresh randomness. The middle row is a reference distribution used only in the proof.

| Policy | Hit | Miss | Wait |
|---|---|---|---|
| Expert | $q$ | $p$ | $1-2r$ |
| Reference | $r$ | $r$ | $1-2r$ |
| Rival | $p$ | $q$ | $1-2r$ |

All entries are positive and the rows sum to one. The probabilities depend on $H$. The two learning candidates disagree only about how to divide the same small probability between hit and miss.

## A fixed gap in return

For hit probability $u\in\{p,q\}$, let $D_t(u)$ be the expected number of unrewarded steps in $t$ remaining moves from state 0. Then
$$
D_0(u)=0,\qquad D_{t+1}(u)=(1-u)(1+D_t(u)).
$$

For $0\le t\le H$ we have $t/2\le D_t(u)\le t$. The upper bound follows by counting steps. For the lower bound, the chance of no hit by each step $i\le t$ is at least $1-iu\ge1/2$, since $Hq\le5/16$. The [Lean proof](lean/Solution.lean#L102-L207) uses induction on the recurrence.

At state 0 with $t+1$ moves remaining, forcing a miss or wait costs $q(1+D_t(q))\le qH\le5/16$ under expert continuation. A forced hit helps. All actions have the same value at state 1. This checks every state and step, including those the demonstrations rarely visit. At the start a forced hit improves the expert’s return by $D_H(q)\ge H/2$, so a uniform bound on the absolute deviation would exclude this family.

Write $d_t=D_t(p)-D_t(q)$ for the expert’s advantage. The recurrence gives
$$
d_{t+1}=(1-q)d_t+(q-p)(1+D_t(p)).
$$

Induction gives $d_t\ge(q-p)t(t+1)/8$ through time $H$. Indeed, after substituting the inductive bound and $D_t(p)\ge t/2$, the slack above the next bound is at least
$$
\frac{q-p}{8}\,[2t+6-qt(t+1)]\ge0
$$
because $q(t+1)\le1$. Consequently
$$
d_H\ge 2r^2 H(H+1)/8\ge 1/64 > 1/128.
$$

## Strict likelihood ordering under the reference law

Set $T=nH$. Since transitions and resets are deterministic and the policies ignore the state, a length-$T$ action word determines the full ordered demonstrations. Conversely, the records contain every action. Their likelihood under each candidate is exactly the product of that candidate’s action probabilities. This includes actions after the first hit.

Write $P,Q,R$ for the expert, rival and reference laws of the word. Let $E=\{w:Q(w)>P(w)\}$. Equivalently the word contains more misses than hits. For a reference word of length $k$, let $F_k$ denote the probability of this strict ordering.

Condition on the first action. After an initial wait, the suffix must favor the rival. After a miss, the conditional probability that the rival wins is at least one half. To see this, exchange every hit and miss in a suffix. This preserves its reference probability and exchanges the two likelihoods. At least one member of each reflected pair favors the rival strictly after the initial miss, even for a tied suffix. Ignoring words that start with a hit therefore yields
$$
F_{k+1}\ge r/2+(1-2r)F_k,\qquad F_0=0.
$$
Induction gives $F_k\ge r\min(k,H)/4$. Inserting this lower bound adds at least $r/4$ until $k=H$ and maintains the bound afterwards, since $2rH=1/2$. In particular $R(E)\ge1/16$.

## Transfer to the expert law

For a single action the second moment of the reference likelihood ratio under the expert equals
$$
M=\frac{r^2}{q}+\frac{r^2}{p}+1-2r
=1+\frac{2r^3}{1-r^2}\le1+4r^3.
$$

The moment over $T$ actions is $M^T$ by independence. We have $Tr^3\le1/64$ because $n\le H^2$. By induction $M^k\le1+8kr^3\le2$ for $0\le k\le T$. Indeed the increase at each step is at most $4r^3 M^k\le8r^3$.

For each word, $(32P(w)-R(w))^2\ge0$ implies
$$
R(w)\le16P(w)+\frac{R(w)^2}{64P(w)}.
$$
Sum over $E$, then bound the last sum using all words. This gives
$$
1/16\le R(E)\le16P(E)+M^T/64\le16P(E)+1/32.
$$
It follows that $P(E)\ge1/512$. On $E$ the rival is the unique maximum likelihood policy. The return calculation completes the proof.

## What this rules out

At fixed accuracy $1/128$, confidence parameter $1/1024$ and class size two, every sample bound linear in $H$ up to fixed powers of logarithms eventually lies below $H^2$. The theorem rules out that guarantee for the specified log-loss learner. Both policies are stochastic. An unrestricted decision rule could always hit and earn the maximum possible return in this game.

The [formal certificate](lean/Solution.lean#L509-L544) proves the finite inequalities for every admissible $H,n$. The asymptotic comparison above is a consequence of those inequalities. See the [statement comparison](review/scope.md), [prior work](review/literature.md) and [exercises](exercise.md).
