# Choosing a terminal score table is NP-hard with three decisions

**Yes.** For [FRL-054, revision 1](../../../questions/FRL-054/v1/), it is NP-hard to decide whether **there exists** a fixed table of continuation scores that attains at least a given expected reward. This holds with horizon three, lookahead two and two actions per state. The model is known. Every random time slice has explicitly listed joint outcomes. Scores in $[0,1]$ suffice, and the answer is independent of the rule for breaking ties.

## 1. The decision problem

[Merlis, §5](https://arxiv.org/pdf/2601.10418v2#page=10) asks about computing optimal values for a rolling model predictive controller. We use the rule in [Eq. 37](https://arxiv.org/pdf/2601.10418v2#page=40). Before the episode the designer fixes a real score for each state and time. At a decision, the controller sees the realized rewards and transitions of every reachable plan within the window. It chooses a plan maximizing the visible reward sum plus the score of the first state outside the window. Scores after the episode are zero. Only the first action is executed. The window advances by one step.

Our objective is the expected sum of **actual** rewards. A score has no direct payoff. The decision threshold, rational input and tie convention are those of the linked revision.

## 2. A graph in the first observation

Take a directed graph with $n$ vertices and $m>0$ arcs. Define

$$
c=\frac{1}{16(n+1)},\qquad g=\frac18-c.
$$

There are two actions at each decision. The root pays zero. At time one, draw an arc $i\to j$ uniformly and choose one of two equally likely contexts. Each of the $2m$ listed outcomes sets **both** root transitions.

| Context | First action 0 | First action 1 |
|---|---|---|
| Comparison | Direct to $j$ with bonus | Flexible at $i$ |
| Check | Direct to $j$ without bonus | Safe |

The table entries name time-two states. The time-two slice is deterministic.

| Time-two state | Reward | Successor under 0 | Successor under 1 |
|---|---|---|---|
| Direct to $j$ with bonus | $c$ | $X_j$ | $X_j$ |
| Direct to $j$ without bonus | $0$ | $X_j$ | $X_j$ |
| Flexible at $i$ | $0$ | $X_i$ | $D$ |
| Safe | $0$ | $D$ | $D$ |

At time three, one independent fair bit pays its value at **every** $X_i$. The state $D$ pays $1/4$ regardless of the bit. Either action produces the same reward and ends the episode. This correlation across coin states within one slice is permitted by [§2 of the model](https://arxiv.org/pdf/2601.10418v2#page=3).

The entire state space consists of a root, at most $3n+1$ middle states, $n+1$ final states and a zero-reward sink. Send every unused state-time-action combination to that sink with zero reward. A check can show the same two successors for different incoming arcs. The construction never needs to tell those checks apart.

## 3. What the controller sees and what it earns

Write $w_j$ for the score at $X_j$ and $d$ for the score at $D$. Only the time-three scores matter. At the root, both visible slices have been realized. Maximizing over the second action gives these first-action scores.

| Context | Action 0 | Action 1 |
|---|---|---|
| Comparison | $c+w_j$ | $\max(w_i,d)$ |
| Check | $w_j$ | $d$ |

The bit lies outside this preview. At time two the bit enters the window whenever a coin is reachable. The controller can then choose the better realized reward. Thus a flexible state pays 1 on heads and $1/4$ on tails. Its conditional expected return is $5/8$. A direct state on a comparison pays $1/2+c$ on average. Taking the flexible route gains $g>0$. On a check, choosing the safe route costs $1/4$ relative to the direct route.

These conditional averages use independence across time. The context and the first action do not select for the unseen bit.

## 4. An acyclic upper bound

Let $M$ be the largest number of arcs in an acyclic subset of the graph. Define the threshold for $k$ arcs by

$$
b(k)=\frac{m(1+c)+kg}{2m}.
$$

**Claim.** The maximum expected return over all tables is exactly $b(M)$.

Fix any scores and any maximizing tie decisions. For an arc $i\to j$, add the conditional returns for its two contexts. The direct choices give the baseline $1+c$. The sum is

$$
1+c+g\,\mathbf 1_{\{\text{flexible}\}}
-\tfrac14\,\mathbf 1_{\{\text{safe on check}\}}.
$$

A lost check costs more than a comparison can gain. For a positive net gain, the planner must therefore take the flexible route on the comparison and the direct route on the check. Even with favorable ties this requires

$$
\max(w_i,d)\ge c+w_j,\qquad w_j\ge d.
$$

Since $c>0$, it follows that $w_i>w_j$. All arcs with this strict descent form an acyclic set. Each can gain at most $g$ over baseline, and every other arc gains at most zero. Summing the paired returns and dividing by $2m$ gives the upper bound $b(M)$.

## 5. One table that attains the bound

Take any acyclic subset $A$ of the arcs. Let $r_i$ be the number of vertices reachable from $i$ by a nonempty directed path in $A$. No vertex reaches itself, so $0\le r_i<n$. If $i\to j$ belongs to $A$, then $i$ reaches $j$ and every descendant of $j$, while $j$ cannot reach itself. Consequently $r_i\ge r_j+1$.

Set

$$
d=0,\qquad w_i=\frac{r_i+1}{n+1}.
$$

All checks strictly favor the direct action. Every arc in $A$ strictly favors the flexible action because $w_i-w_j\ge 1/(n+1)>c$. The remaining comparisons give at least the baseline. This single table guarantees $b(|A|)$ under **every** maximizing tie rule. Taking $|A|=M$ proves the claim.

## 6. Complexity and an accuracy consequence

[Feedback Arc Set, Karp’s Main Theorem, problem 8](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/Karp.pdf#page=14), asks whether removing at most $q$ arcs can eliminate all directed cycles. For $0\le q\le m$, this is equivalent to $M\ge m-q$. The map $b$ is strictly increasing. Hence the graph instance has answer yes exactly when some table gives expected reward at least $b(m-q)$. Empty graphs or budgets exceeding the number of arcs are immediate yes cases and may be mapped to a fixed yes instance.

Use an explicit vertex and arc list. There are $O(n)$ states. Writing full joint outcome tables takes $O((m+1)(n+1))$ entries for the three slices. There are $2m$, one and two listed outcomes respectively. The probabilities, rewards, indices and target have bit length $O(\log(n+m+2))$ each. The construction takes polynomial time and never computes $M$. This proves the claimed NP-hardness.

The result also quantifies an approximation obstacle. Consecutive thresholds differ by $g/(2m)\ge 3/(64m)$ since $n\ge1$. Estimating the optimum with absolute error at most $1/(64m)$ would recover $M$ by rounding to the nearest threshold. This consequence applies to a tolerance that shrinks with the graph. The proof gives no fixed additive inapproximability constant.

## 7. Scope

The hard decision concerns global selection of a table. Given a particular rational table, its value on this family follows by enumerating the two contexts per arc and averaging over the fair bit. Enumerating the four visible plans at a root is also cheap. The difficulty lies in using the same scores in all those comparisons.

The [Lean proof](lean/Solution.lean) checks the game equations, the extraction and construction of acyclic certificates, and the decision equivalence for every maximizing selector. The embedding in the controller, encoding argument, known hardness theorem and accuracy consequence are given here in ordinary mathematics. The [scope review](review/scope.md) lists the precise formal statements.
