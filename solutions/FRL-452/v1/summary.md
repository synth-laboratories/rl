# Can a full signed library of eigenoptions cover every state?

**No.** For every fixed discount $0<\gamma<1$, there is an MDP with 87,382 states and a prescribed reversible spectral basis for which every permitted library misses a state. Nevertheless, among instances with finite coverage, the largest minimum library on $n$ states lies between $n-1$ and $2(n-1)$. The minimum can be characterized exactly for [FRL-452](../../../questions/FRL-452/v1/).

## Why stopping matters in games

A game agent can reuse navigation skills that finish in different rooms or junctions. In a 100-state grid experiment by Machado et al., ten individual eigenoptions terminated across 16 states, and composing them with binary weights increased coverage to 96 states. [Grid experiment, Section 9.1](https://jmlr.org/papers/volume24/21-1213/21-1213.pdf#page=37).

The question supplies a fixed eigenbasis of the successor representation, orthonormal for the stationary law of an irreducible, aperiodic and reversible reference chain. Its $d=n-1$ nonconstant eigenfunctions each have two signed entries. A base option optimizes discounted successive differences of its signed eigenfunction, with zero reward for stopping. The keyboard evaluates those same base policies under a combined reward. At a target, every forced primitive action followed by any selected base policy must have nonpositive expected return. Stop wins ties, primitive ties use a fixed order, and every combination used for coverage needs a nonempty initiation set.

## Counting the signed entries

Ternary weights on coordinate $j$ give the effective integer coefficient $x_j=w_{j,+}-w_{j,-}$. The complete library permits five values per coordinate, from $-2$ to $2$. A single signed entry permits values between $-1$ and $1$.

For each signed base policy $i$, precompute the forced-action return vector $Q_i(s,a)$ under all $d$ unsigned reward coordinates. Its dot product with $x$ gives the combined return. The signed base policies that permit termination at $s$ form the set
$$
L_s(x)=\{i\mid Q_i(s,a)\cdot x\le0\text{ for every }a\}.
$$
Choose one nonzero vector $x_s\in\{-2,-1,0,1,2\}^d$ for each state. Define $L=\bigcap_s L_s(x_s)$ and $m_j=\max_s|(x_s)_j|$. This assignment can cover all states exactly when $L$ contains at least $m_j$ signs of coordinate $j$ for every $j$. Among assignments passing this test, minimize $\sum_j m_j$. If none passes, the answer is infinity. Every selected base policy must pass every target's return inequalities, including policies whose reward weights are zero at that target.

A zero effective vector makes every return zero and the option stops everywhere. Otherwise orthonormality gives a nonconstant potential. Its global maxima are termination states by the discounted potential-difference argument of Machado, Bellemare and Bowling. At the boundary of the minimum set, irreducibility supplies a primitive action with a positive chance of immediate improvement. The discounted potential-difference identity makes this action positive under every continuation, ensuring nonempty initiation. [Eigenoption termination, Theorem 3.1](https://proceedings.mlr.press/v70/machado17a/machado17a.pdf#page=3).

## A three-state example

Take two active rooms $A$ and $B$ and a passive hub $H$. For discount $\gamma=1/2$, give the three states stationary masses $7/32$, $7/32$ and $9/16$. Two raw features have the following values.

| State | $f_1$ | $f_2$ |
|---|---:|---:|
| $A$ | $1$ | $0$ |
| $B$ | $0$ | $1$ |
| $H$ | $-1/6$ | $-1/6$ |

Subtracting $1/8$ from each feature and dividing by $\sqrt{7/32}$ makes them centered and orthonormal for these masses. There is one primitive action per destination. At an active room, that action jumps directly to its destination. At the hub, each action uses the same transition probability row of $P=(1-\rho)I+\rho\mathbf1 p^\mathsf T$, where $p$ is the vector of masses and $\rho=1/100$. The reference policy chooses a destination-labelled action according to the row of $P$ at the current state, inducing $P$ itself. The centered functions are eigenfunctions of $P$ and its successor representation.

The two positive entries suffice. Weights $(1,0)$, $(0,1)$ and $(-1,-1)$ give maxima at $A,B,H$, respectively. If coordinate 2 is missing, a combination using $f_1$ with a positive coefficient admits a positive forced jump $B$ to $A$ in raw feature units, even under the negative base continuation. It moves from $A$ to $H$ and stops, yielding $1-(1/2)(7/6)=5/12$. The [worked exercise](exercise.md) checks both coefficient signs and shows that the minimum is exactly two.

## Why the linear order and the obstruction coexist

The same construction with $n-1$ active rooms and one passive hub can be made at every discount. The proof forces a successful library to contain at least one signed entry of each coordinate, and selecting the $n-1$ positive entries suffices. Every finite optimum is bounded above by the total number of signed entries $2(n-1)$. This establishes the linear order among finite minima.

The counterexample instead uses just one active state with deterministic destination actions and nine groups of passive states. The groups have sizes $4^k$ for $k=0,\ldots,8$. Their centered orthonormal feature values vary across scales. Every nonzero vector with coordinates in $\{-2,-1,0,1,2\}$ gives at least one passive state a strictly greater potential than the active state. A common sufficiently small refresh probability ensures that the return including the forced jump to a higher-potential passive state stays strictly positive under every selected continuation. The active state remains uncovered even with the complete signed library.

The restricted editorial question fixes the spectral basis, ternary weights, exact stopping test and subset objective. Its coverage criterion concerns termination-set membership, irrespective of reachability from a particular starting state. The [proof](manuscript.md) gives the constructions and their correspondence to the [Lean certificate](lean/Solution.lean), which verifies the finite Bellman model, the exact minimum certificate, the obstruction and the linear family. Human review is pending.
