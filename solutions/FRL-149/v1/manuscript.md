# FRL-149 — Which resolute shifts come from one stationary reward?

## Local test

Write φ(s)=Φ(s,0). Compute the unique time-zero candidate y below. Let D(u,t)=F_y(u,t)−F_x(u,t) be the change in optimal continuation value, zero at termination. **A prescribed shift is realizable exactly when, for every state s, time t≥0 and action a,**

    Φ(s,t) − φ(s) = Σᵤ P(s,a,u) [D(u,t) − D(u,0)].                 (1)

For an initial slice alone, require just that the right side be independent of a. Adding its common value to φ gives the only possible extension. This replaces a search over rewards with one backward pass and local tests. It is an exact characterization, not generally a finite decision algorithm: arbitrary streams can require infinitely many checks. It concerns the full score map, not only histories observed with positive probability.

## Model and proof

Use finite nonterminal states S and finite nonempty actions, stationary real transition rewards R, nonnegative nonterminal kernel P with row sums ≤1, and one terminal outcome ⊥ taking the remaining mass. A missing action can duplicate a designated available action in both kernel and reward (and in the candidate); this preserves maxima and score constraints, not necessarily softmax probabilities after merging duplicates. Let d(0)=1 and 0≤d(k)≤1. All policies from all states terminate within H transitions almost surely. Let x(s,a)=Σᵥ p(v|s,a)R(s,a,v), including ⊥.

No positive nonterminal walk has H edges: choosing its actions by time would follow it with positive probability. Thus no cycles exist. Rank by longest remaining walk; every nonterminal edge decreases rank. A tight bound on the number of transitions including termination is ≤|S| (an arbitrary supplied upper bound need not be tight).

For any table z let V₀=0 and

    Vₙ₊₁(u,k) = max_b [d(k)z(u,b) + Σᵥ P(u,b,v)Vₙ(v,k+1)].
    F_z(u,t) = V_H(u,t+1),      Q_z(s,t,a) = z(s,a) + Σᵤ P(s,a,u)F_z(u,t).

Conditioning on the full past and current action gives the displayed mean reward and successor probabilities. By induction every randomized history policy averages quantities bounded by the displayed maximum. Choosing a maximizing action at each state, offset and remaining horizon attains it. Termination makes zero padding exact. Thus F is the policy maximum of expected rewards weighted d(t+1),d(t+2),…; the immediate coefficient in Definition 7 is **one**, not d(t).

For any target B, solve in increasing rank:

    y(s,a) = B(s,a) − Σᵤ P(s,a,u)F_y(u,0),    B(s,a)=Q_x(s,0,a)+φ(s).

Only lower rows occur on the right, so each row is forced and the resulting table works at zero. Subtract the time-zero score difference from the time-t difference: the immediate terms cancel, leaving exactly (1). This proves both directions since R′(s,a,v)=y(s,a) realizes y. All solutions are this reward plus arbitrary perturbations of conditional mean zero per row, including arbitrary changes off support. Evaluation at zero injects realizable shifts into ℝ^S; this is not a linearity claim.

## Classification

Put K={v : (P(s,a,·)−P(s,b,·))v=0 for every s,a,b}, with v(⊥)=0. The drift vector g_t=D(·,t)−D(·,0) must belong to K at every t. Deterministic alternative successors force equal drift, not necessarily equal potentials; a stop alternative forces the other action's expected drift to vanish. Where all actions end, Φ is constant in time. One action per state, or action-independent dynamics, permits every slice.

**Every slice extends iff the discount tail is constant or the dynamics are action-independent.** This holds for each fixed baseline. A constant tail gives identical windows and zero drift. Otherwise fix t with c=d(t+1)−d(1)≠0. In increasing rank, y(u,b) is φ(u) plus a quantity determined by lower φ and the baseline. Therefore F_y(u,t) is d(t+1)φ(u) plus a lower-row function: the common term comes outside the maximum. Thus g_t(u)=cφ(u)+a function of lower φ. This triangular map is bijective by rowwise substitution. If every slice works then K contains its whole image, forcing all action rows to agree. Likewise universal zero drift on nonempty S requires constant tail; universal zero *expected* drift requires constant tail or no nonterminal edges.

**Triviality and support.** For nonconstant tail the extendible slices lie in the inverse image of K under that bijection. Sources (states with no incoming edge) always allow arbitrary shifts supported on them: they change no continuation used by any predecessor. Hence on a nonempty DAG literal zero-only identifiability is impossible. If the row differences span all coordinates except sources, only those source shifts work: K is then the source subspace, and the triangular bijection maps that subspace onto itself (g_t=cφ there). This includes a stop and deterministic access to each nonsource among alternatives at its predecessor. Strictly positive transitions to every state contradict bounded termination; full support on allowed successors alone does not imply spanning. For example two identical positive rows on {u,⊥} impose nothing, while two distinct positive mixtures there force g_t(u)=0. Full action support of a Boltzmann policy does not imply transition rank either.

**Exponential d(k)=γᵏ.** For 0<γ<1, F_z(u,t)=γ^(t+1) max_b Q_z(u,0,b) by factoring the positive scalar from every continuation return and using the horizon bound. Hence D(u,t)=γ^(t+1)φ(u). Exactly φ∈K extend, with Φ(s,t)=φ(s)+(γ^(t+1)−γ)P(s,a,·)φ. Thus only source shifts work exactly under the spanning condition above. At γ=0 or 1 the tail is constant. These conclusions use the printed unweighted immediate score, not a rescaled objective.

## Examples and finite tests

Zero baseline, s can stop or go to u, all actions at u end, H=2, d(1)=1 and later weights zero. Slice (2,0) extends constantly: pay 2 at s and 0 at u. Slice (1,1) forces payments 1 for stop, 0 for go and 1 at u. At time one stop and go differ by 1 versus 0 relative to baseline, so no extension exists.

For fixed φ and candidate, a continuation plan gives a linear form in the window (d(t+1),…,d(t+H)). Finitely many deterministic plans suffice. Joint choices of maximizing plans for both tables cut out cones by linear dominance inequalities; on each cone the action equalities in (1) are affine because the time-zero terms are fixed. Thus good windows form a finite union of closed polyhedra within the cube, not generally cones (the failing example requires first coordinate 1). A known finite list of all occurring windows suffices for slice extension. For supplied Φ check the actual values on every occurrence as well. No uniform finite prefix suffices for arbitrary input streams: the example's first discount drop can be delayed indefinitely. The older selector test follows by expanding each plan's finite expected return into occupancy coefficients: necessity selects maximizers, sufficiency follows from their dominance inequalities; the shared unknown table can now be fixed to y.

## Prior work and scope

Skalse & Abate, [arXiv:2412.11155v1](https://arxiv.org/abs/2412.11155), preliminaries, Definitions 7–8 and Discussion; AAAI 2025 pp. 27637, 27640–42. Bounded path length, Qᴺ=Qᴿ at zero, and backward construction for arbitrary naïve potentials are known (published Theorem 5; preprint Theorem 6, longest-path construction). The preprint proof's displayed inductive formula appears to use a plus where the preceding rearrangement requires subtraction. We derive the minus sign directly from Q above. The row subtraction formula already makes uniqueness of the mean table an immediate inference, not a priority claim. The published naïve Theorem 7 corresponds to preprint Theorem 8 (appendix p. 14; preprint Theorem 7 is sophisticated): the proof uses softmax invariance, not inverse uniqueness. Appendix p. 17, ‘The Ambiguity of Resolute Policies’, already gives the constant-shift condition and points out the stationary-reward obstruction. What it leaves open is **when** such a reward exists. Equation (1), the universal-slice classification and the window analysis address that question; no claim of exhaustive literature priority.

## Translation lemma (mathematical, not a separate Lean theorem)

Restrict the chain to live states. The missing mass of each row is the probability of termination. Aggregate terminal rewards by their conditional mean given termination (choose zero if the mass vanishes). Conditioning on the next state then gives exactly `mean`, including the last reward. Conversely a constant reward across successors realizes any prescribed row mean. No decision follows termination.

By induction on n, `live` is the probability of surviving n transitions: start with one and sum the next survival probabilities against the live row. Thus a common almost-sure bound H implies the Lean premise for deterministic time-dependent choices. Conversely any positive live walk of length H could be followed with positive probability by prescribing its actions at those times. Without such walks no randomized history policy can survive H transitions. Consequently the stopped sum equals the infinite return almost surely. Conditioning successively on history, action and successor gives `policyReturn` by induction on the remaining steps; terminal branches have zero further return. The forced first action earns its unweighted mean, then continuation starts at d(t+1); H continuation steps suffice even after that first transition because all additional terms vanish. For immediate termination the live row is zero, so Q is the terminal mean at every time, and precisely time-constant shifts work.

## Lean map

`Structural.rank_exists`, `inversion`, `realize` and `transition_iff` establish the reconstruction. `local_iff` is the prescribed-shift answer; `policy_iff` connects policy optimization. `Examples.extending` and `Examples.impossible` check examples. `drift_onto` supports `classification`, the additional universal-slice result. The exponential, support and window refinements are mathematical arguments, not claimed as Lean checks.
