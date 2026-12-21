# Linear regret from a rolling successor-feature window

## Abstract

A learner repeatedly selects an optimistic task and follows the corresponding policy for one action. Does it retain the regret guarantee proved for selection once per episode? Under a fresh full-length forecast at every decision, the answer is negative. A deterministic example with one feature, two tasks and three rewarded steps incurs exactly one thirty-second of regret per episode. The task policies satisfy the stated successor-feature greediness assumption. The true reward weight always belongs to the confidence set, and the two decisions that determine the return are strict for every history. The proof isolates a mismatch between the sliding forecast and the fixed episode boundary. It does not dispute the result for commitment at the initial state.

## The rule being tested

Use the finite-window interpretation of [Rupf et al., Eqs. 5–10, Algorithm 1 and A1–A4](https://arxiv.org/pdf/2510.20264v2#page=4). For task $z$, forecast the discounted feature sum of the current and next two states following its policy. For a specified first action $a$, let the prediction be

$$
\psi(s,a,z)=\phi(s)+\tfrac12\phi(t)+\tfrac14\phi(u)
$$

where $t$ follows $(s,a)$ and $u$ follows $(t,\pi_z(t))$. Write $\psi(s,z)$ for the prediction using the policy’s own first action. Forecasts do not incorporate resets. The task policy maximizes $z\psi(s,a,z)$ over first actions at each state.

The learner maximizes $w\psi(s,z)$ jointly over tasks $z$ and weights $w$ in its confidence set. They are separate variables. It takes one action from the chosen policy, observes the current-state reward and updates the ridge estimate before selecting again. Data persist across episodes. Regret compares the actual three-step reward to consistently following the true task’s policy from the start, with the same discount.

## A deterministic instance

Take discount $1/2$, task set $\{-1,1\}$, true weight $1$, feature bound, weight bound and ridge parameter all one, and identically zero noise with sub-Gaussian parameter zero. The initial state is always the root. The two actions are called plus and minus. The task $+1$ policy always takes plus, and the task $-1$ policy always takes minus.

| State | Feature | Plus successor | Minus successor |
|---|---:|---|---|
| root | 1 | left | right |
| left | $1/16$ | delayed | bonus |
| right | 0 | delayed | bonus |
| delayed | 0 | high | low |
| bonus | $1/4$ | end | end |
| high | 1 | end | end |
| low | $3/4$ | end | end |
| end | 0 | end | end |

At the root, the plus continuation reaches the zero-feature delayed state after either first action. The minus continuation reaches the bonus after either first action. Thus the left bonus makes plus optimal for the positive task and right optimal for the negative one. From either intermediate state the delayed branch contributes $1/4$ under plus and $3/16$ under minus. The bonus branch contributes $1/8$. Positive prefers the larger sum and negative the smaller. At delayed they respectively choose high and low. All other choices have identical consequences. This verifies the one-action greediness condition everywhere.

## Learning does not change the ranking

Let $b$ be the sum of squared observed features. Since $r=\phi$, Equation 8 yields design $1+b$ and estimate $b/(1+b)$. The [Equation 41 radius](https://arxiv.org/pdf/2510.20264v2#page=16) is one for every confidence parameter $1/n$ here. The feasible interval is given by

$$
(1+b)\left(w-\frac{b}{1+b}\right)^2\le1.
$$

Weight one is feasible since the left side becomes $1/(1+b)$. The upper endpoint is therefore positive for every possible history. All predictions are nonnegative, so maximizing over weights preserves the ordering of the forecasts. A maximizing selector exists, for example by taking the upper endpoint and resolving an equal forecast in favor of plus.

## The two strict decisions

At the root, the two forecasts are

$$
\psi(\mathrm{root},+1)=1+1/32,\qquad
\psi(\mathrm{root},-1)=1+1/16.
$$

The learner goes right. It then compares $1/4$ for plus against $1/8$ for minus. It takes plus to delayed. The last rewarded state is delayed itself. Its successor lies outside this episode, regardless of how a tie might be resolved. Only the root contributed reward, so the learner receives one and $b$ increases by one.

The benchmark always follows plus and sees root, left and delayed, worth $33/32$. Every episode resets to the same start. Induction gives $b=n$ and $R_n=n/32$. The gap is deterministic. Even a tie rule depending on additional history or fresh randomness cannot affect the two strict comparisons. Linear growth eventually exceeds any fixed polylogarithmic factor times $\sqrt n$ at dimension one.

## What changes with the clock?

The extra payoff would arrive one transition beyond the last rewarded state if the trajectory continued. Reset prevents its collection. A forecast ending at the current episode boundary would exclude it. This observation identifies the failed step and makes no general claim for that modified rule. [Proposition 5](https://proceedings.iclr.cc/paper_files/paper/2026/file/6a616eeef41984f3bb23f81c3b9cb689-Paper-Conference.pdf#page=16) concerns episode-start selection.

The proof compares with the true task policy under A1. Global optimality of that policy for a shrinking horizon is a stronger assumption. In this example a controller could improve the benchmark by turning left and then taking the bonus instead of the delayed route. The exact benchmark specified by the question already suffices for the lower bound.

[Solution.lean](lean/Solution.lean) proves `checkedCounterexample` for every episode count and every exact selector in the stated model. [Scope review](review/scope.md) · [Prior work](review/literature.md) · [Version and credits](README.md)
