# FRL-448 · Perturbed coins can keep Howard iteration slow

## The lower bound

Yes. Start Howard's policy iteration with action zero at every decision state. For each integer $d\ge1$, the construction gives a reachability Markov decision process on $N=32d^2+62d+21$ states with two absorbing states, one the goal. Every other state has either two deterministic actions or one action with two equally likely successors. For every valid row perturbation of size at most $1/(256d)$ that leaves originally absent edges absent, the algorithm follows the same sequence and takes exactly
$$
(d+19)2^d-(5d+19)
$$
strict-improvement rounds before the first unchanged round. Each round evaluates the current policy exactly and updates all strictly improvable states simultaneously. Ties retain the current action. Every fixed deterministic stationary policy reaches one of the sinks almost surely, including under perturbation. [Manuscript §§1–2](manuscript.md#1-answer)

The radius $1/(64\sqrt N)$ works throughout the family, and $1/N$ works for $d\ge6$. Thus for unbounded $N$, with at most $2N$ state-action pairs, the infimum of the round count over the $1/N$ ball is at least $\exp((\log 2)\sqrt N/11)$. Each coin's head probability may vary separately within the box. Its tail probability complements it so the row sums to one. Deterministic actions remain deterministic. [Manuscript §§2–3](manuscript.md#2-the-transition-graph) · [Christ and Yannakakis, §7](https://arxiv.org/pdf/2212.00083v1#page=37)

## How the counter works

A long run of heads supplies a tiny probability using coins whose individual probabilities stay near one half. Shared parts of the construction let the proof compare two very close values using their common endpoints. A clock made of binary decisions forwards its input by one position per round. Once the clock completes, a feedback equation cancels the small probability that kept the clock's input hidden during the delay. Three synchronized rounds then write the next bit, update the suffix readout and reset the clocks for the next binary word. [Manuscript §§3–5](manuscript.md#3-margins-that-hold-throughout-the-perturbation-box)

## Evidence

`CoinPI.robust_reachability` checks the finite graph size, the lower bound and the common Howard trace at the two stated radii. `CoinPI.robust_count` checks the exact round count throughout the $1/(256d)$ box, including the first unchanged round. The [verification scope](review/scope.md) explains how the finite-horizon hit recursions and their limits connect the proof to policy evaluation. The [exercise](exercise.md) traces the role of a small probability and an exact tie. The [literature review](review/literature.md) compares the result with earlier lower bounds and recent variants. Human technical review is pending. Priority remains unestablished.
