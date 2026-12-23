# When can a new world model break ties without reversing a ranking?

A world model can change the ranking of policies without reversing any strict preference. For a finite list of stationary randomized policies the test starts with **one** model.

## What to look for

The discount must be positive. Find a model in which every state is reachable, two distinct policies have equal return, and some third policy has a different return. Check the tied policies’ expected immediate rewards at every state. If both vectors are the same constant vector, their tie is permanent. Otherwise this witness suffices.

The third policy matters. The question rules out a model that gives everyone the same return.

## A small example

Start in state zero. The current state pays its number and state one is absorbing. The discount is $1/2$. Each of three actions at zero has probability $q$ of reaching one. A policy that repeats that action has return $2q/(1+q)$.

| Action | Original probability | New probability | Original return | New return |
|---|---:|---:|---:|---:|
| A | $1/3$ | $1/2$ | $1/2$ | $2/3$ |
| B | $1/3$ | $1/3$ | $1/2$ | $1/2$ |
| C | $2/3$ | $2/3$ | $4/5$ | $4/5$ |

A and B separate. C stays above both.

## Why one witness suffices

Each return difference has the sign of a polynomial in transition probabilities. A separable tie lies on a zero set that a sufficiently small generic change can leave. Every strict comparison survives a sufficiently small change because there are only finitely many comparisons.

The proof uses three value vectors and a graph of permitted transitions to check reachability. It then gives a finite, potentially very large, formula in the original task entries. The result leaves lists of time-dependent policies outside the claim.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
