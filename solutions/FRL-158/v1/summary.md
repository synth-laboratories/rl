# Can the same local shortcut help on one map and hurt on another?

**Yes.** Choose any viewing radius. A walker can start in exactly the same local map, at exactly the same distance from a proposed shortcut, and face opposite consequences from opening it.

## Two maps with the same number of vertices

The starting leaf and the two endpoints of the proposed edge share a hub. From that hub a long path leads to the rest of the map. For viewing radius $r$, put $n=r+64$.

| Far side of the hub | Total vertices | Change in expected time to visit every vertex |
|---|---:|---|
| A path of $n$ edges ending in a fan of $4n$ leaves | $4+5n$ | Decrease |
| A path of $5n$ edges | $4+5n$ | Increase |

Both maps have the same induced neighborhoods around the three marked leaves, including all visible degrees. The resistance between the endpoints before adding the edge is two in both maps.

## Why a shortcut can cost time

The new edge makes it easier to visit both local endpoints on one trip from the hub. It also makes each local trip longer on average. The distant branches determine how many opportunities the walk has to visit the local endpoints and what a return trip would cost if it missed one.

The manuscript computes both effects using hitting times. A second construction keeps the entire degree sequence fixed and moves only degree-two vertices between distant branches. The result is for a simple random walk with a prescribed start. A policy trained to seek unexplored vertices could behave differently.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
