# One fixed model, even at the limit

Take γ = 9/10 and ε = 3/2. Each entry is (reward, deterministic successor). Use increasing state and action orders.

| State | Action 0 | Action 1 |
|---|---|---|
| 0 | (1/8, 1) | (1/2, 1) |
| 1 | (1/8, 2) | (7/8, 0) |
| 2 | (7/8, 2) | (3/4, 1) |

Start at A = (1,0,0); write B = (1,1,0). For pairs 01, 02, 12, the exact distances are

- A: (21/20, 21/20, 3/4);
- B: (15/4, 75/38, 135/76).

Indeed the only coupling transports between the two successors. Thus each new entry is the absolute reward gap plus γ times the old successor-pair entry. Substitution verifies the tables. This map contracts sup distance by at most γ, so the fixed tables are the limits (this convergence argument is on paper). Iteration from zero is monotone and bounded above by the fixed table. For B the first coordinate follows x′ = 3/8 + γx and the others y′ = 3/8 + γz, z′ = γy. At step 18 they equal the fixed entries times 1 − γ¹⁸, all strictly above 3/2. Thus for every n ≥ 18 and at the limit, A merges all states and B separates all three.

A's average reward is 1/2, giving constant lifted value 5. Greedy choices therefore maximize immediate rewards, yielding B. Under B the singleton values solve V₀ = 1/2 + γV₁, V₁ = 7/8 + γV₀, V₂ = 7/8 + γV₂, giving (515/76, 265/38, 35/4). State 1 now prefers action 0: 1/8 + γV₂ = 8 > 265/38. State 0 still prefers action 1 (same successor); state 2 prefers action 0 since both reward and successor value are larger. This returns A, with no greedy ties.

[Solution.lean](lean/Solution.lean) proves `FRL150.strong_cycle` for this single orbit at all depths ≥ 18 and the unique fixed pseudometrics. It also proves `FRL150.cycle_all_n`: for each positive finite depth a two-state example has a nonconstant period-two orbit.

## Depth checks outside Lean

For each depth 1–17, exact rational iteration from all eight policies reached a fixed policy. With only eight policies, a deterministic trajectory must repeat within eight updates; checking equality after 12 updates suffices. Hence 18 is the smallest cycling depth for these data and orders.

Fix the [two-state family](manuscript.md) at u = 2⁻¹⁷, stay reward 1/2 + u/4 and radius 1 − u/2. The stay distance increases with depth but is still below the radius at 17; the exit distance is 1 from step one. The same split and merge therefore alternate throughout depths 1–17, also checked by exact iteration. These two fixed models cover every positive depth.
