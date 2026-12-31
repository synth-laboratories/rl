# Answer FRL-150 revision 1: yes

For every positive finite number of metric steps there is a two-state model with a period-two orbit from round zero. The model and radius may depend on the step count. They never change during the orbit.

The question comes from Kemertas and Jepson, *Approximate Policy Iteration with Bisimulation Metrics* (TMLR 2022, [arXiv:2202.02881v3](https://arxiv.org/pdf/2202.02881v3)), who leave the possibility of policy oscillation open (p. 4). FRL-150 fixes one reading of their Algorithm 1 (p. 30): exact evaluation and greedy steps, the 1-Wasserstein distance, uniform weights and fixed tie orders. A [three-state model](three-state.md) gives the stronger second result.

## Why the switch reverses

At X, action 0 pays 1 and goes to Y; action 1 pays c and stays at X. At Y both actions pay zero and stay there. Start with go = (0,0), listing X first. Call (1,0) stay. Prefer X and action 0 on ties.

Point masses have just one coupling, so their transport cost is the previous distance between their destinations. Starting from zero, the diagonal stays zero. Under go the off-diagonal distance is 1 after any positive number of steps. Under stay it obeys d₀ = 0, dᵢ₊₁ = c + γdᵢ. Both centers have equal full-set neighbor counts. If dₙ(stay) < ε < 1, go therefore splits the states and stay merges them, regardless of center order or ball convention.

* Split under go: y = γy and x = 1 + γy give (1,0). The scores at X are 1 and c + γ. If c > 1 − γ, staying wins.
* Merged under stay: mean reward c/2 and self-transition mass 1 give z = c/2 + γz. Both states lift to z. The scores are 1 + γz and c + γz. If c < 1, going wins.

Thus merging erases the continuation advantage of staying. Y's actions are identical; reversing the action order changes only the preferred label there, not the alternation at X. Holding either partition fixed prevents this cycle: merged always selects go at X; split under stay gives x = c/(1−γ) > 1, y = 0, so stay remains greedy.

## First example: only n = 1

Take γ = ε = 3/4 and c = 1/2. The distances are 1 and 1/2. The split scores are 1 and 5/4; the merged value is 1 and scores are 7/4 and 5/4. But for n ≥ 2 the stay distance is at least 7/8, so both policies split and the cycle disappears.

## A family for every n ≥ 1

Set u = 2⁻ⁿ, γ = 1/2, c = 1/2 + u/4 and ε = 1 − u/2. Since 0 < u ≤ 1/2, we have 1 − γ < c < 1 and 0 < ε < 1. Summing the recurrence gives dₙ(stay) = 2c(1 − u) = ε − u²/2. Both switches follow strictly. This is not a claim about taking an infinite number of metric steps.

## Lean scope

`FRL150.cycle_all_n` proves the family’s existence statement with Boolean states and actions, false first in both lists. `MDP` enforces reward and probability bounds. `W1` takes the infimum over coupling costs; `W1_dirac` computes it here. `metric` restarts at zero. `blocks` selects the first maximum of full-set counts among remaining states, removing at least the center each time, so two rounds suffice. `Solves` averages rewards and block transition masses. `Step` requires existence and the prescribed lifted greedy update for **every** solution. The theorem proves every round, period two and distinct first policies. It does not separately certify the introductory parameters, alternate orders, or a general uniqueness theorem.
