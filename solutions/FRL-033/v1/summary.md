# Can an action predictor tell the states apart?

A robot sees a room, takes an action and sees the result. Which distinctions between rooms must it remember to infer that action? And will those distinctions also let it choose well when the reward changes?

Consider two rooms, left and right. The robot picks the action matching its room five times in eight. If it matches, it lands on the left with probability $7/10$. Otherwise it lands there with probability $1/6$. Starting from either room, a bystander sees a fair coin flip for the next room.

Yet the action matters. If the room is left, taking the left action gives a $7/10$ chance of landing on the left. From the right room that very same action gives only $1/6$. Rewarding arrival on the left can distinguish the two starting rooms.

**Prediction quality forces separation here.** A randomized encoder can give each room a distribution over labels. Identical distributions lose at least $7/192$ nats of information about the action. Even a loss of just $0.001$ nats relative to the optimum limits their overlap, measured by Hellinger affinity, to less than $0.166$ on a scale from zero to one.

## Which distinctions survive in general?

First flag every pair of states where some action produces different next-state distributions. Then ask whether an optimal predictor can assign the pair identical code distributions. A single such tie defeats the guarantee.

With state-independent behavior there is a short test. Try merging each flagged pair by itself. For every possible pair of resulting labels, compare the probabilities of the different actions on all state transitions that could produce those labels. If they always agree, that merger can be optimal. The guarantee holds exactly when every flagged pair fails this check. A quantitative condition extends the method to some state-dependent policies, including the two rooms.

For general policies we give a search over increasingly fine boxes of encoder probabilities. A strict separation at some finite resolution is necessary and sufficient. It may take a very large search to find a certificate, and some instances never produce one.

These are statements about the exact data law and a fixed prediction lag in a finite system. The code alphabet can name every state, and the same encoder samples independently at both ends. The reward starts at the next state. The bound predicts what a good representation must preserve, without estimating how much training will produce it.

[Full proof](manuscript.md) · [Lean source](lean/Solution.lean) · [Scope review](review/scope.md)
