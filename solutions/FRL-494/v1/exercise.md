# Can another policy draw hurt without changing the weights?

A game has $m$ rooms. An episode starts uniformly in one of them. Each of $H$ safe actions earns $1/H$ and leaves the player in place. A mistake pays zero and ends all future reward. The expert always acts safely. Each of $m$ alternatives fails exactly in its own room. All policies agree at the dead state. The surviving pool is uniform on the expert and $j$ alternatives.

## Questions

1. In a room with a surviving alternative, find the probability of collecting the reward at step $t$ when a new policy is sampled at every step. Find the expected number of rewards in that room.
2. Take $m=4$, $H=2$ and $j=2$. What is the total expected loss compared with the expert if the policy is drawn once? What if it is drawn twice?
3. In the same example, make one interactive rollout with fresh draws and query the expert at a uniformly chosen time. What is the probability of eliminating a policy? Why does the exponent in this calculation differ from the one in question 1?
4. Begin with $4n$ alternatives and $8n$ steps. After $n$ demonstrations and $n$ labeled rollouts, how many alternatives must survive? Deduce a lower bound on the expected loss for every pre-update pool.
5. In a different game, a fresh episode marks each alternative independently with probability $q$. Any marked policy causes immediate failure on a live step. Two deployment sequences use indices $(2,2,1,2)$ and $(1,2,3,4)$. Find their failure probabilities. Why can one upper bound ignore the order of indices?

## Worked answers

**1.** Write $u=j/(j+1)$. The player must make $t$ safe draws, including the one at time $t$. The probability is $u^t$. Summing over steps gives $j(1-u^H)$ rewards in expectation.

**2.** A uniformly drawn alternative fails in one room out of four, and a single draw picks an alternative with probability $2/3$. The loss is $1/6$. With fresh draws half the rooms are exposed, and in an exposed room the two rewards arrive with probabilities $2/3$ and $4/9$. The loss is
$$
 \frac12\left(1-\frac{2/3+4/9}{2}\right)=\frac29.
$$

**3.** The chance of starting in an exposed room is $1/2$. A query at step one always eliminates that room's alternative given exposure. A query at step two does so if the first action was safe. The probability is $(1/2)(1+2/3)/2=5/12$. An expert label needs the state before the queried action. Earning the reward requires that action to be safe as well.

**4.** An expert trajectory visits one room. A single queried state can eliminate at most one alternative. Even if each elimination is new, $j\ge2n$. The same lower bound holds at all earlier rounds. At least half the rooms remain exposed and in each the expected number of rewards is at most $j\le4n$. The unconditional loss is at least $1/4$.

**5.** In the first sequence, leaving both distinct indices unmarked has probability $(1-q)^2$. Its failure probability is $1-(1-q)^2$. The second fails with probability $1-(1-q)^4$. Repetitions test the same marks. In general, if every distinct policy used is certain to copy the expert at all states of a sampled expert trajectory, its order of use cannot cause a deviation on that trajectory. A union bound over sets therefore suffices even if order matters on other trajectories.
