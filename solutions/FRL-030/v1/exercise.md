# Which price belongs to the baseline branch?

Use the example with discount and both switching parameters equal to one half. The entrance is $d$, followed by a junction $x$. From $x$, action one pays 312 and returns to the entrance. Action zero goes to $y$ with no payment. At $y$ the two continuation values are 576 after mode one and 672 after mode zero.

1. What is the probability of entering mode one after mode zero? When is that draw made?
2. Why would a state where the best one-step score is below the switching value be insufficient by itself to disprove improvement?
3. Compute the price of action zero at $x$ for each evaluation rule. Recover the switching value at $x$ after mode one.
4. Entry costs 159. Evaluate the greedy policy at $d$, allowing it to repeat forever.
5. **Change the switch.** Suppose $\lambda=0$. Does the same failure remain possible? Give a proof that applies to arbitrary finite state and action spaces.

## Answer key

1. The probability is $1/4$. The draw precedes the action and the sampled mode becomes the next preceding mode.
2. That test concerns a sufficient condition involving $u$. The conclusion concerns the fully deployed $v_g$ relative to $v_\mu$. It is possible to miss the first test and still beat the baseline.
3. Switching assigns $672/2=336$ and ordinary selection assigns $576/2=288$. Switching averages 336 with 312, giving 324. Greedy selection takes 312.
4. The first two rewards contribute $-159+312/2=-3$. Each repetition costs one quarter as much in present value. The total is $-4$, below zero.
5. The two equations coincide, so $w=u$. Now $u$ is the value of an ordinary stationary mixture. Since the best action beats its average, $T_gu\ge u$. Iterating the monotone contraction gives $v_g\ge u\ge v_\mu$. Here the loss of the original proof mechanism comes with a positive theorem.
