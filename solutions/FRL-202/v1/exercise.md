# When can a second group change the answer?

Four arms have expected logged counts $(1,4,16,64)$. There are $n=85$ independent draws. Exactly one arm is strictly inferior. The means of the other three coincide at the optimum. The learner knows the logging probabilities.

Each count is a different power of two, so the [rate formula](manuscript.md) makes each arm a singleton group. A group of size $M_g$ and scale $z_g$ has demand

$$
 b_g(t)=M_g\min\{1,t\max(1,\sqrt{z_g})\}.
$$

At $0<t\le1$ the individual test requires each $b_g(t)\le K$. The aggregate test requires that the demands of all groups with $M_gz_gt^2\ge1$ sum to at most $K$. Here $K$ is the number of inferior arms. The rate scale $s$ is the supremum over scales passing both tests.

## Questions

1. Which positive scales pass the individual test?
2. When does each group enter the aggregate test? What does it contribute at the moment it enters?
3. Find $s$. Does $s$ itself pass both tests?
4. Suppose exactly two arms are inferior instead. With the same logger, what is the new value of $s$?
5. Return to a single inferior arm. Multiply all four counts and the sample budget by four, keeping the logging probabilities fixed. How does $s$ change?

## Worked answers

**1.** Each demand is at most one. Every $t$ in $(0,1]$ passes the individual test. No single arm is guaranteed to be optimal.

**2.** A singleton enters at $t=1/\sqrt{z_g}$. In decreasing order of counts, the four thresholds are $1/8,1/4,1/2,1$. Each group contributes exactly one at entry and thereafter.

**3.** Before $1/8$ the aggregate demand is zero. It is one from $1/8$ up to but excluding $1/4$. At $1/4$ it jumps to two. Therefore $s=1/4$, and the supremum fails the aggregate test. Replacing the supremum by a maximum would leave this simple example undefined.

**4.** Two active groups are now affordable. At $1/2$ the third group activates and the sum exceeds two. Thus $s=1/2$. Having fewer optimal arms makes the worst case harder on this scale.

**5.** All the thresholds halve. The second group enters at $1/8$, so $s=1/8$. The scale predicts an order of loss up to the logarithms and constants in the theorem. It does not say that the exact minimax loss halves at this finite budget.
