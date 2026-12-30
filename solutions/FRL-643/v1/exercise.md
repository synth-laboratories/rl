# Can the controller equalize the branches?

Start at state one with previous sign positive. There is no noise. At each time the two next states are $2x+u$ for staying and $2x-u$ for reversing, where the command is expressed in the previous sign's coordinates. After commanding, the controller learns whether the sign reversed. Stop at the first reversal or after two commands. Minimize the largest **absolute final state** over possible paths.

1. Give a lower bound by expressing the root as a weighted sum of the three possible stopping states.
2. Find commands attaining this bound.
3. Now allow $n$ commands before the time limit, with the same one-reversal budget. How does the optimum depend on $n$?

## Answer key

**1.** The first reversal gets weight $1/4$. The other two leaves each get weight $1/16$. This follows by adding the two successors at a parent and dividing by four. The total weight is $3/8$. Thus at least one absolute final state is at least $8/3$.

**2.** Choose $u=-2/3$ at the root. On reversal the state is $8/3$. On staying the state is $4/3$. Use zero on that branch and both possible successors are $8/3$.

**3.** The total weight with $n$ commands is
$$
 D_n=\sum_{j=1}^n 4^{-j}+4^{-n}
     =\frac{1+2\cdot 4^{-n}}3 .
$$
The optimum is $1/D_n$. To see attainability, give each leaf value $1/D_n$ and reconstruct each parent by taking one quarter of the sum of its children. Its command is half the difference between the stay and reverse children. The root has value one. As $n$ grows the optimum approaches three. This is a finite stopping problem with disclosed past signs. The stochastic regret calculation in the manuscript requires additional arguments.
