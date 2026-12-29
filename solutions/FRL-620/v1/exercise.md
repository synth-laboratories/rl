# Why an unused pole can help

Consider the continuous-time controller transfer
$$
 \mathcal K(z)=\frac{a b}{z+1}+\frac{6}{z+2}+\frac{c d}{z+3}.
$$
It has a diagonal state-space realization with poles $-1,-2,-3$, input gains $(b,2,c)$ and output gains $(a,3,d)$. Assume it is part of an internally stable feedback loop at $a=b=c=d=0$.

1. With $a=c=0$, what changes in the transfer when $b=d=t$? Why does the loop remain internally stable for all sufficiently small $t$?
2. At $a=c=0$, compare the first variations from changing $a,c$ at $t=0$ and at $t\ne0$. Also vary the core numerator and its pole independently. Show that the four resulting rational functions are linearly independent for $t\ne0$.
3. Let $F(a,b)=(ab)^2$. Can $\|\nabla F\|\ge k\sqrt F$ hold on a neighborhood of $(0,0)$ for some $k>0$? What happens near $(0,t)$ with $t\ne0$?
4. Suppose an accepted gradient step from a point with cost gap $v>0$ has length $\ell=\eta\|\nabla J\|$, gives $v-v'\ge\eta\|\nabla J\|^2/2$, and $\|\nabla J\|\ge k\sqrt v$. Bound the total length of consecutive accepted steps while this inequality holds.

## Answer key

1. The transfer stays $6/(z+2)$. The first state can receive the input without affecting the output. The last state can affect the output without receiving the input. Stability persists by openness, or by grouping the plant with the second state and using block triangularity.
2. At $t=0$ both variations vanish. At nonzero $t$ they are $t/(z+1)$ and $t/(z+3)$. Changing the numerator and pole gives $1/(z+2)$ and $6/(z+2)^2$, taking the pole location as the variable. In a vanishing linear combination, the residues at $-1,-3$ vanish first. Then the double and single pole coefficients at $-2$ vanish.
3. Away from the axes the ratio is $2\sqrt{a^2+b^2}$. Along $a=b\to0$ it tends to zero. If $|b-t|<|t|/2$, it is at least $|t|$, and the inequality also holds on the axes.
4. The decrease in $\sqrt v$ is at least $(v-v')/(2\sqrt v)\ge k\ell/4$. Telescoping bounds the total length by $4\sqrt{v_0}/k$. This controls even a proposed first exit that passes the acceptance test, since the gradient bound is used only at the starting point of that step.
