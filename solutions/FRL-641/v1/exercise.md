# When can a controller stop probing?

In the three-state family of Section 7 use $f(x)=cx$ with $0\le c\le1/16$. Fix the controller at the optimum for $\theta=0$. It takes $u=-Z/2$.

1. Compute the mean of the next response given $Z$ and its Fisher information at zero. Find the derivative of the optimal gain at zero.
2. Use (28a) to show that the minimax order is $\sqrt n$ when $c=0$. Give a value of $x$ that captures this order.
3. For fixed positive $c$, what changes? Show that the expression in the supremum has order $\log n$ at some fixed $x$ and is uniformly at most a constant times $\log n$.

## Answer key

**1.** The mean is $(1/2-c\theta)Z$. Since $Z$ has second moment two and the conditional noise has variance six, the information is $c^2/3$. The factor $(1+\theta)/(1+(1+\theta)^2)$ in the optimal gain is stationary at zero and has value $1/2$. Thus $k'(0)=1/4-c/2$. Even when the information vanishes, the optimal action changes to first order.

**2.** At $c=0$ the objective is $\log(1+n x^4)/x^2$. Set $z=\sqrt n\,x^2$. Then $\log(1+z^2)\le 2\log(1+z)\le 2z$, so the objective is at most $2\sqrt n$. For $n\ge16^4$, $x=n^{-1/4}$ is feasible and gives $\sqrt n\log 2$.

**3.** Now $c\le H(x)=x+c\le1/8$. The numerator is bounded above by $\log(1+n)$ and the denominator below by $c^2$. The single choice $x=1/16$ gives a matching order for fixed $c$. The upper constant deteriorates as $c$ approaches zero. Equation (3) describes that transition.
