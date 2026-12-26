# Exercise · From clipped categorical targets to a cycle

Let $0<\gamma<1$, let $M\ge2$ be an integer, and use the categorical grid $\{0,1,\ldots,M\}$. Three decision states are arranged in a ring. In each state, action $B$ pays 1 and terminates. Action $A$ pays $M-\gamma$ and moves to the next state with probability $p$. Otherwise it pays zero and terminates. Take $p$ in $(1/M,1)$ satisfying
$$
2(pM-1)=\gamma p(1-p).
$$
A categorical backup clips the target to the grid interval and distributes its mass by linear interpolation between adjacent grid points. The greedy action maximizes the mean of its current grid law. [Manuscript, §§4–5](manuscript.md)

1. Prove that $p$ exists uniquely and that action $A$ is uniquely optimal in the original MDP.
2. If a successor law has mass $u$ at zero, find the mass at zero and the mean of the projected $A$ backup. Deduce that no pure greedy projected fixed point exists, with any deterministic choice at a tie.
3. Initialize $B$ at $\delta_1$, and each $A$ law with mass $1-p$ at zero and remaining mass on $M-1,M$. Put $d=pM-1$ and $x_i=(\mathbb E\eta(i,A)-1)/d$. Derive the synchronous recurrence for an arbitrary common step $0<\alpha_n\le1$. Prove that the three means cannot converge jointly from a strictly mixed start if $\sum_n\alpha_n=\infty$.

## Answer key

**1. The original optimum.** On $[1/M,1]$ the derivative of $2(pM-1)-\gamma p(1-p)$ is $2M-\gamma+2\gamma p>0$. The expression is negative at $1/M$ and positive at 1. The value of always choosing $A$ is constant over the ring and satisfies $v=p(M-\gamma+\gamma v)$. Hence
$$
v=1+\frac{pM-1}{1-p\gamma}>1 .
$$
Taking $B$ gives exactly 1. This vector solves the ordinary expected-return optimality equation with a strict action gap at all three states. Discounted uniqueness gives the claimed optimal policy.

**2. The projected backup.** On success, successor zero is sent to $M-\gamma$, which rounds to $M-1,M$ while preserving that mean. Every positive grid point is sent to at least $M$ and clips to $M$. Failure puts mass $1-p$ at zero. The mean is $p(M-\gamma u)$. If the successor chooses $B$, it is $1+d$. If the successor chooses $A$ at a fixed point, the latter has $u=1-p$, so the mean is $1-d$ by the defining equation. Thus each state's greedy action must oppose its successor's choice. Three such requirements are inconsistent around a ring. Each required comparison is strict.

**3. Nonconvergence.** The initialized form is invariant. Write $s_i=1$ for selection of $A$ and $s_i=-1$ for selection of $B$. With indices modulo three,
$$
x_{i,n+1}=(1-\alpha_n)x_{i,n}-\alpha_n s_{i+1,n}.
$$
Two coordinates in a mixed sign pattern face successors of the opposite sign. They move strictly into opposite half-lines, so the signs stay mixed. Moreover $s_i x_i=\lvert x_i\rvert$ and exactly one adjacent sign pair agrees. Taking scalar products with the old signs gives
$$
\sum_i\lvert x_{i,n+1}\rvert
\ge (1-\alpha_n)\sum_i\lvert x_{i,n}\rvert+\alpha_n .
$$
The norm stays at least $\min(1,\sum_i\lvert x_{i,0}\rvert)>0$. If the vector converged, some coordinate would have a nonzero limit. Its predecessor would eventually receive a constant forcing of the opposite sign. The product of the remaining $(1-\alpha_n)$ factors tends to zero, so that predecessor's limit would be the opposite unit sign. Repeating around three states reverses the sign of the initial nonzero limit, a contradiction.

The fixed-priority version of this deterministic nonconvergence proof is checked by `HardControl.clipped_control`. It uses no square-summability condition and therefore includes harmonic Robbins–Monro steps. The proof of the harmonic-step polygon and its persistence under random sampling is in the manuscript.
