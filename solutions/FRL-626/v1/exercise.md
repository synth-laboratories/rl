# Can two successive gradients share a step?

In a one-state game the cost is
$$
 \frac{1+k^2-\ell_1^2-2\ell_2^2}{1-k^2},\qquad |k|<1.
$$
The controller minimizes over $k$. The disturbance maximizes over $\ell$. Start with $k=0.99$ and both disturbance gains equal to $10$.

1. Hold $k$ fixed for one gradient ascent step of any nonnegative size. How small can the new penalty $\ell_1^2+2\ell_2^2$ be?
2. Determine the direction of the next controller gradient descent step at this new penalty.
3. Instead move the controller first by $\Delta>0$ while retaining stability. What relation between $\Delta$ and the two margins makes the shared step erase the second disturbance gain exactly?

## Answer key

Write $D=1-k^2$ and let $\eta$ be the step. The disturbance update multiplies the gains by $1-\alpha$ and $1-2\alpha$ with $\alpha=2\eta/D$. The penalty becomes
$$
 100(1-\alpha)^2+200(1-2\alpha)^2
 =900(\alpha-5/9)^2+200/9.
$$
For any penalty $Z$ the controller increment is $2\eta k(Z-2)/D^2$. The minimum just found exceeds $2$. Every positive shared step that updates the disturbance first therefore moves the controller toward the boundary on that round.

With the controller first, set $Z=300$ and $D'=1-(k+\Delta)^2$. The two requirements are
$$
 \eta=\frac{\Delta D^2}{2k(Z-2)},\qquad
 \frac{2\eta}{D'}=\frac12 .
$$
Hence $D'=2\Delta D^2/[k(Z-2)]$. As $\Delta$ goes from zero to $1-k$, the left side decreases to zero while the right side increases from zero. There is a unique solution in the open interval. It makes the second gain zero, with a very small positive margin. The first gain is still $5$, so a second contraction is needed.
