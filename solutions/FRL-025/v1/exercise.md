# Which direction survives the second step?

Suppose $f,g,h$ are centered and mutually orthogonal with squared norms $t^2,1-t^2,1$. The centered transition operator is $N=f\otimes g+g\otimes h$, with $(u\otimes v)a=u\langle v,a\rangle$. The full operator adds the projection onto constants.

1. In which direction does $N$ send each of $f,g,h$? Which information survives two steps?
2. Why does reaching the stationary distribution at step three fail to fix the proposed comparison?
3. Which singular value and which **left** singular function contribute the nonconstant term to the concentration of $P^2$?
4. If the rare pair has mass $1/16$ in total and the maximum one-step squared row norm is two, what is the ratio?
5. **Change the assumption.** Suppose every state has mass at least $p>0$. Can the ratio still diverge with $p$ fixed?

## Answer key

1. The images are $0,(1-t^2)f,g$. Only the direction $h$ in the input contributes to the centered two-step output. That output lies along $f$.
2. The proposed inequality compares times one and two. At time two the remaining left singular function can have large values even though that direction disappears at time three.
3. The singular value is $t(1-t^2)$ and the left function is $f/t$. The right function is $h$. Using its maximum in the concentration expression would erase the effect.
4. Here $t=1/4$. The numerator is $1+(1-1/16)/(1/4)=19/4$, so the ratio is $19/8$.
5. No. Jensen’s inequality and invariance make every power a contraction in weighted $L^2$. Its singular values are at most one. The squared values of a full orthonormal basis at $x$ sum to $1/\nu_x$. Thus the concentration is at most $1/p$. Each transition row has mean density one, so its squared norm is at least one. This elementary bound need not be sharp.
