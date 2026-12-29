# Why can the two responses come from one policy?

Let $P_{ij}+P_{ji}=1$ for $A$ responses, and let $G(x)=\max_i(Px)_i-1/2$. Two candidate distributions $a,b$ define $x=(a+b)/2$.

1. Draw two responses independently from $x$. After receiving the comparison, give each sampled response $i$ tag $a$ with probability $a_i/(a_i+b_i)$ and tag $b$ otherwise, using independent fresh coins. What is the joint distribution given different tags and ordered as $a,b$?
2. A bit records a win by the first response. If the responses are reordered, when should the bit be complemented? Show that the resulting observation is valid even when the identities coincide.
3. Set $M_{ij}=1/2-P_{ij}$. Prove that the two-strategy gap
$$
 \max_j (a^\top M)_j-\min_i (M b)_i
$$
is at least $2G(x)$.

## Answer key

The joint probability of response $i$ and tag $a$ is $a_i/2$, and for tag $b$ it is $b_i/2$. A zero denominator has zero sampling probability. Conditional on the identities the fresh tags do not affect the observed bit. The two orders with different tags each have probability $1/4$. Conditional on either order and after putting the $a$ draw first, the ordered actions have law $a\otimes b$. Hence the conditional law after accepting either order is also $a\otimes b$.

Complement the bit precisely when the original first tag was $b$ and the second was $a$. On a reversed pair with ordered identities $i,j$, the new bit has mean $1-P_{ji}=P_{ij}$. The diagonal is fair by the same identity.

The loss matrix is skew-symmetric. Therefore $\max_j(a^\top M)_j=G(a)$ and $-\min_i(M b)_i=G(b)$. Each pure response's advantage against the mixture is the average of its two advantages, which is at most $(G(a)+G(b))/2$. The two-strategy gap is their sum. The simulation retains half the comparisons on average. The direct rule in the manuscript updates on every comparison.
