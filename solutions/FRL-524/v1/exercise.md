# Many demonstrations and one missing comparison

In the two-state example take $H=16$ and $n=55$. The value of going at the first step is at least nine in either world. A demonstrator with value $q$ goes with probability $e^q/(1+e^q)$. The first go feature is a unit coordinate vector. The reference feature is zero.

## Questions

1. Give a lower bound on the probability that all 55 trajectories start with go.
2. On that event, what is the ridge norm of the go feature under the observed design with unit regularization?
3. Suppose the two first rewards are zero and one. Can a randomized estimator have conditional probability over one half of being strictly within $1/2$ in both worlds?
4. What changes if the demonstrator discounts the future completely?

## Answer key

1. Each initial reference probability is at most $e^{-9}$. The union bound gives at least $1-55e^{-9}$.
2. The design has eigenvalue 55 in that direction. After adding the identity and taking the inverse square root, the norm is $1/\sqrt{56}$.
3. No. The common conditional law of the entire observed batch gives a common output distribution. The two open intervals of success are disjoint. Their probabilities sum to at most one.
4. The go value then equals the immediate reward. Longer suffixes no longer make the initial reference action vanishingly rare.
