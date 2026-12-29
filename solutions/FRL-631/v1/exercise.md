# The report that never arrives

A hidden label $J$ has law $p$ on a finite set. The first observation $B$ is a fair bit independent of $J$. The player chooses a bit $c$. The second observation is the label $J$ if $c\ne B$ and a special blank if $c=B$. In a later round, after a match, the label is shown. Nothing else is learned.

1. For a fixed $c$, compute the $\ell_1$ distance between the two-observation laws under priors $p$ and $q$. Construct a left inverse that reads $p$ from this experiment.
2. Do the same for a rule which, conditional on either value of $B$, chooses the wrong bit with probability $\rho$. Include the chosen bit in the observed path.
3. Can good conditioning for both fixed actions control the distance of the entire path through the later round, uniformly over policies?

## Answer key

For a fixed choice, the mismatching branch contributes
$$
 \sum_j |p_j/2-q_j/2|=\tfrac12\|p-q\|_1 .
$$
The matching branch has identical mass and the same blank. Select the reporting rows and multiply them by two. This gives a left inverse of induced $\ell_1$ norm two.

For the randomized rule the corresponding distance is $\rho\|p-q\|_1$. When $\rho>0$, sum the rows reporting each label and divide by $\rho$. At $\rho=0$ all two-observation laws coincide. There is no left inverse if two distinct priors are possible.

Every complete path eventually reports the label. The complete path distance is exactly $\|p-q\|_1$. For the matching rule $c=B$ the short distance is zero, so no finite factor can compare the two. This calculation addresses quantifiers. The computational obstruction in §§8–11 of the [paper](manuscript.md) needs a separate reduction.
