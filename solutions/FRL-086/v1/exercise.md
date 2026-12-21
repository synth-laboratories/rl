# Testing what a predictor keeps

Work with the population equation in the [paper](manuscript.md). Use average scores throughout.

1. **A poor prediction that persists.** A two-state chain stays in its current state with probability $p$ and otherwise switches. The two actions have $p=1/4$ and $p=3/8$. There is room for one feature. Find the profiles of the normalized constant and contrast vectors. Which space maximizes the score? Is the other one stable? If $s$ is the squared overlap with the constant direction, at what interior value of $s$ does the score stop falling and start rising?

2. **When curvature is silent.** Change both stay probabilities to $1/2$. Compute the score of a unit vector obtained by rotating the contrast feature by angle $\alpha$ toward the constant feature. Is the contrast space stable? Explain why a second-derivative test alone is insufficient.

3. **Splitting a repeated profile.** Take two identical actions on three states, each with transition matrix $(\mathbf 1\mathbf 1^\top-I)/2$. A one-dimensional feature space lies in the plane perpendicular to the constant vector. Does leaving another direction of the same profile unselected violate the margin condition? Does the selected line attract all sufficiently close initial lines?

4. **Predicting a change in the world.** In Section 8 of the paper, keep the starting angle uniform on $[0,\pi)$. Increase $a$ while holding $0<a<b$ and $b$ fixed. What happens to the probability of selecting the worse pair and to the penalty for doing so?

## Answer key

1. Each action has eigenvalues $1$ and $2p-1$. The constant profile is $y=(1,1)$ and the contrast profile is $x=(-1/2,-1/4)$. The scores are $1$ and $5/32$. The latter space is stable since $b(x,y)=17/16>0$. Moving away from contrast gives the average score $\frac12\left(\frac5{16}-2\frac{17}{16}s+\frac{61}{16}s^2\right)$. The threshold is $17/61$. Below it the flow moves toward contrast. Above it the flow moves toward the constant. The threshold itself is stationary.

2. The contrast profile is now zero. Each compressed action is $\sin^2\alpha$, hence the score is $\sin^4\alpha$. At zero the second derivative vanishes. The two profiles differ and the margin is zero. Every sufficiently small nonzero tilt grows under the flow.

3. The two-dimensional plane has the repeated profile $(-1/2,-1/2)$. The constant has profile $(1,1)$. Each selected line is stable because its margin against the constant is positive. A rotation inside the plane has no effect on the predictions. Every line in the plane is stationary, so no particular line attracts every nearby one.

4. The probability $2\arctan(a/b)/\pi$ increases. The average-score penalty $(b^2-a^2)/2$ decreases. This separates two experimentally different measurements, how often a learner ends in the worse space and how much prediction quality it loses when it does.
