# Which errors can cancel?

1. For the interval $[0,4)$, give the difference in arrival probability between actions one and zero at the four offsets $0,1,2,3$.
2. Let $L=2$ and $B=4$. The root bit is one and the right child's bit is zero. Which deadline does the path select? If the learner uses probability one half at all starts, what is its signed bias there?
3. Why can we pair experts with opposite bits at one node if their final deadlines may differ?
4. Does a lower bound on the expected absolute occupancy error alone imply a lower bound of the same size on the absolute bias?
5. Why can't the learner simply return the empirical state frequencies?

## Answer key

1. The difference is $1/2,1/2,-1/2,-1/2$. The two endpoints are 0 and 4. The fixed countdown is 2.
2. Go right, then left, selecting $j=2$ and time 4. The active contrasts are $-1$ and $+1$. Each contributes $1/2$ inside the sum before division by $2B$. The signed bias is $1/8$.
3. Membership at a node depends only on its ancestors. Each completed expert has its own deadline that makes all active errors nonnegative, and the pairing compares a single node's contribution at those two deadlines.
4. No. Two equally probable errors of $+1/4$ and $-1/4$ have mean absolute error $1/4$ and zero bias. The argument uses absolute values only after averaging the action probabilities.
5. The output must be executable. For example, an empirical sample can put all its initial mass on one state. No policy can change the known initial law to that distribution.
