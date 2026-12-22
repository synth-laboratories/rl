# How much practice does a command need?

A training episode starts at the root with a two-move goal G, or in room X with a one-move goal B. The starts have relative weights $1,r$. The root can go to X or directly to an absorbing green room Y. A root episode always lasts two moves. At X the first switch always goes to Y and the second stays in X except for slips to Y at rate $e$. The labels of X and Y are B and G respectively. Y stays green. The training rule counts every segment according to its length, start, achieved label and first action.

## Questions

1. Initially every action is equally likely, $r=1$ and $e=0.01$. How many length-one segments start in X per episode in expectation? What fraction of **all** segments start in X and have length one?
2. After one update, when asked to reach G from X, how likely is the agent to use the reliable switch? How often will it choose that switch when asked to stay in B?
3. For a hypothetical policy, suppose $q=0.01$ is the root probability of moving to X, $p=0.5$ is the probability of using the reliable switch when asked for G at X and $b=0$ is the corresponding probability for B at X. What would the next fitted value of $p$ be?
4. In the original two-start game, what is the limiting score from reset? What is the limiting success probability if an evaluator starts each episode in X and explicitly asks for G?
5. Add this evaluation command to training with relative weight $s$ alongside weights 1 and 1. What happens at a 1% share of total starts? What share gives a 90% limiting probability on the reliable switch?
6. Keep only the original starts. When $e$ is small, what happens to the first crossing time for a fixed threshold if the slip rate doubles and the odds $r$ are halved?

## Answer key

1. The B start contributes an expected half segment. Choosing the X branch at the root contributes another quarter. The expected count is $3/4$. The mean total segment count is $(3+1)/2=2$. The fraction under the population segment law is $3/8$.
2. Among these X segments half reach G with the reliable switch and another $0.005$ reach G through a slip. Thus $p_1=100/101$. Staying in B requires the second switch, so $b_1=0$.
3. Using the [count table](manuscript.md), the reliable count is $0.005$ and the slip count is $0.01(0.005+1)=0.01005$, on the same scale. Hence $p'=100/301$. Even a rare slip can supply most examples of success.
4. The limiting score is $(1+0.99)/2=0.995$, the optimal average on the original starts. At the evaluator’s start the agent uses the second switch in the limit and reaches G with probability $0.01$. The first switch would give one.
5. The share of starts is $s/(2+s)$. A 1% share gives $s=2/99$ and $p_\infty=1-1/(99s)=1/2$. To obtain 90%, take $s=10/99$ or a fraction $5/104$ of all starts. An arbitrary positive share need not help. At or below a share of $1/199$, the limiting action probability is still zero.
6. The leading term $\log(3/2)/(re)$ is unchanged. This is an asymptotic prediction for population updates. It need not predict exactly the same integer update for two finite noise levels.
