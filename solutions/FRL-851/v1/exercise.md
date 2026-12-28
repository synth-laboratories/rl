# Compare two policies using a rollout of either one

There are two decisions. At the start, policy \(i\) goes left with probability \(3/4\) and policy \(j\) with probability \(1/4\). The second state records the chosen direction. Both policies then take the same deterministic action.

1. Compute the masses of the three possible endpoints of the common prefix. The endpoint is a **pre-action** history, so it includes a label even when it ends at the start.
2. How can a rollout from \(j\) produce those endpoint probabilities? How does the rule change on a rollout from \(i\)?
3. Suppose the expert goes left with probability \(u\), and agrees with both candidates at the second decision. What is the expected clean comparison score favoring \(i\)?

## Answer key

At each second history the common mass is \(1/4\). No later pre-action history exists. The combined endpoint mass at that depth is \(1/2\). The start therefore receives the other \(1/2\).

On a rollout from \(j\), retain the second label on every left branch and on a third of the right branches. Otherwise keep only the start label. For \(i\), reverse left and right. Either rule gives masses \(1/4,1/4,1/2\) at the left history, right history and start.

The common second action cancels. Put
\[
 c=\frac{\sqrt3-1}{\sqrt3+1}.
\]
The contrast on a left label is \(c\), and on a right label it is \(-c\). A synthetic label from a uniform mixture of \(i,j\) has expected contrast zero. Subtracting its contrast leaves expected score \((2u-1)c\). In particular the learner gets a directional signal even for an expert with \(u=2/3\), outside the two-policy class.

The common prefix is chosen from the **executed trajectory** using candidate probabilities and fresh randomization. Choosing it after inspecting the independent expert labels could change this expectation.
