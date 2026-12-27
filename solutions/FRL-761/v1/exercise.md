# Three goals and one score

Consider three actions with objective vectors \((b,1,1)\), \((1,b,1)\) and \((1,1,b)\), where \(0\le b<1\). A policy chooses a distribution over the actions. Utility is the smallest coordinate of its expected vector.

1. Find the best randomized policy and prove optimality.
2. A designer chooses an arbitrary real payment for each action. A learner may return any maximizer of expected payment. How much utility can the designer guarantee?
3. Suppose the designer wants to accept exactly the uniform policy using several lower bounds on expected payments. How many bounds are necessary?

## Answer key

**1.** Every mixture has coordinate sum \(2+b\). Its minimum is therefore at most \((2+b)/3\). The uniform policy equalizes all three coordinates at that value. Since \(b<1\), equalization determines the mixture uniquely.

**2.** At least one action is individually optimal for any scalar score. Its utility is \(b\), and no policy has lower utility. The loss is \(2(1-b)/3\). Paying all actions equally permits the desirable mixture, but also permits every pure action.

**3.** Three. The target is interior to a two-dimensional simplex. Two inequalities active there either have a common nonzero kernel direction or admit a direction increasing both. An inactive inequality is slack locally. Conversely impose a lower bound of \(1/3\) on each action's probability by paying its indicator.

[Proof and generalizations](manuscript.md)
