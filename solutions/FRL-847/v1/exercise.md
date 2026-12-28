# Two actions, three experiments

At state \(x\) an agent chooses \(a\) or \(b\). Each action can lead to either \(y\) or \(z\), where the only action is to stay. Fix \(0<\gamma<1\). A deterministic experiment specifies the successors of \(a,b\) in that order.

1. Are all additions preserving optimal policies under every kernel, base reward and starting distribution potential differences?
2. With zero loop rewards, what do the two experiments \((y,y)\) and \((z,z)\) tell us if both actions are tied in each experiment?
3. Can a third experiment certify universal indifference? Could some other pair of stochastic experiments suffice?
4. Add a reward of one on both edges leading from \(x\) to \(y\), zero elsewhere. Can an agent distinguish the actions in the two diagonal experiments? In the third?

## Answer key

1. Yes. Delete either action at \(x\). The two loops and any one edge from the remaining action have rank three. These are the only branching rows.
2. The two rewards leading to \(y\) must agree, as must the two leading to \(z\). The two common numbers can still differ.
3. Yes. Add \((y,z)\). It equates the two numbers. With arbitrary loop rewards, include the discounted continuation at each terminal in each number and use the same argument. Two experiments cannot suffice. There are six edge rewards and three potential dimensions, and each experiment imposes only one independent equality.
4. No in the two diagonal experiments. Yes in \((y,z)\), where \(a\) pays one and \(b\) pays zero. Repeating the diagonal experiments more accurately cannot reveal this difference.
