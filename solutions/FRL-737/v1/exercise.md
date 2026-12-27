# Choosing once or improving at each decision

There is one decision and \(m\) actions. Action \(i\) gives feature vector \(e_i\), the \(i\)th standard basis vector. A task is any probability vector \(w\), and action \(i\) pays \(w_i\). Policies in the library can randomize.

1. How many stored policies does GPI need for exact transfer?
2. How many are required if the agent must choose a whole stored policy and have error strictly below \(1/2\) on every task?
3. Does mixing the stored policies after seeing a task change the second answer?

## Answer key

**1.** One. For any continuation policy the action value is \(w_i\). The greedy step picks a maximum.

**2.** Exactly \(m\). At task \(e_i\), some policy must place more than half its mass on action \(i\). No policy can meet this requirement for two different indices. Storing the \(m\) pure policies suffices.

**3.** No. The value of a mixture is an average of individual values. It cannot exceed the best library value for that task. The [paper](manuscript.md) shows how adding later decisions changes the first answer.
