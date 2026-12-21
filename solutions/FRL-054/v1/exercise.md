# Can a planner get around a cycle?

Use a three-vertex cycle $A\to B\to C\to A$. The direct-route bonus is $c=1/64$. A coin pays 0 or 1 equally often. The safe state pays $1/4$.

1. Does the flexible route beat the direct route in expected reward? By how much?
2. If the planner always scores the safe state above every coin by more than $c$, can it win every comparison? What is its average reward over comparisons and checks?
3. Can ties allow a comparison to go to the flexible route while both of its coin scores are equal, without losing the corresponding check?
4. Put the safe score at zero and the scores of A, B and C at $3/4$, $1/2$ and $1/4$. What is the actual expected reward over the six equally likely situations?
5. Would the same argument work if the planner had to execute both of its first two planned actions before looking again?
6. Does the Lean check alone establish the complexity classification?

## Answer key

1. Yes. The flexible route earns $5/8$ on average. The direct route earns $33/64$. The difference is $7/64$.
2. Yes. The flexible route wins every comparison, but the safe route wins every check. The average is $(5/8+1/4)/2=7/16$.
3. No. The bonus makes the direct score strictly larger than either coin score. Only a strictly higher safe score could compensate. That would force the planner to take the safe route on the check.
4. Two comparisons earn $5/8$, one earns $33/64$, and all three checks earn $1/2$. Dividing the sum by six gives $209/384$. A third win without a lost check would require a strict cycle.
5. No. Before the toss is visible, a fixed choice between the coin and the quarter point earns at most $1/2$ on average. The advantage of flexibility disappears.
6. No. Lean checks the equivalence for the stated finite game. The written proof connects its equations to the planning model, bounds the input size and invokes the established hardness of Feedback Arc Set.
