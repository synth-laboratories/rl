# Does one label per item always pick the better binary classifier more often?

**Yes.** Spend $mn$ labels on $mn$ fresh items or on $n$ items in groups of the same odd size $m\ge3$. If the models agree, paying for a second opinion on the same item cannot separate them. If they disagree, a majority helps identify the right answer. Under Dorner and Hardt's assumptions the chance to see more disagreements wins at every matched budget, even when ties count as failures.

For a concrete example, suppose the better classifier is always correct, the other is right half the time and each label is right with probability $3/4$. The better classifier wins with probability $153/256$ on three fresh items versus $27/64$ on one item with three labels.

The proof covers every fixed odd number of labels per item above one. It extends the earlier [GameSetMatch case](https://prove2.me/theorems/0b402f05-dcbe-4ef1-a706-0202e34c3ccd) to unequal ordered label accuracies and a single grouped item. The paper's assumptions imply disagreement on at most $75\%$ of items. In the broader vote model the sharp cutoff is $80\%$. The comparison holds at the cutoff. For any disagreement rate strictly between 80% and 100%, a three-label vote on one item can win at some accuracies. At 100% the paper gives an example where the designs tie.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
