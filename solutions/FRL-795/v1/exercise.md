# Two replay buffers with the same counts

Take a four-entry buffer containing two positive and two negative rewards. Suppose the current task sign is the newest reward and the target is that sign times $d>0$. Compare the sequences $(-,-,+,+)$ and $(+,+,-,-)$. What is the minimum average squared error of one prediction shared by the two cases?

## Answer key

A position-free attention head with the query fixed returns a common prediction $a$ on both buffers. Under equal weights, the average error is $((a-d)^2+(a+d)^2)/2=a^2+d^2$, minimized at $a=0$. Reading the last coordinate permits the ordered predictor to obtain zero error on the pair. The calculation compares a single predictor at both contexts. The pathwise result also accounts for predictor movement across visits.

The checked theorem below gives the strict pathwise comparison under positive limiting flip density, the stated task-length inequality, and sublinear prediction movement.

```lean
example : Contextual.sgd_vs_attention_stmt := Contextual.sgd_vs_attention
```

[Original question](../../../questions/FRL-795/v1/question.json)
