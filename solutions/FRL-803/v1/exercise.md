# Predicting connectivity from hidden matching bits

Two roots appear in each column. An independent fair bit chooses whether the edges to the next column preserve or swap the two rows. Start in row zero. Which row at the final column is connected to the start, and what can a neighborhood procedure infer if its transcript leaves at least one matching bit unread?

## Answer key

The final row is the parity of the swaps. Changing any unread bit preserves the observed transcript and reverses the connected target. Pairing bit strings by flipping the first unread bit therefore gives exactly half correct answers under the uniform law. Reading the full edge list allows a different computation. Compute the parity in each block and combine those parities to get the final answer.

The checked theorem makes this comparison for a growing block count. Its query condition bounds the number of observed matchings even when query choices depend on the transcript.

```lean
example : Allocation.growing_trace_stmt := Allocation.growing_trace
```

[Original question](../../../questions/FRL-803/v1/question.json)
