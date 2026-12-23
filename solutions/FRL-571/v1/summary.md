# Does coverage of short histories make passive evaluation stable?

**No.** Two hidden reward models can look almost identical in a log while making sharply different predictions for a target policy. This can happen even if the logger gives every action at least a one-in-four chance and covers every triple of steps within a factor of 27 in each hidden context.

In the example, six early rewards give noisy information about a hidden bit. The logger moves quickly toward a final test when the six rewards split evenly. Precisely then the test is uninformative. The target moves quickly regardless of the split. Its expected total reward differs by at least $1/12$ between the two models.

For a learner who knows the pair of possible models, the minimum number of independent logged episodes needed to estimate the target value within $1/36$ with probability at least $3/4$ is exactly 5 at horizon 8, 26 at horizon 16 and 104 at horizon 24. The cost grows exponentially with the horizon. All transitions are known and deterministic.

The construction answers the stated comparison for passive data. Other data collection rules can intervene partway through an episode and change which histories appear in the log.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
