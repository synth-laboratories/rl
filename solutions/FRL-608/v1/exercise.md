# Exercise · Paying to observe a star

Consider an undirected feedback star with one hub, \(s\ge2\) leaves and a loop at each vertex. The hub reveals every loss. Each leaf reveals its own loss and the hub's. Write \(f(x)=(1+x)\log(1+x)-x\log x\), with \(f(0)=0\). [Manuscript §§2 and 5](manuscript.md#2-the-program) · [Kocák and Carpentier, §5.2](https://proceedings.mlr.press/v202/kocak23a/kocak23a.pdf#page=8)

1. Put the leaves in one class and the hub in its own class. Show that the leaf program in (2) has optimizer \(d_i=\min(1,L/s)\). Determine its order as a function of \(s,L\) when \(L\ge1\).
2. Suppose the policy has played the hub \(a\) times and leaf \(i\) another \(b_i\) times. Count the readings of leaf \(i\) and say which entry of its observation stream is read next if the hub is played. Why do two histories remain identical if their selected streams differ only beyond the reads made?
3. Give the hub constant loss one and each leaf fresh independent losses of mean \(1/2\), except that leaf \(i\) has mean \(1/2-\delta\) under one alternative. Express the expected loss difference to the fixed comparator \(i\) using its play count. Explain why this comparison yields a lower bound for some deterministic oblivious loss sequence.

## Answer key

**1. Use symmetry and concavity.** The leaf constraints are \(0\le d_i\le1\) and \(\sum_i d_i\le L\). Averaging the coordinates preserves feasibility and increases the objective unless they were equal. Since \(f\) is increasing, the optimizer is \(d_i=\min(1,L/s)\). Its value is \(s f(d_i)\). For \(L\le s\), use
\[
s f(L/s)=L\log(1+s/L)+s\log(1+L/s).
\]
The second term is at most \(L\), and the first is at least \(L\log 2\). For \(L\ge s\) the value is \(s f(1)\), and \(L\log(1+s/L)\) is between \(s/2\) and \(s\). Thus the program has order \(L\log(1+s/L)\). In the long-horizon regime it is of order \(s\), and balancing with \(T/L^2\) gives the scale \(\sqrt{T/s}\). [Manuscript Eq. (17)](manuscript.md#a-collection-of-stars-of-cliques)

**2. Count hub and leaf plays separately.** There are \(a+b_i\) prior readings of \(i\). With zero-based indexing the next hub play reads entry \(a+b_i\) of stream \(i\). The rule is a function of the history, so equal histories prescribe the same action. If they read the same bits on that action, the enlarged histories agree. Induction gives prefix agreement through any run using just those shared entries. In the checked proof below, `none` is the hub, `some i` is leaf \(i\), and `reads` and `takeStep` count and update a history. The cases distinguish a hub pull from a leaf pull. [Lean source](lean/Solution.lean)

```lean
theorem step_counts : step_counts_stmt := by
  intro I di f x h i
  simp only [reads, takeStep, times]
  cases f h <;> simp <;> omega
```

**3. Fix the comparator before drawing the loss matrix.** Conditional on the past, a play of \(i\) has zero expected gap to \(i\). Each other play has expected gap at least \(\delta\). Thus the expected gap to \(i\) is at least \(\delta(T-\mathbb E_i N_i)\), where \(N_i\) is its play count. The loss matrix may be drawn in advance independently of the learner. The realized best fixed action has cumulative loss no larger than that of \(i\). Taking the supremum over deterministic matrices therefore bounds the average gap to \(i\) from above. The lower argument makes this comparison for a suitable choice of \(i\), or uses the null law if many hub plays are already costly. [Manuscript §4](manuscript.md#4-a-converse-for-overlapping-observation-sets) · [Verification scope](review/scope.md)
