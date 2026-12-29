# Formal scope

## An adaptive query experiment

The named statement is `PublicPool.query_budget`. It concerns the extra comparison row in §9. The table has $n$ indexed rows. Before each query a rule can use the entire list of earlier replies. The rule supplies an ordered score for each row. The oracle gives the highest available score. The same rule is run on the full table and after deleting one index. All side information, including the decision rule's random tape, stays fixed in this comparison.

The finite result bounds the number of deletions changing the transcript by the number $Q$ of calls. Thus a uniform deletion changes it with probability at most $Q/n$ for $n>0$. The proof identifies winners along the full run. At the first change one of those winners has to be missing. The argument allows repeated rows and ties. It does not assume that queries on the smaller table are fixed in advance.

The same named result bounds the probability in terms of the actual work before detection. If a deletion changes a reply, count the calls up to and including the first change. Otherwise count all $Q$ calls. Write $L$ for this number and $K$ for the indicator of a change under a uniform deletion. The bound is
$
 (n+1)\mathbb E K\le 2\mathbb E L.
$
The finite proof counts the rows still being tested at every time. It also characterizes changes by a strict win and gives examples attaining the fixed-budget bound for every $Q\le n$. Zero is reserved as a default on the empty table, and one can assign positive ranks to every actual reply. In (23) the full run can have a random length. Its length and decisions are fixed when conditioning on the rows and the independent inputs. The manuscript justifies that conditioning and supplies the coupling to the nested problem.

The ordered reply can encode a whole returned vector. For each possible query order the finite set of distinct vectors by objective and then by the fixed tie rule. Return the rank of the winning vector in that order. The comparison uses the same order for both tables, including the ranks of absent vectors. Given a fixed table for analysis and the preceding history, the rank identifies the reply. This interpretation and the reduction from a random comparison set to uniform deletion use the manuscript. In particular the oracle cannot return unrelated information about rows that lost.

## Noisy feedback and the upper bound

The finite noise calculation compares fair bits with a sequence of biased bits whose direction may depend on the prefix. The product of the conditional likelihood ratios has mean one and second moment $(1+\Delta^2)^m$ under fair bits. For $m\Delta^2\le1/64$ the estimate is $2/25$ for the change in the expectation of a test valued in $[0,1]$. In the finite mixture, a fair-reference mistake probability of at least $49/100$ therefore gives at least $41/100$ under the changed law. The argument uses the centered test and the second moment of the density. This is an alternative to the relative entropy calculation in §6. The proof that each comparison uses a legal simulation with the stated oracle budget is in the manuscript.

The upper comparison uses a potential, the sign of the correct action and a probability of error before the update. Its inputs include support inequalities for the potential, bounds on how probabilities change with a score shift, and the mean of the signed update. The finite inequalities explain why the change in the probability of a mistake can be paid for by the expected gap, even when the rewards are noisy. The distribution of the integer perturbation, its width and its implementation are analyzed in §7.

In the finite result `regret_budget`, histories and their outcomes have finite indices. Their distributions satisfy the transition equations. The change in target score minus potential is bounded below using a supporting sign at the next score. The conditional mean of the signed update and the two bounds on the shifted mistake probability are inputs. The file derives the expected cumulative cost from these local hypotheses, and gives an instance with positive cost. The lemmas on unequal pairs include the signed mean, the chance of a nonzero update, the one-step comparison for rare updates, the Bernoulli second moment, a proof of the cutoff criterion and optimality of a clipped vector when it exhausts its budget. The full perturbation law on an infinite lattice, the information comparison with exponential weights and allocation of bits to groups use the manuscript.

## Limits

The formal comparison does not construct the hard distribution. The entropy and counting arguments, recursive embedding, exact class sizes, asymptotic parameter ranges, complete oracle algorithms and full regret conclusions depend on the manuscript. The question concerns general classes. The proposed matching upper and lower rates concern the families in (2) and (18). The finite checks do not supply a formal proof of either minimax theorem or the linear call requirement. Human review and priority remain pending.
