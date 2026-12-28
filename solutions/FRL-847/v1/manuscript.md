# Which transition graphs force potential shaping?

**Proposed proof · Human review pending**

A reward designer can change the reward for an outcome the agent cannot control. Whether the change can alter an optimal policy depends on decisions made **before** that outcome. On some graphs a choice of route changes when a forced action is reached. Its reward then affects the earlier choice.

Here is an exact test. For each state-action row that can lead to several successors, temporarily delete the whole row. Look for as many linearly independent discounted incidence vectors as there are states, each chosen from a **different remaining row**. Every universally policy-preserving addition is a potential difference if and only if every one of these tests succeeds. The answer is the same for every discount strictly between zero and one.

We also give the entire space of policy-preserving additions, an exact formula for the information provided by a chosen number of experiments, and a way to run the best experiments without knowing the discount. The last construction uses a scheduling result for finite matroids. The final sections quantify what is lost when the observations are approximate.

## 1. The question and the answer

[Jenner, van Hoof and Gleave, §6](https://arxiv.org/pdf/2208.09570v2#page=8) ask how far one can weaken the conditions behind the converse in their [Theorem 3](https://arxiv.org/pdf/2208.09570v2#page=5). We take finite graphs, infinite discounted return, \(0<\gamma<1\), and equality of the **entire** optimal-policy set for every base reward, initial law, and compatible stationary transition kernel. All available state-action rows can be chosen independently. A kernel may put probability zero on an allowed edge. The results concern additive changes to expected return. They do not assert trajectory-by-trajectory invariance.

Let \(S\) be the state set, \(I\) the available rows, and \(T_i\ne\varnothing\) the possible successors of row \(i\) with source \(s_i\). Every state is the source of at least one row. Put
\[
 n=|S|\ge1,\quad m=|I|,\quad e_i=|T_i|,\quad e=\sum_i e_i,\qquad
 b_{iu}=\mathbf e_{s_i}-\gamma\mathbf e_u\quad(u\in T_i).
\]
Edges carry their row labels even when the vectors coincide. Regard the \(b_{iu}\) as rows of a matrix \(B\). Its image on state vectors is precisely the discounted gradients, with potential \(-v\) for \(Bv\).

Mark row \(i\) when **no** choice of \(n\) vectors from distinct rows other than \(i\) is independent. Let \(M\) be the set of marked rows. Let \(U\subseteq\mathbb R^e\) consist of all universally policy-preserving additions.

**Theorem 1 (graph criterion).**
\[
 U=\operatorname{im}B+\{F:\ F_{iu}=0\text{ for }i\notin M\},
 \qquad
 \dim U=n+\sum_{i\in M}(e_i-1).
 \tag{1}
\]
In particular \(U=\operatorname{im}B\) exactly when all marked rows have just one successor. This is a finite graph test with no search over rewards, policies or real-valued transition probabilities.

**Two graphs.** A state \(x\) has just one action, leading to either \(y\) or \(z\), both absorbing. If these are all the rows, the agent has no choice. Every reward change preserves optimality, and one extra degree of freedom survives beyond gradients. Now add a state \(a\) with the choice of staying or going to \(x\). The same row at \(x\) is no longer marked. The two rows at \(a\) and the two absorbing loops span the four state coordinates. All policy-preserving additions must be gradients, although the agent still cannot choose between \(y\) and \(z\). This second graph lacks the distinguishing actions of Jenner et al. Their condition is sufficient but unnecessary.

## 2. From optimality to equations

For a compatible \(P\), write \(B_P\) for the matrix with rows \(\sum_u P_{iu} b_{iu}\) and \(E_P F\) for the vector with entries \(\sum_u P_{iu} F_{iu}\). Then
\[
 U_P=\{ F:\ \exists v,\ B_Pv=E_P F\}
 \tag{2}
\]
is exactly the space preserving optimal policies for **that** kernel over the allowed initial laws and base rewards. This uses the fixed-kernel indifference observation of [Jenner et al., Proposition 16](https://arxiv.org/pdf/2208.09570v2#page=14) and the same potential and redistribution structure as [Skalse et al.](https://proceedings.mlr.press/v202/skalse23a/skalse23a.pdf#page=5).

Indeed, take zero as the base. Every deterministic stationary policy must tie under \(F\) from every state. Its value function is then the same \(v\) for every policy. Applying its Bellman equation to each possible row gives (2). Conversely, (2) telescopes in conditional expectation under any policy, including one using the whole history. The expected addition from state \(s\) through \(H\) steps is \(v(s)-\gamma^H\mathbb E[v(S_H)]\). The second term vanishes. This proves sufficiency for every base, preserving ties. Hence \(U=\bigcap_P U_P\).

Every \(B_P\) has column rank \(n\). Select one available row from each state. Their square matrix is \(I_n-\gamma P^\pi\), injective by the sup norm. Deleting row \(i\) can decrease the rank by at most one. This deletion can leave rank \(n\) for some kernel if and only if the test at \(i\) succeeds. Indeed every order-\(n\) minor is multilinear in its selected rows and so is a weighted average of the corresponding deterministic minors.

When the deletion loses rank, the \(i\)-th coordinate axis of \(\mathbb R^m\) belongs to the image of \(B_P\). A nonzero vector annihilated by the remaining rows must evaluate nontrivially on the deleted row. Consequently every term supported on \(M\) passes (2) for every \(P\). So does every gradient.

## 3. One potential on all unmarked rows

Here is a constructive proof of the converse. It will also give quantitative bounds. A **configuration** chooses one successor in each row. In a configuration call a row *removable* if deleting its selected vector retains rank \(n\). Switching only a removable row preserves the potential of any term that passes both configurations. The unchanged equations already determine it uniquely.

Fix a starting configuration \(p_0\). For an unmarked row \(i\), fix a witness of \(n\) independent edges from other rows. The following procedure makes \(i\) removable starting at \(p_0\).

1. If \(i\) is already removable, stop.
2. Among the witness rows whose current edge differs from its prescribed one, switch a removable row to its prescribed edge.
3. Repeat. Each switch reduces the number of discrepancies.

Step 2 is always possible. Otherwise \(i\) and every discrepant row would be present in every basis of the current row vectors. Removing these \(q+1\) rows would drop rank by \(q+1\), where \(q\) counts the discrepancies. Restoring \(q\) changed rows could not supply the prescribed basis without \(i\).

Suppose \(F\) passes all deterministic tests. Its potential \(v_0\) at \(p_0\) therefore still works after these switches. Now choose **each** outcome \(u\) on row \(i\), keeping all other rows fixed. Again the potential is unchanged. This proves \(F_{iu}=b_{iu}v_0\) for every unmarked edge. Subtract \(Bv_0\). The residual is supported on \(M\) and vanishes on every marked row's chosen edge at \(p_0\). Conversely every residual of that form is allowed, and the only gradient vanishing on \(p_0\) is zero. This proves both parts of (1). In particular testing all deterministic kernels suffices even for the stochastic problem.

A single marked branching row gives a simple counterexample. Pay one on a single outgoing edge there and zero elsewhere. This is universal by (2). A configuration avoiding that edge would force its potential to be zero, impossible on the paying edge.

### 3.1. Computing the criterion without a discount

At a state with another available action the deletion test always succeeds. Select another action there and one at every other state. In general, seek \(n\) independent vectors subject to selecting at most one per remaining row. This is intersection of a linear matroid and a partition matroid.

To compute the rank of any edge subset, use its underlying undirected multigraph, retaining directions as labels. In the null space each edge imposes \(v_s=\gamma v_u\). Along a spanning tree this fixes all values in the component up to one scalar. A cycle traversed with unequal numbers of forward and backward steps forces that scalar to vanish, since no nonzero integer power of \(\gamma\) is one. If there is no such cycle, every edge is consistent with the tree. Thus the rank is \(n\) minus the number of components with only balanced cycles, counting isolated vertices among those components. This handles loops and parallel edges. It is the usual gain-graph rank calculation. The independence test and the row partition are independent of \(\gamma\) in the open interval. Standard matroid intersection gives a polynomial algorithm.

## 4. How much can a fixed number of experiments identify?

A probe here selects one transition kernel. Its indifference test is (2) at **every** state. Section 7 explains the precise inverse RL observation that gives the same null space. Let \(D_k\) be the smallest possible dimension of the common ambiguity \(\bigcap_{j=1}^{k} U_{P_j}\). Write
\[
 e(J)=\sum_{i\in J}e_i,\quad
 r(J)=\operatorname{rank}\{b_{iu}:i\in J,\ u\in T_i\},\quad
 b(L)=e(L)-|L|,\qquad
 \sigma(L)=|L|-n+r(I\setminus L).
\]
In the scalar \(b(L)\) the argument is a set of rows. The notation \(b_{iu}\) still denotes an incidence vector. Every configuration has rank \(n\), so \(\sigma(L)\ge0\).

**Theorem 2 (experiment design).** For \(k\ge1\),
\[
 D_k=n+\max_{L\subseteq I}\{b(L)-(k-1)\sigma(L)\}.
 \tag{3}
\]
For each specified \(k\) one list of \(k\) **deterministic** kernels attains this optimum simultaneously at every \(0<\gamma<1\). The list may depend on the budget. The potentials may depend on the discount.

**Lifted rank.** Use \(e\) unknown edge terms and \(kn\) potential coordinates, a separate state vector for each probe. The equation for row \(i\) in probe \(j\) has coefficients that are convex combinations of
\[
  (\mathbf e_{iu}\,;\,0,\ldots,-b_{iu},\ldots,0)
\]
where the nonzero potential block is \(j\). Each potential vector is unique when the edge terms are fixed. Thus the dimension sought is \(e+kn\) minus the largest possible matrix rank.

For rows in \(J\), the span of **all** displayed possibilities has dimension \(e(J)+(k-1)r(J)\). Keep the first-probe vectors, independent by their edge coordinates. Subtract them from the copies of the same edges in every later probe. These differences have zero edge part and contribute \(r(J)\) dimensions for each later block, independently. Each remaining equation contributes at most one. Thus for any design the rank is at most
\[
 R_k=\min_{J\subseteq I}
       \left[e(J)+(k-1)r(J)+k|I\setminus J|\right].
 \tag{4}
\]
Substitution of \(L=I\setminus J\) shows \(e+kn-R_k\) equals the right side of (3).

**A shorter proof for a known discount.** The maximum rank can be attained at a vertex of the row simplices by expanding a nonzero minor as a multilinear form. In a deterministic probe, each row-probe pair selects one vector. Apply the classical partial independent-transversal formula to these \(km\) sets of possible vectors. The rank equals the minimum over subsets \(C\subseteq I\times[k]\) of the span rank of all possibilities on \(C\) plus \(km-|C|\). This function is submodular. Intersections of minimizers minimize it, and it is invariant under permuting probes. The smallest minimizer must therefore have the form \(J\times[k]\). Its rank computation is exactly (4). A nonzero maximal minor also proves that generic full-support designs attain the bound for each fixed \(\gamma\).

Optimizing separately at each discount allows the maximizing choice to change. The next argument proves a single deterministic list suffices. It only uses independence tests on **single-copy** incidence vectors.

## 5. Scheduling independent repeats

Consider a finite matroid with rank function \(r_0\). Its ground set is partitioned into nonempty labelled sets \(E_i\) of sizes \(e_i\). An element belongs to just one row. Parallel elements are allowed. Write \(E(Y)=\bigcup_{i\in Y}E_i\) and \(R(Y)=r_0(E(Y))\).

**Lemma 3.** Suppose \(t\) and \(w_i\) are nonnegative integers. A table with \(t+1\) columns can be filled with one element of \(E_i\) per cell of row \(i\), subject to the following three requirements,

* every element appears,
* exactly \(w_i\) cells in row \(i\) are designated, each repeating an element seen earlier in the same row,
* in each column the designated elements form an independent set,

if and only if
\[
 w_i+e_i\le t+1,\qquad
 w(Y):=\sum_{i\in Y}w_i\le tR(Y)\quad\text{for every }Y.
 \tag{5}
\]
Additional undesignated repeats are allowed.

Necessity follows by counting first appearances and by bounding each of the last \(t\) columns' designated ranks on \(Y\). To prove sufficiency we will choose the last column and apply induction. The difficulty is that a row skipped by the last independent set may need to save an element for its first appearance there. We ensure that every such row with multiple elements has a spare one.

### 5.1. A sparse allocation of repetitions

Use nonnegative real weights on the elements subject to
\[
 x(E_i)=w_i,\qquad x(A)\le t r_0(A)\quad\text{for every element subset }A .
 \tag{6}
\]
Here \(x(A)\) is the sum on \(A\). For \(t\ge1\) the system is feasible by [Rado’s theorem](https://doi.org/10.1093/qmath/os-13.1.83). Give each of \(w_i\) tokens for row \(i\) all copies of \(E_i\) in the direct sum of \(t\) copies of the matroid. The second inequality in (5) covers every subset of tokens. Count the resulting uses of each original element.

Choose a vertex of the bounded polytope (6). Put \(F_i=\{a\in E_i:x_a>0\}\) and \(F(Y)=\bigcup_{i\in Y} F_i\), and set \(f(Y)=r_0(F(Y))\). In this lemma the \(F_i\) are supports, unrelated to the reward function. Let \(D\) be the rows with at least two positive elements. A row in \(D\) will be called split in this proof.

Call a set tight if it achieves equality in the rank inequality of (6). Tight sets are closed under unions and intersections by submodularity. Take a maximal chain from the empty set to the union of all tight sets. Its successive differences are blocks. Add one extra block, called the root, for the elements outside the union, possibly empty. Every tight set is a union of whole nonroot blocks. If it split one, intersecting the tight set with the upper member of that step of the chain and adjoining the lower member would insert another tight set between them.

Form a bipartite multigraph on rows and blocks, with an edge for each positive element joining its row to its block. This graph is a forest. On an even cycle, including two parallel edges, alternately add and subtract a small amount. Both signs of this change preserve row and block sums, hence every tight constraint. They preserve nonnegativity and all finitely many nontight constraints for small enough changes, contradicting the vertex property. This uses the usual alternating-cycle argument for transportation polytopes. All block sums are integers by tightness and the row totals. Removing leaves now shows that every positive weight is an integer.

Match every split row to a distinct **nonroot** block on a support edge. Indeed, root the tree containing the extra block at that block, and each other tree with support edges at any block. Ignore isolated vertices. Each split row has a child block. Choose one. This construction never chooses the same child twice.

### 5.2. A bound for the split rows

For every \(Y\) and \(Z\subseteq D\setminus Y\),
\[
 w(Y)+|Z|\le(t-1)f(Y)+f(Y\cup Z).
 \tag{7}
\]
For a block \(G\), contract the union \(C\) of earlier blocks and restrict to \(G\), placing the root last. Write
\[
 f_G(Y)=r_0(C\cup(F(Y)\cap G))-r_0(C).
\]
Tightness of \(C\) gives \(x(A)\le t(r_0(C\cup A)-r_0(C))\) on \(A\subseteq G\), including the root. If a block was matched to a row of \(Z\), its matched element either increases rank over \(F(Y)\cap G\) in this minor, or lies in the closure and uses at least one unit of weight there. In the first case \(f_G(Y\cup Z)\ge f_G(Y)+1\). In the second, \(x(F(Y)\cap G)\le t f_G(Y)-1\), since adding the matched element leaves the rank unchanged. Thus
\[
 x(F(Y)\cap G)+\mathbf 1_{\{G\text{ matched to } Z\}}
 \le(t-1) f_G(Y)+ f_G(Y\cup Z).
\]
For any fixed set of rows the sum of its minor ranks is at most its original rank. This follows by contracting all earlier blocks instead of just the earlier elements of this set, which can only reduce marginal rank. Summing proves (7).

### 5.3. Reserving those rows for the last column

Use the matroid \(N\) on rows in which independence means the rows have independent representatives from their positive supports. Its rank is the classical [Rado matroid rank formula, from Welsh’s partial-transversal corollary](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F01356CBECD75DDB09C199FBCF127380/S0008414X00042735a.pdf/div-class-title-transversal-theory-and-matroids-div.pdf#page=2)
\[
 n(Y)=\min_{X\subseteq Y}\big[f(X)+|Y\setminus X|\big].
\]
Empty supports give loops. By (7) with \(Y=\varnothing\), \(D\) is independent in \(N\). We claim
\[
 w(Y)+|D\setminus Y|\le(t-1)n(Y)+n(Y\cup D).
 \tag{8}
\]

Choose an inclusion-maximal minimizing \(X\subseteq Y\) in the formula for \(n(Y)\). Then \(n(X)=f(X)\), as a strict improvement within \(X\) would also improve the minimum for \(Y\). A basis selected from rows of \(X\) therefore spans \(F(X)\). Each \(i\in Y\setminus X\) has \(f(X\cup\{i\})\ge f(X)+2\), by maximality and integrality. In particular \(e_i\ge2\), so \(w_i\le t-1\).

Put \(B'=D\setminus Y\). In the matroid obtained by contracting \(F(X)\), the maximum number of independently represented rows of \(B'\) is
\[
 \min_{Z\subseteq B'}\{f(X\cup Z)-f(X)+|B'\setminus Z|\}
 \ \ge\ |B'|+w(X)-t f(X)
\]
by (7). Combine these representatives with the basis from \(X\). This gives
\(n(Y\cup D)\ge |B'|+w(X)-(t-1)f(X)\).
Use \(w(Y)\le w(X)+(t-1)|Y\setminus X|\) to prove (8).

Now take \(w_i\) parallel copies of each row in \(N\). Reserve one copy of each split row in the last of \(t\) independent sets. The [precoloring theorem of Edmonds and Fulkerson, Theorem 1d](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn3p147_A1b.pdf#page=6), or ordinary matroid union after contraction, extends these choices. Indeed, for row support \(Y\) the remaining demand is at most \(w(Y)-|D\cap Y|\). The sum of residual ranks is
\[
 (t-1)n(Y)+n(Y\cup D)-|D|.
\]
The last matroid has the reserved elements contracted. This is exactly the inequality (8). We therefore obtain \(t\) independent sets of rows with the requested use counts. Choose independent representatives for each within its positive supports.

### 5.4. The order of the columns

For \(t=0\), (5) forces singleton sets and zero designations. Suppose \(t\ge1\). Call the last independent row set \(H\), with its representatives fixed. It contains \(D\). For every \(i\notin H\) with \(e_i\ge2\), set aside one element of \(E_i\setminus F_i\). Such an element exists because the support on that row has size at most one. Retain everything else.

Reduce \(w_i\) by one on \(H\), giving \(w'_i\). The other \(t-1\) independent sets still have representatives in the retained sets, so \(w'(Y)\le(t-1)R'(Y)\) for their new rank function \(R'\). Also \(w'_i+e'_i\le t\) for the retained sizes \(e'_i\). Either one summand has dropped, or the row was a singleton outside \(H\) and used at most once in each of the other \(t-1\) independent sets.

Inductively schedule the retained elements in \(t\) columns. Append one column. On \(H\) use the chosen representatives as designated repeats. Each already appeared because all retained elements were covered. Elsewhere insert the set-aside element, or use the sole element. This proves Lemma 3, including the case with fewer than \(t r_0(E)\) total designations.

### 5.5. Constructing the schedule

The construction is polynomial in the ground-set size and explicit number of columns in the rank-oracle model. Here are algorithmic details to avoid enumerating subsets.

* To find a vertex in (6), intersect the direct sum of \(t\) copies of the matroid with the partition caps \(w_i\) on copied rows. Require cardinality \(w(I)\). Lexicographically maximize the element multiplicities, using weights \((t+1)^j\) for the copies of element \(j\). These integers have polynomial bit length. Every integral feasible vector occurs among these assignments. Apply matroid union to its parallel occurrences, using \(x(A)\le t r_0(A)\) on the support of each subset. Every vertex is integral by the forest argument. Thus the unique maximizing multiplicity vector is a vertex, even if several copy assignments achieve it.
* A next tight set in a maximal chain after \(C\) can be found by minimizing
  \[
   (|E|+1)\big(t r_0(A)-x(A)\big)+|A|
  \]
  over \(A\supseteq C\cup\{a\}\) for every \(a\notin C\), where \(E=\bigcup_iE_i\). This is submodular minimization. Keep a smallest tight answer, stopping if there is none. This gives at most \(|E|^2\) calls per induction step. The proof needs the chain to justify existence. Computing the reserved row set \(D\) itself only requires the multiplicities.
* Independence in the row matroid can be tested by matroid intersection for representatives with one per row. Matroid union after contraction produces the independent row sets. Recover their representatives by intersection. Repeat with one fewer column.

## 6. Optimal probes and the saturation threshold

Return to (4). Put \(t=k-1\). First discard arbitrary outcomes on each row until \(e'_i=\min(e_i,k)\) remain. Write \(r'\) for the resulting ranks. This leaves (4) unchanged. In either minimization, taking any row with \(e_i\ge k\) out of \(J\) cannot increase the objective, and the formulas agree on the remaining sets.

Set \(u_i=k-e'_i\). Choose integral \(0\le w_i\le u_i\) with \(w(Y)\le t r'(Y)\), incrementing any feasible coordinate until none can be increased. Then
\[
 w(I)=\min_J\big(t r'(J)+u(I\setminus J)\big).
\]
The upper bound follows by summing the two constraints. Every row below its cap belongs to a tight set, by integrality. The union of these sets is tight by submodularity, and every row outside it is at its cap. This proves equality, including for an empty union. This step is a standard polymatroid argument. Equivalently use matroid intersection with caps \(u_i\) as in §5.5, maximizing cardinality.

Apply Lemma 3 to the truncated sets with these \(w_i\). In the lifted system retain the equations for every first appearance of a labelled edge and every designated repeat. They are independent. In a putative nontrivial dependence, take the latest column with any nonzero coefficient. Coefficients of first appearances there vanish by their edge coordinates. Then the designated coefficients vanish by independence in that column's potential block. This is a contradiction. Thus the rank reaches
\[
 \sum_i e'_i+w(I)
 =\min_J\left[e'(J)+(k-1)r'(J)+k|I\setminus J|\right]=R_k.
\]
Only the independence tests for individual edge subsets mattered. These are constant over \(0<\gamma<1\) by §3.1. This proves the simultaneous assertion of Theorem 2. The same discount is used across probes. We assert neither optimal prefixes of a single infinite list nor the same result when each probe uses a different discount.

**Minimum number.** Write \(b_*=b(M)\). A finite list suffices to attain \(U\), for instance all deterministic configurations. In (3) this implies that the maximum of \(b(L)\) for \(\sigma(L)=0\) is \(b_*\). The least positive number attaining \(U\) is consequently
\[
 k_*=1+\max\left(\{0\}\cup
 \left\{
 \left\lceil\frac{b(L)-b_*}{\sigma(L)}\right\rceil:
 \sigma(L)>0
 \right\}\right).
 \tag{9}
\]
Indeed the intersection contains \(U\), so equality of dimensions suffices. Zero probes suffice exactly when \(U\) is the whole edge space. This occurs exactly when \(m=n\), since even one probe imposes \(m-n\) independent constraints and with a single action per state there are no choices.

**Sharp dependence on the state count.** If \(\sigma(L)>0\), then \(|L|\le n+\sigma(L)\) and \(b(L)\le(n-1)|L|\). The ceiling in (9) is at most \((n-1)(n+1)\). Thus \(n^2\) probes always suffice. For \(n\ge2\), use one available action per state and a second action at one state, with every outcome allowed in every row. Deleting any single row leaves \(n\) rows whose representatives can have rank \(n\). For a deletion at the double-action state use self-loops elsewhere. For a deletion at a single-action state retain one loop at each other state and send the spare action to the missing state. Thus \(M=\varnothing\). Here \(m=n+1,\ e=n(n+1)\) and one experiment removes at most one dimension, so \(n^2\) are necessary. The same example for \(n=1\) needs one experiment.

A different obstruction occurs when two actions at one state each lead to the same \(q\ge2\) absorbing terminals with a single loop each. No row is marked. For a terminal-loop deletion choose the two root actions to point to the missing terminal and a different one. If \(L\) consists of the two root rows then \(\sigma(L)=1\) and \(b(L)=2(q-1)\), while \(b(I)=2(q-1)\). Hence exactly \(2q-1\) experiments are needed. Merely covering all \(q\) outcomes of both actions does not suffice.

### 6.1. A fixed list can lose rank at a special discount

Independence of the maximum rank from \(\gamma\) does not make the rank of every list constant. Here is a three-probe example. For the three potential blocks use differences \(X=V_2-V_1,\ Y=V_3-V_1,\ Z=X-Y\). If an edge is selected exactly twice, eliminating its reward variable imposes one discounted equality on \(X\), \(Y\) or \(Z\), according as the pair is \(12,13\) or \(23\).

Use states \(A,B,C,D,E,F,G\). Make the following a list of labelled edges with one **separate action row** for each arrow.
\[
\begin{array}{c|l}
12 & B\to A,\ C\to B\\
13 & B\to D\to A,\ C\to E\to F\to B\\
23 & G\to A,\ G\to B,\ G\to C .
\end{array}
\]
On a row use the indicated successor in its two probes and a self-loop in the third. Give \(A\) a row with destinations \(A,B,C\) selected once each. Singly used edges supply only reward pivots. The remaining equations impose
\[
 X_{A,B,C}=X_A(1,\gamma,\gamma^2),\quad
 Y_{A,B,C}=Y_A(1,\gamma^2,\gamma^5),\quad
 Z_A=Z_B=Z_C.
\]
At \(D,E,F\) only \(Y\) is fixed by its chain, at \(G\) only \(Z\) is fixed, so no further compatibility condition arises. The three columns of heights at \(A,B,C\) are dependent exactly when
\(\gamma^5-\gamma^3-\gamma^2+\gamma=0\).
Indeed subtract the \(A\)-equation from the other two and expand, discarding the nonzero factor \(\gamma-1\). The polynomial has opposite signs at \(1/2\) and \(4/5\), giving an interior discount where the rank drops. This is why the proof by scheduling in **one** copy matters.

## 7. What the probes measure in inverse reinforcement learning

Suppose the same unknown edge reward \(R\) is used in every experiment. For each chosen kernel we observe its entire statewise optimal policy table with known positive temperature \(\tau\) and known positive reference policy \(\pi_0\). The optimization criterion subtracts \(\tau\) times the action KL divergence to \(\pi_0\) at each step. The soft Bellman identity is
\[
 E_P R=\tau\log(\pi_P/\pi_0)+B_P V_P.
 \tag{10}
\]
All operations on the policy table are rowwise. Indeed, the action logits are the expected immediate rewards plus the discounted next values, divided by \(\tau\) and shifted by \(\log\pi_0\). The log normalizer times \(\tau\) is the value at the source. Conversely (10) gives the normalized policy and a fixed point of the soft Bellman operator, which is a sup-norm contraction. For the Shannon entropy convention use \(\tau\log\pi_P\).

Consequently two rewards give identical tables at a probe exactly when their difference belongs to \(U_P\). This uses the established fixed-environment inversion and multiple-environment rank ideas of [Cao, Cohen and Szpruch](https://arxiv.org/pdf/2106.03498#page=5) and [Rolland et al.](https://arxiv.org/pdf/2209.10974#page=5). Active choice of environments also has a substantial history, including [Amin and Singh](https://arxiv.org/abs/1601.06569). In this experiment the feasible rewards after \(k\) queries form an affine space. Theorem 2 optimizes its dimension over independently selectable transition rows on the given graph.

Adaptivity cannot improve the exact worst-case bound for procedures required to recover the universal equivalence class \(R+U\) on every run. Fix the random seed and a transcript generated by some reward. Each addition in the intersection of its \(U_P\)'s produces exactly the same next policy, hence the same next kernel inductively. The final class has at least the dimension in (3). This argument does not require a nonadaptive choice of kernels in the lower bound.

For known linear edge features \(R_{iu}=\phi_{iu}^{\top}\theta,\ \theta\in\mathbb R^d\), the corresponding minimum **parameter** ambiguity dimension at a fixed discount is
\[
 d+kn-\min_{J\subseteq I}
 \left[r_\phi(J)+(k-1)r(J)+k|I\setminus J|\right],
 \quad
 r_\phi(J)=\operatorname{rank}\{(\phi_{iu},-b_{iu}):i\in J,\ u\in T_i\}.
\]
The first-probe span now has dimension \(r_\phi(J)\). Its intersection with the difference span is zero since differences have zero feature part and sum of potential blocks zero. Use the fixed-discount transversal argument of §4. Feature redundancies are counted in this expression. Uniformity in the discount can fail for features. Take three states with one self-loop each, with scalar features \(0,1,1\). Add a second action at the first state leading to either other state with features \(-1,-2\) respectively. After subtracting the loop values, the extra row for a mixture has coefficient \(-c+\gamma/(1-\gamma)\) with \(1\le c\le2\). At every fixed discount at least one of the two pure outcomes identifies the scalar parameter. Every fixed mixture fails at \(\gamma=c/(1+c)\).

These observations require exact action probabilities even at states that a given starting distribution may miss. An expert observed only along sampled trajectories need not supply that information. With an unknown common temperature the scale of a nonneutral reward is also unidentified. Section 8 quantifies the stability of a specific set of experiments.

## 8. How a small policy effect can hide a large reward difference

The rank calculation does not control conditioning. We now design probes with a stability guarantee, also independent of the discount. For a family \(\mathcal P\) of kernels write
\[
 \epsilon_{\mathcal P}(F)
 =\sup_{P\in\mathcal P,\ s\in S}
 \left(\sup_\pi V^\pi_{P,F}(s)-\inf_\pi V^\pi_{P,F}(s)\right).
\]
This uses ordinary unnormalized discounted returns. Optimal and worst values are attained by deterministic stationary policies. The interval also contains the value of taking one action and then following a stationary policy.

**Theorem 4 (stability).** For \(n\ge2\) a graph-dependent list of at most \(n^2\) deterministic kernels satisfies, simultaneously at all \(0<\gamma<1\),
\[
 \frac{1-\gamma}{2}\epsilon_{\mathcal P}(F)
 \ \le\ \operatorname{dist}_\infty(F,U)
 \ \le\ \frac{8(1+\gamma)}{\gamma^{n-1}(1-\gamma)}
           \epsilon_{\mathcal P}(F).
 \tag{11}
\]
For \(n\ge5\) the dependence on both \(n\) and \(\gamma\) in the upper bound is optimal up to numerical constants even if every compatible stochastic kernel can be tested. The number of probes is worst-case optimal by §6 since (11) implies exact identification at zero error. We do not claim optimal conditioning for each graph at its minimum exact probe count.

Subtract a nearest element of \(U\). Every return of the remaining reward is bounded in magnitude by the residual sup norm divided by \(1-\gamma\). This proves the left inequality for any subset of probes. A finite inverse constant for a fixed identifying design follows from norm equivalence. The issue is its size. Related results include [Schlaginhaufen and Kamgarpour's principal-angle bound](https://arxiv.org/pdf/2406.01793v2#page=7) for supplied environments with shared state-action rewards.

### 8.1. A reference policy and a forest of experiments

Fix a reference action row at each state. A deterministic kernel fixes a successor map \(T\) on these rows. Let \(v_T\) be the value of the reference policy for \(F\). In matrix notation put \(B_T=I_n-\gamma T\). Let \(h_z^T(x)\) be \(\gamma\) raised to the first hitting time of \(z\) from \(x\) under \(T\), with a miss valued at zero. In particular \(h_z^T(z)=1\). The \(z\)-th column of \(B_T^{-1}\) is a positive multiple of \(h_z^T\), by the first-hit recursion.

For any nonreference edge \(\ell=(x,a,y)\) selected in a probe, taking it once and then following the reference policy gives
\[
 |F_\ell-b_\ell v_T|\le\epsilon,\qquad
 \epsilon=\epsilon_{\mathcal P}(F).
 \tag{12}
\]
The selected reference edges satisfy their equations exactly.

Fix a default map \(T_0\). Use as roots all states \(s\) with \(b_\ell h_s^{T_0}\ne0\) for some allowed nonreference edge \(\ell\), choosing one such witness per root. Put an arrow \(s\to z\) for \(z\ne s\) if some allowed reference successor \(u\) at \(s\) has \(b_{su}h_z^{T_0}\ne0\), where \(b_{su}=\mathbf e_s-\gamma\mathbf e_u\). All zero tests compare powers of \(\gamma\), or such powers with zero, so the roots and arrows are independent of the discount.

Every unmarked reference row lies in the set \(A\) reachable from roots. Indeed \(B_T B_{T_0}^{-1}\) has zero block on rows \(A\) and columns outside \(A\). So does its inverse. Also \(b_\ell B_{T_0}^{-1}\) vanishes outside \(A\) for every nonreference edge. Hence \(b_\ell B_T^{-1}\) vanishes there too. For \(z\notin A\), the nonzero vector \(B_T^{-1}\mathbf e_z\) annihilates every selected reference row other than \(z\) and every possible nonreference edge. This witnesses marking at \(z\) for arbitrary \(T\).

Take a shortest-path forest from the roots, choosing one successor witnessing each tree arrow.

1. With \(T_0\) fixed, cover all nonreference edges, one choice per row per probe. The largest successor count among those rows suffices. These probes include every root witness.
2. At each reachable \(s\), change the default outcomes of its strict ancestors to the ones witnessing the tree path to \(s\). Try each nondefault reference outcome at \(s\) separately. In each such probe include its root's nonreference witness \(\ell\). Use default choices on all other rows.

A probe on an ancestor tests the required prefix for every descendant on that branch. Thus only \(n+n(n-1)\) probes are needed. If there is no nonreference row all rewards are universal and a single arbitrary probe has zero spread.

### 8.2. Exact identities for one change

Fix a path \(s_0,\ldots,s_L\) to a reference edge being tested, with witness \(\ell\). Write \(T_p\) for the map after changing the first \(p\) rows along this path. The last change from \(T_L\) to \(T_{L+1}\) tests the requested outcome at \(s_L\). Define
\[
 h_p=h_{s_p}^{T_p},\qquad \alpha_p=b_\ell h_p,\quad
 d_p=v_{T_{p+1}}(s_p)-v_{T_p}(s_p).
\]
The value change is \(h_p d_p\) at all states since the trajectories agree up to first reaching \(s_p\). By (12) every contiguous sum of \(\alpha_p d_p\) has absolute value at most \(2\epsilon\).

Consider \(p<L\), put \(s=s_p,\ z=s_{p+1}\), and write \(h_z,h'_z\) for the old and new hit vectors of \(z\). Earlier switches left the default vector for \(z\) unchanged. Otherwise an earlier row would violate its harmonic equation, giving a shorter path to \(z\). For the same reason **every** later label beyond \(z\) retains its entire default hit vector in the present switch too. This argument uses uniqueness of the discounted recursion with boundary value one at the target. Thus \(b_\ell h_z=0\), since \(z\) is not a root. The prescribed switch violates \(z\)'s old equation at \(s\), so \(h'_z(s)\ne h_z(s)\).

Splitting first hits at the first of \(s,z\) gives
\[
 \rho=\frac{h'_z(s)-h_z(s)}{1-h_z(s)h_p(z)},\qquad
 h'_z=h_z+\rho(h_p-h_p(z)h_z),\qquad
 \alpha_{p+1}=\rho\alpha_p .
 \tag{13}
\]
Indeed the hit-vector difference is the change at \(s\) times the discounted hit of \(s\) before \(z\). To compute that last quantity, subtract \(h_p(z)h_z\) from \(h_p\). The paths hitting \(z\) first cancel and the others contribute the factor \(1-h_p(z)h_z(s)\). The denominator is positive since \(s\ne z\). Induction from the witness now shows every \(\alpha_p\ne0\).

### 8.3. How often can a sign change be expensive?

Track the trajectory starting at the source of \(\ell\) at time zero and the one starting at its successor at time one. At index \(p\), their first-hit times of \(s_p\) differ, with a miss counted as infinity. Their discounted difference is \(\alpha_p\). The earlier clock \(r_p\) is at most \(n-1\). The only possible arrival at time \(n\) would be the second trajectory visiting every state, in which case the first trajectory also reaches the target by time \(n-1\).

The earlier clocks strictly increase. Before the switch the two first-hit times of \(z\) are equal. At least one changes. For each changed trajectory, in either map the first-hit time of \(z\) is infinite or strictly later than its visit to \(s\). Unchanged hits equal the common old time. Hence every new hit is later than \(r_p\).

Call an index single if just one trajectory hits its target and double if both do. At a single index \(|\alpha_p|=\gamma^{r_p}\). At a double index \(|\alpha_p|\ge D\), with \(D=\gamma^{n-1}(1-\gamma)\). We need a sharper count for double indices where the sign changes.

Suppose the index is double. If old \(s\) misses \(z\), both trajectories formerly missed \(z\). Indeed a hit would have had to precede \(s\), and tied hits before \(s\) cannot be changed. Now \(s\) reaches \(z\), so both arrival times advance by the same amount from their visits to \(s\), preserving the sign. If old \(s\) reaches \(z\), exactly one trajectory formerly hit \(z\) before \(s\). Two hits after \(s\) would differ, and two hits before \(s\) would not change. Thus \(s,z\) lie on a common directed cycle. If \(b,c\) are the times from \(s\) to \(z\) and back, the earlier \(s\) hit was at \(r_p\), both \(z\) hits at \(r_p+b\), and the later \(s\) hit at \(r_p+d\), where \(d=b+c\). It follows that
\[
 |\alpha_p|=\gamma^{r_p}(1-\gamma^d)\ge D_d:=\gamma^{n-d}(1-\gamma^d).
 \tag{14}
\]
Call the switch a cut if new \(s\) misses \(z\), and a retention otherwise. In a retention the cycle through \(s,z\) changes period, since the time from \(s\) to \(z\) changed and the return segment did not.

Here is why **all** such common-cycle steps have the period \(d\) of the first one, there are at most \(d\) cuts, and there is at most one retention. Let \(A_p\) be the set of strictly later chain labels reachable from \(s_p\) in \(T_p\). Then \(A_{p+1}\subseteq A_p\setminus\{z\}\). For \(w\in A_{p+1}\), if new \(s\) reaches \(z\) or the new route from \(z\) to \(w\) visits \(s\), then new \(s\) reaches \(w\). Its old time from \(s\) is identical by shortestness in §8.2. In the remaining case, old \(s\) must reach \(z\) because \(h'_z(s)\ne h_z(s)\). The route from \(z\) to \(w\) is unchanged until \(w\). Again old \(s\) reaches \(w\), and shortestness preserves the time.

Just before the first common-cycle step all labels of \(A_p\) lie on the cycle through \(s\). As long as any survive they remain together on a cycle of period \(d\). Indeed a cycle not containing a switched state is unchanged. When the switch is on the cycle, the first-hit time from that state to any survivor stays the same, and the path back from that survivor stays the same. Their sum is \(d\). Thus all survivors lie on the unique new cycle through the switched state with that period. Their labels are a subset of the original cycle's labels. A retention changes the period, so no label survives it. Each cut consumes a different next label of the first cycle. This proves the counts, even for paths with repeated cuts.

### 8.4. Summation without a factor of \(n\)

Fix a coordinate \(x\) and write \(\lambda_p=h_p(x)/\alpha_p\). Equation (13) gives
\[
 \lambda_{p+1}-\lambda_p=
 \frac{1-h'_z(s)h_p(z)}{1-h_z(s)h_p(z)}
 \frac{h_z(x)}{\alpha_{p+1}} .
\]
The prefactor is positive. Thus on a constant-sign block \([i,j]\) of the \(\alpha_p\)'s, \(\lambda_p\) moves monotonically away from zero in that sign. With \(q_p=\alpha_p d_p\),
\[
 \sum_{p=i}^j h_p(x)d_p
 =\lambda_i\sum_{p=i}^j q_p+
 \sum_{p=i+1}^j(\lambda_p-\lambda_{p-1})\sum_{k=p}^j q_k .
\]
Each suffix has magnitude at most \(2\epsilon\). The cost of the block is therefore at most \(2\epsilon|\lambda_j|\le2\epsilon/|\alpha_j|\).

Sum over maximal constant-sign blocks. Single endpoints cost in total at most \(2\epsilon\sum_{r=0}^{n-1}\gamma^{-r}\le2\epsilon/D\) by the strictly increasing earlier clocks. A double endpoint other than the terminal index must be a common-cycle step. All cuts cost at most \(2\epsilon d/D_d\le2\epsilon/D\), since \(1-\gamma^d\ge d\gamma^{d-1}(1-\gamma)\). A retention costs at most \(2\epsilon/D\), and the terminal double endpoint at most another \(2\epsilon/D\). Thus
\[
 \|v_{T_{L+1}}-v_{T_0}\|_\infty\le 8\epsilon/D.
\]
The target edge is a reference edge at the final probe, so its residual at \(v_{T_0}\) is at most \(8(1+\gamma)\epsilon/D\). The same default potential works for all chains. Use (12) at \(T_0\) for every nonreference edge, and absorb the remaining marked-row residual into \(U\) by (1). This proves (11).

A computable local version can be much smaller. For a given target incidence row \(b\), use \(c_p=b h_p/\alpha_p\) in the same suffix identity without splitting into blocks. Its residual is at most
\[
 2\epsilon\left(|c_0|+\sum_{p=1}^L|c_p-c_{p-1}|\right).
\]
All these coefficients can be found from paths on the graph, before seeing any rewards.

### 8.5. Lower bounds and interpretation

For the small-discount obstruction, take \(n\ge2\) states \(0,\ldots,n-1\). At 0 choose a self-loop or a deterministic chain to \(s=n-1\). At \(s\) a forced action permits \(s\) or 0. Pay one on \(s\to s\) only. The last row is unmarked by the initial loop and the path, so \(U\) consists of gradients. If a potential in the sign convention of \(B\) fits within \(\delta\), then
\[
 (1-\gamma)v_s\ge1-\delta,\qquad (1-\gamma)v_0\le\delta,\qquad
 v_s-\gamma v_0\le\delta .
\]
These imply \(\delta\ge1/2\), attained by a constant edge gradient. The maximum spread over all kernels is \(\gamma^{n-1}/(1-\gamma)\). This is attained by a loop at \(s\). For the upper bound each difference must first reach 0 to use different actions, then traverse the chain before earning anything. The ratio of distance to spread is at least \(1/(8D)\) for \(\gamma\le1/2\).

For the near-one obstruction take \(n\ge5\), \(d=n-4\). At a root choose a path of length \(d\) to \(s\) or a detour through one extra state that joins the path at its first successor. At \(s\) the sole action permits \(y\) or \(z\), followed by \(y\to z,\ z\to z\). Pay one only on \(s\to y\). Deleting the branching row at \(s\) leaves rank \(n\), since a null vector must have \(\gamma^d v_s=\gamma^{d+1}v_s\) and vanish everywhere. The maximum spread is \(\gamma^d(1-\gamma)\) even allowing stochastic kernels, since mixing at \(s\) just scales the payoff. Fitting a gradient within \(\delta\) requires
\[
 \gamma |v_y-v_z|\ge 1-2\delta,\qquad |v_y-v_z|\le2\delta .
\]
The second bound follows by comparing the two rows leading to \(z\). Thus the ratio is at least \(\gamma^3/[2(1+\gamma)D]\ge1/(24D)\) for \(\gamma\ge1/2\). A nearly undiscounted agent can be almost indifferent between arrival times even when the reward difference cannot be removed by a potential.

For soft policies as in §7, suppose two log policy tables differ entrywise by at most \(\eta\) in every selected experiment. Subtracting (10) gives a potential for each probe with row error at most \(\tau\eta\) for the reward difference. Telescoping bounds the ordinary spread by \(2\tau\eta/(1-\gamma)\), so (11) applies with this substitution. This is a sufficient conversion. We claim no sharpness for log-policy noise or ordinary sampling error. A bound on the change in a tiny action probability need not control its logarithm.

### 8.6. Graph-specific probe counts and conditioning

The forest identifies marked rows without matroid intersection. At every reachable state, just before its last switch, \(\alpha_p\ne0\) means that replacing its selected reference row by the nonreference witness gives \(n\) independent vectors. This also works for a singleton target by stopping before a final switch. Hence the reachable reference rows are exactly the unmarked ones. Every nonreference row is unmarked.

When there is a choice, let \(h\) be the largest nonreference successor count. The list uses at most
\[
 h+\sum_{i\text{ unmarked reference}}(e_i-1)
 \ \le\ \min\{n^2,1+(m-n)(k_*-1)\}.
\]
Indeed \(k_*(m-n)\ge e-\dim U=m-n+\sum_{i\notin M}(e_i-1)\). When \(m=n+1\) the list therefore attains \(k_*\). With many actions it need not. For example, three actions per state and all successors on three states give nine listed probes, but (9) gives \(k_*=4\).

There is another stable design when the rows can keep some default action fixed at every state in every experiment. For a budget \(k\ge\max_{i\notin M}e_i\), assign capacities \(c_i=k-e_i\) on unmarked rows and \(c_i=k-1\) on marked rows. Suppose \(\sum_{i:s_i=x}c_i\ge k-1\) at every state \(x\). Make one default probe. Assign each of the other \(k-1\) columns a row per state on which to repeat its default edge, respecting the capacities. The remaining cells can cover all nondefault unmarked outcomes. Each new probe shares a deterministic policy with the default probe. Its value vector is the same under both and differs by at most \(\epsilon\) from a fixed default value. One-step comparisons in the new probe then give \(\operatorname{dist}_\infty(F,U)\le(2+\gamma)\epsilon\). This applies at budget four in the three-state example.

Finally, a minimum-size exact design can have a worse power of \(\gamma\) than (11). Take two actions at \(x\) and one at \(y\), with both successors permitted on each row. Use four probes, in order of the two reference successors at \(x,y\) and the nonreference successor at \(x\),
\[
 (y,y,x),\quad(y,x,x),\quad(x,y,y),\quad(x,x,y).
\]
Subtract a gradient to set the two reference self-loop rewards to zero. Call the reference rewards on \(x\to y,y\to x\) respectively \(A,B\), and the nonreference rewards on \(x\to x,x\to y\) respectively \(C,E\). The four nonreference Bellman residuals are
\[
 C-(1-\gamma)A,\quad C-(A+\gamma B)/(1+\gamma),\quad E,\quad E+\gamma B .
\]
Their common zero forces all four parameters to vanish. By (9) and \(m-n=1\) this design is optimal in size. Yet for \(A=1,B=E=0,C=1-\gamma\) the only nonzero spread occurs in probe two. At \(x\) the two stationary deterministic values are \(1/(1-\gamma^2)\) and \(1\), a difference of \(\gamma^2/(1-\gamma^2)\). At \(y\) it is smaller. The two labelled \(x\to y\) edges have the same incidence and rewards differing by one, so the distance to gradients is at least \(1/2\). Exact rank alone does not imply the stability of the forest design.

## 9. What the formal proof establishes

[The Lean development](lean/Solution.lean) proves the classification in two equivalent formulations. It indexes the available state-action pairs by a finite type \(I\), with a surjective source map to states. The type \(O_i\) indexes the allowed outcomes in row \(i\). Use the successor set itself and its inclusion as destination map for the graph in this question. The formal result also allows distinct outcomes with the same next state. A supplied default outcome in every row witnesses nonemptiness.

In the first formulation, nonnegative linear functionals \(D\) on row rewards satisfy the discounted flow constraints \(D(B_Pv)=\mu v\) for all tests \(v\). In a finite space these functionals are exactly nonnegative arrays, by evaluating on the coordinate indicators. In the second, a stream of nonnegative unit-mass functionals \(d_t\) describes the state-action marginals. Its source marginal at zero is \(\mu\), and
\[
 d_t(B_Pv)=d_t(v\circ s)-\gamma d_{t+1}(v\circ s)
\]
for every \(v\), with \(s\) the source map. Since \(\gamma>0\), this is just next-state consistency. The return in the code is the infinite series of discounted row expectations. The proof establishes summability, telescoping, and the actual law and return of every stationary deterministic policy used in the necessity argument.

To see how these semantics correspond to ordinary policies, take the joint law of state and action at each time. The tower property gives the stream constraints. Conversely, represent \(d_t\) by its coordinates. Normalize its action weights separately at each state with positive marginal, choosing any available action on zero-mass states. These time-varying decision rules reproduce the marginals by induction. The same argument for an aggregate flow uses a single stationary rule and uniqueness of its discounted state flow, from the contraction of the transposed transition matrix in the one-norm after multiplication by \(\gamma\). Multiple policies with identical marginals have identical expected returns for every edge reward. Thus retaining all maximizing marginals preserves all policy ties. This interpretation uses the usual comparison of decision rules on the same underlying state-action histories.

The declaration **policyGraph** compares the all-kernel, all-start, all-base optimal-stream condition to the graph test. Its right side uses a nonzero null-vector witness after deleting a row, for each deterministic choice. Full column rank before deletion makes that equivalent to the marking rule of §1. **universalSpace** gives the common potential on the unmarked rows. The Lean proof uses row replacement and induction directly. The dimension count, policy-to-marginal interpretation, algorithms, and the experiment and stability theorems are written arguments. They require separate human review.
