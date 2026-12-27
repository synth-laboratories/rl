# The price of a revealing action in a feedback graph

## 1. Two quantifiers and a fixed-graph answer

Let $G$ be fixed, known, undirected, with a loop at each of its $K\ge 2$ vertices. An action costs its own loss and reveals the losses in its closed neighborhood. For an arbitrary positive integer $T$ we study
\[
 R(G,T)=\inf_{\pi}\sup_{\ell_{1:T}\in[0,1]^{K\times T}}
 \mathbb E_\pi\left[\sum_t\ell_t(I_t)-\min_v\sum_t\ell_t(v)\right].
\]
Losses are oblivious. Write $\alpha$ for the independence number, ignoring loops. All logs below are natural.

**The worst graph.** For every $2\le\alpha\le K$,
\[
 \max_{|G|=K,\ \alpha(G)=\alpha}R(G,T)
 \asymp \min\{T,\sqrt{T\alpha(1+\log(K/\alpha))}\}.                 \tag{1}
\]
The logarithm in the **upper** bound is the right one here. Credit for the rate goes to earlier work. Eldowa, Esposito, Cesari and Cesa-Bianchi [1, Theorem 1, §6 and Appendix E] give the upper bound and explicitly point out the matching consequence of Chen, He and Zhang [2, Theorem 1.4] for balanced disjoint cliques. The lower construction in [1, §5] itself varies the graph. It cannot be applied to every fixed graph. We give a separate proof of (1), including the cap, all integer horizons and divisibility.

**A specified graph.** Neither proposed expression serves as a two-sided law for every fixed $G$, even as a large-horizon statement. The difference grows without bound at the same $(K,\alpha,T)$. This is already implied by unbalanced cliques [1, Appendix E and 2]. We address the further graph-specific question in [1, p. 24]. The problem is particularly acute when paying for an action outside a set of contenders obtains information about many of them at once [3]. Which logarithm survives that option?

We give a concave maximization with a horizon-dependent right hand side. It yields, up to universal constants,

* the rate on every forest at **every** horizon, more generally on graphs of bounded degeneracy with constants depending only on that bound,
* the rate for arbitrary bipartite graphs (after deleting loops) once the reciprocal error scale defined below reaches $\log K$, with no degree restriction,
* the all-horizon rate on arbitrary disjoint unions of stars of cliques, including the individual logarithms on both sides of the transition.

The actual sufficient conditions are more general. They apply to dense graphs with overlapping neighborhoods as well. For unrestricted graphs the theorem gives bounds. We do not obtain a constant-factor characterization of all of them. We use the same regularizer for paid observations and for information that is obtained in the course of competing. For the converse we use one independent, finite likelihood ratio per candidate, including on paths where the learner never observes it. This lets us control an adaptively selected sensor without a union bound over action sequences.

## 2. The program

Partition $V$ into $b$ nonempty classes. Within each class $U$ the induced graph must be a disjoint union of cliques $\mathcal C_U$, singletons allowed. Across classes all edges are arbitrary. The partition is an input to the bounds. For $s\notin U$ put $A_s=N(s)\cap U$. For $L\ge1$ set
\[
 \begin{split}
 f(x)&=(1+x)\log(1+x)-x\log x,\qquad f(0)=0,\\
 D_U(L)&=\max_{d\ge0}\ \sum_{i\in U}f(d_i),\\
 &\quad\sum_{i\in C}d_i\le1\quad(C\in\mathcal C_U),\qquad
 \sum_{i\in A_s}d_i\le L\quad(s\notin U),\\
 D(L)&=\max_U D_U(L).
 \end{split}                                                       \tag{2}
\]
The external constraints are looser because we can make the learner pay a constant gap for external actions. The internal constraints have price one. If some external rows are empty, simply omit them. The objective is strictly concave, every maximizer for a class is positive in every coordinate, and $d_i\le1$. Indeed the feasible set is compact with a strictly positive, strictly feasible vector. Moving towards it from a zero coordinate gives infinite right derivative, and other positive coordinates have finite derivatives.

Let $L$ be the **largest** dyadic number $1,2,4,\ldots$ for which
\[
                          T/L^2\ \ge\ D(L).                         \tag{3}
\]
If there is none set $L=1$. Write $\epsilon=1/L$. The prescription terminates, since $D(L)\ge f(1)$ by using a single vertex. By scaling feasible vectors by $1/2$ and concavity,
\[
 D(L)\le D(2L)\le 2D(L),\qquad T\epsilon^2<8D(L).
                                                                    \tag{4}
\]
For $L>1$ we also have $D(L)\le T\epsilon^2$. These discrete comparisons avoid any implicit regularity assumption on the graph as $T$ changes.

**Theorem.** There are absolute constants $c,C>0$ such that
\[
               c\,T\epsilon/\sqrt h\ \le\ R(G,T)\
               \le\ \min\{T,C\sqrt b\,T\epsilon\}.                  \tag{5}
\]
Take any class attaining $D(L)$. Each of the following is a valid choice of $h$ for that class.

1. $h=\max(1,(\log K)/L)$. Only the number of distinct nonempty external rows is relevant here. One can replace $K$ in this choice by that number increased to at least one.
2. Any $h\ge1$ with the following property. Retain just the distinct inclusion-maximal nonempty external rows. In each retained row one may mark at most $hL$ entries. Each column must occur **unmarked** in at most $hL$ retained rows. One may mark nothing. With no rows take $h=1$.

In particular, within one graph the reciprocal scale can rise through a very broad range of external neighborhood sizes. No condition on the number of different clique sizes is needed.

## 3. How to spend the exploration mass

We first prove the upper bound. Let $L>1$ since otherwise the trivial bound suffices. For each class take its maximizer in (2), and put
\[
 r_i=f'(d_i)=\log(1+1/d_i),\qquad
 W_U=\sum_{i\in U}d_i r_i,\qquad A=\sum_U D_U(L).
\]
Since $f(d)=d\log(1+1/d)+\log(1+d)$, $r_i\ge\log 2>1/2$, we have
\[
                    W_U\le D_U(L)\le 3W_U.                         \tag{6}
\]
The first-order condition says that $d$ maximizes $\sum r_i x_i$ on the same polytope. By ordinary linear programming duality there are nonnegative prices $u_C,z_{Us}$ for the internal and external rows, with
\[
 r_i=u_{C(i)}+\sum_{s\notin U:\ i\in A_s}z_{Us},\qquad
 \sum_{C\in\mathcal C_U}u_C+L\sum_{s\notin U}z_{Us}=W_U.               \tag{7}
\]
We used strict positivity for equality in every dual coordinate. Here $C(i)$ is the internal clique of $i$.

Force action $s$ with unconditional probability $\sum_{U:s\notin U}z_{Us}/A$. The total forced mass is at most $1/L=\epsilon\le1/2$. With the remaining probability play from the current distribution $p$ of a regularized leader. Let $q_i$ denote the actual conditional probability of observing $i$, and $P_C=\sum_{i\in C}p_i$. Then
\[
 q_i\ge \tfrac12 P_{C(i)}+(r_i-u_{C(i)})/A.
\]
The two terms come from disjoint parts of the sampling rule. Put $\beta_i=r_i/A$. The estimate $g_i=\ell(i)\mathbf1_{\{i\text{ observed}\}}/q_i$ is conditionally unbiased, nonnegative, with second moment at most $1/q_i$. At an interior $p$,
\[
 \sum_i\frac{p_i(p_i+\beta_i)}{q_i}
 \le 2\sum_i p_i+\sum_i p_i+
          2\sum_C\frac{u_C}A\sum_{i\in C}\frac{p_i}{P_C}\le 5.        \tag{8}
\]
All of these terms are unconditional on which branch of the sampling rule is used at the current round. No independence among observations on the same round is required.

### A single regularizer

Use FTRL on the simplex with
\[
 F(p)=-\sum_i f(p_i/\beta_i),\qquad
 p_t=\arg\min_p\left\{F(p)+\eta\left\langle p,\sum_{j<t}g_j\right\rangle\right\}.
\]
The infinite inward slope ensures interiority by the same segment argument as in (2). The minimizer is unique. At $x>0$ the second derivative of the $i$th summand is $1/[x(x+\beta_i)]$. Tangency at $d_i$ in the argument of $f$ gives
\[
 f(x/\beta_i)\le \log(1+d_i)+Ax.
\]
Consequently $-2A\le F\le0$ on the simplex.

For completeness, let $D_F(y,p)$ be $F(y)-F(p)-\langle\nabla F(p),y-p\rangle$. The increase in the minimized objective at step $t$ is exactly $\eta\langle p_{t+1},g_t\rangle+D_F(p_{t+1},p_t)$ by first-order optimality on the simplex. Summing and comparing the final objective with any vertex $e_i$ gives the bound
\[
 \sum_t\langle p_t-e_i,g_t\rangle
 \le 2A/\eta+\sum_t\sup_y
 \{\langle p_t-y,g_t\rangle-D_F(y,p_t)/\eta\}.                      \tag{9}
\]
For $y_i>p_i$ the coordinate contribution is nonpositive. For $y_i\le p_i$, curvature on the interval is at least $1/[p_i(p_i+\beta_i)]$, with the endpoint obtained by continuity. Completing the square bounds the summand inside the supremum by $\eta\sum_i p_i(p_i+\beta_i)g_i^2/2$. In particular we need no upper bound on a realized importance weight. Take expectations, pay $\epsilon T$ for the sampling change and set $\eta=\sqrt{A/T}$. Using (8) gives at most
\[
 \epsilon T+(9/2)\sqrt{AT}\le(1+(9/2)\sqrt b)\epsilon T.
\]
The comparator can be fixed to the best action of the given oblivious sequence.

## 4. A converse for overlapping observation sets

Fix the maximizing class $U$, use its optimizer in (2), and abbreviate $W=W_U$, $w_i=d_i r_i$. We have $T\epsilon^2<24W$. If $W<4$, even full information costs at least $\sqrt T/(2\sqrt3)$. Indeed give two actions complementary fair coin losses and the rest loss one. The absolute sum of $T$ independent random signs has expectation at least $\sqrt{T/3}$ by Hölder interpolation of the second and fourth moments $T$ and $3T^2-2T$. This proves the required bound in that case. Assume $W\ge4$ henceforth.

Under the null the candidates $i\in U$ have independent fair Bernoulli losses, fresh each round. All external actions have constant loss one. Write $N_i$ for the number of plays of action $i$, $H$ for the total external plays. If $\mathbb E_0H\ge T/L$, comparison against one candidate proves the result. Otherwise fix
\[
 a=1/1024,\qquad \delta=\frac{\epsilon}{4096\sqrt h},\qquad
 n_i=\left\lfloor \frac{a r_i}{\delta^2}\right\rfloor.
\]
Then
\[
 \frac{a r_i}{2\delta^2}\le n_i\le\frac{a r_i}{\delta^2}.            \tag{10}
\]
In alternative $i$ only candidate $i$ is changed, to independent Bernoulli losses with mean $1/2-\delta$. We compare with action $i$, whether or not it wins in hindsight. We shall bound the average fraction of plays of $i$ under its alternative with weights $w_i/W$.

### Unused coins and independent likelihoods

Pre-generate the null as an independent stream for each candidate, read in **observation** order, independently of policy randomness. This induces the same feedback law because actions are selected before each fresh loss vector. The same representation works under each alternative. If a cap exceeds $T$, generate the extra unused coins too. Let $Y_i$ be the product on the first $n_i$ coins in stream $i$ of $1+2\delta$ for zero, $1-2\delta$ for one. These variables are independent, although action counts depend on the streams. They satisfy
\[
 \mathbb E_0Y_i=1,\qquad v_i=\mathbb E_0(Y_i-1)^2
  =(1+4\delta^2)^{n_i}-1\le (1+1/d_i)^{4a}-1.
\]
In particular
\[
 d_i v_i\le4a,\qquad d_i r_i v_i\le16a.                            \tag{11}
\]
For the first inequality use the tangent at one of the power $4a$. For the second use the tangent of the power $8a$ at one applied to $\sqrt{1+1/d_i}$. Its increment is at most $8a/\sqrt{d_i}$, while $r_i\le2\log(1+1/\sqrt{d_i})\le 2/\sqrt{d_i}$.

Weighting the full null by $Y_i$ gives exactly a law with the first $n_i$ observations of $i$ changed, and subsequent observations fair. Let $V_i$ be the number of plays that observe $i$. Couple this law to the true alternative up to the cap. In particular the event of reaching $n_i$ observations has equal probability under both, and for $X_i=N_i/T$ we have
\[
 \mathbb E_i X_i\le \mathbb E_0[Y_i X_i]
                +\mathbb E_0[Y_i\mathbf1_{\{V_i\ge n_i\}}].        \tag{12}
\]
This only uses feedback distributions. The actual alternatives used for the regret comparison are oblivious product distributions.

Since $\sum_{i\in U}X_i^2\le1$ and $w_i\le1$, the weighted average of the first term in (12) is at most
\[
 \frac1W+\frac1W\sqrt{\sum_i w_i^2 v_i}
 \le\frac14+\sqrt{16a/W}\le5/16.                                   \tag{13}
\]
It remains to price the second term without charging disproportionately for wide external neighborhoods.

### A row estimate

Group the plays of a clique into one internal row, observed set $C$, cost $c_s=1$. Group the external actions according to their external rows, with $c_s=L$. For the second choice of $h$, map each nonempty external row to a retained superset, using the actual plays for its count. Ignore rows observing no candidates. This gives a pathwise upper bound on exposures and does not alter the information received by the policy. Denote the rows by $B_s$, their counts by $M_s$. Thus
\[
 V_i\le\sum_{s:i\in B_s}M_s,\qquad
 \sum_{i\in B_s}d_i\le c_s,\qquad
 \mathbb E_0\sum_s c_s M_s\le 2T.
\]
Take arbitrary subsets $J_s\subseteq B_s$. Suppose $\sum_{s:i\in J_s}1/c_s\le 1+h$ for every $i$. We claim
\[
 \sum_s\sum_{i\in J_s} d_i\,\mathbb E_0[Y_i\min(M_s,n_i)]
 \le 2T+\sqrt{2T\,(1+h)\,4a^2W/\delta^2}.                          \tag{14}
\]
The contribution of replacing $Y_i$ by one is bounded by $2T$. For the centered terms write the capped count as a sum over $1\le k\le T$ of $\mathbf1_{\{M_s\ge k\}}\mathbf1_{\{n_i\ge k\}}$. Apply Cauchy–Schwarz in $(s,k,\text{outcome})$ to the two factors
\[
 \sqrt{c_s}\mathbf1_{\{M_s\ge k\}},\qquad
 \frac1{\sqrt{c_s}}\sum_{i\in J_s:\ n_i\ge k}d_i(Y_i-1).
\]
The first squared norm is at most $2T$. The second is at most
\[
 \sum_i n_i d_i^2 v_i\sum_{s:i\in J_s}1/c_s
 \le (1+h)\,4a^2 W/\delta^2
\]
by independence, centering, (10) and (11). This bound is valid even for a count selected to maximize a likelihood fluctuation.

### The remaining readings

Put $Y'_i=\min(Y_i,32/d_i)$. The cost of discarding this tail in the weighted average of the second term in (12) is at most $1/16$, because
\[
 \mathbb E_0(Y_i-Y'_i)\le d_i\mathbb E_0Y_i^2/32\le(1+4a)/32.
\]
If $V_i\ge n_i$, then $\sum_{s:i\in B_s}\min(M_s,n_i)\ge n_i$. By (10) the remaining average is at most
\[
 \frac{2\delta^2}{aW}
 \sum_s\sum_{i\in B_s} d_i\mathbb E_0[Y'_i\min(M_s,n_i)].           \tag{15}
\]
For the marking condition take every internal entry and the unmarked external entries in (14). Its hypotheses hold. On the marked entries $d_iY'_i\le32$ deterministically, so their contribution inside (15), before its prefactor, is at most $32hL\mathbb E_0 H\le32hT$.

For the logarithmic choice of $h$ take just the internal entries in (14). On an external row put $Z_s=\sum_{i\in B_s}d_iY'_i$. For $0\le x\le1$, $\exp(x)\le1+2x$. By independence and the row constraint,
\[
 \mathbb E_0\exp(Z_s/32)\le\exp(2L/32).
\]
With $m$ distinct nonempty external rows, $h L\ge\log(\max(1,m))$. Taking a maximum over the rows, or zero for an empty family, gives
\[
 \mathbb E_0\left(\max_s Z_s-34hL\right)_+
 \le32m\exp((2L-34hL)/32)\le32,
\]
using $x_+\le32\exp(x/32)$. External plays therefore contribute at most $34hL\mathbb E_0H+32T\le66hT$ before the prefactor. The term $32T$ uses $H\le T$ pointwise. An independence assumption between the choice to explore and the row likelihoods here would be invalid.

Combining the cases, (15) is bounded by
\[
 \frac{2\delta^2}{aW}
 \left(68hT+\sqrt{2T(1+h)4a^2W/\delta^2}\right)
 \le\frac{3264}{16384}+\frac{8\sqrt{24}}{4096}<1/4.                \tag{16}
\]
By (12) and (13) the average fraction of plays of the changed action is at most $5/16+1/16+1/4=5/8$. Thus at least one alternative costs expected regret at least $3\delta T/8$. Since this is an average over oblivious sequences, taking a supremum over deterministic loss sequences can only increase it. This proves (5), for example with $c=1/16384$ and $C=6$.

## 5. Consequences of the program

### Sparse graphs and long horizons

If the graph without loops is $k$-degenerate, repeatedly remove a vertex of current degree at most $k$, orienting its edges forward to remaining vertices. Color in reverse order with at most $k+1$ colors. In each color class use singleton cliques. In an external row mark edges directed from the external vertex into the class. At most $k$ are marked. A candidate can occur unmarked in at most $k$ rows, by its own outdegree. Choose one actual representative for each retained row. Hence $b\le k+1$ and $h=\max(1,k/L)$ work. This includes forests with $b\le2$ and $h=1$. A single isolated class also causes no difficulty. More generally, if the vertices can be partitioned into a bounded number of induced unions of cliques, the logarithmic test alone suffices once $L\ge\log K$. For example $T\ge8K\max(1,\log K)^2$ suffices, by taking the smallest dyadic at least $\max(1,\log K)$ and using $D\le2K$. The actual test can be much earlier.

### A collection of stars of cliques

Component $g$ has a hub and $k_g\ge1$ disjoint cliques of sizes $m_{gj}\ge1$. Connect the hub to every other vertex of this component and add no other cross edges. Put the hubs in one class and their ordinary vertices in another. No column belongs to more than one external row for the ordinary class. The same holds for the hub class after duplicates are removed. Thus $h=1$ at every horizon. The hub class has value $f(1)$ times the number of components and is dominated by the ordinary class (take just one ordinary vertex per component). The ordinary objective separates over components, with component value
\[
 D_g(L)=\sum_j m_{gj} f\!\left(\min\{1/m_{gj},\lambda_g\}\right).    \tag{17}
\]
For $L\ge k_g$ take $\lambda_g=1$. Otherwise $\lambda_g$ solves $\sum_j\min(1,m_{gj}\lambda_g)=L$. Indeed symmetry averages within each clique, and shifting mass from a larger unsaturated coordinate to a smaller unsaturated one increases the objective. Equivalently apply $f'$ with a common multiplier on the component constraint and a nonnegative additional multiplier on each saturated clique.

For ordinary stars with $s_g$ singleton leaves, (17) yields
\[
 D(L)\asymp\sum_g L\log(1+s_g/L).
\]
Here and below all comparisons are uniform. For $s_g\ge L$ use (6) with $d_i=L/s_g$. For $s_g<L$ both terms are comparable to $s_g$. In particular a **single star** of $s\ge2$ leaves has rate
\[
 R\asymp\min\left\{T,\sqrt{sT},
        T^{2/3}\left[1+\log_+(s/T^{1/3})\right]^{1/3}\right\}.        \tag{18}
\]
To see the transition, use the increasing function $x^3\log(1+s/x)$, which grows by a factor between $u^2$ and $u^3$ on multiplying $x$ by $u\ge1$ (by concavity of the log). Its positive solution of $x^3\log(1+s/x)=T$, increased to at least one, is comparable to $L$ by (3)–(4). If $s\le T^{1/3}$ substitute $x=\sqrt{T/s}\ge s$. If $s>T^{1/3}$ put $y=s/T^{1/3}$ and substitute $x=(T/(1+\log y))^{1/3}$. Then $\log(1+y(1+\log y)^{1/3})\asymp1+\log y$. Also $1+\log y\le y^{3/2}$ for $y\ge1$, proving the minimum form. The transition at $T$ of order $s^3$ and the power $T^{2/3}$ are familiar from the revealing-action examples of [3, §5.2], which give rates up to logarithmic factors. Formula (18) retains the logarithm even when $s/T^{1/3}$ grows slowly.

### The worst graph and an obstruction to a fixed logarithm

For disjoint cliques of sizes $m_j$ use one class. There are no external constraints. By symmetry,
\[
 D=\sum_j m_j f(1/m_j)\asymp\sum_j\log(1+m_j).
\]
Thus (5) gives $\min(T,\sqrt{TD})$ up to absolute factors. For balanced sizes $\lfloor K/\alpha\rfloor$ and $\lceil K/\alpha\rceil$ summing to $K$ across $\alpha$ cliques, this proves the lower bound of (1) since $\lfloor K/\alpha\rfloor\ge K/(2\alpha)$. With one clique of size $K-\alpha+1$ and all other cliques singleton, $D\asymp\alpha+\log K$. Taking $K=n^2,\ \alpha=n,\ T=K^2$ exhibits a ratio of order $\sqrt{\log n}$ at identical summary parameters.

Here is also a direct universal upper bound. Use the same leader, with $\beta_i=1/\alpha$ for all $i$ and no forced exploration. Concavity gives range at most
\[
 K f(\alpha/K)\le\alpha[1+\log(1+K/\alpha)].
\]
To bound the second moments, assign independent exponential clocks of rates $p_i$ to vertices. Each vertex is the earliest in its closed neighborhood with probability $p_i/q_i$, by integrating the exponential densities. The local winners form an independent set, so $\sum_i p_i/q_i\le\alpha$. As $q_i\ge p_i$, the sum in (8) is at most two. Now use (9) with the displayed range in place of $2A$, optimizing the learning rate, and cap by $T$. This completes the proof of (1).

## References and limits

1. K. Eldowa, E. Esposito, T. Cesari and N. Cesa-Bianchi, [On the Minimax Regret for Online Learning with Feedback Graphs](https://arxiv.org/pdf/2305.15383v2#page=10), especially [Appendix E](https://arxiv.org/pdf/2305.15383v2#page=23).
2. H. Chen, Y. He and C. Zhang, [On Interpolating Experts and Multi-Armed Bandits](https://proceedings.mlr.press/v235/chen24p.html), ICML 2024, Theorems 1.1, 1.4, 1.6 and Corollary 1.5. In particular, their Theorem 1.4 is stated for sufficiently large horizons.
3. T. Kocák and A. Carpentier, [Online Learning with Feedback Graphs: The True Shape of Regret](https://proceedings.mlr.press/v202/kocak23a/kocak23a.pdf#page=8), ICML 2023, Theorems 3.1 and 4.4 and Examples 1–3. Their results apply more broadly to directed graphs with self-loops. The comparison here is to the order up to logarithmic terms. We use undirected stars throughout.
4. N. Alon, N. Cesa-Bianchi, O. Dekel and T. Koren, [Online Learning with Feedback Graphs: Beyond Bandits](https://proceedings.mlr.press/v40/Alon15.pdf#page=3), COLT 2015, for the distinction among feedback regimes.

The bound depends on the supplied partition, and can lose both through the number of classes and through the cost of selecting a highly overlapping external row. We make no optimal partition or computational bit-complexity claim. The proof concerns the specified fixed, looped graph and expected regret. It does not claim a graph-specific law for a changing graph sequence or a simultaneous high-probability guarantee.
