# Learning from fully anonymous payments in a continuing Markov decision process

**Independent submission · Human review pending**

**Yes.** Keep a count of how often each state-action pair occurred in a block. Its inner product with the vector of mean rewards predicts the block's total payment. Delays introduce an error at the two ends of the block. The counts also tell the learner when to end a block. With the stopping rule below, only logarithmically many block payments are needed at fixed state and action counts. The leading regret term grows as the square root of elapsed time. A known bound on outstanding payments enters additively.

[Mondal and Aggarwal, TMLR 2023, §§4.2–5](https://arxiv.org/pdf/2305.02527v2#page=9) explain why separate statewise estimation breaks down under full anonymity. We retain the mixture in their Eq. (13) and change the unit of estimation. The question studied here specifies a bounded lag and expected regret for the continuing problem. No restart at a block boundary, no known transition model and no lower bound on visitation frequencies are required.

The count-vector method builds on [Efroni, Merlis and Mannor, §3](https://arxiv.org/pdf/2008.06036v2#page=3), who regress cumulative trajectory rewards on visits, and the aggregate feedback setting of [Cassel et al.](https://proceedings.mlr.press/v235/cassel24a.html). Here the attributable reward of a block is unavailable and the learner controls its length. The policy phases in [RLPA](https://arxiv.org/pdf/1305.1027v2#page=4) use attributed payments. Our planner uses the confidence sets and diameter argument of [UCRL2](https://www.jmlr.org/papers/volume11/jaksch10a/jaksch10a.pdf) for transitions. The extra stopping test links the duration of an uninterrupted run to the uncertainty in its particular mixture of visits.

## 1. Claim

Consider a finite communicating MDP with \(S\) states, \(A\) actions per state and \(K=SA\) pairs. Write \(P_i\) for the transition row and \(r_i\in[0,1]\) for the expected total reward of pair \(i\). Write \(D\) for an upper bound on the diameter measured in transitions, and \(\rho^*\) for optimal average gain. Start at any state. The learner observes states, its own actions and the **scalar** aggregate payment after each action. It knows the state and action alphabets, \(T\ge1\) and a nonnegative integer \(L\) bounding payment lags.

As in the question, each visit at time \(t\) generates a nonnegative vector of payments at lags \(0,\ldots,L\), of total \(R_t\in[0,1]\). Potential vectors are sampled independently across times and pairs, independently of transition randomness. Total reward laws depend on the pair alone. The split over lags can depend on absolute time. Write \(Y_t\) for the sum paid at time \(t\), without any attribution. Regret uses the **generated** totals.

Let \(H=L\). More generally one may use any known nonnegative bound \(H\) on the total outstanding immediately before a round, including the round after the horizon. Define
\[
\begin{aligned}
 z&=\lceil\log_2(8K(T+1)^2)\rceil,\qquad
 M=1+K(2+\lceil\log_2 T\rceil)+K\log_2(1+T/K),\\
 Q&=\sqrt{K+4(\sqrt z+2)^2 M},\qquad
 C=2(\sqrt{S+z}+1).
\end{aligned}
\]

**Theorem.** The learner in §2, without being given \(D\), satisfies
\[
\begin{aligned}
 T\rho^*-\sum_{t=1}^T R_t
 \ \le\ &2Q\sqrt{M(T+MH^2)} + \sqrt{zMT}\\
        &+ D C(1+\sqrt{2})\sqrt{KT}
                  + DM + D\sqrt{2zT}
\end{aligned}
\]
with probability at least \(1-1/(T+1)\). The expectation is bounded by the same right hand side plus one. In particular, hiding only logarithms,
\[
     \mathbb E\,\mathrm{Reg}_T
             \le \widetilde O\!\left(
                 (K+D\sqrt{SK})\sqrt T + H K^{3/2}+ D K
                                 \right).
\]
The exponent in \(T\) is optimal for the general class even for two actions, by the ordinary undelayed stochastic bandit lower bound. We give an elementary version in §6. The examples also force an additive lag term up to constants and truncation at the horizon for fixed dimensions. We make no matching claim for the dependence on state or action counts or for the time needed to plan.

## 2. The learner

A block consists of consecutive visits governed by one deterministic stationary policy. It begins where the preceding block ended. For every completed block \(j\), store its length \(m_j\), vector \(v_j\in\mathbb R^K\) of state-action counts, and scalar \(y_j=\sum_{t\in j}Y_t\). Maintain the positive definite matrix
\[
     V= I+\sum_{j\text{ completed}}\frac{v_jv_j^\top}{m_j+H^2}.
\]
At the beginning of the next block, use the following confidence sets.

* For rewards take all \(u\in[0,1]^K\) satisfying
  \[
       |v_j^\top u-y_j|\le H+\lceil\sqrt{z m_j}\rceil
  \]
  for each completed block.
* For a pair \(i\) with \(N_i>0\) previous visits, let \(\mathcal P_i\) be the probability rows in the \(\ell_1\) ball about its empirical transition row of radius
  \[
              c_i = \min\{2,\,2\lceil\sqrt{(S+z) N_i}\rceil/N_i\}.
  \]
  For \(N_i=0\), take the whole simplex and \(c_i=2\).

**Optimistic planning.** Choose a feasible \(u\) and a solution of
\[
     g+h(s)=\max_{a}\left(u(s,a)+\max_{p\in\mathcal P_{s,a}} p^\top h\right)
\]
that maximize \(g\). Use a greedy action at each state, with associated maximizing row \(p_i\). Keep this policy until the block ends. Use a fixed tie rule and normalize \(h\) to minimum zero. If the reward set is empty, use the all-zero reward vector for planning. Section 3 verifies implementability and shows that neither transitions nor rewards need to be estimated consistently in every direction.

**Stopping.** Immediately after a visit in the block, let \(v\) be the counts so far in this block and \(m\) their sum. End the block when one of the following occurs.

1. Some count \(v_i\) reaches \(n_i=\max(1,N_i)\), computed at the start.
2. The ratio \(v^\top V^{-1}v/(m+H^2)\) reaches or exceeds one.
3. Time \(T\) is reached.

The matrix is unchanged until the boundary. In particular, even if a large payment arrives, the action and stopping rules within a block do not use it. At the boundary update the data and repeat.

## 3. Why optimization over the whole reward vector works

Each transition polytope has finitely many vertices. Treat each pair of an ordinary action and an allowable vertex as an action of an extended finite MDP. The extended model communicates. Indeed each confidence set contains a mixture of its center with a small positive mass at any desired state. With an unseen pair a point mass suffices. Allowing mixtures of vertices therefore gives a finite expected time to any target.

We recall the average-reward argument. Fix \(u\). The discounted optimality equation with discount \(0<\alpha<1\) has a unique solution by contraction. Its value \(V_\alpha\) lies in \([0,(1-\alpha)^{-1}]\). If a target \(s'\) is reachable from \(s\) in mean time at most \(D'\), follow a hitting policy and then an optimal discounted policy. Nonnegative rewards give
\[
   V_\alpha(s')-V_\alpha(s)
   \le \mathbb E[1-\alpha^\tau]\, V_\alpha(s')
   \le \mathbb E[\tau]\le D'.
\]
Apply this with a common finite bound over pairs. Subtract a reference value and let \(\alpha\uparrow1\) along a subsequence on which these differences and the reference value times \(1-\alpha\) converge. The limit solves the equation of §2. Summing its inequalities in expectation along an arbitrary policy and its equalities along a greedy one identifies \(g\) with optimal gain from every initial state. The same argument applies to the true MDP and to any communicating transition model used here.

For fixed transition polytopes, \(g\) is Lipschitz in the reward vector in sup norm, by bounding the change in each finite-horizon total under the same policy. A maximum thus exists over the compact nonempty reward set. Concretely, enumerate choices of a greedy action and vertex at each state. Impose all Bellman inequalities and equality at the chosen vertices, fix \(h\) at one reference state to zero and maximize \(g\) by linear programming for each choice. Shift the selected \(h\) afterward. This is a finite procedure with exact real arithmetic, potentially exponential. Use a fixed enumeration and lexicographic selection among anchored maximizers. The same extended hitting-time argument bounds the span of every feasible bias, so these sets are compact. This choice is measurable, for instance by enumerating the finitely many candidate LP vertices for the fixed count data and breaking ties in a fixed order. The planner selects a **single** reward vector for all states, which matters for using the past block constraints.

When the true transition rows and mean rewards are feasible, \(g\ge\rho^*\) by using them in the optimization. For **any** solution selected in that event,
\[
                  P_i^\top h-h(s)\le g-u_i\le 1.
\]
Start at a minimizer of \(h\) and use a true hitting policy aimed at a maximizer. Sum to the hitting time truncated at a deterministic bound and take limits. Since \(h\) is bounded for this finite problem, the span is at most \(D\). An infimum over hitting policies suffices. The algorithm itself never needs this numerical bound.

## 4. Counting blocks and controlling aggregate error

**Boundary identity.** Let \(O_t\) be the sum of unpaid components generated before \(t\), just before payments at \(t\). There are at most \(L\) contributing times, each accounting for at most one. Thus \(0\le O_t\le H\) for \(H=L\), also true by hypothesis with the more general choice. For a block \([a,b)\), conservation gives
\[
        y_j-\sum_{t=a}^{b-1}R_t=O_a-O_b,\qquad
        \left|y_j-\sum_{t=a}^{b-1}R_t\right|\le H.
\]
Only the net difference matters. In particular the error bound does not grow with the length of the block.

**Number of blocks.** A count stop doubles a cumulative count except for an initial visit. Charge ties only once. There are at most \(K(2+\lceil\log_2 T\rceil)\) such stops. Put \(x_j=v_j/\sqrt{m_j+H^2}\) and \(V_j=I+\sum_{\ell<j}x_\ell x_\ell^\top\). The determinant ratio is \(1+x_j^\top V_j^{-1} x_j\) by the rank-one determinant identity. It is always at least one and at least two for a matrix stop. Moreover
\[
      \sum_j\|x_j\|_2^2\le\sum_j m_j=T,
      \qquad \det V_{\rm end}\le (1+T/K)^K
\]
by the arithmetic-geometric mean inequality on eigenvalues. Including a possible final block stopped only by the horizon gives at most \(M\) blocks.

**Overshoot.** Write \(\|w\|_B=\sqrt{w^\top Bw}\). Just before a block's last visit, the count vector \(v^-\) has \(\|v^-\|_{V_j^{-1}}\le\sqrt{m_j-1+H^2}\), including a first visit from zero. Each visit adds a unit vector of norm at most one since \(V_j\succeq I\). Therefore
\[
          \|v_j\|_{V_j^{-1}}\le 2\sqrt{m_j+H^2}.
\]
This check is needed even when another stopping test fires. A previously unseen combination of common pairs can have a large uncertainty despite small marginal uncertainties.

**Block concentration.** Condition on all generated rewards and observed data before this block, then on just its state path through the terminal successor. Do not condition on the next policy choice or any later states. Decisions within the block, including where it ends, use only this path and the previously fixed data. Conditional on these, the newly generated totals have independent laws with the stated means. Hoeffding's inequality yields
\[
         \left|\sum_{t\in j}R_t-v_j^\top r\right|\le\sqrt{z m_j}
\]
except with conditional probability at most \(2e^{-2z}\). Union bound over at most \(T\) block starts by ordinal number. The boundary identity puts \(r\) in every reward set on this event. This conditioning does not posit independence of the **payments** between blocks.

**Combining the observations.** If \(u_j\) is the selected vector, put \(w=u_j-r\). The box bound gives \(\|w\|_2^2\le K\). For any prior block \(\ell\), both vectors satisfy the same constraint, so
\[
      |x_\ell^\top w|
       \le 2(H+\lceil\sqrt{z m_\ell}\rceil)/\sqrt{m_\ell+H^2}
       \le 2(\sqrt z+2).
\]
Consequently \(\|w\|_{V_j}\le Q\). Cauchy–Schwarz in the matrix norm and then across blocks gives
\[
       \sum_j |v_j^\top(u_j-r)|
       \le 2 Q\sum_j\sqrt{m_j+H^2}
       \le 2 Q\sqrt{M(T+MH^2)}.
\]
This controls the reward error in precisely the combinations in which the policies incurred it. Two different rewards that predict all these totals equally well need never be distinguished.

## 5. Adding the cost of controlling the states

For any pair and fixed number \(n\le T\) of visits, use the first \(n\) draws from its pre-generated transition tape. The \(\ell_1\) error is twice the maximum one-sided discrepancy over subsets of successor states. Hoeffding and a union bound give failure probability at most \(2^S e^{-2(S+z)}\le e^{-2z}\) for the stated radius. When the cap of two applies, coverage is deterministic. Take a union over all \(KT\) choices of pair and positive count. This proves simultaneous coverage including at the adaptive starts.

Work on the two coverage events, and write \(h_j\) for the selected bias in block \(j\). At each visit to \(i=(s_t,a_t)\), optimism and greedy equality give
\[
   \rho^*-r_i\le u_{j,i}-r_i +
      (p_i-P_i)^\top h_j + P_i^\top h_j-h_j(s_t).
\]
The middle term is at most \(D c_i\), using half the span times the distance between rows with a common center. Here \(c_i\le C/\sqrt{n_i}\).

For each count \(v_{j,i}\le n_i\), rationalizing a difference of square roots gives
\[
  v_{j,i}/\sqrt{n_i}\le (1+\sqrt2)
                   \bigl(\sqrt{N_i+v_{j,i}}-\sqrt{N_i}\bigr).
\]
Telescope over blocks and sum across pairs by Cauchy–Schwarz. The resulting bound is \((1+\sqrt2)\sqrt{KT}\).

For the last term insert \(h_j(s_{t+1})\). Observed differences telescope to at most \(D\) per block. The remaining differences are centered conditionally on the past and have absolute value at most \(D\) on the coverage event. Form them everywhere with the normalized vector clipped to \([0,D]\). The differences using clipped vectors are martingale differences for every history and agree with the desired terms under coverage. Azuma bounds their sum by \(D\sqrt{2zT}\) except with probability \(e^{-z}\), with the zero-span case immediate.

The block concentration event also bounds the sum of conditional means minus generated totals by \(\sqrt{zMT}\). Add the aggregate reward estimate in §4. The three failure probabilities sum to at most
\[
        (2T+KT)e^{-2z}+e^{-z}\le 1/(T+1).
\]
This gives the displayed bound. On failure regret is at most \(T\), proving the expectation statement. For the rate use \(M=O(K\log(2T))\) and \(\sqrt{T+MH^2}\le\sqrt{T}+H\sqrt M\). ∎

## 6. Two costs that no learner can avoid

Use one state and two actions. For the first example both actions initially pay independent fair Bernoulli rewards immediately. Take the action \(i\) with expected count at most \(T/2\) under this reference experiment. In the other environment change just its mean by \(+\epsilon\), where \(\epsilon=1/(4\sqrt T)\). The relative entropy from the reference transcript to the changed transcript is at most
\[
       \tfrac T2\left(-\tfrac12\log(1-4\epsilon^2)\right)
       \le \tfrac T4\frac{4\epsilon^2}{1-4\epsilon^2}\le 1/12.
\]
Indeed the action kernels are identical on the same histories and only rewards on visits to \(i\) contribute. Pinsker's inequality gives total variation below \(1/4\). The expected count fraction of \(i\), in \([0,1]\), is therefore at most \(3/4\) under the changed law. The expected regret is at least \(\sqrt T/16\).

For the second example all payments arrive at lag \(L\). The first \(\min(L,T)\) decisions are made with identical zero feedback whichever action is optimal. Make the less frequently selected action in expectation over these decisions pay one and the other zero. The expected regret is at least \(\min(L,T)/2\), since later regret is nonnegative in this deterministic instance.

These examples give a constant times \(\min(T,\sqrt T+L)\) in the worst case. Thus at fixed state and action counts allowing this class, the square-root and additive lag terms have separate witnesses. A one-state process embeds in larger communicating examples, for instance by making the next state independent of actions and rewards, provided the diameter allowance admits that state process.

## 7. Extensions and limits

**Unbounded lags with bounded weighted tails.** The block proof only used a bound on \(O_t\). For example take instead the paper's displayed Assumption 2, with parameter \(d\ge1\). For each potential vector, the tail at lag \(h\ge1\) is nonincreasing in \(h\), so it is at most \(d/h\) by that assumption. At each boundary there is at most one past generation time of each age. Hence \(H=\lceil d(1+\log T)\rceil\) suffices. This extension retains independent reward vectors and independent transition noise. It requires no identification of draws at distinct absolute times.

**Unknown fixed lag.** For a time-exponent guarantee without a supplied \(L\), run the learner with \(H=\lceil\sqrt T\rceil\). When \(L\le H\) the bound applies directly. Otherwise \(T\le L\sqrt T\). Thus even without a lag input the exponent is still one half for fixed finite lags, with worse dependence on the class parameters. No adaptation to the sharper additive lag rate is asserted.

**What the conclusion buys.** At fixed dimension the design uses only \(O(\log T)\) separate scalar reward sums. All state transitions are still observed. The number of reward measurements can be small because their precision improves as the block length grows. A change to a model with reward-dependent transitions would invalidate the path-conditioning argument as written. The optimization over Bellman inequalities can also be expensive. The result establishes statistical learnability under the stated observation model.
