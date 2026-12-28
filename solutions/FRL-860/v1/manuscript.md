# Delayed rewards can hide a better action for exponentially long

**Independent research proposal · Human review pending**

**Yes.** Under the average-reward planning requirement in Equation (7) alone, a permitted planner can have linear regret on one fixed communicating instance. This failure is not specific to delayed feedback. **No** for the statewise greedy extended value iteration described in the appendix, with the execution conventions below. For fixed parameters, its worst-case expected regret has order \(\sqrt{T\log T}\) when there are at least two actions. Both conclusions use \(\delta_T=1/T\). The distinction is whether the planner must justify each action, including the actions in states that its optimistic model treats as transient.

The sublinear rate can be misleading at moderate horizons. With just two actions and deterministic rewards there are horizons exponential in the true delay for which the agent loses a constant fraction of the horizon. We also exhibit a failed planning call under a bounded-reward interpretation. A failed call has no numerical regret in the absence of a rule for continuing.

The question is from [Mondal and Aggarwal, TMLR 2023, §4.2, p. 9](https://arxiv.org/pdf/2305.02527v2#page=9). They ask how an incorrect estimate changes the regret bound. They explain overestimation and identify the failure of their confidence argument under underestimation. Our main tool is an exchangeability argument for completed excursions within actual stopping epochs. The argument uses information about which state generated a payment, as the paper requires.

## 1. Conventions and quantitative answer

Use the finite communicating average-reward MDP in the paper, with \(S\) states, \(A\) actions, \(K=SA\) and a finite upper bound \(D\ge1\) on the hitting-time diameter. The one-state specialization is included. Use the usual causal MDP interpretation. Given the observed history (including feedback and learner randomization) and chosen action, the next state has the specified row. The new reward total has the stated conditional mean given this information **and** the past generated totals. This specifies the filtration conventions used in the proof. Independence among potential rewards alone would not specify their joint law with transitions. One may take independent streams of transitions and reward vectors at each pair. No independence between the components of a single reward vector is required.

The vector generated in round \(t\) is nonnegative with total at most one and mean total \(r(s_t,a_t)\). Its component at lag \(j\ge0\) is paid at \(t+j\). Observations are aggregate payments by **origin state**. Regret is \(T\rho^*\) minus the sum of **generated totals** through \(T\), including components paid later. Retain Assumptions 1 and 2, in particular
\[
    \sum_{h\ge0}\max_{s,a}\sum_{j\ge h}r_{t,j}(s,a)\le d
       \qquad\text{almost surely for each }t.
\]
Increase the valid bound to at least one if needed. Natural logarithms are used unless marked otherwise.

We specify the conventions for two discrepancies in the displayed algorithms. In Algorithm 1, line 7, use the indicator of a visit in \([t_j,t_{j+1})\) for the payments in that same epoch, as in line 10, the definition following Assumption 2 and Eq. (28). The printed line 7 instead refers to the preceding interval, including time zero. In Algorithm 2 stop when the span of the update is below the tolerance as in Eq. (14), with greedy action given by Eq. (15). The printed while inequality would run no iterations at initialization. Our result is for the mathematical update specified by the surrounding text and equations.

At the start \(t\) of an epoch, write \(N_i\) for all previous visits to pair \(i\), \(n_i=\max(1,N_i)\) and \(E_i\) for the number of prior epochs containing it. Write \(\hat r_i\) for the sum of payments from that origin state over those epochs divided by \(n_i\). The algorithm uses \(0<\delta\le1/4\) and any fixed \(\widehat d\ge0\), with scores and transition balls
\[
 U_i=\hat r_i+\sqrt{7\log(2Kt/\delta)/(2n_i)}+\widehat d E_i/n_i,
 \qquad \|q-\hat P_i\|_1\le\sqrt{14S\log(2At/\delta)/n_i}.
\]
The transition center is the empirical row (zero for an unseen pair). The scores above are uncapped as in Eq. (15). Extended value iteration (EVI) returns a deterministic stationary policy greedy for these scores and optimistic rows with residual span at most \(1/\sqrt t\). Keep it until taking the next action would exceed its pair's epoch cap \(n_i\), as in line 18. The state just reached belongs to the next epoch if a new choice is required. The prose on page 6 can sound like stopping immediately on reaching a count. Section 3 uses the displayed pre-action loop at line 18. The regret bounds hold for all adapted choices of greedy ties at epoch boundaries.

**Theorem 1.** Put
\[
\begin{aligned}
 c &= \sqrt{7/2}-\sqrt2,\qquad M=K(11+\lceil\log_2 d\rceil),\\
 C &= 2d\big((e-1)M+\log(4K/\delta)\big),\qquad
 T_*= \lceil\exp(C/c^2)\rceil,\\
 L &= \log(2KT/\delta),\qquad m=1+K(2+\lceil\log_2 T\rceil),\\
 W &= \widehat d+d(1+\log T),\qquad
 B=D(2+\sqrt{7L/2}+W).
\end{aligned}
\]
For \(T\ge1\), with probability at least \(1-\delta\),
\[
\begin{aligned}
 \mathrm{Reg}_T\le{}&2T_*+K\\
 &+(1+(\sqrt{7/2}+\sqrt2)\sqrt L+B\sqrt{14SL})(1+\sqrt2)\sqrt{KT}\\
 &+WmK(1+2\log T)+Bm+(B+1)\sqrt{2T\log(4/\delta)} .
\end{aligned}
\]
The deterministic upper bound \(T\) is always available too. For fixed \(d,\widehat d,S,A,D,\delta\) this is \(\widetilde O(\sqrt T)\). The same order holds for expected regret, with a different finite additive constant, by §5. In the one-state case one can replace \(C\) by \(2(1+\sqrt2)^2 d\) deterministically.

**Theorem 2.** For infinitely many \(d\), a one-state two-action problem with \(\widehat d=1\) and fixed \(\delta=1/16\) incurs at least \(T/4\) regret at \(T=2^{(d-1)/192}\), with probability one under fixed first-action tie breaking. Thus an exponential transient is necessary. In the one-state two-action setting these bounds match in the order of \(\log T\) at which constant-fraction regret can still occur. We do not assert matching constants, optimal dependence on the misspecification \(d-\widehat d\), or an exact crossover for many states.

## 2. Which boundary errors matter?

A visit \(h\ge1\) steps before an epoch boundary can have at most
\[
                 w(h)=\min(1,d/h)
\]
unpaid at that boundary. This follows from the monotonicity of tails in Assumption 2, separately for each generated vector. Two bounds used below are
\[
 \sum_{h=1}^t w(h)\le d(1+\log t),\qquad
 \sum_{h\ge1} w(h)^2\le2d.
\]
For the second bound integrate the decreasing envelope from zero. The first bound controls all incoming money at each boundary.

There is a reason for retaining the logarithm. Equation (29) of the source would bound total spill across a given boundary by \(d\) almost surely. Taken literally, Assumption 2 need not imply this. At each time independently draw \(j\) uniformly from \(1,\ldots,m_0\) in a one-pair process. Pay \(1-1/j\) immediately and \(1/j\) after \(j\) steps. The vector has total one and its tail sum in Assumption 2 is two. With positive probability, at each of the first \(m_0\) times the delayed amount is scheduled for time \(m_0+1\). The outstanding total then equals \(\sum_{j=1}^{m_0}1/j>2\) for \(m_0\ge4\). Identical distributions at different times do not permit identifying those different draws with a single vector. Taking \(m_0=4\) makes this an actual epoch boundary. This particular example concerns one inequality in the proof. It has zero regret. Section 7 gives a separate construction at the level of the regret conclusion under the literal assumptions.

For a completed epoch \(k\), let \(\nu_{ki}\) be its visits to pair \(i\) and write
\[
  F_{ki}=\sum_{u\text{ visiting }i\text{ in epoch }k} w(t_{k+1}-u),
  \qquad Z_{ki}=\frac{F_{ki}^2}{2d\nu_{ki}}
\]
with zero for an empty sum and ratio. Cauchy–Schwarz gives \(0\le Z_{ki}\le1\). For prior epochs and a visited pair, denote its mean generated total by \(\bar r_i\). The fixed policy within each epoch uses only one action at any visited state. Incoming payments are nonnegative. Only the unpaid part of visits to \(i\) can lower its estimate. Consequently,
\[
  -\sqrt{\frac{2d\sum_k Z_{ki}}{N_i}}\ \le\
  -\frac{\sum_k F_{ki}}{N_i}\ \le\
        \hat r_i-\bar r_i\ \le\
          \frac{d(1+\log t)E_i}{N_i}.
\]
The left side is the one needed to ensure optimism. Merely counting every epoch with a visit can be too expensive.

In one state, a completed epoch has length \(n_i\) for its one pair. Its visits double previous counts except for the first visit. For \(N=0,\nu=1\) or \(N=\nu>0\),
\[
       \sqrt\nu\le(1+\sqrt2)(\sqrt{N+\nu}-\sqrt N).
\]
Hence \(\sum_k F_{ki}\le\sqrt{2d}(1+\sqrt2)\sqrt{N_i}\), with no probability statement needed.

## 3. Exchangeability at a doubling boundary

A completed epoch stops at a state \(j\) just as the policy would visit it for the \((b+1)\)-st time in the epoch, where \(b\) is the precomputed cap of its selected pair. Such a trigger exists in finite time since the sum of all caps is finite. Fix the observed past, beginning state and selected deterministic policy. The past here excludes unpaid components of latent reward vectors.

**Lemma.** Conditional on \(j\) being the trigger, for every pair \(i\),
\[
       \mathbb E[Z_{ki}\mid\text{past},j]\le
        p(b):=\min(1,4\sqrt{d/b}) .
\]

*Proof.* Continue the chosen stationary Markov chain hypothetically to the \((b+1)\)-st visit to \(j\). On paths where this visit is reached, the epoch consists of a prefix up to the first visit and \(b\) complete return excursions from \(j\), each including its starting state and excluding its ending state. All excursions have positive length. The event that \(j\) actually triggers says that the total visits of each other state in this prefix and these excursions are at most its cap. Counts increase, so this test is sufficient as well as necessary. In particular the test is invariant under permuting the excursions.

Conditional on the prefix and the unordered multiset of complete excursions, **their order is exchangeable even given the trigger**. The product of transition probabilities is unchanged by a permutation, and so are the other-cap tests. This proof applies to defective return laws since it only compares finite paths. It uses no information about rewards arriving during an epoch. Earlier feedback influences the initial choice of policy but does not shorten an epoch.

For \(b\ge d\), take \(H=\lfloor\sqrt{db}\rfloor\), between 1 and \(b\). Let \(Q\) count visits to \(i\) in the last \(H\) steps. They belong to the last \(H\) excursions. Given the multiset and prefix, \(\nu=\nu_{ki}\) is fixed, and
\[
              \mathbb E[Q]\le H\nu/b .
\]
The prefix can only increase the right side. By Cauchy–Schwarz the contribution to \(F_{ki}\) from these steps is at most \(\sqrt{2dQ}\). The earlier contribution is at most \(d\sqrt{\nu/H}\), since \(\sum_{h>H}h^{-2}\le1/H\). For \(\nu>0\), squaring their sum gives
\[
        Z_{ki}\le2Q/\nu+d/H,\qquad
        \mathbb E[Z_{ki}]\le 2H/b+d/H\le4\sqrt{d/b}.
\]
If \(b<d\) or \(\nu=0\) the result follows directly. ∎

For each triggering state-action pair the successive trigger caps at least double after a possible initial repetition of one. In detail, up to a first trigger at zero prior visits, the lower bounds on successive caps are \(1,1,2,4,\ldots\). More visits can only increase a cap. Thus along every path,
\[
             \sum_k p(b_k)\le M.
\]
Indeed the terms with the displayed lower bounds below \(16d\) contribute at most \(5+\lceil\log_2 d\rceil\) per pair. The remaining geometric tail is below four.

For each \(\lambda>0\) set \(G_\lambda(p)=1+(e^\lambda-1)p\). Convexity of the exponential on \([0,1]\) and the lemma give
\[
  \mathbb E\!\left[
     \frac{\exp(\lambda Z_{ki})}{G_\lambda(p(b_k))}
      \,\middle|\,\text{past}\right]\le1 .
\]
First condition on the trigger, so the denominator is fixed inside that conditional expectation. Iterate, bound the denominator product by \(\exp((e^\lambda-1)M)\), then take monotone limits of the unnormalized numerators. This yields
\[
 \mathbb E\exp\left(\lambda\sum_{k\ge1}Z_{ki}\right)
       \le \exp((e^\lambda-1)M).
\]
At \(\lambda=1\), Markov's inequality and a union bound give \(2d\sum_k Z_{ki}\le C\) for all pairs with probability at least \(1-\delta/4\). This holds for every epoch prefix at once.

## 4. From the boundary estimate to regret

**Ordinary sampling deviations.** At every visit count \(n\ge1\), use the generated mean bound \(\sqrt{2\log(2Kn/\delta)/n}\) and the transition radius in §1 with \(t=n\). For a fixed pair, Hoeffding's bound for the generated total fails with probability at most \(2(2Kn/\delta)^{-4}\). For transitions use \(\|P-\bar P\|_1=2\max_E(\bar P(E)-P(E))\) and the one-sided bound for each of the \(2^S\) state subsets. Failure costs at most \(2^S(2An/\delta)^{-7S}\). These bounds hold also for the event that the count is reached and the bound fails. For example, pre-generate independent visit tapes for each pair under the independent-stream model, or stop the usual exponential supermartingale for the selected visits at their \(n\)-th occurrence. Use the observed filtration for transitions, and enlarge it by past generated totals for the reward bound. Summing over \(n\) and pairs costs at most \(\delta/4\) in total.

Since \(t\ge n\), these bounds apply with the algorithm's time logarithms. Unvisited pairs have \(U_i\ge1\) and their transition sets contain all rows. For visited pairs, at each epoch starting at \(t\ge T_*\), §§2–3 give
\[
 r_i-\hat r_i\le(\sqrt{2\log(2Kt/\delta)}+\sqrt C)/\sqrt{n_i}
                  \le\sqrt{7\log(2Kt/\delta)/(2n_i)}.
\]
Consequently \(U_i\ge r_i\) even with \(\widehat d=0\). Each epoch's length is at most \(t-1+K\), by summing the caps. The initial epochs starting before \(T_*\) cost at most \(2T_*+K\) in total, including a possible overrun of the cutoff.

**EVI residual and span.** Let \(T^+\) be the optimistic Bellman operator with immediate scores \(U_i\). For completeness, EVI terminates for these positive radii. A probability row in an \(\ell_1\) ball of radius \(2\alpha\) about an empirical probability row \(\mu\), \(0<\alpha\le1\), is a submeasure of \(\mu\) of mass \(1-\alpha\) plus any nonnegative measure of mass \(\alpha\). The characterization follows from the overlap mass \(1-\frac12\|q-\mu\|_1\). For a larger radius or an unseen pair use \(\alpha=1\). Thus the optimistic expectation of \(u\) includes \(\alpha\max u\) plus a maximum over submeasures of mass \(1-\alpha\). With \(\alpha_0\) the minimum over the finitely many rows, the difference \(T^+u-T^+v\) lies componentwise between
\[
 \alpha_0(\max u-\max v)+(1-\alpha_0)\min(u-v)
 \quad\text{and}\quad
 \alpha_0(\max u-\max v)+(1-\alpha_0)\max(u-v).
\]
Take the difference first for each action and then use the maximum. Hence spans of successive updates contract.

At termination put \(\eta=t^{-1/2}\) and \(u\) for the utility vector used to choose the policy. When the transition sets contain the true rows, for every action \(P_i u\le T^+u(s)\) since the immediate scores are nonnegative. The minimum update is at most \(\max_i U_i\) by evaluating at a state maximizing \(u\). The maximum update is at most \(\max_i U_i+\eta\). Along a true policy aiming at a maximizing state, summing \(P_i u-u(s)\le\max_i U_i+\eta\) up to its hitting time gives
\[
           \operatorname{span}(u)\le D(\max_i U_i+\eta)\le B.
\]
Start at a minimizing state and first stop at a bounded time, then take limits by boundedness of \(u\) for this epoch and finiteness of the expected hitting time. For the last inequality use \(E_i\le N_i\), \(\bar r_i\le1\) and the incoming money bound in §2. This works for the uncapped optimistic scores.

On a late epoch with optimism, the maximum update is at least \(\rho^*\). Average the Bellman inequality for a true optimal stationary policy against one of its invariant distributions. Thus the selected action at every state, with maximizing row \(q_i\), satisfies
\[
 \rho^*-r_i\le\eta+(U_i-r_i)+(q_i-P_i)u+P_i u-u(s).
\]
The transition term is at most \(B\sqrt{14SL/n_i}\), using the common center, the triangle inequality and half the span. The score excess is at most
\[
      (\sqrt{7/2}+\sqrt2)\sqrt{L/n_i}+W E_i/n_i .
\]

**Summation.** There are at most \(m\) epochs through \(T\) by the trigger doubling count, allowing a final unfinished epoch. The cap inequalities give
\[
 \sum_{k,i}\frac{\nu_{ki}}{\sqrt{n_{ki}}}\le (1+\sqrt2)\sqrt{KT},\qquad
 \sum_{k,i}\frac{\nu_{ki}}{n_{ki}}\le K(1+2\log T).
\]
For the first, rationalize the increment in the square root of the cumulative visit count and use Cauchy–Schwarz across pairs. For the second, charge the first visit separately and use \(z\le2\log(1+z)\) for \(0\le z\le1\). The sums remain valid with actual visits in the last truncated epoch. Use \(\eta\le1/\sqrt{n_i}\) and \(E_i\le m\).

In the last term replace \(P_i u\) by the next value plus a martingale difference. The observed values telescope within each late epoch at cost at most \(B\). For a predictable bounded increment even outside the good event, shift \(u\) to have minimum zero and clip to \([0,B]\) before forming the difference. This changes nothing on the good event. Apply Azuma to the differences and to the difference between conditional mean and generated reward, allocating \(\delta/4\) to each. For the latter use just the late steps, since early regret has already been charged using realized totals. This gives the last line of Theorem 1 and completes the probability accounting.

## 5. Expected regret with fixed or decreasing confidence inputs

A fixed failure probability times \(T\) would give a linear term. Instead, call an epoch usable if at its own start \(t\) all transition sets contain the true rows and the immediate scores satisfy both \(U_i\ge r_i\) and the upper bound on \(U_i-r_i\) in §4 evaluated with \(L_t=\log(2Kt/\delta)\) and \(W_t=\widehat d+d(1+\log t)\). This label is measurable from the observed past and the fixed model parameters. The learner need not know them. Two sufficient conditions for usability are the ordinary sampling bounds with the logarithms at \(t\), and
\[
                   2d\max_i\sum_{k\text{ completed before }t} Z_{ki}
                           \le c^2\log t.
\]
These conditions imply usability by §§2 and 4. Repeat the summation over usable epochs with the predictable usability indicator, taking expectations of the martingale differences. Their contribution vanishes. This choice avoids conditioning transitions on unobserved components of old reward vectors.

Charge each remaining step at most one. For the ordinary sampling failures, a union bound over counts up to \(t\) bounds their total expected cost by
\[
  \sum_{t=1}^\infty (t+K)\left(2Kt(2Kt/\delta)^{-4}
                      +Kt\,2^S(2At/\delta)^{-7S}\right)<\infty .
\]
For the other failures, put \(\lambda=2d/c^2\) and \(R=\exp(\lambda\max_i\sum_{k\ge1} Z_{ki})\). Their epochs start before \(R\), so cost at most \(2R+K\) in total. Section 3 already gives finite expectation of \(R\).

One can sharpen the dependence on \(d\) in this argument. Retain the factors \(G_\lambda\) until the end of the iteration in §3. For each pair, let
\[
       J=\left\lceil\log_2(16d)+2\lambda/\log2\right\rceil .
\]
There is at most one initial extra cap of one, followed by caps bounded below by \(2^j\), \(j=0,1,\ldots\). Bound each log factor through \(j=J\) by \(\lambda\), and use
\[
       \log G_\lambda(p(b))\le e^\lambda\,4\sqrt{d/2^j}
                        \le 2^{-(j-J)/2}
\]
thereafter. Hence \(\mathbb E R\le K\exp(K[(J+2)\lambda+4])\) by bounding the maximum by a sum. In one state the deterministic cutoff of §2 suffices. This proves the claimed order in \(T\) for expectation with a fixed algorithm input. The many-state additive constant need not be sharp.

## 6. Exponential delay in recovering the better action

Let \(n=2^k\) for \(k\ge12\), \(d=3n+1\) and \(T=2^{n/64}\). There is one state and there are two actions. Fix the tie rule to prefer the first action. The first action generates one, the second generates \(1/2\), and all rewards arrive after exactly \(3n\) steps. Thus the smallest valid bound in Assumption 2 is \(3n+1\). Set \(\widehat d=1\) and \(\delta=1/16\). With one state EVI chooses an action of maximal score.

Every completed epoch for an action sends its previous count from zero to one, or doubles it. At count \(2^\ell\) there have been \(\ell+1\) epochs for it. There are no payments in the first \(3n\) steps. At positive count \(m=2^\ell\) before any payment, its score is
\[
        \sqrt{7\log(64t)/(2m)}+(\ell+1)/m.
\]
This is strictly decreasing in positive powers of two, since the second term is nonincreasing. The untried score exceeds one. A count of \(n\) has score below one for all \(t\le2n+1\). Indeed \(\log(64T)\le 6+n/64\le n/56\) and \(k+2\le n/32\), by \(n\ge4096\) and doubling. Thus a count cannot advance past \(n\) before both have reached \(n\). At exactly \(2n\) completed steps the counts are \((n,n)\) at a boundary.

The first action wins the tie and occupies the next \(n\) steps. At time \(3n+1\), before observing the first payment, the counts are \((2n,n)\). The second action wins strictly and occupies the next \(n\) steps. Every payment from this point onward is at least \(1/2\), regardless of the originating action. While only the second action is played, its estimate after \(x\ge n\) further steps since time \(3n\) is at least \(x/(2(n+x))\ge1/4\). The first action's estimate stays zero, and its full score through \(T\) is bounded by
\[
          \sqrt{7\log(64T)/(4n)}+(k+2)/(2n)
                \le 1/\sqrt{32}+1/64<1/4.
\]
Induction on epoch boundaries proves that the learner keeps playing the second action through \(T\). Clipping the scores to one would leave the same obstruction, since every strict comparison used to exclude a count of \(n\) or \(2n\) has the smaller score below one.

The regret in generated rewards is exactly \((T-2n)/2\ge T/4\), since \(T\ge4n\). The construction uses neither random reward realizations nor missing mass in the regret definition. The good action pays the full reward every time. The problem is that those payments are credited to the action currently being played.

## 7. A distinction between stationary totals and stationary vectors

There is a further issue even with the right input. Assumption 1(a) places a fixed law on the **norm** of the vector. Its adjacent explanation on page 3 also discusses that sum. On pages 5–6 the argument for Assumption 2 speaks of the same law for the **vector** at every time. These are different restrictions.

**Theorem 3.** Under the displayed Assumptions 1 and 2 with fixed laws for the totals and time-dependent splits, the uniform bound (8) does not hold for the update in §1, even with \(\widehat d=d\). In a one-state two-action example with \(k\ge16\) integral, take
\[
 d=2^{k^2},\quad N_0=d\,2^{4k},\quad N_1=d\,2^{8k},\quad
 \Delta=2^{-8k},\qquad T=2^{\,2^{k^2-10k}} .
\]
With \(\delta=1/16\), regret is at least \(\Delta(T-N_1)\) deterministically. The same construction works at every earlier horizon above \(N_1\), with \(T\) in the regret expression replaced by that horizon. The logarithm of the displayed horizon is \(d^{1-o(1)}\). The reward gap here shrinks with \(d\).

This statement is restricted to the literal equations. In particular, it **does not** give a regret counterexample under a stationary joint law of the delayed vectors. Section 8 treats that case separately.

**Schedule.** Action \(A\) always generates \(a=1/2+\Delta\) and action \(B\) always generates \(b=1/2\). Fix the tie rule to choose \(A\). Pay immediately except for the following shifts. In an epoch of \(A\) starting with \(N_0\le N<N_1\) previous visits to \(A\), shift the amount
\[
                  \beta_h=\min\{1/2,(d-a)/h\}
\]
from the visit \(h\) steps before the next boundary to that boundary. This is the first **payment time** of the next epoch. The action at the boundary is chosen before receiving it. All visits in such an epoch are covered, \(1\le h\le N\).

This prescription defines a deterministic table by absolute time **in advance**. Simulate the fixed algorithm, since the chosen epoch length is determined before the payments within it. Use the indicated split for the prescribed action and immediate payments for unused table entries. At time one, where \(A\) is chosen, the unused \(B\) entry may instead delay \((d-a)/(2d)\) by \(2d\) steps to make the least valid parameter exactly \(d\). There is only one shifted vector in any row. The left side of (4) is \(a+h\beta_h\le d\) on a shifted row, with equality on the specified unused entry. Every total is constant and all vectors are deterministic, hence mutually independent. In particular no extra randomness or reactive choice of the table during play is needed.

Denote by \(F(N)\) the total shifted in such an epoch. Each of the \(4k\) blocks \(2^j d < h\le2^{j+1}d\), \(0\le j<4k\), contributes at least \((d-a)/2\). Thus
\[
        F(N)\ge 2k(d-a)\ge \tfrac32 k d .
\]
Write \(v(t)=7\log(64t)/2\). Throughout \(t\le T\),
\[
       \sqrt{2N_1 v(t)}\le d,\qquad N_1\Delta=d.
\]
Indeed \(2N_1v(T)\le14d^2/2^{2k}\). The following proof uses these inequalities, so also works with any smaller time limit satisfying them.

**The first shifted epoch.** Before it, all actual payments are immediate. At positive power-of-two count \(m\) an action's bonus is
\[
           \sqrt{v(t)/m}+d(1+\log_2 m)/m .
\]
It decreases on the positive powers of two. At equal positive counts \(A\) strictly wins. From the first action on, the count of \(B\) therefore never exceeds that of \(A\) in this initial regime. This also covers the distinct bonus at zero, since the first visit to \(B\) brings its count only to one.

If \(A\) first reaches \(N_0\), then \(B\)'s count is at most \(N_0/2\) just after this doubling. At count \(N_0\), the score of \(A\) is at most
\[
           a+(k^2+4k+2)2^{-4k}<1 .
\]
An untried \(B\) has score above one. A tried \(B\) with count at most \(N_0/2\) has a delay bonus alone exceeding the delay bonus of \(A\) by at least \((k^2+4k-1)2^{-4k}>\Delta\), and a larger sampling bonus. If \(B\) was initially untried, its first visit leaves count one, still at most \(N_0/2\), so it wins at least once more. Consequently, if the first shifted epoch occurs by \(T\), it is immediately preceded by a \(B\) epoch that began at a **positive** count.

**Each shift reaches \(B\).** Suppose a shifted \(A\) epoch begins with \(N\) past visits, immediately after a \(B\) epoch starting at time \(t\) with positive count \(m\). Write \(U_A(t),U_B(t)\) for scores at that earlier decision. At the boundary \(u\le T\) after the \(A\) epoch the counts are \(2N,2m\). All \(B\) observations in its epoch were at least \(b\). Its count doubled and its epoch counter increased by one, so
\[
       U_B(u)-b\ \ge\ \tfrac12(U_B(t)-b)\ \ge\ \tfrac12(U_A(t)-b).
\]
There was no incoming shifted amount during the \(A\) epoch. Any preceding shift was paid at the start of the intervening \(B\) epoch. Thus
\[
\begin{aligned}
       2N(U_A(u)-b)={}&N(U_A(t)-b) +N\Delta+d-F(N)\\
                    &+\sqrt{2Nv(u)}-\sqrt{Nv(t)}\\
               <{}&N(U_A(t)-b),
\end{aligned}
\]
since \(F(N)>3d\). Hence \(B\) is chosen strictly, takes the shifted payments, and any further shifted \(A\) epoch again has a positive-count \(B\) predecessor. This proves the induction even if many \(B\) epochs intervene.

**No further recovery by the stated horizon.** To reach \(N_1\), action \(A\) must have completed \(4k\) shifted epochs. Their total lost credit is at least \(6k^2d\). While its count stays \(N_1\), at every remaining boundary through \(T\),
\[
       N_1(U_A-b)\le d + d(k^2+8k+1)+d - 6k^2d <0 .
\]
Every \(B\) score is at least \(b\). Thus at most \(N_1\) steps are spent on \(A\), including a possible incomplete last epoch. This gives the claimed regret. Even assigning diameter one, the right hand side of (8) divided by \(\Delta(T-N_1)\) tends to zero as \(k\to\infty\). The same is true already at the polynomial horizon \(d^4\). A separate example at \(U=d^4\) with input \(\delta=1/U\) is obtained by computing the table with that input. Here \(v(t)=7\log(4Ut)/2\), still satisfying \(\sqrt{2N_1v(U)}\le d\) for \(k\ge16\). The two places using the initial score of an untried arm still hold. This also contradicts the expectation bound (9) for the same literal scope, because the run is deterministic. These are failures of uniform finite-time bounds, compatible with the fixed-parameter result of §1.

## 8. Two ways to recover a polynomial bound

A change in the confidence rule handles the equations as written. A change in the distributional assumption permits the original delay bonus. In both cases cap the optimistic **score** at one after adding the bonuses. This avoids any dependence on \(d\) in the span bound. No lower confidence endpoint is needed.

**Theorem 4.** Keep the setting of §1. Use either of the following.

1. Allow arbitrary time-dependent splits as in §1. In the score replace \(\widehat d\) at time \(t\) by \(d(1+\log t)\).
2. Assume fresh reward vectors of fixed law at each pair, independent of the transition stream and of the algorithm's random bits. Use \(\widehat d=d\). Assume the one-time collection of potential vectors across all pairs has a fixed joint law satisfying (4).

With probability at least \(1-\delta\), the capped version satisfies the bound of Theorem 1 with the initial term \(2T_*+K\) deleted, \(B=2D\), and respectively
\[
 W=2d(1+\log T)
 \quad\text{or}\quad
 W=e d+\log(4T/\delta).
\]
This is a polynomial finite-time guarantee. The statement for a stationary split is a sufficient condition and makes no assertion about the exact numerical constants in (8).

*Proof for part 1.* Both incoming and outgoing payments at any boundary through time \(t\) are at most \(d(1+\log t)\) by §2. This bounds the absolute contamination of each visited pair by \(d(1+\log t)E_i/n_i\). Optimism holds from the start on the ordinary concentration event of §4. The cap preserves it and gives span at most \(2D\). The rest of §4 now applies with the indicated changes.

*Proof for part 2.* For each pair, count just the components generated by it and paid **in their generating epoch**. Call these retained payments. Conditional on the full past generated vectors and states at the start and the new state path through the trigger, the reward vectors of that epoch still have their product law, since its policy and stopping rule ignore within-epoch feedback. For an epoch with \(\nu\) visits to the pair, the retained sum has conditional mean at least \(\nu r_i-d\,\mathbf{1}_{\{\nu>0\}}\). Indeed the lags to the boundary are distinct, and summing the expected tails of the **same marginal law** costs at most \(d\) by (4). Each retained amount lies in \([0,1]\). The retained sum centered by this conditional mean has conditional exponential moment at most \(e^{\lambda^2\nu/8}\) for every real \(\lambda\), by Hoeffding's lemma.

After multiplying by \(e^{-\lambda^2\nu/8}\), take expectation over the state path and iterate over epochs. At the first completed epoch with cumulative count at least \(n\), restrict the stopped bound to paths with count exactly \(n\), using a finite truncation and then taking limits. This covers every endpoint with count \(n\), since later empty epochs add zero to that pair. The probability of any retained shortfall below \(nr_i-dE_i-\sqrt{2n\log(2Kn/\delta)}\) is at most \((2Kn/\delta)^{-4}\). Sum over pairs and positive \(n\) for cost below \(\delta/8\). Since the actual credit is at least the retained sum, the unmodified delay bonus gives optimism.

For an upper bound, at a fixed boundary \(t\) let \(Y_{s,t}\) be the unpaid portion from time \(s<t\), measured just before payment at \(t\). Given past generated vectors and the selected pair at \(s\), its mean is at most
\[
     \mu_{t-s}=\max_i\mathbb E\sum_{j\ge t-s}r_{1,j}(i),
         \qquad \sum_{h\ge1}\mu_h\le d.
\]
The last inequality moves the finite maximum inside expectation and uses (4). Since \(0\le Y_{s,t}\le1\), iterating the exponential chord bound over \(s\) gives \(\mathbb E\exp(\sum_{s<t}Y_{s,t})\le e^{(e-1)d}\), including adaptive selection. With probability at least \(1-\delta/4\) no boundary through \(T\) has more than \((e-1)d+\log(4T/\delta)\) outstanding. Add the delay bonus to this upper error. Together with the ordinary sampling bounds of §4 this gives the indicated \(W\).

To total the failure probabilities, the ordinary bounds in §4 cost at most
\[
       \frac{\delta^4}{4K^3}
                 + \frac{2S\delta^{7S}}{64^S A^{7S-1}}\le\delta/8
\]
using \(\sum_{n\ge1}n^{-p}\le2\) for \(p\ge2\) and \(\delta\le1/4\). The retained and incoming bounds cost at most \(\delta/8+\delta/4\) and the two martingales at most \(\delta/2\). This proves part 2. ∎

The two repairs address different questions. The distribution-free rule includes the harmonic growth that can arise from aligning payment times. Stationarity and independence instead allow an epoch to be centered before its retained payments are observed. In neither argument can one identify realized draws at different times.

## 9. Sharp asymptotics for the stated value iteration

We now specialize to [the Equation (9) confidence convention](https://arxiv.org/pdf/2305.02527v2#page=6). Run from scratch with \(\delta=1/T\) for \(T\ge4\). Keep the true least bound \(d_\star>0\), the supplied value \(0\le\widehat d<d_\star\), and the state count, action count and diameter bound fixed. In estimates use \(d=\max(1,d_\star)\).

**Theorem 5.** For the statewise optimistic EVI rule specified in §1, worst-case expected generated regret has order
\[
                   \Theta(\sqrt{T\log T})
\]
for every feasible choice of the fixed parameters with \(A\ge2\). The upper bound is uniform over the admissible instances, starting states and greedy tie rules. The lower bound uses a family that varies with \(T\). The same conclusion holds with a reward restriction to \([0,1]\) on both ends of every confidence interval, on the class of instances allowing almost surely well-defined executions. See §11 for the possibility of empty sets.

### 9.1. A span bound after normalization

Call an epoch usable as in §5, allowing the clipped upper score when the optimistic rewards are restricted. Use the **uncapped** excess estimate from §4 also in that case. Let \(g=\max_s(T^+u-u)(s)\), \(M_g=\max(1,g)\), and \(\eta=1/\sqrt t\) at this epoch start. Then \(g\ge\rho^*\). The hitting argument in §4 now gives \(\operatorname{span}(u)\le Dg\) directly from \(P_i u-u(s)\le g\) for all actions. Write \(v=(u-\min u)/M_g\), so \(0\le v\le D\).

For the chosen pair \(i=(s,a)\),
\[
 \rho^*-r_i\ \le\ \frac{g-r_i}{M_g}\
 \le\ \eta+U_i-r_i+D\sqrt{14SL/n_i}+P_i v-v(s).
 \tag{10}
\]
The first inequality is immediate for \(g\le1\). For \(g>1\) use \(\rho^*\le1\) and \(r_i\ge0\). The second uses the greedy backup with residual at least \(g-\eta\), nonnegative excess, and the triangle inequality for the chosen and true transition rows. Thus even very large optimistic rewards need not multiply the leading estimation cost.

Sum on usable epochs. Their indicators are predictable, so the differences between \(P_i v\) and the next value have zero expectation, and the remaining boundary cost is at most \(Dm\). By §4 the resulting expected upper bound for the sum of the **middle** quantities in (10) is
\[
 \big(1+(\sqrt{7/2}+\sqrt2)\sqrt L+D\sqrt{14SL}\big)
 (1+\sqrt2)\sqrt{KT}
 +WmK(1+2\log T)+Dm .
 \tag{11}
\]
Here \(K=SA\). This is \(O(\sqrt{T\log T})\) for fixed parameters. The expected number of steps in other epochs is bounded by a constant **uniformly** for \(0<\delta\le1/4\). Indeed the sampling failure series of §5 is largest at \(1/4\). Its other cutoff, the random variable \(R\) in §5, has a uniform expectation bound by the conditional excursion estimate, which is independent of the epoch policies. Equivalently for a run only defined through \(T\), continue any legal deterministic-per-epoch actions past \(T\) for this estimate. Taking expectations of generated rewards now proves the upper bound. Using the high-probability cutoff \(T_*\) with \(\delta=1/T\) directly would not give this conclusion.

### 9.2. A matching lower bound

Fix any feasible transition kernel. At each state designate one good action. Choose \(\beta=\min(1/2,d_\star)>0\) and write \(d_\star/\beta-1=l+\tau\) with \(l\) a nonnegative integer and \(0\le\tau<1\). A good action generates \(\beta\). At creation time one only, split the payment with fractions \(1-\tau,\tau\) at lags \(l,l+1\). At every later creation time pay the full amount immediately. All other actions are bad and pay immediately
\[
             \beta-\Delta,\qquad \Delta=\sqrt{\log(T)/T}.
\]
Take \(T\) large enough that \(\Delta<\beta\). Every vector is deterministic. At time one the good-action tail dominates the others, so the least bound in (4) is exactly \(d_\star\), and the law of each total is constant over time. At most one actual vector can be delayed. Every visited pair receives at most \(\beta N_i+\beta\) in total credit, since at most \(\beta\) can arrive from a different pair. Thus each attributed mean lies in \([0,2\beta]\subseteq[0,1]\). In particular no planning interval is empty. The optimum gains \(\beta\) in every state. Generated regret is exactly \(\Delta N_{\rm bad}\) where \(N_{\rm bad}\) counts bad plays.

Fix a large constant \(b>0\). Choose a small constant \(\zeta>0\) with \(\sqrt{7/(2\zeta)}>b+1\). On the event \(N_{\rm bad}\le\zeta T\), **all** bad pairs at **all** epoch starts have scores at least \(\beta+b\Delta\) for sufficiently large \(T\). Indeed at each visited bad pair its own immediate payments are included and the square-root bonus is at least \(\sqrt{7/(2\zeta)}\,\Delta\). At an unvisited pair the bonus alone exceeds one. Clipping preserves the assertion since \(\beta+b\Delta<1\).

A stationary policy taking only bad actions can realize at least this optimistic gain in any feasible optimistic transition model. Thus \(g\ge\beta+b\Delta\). Every usable step then contributes at least \(b\Delta\) to the middle quantity in (10), also when \(g>1\), since \(1-\beta\ge1/2\) and \(b\Delta<1/2\). On all other paths those contributions remain nonnegative on usable steps.

Let \(C_0T\Delta\) bound (11) for all large \(T\). Its constant is independent of \(b,\zeta\). Hence
\[
 b\Delta\{T\Pr(N_{\rm bad}\le\zeta T)-O(1)\}\le C_0 T\Delta .
\]
Take \(b>4C_0\), so the probability is below \(1/2\) eventually. This gives the lower bound for every initial state and any greedy ties. The lower bound uses optimism on many low-count actions. Its order in \(T\) does not require harmful misattribution.

The transient of §6 also survives this confidence convention. Use \(T=2^{n/128}\) instead and replace \(\log(64t)\) there by \(\log(4Tt)\). For \(t\le T\) this is at most \(6+n/64\), so the proof, including \(T\ge4n\), still applies. Here \(d_\star=3n+1\) varies with \(T\), in contrast to the fixed-parameter rate.

## 10. If only Equation (7) is required

The planning guarantees are different. In [Equation (7)](https://arxiv.org/pdf/2305.02527v2#page=5), the minimum over starting states of the returned policy's average gain in the returned plausible MDP must come within \(1/\sqrt t\) of the greatest plausible gain over models, policies and starting states. The condition does not explicitly require the statewise greedy backup of (10). The following results apply to the full rectangular confidence sets of Equations (5) and (6). The true diameter bound restricts the instance, without an extra diameter constraint on the optimistic model.

### 10.1. A fixed instance with linear regret

Take two states \(x,y\), actions stay and cross in either state, and the deterministic transitions their names indicate. Pay one at \(y\), zero at \(x\), all immediately. Thus \(d_\star=1\), and use \(\widehat d=0\). Start at \(x\). Return the stay policy at every epoch. In the real process all observed rewards are zero and the best average gain is one.

At \(y\) in the proposed model give stay the largest allowed score, and make it absorbing. At \(x\) let stay have **any sufficiently small positive** probability of reaching \(y\). Every prescribed row is feasible. The radius at \(x\) is positive even after many visits. The row at \(y\) remains completely free. All unseen confidence upper endpoints are equal and no visited endpoint exceeds them. The policy achieves the largest allowed score in the average-reward sense from both starting states. It is exactly optimal over the entire confidence set. The model can be made communicating by keeping the cross actions. This works both for unbounded optimistic scores and for scores restricted to \([0,1]\). Yet true regret is exactly \(T\) for every \(T\ge4\). The planner can use this rule on the described histories and any ordinary admissible solution elsewhere.

This example also works with a correct bound under the clipped convention. It therefore identifies an insufficiency of the average-gain condition alone. It does not show that underestimating delay was the cause of the linear loss, or that the statewise EVI proof fails.

### 10.2. The role of state and action constraints

Here is a more precise characterization when the numbers of states and actions and the true diameter bound are prescribed. Assume there is a feasible communicating kernel and \(A\ge2\). If **any** such kernel admits a deterministic stationary policy having a proper nonempty closed class, the worst case over (7)-admissible outputs is linear. Otherwise the worst case has order \(\sqrt{T\log T}\). The lower examples in either case need no failure of a planning call.

For the first case fix the kernel and such a policy, and start in its closed class. Pay zero everywhere except at a state \(y\) outside it. At \(y\) pay the same positive amount under every action, with the delayed split in §9.2 realizing the prescribed \(d_\star\). A stationary randomized policy with every action positive induces an irreducible chain with positive mass on \(y\). Hence the true optimal average reward is strictly positive.

All credited rewards along the proposed closed policy vanish. With \(\delta_T=1/T\) and \(T\) large, the immediate upper score of a pair visited at least twice is below the common unseen score in the uncapped problem. Indeed the statistical bonus is at most \(1/\sqrt2\) times that unseen score and the delay bonus is at most the fixed \(\widehat d\). Any maximizing pair visited once belongs to the prescribed policy and has a full transition ball. When the unseen score is maximal, use that policy's action at \(y\), also with a full ball. In the bounded version \(y\) always attains the maximum one. Make the selected maximizing state absorbing under the policy in the proposed model. From every other state a small positive transition probability to that state is feasible. The policy is exactly average-optimal and continues forever inside its real closed class. This establishes the linear alternative on a fixed instance for all sufficiently large horizons.

Suppose instead that every stationary deterministic policy of every feasible kernel is irreducible. There are uniform constants \(p>0\), \(D'<\infty\) bounding their smallest stationary probability from below and their largest mean hitting time from above. To see this, the set of true kernels of diameter at most the specified bound is compact. For any converging sequence of such kernels and any fixed target state, take optimal expected hitting time vectors, which lie in the given box, with zero at the target. A converging subsequence passes the finite Bellman minimum to the limit. Choosing minimizers and stopping at the target or a finite truncation shows that the limiting vector bounds the actual expected hitting times. This proves closedness. On the compact set, continuity follows by solving the stationary and hitting-time linear systems for each of the finitely many policies. A single state uses \(p=1,D'=0\).

In a usable epoch write \(\pi\) for the chosen policy, \(\rho_\pi,\mu_\pi\) for its true gain and invariant distribution, and \(u\) for its true bias with span at most \(D'\). For any reward in \([0,1]\) this span bound follows by stopping the Poisson equation at a maximizing state from a minimizing state. For \(i=(s,\pi(s))\) put
\[
 a_i=(\sqrt{7/2}+\sqrt2)\sqrt{L/n_i}
       +W E_i/n_i + D'\sqrt{14SL/n_i},\qquad c_i=\min(1,a_i).
\]
Equation (7) implies
\[
 \rho^*-\rho_\pi\le\eta+p^{-1}\sum_s\mu_\pi(s)c_{s,\pi(s)} .
\]
The optimistic optimum is at least \(\rho^*\) by using true transitions and upper scores. Average the returned reward minus the true reward plus the transition difference applied to \(u\) against any invariant distribution of the returned policy in its proposed model. The Poisson equation identifies the resulting difference in gains, which is at least \(\rho^*-\rho_\pi-\eta\). Each summand is bounded above by \(a_i\). When all \(a_i<1\), their sum is bounded by the indicated true stationary average divided by \(p\). When one reaches one, the right side already bounds a unit loss.

Apply the true Poisson equation twice on the realized epoch, to the rewards and the costs \(c_i\), which are fixed given the observed past. Replacing stationary averages by the actual accumulated functions incurs at most \(D'\) boundary cost for each and martingale differences of zero expectation. This works for the random epoch length since every step indicator is predictable and \(T\) is finite. Thus the expected contribution of usable steps is bounded by the sums of \(\eta\) and \(p^{-1}a_i\) plus \((1+p^{-1})D'm\). Section 4 gives the desired order. Charge the other steps as in §5.

EVI already supplies the matching lower bound. In fact in this uniformly irreducible case §9.2 applies to every (7) output. Replace the left side of the last comparison by the positive part of the best plausible gain minus \(\rho_\pi\), capped at one. The same proof works. On \(N_{\rm bad}\le\zeta T\) this is at least \(b\Delta\) eventually since \(\rho_\pi\le\beta\). Sum as before and apply §9.2.

For \(A=1\) expected regret is bounded in absolute value by the diameter by the same Poisson identity. It vanishes in the one-state case. A genuine bounded transient is possible, for instance in a two-state one-action chain moving deterministically from a zero-reward initial state to a unit-reward state and returning with probability one half.

For a fixed kernel under which every policy is irreducible, the upper bound holds with kernel-dependent constants. Uniformity can fail on the open subclass obtained by deleting kernels with a closed policy trap. Replace each stay transition in §10.1 by a flip with probability \(1/(10T)\). Keep deterministic crossings. Every policy is irreducible and the diameter is one. Under stay the probability of never leaving \(x\) is at least \(9/10\). Follow the previous planner on such prefixes. The true optimum is at least \(1/(1+1/(10T))\) by crossing from \(x\) and staying at \(y\). Total reward on other paths is at most \(T\). This gives linear expected regret for the family, though each fixed kernel has a sublinear bound.

## 11. When can planning fail?

With uncapped scores as in Equation (15), the transition sets always contain rows and the optimistic reward endpoints are finite for a finite history. Section 4 proves span contraction, hence termination. The policy greedy at the terminal utility with maximizing rows and upper rewards satisfies (7). Each of its Bellman increments is at least \(g-\eta\), whereas every plausible policy's increment is at most \(g\). The utility terms cancel in the average. The same holds with bounded optimistic rewards when every interval meets \([0,1]\). This last condition can fail.

Use one state, two actions, \(T=64\), \(\delta=1/64\) and \(\widehat d=0\). Action one generates one, action two generates zero. At creation times \(t\le32\), all money from action one arrives at time 33. Later creations pay immediately. These are deterministic vectors with fixed totals and \(d_\star=33\). Break ties in favor of action one in the bounded EVI rule.

At all epoch starts through time 17 the count of action one is at most 16 and its upper endpoint after clipping is one, since \((7/2)\log 256>16\). Thus it is chosen through step 32. At time 33 its upper endpoint is below one since \((7/2)\log(256\cdot33)<32\). Action two wins strictly and its one-step epoch is credited all 32 units. At time 34 its interval has lower endpoint
\[
             32-\sqrt{(7/2)\log(256\cdot34)}>1 .
\]
There is no bounded model in the confidence set. The algorithm has no defined next step under that interpretation. This is distinct from linear regret of a well-defined policy. Merely clipping an upper index and discarding a contradictory lower endpoint changes the planning contract.

## 12. Checks and their scope

The index comparisons in §7 use only the lower bound on \(F(N)\), validity of (4), and payment into the next epoch. An exact rational variant pays a common delayed amount \((d-a)/(2^{j+1}d)\) on each visit with \(2^j d<h\le2^{j+1}d\), \(0\le j<4k\), and makes all other visits immediate. Thus \(F(N)=2k(d-a)\) exactly. This gives a short replay without summing a long harmonic series.

An independent implementation of the epoch arithmetic used integer intervals for logs and square roots and exact rational credits. It covered the two score conventions at \(n=2^{12},\ldots,2^{15}\) in §6. It also covered the rational schedule above with \(k=16\) at \(d^4\) under both confidence settings, plus two smaller schedules with the respective triples
\[
        (\log_2 d,\log_2(N_0/d),\log_2(N_1/d))=(32,10,22),(38,12,26).
\]
For the smaller schedules use the middle entry as the number of dyadic blocks and \(\Delta=d/N_1\). In all six correct-input runs the regret exceeded the corresponding bound, using even a diameter of one. These checks are finite tests of the indexing and constants. The general result uses the analytic inequalities.

The Lean certificate covers deterministic trigger and path-weight invariance, exchangeable finite expectation bounds, envelope energies, the conditional excursion calculation, the exponential chord and moment factor, the accumulated exposure inequality, bonus comparisons, shifted payment validity and the two pivotal update comparisons, the normalized gain and backup inequalities, the optimistic leakage calculation and the numerical interval comparisons at the empty planning call. In particular it treats the exchangeable reindexing maps and near and far energy bounds as explicit inputs to the conditional calculation. Stochastic conditioning, infinite-horizon iteration, EVI, concentration, the trajectory inductions and the final regret statements are mathematical arguments above. They do not follow from a single end-to-end mechanization of DUCRL2.
