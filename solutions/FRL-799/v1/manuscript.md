# From online conditional prediction to sampling with approximate prefix masses

**FRL-799, 26 December 2026.** We give a reduction for Problems 1.4 and 1.5 of [Golowich, Moitra and Rohatgi, 2026, pp. 6–7](https://arxiv.org/pdf/2606.11437v1#page=8). An online predictor need only learn from particular extensions on which it assigns too little conditional probability. A finite class gives a one-sided halving rule. A predictor with bounded log-loss regret also works. For autoregressive softmax models with fixed features a violated extension gives a separating hyperplane. This yields an implementation polynomial in the parameter dimension with no enumeration of a discretized model class.

We prove a sibling-sensitive average-case guarantee and an exact small-class order for every fixed distortion above one. The minimax function in the intermediate regime, a matching characterization for every class and the power of a general-purpose optimization oracle remain open. No claim of priority is made.

## 1. Oracle and result

Write $P(w)$ for the mass of the prefix $w$ under an unknown law on words of length $n\ge1$ from a finite alphabet $\Sigma$ of size $b\ge2$. Access to the unknown instance is by querying a fixed map $h$. Its root value is known to be one, exact leaf values are normalized, and
$$
P(w)/R \le h(w) \le R P(w),\qquad R\ge1.
$$
No additivity of the replies is assumed. The computational model of the source charges queries to $h$. We discuss computation separately. The target error is $0<\delta\le1/4$ in total variation, or TV.

### The prediction interface

Fix $\kappa\ge2$. In a state $s$, given an anchor $v$ of positive target mass, a deterministic forecaster supplies a probability law over completions of $v$. Write $q_s(u\mid v)$ for its cylinder probability at any extension $u$ of $v$, including $q_s(v\mid v)=1$. It can generate a next token and compute child probabilities. Different anchors need not be related. The interface is defined on all inputs, using arbitrary completions at null anchors if necessary. A state is read-only until a feedback event.

The **mistake budget** $H$ is any nonnegative integer such that the predictor can process at most $H$ successive feedback pairs $(v,u)$ satisfying
$$
v\prec u,\qquad P(v)>0,\qquad P(u\mid v)>\kappa q_s(u\mid v).
\tag{1}
$$
On feedback the predictor updates its state using the pair. It need not see the unknown conditional probability. The bound must hold for every adaptive sequence satisfying (1), uniformly over the target class. The minimum such budget over forecasters is one structural upper-bound parameter. Requiring control on every possible feedback sequence is stronger than controlling a typical sample.

**Theorem 1.** Put
$$
M=\lceil\kappa R^2\rceil,\quad L=\log(16/\delta),\quad
N=\left\lceil 16 R^2 L + 4R\sqrt{MHL}\right\rceil,\quad
T=N+MH,\quad A=(4M+1)R,\quad K=\lceil4\log(4/\delta)\rceil .
$$
Given the above predictor, a sampler uses at most
$$
K b\lceil 2AnN\rceil
\tag{2}
$$
queries and has TV error at most $\delta/2$. The extra slack is useful for approximation and corruption. For $\kappa=2$ the query count is
$$
O\!\left(bnR^5 \big(\sqrt{H L}+L\big)L\right).
$$
The number of feedback events is bounded by $K H$ and only one predictive state is needed per round.

The source's pinned Theorems 1.2 and 3.2 already contain the square root of the log class size. Our finite-class result retains it. The changes are the conditional prediction interface, a one-sided update at a witnessed conditional error, and a joint population and cost analysis. These avoid the two-sided version-space test on absolute parent masses and the factor in the logarithm involving the log class size. The constants in (2) are conservative.

## 2. Sampler

A round starts from the initial forecasting state and $N$ copies of the empty word. There is a multiset of active internal prefixes and a multiset of finished leaves. Pop one active copy $w$ by any fixed nonanticipating rule. Its mass $h(w)>0$ is already known. At any internal prefix a batch reads the $b$ children in a fixed order. Retain replies for the duration of this pop. Count a repeated inspection as a batch for analysis even when the replies are cached.

First read the children of $w$. If for a child $u$,
$$
h(u)>M h(w) q_s(u\mid w),
\tag{3}
$$
give the first such pair $(w,u)$ as feedback, change the state and test again from the cached children. This preprocessing terminates. Indeed (3) implies (1) since $P(u\mid w)\ge h(u)/(R^2h(w))$. The same test works at every later anchor.

Freeze the resulting state for the entire pop. Independently run $M$ trials with that same predictor. Each starts at $z=v=w$, with current anchor $v$. A trial can emit one copy, or none.

1. At $z$, set $r=h(z)/(h(v)q_s(z\mid v))$. A reached denominator is positive. At a leaf, emit it with probability $r/M$ and end the trial.
2. At an internal $z$, if $r<1/2$, first survive with probability $r$. On failure end with no emission and no child batch. On survival reset the anchor to $v=z$ and set $r=1$. This reset does not change the forecasting state.
3. Inspect the children of $z$. If some child $u$ satisfies $h(u)>M h(v) q_s(u\mid v)$, use the first one. End the trial, emitting $z$ with probability $r/M$ and retaining the witness $(v,u)$ with the emission. This includes the case of a witness immediately after a reset.
4. Otherwise sample one child $z'$ with probability $q_s(z'\mid v)/q_s(z\mid v)$ and advance to $z'$, keeping the anchor.

The induction invariant $0\le r\le M$ holds because the child test was passed before sampling, and a reset sets the ratio to one. In particular no acceptance probability is clipped in these trials. A zero-mass internal proposal fails the survival test, and a zero-mass leaf never emits. The copy at $w$ cannot be re-emitted by preprocessing. Each emitted prefix is strictly longer than $w$.

Add all emitted copies to the corresponding multisets. If there was an internal emission, submit exactly one of its witnesses, the first in trial order, for a global predictor update. It satisfies (1) in the unchanged frozen state. Discard the other witnesses. Preprocessing and these global updates share the same budget $H$. Each pop creates at most $M$ active copies, and at most $H$ pops can create any. Thus there are at most $T$ pops. When no active copies remain let $Y$ be the number of leaves with multiplicity. Accept a uniformly selected copy with probability $\min(1,Y/(2N))$, rejecting the round if $Y=0$ or the coin fails.

Each round has its own deterministic cap of $b\lceil 2AnN\rceil$ calls. Guard every new call **before** issuing it, including the first batch. Reject the round on exhaustion if another call would be needed. Reject malformed calculations and enforce the iteration bounds as well. These extra guards never trigger with a valid predictor and uniformly accurate oracle except possibly for the query cap. Run up to $K$ independent fresh rounds, return the first accepted output, and otherwise return a fixed leaf. Under corrupted replies the iteration guards still ensure termination.

## 3. An exact cut calculation

Analyze an **uncapped** round first. Condition on its history just after preprocessing at a pop $w$. Form a conceptual tree of all possible trials by taking the survival branch at each reset with positive ratio. A node is a final stop if it is a leaf or the sibling test stops there. Label zero-oracle nodes as terminal with zero output. If a child has zero proposal probability after the parent passed its test, its oracle value, hence its true mass, is zero. It too may be included as a terminal of zero mass. The resulting first stops $F$ partition the target subtree at $w$. Denote their strict internal ancestors down to and including $w$ by $I$. In particular $w\in I$. A reset alone is not a stop.

For a reached node $z$ with anchor $v$, the probability of the proposal path through $z$, before the survival test at $z$, is
$$
\frac{h(v)}{h(w)}q_s(z\mid v).
$$
It is one at the initial anchor. Ordinary moves telescope the proposal ratios. At a reset, multiplying by $r$ makes the probability exactly $h(z)/h(w)$, which proves the formula for the new anchor. At any $u\in F$ the emission probability in one trial is therefore
$$
\frac{h(u)}{M h(w)} .
\tag{4}
$$
The formula holds also for zero terminals, whose copies are absent. At any internal $y$, including an internal stop, the probability in one trial of inspecting its children is at most $2h(y)/h(w)$. This follows from $r\ge1/2$ at inspection or the just-completed reset. There is at most one inspection per node per trial.

For any leaf $x$ let its current potential be the sum of $P(x)/h(v)$ over current copies $v$ that are prefixes of $x$, including finished leaves. By (4) a pop replaces its contribution in conditional expectation by the same amount. At the end this potential counts copies of $x$. Zero-target leaves never occur. Padding the round to $T$ steps by idle steps gives
$$
\mathbb E Y_x=N P(x),\qquad \mathbb E Y=N.
\tag{5}
$$
No conditioning on the final cost is used.

## 4. Population and cost in one exponential bound

Give each current copy $v$ two weights
$$
m(v)=P(v)/h(v),\qquad d(v)=(n-|v|)m(v).
$$
Their totals start at $N,nN$ and end at $Y,0$. For a pop let $Z_i$ denote trial $i$'s emitted copy with weights zero if absent. By (4),
$$
\sum_i\mathbb E m(Z_i)=m(w),\qquad
d(w)-\sum_i\mathbb E d(Z_i)=
D=\sum_{u\in F}\frac{P(u)}{h(w)}(|u|-|w|)
=\sum_{y\in I}\frac{P(y)}{h(w)}.
\tag{6}
$$
The last equality counts proper ancestors along each path. All expectations in this paragraph are conditional on the frozen state. Let $C_i$ count internal child batches of trial $i$, with $0\le C_i\le n$. The actual batches are at most $1+\sum_i C_i$, including preprocessing. The inspection estimate and $\sum_{u\in F}P(u)=P(w)$ give
$$
1+\sum_i\mathbb E C_i \le 1+2MR(D+m(w))\le (4M+1)R D=A D,
\tag{7}
$$
as $D\ge m(w)\ge 1/R$. Let $Q$ be the cumulative count using this upper bound on actual batches.

We use the elementary estimate $e^x\le 1+x+x^2$ for $0\le x\le1$, obtained by the power series. If conditionally independent $X_i\in[0,2R]$ and a known $a\ge0$ have $a+\sum_i\mathbb E X_i\le b_0\le R$, then for $0<\lambda\le1/(2R)$,
$$
\mathbb E\exp\!\left(\lambda(a+\sum_i X_i-b_0)\right)\le
\exp\!\left(2\lambda^2 R^2\right).
\tag{8}
$$
Indeed multiply the expectation bounds, use $1+x\le e^x$, and note $\sum_i\mathbb E X_i^2\le2R\sum_i\mathbb E X_i\le2R^2$. Independence refers to the frozen trials, not to a trial and its cost.

For population take $X_i=m(Z_i)$, $a=0$, $b_0=m(w)$. For cost take
$$
X_i=\frac{d(Z_i)+C_i/A}{n},\quad a=\frac{1}{An},\quad b_0=\frac{d(w)}{n}.
$$
Then $X_i\le R+1/A\le2R$, and (6)–(7) give the needed drift. The evolving potential is the remaining depth weight plus accumulated batches divided by $A$, all divided by $n$. Its final value is $Q/(An)$. Iterating (8) for $T$ steps gives, for $U=Y$ and separately for $U=Q/(An)$,
$$
\mathbb E e^{\lambda(U-N)}\le e^{2\lambda^2 R^2 T}.
$$
By construction $N^2\ge8R^2 T L$: to check this, use half of $N^2$ for each of $8R^2NL$ and $8R^2MHL$. Take $\lambda=N/(4R^2T)$. Thus
$$
\Pr[Q>2AnN]\le e^{-L},\qquad
\frac{\mathbb E(Y-2N)_+}{2N}
\le \frac{\exp(-N^2/(8R^2T))}{2N\lambda}\le e^{-L}.
\tag{9}
$$
Here $x_+\le e^{\lambda x}/\lambda$ and $1/(2N\lambda)\le1/(4L)$.

By (5) the ideal acceptance mass per leaf is $P(x)/2$. Clipping and the cap only delete mass, at most $2e^{-L}$ in total by (9). For the cap, use identical coins to couple the implemented process with the uncapped one until the next query would exceed its budget. The lost **clipped** acceptance is at most one on this event. The actual per-round acceptance is at least $1/4$. Its conditional law is within $4e^{-L}$ of $P$ in TV, since $P$ is a mixture of that law and the normalized deleted mass with weight at most $4e^{-L}$ on the latter. Independent repetition adds at most $e^{-K/4}$. This proves Theorem 1.

## 5. Forecasters and computation

### 5.1 Finite classes and a one-sided conditional test

For a finite class of size $S$, take the **mean of the conditional laws** of the surviving candidates at each anchor. Complete any conditional at a null anchor arbitrarily. For a witnessed pair $(v,u)$, keep precisely the candidates with
$$
P_i(u\mid v)>2 q_s(u\mid v).
$$
The truth survives and fewer than half the candidates survive by summation, since the positive surviving set has average strictly above twice the global mean. If the mixture assigns zero then every candidate assigns zero, so such a witness cannot arise. Thus $H=\lfloor\log_2 S\rfloor$ suffices with $\kappa=2$. There is **no lower filter on $h(v)/P_i(v)$**. Averaging conditionals is crucial. Dividing the mean joint mass by the mean anchor mass reweights the class in favor of candidates overestimating the anchor.

For example, take an anchor of true mass $1/100$ and an extension of conditional probability one under the true law. Of four candidates, three have exactly these two masses and the fourth puts unit mass on the anchor and none on the extension. The three can differ elsewhere. The conditional mean is $3/4$, whereas the ratio of means is $3/103$. Even with $h=P$, the ratio of means would flag a factor-two violation without removing half of the candidates. The corrected rule uses the first mean throughout a phase, inducing a coherent distribution below its initial anchor.

### 5.2 Log loss and two-sided covers

Suppose a conditional online learner guarantees, on **any** sequence of $j$ feedback extensions,
$$
\sum_{i=1}^j\log\frac{P(u_i\mid v_i)}{q_{s_i}(u_i\mid v_i)}\le B(j).
$$
It suffices to take any $H$ for which $B(j)\le j\log\kappa$ for every $j>H$. Feedback would make each summand strictly larger than $\log\kappa$. A Bayes mixture over models, updating by the likelihood of the selected extension given its anchor, has cumulative loss equal to minus the log of the prior average of the products of these conditional probabilities. This algebra holds for adaptive selection. No likelihood assertion about the data-collection protocol is needed.

If a reference law $Q$ satisfies $Q(x)/\alpha\le P(x)\le\alpha Q(x)$ at every leaf, the same inequalities hold at every prefix by summation. Consequently $Q(u\mid v)\ge P(u\mid v)/\alpha^2$ for each positive target anchor. A uniform prior over $S_\alpha$ such cover centers gives $B(j)=\log S_\alpha+2j\log\alpha$, with $\kappa=2\alpha^2$ and $H=\lfloor\log_2 S_\alpha\rfloor$. More generally the logarithm can be replaced by minus the log prior mass of that multiplicative neighborhood of the target, using a worst-case lower mass over targets. It is the **conditional** domination that matters, so absolute two-sided covers are sufficient and not required. A finite leaf space has finitely many supports. A family whose masses approach zero can nevertheless have an infinite two-sided cover number at fixed factor even within a common positive support.

### 5.3 Arbitrary mixing weights, including boundary points

Consider all mixtures of $d$ known laws with weights in the probability simplex. Let $U$ be their uniform mixture. Replace the target by $P'=(1-\beta)P+\beta U$ and the oracle by $h'=(1-\beta)h+\beta U$ with $\beta=\delta/2$. The same $R$ and exact-leaf conditions hold, the oracle needs at most one original call per query, and the change costs at most $\beta$ in TV. Every component is bounded above by $dU$. Round each weight down to a multiple of $1/l$ and distribute the leftover units to the largest fractional parts, with $l=\lceil2d^2/\beta\rceil$. The $\ell_1$ weight change is at most $d/l$, hence the smoothed leaf error is at most $\beta U/2$. This gives a factor-two cover with at most $(l+1)^d$ elements, even with zero component probabilities. The resulting mistake bound is independent of length. For mixtures an even simpler alternative is often better: propose directly from $U$ and accept with probability $P(x)/(dU(x))$ using the exact leaf reply. It accepts with probability $1/d$. This alternative illustrates why the mistake budget need not be the smallest complexity parameter of a given class.

### 5.4 A polynomial-time conditional learner for log-concave segment likelihoods

Consider models $P_\theta$ indexed by $\theta\in\mathbb R^d$, with $\|\theta^\star\|_2\le B$. Assume positive conditionals and differentiable **concave** functions $f_{vu}(\theta)=\log P_\theta(u\mid v)$, with gradients bounded in Euclidean norm by $G$. Assume conditional probabilities and gradients can be computed in polynomial time. Use the current point $z$ of a cutting-plane feasibility method as the predictor, including at new anchors. A witness for $\kappa=2$ satisfies
$$
\nabla f_{vu}(z)^\top(\theta^\star-z)\ge f_{vu}(\theta^\star)-f_{vu}(z)>\log 2.
\tag{10}
$$
Thus every returned halfspace through $z$ contains the same ball of radius $\rho=\log(2)/(2G)$ about $\theta^\star$. If $G=0$, the conditional laws are constant in the parameter and need no updates. Start with the box of radius $B+\rho$. An oracle query point is held fixed through all simulation steps until a witness actually occurs. If no witness is found the learner has no reason to advance.

In the real arithmetic model the deterministic volumetric cutting-plane bound of Vaidya gives
$$
H=O\!\left(d\log(2+dBG)\right)
$$
when $BG\ge1$, and for all $B,G$ one may simply use $O(d\log(2+d(1+BG)))$. We use the standard $O(d\log(dR_{\rm box}/\rho))$ bound for separation calls with a promised ball. See [Vaidya, 1996, pp. 291–293](https://lic225.github.io/vaidya/cutting_plane_MP96.pdf#page=1) and [Jiang, Lee, Song and Wong, §4 and Appendix A](https://arxiv.org/pdf/2004.04250#page=27) for the cutting-plane setting and volumetric method. To see why incomplete separation suffices, regard the unknown ball itself as the feasible body. Whenever feedback is supplied, (10) is a valid separating cut for that fixed ball. Every finite transcript of feedback is a possible prefix of a separation run. No certificate of feasibility is requested by the sampler. A strict separating interface may place the threshold at $\log(2)/4$ in the linear functional $\nabla f_{vu}(z)^\top(\theta-z)$. The whole ball scores above $\log(2)/2$ and $z$ scores zero. A correct deterministic method cannot certify an empty interior, and a returned query inside the ball can never receive feedback. All bookkeeping between separation calls is polynomial. One may instead use the elementary central ellipsoid update below, at the expense of an extra factor $d$ in the number of cuts.

For $d\ge2$, an ellipsoid with center $z$ and positive definite shape $D$ facing inward normal $a$ sets $p=Da/\sqrt{a^\top D a}$ and updates
$$
z'=z+p/(d+1),\qquad
D'=\frac{d^2}{d^2-1}\left(D-\frac{2}{d+1}pp^\top\right).
$$
In unit-ball coordinates rotate the normal to the first axis. At coordinate $t\in[0,1]$ the remaining squared radius is at most $1-t^2$. Substitution into the new ellipsoid gives $1-2(d+1)t(1-t)/d^2\le1$. Its log volume ratio equals
$$
-\log(1+1/d)+\frac{d-1}{2}\log(1+1/(d^2-1))
\le-\frac{1}{2(d+1)}.
$$
The inequality uses $\log(1+x)\ge x/(1+x)$ for the first term and $\log(1+x)\le x$ for the second. Starting from the Euclidean ball of radius $B+\rho$ gives at most $\lceil2d(d+1)\log((B+\rho)/\rho)\rceil$ cuts by comparison with the preserved ball. In one dimension bisect the interval.

For softmax next-token probabilities proportional to $\exp(\theta^\top\phi(z,a))$ with fixed, polynomial-time computable $\|\phi(z,a)\|\le F$, the segment log likelihood is a sum of affine functions minus log-sum-exponentials. Its gradient is a sum of observed features minus conditional means, bounded by $G=2nF$. The volumetric bound gives the query dependence $\widetilde O(bnR^5\sqrt d)$ at constant tolerance for polynomially bounded $B,F$, without enumerating any net. In particular the predictor may be improper for a finite parameter grid. The implementation prices exact conditional probability and log-likelihood gradient evaluations as oracle operations. Equivalently for the softmax example we allow exact arithmetic, comparisons and exponentials at unit cost as well as exact coin operations. Each segment evaluation needs at most $n$ next-token distributions and their feature vectors. The bound concerns this model, with no assertion about floating-point stability or arbitrary black-box optimization oracles.

## 6. Average error and the necessity of sibling information

Call an internal parent bad when at least one child violates the multiplicative bounds. Continue to require exact leaves, nonnegative replies and a correct root. Suppose
$$
\Pr_{X\sim P}[\text{some prefix of }X\text{ is a bad parent}]\le\varepsilon.
\tag{11}
$$
**Theorem 2.** Under (11) the same capped sampler is within
$$
\delta/2 + K(4M+1)RN\varepsilon
$$
of $P$ in TV. This introduces no explicit length factor beyond what may already enter the prediction budget.

For the proof only, clamp every reply into $[P(y)/R,RP(y)]$. Call this new map $h_0$. Use an uncapped round with $h_0$ first. For any internal $y$ of positive target mass, track the potential
$$
\Phi_y=\sum_{v\text{ current},\,v\preceq y}1/h_0(v)
$$
including multiplicities. It starts at $N$. When a popped $w$ is a prefix of $y$, exactly one of two things happens. If $y\in I$ for its cut, no replacement prefix of $y$ is made, so the potential drops by $1/h_0(w)$. Otherwise some stopped node is a prefix of $y$ and (4) restores exactly $1/h_0(w)$ in conditional expectation. Unrelated pops have zero effect. Thus
$$
\mathbb E\sum_{\text{pops with }y\in I}1/h_0(w)\le N.
\tag{12}
$$
In particular the expected number of pops at $y$ itself is at most $Nh_0(y)$, since preprocessing makes $w\in I$. Internal copies of $y$ inserted as stops must eventually be popped. Their count is at most the pop count, with the difference given by the $N$ initial copies if $y$ is the root. By (4) this gives
$$
\mathbb E\sum_{\text{pops with }y\in F} h_0(y)/h_0(w) \le Nh_0(y).
\tag{13}
$$
The probability of a child inspection in a trial, (12), and (13) now bound expected child batches at $y$ by $2MN h_0(y)$ in each of the two cases $I,F$, plus at most $N h_0(y)$ preprocessing batches. For zero target mass a node can never have its children queried: zero probability of surviving or emitting is sufficient. Thus the bound $(4M+1)NR P(y)$ holds for every parent.

Use identical coins to couple the capped run on the original replies to the capped run on clamped replies. A discrepancy requires some child query at a bad parent, and the corresponding uncapped clamped run also reaches the first such query. Any queried parent is reached down a chain of inspected ancestors, including ancestors processed in earlier pops. It suffices to sum over prefix-minimal bad parents. Their cylinders are disjoint and have total $P$-mass at most $\varepsilon$. A union bound over $K$ fresh rounds and Theorem 1 finish the proof. In particular the clamp is never needed by the algorithm. For $R>1$ a sufficient condition is
$
\mathbb E_{X\sim P}\sum_{t=0}^{n-1}\sum_{a\in\Sigma}
\left|\log\frac{h(X_{1:t}a)}{P(X_{1:t}a)}\right|\le\varepsilon\log R.
$
Every child of each parent is included, even the sampled child. Use ratio one at two zeros and infinite error at a support mismatch. A bad parent forces a summand above $\log R$, so Markov's inequality gives (11). Omitting the sampled child would fail already for a point target on $00$ with $h(0)>R$ and all other replies exact.

**On-path control alone.** On the binary tree take all $2^n$ point targets. Reply one at every internal node regardless of the target, and truthfully on every leaf. Along the target path the error is identically zero. A reference with every leaf reply zero makes any algorithm using at most $q$ queries test at most $q$ possible points and output at most one further guess, for any fixed coins. Truncate this reference simulation after $q$ calls even if the reference itself violates the promise. Average over the coins and a uniform target. TV error $\le\delta$ at every point demands $q\ge(1-\delta)2^n-1$. In particular even the relaxed tolerance $1/2$ requires $2^{n-1}-1$ calls. This obstruction uses a possibly incoherent oracle, as allowed in the question.

## 7. Exact small classes and a lower bound from disjoint disagreements

Two elementary alternatives complement the conditional reduction.

**Elimination.** For $S$ distinct explicit laws, choose two survivors, find a leaf where they differ and filter by the exact normalized response. This retains the truth and removes at least one candidate. At most $S-1$ queries suffice to identify the target, hence to sample exactly. In the separate model where leaf values share one unknown positive scale, two distinct normalized laws have a nonzero two-by-two minor on some pair of leaves, since otherwise they would be proportional. Query both. Require the same zero pattern as the response pair **and** zero cross product with it. A nonzero reply pair cannot be collinear with both chosen rows. For a double-zero reply neither chosen row has the same zero pattern. Thus at most $2(S-1)$ queries suffice. Without checking the zero pattern a double-zero reply always passes the cross product. The particle bounds above use normalized exact leaves.

**Disjoint disagreement lower bound.** Suppose $m$ target-oracle pairs have disjoint target events $E_i$ of probability at least $p$ under their respective laws and the disagreement sets between their oracles and a fixed reference are pairwise disjoint. A query on the reference transcript can touch at most one disagreement set. On untouched instances the output with those coins is the same and can hit at most one of the events. As in the point example,
$$
q\ge (p-\delta)m-1.
\tag{14}
$$
The reference need not be admissible. This is a sampling version of a star obstruction, with an explicit target-mass requirement.

**Theorem 3.** For fixed $R>1$, fixed $0<\delta\le1/4$ and a fixed alphabet of size at least two, the worst-case query complexity for $2\le S\le n$ is $\Theta_{R,\delta}(S)$. The pinned Theorem 4.12, Case 2, already gives the small-class lower construction at its parameters. We include a proof for all fixed $R>1$.

Choose a constant $0<a\le1/2$ with $(1-a)^{-1}\le R$ and an integer $D$ with $(1-a)^D\le1/2$. Let $m=\min(S,\lfloor n/D\rfloor-1)$ when positive. Use $D$ independent blocks each of length $m+1$, padding with ones. In target $i\in\{1,\ldots,m\}$ each block equals all ones with probability $1-a$, or $1^i0^{m+1-i}$ with probability $a$. On an incomplete nonempty all-ones block after $j$ completed all-ones blocks, answer $(1-a)^{j+1}$. The true probability is this or $(1-a)^j$. At block boundaries and through padding use the exact probabilities. On a prefix with a zero use its exact mass. These replies agree with a common reference on all-ones prefixes. Elsewhere the reference is zero. Any disagreement identifies $i$ from the first zero in a modeled block. Events of at least one marked block with all marks of type $i$ are disjoint and have probability at least $1/2$. Equation (14) yields $q\ge m/4-1$. For $n\ge4D$ we have $m\ge S/(2D)$ if $S\le n$. For small $m$ or $n$ two distinct point targets require at least one query. Padding the class with arbitrary additional distinct laws does not reduce a lower bound because the reference-transcript argument allows any side information common to all instances. Together with elimination this proves the claim.

**Envelope alternative.** For any class set $U(x)=\sup_{P}P(x)$ and $Z=\sum_x U(x)$. Propose $U/Z$ and accept with probability $P(x)/U(x)$. This gives an exact draw conditional on success, and a cap of $\lceil Z\log(1/\delta)\rceil$ trials with fixed fallback costs at most $\delta$ in TV. The logarithm of this Shtarkov normalizer is minimax pointwise log-loss regret: any proposal assigning at least $U(x)/c$ pointwise needs $c\ge Z$, with equality for the envelope proposal. Computing and sampling it may be expensive.

## 8. Scope

The statistical reduction, the class constructions and the oracle interfaces above are the asserted results. They do not determine the full crossover to quadratic cost, a tight instance-by-instance capacity, or computational efficiency for arbitrary classes given only an empirical risk minimization oracle. A learner constrained to one fixed parameter for all future anchors or denied the ability to evaluate segment probabilities need not implement the interface. The calculations are information-theoretic unless a computation model is specified.
