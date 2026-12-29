# Nonstationary linear bandits with adaptive menus

## 1. Two different answers for a known and an unknown path budget

We study FRL-637 and the general compact-set question of Hu, Yao, Zhang and Zhou, *Dynamic Regret for Non-Stationary Linear Bandits via Misspecification Reductions*, arXiv:2607.02891v1, pp. 3–5 and 17. Their general menus can depend on the past. Their separate finite-action result assumes an oblivious adversary. We keep those protocols distinct.

Let $T,d\ge1$. Parameters in the Euclidean unit ball are fixed before play. At time $t$ a nonempty compact set of actions in the same ball is determined from the interaction history, possibly using further randomization, before the learner's fresh action draw. The selected action $a_t$ yields a reward with conditional mean $\theta_t^\top a_t$ and conditionally centered 1-subgaussian noise given the action and all pre-reward information. The learner sees the set before acting. Put
$$
 V=\sum_{t<T}\|\theta_{t+1}-\theta_t\|_2,\qquad
 R_\pi(P)=\sup_{V\le P}\mathbb E_\pi\sum_{t=1}^T
 \bigg(\max_{a\in\mathcal A_t}\theta_t^\top a-\theta_t^\top a_t\bigg),
$$
taking the supremum over all admissible paths, menu protocols and noises. The learner in this notation is a fixed policy. It may contain tuning constants. In comparing two budgets for the same $\pi$ we do not change them.

**Proposed theorem.** Suppressing logarithms in $2T$, for a known upper bound $P$ and every $d$,
$$
 \inf_\pi R_\pi(P)=\widetilde\Theta\left(
 \min\{T,\ d\sqrt T+d^{2/3}P^{1/3}T^{2/3}\}\right).                \tag{1}
$$
The infimum allows tuning to $P$. This gives dimension exponent $2/3$ in the interior drift regime. The upper bound is information-theoretic and uses an exponential net. It neither estimates a block misspecification level nor aggregates several bandit learners.

For one policy across budgets and $d\ge3$ there is a sharper description. Write $R=R_\pi(0)$. Up to absolute positive constants, every such policy obeys, simultaneously for $P\ge0$,
$$
 R_\pi(P)\ \gtrsim\ \min\{T,\ R+dT\sqrt{P/R}\}.                    \tag{2}
$$
Conversely for any $d\sqrt T\le B\le T$ one policy, with no access to $P$, satisfies
$$
 R_\pi(P)\ \lesssim\ \log^2(2T)\min\{T,\ B+dT\sqrt{P/B}\}.          \tag{3}
$$
The lower bound uses the actual worst stationary regret. For example a policy with $R=\widetilde O(d\sqrt T)$ must pay, up to logs and saturation, at least $\sqrt d\,P^{1/2}T^{3/4}$ in the drift term. At fixed $d=3$ and $P=1$ this separates $T^{3/4}$ from $T^{2/3}$. Thus no single policy attains (1) across budgets in this protocol. The additive stationary term in (1) matters even to the formulation of that question.

The lower bound in (2) uses finite menus of at most $1+2^{d-1}$ actions and bounded Bernoulli rewards. The menu rule can read past actions and realized rewards. It is the same rule in two experiments whose **entire observable histories agree in distribution**. This is a restriction on adaptation to changing preferences when there can also be changes in the available choices. In §8 we prove a complementary proposal. For arbitrary menus fixed in advance one policy adapts to both path length and the number of stationary pieces at the compact-set minimax rates. This does not optimize the action-count dependence in the source's separate finite-action theorem.

## 2. A single exponential-weights procedure

We use the changing-set linear experts of [Bubeck, Cesa-Bianchi and Kakade, §3.2](https://proceedings.mlr.press/v23/bubeck12a/bubeck12a.pdf#page=7). Their example already has an expert optimize its vector over each new context set. They rebuild exploration on the current recommendations and give order $\sqrt{dT\log N}$ against $N$ experts. For a known number $m$ of blocks, strings of $m$ net labels are themselves experts, with log count of order $md\log(2T)$. Thus in the bounded noiseless case their method already supplies the tracking step for the known-budget bound below. We give the conditional calculation with noisy rewards, clipping and a fixed-share update so the same learner can be compared with many block counts.

Use $L=1+\log(2T)$ and $H=1+\sqrt{12L}$. Take a deterministic $1/T$-net $\mathcal N$ of the parameter ball of cardinality at most $(1+2T)^d$ by the disjoint half-radius ball argument. Every expert $v\in\mathcal N$ proposes a maximizer $a_t(v)$ of $v^\top a$ on the current set. Exact maximization and exponential time are allowed. With compact menus in the Hausdorff Borel space take a measurable tie rule, for instance successive coordinate minimization on the successive maximizer sets. The measurable maximum theorem applies successively to these nonempty compact-valued correspondences.

Maintain a distribution $p_t$ over experts, initialized uniformly. Let $0<\eta\le1/(4dH)$, and set
$$
 \gamma=\max\{2dH\eta,\ 1/(2T)\}\le1/2.
$$
At each round take the distribution $\mu$ on proposed vectors induced by $p_t$. On this finite support take a distribution $\nu$ maximizing the determinant of its second moment **on the span**. If the span is zero use any proposal. For positive rank $r$, a positive determinant is possible by spanning. Writing $M$ for an optimal moment and taking the right derivative of log determinant towards a point mass gives
$$
 a^\top M^{-1}a\le r\le d
$$
for every proposal. Indeed the derivative is $\operatorname{tr}(M^{-1}(aa^\top-M))\le0$. This is the classical equivalence of optimal design criteria. A measurable choice is possible on each rank stratum, for example by taking the first independent ordered basis, using Gram-Schmidt and applying the measurable maximum theorem on the finite simplex with a fixed tie rule.

Draw $a_t$ from $q=(1-\gamma)\mu+\gamma\nu$. For $G=\mathbb E_q[aa^\top]$, all inverses here are on the span and zero on its orthogonal complement. If the reward is $Y$, use
$$
 h_t(v)=a_t(v)^\top G^\dagger a_t\,[Y]_{[-H,H]},\quad
 p'_t(v)=\frac{p_t(v)\exp(\eta h_t(v))}
 {\sum_u p_t(u)\exp(\eta h_t(u))},\quad
 p_{t+1}=(1-\sigma)p'_t+\sigma\,{\rm Unif}(\mathcal N),\qquad
 \sigma=1/(2T).
$$

### 2.1. Tracking arbitrary fixed expert paths

It suffices to analyze $d\le\sqrt T$, as outside this range the trivial bound suffices for (1) and there is no nontrivial choice of $B$ in (3). Condition on the pre-draw information. By comparison of positive definite moments on the span and Cauchy,
$$
 |a^\top G^\dagger a'|\le d/\gamma,\quad
 |\eta h_t(v)|\le1/2,\quad
 \mathbb E\sum_v p_t(v) h_t(v)^2
 \le H^2\operatorname{tr}(G^\dagger\mathbb E_\mu aa^\top)
 \le2dH^2.                                                        \tag{4}
$$
For the second moment, average first over the played action, replacing the squared clipped reward by $H^2$. Without clipping, the score expectation equals $a_t(v)^\top\theta_t$, because $G^\dagger G$ projects onto the span. The conditional clipping bias per score is bounded by
$$
 \frac d\gamma\int_{H-1}^\infty 2e^{-s^2/2}\,ds
 \le \frac{2d}{\gamma}e^{-6L}.
$$
Its sum over the horizon is below one even with the extra factor two for comparing scores. The zero-span round has all scores and means zero.

Fix any deterministic expert path with $m$ constant pieces. The fixed-share inequality gives pathwise
$$
 \sum_t\left(h_t(v_t)-\sum_v p_t(v)h_t(v)\right)
 \le\frac{m\log(2T|\mathcal N|)+1}{\eta}
     +\eta\sum_{t,v}p_t(v)h_t(v)^2.                                \tag{5}
$$
Indeed form the prior on paths by the same uniform restart transition at each step. Its mass on this path is at least $|\mathcal N|^{-1}(\sigma/|\mathcal N|)^{m-1}(1-\sigma)^{T-1}$. The log of its exponential moment of total score is the sum of the log normalization factors by forward recursion, for the realized score sequence. Use $e^u\le1+u+u^2$ for $|u|\le1/2$ and $\log(1+v)\le v$, and lower bound by the single path. This yields (5) since $-(T-1)\log(1-\sigma)\le1$.

The expected gap of $\mu$ versus actual play costs at most $2\gamma$ per round. For $m$ balanced time blocks take $v$ on each to be a nearest net point to the **first** parameter in the block. These expert labels are fixed in advance. Their recommendations are predictable functions of the current menu. The instantaneous approximation gap is at most twice the distance between $v$ and the current parameter by the two maximization inequalities. Thus the total approximation cost is at most $2+2\lceil T/m\rceil P$. Combining this with (4) and (5) gives, for a numerical constant $C$,
$$
 R_\pi(P)\le C\left(1+\frac{mdL}{\eta}+\eta d H^2 T+\frac{TP}{m}\right)
 \quad(1\le m\le T).                                              \tag{6}
$$
We used $\log(2T|\mathcal N|)\lesssim dL$. No comparator depending on future realized menus appears. This avoids both a conditional expectation problem and the extra dimension cost of converting uniform error into linear estimation error. The comparison is with a policy that acts on each new set, even when its label is fixed.

### 2.2. Tuning for a stationary regret target

Set $\eta=B/(4dHT)$. Since $H\lesssim \sqrt L$ and $d^2 T/B\le B$, (6) gives
$$
 R_\pi(P)\lesssim L^{3/2}
 \left(B+\frac{d^2 T m}{B}+\frac{TP}{m}\right).
$$
Take $m=\max(1,\lceil\sqrt{PB}/d\rceil)$ for the analysis only. If this exceeds $T$, the trivial $2T$ is adequate since $dT\sqrt{P/B}\ge T$ then. Otherwise rounding costs at most one extra $d^2T/B$. This proves (3). In particular the actual policy never receives the number of blocks $m$. Given $P$ take
$$
 B=\max\{d\sqrt T,\ d^{2/3}P^{1/3}T^{2/3}\}
$$
when $B\le T$, using the trivial bound otherwise. Then $dT\sqrt{P/B}\le B$. This proves the upper bound in (1).

### 2.3. Finite-menu scope

The upper bound is uniform over set cardinality. For small menus in the oblivious model, the sharper stationary dependence involving $\log K$ is an important separate issue. We do not optimize that dependence. Nor do we obtain polynomial running time in $d$. In particular, the expert updates exploit a distribution over all discretized parameters, not just the minimizer of an online regression problem.

## 3. Matching lower bound with known budget

We include the familiar hypercube calculation to specify small and large budgets. Fix a number $1\le S\le T$ of balanced blocks and set $h=\lceil T/S\rceil$. On each block independently choose a uniform sign vector $\xi\in\{-1,1\}^d$ and parameter $\delta\xi/\sqrt d$, where
$$
 \delta=\frac18\min\{1,d/\sqrt h\}.
$$
Offer all $2^d$ sign vectors divided by $\sqrt d$. Use independent standard Gaussian noise. These paths have variation at most $2\delta(S-1)$. Fix all signs except coordinate $i$ in a given block. Before any action in that block the two histories for the possible signs have KL divergence at most $2h\delta^2/d^2$, by the Gaussian chain rule. The chosen action at each observation contributes at most $2\delta^2/d^2$ and there is no discrepancy before the block. By Pinsker the total variation distance is at most $1/8$. Even with all other signs given, either choice therefore has average sign-error probability at least $7/16$. Here the average is over the two hypotheses at equal prior. Each error contributes $2\delta/d$. The expected regret over the prior is at least $7\delta T/8$, so a fixed path suffices.

Use
$$
 S=\max\{1,\lfloor\min\{T,(P\sqrt T/d)^{2/3}\}\rfloor\}.
$$
For $S=1$ feasibility is automatic. Otherwise $2\delta S\le d S^{3/2}/(4\sqrt T)\le P$. Since $h\le2T/S$ and flooring a number at least one loses at most a factor two, this gives the lower bound in (1), including saturation. Fixed menus are a subfamily of the adversarial-menu model. If actual changes of menus are desired, append the zero action in every other round. A zero play gives no information and incurs $\delta$ regret, equivalent to assigning independent random signs on all coordinates for that prediction.

The Gaussian version is for the catalogue's subgaussian model. For the bounded rewards of Assumption 3 in Hu et al., the same lower rate holds at $d\ge2$. Use $m=d-1$, $a=(1/2,v/2)$ and $\theta=(1/2,\delta u)$ with $u,v$ normalized $m$-sign vectors and $\delta=\min(1,m/\sqrt h)/16$. Use Bernoulli rewards. The means lie between $1/8$ and $3/8$, with discrepancy $\delta/m$ on a sign flip. The per-round divergence is at most $16\delta^2/m^2$ by the binary bound in §5. Thus total variation before any decision is less than $1/4$, and a wrong sign costs $\delta/m$. Use the same $S$ formula with $m$ in place of $d$. Since $m\ge d/2$ this changes only absolute constants.

The need to choose one policy for several budgets creates an additional lower bound. In §§4–6 all outcomes are binary.

## 4. A family of menus with identical observable laws

Let $m=d-1\ge2$ in §§4–6. Fix $0<\delta\le1/8$ and $1\le S\le T$. Set $g=\delta/64$ and divide the horizon into $S$ deterministic balanced blocks. Compare the following environments.

* The stationary parameter is $(1/2,0)$ in $\mathbb R\times\mathbb R^m$.
* In block $j$ the alternative parameter is $(1/2,\delta U_j)$, with the $U_j$ independent and uniform on $\mathcal U=\{-1,1\}^m/\sqrt m$. The entire array is drawn before play.

Use the **same** deterministic menu protocol under both hypotheses. At a round in block $j$, compute from past actions and observations the posterior of $U_j$ in the alternative experiment. Denote its mean by $\mu$ and its second-moment matrix by $M$. This computation does not need the learner's randomization law. Start a block with the uniform law. After a played action and reward bit, multiply the weights by the corresponding Bernoulli likelihoods and renormalize. This update applies under the alternative even conditional on the learner's private seed, since its choices given the seed and history convey no additional parameter information. The procedure is also just a well-defined function of history under the stationary law.

Let $Q$ be orthogonal projection onto the span of $\mu$ and the eigenspaces of $M$ with eigenvalues strictly greater than $16/m$. Let $F=I-Q$. Then
$$
 \operatorname{rank}Q\le1+m/16,\qquad F\mu=0,\quad
 u^\top F M F u\le16/m \quad(\|u\|\le1).                            \tag{7}
$$
Indeed $\operatorname{tr}M=1$ and the range of $F$ lies in the low-eigenvalue subspace. Include a safe action $a_0=(1/2,0)$ and the risky actions
$$
 a_v=(1/2-2g,Fv/2),\qquad v\in\mathcal U.                            \tag{8}
$$
Duplicate vectors can be identified. Menus are finite and predictable. The rule uses no actual hidden direction or fresh draw. Actions and parameters have norm at most one. After the current action is chosen, generate a Bernoulli bit of mean equal to the current inner product using a fresh independent uniform draw. These means are in $[1/8,3/8]$, so all histories of bits have strictly positive likelihood for any prescribed action sequence and noise meets the subgaussian assumption.

For the safe action the mean is always $1/4$. For a risky action it is $1/4-g$ under stationarity. Under the alternative the conditional mean given a hidden direction is
$$
 1/4-g+(\delta/2) U_j^\top Fv.
$$
Averaging over the posterior gives **exactly** $1/4-g$ by (7). A mixture of Bernoulli laws is determined by its mean. Induction over the rounds gives identical laws of the complete observable history under the alternative mixture and the null, including the learner's seed. This holds for any policy using that same seed distribution in both experiments.

Let $N_j$ count risky plays in block $j$. The stationary regret on these menus is $g\sum_j\mathbb E N_j$, hence
$$
 \sum_j\mathbb E N_j\le R/g                                          \tag{9}
$$
under either experiment. Here $R=R_\pi(0)$ is the learner's worst stationary regret. In contrast, the instantaneous oracle under the alternative can use the feasible vector with $v=U_j$. Conditionally on observable history before the action, the learner's expected mean is at most $1/4$. Its expected regret is therefore at least
$$
 \frac\delta2\,\mathbb E[\|F U_j\|^2\mid\text{history}]-g.            \tag{10}
$$
It remains to control how much of the hidden direction the discarded low-dimensional space can capture.

## 5. Why the oracle still gains

Write $\nu$ for the uniform law on $\mathcal U$. For any fixed orthogonal projection $Q$ of rank $r$,
$$
 \mathbb E_\nu e^{(m/8)\|QU\|^2}\le (4/3)^{r/2}.                    \tag{11}
$$
To prove it, take a standard Gaussian vector $G$ in $\mathbb R^m$. Conditional on $U$, the left exponential is the expectation over $G$ of $\exp(\sqrt m\, G^\top Q U/2)$. Conversely, conditional on $G$ the independent signs give a product of hyperbolic cosines bounded by $\exp(\|QG\|^2/8)$ since $\cosh t\le e^{t^2/2}$. Integrating the $r$ squared standard normals gives (11).

At a fixed history the posterior $p$ can depend on $Q$. The elementary entropy inequality $\mathbb E_p f\le {\rm KL}(p\|\nu)+\log\mathbb E_\nu e^f$ follows by tilting $\nu$ by $e^f$ and using nonnegativity of relative entropy. Apply it pointwise with the projection selected at that history. By (7), (11), $\log(4/3)\le1/3$ and $m\ge2$,
$$
 \mathbb E_p\|QU\|^2
 \le\frac{8}{m}{\rm KL}(p\|\nu)+\frac{4r}{m}\log(4/3)
 \le\frac{8}{m}{\rm KL}(p\|\nu)+\frac34.                            \tag{12}
$$
The pointwise step avoids any independence requirement on the estimated subspace. In particular matching the observable marginal laws does not imply that the posterior itself stays uniform.

Let $I_t$ be the expected KL of the current posterior from $\nu$ before action $t$ in block $j$. It starts at zero each block. Its increase in expectation is the expected KL of the conditional bit law at the true direction from the posterior predictive bit law. This is the chain rule for mutual information, or follows by taking expectations of the log of the likelihood update in §4. The safe action contributes zero. For a risky action, writing $q=1/4-g$, the bound
$$
 {\rm kl}(p',q)\le (p'-q)^2/[q(1-q)]
$$
follows from $\log x\le x-1$. Averaging over the hidden direction and using $q(1-q)\ge1/16$ and (7) gives contribution at most $64\delta^2/m$ per risky play. Thus in this block
$$
 I_t\le \frac{64\delta^2}{m}\mathbb E N_j.
$$
This upper bound includes later risky plays by nonnegativity. Since block sizes are at most $2T/S$, (9) implies
$$
 \frac1T\sum_{t=1}^T I_t
 \le\frac{128\delta^2 R}{m S g}.
$$
Consequently the time-average expectation of $\|F U_j\|^2$ is at least
$$
 \frac14-\frac{2^{16}\delta R}{m^2 S}.                            \tag{13}
$$
If $\delta R\le 2^{-19}m^2 S$, this is at least $1/8$. Equation (10) gives expected regret at least $3\delta T/64$ in the alternative mixture.

Every sampled path has variation at most $2\delta(S-1)$. The menus are computed from the mixture rule under **every** fixed path. Since we evaluated expected regret under the prior and actual play, some deterministic path in its finite support has regret at least as large. Choosing it before play does not change the menu rule. The adversary has not adapted the parameter path to any action.

### 5.1. A direct second-moment proof in dimension three

For the smallest dimension used in (2) there is a useful shortcut that avoids entropy and Gaussian integration. Rotate the four possible hidden unit vectors to the two signed coordinate axes in the plane. Here $16/m>1$, so $F$ projects off just the posterior mean (and is the identity if it vanishes). Write $f_i=\|F u_i\|^2$, $0\le f_i\le1$, so $\sum_i f_i=2\operatorname{tr}F\ge2$. For posterior weights $p_i$ set $W(p)=\sum_i(p_i-1/4)^2$. From $p_i+2(p_i-1/4)^2\ge1/8$,
$$
 \sum_i p_i f_i\ge1/4-2W(p).
$$
Thus the conditional gain of the feasible oracle in (10) is at least $7\delta/64-\delta W(p)$.

For the chosen action let $b$ be its risky indicator, $q$ the predictive one-bit probability, $q_i$ the conditional one-bit probability. Bayes' rule gives posterior coordinates $p_i q_i/q$ after one and $p_i(1-q_i)/(1-q)$ after zero. Their weighted mean is $p_i$. Expanding squares gives the exact conditional increase
$$
 \mathbb E[W(p_+)\mid p,\text{action}]-W(p)
  =\sum_i\frac{p_i^2(q_i-q)^2}{q(1-q)}\le4\delta^2 b.
$$
Use $q(1-q)\ge1/16$, $|q_i-q|\le\delta b/2$ and $\sum p_i^2\le1$. On any remaining $n$-round decision tree within the block, write $G_n$ for the expected gain and $C_n$ for the expected count. Then
$$
 G_n+\delta n W(p)+4\delta^3 n C_n\ge 7\delta n/64.
$$
This follows by summation or backward induction and holds including after any previous-block history. The count has the stationary law by (7)–(9). Starting every block at its uniform prior and summing gives expected gain at least $7\delta T/64-512\delta^2TR/S$. In particular $\delta R\le S/2^{14}$ suffices for $5\delta T/64$. This proves the same separation directly at $d=3$.

## 6. Optimizing the indistinguishable pair

For $P>0$ let
$$
 \delta=2^{-20}\min\{1,m\sqrt{P/R}\},\qquad
 S=\min\{T,1+\lfloor P/(2\delta)\rfloor\}.
$$
Here $R>0$ by the stationary lower bound. If $S<T$ then $S\ge P/(2\delta)$ and $\delta^2R\le2^{-40} m^2 P$, which is more than sufficient for (13). If $S=T$, use $R\le2T$ and $m\ge2$. Thus $R_\pi(P)\gtrsim T\min\{1,m\sqrt{P/R}\}$. Also $R_\pi(P)\ge R$, and $m\ge2d/3$. This proves (2), with $P=0$ automatic. The use of a real budget rather than a realized path value is immaterial for rejecting a simultaneous monotone regret guarantee.

The same proof yields a tradeoff for a **switch budget**. If the path may change at most $S-1$ times, fix the $S$ blocks and take $\delta=2^{-20}\min(1,m^2 S/R)$. Any policy has worst-case regret at least a constant times
$$
 \min\{T,\ R+d^2 ST/R\}.
$$
For the upper bound take one comparison piece per constant stretch of the path. These pieces need not have equal lengths. There is no drift approximation term in (6), only the net error at most two. The policy from §2.2 then attains, up to logs,
$$
 \min\{T,\ B+d^2 ST/B\}.
$$
For fixed $d\ge3$ a stationary-optimal policy can thus face linear regret, up to logarithms, on the scale of $\sqrt T$ switches. When $S$ is supplied, optimizing $B$ gives $\min\{T,d\sqrt{ST}\}$ up to logs. The hypercube calculation in §3 on $S$ blocks gives a matching lower bound for all dimensions.

This argument cannot be inferred merely from the existence of hidden switches. The projection removes the current posterior mean, so no strategy can statistically decide between stationarity and the mixture. The additional removal of high-second-moment directions bounds the information gained about an individual block. Both features are used to obtain the dimension factor in (2).

## 7. Exact polynomial price of not knowing the budget

Normalize by the rate in (1) without its logarithms. Take the supremum of the ratio over budgets and then the infimum over single policies. For $3\le d\le\sqrt T$, put $L_0=T/d^2\ge1$. The price is
$$
 \widetilde\Theta(L_0^{1/8})\quad\text{for path length},\qquad
 \widetilde\Theta(L_0^{1/6})\quad\text{for switches}.               \tag{14}
$$
For the second ratio the benchmark is $\min\{T,d\sqrt{ST}\}$ with integer $1\le S\le T$.

Indeed, put $r=R/T$ and $p=P/L_0$. At zero and at $p=r$ the path ratios are at least a constant times $r\sqrt{L_0}$ and $r^{-1/3}$ respectively, by (2) and $r\gtrsim L_0^{-1/2}$. The latter budget is allowed since $R\le2T$ and $d\ge3$. Their maximum is at least a constant times $L_0^{1/8}$. Conversely take $B/T=b=L_0^{-3/8}$. By (3) the ratio, up to logs, is bounded by a constant times
$$
 1+b\sqrt{L_0}+\sup_{p>0}\frac{\min(1,\sqrt{p/b})}{p^{1/3}}.
$$
The last term is $b^{-1/3}$ by splitting at $b$.

For switches, take $S=1$ and $S=\lceil rL_0\rceil$. The latter is at most $T$ and at most a constant times $rL_0$ by the stationary lower bound. This gives the lower bound from the maximum of $r\sqrt{L_0}$ and $r^{-1/2}$. The upper bound uses $b=L_0^{-1/3}$ and $\sup_{p>0}\min(1,p/b)/\sqrt p=b^{-1/2}$ with $p=S/L_0$. This proves (14). For $d>\sqrt T$ the stationary term already saturates.

The negative answer does not rely on demanding exact adaptation at budget zero. At fixed $d=3$ a putative bound for every budget from $1$ up would force $R\le R_\pi(1)=\widetilde O(T^{2/3})$. Applying (2) at $P=T^{1/3}$ gives at least order $T^{5/6}$ up to logs, exceeding the claimed $T^{7/9}$ scale.

## 8. Fixed-in-advance menus permit adaptation

We now impose that the menus too are fixed in advance. They may still change arbitrarily every round, with no orthogonality or other geometry assumption. The noise can retain the same conditional subgaussian model. The following complementary result separates the two information patterns.

**Proposed theorem.** One policy given neither $P$ nor $S$ simultaneously attains the upper rate in (1) and $\widetilde O(d\sqrt{ST})$ when there are at most $S$ constant parameter pieces. In fact it suffices to cover time by $J$ consecutive segments such that on each segment $I$,
$$
 \sum_{t\in I}\left(\max_{a\in\mathcal A_t}\theta_t^\top a-
                 \theta_t^\top a_t(v_I)\right)\le 4d\sqrt{|I|}       \tag{15}
$$
for some net expert $v_I$, with the same bound on **every subinterval** using that subinterval's length on the right and the same label. We obtain $\widetilde O(d\sqrt{TJ})$. The segments and labels are used for analysis only. This result is about tracking the instantaneous best value. It does not assert switching regret against an arbitrary sequence of expert labels when no such local approximation exists.

We use random tests on intervals and a main learner, a principle with precedents in replay methods and Zhang's oblivious switching result. Two features simplify the argument here. A test can compare rewards directly to a main policy sampled on separate rounds. And the instantaneous regret of either learner is nonnegative. Forcing the main learner to ignore all other observations gives an independent reference path until a restart. The proof below constructs this independence explicitly.

### 8.1. Independent bits and a static learner on subsampled rounds

Use $H$ from §2. On any play convert the observed reward to a bit in $\{-1,1\}$ by an independent coin with conditional mean $[Y]_{[-H,H]}/H$. Discard the original reward. Given the past and chosen action, the bit law differs in total variation by at most $e^{-6L}/H$ from the ideal bit with mean $\theta_t^\top a/H$, by the same tail integral as in (4). Since all decision rules use only converted bits, sequential coupling up to the first discrepancy changes expected regret by at most $2T^2e^{-6L}/H$. Equivalently one may recursively compare the two kernels on the retained histories by total variation. We use the ideal game for the remaining proof. Its bits can be generated by independent uniforms, indexed by the round and the learner actually sampled. Menus and means are deterministic conditional on the instance.

Call a learner of nominal length $h$ with sampling probability $r$ each round. It proposes a distribution at every round but receives a bit only if selected, by a random assignment independent of the past. It may update using the knowledge of being skipped. Write $b_t$ for the true expected reward of its proposed distribution in original units. The following guarantee holds with failure probability at most $(2T)^{-12}$ simultaneously for all prefixes and all net experts:
$$
 \sum_{t\text{ in prefix}}(\theta_t^\top a_t(v)-b_t)
     \le C H d \sqrt{h L/r},                                        \tag{16}
$$
where $C$ is absolute and the nominal length is used even for shorter prefixes.

Here is a proof that includes the dependence on $d$. If $hr\le 64d^2 L$ any policy works after increasing $C$. Otherwise run §2 without the share step, using $\eta=\sqrt{r L/h}/8$ and $\gamma=8d\eta/r<1/2$. Let $f_v$ be the normalized true expert mean (original mean divided by $H$), and let $p,\mu,q,G$ denote current distributions and moment as in §2. Take score $h_v$ equal to zero if skipped, and otherwise $a_t(v)^\top G^\dagger a_t$ times the bit divided by $r$. Define $v_v=a_t(v)^\top G^\dagger a_t(v)/r$. Conditionally,
$$
 \mathbb E h_v=f_v,\quad \mathbb E h_v^2=v_v,\quad
 |h_v|,v_v\le(8\eta)^{-1},\quad \sum_v p(v)v_v\le 2d/r.
$$
Update by multiplying weights by $\exp(\eta h_v+\eta^2 v_v)$ every round. On skipped rounds $h_v=0$ and the variance bonus is still applied. For each expert
$$
 \mathbb E\exp(\eta(f_v-h_v)-\eta^2 v_v)\le1
$$
by the exponential inequality used in (5), since $|\eta(f_v-h_v)|\le1/4$ and the centered second moment is at most $v_v$. For the total weight multiplier $M_t$,
$$
 \mathbb E M_t\le \exp\left(\eta\sum_v p(v)f_v+12\eta^2d/r\right).
$$
Indeed, for each summand use
$\mathbb E e^{\eta h_v}\le1+\eta f_v+\eta^2 v_v$ and
$e^{\eta^2 v_v}\le1+2\eta^2 v_v$. Their product is at most $1+\eta f_v+6\eta^2 v_v$. All expectations here are conditional before the assignment. The products of the two respective normalized factors have expectations at most one by iteration. Markov's inequality and a union bound over the experts and at most $T$ prefixes cost at most $C_1 dL$ in their logarithms at the indicated confidence. Lower bound the final total weight on any prefix by the fixed expert's weight, as in (5). The resulting normalized regret bound is
$$
 C_2 dL/\eta +12\eta d h/r+2\gamma h,
$$
where the last term compares $q$ with $\mu$. This proves (16).

We also estimate the sum of the proposed means on any fixed subinterval from the assigned rounds, using $H$ times the observed bit divided by $r$, zero if skipped. This is unbiased conditional on the past. Azuma's inequality gives error at most $C_3 H\sqrt{h' L}/r$ on an interval of length $h'$, with failure probability at most $(2T)^{-12}$ per interval. This estimate is of the whole policy's predicted total, including the skipped rounds.

### 8.2. The tests

Let $D=1+\lfloor\log_2 T\rfloor$ and $A=C_4 H d D\sqrt L$, taking $C_4$ sufficiently large. In particular take $A\ge 8d$ and make the bounds (16) and the estimation errors above at most $A$ times the relevant square root, for assignment probabilities at least $1/(2D)$.

Use successive epochs. The first has nominal length $n=1$. Upon completing an epoch normally double $n$. Upon a trigger end the epoch immediately and set the next $n=1$. End play at $T$ in all cases. Each epoch starts a fresh main learner for $n$ rounds, with sampling probability $1/2$. Inside the epoch, measured relative to its start, use the full dyadic tree on $n$ leaves. For each node of length $h$ independently activate a fresh test learner with probability
$$
 p_h=\frac1{64 D^2}\sqrt{h/n}.
$$
Its nominal length is $h$ and its sampling probability is $1/(2D)$. On each round independently draw one assignment, either main with probability $1/2$, or one of the $D$ levels with equal remaining probabilities. If assigned to a live test, play that learner and give it the bit. If assigned to main, play main and update it. On an inactive, stopped or unused level play the current main distribution but **discard** the bit. The main learner is updated only from its own assigned rounds. Only one pull is needed.

For each live test keep the estimated cumulative reward advantage of that learner over main on the current prefix of its node. Use the two assigned-round estimators of §8.1, with the indicated probabilities. After each round:

* Stop the test without triggering if the estimate is below $-8A\sqrt h$.
* Trigger a restart if the estimate is above $8A\sqrt h$.

A simultaneous trigger has priority over any other event, including normal completion. These numerical thresholds leave slack for two estimation errors.

For analysis, conditional on the start of an epoch, expose a potential run until its nominal end or the horizon, ignoring triggers and test stops. Simulate every test whether activated or not, on its own assigned rounds with its own randomness and the ideal bits. In this run the entire main path and all proposed test paths are independent of activation coins. They need not be independent of **each other**. In real play, the main path agrees up to termination and every live test agrees through its last active round. This coupling works because the action sets and conditional bit means are fixed before play. A dormant level's alternative main play changes no future input to a learner. This is where history-dependent menus would invalidate the proof.

By union bounds in this potential run, except with conditional probability at most $10(2T)^{-8}$, all learners satisfy (16) on their prefixes, and main and test reward estimates on all prefixes of all nodes err by at most $A\sqrt h$. There are fewer than $2T$ nodes and at most $2T^2$ node-prefix pairs. Call these the accuracy events. A node of length $h$ contained in a segment of (15) has test dynamic regret at most $2A\sqrt h$ on every prefix, even if the test is hypothetical. Since main has nonnegative instantaneous regret, such a live test cannot be stopped for falling behind on the accuracy events. If its full node has main dynamic regret greater than $13A\sqrt h$, activation must trigger a restart by the end of the node unless the epoch already ended. These statements apply to true expected rewards of proposed distributions, evaluated along the random path.

### 8.3. Controlling the number of epochs

Consider any fixed partition satisfying (15). Conditional on the start of an epoch, truncate the potential main path at the end of its first segment, the horizon or nominal completion, whichever is earliest. Its true cumulative dynamic regret, written $G$, is at most $2A\sqrt n$ on the accuracy events by (15) and (16). If a trigger occurs in this initial portion, some activated node must have main dynamic regret at least $6A\sqrt h$ on the part of that node in the initial portion, since test regret is nonnegative. At each level the parts are disjoint. Conditional on the potential run satisfying accuracy, the probability is bounded by
$$
 \sum_{\text{levels}} \frac{\sqrt{h/n}}{64D^2}
                    \frac{G}{6A\sqrt h}
 \le \frac{1}{192D}.
$$
This uses independence of activation from the full potential path, even for tests extending beyond the initial portion. Including exceptional accuracy events gives probability at most $1/(4D)$, with absolute constants increased for any small horizons if necessary.

Let $E$ be the number of epochs. Every trigger outside the initial portion consumes at least one segment boundary within that epoch. The expected number of triggers in initial portions is at most $\mathbb E E/(4D)$ by conditioning at each start. At most $D$ doubling epochs can occur between restarts, counting the epoch that triggers. Thus
$$
 \mathbb E E\le D(J+\mathbb E E/(4D)),\qquad \mathbb E E\le 2DJ.
$$
Also $\sum n\le3T$ deterministically. Each $n>1$ is twice the preceding completed length and the initial unit lengths cost at most $T$ in total.

### 8.4. Regret in one epoch

In a potential run, mark a node bad when it lies wholly in the available horizon and one segment of (15), and its main dynamic regret exceeds $13A\sqrt h$. At each level consider the bad nodes in chronological order. The probability the first $k$ are all inactive is $(1-p_h)^k$ when they exist, conditional on the potential run. On accuracy, no activated bad node can finish strictly before the epoch ends. Hence, except with additional probability at most $D(2T)^{-10}$ per epoch, for each level the number of completed bad nodes strictly before the end is at most $\lceil 10L/p_h\rceil$. In particular their total square-root length over all levels is at most $C_5 D^3 L\sqrt n$. This reasoning concerns only the first run of misses at a given level. There is no independence assumption on an interval selected after observing a trigger.

Exclude the last played time of the epoch at cost at most two. Split what remains at the boundaries of (15), obtaining at most $j$ pieces when the epoch touches $j$ segments. Decompose each into maximal dyadic nodes. There are at most two per length in each piece, so the sum of their square-root lengths is at most $C_6\sqrt{nj}$ by geometric summation and Cauchy. A root whose regret is at most $13A\sqrt h$ is charged directly. Recursively split every bad root until reaching nodes that can be charged directly. Leaves of length one cannot be bad. Each split creates total child weight $\sqrt{2h}$ and each split parent is one of the counted bad nodes. Consequently cumulative main regret is bounded by
$$
 C_7 A\big(\sqrt{nj}+D^3 L\sqrt n\big)+2                             \tag{17}
$$
on the good events. No balance assumption on piece lengths was needed.

It remains to charge actual play instead of main. Conditional on the past before round assignment, the additional expected regret is the sum over the live tests of their current true main-minus-test reward differences multiplied by $1/(2D)$. Sum this identity in expectation up to epoch termination. Whether a test is live before each draw is predictable. On accuracy each activated test has cumulative main-minus-test difference at most $10A\sqrt h+2$ on its played prefix, meaning the rounds when live, including skipped assignments. Indeed up to the penultimate live round the empirical comparison has not stopped it for falling behind, and a final increment is at most two in true reward difference. This also covers tests spanning changes, which could otherwise be expensive. Sum over all potential activations, using
$$
 \sum_{\text{levels}}(n/h)p_h\sqrt h\le \sqrt n/(64D).
$$
The resulting contribution per epoch is $O(A\sqrt n)$ in conditional expectation. Exceptional outcomes of the accuracy or bad-node counts cost only a bounded amount over all epochs in expectation, since true instantaneous regret and the assignment-weighted additional difference are each bounded by two, and there are at most $T$ epochs.

Finally $\sum j\le E+J-1$. Thus Cauchy, $\sum n\le3T$ and $\mathbb E E\le2DJ$ bound the expectation of (17) summed over epochs and the additional costs by $\widetilde O(d\sqrt{TJ})$. This completes the claim under (15).

On constant pieces use a net neighbor of the fixed parameter, giving (15) and $J\le S$. For path length, greedily extend a segment of length $h$ while its internal variation is at most $d/\sqrt h$. Use the net point for its first parameter. Every subinterval of length $l\le h$ has approximation error sum at most $2l/T+2ld/\sqrt h\le4d\sqrt l$. Each completed segment except the last would violate the variation condition upon adding one round, so the disjoint sets of increments charged this way give
$$
 P\ge d\sum_{i<J}\frac1{\sqrt{h_i+1}}
 \ge \frac{d(J-1)^{3/2}}{\sqrt{2T}} .
$$
The second inequality follows by Jensen since $\sum_{i<J}(h_i+1)\le2T$. Substitution gives (1) without knowing $P$. In contrast to (2), no adaptation price beyond logarithms remains when the menus are fixed before play.

## 9. Relation to prior work and assumptions

The known-budget rate is an application and extension of [Bubeck, Cesa-Bianchi and Kakade's linear expert construction](https://proceedings.mlr.press/v23/bubeck12a/bubeck12a.pdf#page=7). [Luo, Zhang, Zhao and Zhou, Method 2](https://proceedings.mlr.press/v178/luo22b/luo22b.pdf#page=18) already combine EXP2 with fixed share to track actions on a common domain. Here we track labels and use parameter drift within a block only in the approximation argument. Both the best action and its value can change abruptly when the menu changes. The [ICLR 2023 submission on feel-good Thompson sampling, Corollary 5.3 and conclusion](https://openreview.net/references/pdf?id=VvpUq6mrro#page=9) already discusses the dimension gap for bounded path length and gives an upper bound containing the five-sixths term.

The underlying ingredients of the upper bound are classical. These include a discretization by parameter directions, inverse-moment loss estimation for linear bandits, determinant-optimal exploration, exponential weights with expert advice and the fixed-share transition for tracking. We claim no priority for any of them. The point for the question on p. 17 of Hu et al. is that under an oblivious parameter path it suffices to track predictable actions indexed by **fixed labels**. No single vector of actions has to remain available across a block. The hypercube and block lower bound is included for completeness, following the line of Cheung, Simchi-Levi and Zhu on nonstationary linear bandits.

For switches the form of the tradeoff in §6 has a direct antecedent. Marinov and Zimmert, *The Pareto Frontier of Model Selection for General Contextual Bandits*, arXiv:2110.13282v1, Theorem 3 and §4.1, prove a linear-in-switch-count price for bandits against an adaptive adversary. Their construction moves on to a new reward phase after enough exploratory pulls. Here the hidden parameters and all their change times must be fixed before play, and $R$ measures performance on truly constant linear parameters. We adapt only the available actions. The proposed indistinguishability construction and the dimension dependence are for this restricted experiment.

The distinction matters for positive results too. [Qian and Wei](https://arxiv.org/pdf/2602.07418#page=1) obtain an adaptive versus oblivious separation for deterministic arm losses. Zhang, *Toward Optimal Switching Regret for Multi-Armed Bandits with Oblivious Adversary*, arXiv:2609.13547, proves simultaneous optimality up to logs for oblivious multi-armed losses. The sequence of menus in our lower bound depends on the observed bits. Likewise parameter-free methods for variation of the joint distribution of contexts and rewards can charge for changing contexts even at a fixed preference parameter. Our path budget charges only the parameters. The random tests in §8 draw inspiration from the replay approach of Chen et al. (COLT 2019), Wei and Luo's MASTER and Zhang's dyadic tests. The bounded change measure in §8 is a local approximation to the optimal reward on realized menus, not a bound on how quickly the contexts change.

The research claims are subject to independent review. Human verification and priority remain pending.
