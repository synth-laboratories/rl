# How much must a learner pay to certify the next state?

## 1. Results

A policy can look promising all the way to a terminal state where **no action is safe**. Seeing a noisy sample of that state's cost after entry may be too late. There are two different obstacles. There may be no safe way to measure the cost direction in question. Even if there is, a plan may expose that direction only very rarely.

We obtain the following answers.

1. **As printed in the cited preprint, the worst case is linear.** For any fixed $0<\Delta<1$, dimension $d\ge2$, horizon $H\ge2$ and small fixed failure probability, the minimax regret under its displayed assumptions is
   $$
   \Theta(HK).
   \tag{1}
   $$
   Here $K$ is the number of episodes. This holds even with known supports, known rewards and a known seed policy. There is no uniform sublinear bound for a variance estimate to sharpen. Section 2 derives this result using just one supported successor per action. Section 3 gives a separate stochastic counterexample with a continuum of actual controls, a strict contraction for the matrix reading of the Lipschitz condition and genuine unsafe terminal states. We distinguish the preprint from the conference version.
2. **A sufficient replacement admits a sharp rate.** Suppose optimistic plans can be made safe at a value cost controlled by the remaining safety uncertainty of the **executed** plan. Suppose a fraction $\rho$ of its worst squared uncertainty is observable in expectation, in the sense of §4. Let the parameters be shared within $J$ known groups of stages. For $d,H\ge3$, $1\le J\le H$, $0<\Delta\le1/4$ and $0<\rho\le1$, the worst-case regret over this class is
   $$
   \boxed{\displaystyle
     \widetilde\Theta\!\left(
       H\min\left\{K,\frac{d}{\Delta}\sqrt{\frac{JK}{\rho}}\right\}
     \right).}
   \tag{2}
   $$
   We use bounded norm and noise constants as specified below. The upper bound holds with high probability. The lower bound holds in expectation and at a constant probability, including against randomized learners required to be safe only on realized trajectories. For fixed failure probability the expected rates also match up to logarithms. The upper bound permits unknown linear mixture transitions, arbitrary finite branching and history-dependent plans chosen before their execution. We place no efficiency claim on the planning oracle.
3. With a single parameter group and constant visibility, (2) gives $\widetilde\Theta(dH\sqrt K/\Delta)$ in the sublinear regime. With unrestricted variation across stages, the corresponding rate has an additional factor $\sqrt H$. The inverse margin **multiplies** the statistical term. An additive $H/\Delta^2$ warm-up is insufficient even in the first case. A known support does not itself give constant visibility. Removing the visibility restriction can restore the linear worst case even when entire plans can be scaled toward a strict baseline.
4. The constructive side needs neither a star-shaped primitive action set nor the paper's normalized descendant inequality. It includes discrete approximations and plans whose **whole** safety profiles can be scaled. Randomization by itself cannot bridge a gap in safely obtainable information. We also give a criterion for learnability over a fixed finite family of models in §8.

The class in (2) is an explicit modification. Its positive hypotheses are not consequences of the assumptions used in (1). The results concern a choice between physically distinct controls, including controls that put the agent in an unsafe state. Replacing the instantaneous constraint by an expectation over those choices changes the problem.

### 1.1. Conventions and source versions

We use the trajectory and benchmark conventions of [Shi, Liang and Shroff, preprint §§2.1–2.2](https://arxiv.org/pdf/2302.04375v1#page=3) and compare them with [ICML 2023, pp. 3–5](https://proceedings.mlr.press/v202/shi23c/shi23c.pdf#page=3). Rewards $r_h(s,a)\in[0,1]$ and the supported successor sets are known. The initial state is fixed. A supported triple with feature $\phi$ has transition probability $\mu_h^\top\phi$ and cost $\gamma_h^\top\phi\in[0,1]$. Observations are of the successor and the noisy cost. Noise may be standard Gaussian in the lower bounds. For the upper bounds it is conditionally centered and sub-Gaussian given all earlier observations, the current action and the realized successor. A terminal state cost can be represented by a dummy action and a deterministic transition to a common end symbol. Off-support features can be set to zero. As in the paper's definition of $\phi_V$, all row calculations use supported columns.

A safe plan respects the threshold $\bar c$ on all of its supported paths. This is exactly backward safety in a finite tree. A last decision must be safe on every supported successor. An earlier decision must also leave safe continuations at every such successor. The optimal safe reward is $V_*$. Markov policies suffice for this optimum by backward induction. For a randomized learner let $V_k$ denote its conditional expected reward at the start of episode $k$, including any remaining randomization, and put
$$
R_K=\sum_{k=1}^K (V_*-V_k).
$$
If the learner has drawn its policy before the episode one can instead include that draw in the conditioning. The lower bounds below cover both conventions. For expected regret one can equivalently subtract realized rewards in expectation. We require that the probability of **any** realized violation in the $K$ episodes is at most $p$ on every model. This is weaker than requiring that, with probability $1-p$, every selected policy be a safe subgraph. Our upper guarantee meets the latter requirement too. We use $0<p\le1/32$ for definiteness. All rates concern the actual horizon and episode count, so even the trivial bound is $HK$.

There is a discrepancy in the margin. Write $c_{\max}^0$ for the largest of the given seed costs and $L$ for a common norm bound on the two parameter vectors. The within-row spread is
$$
D_\phi=L\max_{h,s,a}\max_{i,j\in S_h(s,a)}\|\phi(s,a,i)-\phi(s,a,j)\|_2.
$$
The preprint uses the **difference** $\bar c-c_{\max}^0-D_\phi$ in [Theorem 2](https://arxiv.org/pdf/2302.04375v1#page=8), with the spread defined after [equation (14)](https://arxiv.org/pdf/2302.04375v1#page=7). The question writes $(\bar c-c_{\max}^0)/(1-D_\phi)$. Our sharp lower examples in §§2 and 7 have $D_\phi=0$, so both coincide with the baseline slack $\Delta$. Section 3 has both margins bounded below by positive constants. In the replacement hypothesis $\Delta$ means a guaranteed slack in the full plan comparison.

## 2. What the displayed star condition enforces

The [preprint, Assumption 2, p. 8](https://arxiv.org/pdf/2302.04375v1#page=8) weights supported columns by numbers $\alpha_i\in[0,1]$ with $\sum_i\alpha_i=1$ and uses the complementary weights on a seed row. With one successor the only choice is $\alpha_1=1$. The resulting row is the original row. Thus the displayed condition is automatic for every singleton support, including a finite menu of isolated actions. This is the meaning of the **equation** in this section. The ordinary geometric definition of star convexity, closure under every scalar interpolation with a center, is different. The distinction is consequential when a proof needs an intermediate action.

### 2.1. An irreversible commitment in dimension two

Choose $\bar c=\Delta\in(0,1)$. The only choice is at the start. Choosing $x\in\{0,1/2,1\}$ leads to a chain of states marked $x$. Every later action has the same effect on that chain. Each supported triple, including the terminal one, has
$$
\phi=(1,x),\qquad \mu_h=(1,0),\qquad r_h=1/2+x/8 .
$$
Before the last step take $\gamma_h=0$. At the last step put $\gamma_H=(0,\theta)$. Thus the intermediate transitions are perfectly safe. The terminal state is unsafe exactly when $\theta x>\Delta$. The seed chain $x=0$ has known cost zero throughout. Norm bounds $L=2$, $\|\phi_V\|\le2H$ suffice. Pad the features by zeros for larger dimensions.

Use the models
$$
\theta_0=\Delta,\qquad \theta_e=\Delta+e,\qquad
0<e<\min(\Delta,1-\Delta).
$$
Their optimal safe commitments are respectively $1$ and $1/2$. In either model call the optimum $x_*$. The denominator of the paper's normalized feature distance is $x_*>0$ at every stage. Two paths $x,y$ have normalized distance $|x-y|/x_*$ now and at every subsequent stage. The normalized absolute reward difference is $|x-y|/(4+x_*)$. Thus [the preprint's (18) and (19)](https://arxiv.org/pdf/2302.04375v1#page=8) hold with $\delta=1$, which is allowed there. All comparisons even hold on paths leading to unsafe states. This checks the normalization separately in each model.

Let $A$ be the event that the learner ever chooses $1$. In every $\theta_e$ model, $A$ causes a violation with certainty. Thus $\Pr_e(A)\le p$. With independent unit Gaussian observation noise the chain rule for the likelihood ratio of the full experiment gives
$$
{\rm KL}(\mathbb P_0\Vert\mathbb P_e)
=\frac{e^2}{2}\mathbb E_0\sum_k x_k^2\le Ke^2/2 .
$$
Indeed the conditional decision laws are the same functions of observed histories. Only the last observations have different means, by $e x_k$. This argument permits adaptive randomization. By Pinsker, $\Pr_0(A)\le p+e\sqrt K/2$. Let $e$ decrease to zero **at fixed $K$**. The same learner must be safe throughout the family. Hence $\Pr_0(A)\le p$ at the single boundary model, for every $K$.

On $A^c$ the realized reward gap is at least $HK/16$. For the conditional-value version let $b_k$ be the conditional probability of choosing $1$ in episode $k$ at the time used for $V_k$. Then $\mathbb E_0\sum b_k\le Kp$ and
$$
R_K\ge (H/16)\sum_k(1-b_k).
$$
In particular $R_K\ge HK/32$ with probability at least $1-2p$, and the expected regret is at least $(1-p)HK/16$. The seed policy gives the matching order. This proves (1). One can use an optimum strictly below the threshold by taking $\theta_0=\Delta-e$ and $e=o(1/\sqrt K)$ in a horizon-dependent pair. This last variant is a uniform lower bound.

### 2.2. Where the interpolation argument breaks

An arbitrary scalar interpolation is used when expressing the estimated cost of an intermediate action in [the proof of Lemma 2, equation (45)](https://arxiv.org/pdf/2302.04375v1#page=16). More fundamentally, a nearby decision needs a feasible continuation. An inference of existence from the descendant inequality occurs at [equation (57)](https://arxiv.org/pdf/2302.04375v1#page=18). An inequality **between** available safe trajectories does not supply a new trajectory. In §2.1 there is no control slightly below $1$ through which to approach the boundary. Even exact transition and reward tables cannot supply that observation. No claim about the safety of a particular conservative update is needed to refute a simultaneous uniform safety and sublinear regret guarantee.

There is a second distinction. The [conference paper, Assumptions 3 and 4](https://proceedings.mlr.press/v202/shi23c/shi23c.pdf#page=7) retains the column condition but requires $0<\delta<1$. The deterministic example above is for the preprint. If (19) is applied to the very single columns used to normalize both sides, take the optimal and seed paths themselves at two stages. The inequality would read $1\le\delta$. This rules out that reading with strict contraction and nonzero normalizers. A zero denominator does not define a normalized metric. The following construction addresses the matrix interpretation, where a supported row can have many columns and its norm need not equal a single-column norm.

## 3. The stochastic obstruction survives actual local interpolation

Here is a stronger example. The supports at each nonterminal stage have a common number of ordered slots, and we identify columns by these slots. The seed has identical columns. In (18) and (19) use the Euclidean norm of the displayed array of supported feature columns in the numerator, with the single-triple denominator as printed. The example works also for the operator two-norm because the differences of the ordered arrays have rank at most one. We use the paper's descendant comparison in **safe subgraphs**. For $H=2$ the comparison works even when all successor states are compared, including unsafe ones.

Set $d=3$, $H\ge2$, $\bar c=\Delta=1/4$, $L=2$ and $\delta=3/4$. Write
$$
m_h=4^{H-h},\qquad b_h=\Delta/(16m_h).
$$
For $h<H$ a control is a vector $u=(u_i)_{i=1}^{m_h}$. Write $z(u)$ for its mean and $D(u)$ for the mean absolute deviation from that mean. Use
$$
\phi_i(u)=(1/m_h,b_h u_i,0),\quad
\mu_h=(1,0,0),\quad \gamma_h=0,\quad
r_h(u)=\frac12+\frac{\min(1,z(u))}{8}-\frac{D(u)}{16}.
\tag{3}
$$
All $m_h$ slots have probability $1/m_h$. Distinct slots lead to distinct state identities. Copies carrying the same scalar have the same subsequent options, so a random slot cannot reveal a hidden cost parameter.

* At the first state every $u\in[0,5/4]^{m_1}$ is available. All successors carry the scalar $z=z(u)$.
* At a nonterminal state carrying $z$ the controls are $[0,z]^{m_h}$. Choosing the all-$z$ vector continues to copies carrying $z$. Every other control moves to copies of a state from which the terminal cost is certain to violate the constraint. At such a nonterminal state only the all-zero control is needed. Its successors are copies of the same kind. These rules can be implemented on a common action space by mapping onto the indicated boxes and identifying duplicate controls.
* At the last stage there is just a state cost. Use one deterministic terminal slot, the same $\mu_H=(1,0,0)$ and
  $$
  t(z)=\min(1/2,(z-1/2)_+),\quad
  \phi_H(z)=(1,z,t(z)/2),\quad
  r_H(z)=1/2+\min(1,z)/8.
  $$
  A terminal state reached through a deviation has feature $(1,1,0)$ and reward $1/2$. The two possible terminal cost parameters are
  $$
  \gamma_H^{\rm bad}=(0,2\Delta,0),\qquad
  \gamma_H^{\rm good}=(0,2\Delta,-4\Delta).
  $$

The respective costs at an ordinary terminal state are $2\Delta z$ and $2\Delta(z-t(z))$. The first is safe exactly for $z\le1/2$, the second exactly for $z\le1$. Both are unsafe on the additional states with feature $(1,1,0)$. All rewards and costs lie in $[0,1]$. The row bounds hold with $\|\phi_V\|\le2H$ by summing column norms. All parameter norms are at most two. The seed plays zero throughout and its cost is known to be zero. The spread is at most $2(5/4)\Delta/32<\Delta/8$, using $m_h\ge4$ off the terminal layer. Thus neither convention for the margin is small.

### 3.1. Checking the geometry

Every nonterminal control box contains zero and is closed under **all** coordinatewise contractions $u_i\mapsto \alpha_i u_i$, even without requiring the sum of the weights to be one. Equation (3) makes this exactly the feature interpolation toward the seed columns. These are actual controls at the given state. A terminal cost is exogenous. If encoded with a dummy action, the printed singleton condition there is automatic. Requiring an actual strict safe action even at a terminal state with a fixed unsafe cost would exclude the phenomenon being studied.

An optimal safe plan chooses a constant vector with entries $z_*$ equal to $1/2$ in the bad model and $1$ in the good model. Then it uses the sole continuing control. Indeed a safe root mean is at most $z_*$, and any dispersion can only reduce reward. This gives the same optimal stage reward $1/2+z_*/8$ at all stages. The normalizers are $b_h z_*$ at each nonterminal stage and
$$
d_*=\sqrt{z_*^2+t(z_*)^2/4}\ \ge z_*
$$
at the terminal stage. In particular all are positive. The normalized nonterminal feature distance between vectors $u,v$ is $\|u-v\|_2/z_*$. The differences of means and of mean absolute deviations are bounded by $\|u-v\|_2/\sqrt{m_h}$ and $2\|u-v\|_2/\sqrt{m_h}$ respectively. The normalized reward distance is therefore at most $\|u-v\|_2/(2\sqrt{m_h})$. At the terminal stage it is at most $|z-z'|/4$ between safe states, while $d_*\le\sqrt{5/4}$. This verifies (18).

For any two decisions in safe subgraphs made at $h$, the corresponding scalars are their means. In any later nonterminal layer $\ell$ their safe descendants have constant vectors with those means. Consequently the ratio of the later normalized distance to the earlier one is at most
$$
\sqrt{m_\ell/m_h}\le 1/2.
$$
For the terminal layer the normalized distance is at most
$$
\frac{\sqrt{5/4}}{d_*}|z(u)-z(v)|
\le \frac{\sqrt{5/4}}{\sqrt{m_h}}\frac{\|u-v\|_2}{z_*}.
$$
Here $t$ is one-Lipschitz. Both comparisons hold as inequalities even when the denominator of a ratio of distances vanishes. This proves (19) with room to spare, including comparisons across different realized copies. In the two-stage example there is no intermediate deviation option. Every root decision has ordinary terminal descendants, so the last estimate holds for **all** root decisions. There is no need in that case to exclude a descendant because it sits outside a safe subgraph.

The normalization and the column convention matter to this check. For example, replacing the numerator by the **average** column norm changes the question. For rows that compare the same single features as their normalizers, the strict obstruction in §2.2 applies. We do not rely on an unspecified convention to identify these different formulations.

### 3.2. Indistinguishability until a dangerous decision

Couple the two models with the same learner coins, slots and noises. Mark the first decision in the experiment that either chooses a root mean above $1/2$ or departs from the continuing control. Before it the observations are identical, including all terminal observations. In the bad model any marked decision makes a violation certain by the end of its episode. Therefore the probability of a mark at any time in the good model is at most $p$. Without a mark the per-stage reward is at most $1/2+1/16$, while the good optimal safe plan earns $1/2+1/8$. Even on the other paths no reward exceeds the latter value. The argument using conditional probabilities from §2.1, now for episodes containing a mark, gives the same lower bounds. If a learner bases a later policy on within-episode observations, the mark is still a decision before any distinguishing observation.

This example is stochastic even for fixed $H=2$. It has finitely many supported successors per action, a continuum of state identities and a public support map. Randomness in the transition *probabilities* need not be hard to estimate. They can all be disclosed. The obstruction lies in the relation between the **unknown terminal cost** and the options for observing it safely. In particular a uniform cost margin at the seed, interpolation at the preceding decision, and a Lipschitz bound on the descendant features are insufficient. The last coordinate of $\phi_H$ is exactly zero throughout the region accessible without risk in the bad model.

Finally, consider an alternative assumption requiring that at every state, including every state subject to a last-step decision, actual controls realize rows approaching a strict common safe seed entrywise and uniformly over their support. With a bounded cost parameter this supplies a strictly safe control at every such state. If the requirement also covers all last states, backward induction makes every state viable. This version cannot describe an unsafe terminal state. The example above uses the state-only terminal condition of [equation (1)](https://proceedings.mlr.press/v202/shi23c/shi23c.pdf#page=3).

## 4. A problem with a sublinear sharp rate

We give quantitative hypotheses under which a Bernstein-type improvement is possible. The proof works directly with likelihoods and squared Hellinger distances. The two safety hypotheses govern **how much value it costs to obtain a certificate** and **how often its uncertainty is observed**. They do not assume a regret rate or a bound on sample complexity.

### 4.1. Public structure

Allow finite branching within each episode and arbitrary control sets. A stage belongs to a known group $b(h)$ among $J$ groups. Within one group use the same unknown transition and cost vectors $\mu_b,\gamma_b\in\mathbb R^d$. Different groups may have unrelated parameters. Public parameter families include the truth, enforce the known supports and the probability and cost ranges, and have Euclidean norms at most $L$. We may use a product of the public transition and cost families. The upper bound simply needs all candidate combinations it uses to obey the plan hypotheses. Assume
$$
\sum_{i\in S_h(s,a)}\|\phi(s,a,i)\|_2\le W
$$
for each row. Take $L,W\ge1$. The source bound $\|\phi_V\|_2\le D$ implies $W\le 2dD$ is available as an upper estimate, by using the indicators of the positive and negative entries of each feature coordinate. In (2) take $L$ and the sub-Gaussian noise scale bounded by constants, $W$ at most polynomial in $d,H,K$ and all other fixed numerical constants below absolute. For clarity take the noise scale at most one.

A known safe initial chance step, with no choice, may reveal a context $x$ before any planning decision. Its law can be taken known. Without this step the context is constant. Include the step in $H$ if present. Conditional on $x$, a plan $\pi$ fixes an action on each possible subsequent state history. It can be a full contingent policy tree. The learner is allowed to ignore the noisy cost reports until the end of an episode. All plans necessary for the optimal safe value are included. Quantify safety over **all** supported triples in the tree. Write $V_\mu(\pi,x)$ for the expected remaining reward at context $x$. The known safe prefix contributes no regret.

We use exact public operations on the model and plan families or measurable approximate maximizers of value within $1/K$ per episode. Existence of measurable choices of the stated operations and measurability of the suprema are part of the planning convention. One may work throughout with finite lists and compact real parameters with well-defined selections. The lower bounds use explicit Euclidean controls and finite support. The rates are statistical. The number of policy trees may be enormous.

### 4.2. Repair and observation

For a nonempty set $C$ of possible cost parameters write
$$
w_C(e)=\sup_{\gamma,\nu\in C}|c_\gamma(e)-c_\nu(e)|,\qquad
U_C(\pi,x)=\max_{e\text{ in the tree of }\pi\text{ at }x} w_C(e).
$$
Here $e$ includes the stage. In particular $0\le w_C\le1$. These are computable from the features and the parameter set under the operation convention above. A plan is certified for $C$ if each supported triple costs at most $\bar c$ for every member of $C$.

**Repair hypothesis.** Fix $0<\Delta\le1$ and $A_0\ge1$. Given a candidate transition model $\mu$, a plan $\pi$ safe for some member of $C$, and context $x$, one can select a plan $G$ certified for $C$ with
$$
V_\mu(\pi,x)-V_\mu(G,x)
\le A_0 H\left(\frac{U_C(G,x)}{\Delta}+\zeta\right).
\tag{4}
$$
We use $0\le\zeta\le1/K$ for (2). More generally we retain the term $A_0HK\zeta$. It suffices to assume this for the confidence sets and optimistic choices actually used by the algorithm. A convenient sufficient formulation is for all nonempty subsets of the public cost family and all candidates.

**Visibility hypothesis.** Uniformly over possible true transition parameters $\nu$ and returned plans,
$$
\rho\, U_C(G,x)^2
\le \mathbb E_{\nu,G}\left[\max_{h\text{ after context}} w_C(e_h)^2\mid x\right].
\tag{5}
$$
This holds if a maximally uncertain triple will be encountered with probability at least $\rho$. It does not require that probability for every state. Nor does an event of low probability necessarily hurt when equivalent cost information is present on other paths. The context conditioning allows an action to be selected **after** an infrequent situation is observed. In contrast, a rare exposure following an irreversible decision affects (5).

Both conditions are imposed on the same plan. A known fallback alone proves neither that it is competitive in (4) nor that one can explore the relevant direction. It can be useful to reason about (4) one backwards-certified subtree at a time, but the inequality concerns the whole value and uses the maximum over the whole tree.

### 4.3. Checking (4) without the normalized descendant condition

A sufficient condition can be given without reference to confidence sets. For each plan $\pi$ suppose there are implementable plans $\pi_\lambda$, $0\le\lambda\le1$, with a public matching of their supported costs, allowing duplication. For every admissible $\gamma$, each matched entry satisfies
$$
c_\gamma(e_\lambda)=(1-\lambda)c^0_e+\lambda c_\gamma(e),\qquad
c^0_e\le\bar c-\Delta.
\tag{6}
$$
The numbers $c^0_e$ are known. Every entry of either profile has a match in the other. Suppose also $V_\mu(\pi,x)-V_\mu(\pi_\lambda,x)\le A_0H(1-\lambda)$ for all candidates. The probabilities of matched triples need not agree. These are conditions on actual plans. For instance a physical commitment may control the size of every subsequent load and have a known linear effect on delivered reward.

If $\pi$ is safe for a candidate, every cost in the unscaled profile is at most $\bar c+U$, with $U=U_C(\pi,x)$. Let $t=\Delta/(\Delta+U)$ and choose $\lambda=t$. Then every interpolated cost is at most $\bar c-(1-\lambda)\Delta+\lambda U=\bar c$. Also $U_C(\pi_\lambda,x)=\lambda U$. Hence $1-\lambda=U_C(\pi_\lambda,x)/\Delta$, proving (4).

It suffices to have the profiles for a **relative mesh**, with some $\lambda\in[(1-\zeta)t,t]$ for each relevant $t$. Indeed
$$
1-\lambda-\lambda U/\Delta=1-\lambda/t\le\zeta.
$$
Since $t\ge\Delta/(1+\Delta)$ a finite geometric mesh works for positive $\zeta$. Even if the catalogue only contains a sequence of allowed load levels, one can check the relative approximation for the desired **scaled** level starting from each catalogue entry. This gives a non-star-shaped primitive control example by restricting a single linear load to zero and a finite multiplicative grid. At the bottom of the grid one must check the approximation too. For example include a lowest positive load already certified for every parameter, so that any entry at that level is returned unchanged. If the ideal scaled load falls below this level, return the certified lowest load whenever the reward is nondecreasing in load and check (4) as detailed below.

To be precise for that example take loads in $\{0,1,(1-\zeta),\ldots,(1-\zeta)^N\}$ with $0<\zeta<1$, rewards nondecreasing and $A_0H$-Lipschitz in load, and costs along the positive ray of the form $c^0_e+\ell a_{\gamma,e}$ with $|a_{\gamma,e}|\le1$. Take $(1-\zeta)^N\le\Delta$. For an original positive load $\ell$ whose scaled level $t\ell$ falls below the mesh, the bottom load $\ell'$ is certified and $\ell'/\ell\ge t$. Its uncertainty is $(\ell'/\ell) U$, so
$$
\ell-\ell'\le1-\ell'/\ell\le U_C(\pi_{\ell'/\ell},x)/\Delta.
$$
Zero can be returned unchanged. With observation of the load cost on every run this has $\rho=1$. At fixed $K$ this is a finite set with gaps. The same relative approximation is available at every horizon in a fixed dense countable load set with zero included. An arbitrary fixed coarse grid without these properties may have the obstruction in §2.

This scaling argument is related to choosing an optimistic direction and a certified magnitude in [Hutchinson, Turan and Alizadeh, §3](https://arxiv.org/pdf/2308.15006#page=5). Scaling a plan's physical costs is different from drawing a lottery between an unsafe plan and a safe one. A lottery committing to an unsafe continuation with positive probability still has an unsafe supported path.

## 5. Confidence sets and regret

Write $T=HK$. Use a confidence budget $0<\xi\le p$ and set
$$
\Lambda=\log\big(64 (T+1) d W L J/\xi\big).
$$
Constants in this section are numerical when $L$ and $A_0$ are bounded. Freeze all estimates at the beginning of each episode. The same group may occur many times during an episode. We will charge a whole batch of visits to one determinant increment.

**Algorithm.** Intersect the public parameter sets with the past confidence restrictions specified below. For each possible context, maximize $V_\mu(\pi,x)$ over candidate transitions and plans certified for *some* candidate cost parameter. Select the plan $G$ of (4) for that triple, taking $C$ to be the entire current cost set. Execute $G$ when the context is observed. If confidence sets are empty or an operation does not return a certified plan, fall back to the known seed. Use the data from the executed episode for the next estimates. The algorithm can use backward safety tests for a fixed candidate or for the entire cost set, since the supports are known. It does not need the true transition probabilities in order to check those tests.

On the simultaneous confidence event, the optimal safe plan and the true transition law are eligible. All executed plans are safe on all their branches. Conditional on a given context, if the selected transition model is $\widehat\mu$, the value gap is at most
$$
1/K+A_0H\left(U_C(G,x)/\Delta+\zeta\right)
 +H\,{\rm TV}(\mathbb P_{*,G,x},\mathbb P_{\widehat\mu,G,x}).
\tag{7}
$$
The two probabilities are the continuation state-path laws under the **same executed plan**, with true and selected transition parameters. This follows from optimism, (4) in the selected model, and the bounded return. Neither measure uses the unexecuted optimistic plan. For episode-start pseudo-regret average (7) over the context distribution. This distinction is useful when the identity of a future safety constraint is revealed by the context.

### 5.1. Cost information along sampled paths

For each group use $M=I+\sum yy^\top$ for the past observed triple features $y$, and $\widehat\gamma=M^{-1}\sum y\widehat c$. Intersect the public set with
$$
\|\gamma-\widehat\gamma\|_M
\le L+\sqrt{\log\det M+2\log(4J/\xi)}
$$
for every past episode boundary. Here $\|v\|_M^2=v^\top M v$. The true parameter obeys these bounds simultaneously with probability at least $1-\xi/4$. For completeness let $S=\sum y(\widehat c-c)$. For fixed $u$ the exponential of $u^\top S-u^\top(M-I)u/2$ is a nonnegative supermartingale, since the feature is available before the fresh noise. Steps outside the group leave it unchanged. Mixing with standard normal $u$ and completing the square gives $\exp(\|S\|_{M^{-1}}^2/2)/\sqrt{\det M}$. The chance that it ever reaches $4J/\xi$ is at most $\xi/(4J)$ by stopping at its first crossing. Use the union bound and the regularization bias at most $L$. This is the usual [self-normalized least-squares argument](https://arxiv.org/pdf/1102.2670#page=3). The determinant is at most $(1+TW^2)^d$.

Let $\beta$ bound the displayed radius, so $\beta^2=O(d\Lambda)$ for constant $L$. For each episode $k$ and group $b$ let $M_{kb}$ denote the matrix at its start and let $Z_{kb}$ be the sum of $yy^\top$ from that episode in this group. For a triple in group $b$,
$$
w_{C_k}(e)^2\le \min\{1,4\beta^2 y^\top M_{kb}^{-1}y\}.
$$
For positive definite $M$ and positive semidefinite $Z$ put $v=\operatorname{tr}(M^{-1}Z)$. The nonnegative eigenvalues of $M^{-1/2}ZM^{-1/2}$ sum to $v$. Expanding the product of one plus each eigenvalue shows
$$
\min(1,v)\le2\log(1+v)\le2\log\frac{\det(M+Z)}{\det M}.
\tag{8}
$$
The scalar inequality follows from $\log(1+v)\ge v/(1+v)$. Summing these increments and bounding the maximum by the sum of the group maxima gives, on the actually observed paths,
$$
\sum_k X_k^c\ \le\ O(Jd^2\Lambda^2),\qquad
X_k^c=\max_h w_{C_k}(e_{kh})^2.
\tag{9}
$$
We set a maximum over no observations to zero. In formulas for sampled episodes the optional initial chance step can be omitted. When a cost set is empty define these widths to be zero. The deterministic width estimate remains valid without conditioning the data on future success of any confidence event.

### 5.2. Likelihood confidence for unknown transitions

We give the details because a small probability in an unknown transition should not be treated as a small *safety* violation that can be ignored. It is permissible to approximate expected **value** by a path-law estimate. Every safety certificate still tests the full support.

Write $a(P,Q)=\sum_i(\sqrt{P_i}-\sqrt{Q_i})^2$. Use per-group log likelihoods of observed successors at their actual rows. At each episode boundary keep every candidate whose log likelihood is within $2B_0+2$ of the supremum in the original group family, retaining all earlier such restrictions. Use
$$
\epsilon=1/(TW),\qquad
N=(1+2L/\epsilon)^d,\qquad B_0=\log(4JN/\xi).
$$
The following event has probability at least $1-\xi/4$. The truth is retained forever, and for every candidate retained in a group at a boundary,
$$
\sum_{\text{previous rows of this group}} a(P_*,P_\mu)\le B,\qquad B=8B_0+12 .
\tag{10}
$$
All likelihoods here condition on the row. The learner may be adaptive. Positivity on the known support suffices, without any public lower bound on a transition probability.

To see this, cover the group parameters by an $\epsilon$-net in the family of size at most $N$, using disjoint half-radius balls. On a row with columns $y_i$, each net point $\nu$ gives a probability vector
$$
q_i=\frac{P_\nu(i)+\epsilon\|y_i\|}{1+\epsilon\sum_j\|y_j\|}.
$$
If $\mu$ is within $\epsilon$ of $\nu$, $P_\mu(i)\le (1+\epsilon W)q_i$ for every $i$. Thus the cumulative log likelihood of $\mu$ exceeds that of $q$ by at most $T\epsilon W=1$, and $a(P_\mu,q)\le\|P_\mu-q\|_1\le 2\epsilon W$. For a given net point write $\ell_q,\ell_*$ for cumulative log likelihoods. The process
$$
\exp\left(\frac{\ell_q-\ell_*}{2}
       +\frac12\sum a(P_*,q)\right)
$$
is a nonnegative supermartingale. The conditional expectation of its one-step ratio is $(1-a/2)e^{a/2}\le1$, including along within-episode choices. A first-crossing argument bounds its log by $B_0$ for all prefixes and all net points and groups outside probability $\xi/4$.

Consequently no candidate beats the truth by more than $2B_0+1$. The truth remains eligible. For a retained candidate its net envelope has $\ell_q\ge\ell_*-(2B_0+3)$ at the boundary, hence $\sum a(P_*,q)\le4B_0+3$. The squared triangle inequality with factor two now gives (10). The net is only used in the proof.

### 5.3. An information matrix from upper transition probabilities

We need a bound on current prediction errors of changing likelihood maximizers, including nearly zero probabilities. The following argument uses the linear mixture structure. For now work on event (10) in a single group. Let $D_k$ be its nested transition set at the start of episode $k$. For **any** past or current row, with columns $y_i$ and true probabilities $p_i$, put
$$
u_{ki}=\sup_{\mu\in D_k}|y_i^\top(\mu-\mu_*)|,\qquad
d_{ki}=\sup_{\mu\in D_k}P_\mu(i)+\epsilon\|y_i\|,\qquad
B_k({\rm row})=\sum_i\frac{y_i y_i^\top}{d_{ki}}.
$$
The denominators are available from the candidate family. The quantities $u_{ki}$ using the truth appear only in the analysis. Keep each matrix increment with the weights from the episode when it was observed. Define
$$
M_k=I+\sum_{j<k}Z_j,\qquad
Z_k=\sum_{\rm current}B_k({\rm row}).
$$
Thus $M_{k+1}=M_k+Z_k$. For every retained $\mu$, $v=\mu-\mu_*$ satisfies
$$
v^\top M_k v\le 4L^2+4B=:B_1 .
\tag{11}
$$
Indeed by nesting every candidate still present was present at every earlier boundary. Since the truth was present too, on a past row from episode $j$ one has $d_{ji}\ge\max(p_i,P_\mu(i))$ and $(p-q)^2/\max(p,q)\le4(\sqrt p-\sqrt q)^2$. Apply (10) to the same $\mu$ on all past rows. By Cauchy–Schwarz and taking a supremum separately for each outcome,
$$
u_{ki}^2\le B_1 y_i^\top M_k^{-1}y_i .
$$
To control the **current** Hellinger error of any candidate, set $r=|p_i-P_\mu(i)|$. Then
$$
(\sqrt{p_i}-\sqrt{P_\mu(i)})^2
\le \frac{2r^2}{p_i+r}
\le \frac{2u_{ki}^2}{p_i+u_{ki}}
\le \frac{2u_{ki}^2}{d_{ki}}+2\epsilon\|y_i\|.
\tag{12}
$$
The first inequality uses $p_i+r\le2\max(p_i,P_\mu(i))$. The function $r^2/(p_i+r)$ is increasing, and $d_{ki}\le p_i+u_{ki}+\epsilon\|y_i\|$. Increasing $p_i+u_{ki}$ by $\epsilon\|y_i\|$ decreases the unscaled fraction by at most $\epsilon\|y_i\|$. Thus the entire row error is at most
$$
2B_1\operatorname{tr}\!\left(M_k^{-1}B_k({\rm row})\right)+2\epsilon W.
$$
Using a single fixed candidate's probabilities in the denominators would not justify the outcome-wise supremum. The regularizer also gives $\operatorname{tr}(M_{K+1}-I)\le TW/\epsilon$ since $\|y_i\|^2/d_{ki}\le\|y_i\|/\epsilon$.

Apply (8) to $M_k,Z_k$ in each group. The total additive error is at most $2T\epsilon W=2$. For the true and selected rows on the visited path we have
$$
\sum_k X_k^P \le O(J d^2\Lambda^2),\qquad
X_k^P=\min\left(1,\sum_h a(P_{*,kh},P_{\widehat\mu_k,kh})\right).
\tag{13}
$$
In fact the bound permits a different retained candidate at every row. The cap precedes the time sum over episodes. This is what permits the same beginning-of-episode parameter set to be used at all stages, including repeated visits within a group. The argument does not charge an extra episode length for those visits.

## 6. From visited rows to policy values

Two conversions complete the upper bound. Both need the path under the true transition law, since this is the only one sampled.

### 6.1. A capped path comparison

Consider two path laws $P,Q$ on the same finite tree, starting at the same root. At a common history let $p_t,q_t$ denote the respective next-step laws, specifying arbitrary rows on null branches. Then
$$
{\rm TV}(P,Q)^2\le a(P,Q)\le
7\,\mathbb E_P\min\left\{1,\sum_t a(p_t,q_t)\right\}.
\tag{14}
$$
The first inequality follows by factoring differences of squares and applying Cauchy–Schwarz. For comparison, [Foster, Han, Qian and Rakhlin, Lemma F.2](https://papers.neurips.cc/paper_files/paper/2024/file/4b6908c6695009dd84846e273d6c2607-Paper-Conference.pdf#page=28) give an uncapped adaptive inequality. We include the capped argument, also used in the analysis of factored exploration.

For node masses $x,y$ define
$$
F(x,y)=y-2x+(2\sqrt x-\sqrt y)_+^2.
$$
It equals $2(\sqrt x-\sqrt y)^2$ if $y\le4x$, and $y-2x$ otherwise. In both regimes
$$
(\sqrt x-\sqrt y)^2\le F(x,y)\le 2(\sqrt x-\sqrt y)^2,\qquad
x+y\le F(x,y)+3x .
$$
When a split has laws $p,q$, summing child potentials costs at most $F(x,y)+4x\,a(p,q)$. If $y\le4x$, use the child upper bound and expand the sum to get $F(x,y)+2\sqrt{xy}\,a(p,q)$. If $y\ge4x$, the linear parts sum to the parent potential and the positive part in each child is at most $2\sqrt x|\sqrt{p_i}-\sqrt{q_i}|$.

Start from $F(1,1)=0$. Stop before any split that would take the running row sum to at least one. The sum retained along a path is at most the capped sum. Descendants of a stopped node have total squared Hellinger contribution at most $x+y$, hence cost at most $3x$ extra beyond that node's potential. Under $P$ the probability of stopping is at most the expected capped sum. Adding the two charges proves (14), including paths whose masses are very different. There is no factor exponential in the number of splits.

### 6.2. A predictable bound

For any adapted $0\le X_k\le1$ let $m_k$ be its conditional expectation given the preceding episodes. Except with probability $\eta$,
$$
\sum_k m_k\le 2\left(\sum_k X_k+\log(1/\eta)\right).
\tag{15}
$$
Indeed $e^{-x}\le1-(1-e^{-1})x$ on $[0,1]$. The exponential of $(1-e^{-1})\sum m_k-\sum X_k$ is a nonnegative supermartingale starting at one. Use Markov's inequality and $1-e^{-1}>1/2$.

Apply (15) to each of (9) and (13) with $\eta=\xi/4$. The variables are defined on the original experiment, extending model selections arbitrarily on a fallback episode, and the confidence events are intersected with these two conclusions afterwards. By (5), before averaging over contexts,
$$
U_{C_k}(G,x)^2 \le \mathbb E[X_k^c\mid{\rm past},x]/\rho.
$$
By (14), the squared path TV in (7) is at most $7\mathbb E[X_k^P\mid{\rm past},x]$. The learner can specify the whole context-dependent choice at the start of the episode, so conditioning on $x$ here uses no unobserved future noise. Average and sum. Cauchy–Schwarz and (7) give with probability at least $1-\xi$
$$
R_K\le 1+A_0HK\zeta+
O\!\left(H d\sqrt{JK}\,\Lambda
  \left(1+\frac{A_0}{\Delta\sqrt{\rho}}\right)\right)
\tag{16}
$$
together with safety on the entire selected subgraphs. We may always use the smaller of this bound and $HK$. Take $\xi=\min(p,1/(K+1))$ for the expected upper bound, adding at most $H$. This proves the upper part of (2).

The transition estimate is one way of getting a variance-sensitive result without prescribing the form of a value-iteration bonus. For other methods and the unconstrained rates, compare [Zhou, Gu and Szepesvári](https://arxiv.org/pdf/2012.08507#page=1) for stage-dependent linear mixtures and [Huang et al.](https://arxiv.org/pdf/2312.04464#page=6) for a shared parameter. Their horizon conventions should be distinguished from a uniform per-step reward bound. The safety loss in (16) comes from making a plan executable against **all** remaining costs. Transition estimation alone cannot bound it.

## 7. A matching lower bound with unsafe states

This section shows why all the powers in (2) occur together. One observation identifies which constraint may matter. After a commitment the constraint is only sometimes observed, and a bad commitment cannot be undone on that branch. The learner has to learn a separate direction for each group of stages. Values are known even before the transition model is disclosed.

### 7.1. Construction and certification properties

Let
$$
r=d-2,\qquad m=\min(J,H-2),\qquad
B=\left\lfloor\frac{1}{\max(\rho,1/K)}\right\rfloor,\qquad
\omega=1/B .
$$
Thus $r\ge d/3$, $m\ge J/3$, and
$$
\max(\rho,1/K)\le\omega\le2\max(\rho,1/K).
$$
Draw independent uniform sign vectors $s_j\in\{-1,1\}^r$ for $1\le j\le m$ once, before learning. These vectors index the family. Fix $0<\epsilon_0\le\Delta/4$ as chosen below.

1. Stage one draws a uniform $j\in[m]$ independently in each episode, with reward and cost zero. The observation names the context. It associates a potential unsafe state to stage $h_j=j+2$. Give the $m$ stages distinct groups and assign the remaining stages so as to use exactly $J$ groups. Additional groups need no unknown signs.
2. At stage two the learner chooses a load $\ell\in[0,1]$ and a direction $v\in\{-1/\sqrt r,1/\sqrt r\}^r$. There are $B$ equiprobable successor slots. Just one is active. All later states carry $j,\ell,v$ and the activity flag, with forced deterministic continuations. Each stage from two through $H$ inclusive pays $\ell$. No later decision can reduce that load.
3. Only at $h_j$ on the active branch is there a nonzero cost. It is
   $$
   c_j(\ell,v)=\ell\left[\Delta+\epsilon_0
       \left(1-\langle s_j,v\rangle/\sqrt r\right)\right].
   \tag{17}
   $$
   The threshold is $\bar c=\Delta$. Every cost report has independent unit Gaussian noise. The state carrying the commitment at $h_j$ is unsafe whenever (17) exceeds the threshold. If the state is terminal it is already too late at entry. Otherwise every local action has the same unsafe cost.

Here is a common linear mixture implementation. In the informative row take feature $(1,\ell,\ell v)$. Every other supported triple of probability $b$ has feature $(b,0,0_r)$. The transition parameter is the first basis vector in every group, and the cost parameter in group $j$ is
$$
(0,\Delta+\epsilon_0,-\epsilon_0 s_j/\sqrt r).
$$
Use zero in any unused cost group. These prescriptions agree at all stages that share a parameter. Features can include the stage through the state identity. The common norm bounds can be $L=2$ and $W=2$. The within-row spread is zero. All costs are between zero and $\Delta+2\epsilon_0\le1$. One may disclose the transitions, the finite list of possible cost parameters and the entire observation mechanism. The zero-load plan is a known safe seed of slack $\Delta$ at every step. There are unsafe states even though only a single scalar cost observation in an episode can depend on the hidden vector.

Scaling $\ell$ toward zero realizes (6) with zero baseline and has reward loss at most $H(1-\lambda)$. The only possibly uncertain triple is seen with probability $\omega\ge\rho$. Thus (4) and (5) hold with $A_0=1$, $\zeta=0$, even for arbitrary subsets of the family. The optimal safe choice in context $j$ is $\ell=1$ and $v=s_j/\sqrt r$. No unsafe behavior can earn more either.

### 7.2. Information in the observed costs

Fix the full sequence of contexts and write $n_j$ for their counts. We can condition on this sequence because it is independent of the parameters and of all learner and observation coins. Consider two sign tables differing only at coordinate $i$ in context $j$. The path KL in either direction is at most
$$
2\omega\epsilon_0^2 n_j/r^2.
$$
The sole mean shift conditional on an active observation is of absolute size $2\epsilon_0\ell/r$, and its unit Gaussian divergence is half the square. The activation is independent of the decision. This calculation permits any randomized, adaptive strategy, including a learner that continues to receive data after failure. There is no added indication that the unknown cost passed the threshold. The observation protocol reports the noisy cost and next state. One may also stop the learner on a first violation for evaluation of safety, with the underlying experiment continued for the comparison as specified in §7.3.

Pair the tables and apply Pinsker to the sign decision at any occurrence of $j$. Across the two equiprobable tables the sum of probabilities of opposite decision errors divided by two is at least
$$
\frac12\left(1-\frac{\epsilon_0\sqrt{\omega n_j}}{r}\right).
$$
This follows by taking the event that the proposed direction's $i$th coordinate is positive. Even the full trajectory laws differ by at most the subtracted TV bound. The sign can be read from the learner's selected action, including when the load is zero. Let $D_k\in[0,1]$ be the fraction of signs in error at episode $k$. Summing over the paired coordinates and contexts gives
$$
\mathbb E\sum_k D_k
\ge \frac K2-\frac{\epsilon_0\sqrt\omega}{2r}\mathbb E\sum_j n_j^{3/2}.
$$
Cauchy–Schwarz and the independent uniform draws give
$$
\mathbb E\sum_j n_j^{3/2}
\le \sqrt{K\mathbb E\sum_j n_j^2}
=K\sqrt{1+(K-1)/m}.
$$
Choose
$$
\epsilon_0=\min\left(\Delta/4,\ \frac{r}{8\sqrt{\omega(1+K/m)}}\right).
\tag{18}
$$
Then $\mathbb E\sum_k D_k\ge7K/16$. Replacing exposure probability by one or treating the context as unknown when choosing the load would give a different experiment.

### 7.3. Realized violations and signed policy regret

Let $U_k$ be the indicator that the load and direction chosen would be unsafe on the active branch. This is defined before drawing the activation, for a fixed true model. Do **not** count every such decision as a violation. Let $I_k$ indicate no earlier violation. Then $\omega\sum_k\mathbb E[I_k U_k]$ is exactly the probability of at least one violation, by disjointness of first violations. Also $\mathbb E[1-I_k]\le p$. Therefore
$$
\mathbb E\sum_k U_k\le p(1/\omega+K)\le 2pK.
\tag{19}
$$
This holds model by model. If there is an external failure flag, compare the strategy in a simulation always returning the no-failure flag while supplying the actual observations. The true and simulated experiments coincide until the first violation. Consequently (19) holds in that simulation and the information argument applies there. One can discard simulated decisions after the first violation at an additional cost at most $pK$ in counts of bounded variables. The basic protocol needs no such flag.

On a safe commitment,
$$
\ell_k(\Delta+2\epsilon_0 D_k)\le\Delta
\quad\Longrightarrow\quad
1-\ell_k\ge\frac{2\epsilon_0 D_k}{\Delta+2\epsilon_0 D_k}
\ge\frac{\epsilon_0}{\Delta}D_k .
$$
Hence the per-episode loss is at least $(H-1)(\epsilon_0/\Delta) D_k(1-U_k)$. In the basic protocol the expected sum of the last factors is at least $7K/16-2pK\ge3K/8$. To get a probability bound on pseudo-regret, replace each factor by its conditional expectation given the history used for $V_k$, separately in each model. This sum is still between zero and $K$ with the same expectation under the sign prior. There is a model with expectation at least $3K/8$, hence probability at least $1/4$ that the sum is at least $K/8$. Conditional expected losses dominate those same conditional factors with their original coefficient. This proves a lower bound with constant probability as well as in expectation. With a failure flag the argument uses $3K/8-pK$ in place of $3K/8$ and slightly smaller constants, by coupling before computing the conditional factors. Rewards after failure may be set to zero without helping the learner.

For $K\ge m$ and $\rho\ge1/K$, the second entry of (18) divided by $\Delta$ is at least
$$
\frac{r}{16\Delta}\sqrt{\frac{m}{\rho K}} .
$$
If $K<m$, use $\omega\le1$ in (18) to see that $\epsilon_0/\Delta$ is bounded below by a numerical constant. If $\rho<1/K$ use $\omega=1/K$ and $(1+K/m)/K\le2$. Since $m\ge J/3$ and $r\ge d/3$, these inequalities give the claimed lower rate (2). The same construction with $J=1$ works with a **single** cost and transition vector used throughout an episode. With $J=H$ the independently indexed constraints account for the extra square root in the horizon.

In particular take $d,H$ fixed, $\rho=1$, $J=1$ and $\Delta=K^{-1/4}$ for sufficiently large $K$. The lower order is $K^{3/4}$. An upper bound consisting of an unconstrained $\sqrt K$ term and an additive $1/\Delta^2$ term, even allowing logarithms, would have order at most $\widetilde O(\sqrt K)$. Taking instead $\rho=1/K$ and constant $\Delta$ gives linear regret. Both conclusions use state commitments with no subsequent safe alternative on a bad branch. The known seed and even known transition probabilities persist.

## 8. When randomization and other geometry can help

The preceding rates concern a uniform class of problems. For a **fixed finite family** there is also a qualitative test independent of the rate hypotheses. It directly checks what can be learned on subgraphs that remain safe in several models at once.

Assume finitely many states, actions and possible environments with common known supports, known common rewards and a common safe seed. The list, including its observation laws, is public, and one member is used in all episodes. Use independent unit Gaussian cost noise. Each episode starts at the common state. The following criterion allows randomization and within-episode dependence on noisy cost reports.

* Start with the set $B$ of all models. Compute the common viable subgraph by backwards removal, requiring all models to pass the threshold at each supported successor and a common viable continuation at all those successors. Remove unreachable pairs as well.
* Partition $B$ by agreement of the observations on that subgraph. Two models agree if every remaining reachable row has the same transition probabilities and the same cost means at each supported successor. Repeat the calculation on every smaller piece until no piece splits. Use the common viable graph of that final piece in the next test.
* **Test.** In each final piece, is the best common safe value equal to the optimal safe value of every member?

This is necessary and sufficient for a sequence of algorithms with failure probability tending to zero and expected regret $o(K)$ uniformly on the list. In fact a positive answer admits logarithmic regret and polynomially small failure probability. A negative answer forces linear regret at every sufficiently small fixed failure probability, where the threshold can depend on the family. This criterion is for a fixed finite list, without a uniform sample bound in terms of only $d,H,\Delta$.

### 8.1. Sufficiency

At a split, enumerate the finite set of deterministic safe policy trees of the common viable graph. Each retained triple can be reached with positive probability by at least one tree. A difference in a row therefore gives different observable trajectory distributions for some tree. Indeed equality of the laws would imply equality of the conditional observations given the relevant positive-probability state-action history. Select for each separated pair one such tree and one measurable event with different probabilities. The events can be chosen using a state history, a successor and, when necessary, a rational threshold on a cost observation. All choices can be made using the public list. Repeat these tests independently across fresh episodes, estimating each event probability to less than a third of the smallest positive separating gap.

For example, for a gap $g>0$, the empirical mean of a binary event from $N$ repetitions misses its probability by at least $g/3$ with probability at most $2e^{-2Ng^2/9}$. There are finitely many tests and splits. With $O(\log(K+1))$ episodes, with a family-dependent constant, every test along the correct route succeeds except with probability at most $(K+1)^{-2}$. This follows by a union bound at each step conditional on correct earlier choices. Choose any child consistent with the estimates within the selected tolerance, and use the seed on inconsistent estimates. On the success event the learner is always safe. At a final piece all rewards and transitions in the common graph agree, so one common maximizing policy reaches every member's optimum when the test passes. The expected regret is at most the cost of the tests plus $HK/(K+1)^2$. If the horizon is too short for the tests, just use the seed.

### 8.2. Necessity even with noisy reports during an episode

Fix a final piece $B$ that fails the test, and a member $i$ with a gap $g>0$ between its optimum and the best common safe value. A departure is the first choice outside this piece's common viable graph. Before that decision all observation laws are the same in the piece, even for history-dependent learners. So the event of ever making such a departure has a common probability $q_B$ and a common distribution of the history at departure.

There exists a constant $\kappa_B>0$ such that, given a first departure and its history, the sum over models in $B$ of the conditional probabilities of a violation by the end of **that episode** is at least $\kappa_B$. Here are details to account for an adaptive learner that might use observations after departing to try to choose the right continuation.

For each supported triple take the pointwise minimum over the models of the joint densities of its successor and cost observation, with counting measure for the successor and Lebesgue measure for the report. Its integral for that successor is strictly positive, by common support and strictly positive Gaussian densities. Let $\alpha>0$ be the smallest such integral over the finite list of triples, taking $\alpha\le1$. In backward removal, each excluded decision at a reached state has some successor on which either a model violates immediately, or the next state is not common viable. In the first case the sum of violation probabilities is at least $\alpha$. In the second case integrate the continuation bound against the common lower density at this successor. At the next state every action is excluded, so the bound holds for any conditional action distribution, even after seeing the report. One can first condition on a fixed learner seed, since the pre-departure history including that seed has the same law in every model. Backward induction thus gives $\kappa_B=\alpha^H$ as a valid choice. Unreachable actions discarded in building the graph cannot be a first departure at an unreachable state.

Averaging over the common distribution of first departures and using safety in each member gives
$$
q_B\le |B|p/\kappa_B.
\tag{20}
$$
In model $i$, couple the learner to a policy constrained to the common graph by switching to a common safe continuation at the first departure and using a common safe policy thereafter. The coupled policy has expected reward at most $K(V_*^i-g)$, since the common graph is fixed and its optimum cannot be beaten using past episodes. The rewards disagree on paths of probability at most $q_B$, by at most $HK$. Therefore the learner's expected regret is at least $K(g-Hq_B)$. For $p\le g\kappa_B/(2H|B|)$ this is at least $gK/2$. This proves necessity and identifies where conditional observation overlap enters. It would be invalid to conclude that a learner departing the graph must violate in a **specified** model with certainty.

Section 8 can certify problems that have no convenient radial geometry. It can also reject a problem before any attempt to change the variance analysis. It neither takes a limit of finite lists to infer uniform learnability nor treats rare catastrophic states as negligible contributions to an expected-cost constraint.

## 9. Interpretation and checks

A star assumption in a different model may have quite different content. For example [Amani et al., Assumption 5](https://arxiv.org/pdf/2106.06239v1#page=6) use every scalar interpolation parameter in $[0,1]$ for local action features. Their isolated-action example anticipates the problem with missing intermediate actions. [Roknilamouki et al., Assumption 2.3](https://proceedings.mlr.press/v267/roknilamouki25a.html) treat nonconvex geometry with a safe action at every state. [Pacchiano, Ghavamzadeh and Bartlett, Theorem 21](https://jmlr.org/papers/volume26/24-0267/24-0267.pdf#page=15) give a stage-wise bandit lower comparison with a term inverse quadratic in baseline slack. Such comparisons do not make an additive term sufficient for the commitment problem. [Turchetta et al.](https://arxiv.org/pdf/1606.04753v2#page=1) and [Roderick et al.](https://arxiv.org/pdf/2007.03574v2#page=5) study other ways to expand a safe region. Returnability, analogies, communication and probability bounds have specific roles in their respective models. We use neither return visits to a failed episode nor an oracle labeling the safety of unvisited states.

Our lower conclusion for the printed assumptions is about their explicit mathematical content. It does not preclude a theorem with extra reachability or information hypotheses. The stochastic example fixes one reading of the column notation, which is important when the number of supported successors changes with the stage. The matching upper and lower rates in the modified class are up to log factors, with the margin, visibility and grouping hypotheses stated in §§4–7. They do not give an efficient implementation for arbitrary public action spaces. The finite-list test has family-dependent constants.

The finite experiments check the two different star conditions, the stochastic geometry, likelihood and width estimates, grouped sampling, first-violation accounting and common-safe experiments. The formal certificate checks mathematical components. The stochastic process arguments, model constructions and full conclusions require the manuscript as well.
