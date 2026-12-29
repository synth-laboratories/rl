# What supervised oracles can learn in offline control

**Answer under black-box access.** For arbitrary restricted policy families the proposed universal reduction fails. In §§6–7 we give a two-decision construction with four actions, discount $1/2$, single-policy density bound eight and global Bellman closure in one step. With polynomially many supervised calls, the worst-case expected loss in the random-start construction is at least $1/16-o(1)$ even for an unrestricted output policy. The class sizes have logarithms of order $\log^2 N$. The lower bound applies both to ordinary polynomial-size supervised queries with an abstract no-regret guarantee and to arbitrarily long empirical objectives with exact sampling from exponential weights. These are two separate precise oracle formulations. A deterministic-start version with behavior-occupancy sampling has gap $1/32-o(1)$ and density bound four. The construction uses the difference between information contained in a policy at a single state and its behavior across successive states.

There is a complementary positive answer for policy sets supporting a greedy selector on averages of critics. We first prove the statistical reduction, since it explains why restricting the actor matters. Readers interested only in the obstruction can go directly to §6. The lower bound does not concern efficient manipulation of a particular explicit representation, or the stronger comparator-state policy oracle used in ATAC.

Pessimism has a computational difficulty even before we compare different policies. Testing the Bellman equation of a function is a regression problem, but choosing the function changes the regression targets. A constrained search over the entire consistent set can be much harder than supervised regression.

We give a reduction using an ordinary squared-loss regression oracle and a full-information online prediction oracle for the value class. Both see only supervised examples. With one fixed offline batch the reduction produces a **reusable pessimistic score** and an associated mixture of critics for any requested policy. The score is a lower confidence bound on the policy's true return. Its observable slack pays for the squared population Bellman residual of the returned mixture. Neither a density-ratio class nor a Bellman-error minimization oracle is used. The distinction between the score and the critic's own initial value is important.

The reduction yields a root-sample guarantee for policy optimization with the no-regret policy interface of [Cheng, Xie, Jiang and Agarwal, Definition 4](https://arxiv.org/pdf/2202.02446v2#page=5) at its usual square-root rate. We distinguish this interface from online learning on exogenous supervised examples. In the latter case our joint reduction applies to sets with the greedy selector in (14), without a specialized no-regret policy oracle. We describe the extra issue for arbitrary restricted policy classes separately.

## 1. Data, normalization and the desired certificate

Take $N$ independent transitions $(X,R,Y)$, where $X=(S,A)\sim\mu$, $R\in[0,1]$ and $Y$ is the next state. Rewards may be random. Use a discount $0\le\gamma<1$ and a known initial law $\rho$ from which we can sample. Write $b=1-\gamma$, $J(\pi)$ for ordinary discounted return, $f(x)\in[0,1]$ for a normalized action value, and $f(s,\pi)=\mathbb E_{a\sim\pi(\cdot|s)} f(s,a)$. Use the notation
$$
 T_\pi f(x)=\mathbb E[bR+\gamma f(Y,\pi)\mid X=x],\quad
 j_\pi(f)= b\,\mathbb E_\rho f(S,\pi),\quad v_\pi=b^2 J(\pi).
$$
Write $q_\pi=bQ^\pi$ and $d^\pi$ for the normalized discounted state-action occupancy, with state marginal $d^\pi_S$. Thus $j_\pi(q_\pi)=v_\pi$.

Take finite nonempty classes $F,\Pi$. For every queried policy $\pi$ suppose $q_\pi\in F$ and for every $g\in F$ there exists $g'\in F$ with $g'=T_\pi g$ almost surely under $\mu$. Exact global Bellman closure for finite $F$ implies the first condition as well by contraction and finiteness. For closure only on the sample distribution we state realizability explicitly. We use $\|u\|^2=\mathbb E_\mu u^2$. No convexity of $F$ is required.

A comparator is a stationary policy $\nu\in\Pi$ unless explicitly stated otherwise. In particular coverage by itself does not put a comparator in the optimization domain. For such a policy let $C_\nu$ be any number at least one satisfying
$$
 \mathbb E_{d^\nu}(T_\pi f-f)
 \le \sqrt{C_\nu}\,\|T_\pi f-f\| \quad(\pi\in\Pi,\ f\in\operatorname{conv} F).
 \tag{1}
$$
A bounded occupancy ratio with bound $C_\nu$ suffices, as does a density with squared second norm at most $C_\nu$, by Cauchy–Schwarz. A transfer guarantee only for individual members of $F$ need not pass to mixtures. Here we use ordinary single-policy coverage or (1) directly. No coverage is assumed for iterates.

The identity behind the reduction is
$$
 v_\nu = j_\pi(f) + \mathbb E_{d^\nu_S}[f(S,\nu)-f(S,\pi)]
              + \mathbb E_{d^\nu}(T_\pi f-f) .
 \tag{2}
$$
This follows by summing the difference of consecutive discounted expectations of $f(S,\pi)$. We seek an observable $s$ and a returned $f$ satisfying
$$
  j_\pi(f)+\frac{\|T_\pi f-f\|^2}{2\lambda}
       -\frac{K D}{\lambda n} \ \le\ s\ \le\ v_\pi ,
 \tag{3}
$$
where $\lambda>0$ is a tuning parameter, $D$ is logarithmic, $n=\lfloor N/2\rfloor$ and $K$ is an absolute constant. Combining (1)–(3) will control the last term of (2) even for an extremely pessimistic critic. It also permits selection of the tuning parameter without knowing $C_\nu$.

## 2. Oracle model and procedure

A supervised least-squares query supplies examples $(x_i,y_i)$ and asks for a minimizer over $F$. Use a fixed tie rule. The second oracle is a standard finite-expert online learner for signed linear losses on predictions of $F$. Each round has a distribution $p_t$ over $F$. We can sample independently from it before posting the loss, which has the form $\ell_t(g)=a_t g(x_t)+c_t$. The additive constant is optional. No loss couples predictions at two examples. The guarantee used for $|\ell_t(g)|\le u_t$ is
$$
 \sum_t\mathbb E_{p_t}\ell_t(g) \le
 \sum_t\ell_t(g_0) + \eta\sum_t u_t^2+\frac{\log |F|}{\eta}
 \qquad (g_0\in F).
 \tag{4}
$$
Here $\eta=1/256$. The bound need only hold at the final horizon. Uniform-prior exponential weights with updates proportional to $\exp(-\eta\ell_t)$ has (4), by telescoping log normalizers and applying the bounded-variable exponential moment bound each round. Other online oracles with a comparable second-order bound work with adjusted constants. One can equivalently restart independent copies on the same posted history to draw predictions. The guarantee concerns **mean losses** of the oracle distributions, pathwise for every posted sequence. A single draw with expected regret against an oblivious loss sequence would be a different interface. We count oracle calls, without asserting that an ERM routine can implement the online oracle for every class.

Use $N\ge2$. Split the data into two independent parts, keeping $n$ observations in each. Fix a finite nonempty grid $\Lambda\subset(0,1]$ with $\lambda^2 n\le D$ for each $\lambda$, where
$$
 D=\log(64(n+1)^2 |F|^2 |\Pi| |\Lambda|/\delta),\qquad 0<\delta<1 .
$$
A critic query specifies $\pi\in\Pi$ and $\lambda\in\Lambda$. Start a new learner with the **same** initial state each time. For each $t=1,\ldots,n$ do the following.

1. Draw $m=\lceil 8n^2 D\rceil$ independent $g_i$ from $p_t$. Form $f_t=m^{-1}\sum_i g_i$. For each $g_i$ fit $\widehat g_i\in F$ by least squares on the first part with labels $bR+\gamma g_i(Y,\pi)$. Define
$$
 z_t=m^{-1}\sum_i \widehat g_i-f_t .
$$
This function is fixed before reading transition $t$ of the second part.
2. Read that transition $(X_t,R_t,Y_t)$ and set $z=z_t(X_t)$, $u_t=3\max\{\lambda,|z|\}$. Draw one of three branches with equal probability, independently conditional on the transition. Post the corresponding supervised loss
$$
 \ell_t(g)=
 \begin{cases}
 3\lambda b\,g(S_0,A_0), &S_0\sim\rho,\ A_0\sim\pi(\cdot\mid S_0),\\
 3z(b R_t-g(X_t)), &\text{current example},\\
 3z\gamma g(Y_t,A'_t), &A'_t\sim\pi(\cdot\mid Y_t).
 \end{cases}
 \tag{5}
$$
For a fixed queried policy, the branch, state draws and action seeds are independent of the fresh critic draws conditional on the preceding history and the first part. The joint actor construction in §5 handles the resulting actions separately. Their coefficients can depend on these draws. Positive and negative linear costs are equivalent to scaled absolute losses with binary labels, up to the displayed additive constants.

Return
$$
 f=\frac1n\sum_t f_t,\qquad
 s=\frac{\sum_t\ell_t(f_t)-2\eta\sum_t u_t^2-2D/\eta-3}{\lambda n}.
 \tag{6}
$$
Here $f_t$ in a loss means evaluating the released mixture, not drawing another function. The procedure uses $n$ posted examples and $nm$ regression calls. Even replaying histories from scratch costs only polynomially many online calls. Ratios of occupancies never enter the procedure. The one transition per loss is sufficient because the coefficient $z_t$ was specified as a function of the current state-action pair before the fresh outcome was seen.

## 3. Why the score is safe

**Theorem 1.** Fix the tie and initialization rules above. With probability at least $1-\delta$, (3) holds simultaneously for all $(\pi,\lambda)\in\Pi\times\Lambda$ with $K=2048$. The query can be chosen after seeing the data and after any earlier queries. To reuse a query, memoize its output, or replay it with the same random tape. No iteration of the policy learner needs a new offline batch.

**Proof.** Conceptually give each query its own random tape before the algorithm begins. For a fixed query the first part of the data and all earlier second-part observations can affect the functions at round $t$, but the $t$-th second-part observation is independent of that history. This statement is for a fixed policy and parameter. The final simultaneous event, obtained by a union bound over possible queries rather than possible sequences of queries, justifies adaptive use. Randomness need only be generated for requested queries. The first part can be shared across queries.

### Regression and sampling

On the first part, simultaneously for all $\pi$ and $g\in F$, the empirical square-loss minimizer satisfies
$$
 \|\widehat g-T_\pi g\|^2\le 16D/n .
 \tag{7}
$$
Indeed fix the policy, the function and a candidate $h\in F$. Write $h_*=T_\pi g$ and let $Z$ be the difference of the squared losses of $h$ and $h_*$ on one observation. The conditional mean of the label is $h_*$. Thus $\mathbb EZ=\|h-h_*\|^2=d$, $|Z|\le1$ and $\mathbb EZ^2\le4d$ by factoring the difference of squares. The elementary inequality $e^u\le1+u+u^2$ on $[-1,1]$ gives $\mathbb E e^{-Z/8}\le 1-d/16$. An empirical excess no greater than zero therefore has probability at most $e^{-nd/16}$. Completeness ensures a representative of $h_*$ in $F$. A union bound gives (7). With $e_t=T_\pi f_t-f_t$, affinity and Jensen now imply
$$
 \|z_t-e_t\|^2\le 16D/n .
 \tag{8}
$$
We never fit the regression of a mixed target against $F$.

For each round the loss uses one random state-action pair. Its identity is independent of the $m$ draws given the past before those draws, since the branch is uniform and the fresh transition and action samples are independent of those draws. Its coefficient may depend on them, but has magnitude at most three. Conditional Hoeffding gives, except with probability $2\exp(-2m/n^2)$,
$$
 |\ell_t(f_t)-\mathbb E_{g\sim p_t}\ell_t(g)|\le 3/n ,
 \tag{9}
$$
where the expectation evaluates the **realized loss function** on the distribution. This is not an expectation over its coefficient. One such comparison per step suffices, even if the state space is very large.

### Using a fresh example to price a direction

Write $\mathbb E_t$ for conditional expectation after computing $f_t,z_t$ and before the fresh transition and branch. For any predictable $g$,
$$
 \mathbb E_t\ell_t(g)=\lambda j_\pi(g)+\langle z_t,T_\pi g-g\rangle_\mu .
 \tag{10}
$$
In particular the second term vanishes for $q_\pi$. The equation also holds for $f_t$. We use two one-sided martingale estimates
$$
 \begin{aligned}
 \sum_t \ell_t(q_\pi)&\le n\lambda v_\pi+\eta\sum_t u_t^2+D/\eta,\\
 \sum_t \ell_t(f_t)&\ge\sum_t\mathbb E_t\ell_t(f_t)-\eta\sum_t u_t^2-D/\eta .
 \end{aligned}
 \tag{11}
$$
For either signed loss $X_t$, $|\eta X_t|\le 3\eta<1/2$. Thus $\exp(\eta X_t-\eta^2 X_t^2)\le1+\eta X_t$. Subtracting $\eta\mathbb E_t X_t$ in the exponent gives conditional expectation at most one. Multiply over time and apply Markov's inequality, then use $X_t^2\le u_t^2$. Each bound costs failure probability $e^{-D}$. This proof does not require the range to be predictable.

Equations (4), (9) and the first bound in (11) imply $s\le v_\pi$. To see the reverse estimate, note that $Z_t=z_t(X_t)^2\in[0,1]$ and
$\mathbb E_t e^{Z_t}\le\exp(2\mathbb E_t Z_t)$ by convexity and $e-1<2$. With failure probability at most $e^{-D}$ the same product argument gives
$$
 \sum_t u_t^2\le9n\lambda^2+9\sum_t Z_t
 \le18 D+18\sum_t\|z_t\|^2 .
 \tag{12}
$$
Since $2\langle z_t,e_t\rangle_\mu=\|z_t\|^2+\|e_t\|^2-\|z_t-e_t\|^2$, substituting (8), (10)–(12) in (6) yields
$$
 \begin{aligned}
 n\lambda s\ \ge\ &\lambda \sum_t j_\pi(f_t) + \frac12\sum_t\|e_t\|^2
  + (1/2-54\eta)\sum_t\|z_t\|^2\\
  &-8D-54\eta D-3D/\eta-3 .
 \end{aligned}
$$
The coefficient of the last sum is positive. Jensen's inequality for the mean critic and affinity of $T_\pi$ give (3). The total exceptional probability is bounded by
$|\Pi||F|^2 e^{-D}+|\Pi||\Lambda|(3e^{-D}+2n e^{-16D})\le\delta$.
This concludes the proof.

The key balance is in (12). The same quantity that controls the online learning cost appears with a positive coefficient in the conditional payoff. Bounding the loss ranges by their common maximum before summing can lose the root-sample guarantee.

## 4. Policy optimization and adaptation

Take $L=1+\lceil\log_2 n\rceil$, let $D$ be as in §2 with $|\Lambda|=L$, and take
$$
 \lambda_i=\min\{1,\sqrt{D/n}\}\,2^{-i/2},\qquad i=0,\ldots,L-1.
$$
For each $i$ run the policy learner afresh for $M$ rounds. On round $k$ obtain $\pi_k$, query (6) at $(\pi_k,\lambda_i)$, and feed the returned function $f_k$ to the policy learner as a gain. Record the mean of the returned scores for each run. Select the run of highest mean score. At deployment sample one uniform index from its $M$ iterates and use that policy for the episode. The performance below is that of this mixture, including its randomization.

**Theorem 2.** For the run using $\lambda_i$, define
$$
 A_i(\nu)=\frac1M\sum_{k=1}^M \mathbb E_{d^\nu_S}
           [f_k(S,\nu)-f_k(S,\pi_k)] .
$$
With probability at least $1-\delta$, simultaneously for all $\nu\in\Pi$ satisfying (1),
$$
 b^2(J(\nu)-J({\rm out}))
 \ \le\ \min_i \left\{A_i(\nu)+\frac{\lambda_i C_\nu}{2}
                       +\frac{2048D}{\lambda_i n}\right\}.
 \tag{13}
$$
For example, when $A_i(\nu)\le r_M$ for every run and $r_M\ge0$, the right side can be replaced by
$r_M+3000\sqrt{C_\nu D/n}$.

**Proof.** Fix a run and apply (2) at each policy with its returned critic. Bound the last expectation by (1) and use
$\sqrt{C_\nu} x\le x^2/(2\lambda_i)+\lambda_i C_\nu/2$.
The first and last terms together are at most the score plus the two explicit penalties by (3). Average and use that the selected mixture's value dominates every run's average score. This proves (13). For the example, if $C_\nu D/n\ge1$ the trivial gap bound in normalized units suffices. Otherwise choose $i=\lceil\log_2 C_\nu\rceil$. Its parameter lies between $\sqrt{D/(2nC_\nu)}$ and $\sqrt{D/(nC_\nu)}$, and substitution proves the claim.

Here are three useful instances.

1. If a policy oracle returning iterates in $\Pi$ has the guarantee of [Definition 4](https://arxiv.org/pdf/2202.02446v2#page=5) with $r_M\le D_0/\sqrt M$ in our units, $M=\lceil n(1+D_0^2)\rceil$ suffices. The original little-oh definition alone gives no polynomial iteration count. This includes no density-ratio estimation by the critic.
2. For statewise menus, or more generally the greedy selectors of §5, a different reduction dispenses with any actor regret assumption. It uses pointwise optimization and the same supervised critic interfaces.
3. If the policies can be enumerated in polynomially many calls, the actor oracle is unnecessary. Choose the maximum score over all queries. For a comparator $\nu\in\Pi$ take its own query, hence zero actor term in (2). This also works for single-policy evaluation when that policy is covered.

## 5. A joint reduction for classes with a greedy selector

We next avoid any policy oracle that promises gains under the comparator's unknown state distribution. Assume global Bellman closure for policies in $\Pi$ and pointwise optimization of mixtures in the following precise sense. For every finite empirical average $f$ of elements of $F$, we can evaluate a policy $G(f)\in\Pi$ with
$$
 f(s,G(f))\ge f(s,\pi) \qquad (s\in\mathcal S,\ \pi\in\Pi),
 \tag{14}
$$
where $s$ ranges over states. The selector depends only on its argument and fixed class information. It can be implemented directly for full actions or products of known finite menus by taking the smallest maximizing index separately at each state. For stochastic policies assume their finite action probabilities are available. The condition only concerns the critics used to choose policies. We do not assume access to an occupancy optimizer, a predictor of density ratios, or optimal policies for all possible reward functions. Here let $C_\nu$ bound $\|d^\nu/d\mu\|^2$ with absolute continuity, or assume the resulting positive-part transfer bound directly.

For each grid point run **one** copy of the critic learner. After sampling its $m$ functions at round $t$, set $\pi_t=G(f_t)$ and do all the first-part regressions at this policy. Let $w_t$ be the signed instrument defined as $z_t$ in §2. Now use
$$
 e_t=T_{\pi_t}f_t-f_t,\qquad z_t=[w_t]_+,\qquad r_t=[e_t]_+ .
$$
Use (5) at $\pi_t$ with this new instrument. In addition draw $S_{0t}\sim\rho$ for each round independently from all other draws. Write $g(s,\pi_t-\pi)=g(s,\pi_t)-g(s,\pi)$. Record the following auxiliary payoff as a function of $g$ and $\pi$:
$$
 B_t(g,\pi)=\lambda b\,g(S_{0t},\pi_t-\pi)+
 \gamma z_t(X_t) g(Y_t,\pi_t-\pi).
 \tag{15}
$$
Keep the two contexts and coefficients for each $t$. After all rounds, find a stationary mixture $\bar\pi\in\operatorname{conv}\Pi$ satisfying
$$
 \sum_{t=1}^n B_t(g,\bar\pi)\le1\qquad(g\in F).
 \tag{16}
$$
Only ordinary supervised calls are needed for this step, as shown below. Return $\bar\pi$ with the observable score
$$
 s_\lambda=\frac{\sum_t\ell_t(f_t)-3\eta\sum_t u_t^2-3D/\eta-4}{\lambda n}.
 \tag{17}
$$
Use the output of the highest scoring run. Each decision uses a fresh draw from the selected mixture. Sampling a policy once per episode could give a different value.

**Theorem 3.** Under the hypotheses of this section, with probability at least $1-\delta$, simultaneously for the covered comparators $\nu\in\Pi$ and grid points,
$$
 v_\nu-\frac{\lambda C_\nu}{2}-\frac{2048D}{\lambda n}
 \ \le\ s_\lambda\ \le\ v_{\bar\pi}.
 \tag{18}
$$
Consequently $J(\nu)-J({\rm out})\le3000 b^{-2}\sqrt{C_\nu D/n}$. The reduction makes a polynomial number of supervised oracle calls in $n,D$ with polynomial evaluation and storage overhead for finite action menus. It does not assume $\bar\pi\in\Pi$.

**Proof of the statistical bounds.** Equation (7) holds uniformly for the policies selected after seeing the first part. Thus $\|w_t-e_t\|^2\le16D/n$. Pointwise, for any real $w,e$,
$$
 2[w]_+ e\ge [w]_+^2+[e]_+^2-(w-e)^2 .
 \tag{19}
$$
For $w\ge0$ this follows from $[e]_+^2\le e^2$, while for $w<0$ one has $(w-e)^2\ge[e]_+^2$. By (14), (2) and coverage,
$$
 v_\nu\le j_{\pi_t}(f_t)+\sqrt{C_\nu}\|r_t\|
 \le j_{\pi_t}(f_t)+\frac{\|r_t\|^2}{2\lambda}+\frac{\lambda C_\nu}{2}.
$$
The second bound in (11) and (12) still apply. In (10) use the current policy. Substituting (19) in (17) now leaves the nonnegative coefficient $1/2-72\eta$ on $\sum_t\|z_t\|^2$. The cost is at most $(8+72\eta+4/\eta)D+4\le2048D$ in the numerator. This proves the lower bound.

For the upper bound replace the first line of (11) by the same upper deviation for **each** fixed $g\in F$ about $\sum_t\mathbb E_t\ell_t(g)$. The fresh action in (5) may depend on $f_t$ through the greedy policy. To obtain (9), draw independent action seeds and couple the actions for all possible $\pi\in\Pi$ using these seeds, applying the same Hoeffding bound for each fixed choice. This costs a factor $|\Pi|$ in the failure probability for (9). For each fixed $g\in F$ and $\pi\in\Pi$ we also have
$$
 \sum_t\mathbb E_t B_t(g,\pi)\le\sum_t B_t(g,\pi)+\eta\sum_t u_t^2+D/\eta .
 \tag{20}
$$
Indeed $|B_t|\le\lambda+z_t(X_t)\le u_t$, so the same lower-tail argument applies. Each of these simultaneous estimates extends by averaging to mixtures, even if chosen using the whole data set. In (20) take independent mixtures over its two arguments.

For a statewise mixture $\pi$ define
$H_t(g,\pi)=\lambda j_\pi(g)+\langle z_t,T_\pi g-g\rangle_\mu$.
Crucially
$$
 \mathbb E_t\ell_t(g)=H_t(g,\pi)+\mathbb E_t B_t(g,\pi).
$$
This identity first concerns fixed arguments and is extended algebraically after forming the corresponding arrays. Combine (4), (9), the upper deviation on the losses, (20) and (16). The three range charges, three logarithmic charges and the errors $3+1$ are exactly covered by (17). Hence
$$
 n\lambda s_\lambda \le\sum_t H_t(g,\bar\pi)
       \qquad(g\in\operatorname{conv} F).
$$
The operator $T_{\bar\pi}$ maps $\operatorname{conv}F$ into itself, since applying it to any mixture expands into a convex combination of $T_\pi g$ for pure policies and critics. Global contraction and closedness of this finite convex hull in sup norm give $q_{\bar\pi}\in\operatorname{conv} F$. Substitution cancels every residual and proves the upper bound in (18). Only this last step uses global closure. The grid calculation is as in §4.

### Implementing the empirical matching step

Here are details showing that (16) need not be a global optimization oracle. Condition on the empirical payoff table, represented implicitly by $2n$ contexts. Normalize $A(g,\pi)=n^{-1}\sum_t B_t(g,\pi)$. This lies in $[-1,1]$ since $\lambda b+\gamma z_t(X_t)\le1$. Consider a fresh online learner (4) of horizon $M=\lceil 2^{20} n^2D\rceil$, with distributions $p'_k$. Do the following for each $k$.

* Draw $m'=\lceil1024 n^2D\rceil$ critics independently from $p'_k$, average them to $\hat g_k$, and put $\sigma_k=G(\hat g_k)$. Then $A(\hat g_k,\sigma_k)\le0$ by (14) and nonnegativity of both weights. This is where clipping the instrument is essential.
* Draw one context from (15) with probability equal to its coefficient divided by $n$. Use a null outcome with the remaining probability. On null, post the zero loss. On a selected context with state $s$ from round $t$, toss a fair coin and either post $2g(s,a)$ for $a\sim\sigma_k(\cdot|s)$ or $-2g(s,a)$ for $a\sim\pi_t(\cdot|s)$, each divided by $n$. Draw all these choices afresh after computing $\sigma_k$.

Call the loss before division $L_k(g)$. Its conditional mean given the current response and past is $-A(g,\sigma_k)$. Applying (4) at scale $1/n$ gives
$$
 \frac1M\sum_k(\mathbb E_{p'_k}L_k-L_k(g))
 \le \frac{4\eta}{n}+\frac{n\log|F|}{\eta M}<\frac1{8n}.
$$
For all $k$ and $\sigma\in\Pi$, conditional Hoeffding applied to the sampled critic average gives
$|A(\hat g_k,\sigma)-\mathbb E_{p'_k}A(g,\sigma)|\le 1/(4n)$
except with probability at most $2M|\Pi|e^{-32D}$. With further failure probability at most $2(|F|+1)e^{-M/(2048n^2)}$, the realized average loss of each fixed $g$ and the average mean loss of the learner are each within $1/(8n)$ of the corresponding conditional averages. Indeed these are martingale differences of magnitude at most four, including for the learner where the expectation over $p'_k$ evaluates the realized loss as in §3. It follows for every $g$ that
$$
 \frac1M\sum_k A(g,\sigma_k)
 \le \frac1M\sum_k \mathbb E_{p'_k} A(g',\sigma_k)+\frac3{8n}
 \le \frac5{8n}.
$$
In the expectation $g'$ denotes a draw from $p'_k$. Thus $\bar\pi=M^{-1}\sum_k\sigma_k$ satisfies (16). Given $\bar\pi$, one need never solve the Bellman equation or evaluate its value to select the run.

For clarity, a bound on the total failure probability in Theorem 3 is
$$
 |\Pi||F|^2e^{-D}+|\Lambda|\left[
 (2+|F|+|F||\Pi|)e^{-D}+2n|\Pi|e^{-16D}
 +2M|\Pi|e^{-32D}+2(|F|+1)e^{-512D}\right]\le\delta ,
$$
by the choice of $D$ and $M$ (in particular $D\ge\log 256$). This is a separate probability statement from Theorem 1. The constants of this elementary implementation are chosen for transparency. Reducing the large polynomial call count would be useful.

## 6. A black-box obstruction for unrestricted policy classes

The policy assumption in §5 has real content. In a supervised oracle model with arbitrary restricted policies the answer to the rate question is **negative**, even at fixed discount, four actions, global exact closure, constant coverage and with arbitrary improper output. We give precise access conventions. No assumption about the complexity of a mathematical optimization problem inside the oracle is involved.

A class consists of functions accessed as opaque prediction rules. Its cardinality is known. An empirical risk query can use **any** sum of single-example losses on that class. A term can inspect the entire vector of predictions at one state and can have arbitrary real costs depending on the query, data and earlier results. The oracle returns an exact minimizing function, which can be evaluated freely. Equivalently one can maximize. In particular signed costs, nonlinear losses, action-dependent rewards and the squared-error labels in §2 are allowed. Independent callers can use online oracles with (4), including access to the prediction distributions and repeated samples. As usual a reduction using an abstract regret guarantee must work for any compliant implementation. A request for the exact uniform-prior Gibbs distribution over a hidden class, in exact arithmetic, can be a stronger counting oracle. We treat actual samples from that particular forecaster separately.

We count all supervised examples supplied to oracles during learning and use of the learned policy. This count, the number of samples and the number of oracle calls may each be any polynomial in $N$. The proof even allows the learner to know a superpolynomial number of nonexceptional class members, do unlimited computation on them and output any action rule. A separate argument below removes the example-length condition for ERM and sampled exponential weights. The losses are supervised. An oracle optimizing products of predictions at two distinct states, or searching jointly over a policy and a critic for a Bellman-consistent pair, would change the question. There is no oracle for sampling the true environment in addition to the offline data. The learner may sample the initial law freely. We will make it explicitly known.

**Theorem 4.** For every sufficiently large $N$, there are finite instances with $|\Pi|=D_0+1$, $|F|=D_0+2$, $D_0=2^{\lceil(\log_2 N)^2\rceil}$, $\gamma=1/2$, $d^{\pi_*}\le 8\mu$, and $T_\pi F\subseteq F$ globally for every $\pi\in\Pi$. In the oracle model above, for every polynomial budget and every learner there are instances on which it incurs a constant loss with constant probability, uniformly for all large $N$. More precisely the worst-case expected return gap is at least $1/16-o(1)$, with maximum possible gap $1/2$. Thus no bound of the form in the question, even times fixed powers of $\log N$, holds at e.g. failure probability $1/32$. All state identifiers use $O(\log^2 N)$ bits. The lower bound is information-theoretic about oracle access, not an assertion about explicit succinctly represented classes.

### The MDP

There are $M=D_0^{12}$ root states $x$, $M$ terminal decision states $y$, and an absorbing zero-reward state $\partial$. Start uniformly at a root. The root pays zero and moves to a terminal decision state as specified below. We implement the low-payoff move using an additional single state $y_0$ paying $1/2$ under every action and then going to $\partial$. Each regular $y$ pays one for action 1, zero for action 0 and then goes to $\partial$. Other actions there can be copies of 0. Four action indices are available at each root. Set all policies at $\partial,y_0$ to a fixed action 0.

At each root independently, assign the four actions roles $+,-,e,h$ by a uniform random permutation. Let $T(y)$ be independent fair bits at regular terminal states. Two laws $P_+,P_-$ on $y$ are supported on $T=1,0$ respectively. They will be very close to uniform on their supports. The transition laws for the roles are
$$
 \begin{array}{c|cccc}
  &+&-&e&h\\ \hline
 P &P_+&P_-&(P_++P_-)/2&\delta_{y_0}\\
 \mu(\text{role}\mid x)&1/4&1/4&1/2&0\\
 \pi_* \text{ continuation reward}&1&0&1/2&1/2
 \end{array}
 \tag{21}
$$
The comparator $\pi_*$ takes $+$ at every root and $T(y)$ at a regular terminal. Use $\mu$ with mass $1/2$ uniform over roots, conditional actions as in (21), mass $1/4$ uniform over regular terminal states with actions 0 and 1 equally likely, and mass $1/4$ on $(\partial,0)$. We require $P_+(y)\le 4/M$. The normalized occupancy of the comparator has masses $1/2,1/4,1/4$ on the three levels. Their pointwise density ratios are at most $4,8,1$. The comparator is optimal with $J(\pi_*)=1/2$.

Add $D_0$ ordinary policies drawn independently with uniform root actions and independent fair terminal bits. We will choose $P_+,P_-$ so **every** ordinary policy has mean terminal reward exactly $1/2$ under both. Thus all their $q_\pi$ are the same function $q_0$. For every policy the values at a terminal state are the immediate reward times $b$. At roots divide the vector of expected continuation rewards by four to obtain $q_\pi$. Use $F$ containing $q_0,q_*=q_{\pi_*}$ and $D_0$ ordinary functions with the same terminal values and independent uniform permutations at each root of the vector
$$
 (1,0,1/2,1/2)/4 .
$$
The root vector of $q_*$ is that same vector ordered by the hidden roles. Every $g\in F$ has the true terminal and absorbing action values. Hence for all $g\in F,\pi\in\Pi$, $T_\pi g=q_\pi$ at **every** state-action pair. This satisfies a particularly strong form of closure.

The two actions of equal continuation value are essential. On observing one root action one cannot tell whether the unobserved equal-value alternative also leads to a regular terminal. At deployment always taking action 1 at a regular terminal is allowed and optimal. Nevertheless choosing $h$ at the root costs $1/4$ in discounted return. It remains to prove that oracle access cannot help a learner avoid $h$ on most fresh roots.

### Choosing the transition laws

Write $d=D_0$. For each regular $y$ form the column $a(y)=(1,\epsilon_1(y),\ldots,\epsilon_d(y))^\top$ with $\epsilon_j=2\pi_j(y)-1$ for the ordinary deterministic terminal actions. For either bit $t$ put
$$
 G_t=\frac{2}{M}\sum_{y:T(y)=t} a(y)a(y)^\top .
$$
Every entry has expectation equal to that of the identity. The independent summands before division by $M$ have range length at most four. By Hoeffding and a union bound, except with probability at most $4(d+1)^2\exp(-M d^{-8}/8)$, both matrices differ entrywise from identity by at most $d^{-4}$. On that event, the maximum column sum norm of the error is at most $(d+1)d^{-4}$. The geometric series for the inverse gives
$\|G_t^{-1}e_0-e_0\|_1\le 4d^{-3}$ for large $d$, where $e_0$ is the first coordinate vector. Use
$$
 P_t(y)=\frac{2}{M}\mathbf1\{T(y)=t\}\,a(y)^\top G_t^{-1}e_0 .
 \tag{22}
$$
These weights lie between $(2/M)(1\pm4d^{-3})$ on their supports. Multiplying by $a$ and summing gives $e_0$, proving both normalization and all the balancing constraints. Use $P_+=P_1,P_-=P_0$. We condition the construction on this good event and distinctness of all class members. Collisions have probability $o(1)$ by a union bound over pairs using the independent root coordinates before conditioning. The discussion below controls the small effect of this conditioning.

### Removing the information carried by the two marginal samples

Consider the following ideal joint experiment, including the hidden tables and the observed offline data. Draw all level, root and regular terminal identifiers uniformly within their levels, as prescribed by $\mu$, drawing also the next regular terminal identifier for each observed root independently uniformly. Use the usual observed action at the terminal and at $\partial$. At roots draw the observed action uniformly among the four indices. This is also its true marginal. We set aside identifier collisions among sampled roots or among sampled regular terminals including successors. In the ideal experiment these cost at most $2N^2/M$.

Independently for different observed roots, given the observed action assign its role with probabilities $(1/4,1/4,1/2,0)$ and distribute the remaining roles uniformly. Set its observed successor's bit to 1 for $+$, 0 for $-$, and an independent fair bit for $e$. Fill all unused table entries by their original laws. Draw all ordinary policies and ordinary functions independently from their original laws. With collisions the ideal experiment can fill the hidden tables arbitrarily.

This ideal experiment is within $o(1)$ total variation of the true joint experiment, **including all the oracle inputs**. To check the claim, restrict to distinct identifiers and good tables. Relative to a uniform role permutation, uniform observed action and an independent fair bit, the posterior resampling just described has density
$$
 4\mu(\text{role}\mid x)
 \begin{cases}
 2\mathbf1\{T(y)=1\},&+,\\
 2\mathbf1\{T(y)=0\},&-,\\
 1,&e
 \end{cases}
$$
at each observed root, with density zero for $h$. This is exactly the ratio for the true experiment relative to independent uniform successor draws if the factor $a(y)^\top G_t^{-1}e_0$ in (22) is replaced by one. The true density on the restricted set differs by at most the product of $N$ factors in $[1-4d^{-3},1+4d^{-3}]$ and the normalizing factor for good tables, all together $1+o(1)$. True identifier collisions have probability $O(N^2/M)$ by the pointwise bound on (22), and true tables are good by definition. Integrating on this restricted set proves the assertion, including negligible mass for its complement under the ideal law. The transition laws are used to generate the observations. They are not supplied to the learner.

Now fix any collision-free observed data in the ideal experiment.

* At an observed root the conditional probability that the observed action has each value $1,0,1/2$ in the unscaled special critic is $1/4,1/4,1/2$. The other values have the uniform residual ordering. Thus the **entire table** of $q_*$ has the ordinary random critic law at roots, independently across roots.
* The action of $\pi_*$ at this root is uniform on four indices. The observed action has chance $1/4$ to be $+$, and symmetry divides the remaining $3/4$ equally over the other three actions. The terminal bit is marginally fair since $+$ and $-$ were equally likely. Across different observed roots and across different regular terminals the corresponding entries are independent within each level.

These marginal facts hold conditionally even on the entire list of ordinary tables. The special policy need not have independent root and terminal tables **jointly**. The dependence between its two levels is what makes it valuable. Treating it as an ordinary independent policy would invalidate an oracle lower bound.

### Why adaptive supervised queries cannot recover the missing dependence

Give the learner all the ordinary tables, even those it never asks for, and $q_0$. There is no direct lookup by a hidden index outside the supplied lists. Fix a polynomial $K=K(N)$ bounding the number of calls, samples and loss examples submitted. A cost $V$ on a policy is an additive function $V_X+V_Y$ of its root and terminal tables, up to a common constant. Critic costs have only the root part. Define costs for maximization, changing signs if necessary. Let $p=d^{-1/8}$. For either component of the cost choose a threshold $c$ for an ordinary random table such that
$$
 \Pr(V_i\ge c)\ge p,\qquad \Pr(V_i>c)\le p.
$$
The table law is finite. For each half of the special policy the second inequality is still true conditional on the fixed data and all ordinary tables, for any cost chosen from that information. This is also true for the special critic. By contrast an ordinary row before it is exposed has probability at least $p^2$ of meeting **both** thresholds by independence of its two parts.

We need many ordinary rows meeting both thresholds even if the learner designs its loss after seeing all ordinary rows. This follows from elementary uniform sampling. The family of intersections of the two threshold conditions using at most $K$ state examples has logarithmic cardinality at most
$$
 O(K\log(2M)+K^2+1).
$$
Indeed choose the ordered states, then on at most $24^K$ possible prediction patterns each half-threshold is a linear inequality in at most $24K+1$ indicator variables, because the whole prediction vector takes at most 24 values at each state. The hyperplane arrangement bound (or the halfspace VC bound and Sauer's lemma) gives the asserted count including ties, which can be settled by a tiny threshold shift on this finite pattern set. This is a count of discrete subsets, with no restriction on the precision of costs. A binomial lower-tail bound and a union bound now show, with failure probability $o(1)$, that **every** such intersection of mass at least $p^2$ contains at least
$$
 R=d p^2/2
$$
ordinary rows in its own class. The negative exponent $-d p^2/8$ dominates the log count for any fixed polynomial $K$.

Run a fictitious transcript with just the ordinary tables (including $q_0$ on the critic side), retaining the advertised sizes. Include learning, an independent test root, the learner's randomization and any queries before the first test action. The fictitious transcript contains no further information about the special tables. For each queried cost the chance that the special row exceeds either of the two thresholds is at most $2p$, conditionally on the data, ordinary tables and fictitious random choices, using the one-level marginal laws. Therefore with probability $1-o(1)$ the special row is weakly beaten by at least $R$ ordinary rows at **each** of polynomially many queried costs, including all prefixes of online losses. This reasoning avoids conditioning on real answers that could already encode information about the hidden rows.

Use exact ERM breaking ties in favor of ordinary rows. Its answers coincide with the simulation. If an actual sample from exponential weights on the whole class is requested, use as cost the cumulative signed log weight (uniform initial prior). At each request the probability assigned to the special row is at most $1/(R+1)$, and the distribution conditional on returning an ordinary row is exactly the simulated one. Coupling independent draws one at a time costs at most $K/(R+1)$ for $K$ requests. This argument also allows any nonnegative nondecreasing function of a supervised score for which the normalization is positive. Use an arbitrary fallback for a zero simulated normalizer. On the good event a positive special weight entails positive ordinary weight. Query counts as well as example counts are polynomial throughout.

### Providing a pathwise regret oracle

For completeness, it is possible to meet (4) even if the online interface also reveals its exact prediction distribution over the hypotheses it uses. Here is one legitimate implementation for all sufficiently large classes in our construction. On an online run of parameter $\eta>0$, use exponential weights of rate $\alpha=3\eta/2$ starting with unit weights on the ordinary members, including the common critic when appropriate. After the first round $\tau$ at which the special member has strictly smaller cumulative loss than every ordinary member, insert it with weight $\exp(-\alpha L_\tau^*)$, where $L_t^*$ denotes its cumulative loss. Continue exponential weights with all members. Before the switch it suffices to return distributions over the ordinary members. This is a full-information oracle with no access to the learner's future queries.

If the switch never occurs the best cumulative loss is ordinary. Otherwise the ratio of the inserted weight to the ordinary total at insertion is at most $\exp(2\alpha u_\tau)$ since one ordinary member was at least as good at $\tau-1$. Summing log normalizers with Hoeffding's bound as in (4), the insertion costs at most $(\log 2)/\alpha+2u_\tau$ in regret. If the whole class size is $m_0$, the regret against the best member is bounded by
$$
 \frac{\log(2m_0)}{\alpha}+\frac{\alpha}{2}\sum_t u_t^2+2u_\tau
 \le \frac{\log m_0}{\eta}+\eta\sum_t u_t^2 ,
$$
where the last term on the left is omitted without a switch. Use $2u_\tau\le\eta u_\tau^2/4+4/\eta$ and $\log m_0\ge12+2\log 2$. This proves (4) for every sequence. The transcript argument prevents any switch with high probability, even with polynomially many restarts or adaptive choices of rates. Thus a regret guarantee alone cannot require an implementation to disclose the special row.

### Testing the output

This coupling applies even to a policy that calls the oracles at the test root before acting. Under the ideal experiment the test root is fresh except with probability at most $N/M$. Its role ordering is uniform and independent of the simulated transcript conditional on the root identifier and data. Hence the chosen action has probability $1/4$ of being $h$, up to $o(1)$ in the actual experiment. No subsequent choice can undo the loss $1/4$ there. This gives expected gap at least $1/16-o(1)$, averaged over instances. The gap of every output is at most $1/2$, so some instance has, for example, probability at least $1/16$ of gap above $1/64$ for large $N$. This contradicts the requested guarantee because $\sqrt{\log(|F||\Pi|)/N}=O((\log N)/\sqrt N)$. The argument concerns value including the policy's internal decision randomization, by conditioning on the training transcript and averaging the test action. This completes Theorem 4.

## 7. Charging only for oracle calls

Here is a second formulation. Do not supply all the ordinary tables at the outset. Give access to ERM with uniform tie-breaking, and allow independent samples from the actual exponential-weights distributions after arbitrary posted histories, in addition to these ERM calls. Return the full winning function each time. Allow arbitrary computation and **arbitrarily long finite supervised objectives**. The number of calls during learning and the test decision is at most a polynomial $K$ in $N$. No extra oracle disclosing the full exponential-weights probability table is assumed. The same lower bound holds. This version applies directly to sampled full-information no-regret oracles, even when an algorithm requires the exponential-weights implementation itself.

To see this, represent each requested sample as maximizing the log weight plus a fresh independent standard Gumbel mark per row. Indeed for independent rate-one exponentials $E_i$, $-\log E_i$ has this law and $\arg\min_i E_i/w_i$ samples proportionally to the positive weights $w_i$. For ordinary ERM use a fresh independent uniform mark on $[0,\xi]$. Choose $\xi>0$ smaller than the smallest nonzero difference between any two scores on possible prediction patterns, or one if there are no differences. This finite set is determined by the query and the common prediction alphabets alone. This is an analysis device for uniform tie-breaking, with no comparison cost to the reduction. Conceptually attach independent uniforms to each row for all $K$ steps initially, independently of all tables, and transform a fresh one per request into the required mark. Costs are then sums of at most three terms, for root, terminal and current mark. Include the known common critic $q_0$ separately. Work conditionally on collision-free ideal data as before.

Simulate the queries with the ordinary rows only. For the analysis reveal after each call the full augmented ordinary winning row, even if a previously revealed row or the common critic beats all the unrevealed rows. More precisely also reveal the best among the previously unrevealed ordinary random rows, plus its index. This extra information need never be given to the learner. There remain at least $d-K$ unrevealed independent rows per class, with their original product law **conditioned on a common surviving set**. This assertion follows inductively. After fixing the past, the new query is fixed. Given the new maximum and its row index, the constraints on the remaining rows are just the separate conditions that each rank below this augmented row. Fresh marks make scores nonatomic and their unused seeds remain independent of the restrictions so far. This order-statistic argument holds also for a continuous score by integrating the product law over the winning row. It uses the winner among unseen rows for the conditioning, even when the actual simulated answer came from a known row.

Put $\varepsilon=d^{-1/2}$. At any step the conditional probability that the top unseen row removes a fraction greater than $\varepsilon$ of the surviving law is at most $(1-\varepsilon)^{d-K}$, since this requires missing its upper $\varepsilon$ tail. Hence with failure probability at most $K\exp(-(d-K)\varepsilon)$ the surviving set has original probability at least $1-K\varepsilon$ at all steps. For each query now choose the component thresholds at tail mass $p=d^{-1/8}$ as above, under the original product law. Use a constant component where one is absent. For the continuous mark standard quantiles suffice. Their simultaneous upper weak tails have mass at least $p^3$ before conditioning. The surviving law assigns them mass at least $p^3-K\varepsilon\ge p^3/2$ for large $N$. With additional failure probability at most $K\exp(-(d-K)p^3/2)$ every step therefore has an ordinary row meeting all the current thresholds. These conditional bounds can be summed by stopping at the first exceptional step.

The fictitious transcript is independent of the special function tables and their query marks conditional on the observed data. The special row exceeds some component threshold in at most $3Kp$ probability. Thus except on negligible probability, it never **strictly** beats the best ordinary score. After adding the marks equality has probability zero for either type of request. The simulated and actual answers can therefore be coupled through the test decision. The fresh-root argument of §6 finishes the proof.

### Source conventions and a deterministic start

The construction in (21) uses a known random start and independent samples under a general unknown data law. [Xie et al., pp. 2–3](https://arxiv.org/pdf/2106.06926v6#page=3) use a deterministic start with a general law. [Cheng et al., pp. 2–3](https://arxiv.org/pdf/2202.02446v2#page=3) use a deterministic start and a behavior policy's discounted occupancy. The original uniform regular-terminal marginal in §6 need not agree exactly with that occupancy. Here are modifications meeting both conventions.

First, let the behavior play the root probabilities in (21), uniform binary actions at regular terminals and action zero at the sink. Replace the conditional uniform regular-terminal state marginal by $(P_++P_-)/2$. This is precisely the next-state law under the stated behavior. It lies within a multiplicative $1\pm4d^{-3}$ of uniform at every regular terminal by (22), so the $N$-observation likelihood changes by $1+o(1)$ on good tables. The comparator's ratio there is at most four, since its action conditional ratio is two and its state ratio is at most two.

Second, prepend one deterministic zero-reward start state $s_0$ sending every action to the uniform root distribution. All class policies and the behavior choose zero there. The new occupancy places mass $1/2$ at the added state-action pair and halves the old masses. Such sample rows have an independent uniform root as successor. They can be generated from the original data experiment by replacing each row independently with probability $1/2$. This change does not give any special table entry to the learner. At test time the next root is again independent and uniform whatever the initial action. The return gap is halved.

To check closure, extend each critic independently by **every** action-constant value at $s_0$ from the grid
$$
 \left\{j/(16M): j=0,\ldots,2M\right\}.
$$
At $s_0$ the new backup is one half the uniform average of the chosen root entries, each a multiple of $1/8$ between zero and $1/4$. It belongs to the grid. On the old states the backup stays unchanged. Thus the enlarged class is globally closed and contains the new normalized $Q$ functions. Its log size is still $O(\log^2 N)$.

Any supervised cost on this product splits into a cost on the old critic and a cost on the grid coordinate. Uniform tie-breaking and uniform-prior Gibbs sampling factor exactly, proving the same reduction for §7. For §6 expose all ordinary extensions and treat all extensions of the special critic as one group. Before the first strict cumulative win by the special base row use exponential weights on the ordinary product, then insert all special extensions with their cumulative weights. The total weight ratio cancels the common grid partition sum, and a strict win of the special group requires a strict win on the old coordinate. The insertion bound applies unchanged since the difference of losses between any two base rows at a shared grid value is at most $2u_\tau$. The same threshold argument works for sampling monotone weights, comparing each extension to its ordinary competitors at the same grid value. Consequently under both access models the deterministic-start behavior-occupancy version has expected gap at least $1/32-o(1)$ and maximum gap $1/4$. This also yields a constant-probability separation.

## 8. Interpreting the separation

**Policy regret can be a stronger assumption.** Here is a minimal check on the logical distinction. From an initial state, action $a\in\{0,1\}$ sends the process to a permanent state $s_a$. The two possible actor iterates are policies constantly choosing 0 and 1. Every round use the same gain, zero initially and $\mathbf1\{a=i\}$ at $s_i$. Against comparator $i$ the mean regret in (13) is $\gamma$ times the frequency of playing the other policy. The two regrets sum to $\gamma$, even allowing mixtures with common weights. Thus for $\gamma>0$ no such proper actor can guarantee the indicated vanishing regret on every gain sequence. This observation alone would say nothing about unrestricted learners. The two-decision construction treats such learners explicitly.

The in-class condition is essential in Theorem 3. With one self-loop, discount $1/2$, rewards $(0,1)$, a singleton policy taking action zero, and the singleton critic $(0,1/2)$, global closure holds. Uniform action sampling covers even the policy taking action one. That policy would beat every possible output in §5, since (14) only compares to the supplied set.

The source distinguishes its specialized policy optimization oracle and learner-dependent policy complexity from a generic supervised reduction. See [Cheng et al., Definition 4 and discussion on pp. 5–6](https://arxiv.org/pdf/2202.02446v2#page=5) including the informal rate in Theorem 5, and [Xie et al., Theorem 3.1 and Theorem 4.1](https://arxiv.org/pdf/2106.06926v6#page=5) on pp. 5 and 9. The catalogue asks the broader supervised-oracle question. We have specified the access models because the answer can change if one changes what an oracle can inspect. Theorem 4 allows arbitrary losses on an action vector at one state. It would fail as a proof against a learner able to optimize cross-state losses inspecting both $\pi(x)$ and $\pi(y)$ together. For example, on an observed root transition under the ideal law the event $\pi_*(x)=a$ implies $\pi_*(y)=1$, an association absent from the ordinary rows. Value functions evaluated at related states by a **fixed** policy are still permitted as labels in individual supervised examples.

**Related results.** [Liu et al., MAC Theorem 4.4 and Table 1](https://arxiv.org/pdf/2305.18258v3#page=18) already use the squared Bellman error in a penalized objective to offset a first-order residual under partial coverage. The model-free result in that revision gives a square-root rate for a global maximin optimizer on trajectories. Here the positive results concern constructing and using a certificate through supervised examples on independent transitions. [Nguyen-Tang and Arora](https://arxiv.org/pdf/2401.03301) analyze regularized optimization as well as version spaces and posterior sampling in episodic offline learning. [Golowich and Moitra, Appendix A](https://arxiv.org/pdf/2406.11686#page=38) discuss this improvement in the context of policies generated by the critic, and prove a computational guarantee for linear features under low inherent Bellman error. [Li, Zhang and Jiang](https://arxiv.org/pdf/2602.23811#page=14) identify contextual coupling for standalone policies and the strength of the comparator-state oracle. Their [Proposition 2](https://arxiv.org/pdf/2602.23811v6#page=5) gives a constant average regret obstruction for a specified local update class in contextual bandits. The abstract critic conditions they discuss differ from (3), which charges squared errors through a separate score. [Rohatgi and Foster](https://proceedings.mlr.press/v291/rohatgi25b.html) study reductions among learning oracles for reinforcement learning. Our claims concern the statistical certificate from ordinary supervised examples, the matching of incoming payoffs in the greedy case, and the obstruction from hiding a joint dependence across two states under single-policy coverage. No computational hardness hypothesis is used.

We impose finite classes, exact access to the stated supervised interfaces, and the coverage conditions specified for each upper bound. The algorithms are polynomial reductions, with no claim about a practical call count. The lower bound assumes no extra side information about a class such as explicit source code, a free enumeration, a uniform sampler conditioned on a joint constraint, or a table of exact partition functions. It does not exclude more structure making a particular application tractable. Establishing that a given implementation or class supplies the appropriate interface is a separate task.
