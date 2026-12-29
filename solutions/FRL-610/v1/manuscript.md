# What a regret curve loses when it separates decisions from estimation

Two learners can face the same statistical experiments, the same list of reward vectors and exactly the same constrained Decision-Estimation Coefficient at **every** radius. Even knowing their common online estimation costs at **every** horizon can leave open which learner incurs order $\sqrt T$ regret and which incurs order $T$. Both learners see their binary rewards. The discrepancy persists with uniformly bounded likelihood ratios and with a regular coefficient.

We give a sharp bound on the possible discrepancy and then a different way to calculate regret from one-step experiments. It uses $k$ collections of inequalities on model weights. The error factor tends to one at a rate controlled by $k$, independently of the horizon. We determine the optimal factor for the underlying approximation by a finite-state random horizon. These are statistical characterizations. The resulting search can be very large.

## 1. Which question is being answered?

Fix a model $i$ and repeatedly choose an action $z$ from a finite set. The observation is drawn afresh from $P_{iz}$ given the action and past. A bounded observed reward in $[0,1]$ has mean $f_i(z)$. For a bandit an action can be a pull, for an episodic problem it can be an entire policy. Write
$$
 c_{iz}=\max_y f_i(y)-f_i(z),\qquad
 R_t=\inf_\pi\sup_i\mathbb E_i^\pi\sum_{s=1}^t c_{iA_s}.
 \tag{1}
$$
Policies are randomized and nonanticipating. The true model stays fixed. Our positive results also allow prescribed costs $0\le c_{iz}\le1$ unobserved by the learner, except where explicitly using observed rewards. All information quantities use the whole observation. Put $H^2(P,Q)=\int(\sqrt{dP}-\sqrt{dQ})^2$. For a convex mixture $q$ of the models, mix observation laws first, then form the regret vector $c_q$ from the resulting means. Let
$$
 D(\epsilon)=\sup_{q\in\operatorname{co}(\mathcal M)}
 \inf_{p\in\Delta(A)}\  \sup_{i\in\mathcal M\cup\{q\}\,:\,\sum_zp_z H^2(P_{iz},P_{qz})\le\epsilon^2}
 \sum_zp_z c_{iz}.
 \tag{2}
$$
We give results also for $D^-$, which deletes the extra contender $q$ and uses zero for an empty constrained maximum.

This is the **global** question. It uses (7) and (9) of [Foster, Golowich and Han, v1](https://arxiv.org/pdf/2301.08215v1#page=5), including the augmentation in their global version. For online estimation one predicts a model before the next observation, with predictable action distribution $p_s$ and accumulated loss
$$
 \sum_{s=1}^t\sum_z p_{sz}H^2(P_{iz},\widehat P_{sz}).
 \tag{3}
$$
Consider the least uniform high-probability bound against adaptive choices of distributions, as in their Assumptions 3.1 and 3.2. We also study the minimax expectation. We state explicitly when predictions must lie in a convex hull. The same comparison of estimation problems works with losses evaluated at sampled actions.

The source compares a lower radius near $1/\sqrt T$ to an upper one near $\sqrt{\mathrm{Est}_H(T)/T}$. The schematic comparison suppresses important details. [Theorem 2.2](https://arxiv.org/pdf/2301.08215v1#page=8) has a size condition, logarithms, a probability-ratio parameter and a subtractive term. [Theorem 3.2 and Remark 3.1](https://arxiv.org/pdf/2301.08215v1#page=21) discuss regularity, an oracle and a relaxation. The regret upper bound includes an additive estimation term. Their Theorem 2.1 concerns PAC. We calculate regret directly. We do not use either schematic bound as an unconditional inequality. A finite positive-gap class can have zero coefficient at all sufficiently small radii.

There is already a substantially different resolution using richer information. [Peng, Theorem 2.1](https://hexagonmath.org/pdf/2612.02871v1#page=3) characterizes (1) through one-step prices of finite arrays, via experiments followed by a terminal decision. For finite model and action sets the stopping value $\Phi(T)$ satisfies
$$
 [1-(1-1/T)^T]\Phi(T)\le R_T\le\Phi(T).
$$
That paper also gives a finite cutoff, sharpness with observed rewards and an extension to dominated classes. We credit that characterization, including its use of lower envelopes of linear functions. Our questions are how much even the full curves in (2)–(3) can miss, how well a homogeneous chain with $k$ transient states can replace a deterministic horizon, and what accuracy this gives for a different one-step calculation. The latter approximates $R_T$ **from below**.

### Results at a glance

1. Sections 2–5 give common experiments with different rules for reading off the reward. Even with the reward table fixed up to a row permutation, logarithmic one-step likelihood-ratio bound $B\ge6$, and one-step minimax regret $r\in(0,1/64]$, the largest possible ratio of regrets at $T$ has order
$$
 T\min\left\{1,\frac{B}{1+\log(1+Tr^2)}\right\}.
 \tag{4}
$$
The numerator and denominator here are the larger and smaller regrets. The same order holds within finite examples with the same $D$ across tasks, the same $D^-$ across tasks and the same experiments up to a known lossless recoding. If one drops the row constraint, the full order $T$ is possible with $B$ constant. We also give pairs with a regular, linear-scale coefficient.
2. Sections 6–7 give the sharp two-sided transfer for any independent random horizon with mean $T$. For $1\le k\le T$, the best universal lower factor for absorption in a homogeneous chain with at most $k$ transient states is
$$
 q_{T,k}=1-(1-k/T)\Pr\{\operatorname{Bin}(T,k/T)=k\}.
 \tag{5}
$$
A sum of $k$ equal-mean geometrically distributed waiting times achieves it. We give a discrete convex-order argument that includes cycles and a randomized start.
3. Section 8 recovers the resulting value $W_k$ exactly by one-step inequalities, so $q_{T,k}R_T\le W_k\le R_T$. This part takes finite model and action sets and allows standard Borel observations. A finite grid gives an additional prescribed relative error without dividing by an individual action cost. The clock optimum in (5) concerns random horizons. It gives no lower bound against arbitrary methods for approximating (1).

Throughout, $\asymp$ uses universal constants unless indicated. Logs are natural unless given a base.

## 2. The same observations with different best actions

Fix an integer $T\ge1$ and a number $0<a\le1/64$. We use $t$ for the running horizon to keep it distinct from the construction parameter $T$. Take either $\mathcal J=\{T\}$, or all powers of two through $T$ together with $T$. For $j\in\mathcal J$ define
$$
 h_j=\max\{1,\lceil\log_2(256ja^2)\rceil\},\quad
 K_j=2^{h_j},\quad m_j=32j+h_j,\quad h=h_T,\quad K=K_T .
$$
Choose an integer $1\le n\le h$. Ordinary actions are all $h$-bit strings. Add a safe action and two comparison actions denoted $+$ and $-$. All the tasks use these same $K+3$ actions.

The model set has two parts.

* In the **main** part a model specifies a string $u$ of $h$ bits and a word $X_j$ of $m_j$ bits for each $j$. Every combination is allowed. The first $h_j$ bits of $X_j$ form a selector $s_j$. The remaining $32j$ bits are independent coordinates of the parameter. All binary vector operations use addition modulo two. Define the following possible target actions
$$
 y_0=u,\qquad y_j=u\oplus(s_j,0,\ldots,0),\qquad
 y_*=(u_1,0,\ldots,0).
$$
Here the padding gives length $h$ and $*$ is a separate index.
* In the **comparison** part a model is given by a real number $v$ in a symmetric set $V\subseteq[-a,a]$ containing both endpoints. Our finite choices are $V=\{\pm a2^{-l}:0\le l\le J\}$ with integer $0\le J\le T$. Put $b=a2^{-J}$. We also use the entire interval, with the option to omit zero. For purposes of generating measurements only, set $u$ and all $X_j$ equal to zero in this part.

**A noisy measurement** of a binary word $x$ returns a uniform binary row of matching length and its dot product with $x$ modulo two, flipped independently with probability $1/4$. Each round gives the following joint signal, with all fresh draws independent conditional on the model and the chosen action $z$.

1. A noisy bit for membership in the main part and a noisy bit for $u_1$, each flipped with probability $1/4$.
2. $n$ noisy measurements of $u$, and one noisy measurement of each $X_j$.
3. A fair bit $F$ and a comparison bit $Z$. The latter is fair in the main part and has mean $1/2+v$ in the comparison part.
4. For each $l\in\{0,*\}\cup\mathcal J$, a bit $C_l$. Its mean is $1/2+a$ if this is a main model and $z=y_l$. In every other case its mean is $1/2-a$.

Task $l$ pays $C_l$ on ordinary actions, $F$ on the safe action, $Z$ on $+$ and $1-Z$ on $-$. The signal is always supplied in full. Appending the realized reward is a deterministic injective recoding of the signal at each action. Dropping it recovers the common experiment. Each model has a unique best action except the optional $v=0$. With $v=0$ the safe and comparison actions tie.

Several facts hold before any estimation or regret calculation.

* The main reward vector for task $l$ depends only on $y_l$. The map $(u,(X_j)_j)\mapsto(u\oplus(s_l,0,\ldots,0),(X_j)_j)$ for $l\in\mathcal J$ permutes main models. Thus tasks $0$ and every $j\in\mathcal J$ have the same reward rows with the same multiplicities. The task $*$ is a separate comparison where that condition is relaxed. All three types have $R_1=a$, since the safe action attains $a$ and an equal mixture of the two endpoint comparison models forces at least $a$.
* In the finite case $\log|\mathcal M|\asymp T$, since $m_T\ge32T$, $h_j=O(j)$ and $\sum_{j\in\mathcal J}j\le3T$. Every task has a common finite observation support across its models at a fixed action. A likelihood ratio between two models is at most
$$
 3^{2+n+|\mathcal J|}\left(\frac{1+2a}{1-2a}\right)^{3+|\mathcal J|}.
 \tag{6}
$$
The measurement rows themselves have the same laws. For $\mathcal J=\{T\}$ this bound is at most $3^{n+4}$.
* The entire estimation problems agree, including the value of (3) for every $t$, every confidence level and corresponding restricted model sets. Transport the predictor, adversary and history through the recoding. Convex mixtures transport exactly. If arbitrary predictions are permitted, first erase any inconsistent reward coordinate and put it back by the known rule. Data processing for $H$ can only improve the loss. Both directions work. This equality includes any choice of a proper predictor among the models. It does not require that an optimal decision in one problem correspond to an optimal decision in the other.
* There is no such claim about the full labelled association of means and experiments. Which coordinate of the signal determines the reward is crucial. Knowing that association recovers the original problem.

## 3. Computing the whole coefficient

Use the angular coordinate $\theta(x)=\tfrac12\arcsin(2x)$ for a Bernoulli mean $1/2+x$. Its square-root probability vector runs on the unit quarter circle. Two such laws have squared Hellinger distance $2-2\cos(\theta(x)-\theta(y))$. Write
$$
 g(x)=2-\sqrt{1+2x}-\sqrt{1-2x}
     =2-2\cos\theta(x).
$$
For $0\le x\le a$, $x^2\le g(x)\le 2x^2$. The lower bound uses $\mathrm{TV}\le H$. For the upper bound use $\theta'(x)=1/\sqrt{1-4x^2}\le\sqrt 2$ and $2-2\cos t\le t^2$.

For $|w|\le a$ put
$$
 S_w=\{v\in V:2-2\cos(\theta(v)-\theta(w))\le\epsilon^2\}.
$$
Given a set $S$, let $x=\sup(\{0\}\cup S)$ and $y=\sup(\{0\}\cup(-S))$ and write $L(S)=2xy/(x+y)$ with value zero at $x+y=0$. This is exactly the minimax regret among the two comparison actions at drifts in $S$. A probability $\lambda$ on $+$ gives worst loss $\max(2x(1-\lambda),2y\lambda)$. The safe action is their equal mixture in expectation.

**Theorem 1.** At every radius and for every task,
$$
 D(\epsilon)=\sup_{|w|\le a} L(S_w\cup\{w\}),\qquad
 D^-(\epsilon)=\sup_{|w|\le a} L(S_w).
 \tag{7}
$$

**Proof.** Mix the two endpoint comparison models to mean $1/2+w$ on $Z$. All other signal coordinates have the same laws throughout the comparison part and are independent of $Z$. Thus eligibility of a comparison model is exactly membership in $S_w$ for every action mixture. The reference is itself of comparison form. Ordinary actions are dominated by the safe action against these contenders. This proves both lower bounds. If $\epsilon^2\ge g(a)$ take $w=0$ to attain $a$, which bounds both coefficients from above by safety.

Now suppose $\epsilon^2<g(a)$. Fix any reference mixture, using one representation as a mixture throughout. Call a model possible if it is eligible for **some** action distribution. Every action-independent marginal must then lie within Hellinger distance $\epsilon$ of that marginal for the reference. In particular the reference mass outside the possible model's part is at most $2\epsilon$, by the noisy membership bit.

If a main model is possible, consider any word measured in step 2. Under that model the displayed row and answer agree with its word with probability $3/4$. For any distinct word the agreement probability is $1/2$, since a uniform binary row separates two distinct words with probability $1/2$. The reference mass disagreeing on that word is therefore at most $4\epsilon$. For any specified task $l$, membership and at most two words determine its target. Hence more than $1-10\sqrt2 a>2/3$ of the reference is on main models with that same target. This conclusion applies to all possible main models, so the target is common. No comparison model can be possible. The target is best even for the reference. If the mass with that target in the main part is $p>2/3$, the target mean is $1/2+(2p-1)a$, every other ordinary mean is at most $1/2+(1-2p)a$, and no comparison or safe mean exceeds $1/2+(1-p)a$. Playing the target gives zero.

If a comparison model is possible, main mass is at most $2\epsilon<1/2$. Every ordinary reference mean is strictly below $1/2$. The reference's comparison means are $1/2\pm w$ for its marginal drift $w$ on $Z$. Every possible comparison model belongs to $S_w$ by that same marginal. Playing the optimal binary mixture for the indicated set in (7) works, even when that play changes which contenders are eligible. If no model is possible simply optimize the reference. This proves the upper bounds. $\square$

### Endpoint, grid and regular examples

Let $\Delta(\epsilon)$ be the largest $x\in[0,a]$ with $g(x)\le\epsilon^2$. In the full interval example, with or without zero,
$$
 D=D^-=\Delta(\epsilon)\asymp\min\{\epsilon,a\}.
 \tag{8}
$$
Indeed $w=0$ gives the lower bound. Below the cap let $\alpha=\theta(\Delta)$. All angular coordinates in $S_w\cup\{w\}$ lie in an interval of length $2\alpha$. If both signs occur then $\theta(x)+\theta(y)\le2\alpha$. The inverse map $\sin(2t)/2$ is concave increasing on the positive range in question, so
$$
 \frac{2xy}{x+y}\le\frac{x+y}{2}\le\Delta .
$$
For the empty or one-sided case the leftmost value is zero. The cap is automatic. In particular (8) lies between $\min(\epsilon/\sqrt2,a)$ and $\min(\epsilon,a)$ and satisfies Assumption 3.3 of the source with constant $2$.

For the finite grid, the same upper bound applies. When $\Delta\ge b$ the lower bound at $w=0$ is the largest grid magnitude at most $\Delta$, at least $\Delta/2$. If $\Delta<b$, a feasible magnitude cannot have sign opposite to $w$ or be feasible at $w=0$. Both values in (7) vanish. In particular for $J=0$ both curves are exactly $a\,\mathbf1_{\{\epsilon^2\ge g(a)\}}$. The finite grids do not obey the global growth assumption through their first jump. Formula (7) retains the possible effect of the augmented reference between grid levels.

In fact for these symmetric comparison sets the price of augmentation is at most a factor of two, and this constant is sharp. In (7) below the cap, consider a center $w\ge0$ for which adding $w$ increases the objective. There must be an opposite feasible magnitude with positive supremum $y$. Every such magnitude is feasible together with its reflection at center zero, so $D^-\ge y$, while the augmented value at $w$ is at most $2y$. Reflect for $w<0$. The cap itself gives equality of the conventions. For sharpness take the sparse set $V=\{\pm b,\pm a\}$ and $\epsilon^2=g(a/3)$ with $b\downarrow0$. Since $\theta(a)>2\theta(a/3)$, no possible set of true comparison contenders contains magnitude $a$ and an opposite sign. Thus $D^-=b$ for small $b$. Yet $w=a/4$ can still include $-b$ for small $b$, giving $D\ge 2b/(1+4b/a)$. This sharpness statement concerns (7), without a claim of a universal comparison for all decision problems.

## 4. Exact orders for learning and prediction

Set
$$
 L_0=1+h/n,\qquad L_*=1,\qquad L_j=j+1+h/n,\qquad
 G(t)=\min\{ta,\sqrt t,1/b\}.
$$
For the interval take $b=0$ with $1/b=\infty$. Denote regret in task $l$ by $R_t^{(l)}$.

**Theorem 2.** Use one of the specified dyadic grids or intervals. For the singleton choice $\mathcal J=\{T\}$ and any $n$, or for the full list with $n=h$,
$$
 R_t^{(l)}\asymp\max\{a\min(t,L_l),G(t)\}\qquad(t\ge1).
 \tag{9}
$$
For every construction above, estimation in (3) costs order $\min(t,T)$ for the finite grids, both in expectation and for any fixed failure probability in $(0,1/2]$. For the interval it costs order $T$ at horizon $T$. These estimation statements use unrestricted or convex-hull prediction, and for fixed confidence the upper constants can depend on that confidence. The lower bounds concern the full class.

### Estimation

Take a uniform prior on $X_T$, fixing main membership and all other coordinates. Each observation supplies at most two bits of conditional mutual information about $X_T$, one answer to a random linear question and the score $C_T$. The rows are independent of the unknown, the rest of the signal conditional on history and action uses no $X_T$, and the paid reward is redundant. This applies also with arbitrary independent randomness in the procedure. At the start of round $s\le T$, the probability of correctly guessing $X_T$ is at most
$$
 \frac{2(s-1)+1}{m_T}\le\frac1{16}
$$
by Fano's inequality in bits. Two different words have total variation at least $1/4$ on the passive measurement alone, by the agreement event in Section 3. Thus the square root of the one-round loss in (3), which is Hellinger distance on the joint action and observation law with the same action probabilities, separates distinct words by at least $1/4$. If the one-round loss is below $1/64$, nearest-word decoding succeeds by the triangle inequality. The same argument works on a sampled action drawn before seeing its observation. In the first $m=\min(t,T)$ rounds the expected number of such small losses is at most $m/16$. Thus with joint probability at least $7/8$ there is cumulative loss at least $m/128$. Some model attains at least this probability. This also proves the expectation lower bound.

Conversely, $2t$ always suffices. For a finite family start at a uniform prior and predict by the posterior mixture. Chain rule for relative entropy gives expected cumulative loss at most $\log|\mathcal M|$, since $H^2\le\mathrm{KL}$ and the mixture likelihood is at least the true likelihood divided by $|\mathcal M|$. For clarity, if $U_s$ is the mixture to true likelihood ratio through round $s$ and $e_s$ is (3)'s summand, then
$$
 \mathbb E[\sqrt{U_s/U_{s-1}}\mid\text{past}]=1-e_s/2
$$
with the distribution of the action fixed before sampling. Thus $\sqrt{U_s}\exp(\sum_{i\le s}e_i/2)$ is a nonnegative supermartingale, starting from one. For sampled-action losses use the conditional identity given that action. With failure probability at most $\eta$, cumulative loss is at most $\log|\mathcal M|+2\log(1/\eta)$. These arguments apply within any specified nonempty finite subclass containing the truth. The two coarse bounds already give the interval conclusion at $T$.

### Achieving (9)

Predict the part by a majority of its noisy bits. Errors after $s$ samples have probability at most $e^{-s/8}$ by Hoeffding's inequality. Misclassification costs at most $2a$ per round. In the comparison part choose the more favorable sign by the empirical mean of $Z$. At drift of magnitude $\delta>0$ the error after $s$ samples is at most $e^{-2s\delta^2}$. Its cumulative expected cost is at most $C\min(t\delta,1/\delta)\le C G(t)$. At zero drift either sign is optimal.

For main models, predict the target and play it. Estimate $u_1$ by majority for task $*$. To estimate a word of length $m$ from $q$ noisy measurements choose a word with most agreements. The correct word has agreement probability $3/4$, each rival has probability $1/2$, and the trials for each word are independent. Thresholding at $5/8$ and taking a union bound gives error probability at most $\min(1,2^{m+1}e^{-q/32})$. Summing at $q=0,N,2N,\ldots$ gives $O(1+m/N)$, by splitting the sum where the exponential bound first reaches one. For task $0$ estimate $u$ with $N=n$. For task $j$ also estimate $X_j$ with $N=1$, using $h_j=O(j)$. The union bound for these errors proves the upper bound, together with the per-round bound $2a$. This decoder is allowed to use exhaustive search.

### Comparison lower bound and the offset

With an equal prior on the two drifts $\pm\delta$, no action influences the information. Only $Z$ differs in law. Even for an adaptive policy the relative entropy between histories of length $s$ is at most $16s\delta^2$, using
$$
 2\delta\log\frac{1+2\delta}{1-2\delta}\le16\delta^2.
$$
For $s\le1/(32\delta^2)$ total variation is at most $1/2$ by Pinsker's inequality. A sign decision then errs with prior probability at least $1/4$. A random fair sign can stand for a safe or ordinary play with no greater expected cost. These rounds force order $\min(t\delta,1/\delta)$ regret. Choose $a$ if $t\le1/a^2$, $b$ if $b>0$ and $t\ge1/b^2$, and otherwise a magnitude within a factor of two of $1/\sqrt t$. This gives the lower bound $cG(t)$. For a general symmetric set $V$ containing the endpoints, the same two proofs replace $G(t)$ throughout (9) by $\sup_{0<\delta\in V}\min(t\delta,1/\delta)$. Sparse sets can miss the square-root term.

For task $0$ or $j$ fix all the words at zero and take $u$ uniform. The target is then $u$. In the singleton construction at most $n+4$ bits about it are received in one round, from the answers measuring $u$, the bit for $u_1$ and the three scores. If $h\ge4$, Fano gives success probability at most $1/2$ whenever the number $s$ of previous observations is at most $h/(4(n+4))$. A nontarget costs at least $a$. For small $h$ or large $n$, the first-round bound $R_1=a$ suffices. Together these give $ca\min(t,1+h/n)$. With the full list and $n=h$ that term already follows from $R_1$.

### The hard target despite the passive data

Fix $u$ and all words except $X_j$. Give these fixed values to the learner if desired. Choose $X_j$ uniformly. Focus on the first $m=\min(t,j)$ rounds. Condition on the $m$ random measurement rows of this word. Their restrictions to the $32j$ nuisance coordinates have full row rank except with probability at most
$$
 (2^m-1)2^{-32j}\le 2^{-31j}.
$$
Indeed, any specified nonzero combination is a uniform binary row on those coordinates. The schedule has the same law in both experiments below and is independent of the parameter.

For a good schedule the $m$ answers before flips form a uniform bit string, independent of $s_j$, since the linear map on the nuisance word is onto. This remains true after flips. Average out the nuisance word, leaving the selector in the joint law. Replace the mean of $C_j$ by $1/2-a$ even on a hit, changing the paid reward consistently when it is this bit. In this auxiliary experiment the entire adaptive action sequence is independent of the uniform selector. The expected number of hits is at most $m/K_j$.

The relative entropy of the auxiliary joint law **to** the true joint law, conditional on this schedule, is at most
$$
 16a^2 m/K_j\le1/16.
$$
In fact only the hit rounds contribute, by chain rule conditional on the selector. No information about it enters from any other score. Both laws have the same distribution of the answers given the selector and independent fresh score draws given the actions. Thus this argument remains valid if the schedule is announced in advance. By Pinsker, the expected fraction of hits under the true law is at most $1/K_j+\sqrt{1/32}<3/4$, using that the fraction lies in $[0,1]$. Each miss costs at least $a$. Removing the conditioning gives $ca\min(t,j)$. Combining the three lower bounds proves (9). $\square$

### What happens at the two radii?

For example fix $a=1/64$, let $T$ grow, use $\mathcal J=\{T\}$ and $n=1$, and take the interval or a finite grid ending at $b\asymp1/\sqrt T$ with $b\le1/(4\sqrt T)$. Then
$$
 \begin{aligned}
 T D(T^{-1/2})&\asymp \sqrt T \asymp R_T^{(0)},\\
 T D\big(\sqrt{\mathrm{Est}_H(T)/T}\big)&\asymp T\asymp R_T^{(T)} .
 \end{aligned}
 \tag{10}
$$
Here $\mathrm{Est}_H$ denotes the minimax expectation, or the optimal bound for any fixed small failure probability. The two radii in (10) are representative numerical choices, with no suppressed change of constants at a grid discontinuity. The whole multiplier $\sqrt{\log|\mathcal M|}$ between the displayed radii can be reflected in regret for this finite linear-scale example. The likelihood-ratio bound is absolute. For the regular interval class (8) there is no lower grid endpoint. For the full list with $n=h$, (9) fills in all intermediate orders between $\sqrt T$ and $T$ to within constant factors at this horizon, while (6) stays polynomial in $T$.

For $J=0$ the coefficient instead has a single jump. With $n=h$ and fixed $a$, task $0$ has bounded regret at all horizons for each such design, with a common bound independent of $T$. Task $T$ still has regret of order $T$ at the design horizon. Thus no choice of radius based on these common curves, and indeed no function of them even with the common *separate* experiment and reward lists, can approximate both regrets to within a universal multiplicative factor. If the two regrets are $r_1\le r_2$ with $r_1>0$, a common two-sided estimate must lose a factor at least $\sqrt{r_2/r_1}$ on one of the two. This leaves open richer coefficients that retain which rewards go with which laws.

### When the model count grows slowly

The discrepancy in (10) can also occur when $\log|\mathcal M|$ is much smaller than $T$. Here is a variant with a single regular curve independent of the design parameters.

**Corollary 2.1.** For integers $\log(1+T)\le d\le T$, there are two tasks with identical experiments and reward rows in the senses of Section 2, uniformly bounded likelihood ratios, common estimation costs of order $d$ at $T$, and
$$
 R_T^{(0)}\asymp \sqrt T,\qquad R_T^{(d)}\asymp\sqrt{Td}.
 \tag{10a}
$$
In the interval version both global curves are the function (8) with fixed cap $1/64$. In the finite version $\log|\mathcal M|\asymp d$ and each of $D$ and $D^-$ agrees across tasks at every radius. Both are comparable to (8) with that fixed cap between the two representative radii. The two conventions may differ from one another. Taking $d$ of logarithmic order gives polynomially many models. The tasks can depend on $T$.

**Design.** Set $A_0=1/64$, $\rho=d/T$ and $a=A_0\sqrt\rho$. Use a single block indexed by $d$, with
$$
 n=1,\quad h=h_d=\max(1,\lceil\log_2(256d A_0^2)\rceil),\quad m_d=32d+h.
$$
In steps 1–2 always give the noisy membership bit. Give the rest of these steps only on an independent displayed activation of probability $\rho$. Keep steps 3–4 every round, with score gap $a$. Use comparison drifts in $[-A_0,A_0]$, optionally omitting zero. Alternatively take a dyadic grid down from $A_0$ to the first level at most $1/(4\sqrt T)$, also adjoining $\pm a$. The reward rows permute as before. In (6) use $A_0$ in the bound since activation is common and independent.

**Coefficient.** Formula (7) holds with reference drifts $|w|\le A_0$. Its lower bound still comes from the two endpoints. Below squared radius $g(a)$ the membership test costs at most $2\epsilon$ in wrong mass. For each measured word the mass bound is $4\epsilon/\sqrt\rho$, since marginal squared Hellinger for the flagged measurement is $\rho$ times its active value. Thus a possible main model forces main target mass $p>1-10\sqrt2 A_0>2/3$. Comparison means under the reference differ from $1/2$ by at most $2\epsilon A_0<a/3$, so this target is still reference optimal. The case of a possible comparison model is unchanged.

At squared radius at least $g(a)$, the right sides of (7) are at least $a$ by the inclusion of $\pm a$. For any reference with drift $w$ use its minimizing binary mixture for the set on the right. It can be chosen with $2\lambda-1$ of the same weak sign as $w$. Indeed for $w\ge0$ any negative feasible magnitude has its positive reflection feasible by the angular formula, so $x\ge y$ and $\lambda=x/(x+y)\ge1/2$ when $x+y>0$. At zero choose a fair sign, and use reflection for $w<0$. This policy has mean at least $1/2$ under the reference. It pays regret $a$ on any main contender. The reference's ordinary means exceed $1/2$ by at most $a$, so even when it prefers an ordinary action its regret is covered. When it prefers a comparison action use the augmented scalar calculation as before. This proves (7) throughout. The interval and grid bounds follow by the same angle argument. In particular starting the grid at a fixed cap creates no moving upper endpoint in the interval formula.

**Prediction.** The lower bound with the uniform word prior still works. Per step at most $\rho$ bits come from the measured word and at most $16a^2/\log 2$ bits from its score, by comparison to the negative score law. Indeed the expected divergence to any fixed law dominates the information, by subtracting the divergence of the predictive mixture to that law. Thus the total information up to $T$ is at most $2d$ bits. Fano gives success probability at most $(2d+1)/(32d)\le3/32$, and the separation in squared distance is at least $\rho/16$. The previous counting argument gives order $T\rho=d$ loss even at fixed confidence. For the finite case the upper bound follows from the model count. For the interval use a finite prior supported on all main models and a mesh of comparison drifts with covering radius $1/\sqrt T$ and $O(1+\sqrt T)$ points. For a prescribed subclass take one of its comparison models from each occupied interval of that length and retain just its main models. Every true law has an approximant with total relative entropy at most a constant over $T$ rounds. Only a Bernoulli parameter bounded away from zero and one changes, with relative entropy at most the squared change divided by the approximating variance, by $\log x\le x-1$. Comparison of the mixture likelihood with the approximant gives expected loss $O(d+\log(1+T))=O(d)$. Markov's inequality suffices for fixed confidence.

**Regret.** Comparison signs give order $\sqrt T$ with absolute constants, including bounded $T$ by the endpoint bound. Mistakes on membership still cost at most $2A_0$ each and sum to $O(1)$ in expectation. The error sum for decoding $u$ over active sample counts is $O(1+h)$, and the mean number of rounds at any such count is at most $1/\rho$. Thus the easy main cost is $O(a(1+h)/\rho)=O(\sqrt T)$, since $1+\log(1+d)=O(\sqrt d)$. In the hard task safety gives main cost $Ta$, or the part classifier can use an ordinary action in main rounds at cost at most $2a$ there and learn the comparison sign otherwise. For the lower bound, the number of active measurements by $T$ is at most $8d$ except with probability at most $1/8$. The nuisance rows then have full row rank except with conditional probability at most $2^{-24d}$. On these schedules the previous reverse divergence bound becomes $16a^2T/K_d\le1/16$. This gives order $aT$ regret. This proves (10a). $\square$

## 5. A sharp restriction from an observable reward table

Here the two tasks have a common finite action set and the same set of cost rows. Repetitions need not match. Call them $E,H$ with $R_T^E\le R_T^H$. Suppose that in $E$ every one-step relative entropy between models at any fixed action is at most $B$, where $B\ge6$. A pointwise upper bound $e^B$ on all likelihood ratios suffices. Only $H$ needs to reveal its realized reward.

**Theorem 3.** If $r=R_1^E=R_1^H>0$, then
$$
 \frac{R_T^H}{R_T^E}
 \le C T\min\left\{1,\frac{B}{1+\log(1+Tr^2)}\right\}.
 \tag{11}
$$
For every $T\ge1$, $0<r\le1/64$ and $B\ge6$ the right side is attained up to a universal constant even under the stronger conditions in Section 1, with the likelihood bound in both tasks.

**Relation to fractional covers.** We use the lower-bound method of [Chen, Foster, Han, Qian, Rakhlin and Xu, §4.1, Theorems 11 and 13](https://arxiv.org/pdf/2410.05117v2#page=19) and their [sampled-action reduction, Algorithm 2 and Appendix G](https://arxiv.org/pdf/2410.05117v2#page=52). In their terminology the simulation below bounds the fractional covering number of the cost rows at tolerance $4R/m$ by $4e^{2mB}$. The same action distribution covers the rows of the other task, even though the observation laws may differ. For the quantitative ratio we add a one-step minimax arm, which controls the cost on a missed cover by $r$, and choose the prefix length to balance the two costs. The construction following the upper bound tests sharpness under the additional equality constraints on the curves and experiments.

**Proof of the upper bound.** Write $R=R_T^E$, so $r\le R$. A single fixed mixed action has worst one-round cost $r$, and playing it throughout gives $R_T^H\le Tr$. This handles $\log(1+Tr^2)<32B$. Otherwise set
$$
 X=Tr^2,\quad m=\left\lfloor\frac{\log(1+X)}{16B}\right\rfloor .
$$
Then $2\le m\le T$. Take a policy in $E$ costing at most $2R$ against every model. Use the action of a uniformly random one of its first $m$ rounds. For each cost row $c$, simulating under an associated model gives probability at least $1/2$ of an action from
$$
 A_c=\{z:c_z\le4R/m\}.
$$
Instead simulate once under a fixed reference model of $E$ to define an action distribution $\mu$ independent of the row. By chain rule, the relative entropy to this reference experiment is at most $mB$, including the independent random choice of round. If $p\ge1/2$ and $q=\mu(A_c)$, binary data processing gives $mB\ge p\log(1/q)-\log 2$. Thus $\mu(A_c)\ge e^{-2mB}/4$ for every row.

Draw $M=\lceil4e^{2mB}\log m\rceil$ independent actions from $\mu$. For any fixed row the probability of missing $A_c$ is at most $1/m$. Include the one-step minimax mixed action as an additional arm with fresh randomization on each use. The expected smallest cost of these arms at that row is at most $4R/m+r/m$. There is no union bound over models.

For completeness the usual exponential-weights bandit bound on $N=M+1$ arms is $\sqrt{2TN\log N}$. Start with unit weights, sample proportionally, use loss $1-\text{reward}$ and give only the sampled arm its loss divided by its probability as an estimated loss. Multiply each weight by the exponential of minus $\eta$ times its estimate. The inequalities $e^{-x}\le1-x+x^2/2$ for $x\ge0$ and $\log u\le u-1$ bound the log normalizer change by minus $\eta$ times the weighted estimated loss plus $\eta^2/2$ times the weighted estimated second moment. Comparing to any one final weight, summing and taking expectations gives excess at most $(\log N)/\eta+\eta TN/2$. The estimates are conditionally unbiased and the expected weighted second moment is at most $N$. Optimizing gives the bound. This argument applies conditional on the sampled arms and against their best expected reward, since the true row is fixed.

We have $e^{2mB}\le(1+X)^{1/8}$ and $m\le\log(1+X)$. Thus $m^2N\log N\le C X$, by boundedness of $(1+X)^{1/8}(1+\log(1+X))^4/X$ for $X\ge1$. The learning cost is at most $CTr/m$. Adding the cost of the best sampled arm proves (11).

**Sharpness.** Use $\mathcal J=\{T\}$, $J=0$, $a=r$ and
$$
 n=\min\{h,\lfloor B/\log 3\rfloor-4\}.
$$
This is positive for $B\ge6$, is comparable to $\min(h,B)$ and satisfies (6) with bound $e^B$. We make one important modification for small $a$. With the original comparison bit, learning its sign could cost order $1/a$, making it inappropriate as a control in a sharp result uniform in $r$.

Keep the two comparison **reward** drifts $\pm a$ but give $Z$ drifts $\pm a_0$ with $a_0=1/64$, still fair in the main part. Add an independent displayed coin with heads probability $a/a_0$. On the comparison actions pay $Z$ or its complement as before on heads and $F$ on tails. This preserves every reward row and the lossless coding of observations. The bound (6) holds with $a_0$ on the right. The proof in Section 3 applies with threshold $g(a_0)$ and reference reward drift equal to $(a/a_0)$ times its $Z$ drift. In particular, below this threshold $10\epsilon<1/3$ still holds, and any eligible comparison sign must agree strictly with the sign of the reference drift. At and above the threshold the equal mixture costs $a$ and safety attains $a$. Thus both curves equal $a\,\mathbf1_{\{\epsilon^2\ge g(a_0)\}}$. All the estimation comparisons continue to hold.

The comparison regret is now at most $Ca$ at every horizon, since $a_0$ is an absolute constant and the error probabilities are summable. The main upper and lower proofs have not changed, since the additional randomness is uninformative there. Hence
$$
 R_T^{(0)}\le Ca(1+h/n),\qquad R_T^{(T)}\ge caT .
$$
As $h\asymp1+\log(1+Tr^2)$, this proves sharpness throughout the claimed range. Ordering the two values by size can only increase their ratio in the claimed direction. $\square$

If the row constraint is dropped, compare $*$ and $T$ in this modified example at $n=1$. The first-bit majority rule costs $O(a)$ cumulatively, giving a ratio of order $T$ even with a constant likelihood bound. No larger order is possible with a common $R_1>0$, since $R_1\le R_T\le TR_1$. In (2) the coefficient at squared radius $2$ already gives $R_1$. Indeed all models are eligible and any mixed reference's regret on a policy is at most the mixture of the individual regrets.

## 6. Recovering regret by changing the horizon

We now return to (1) with general costs in $[0,1]$. We seek a numerical characterization using one-step laws that distinguishes the assignments in Section 2. A fixed-horizon dynamic program can keep $T$ time indices. What accuracy is possible using $k$ transient states of a time-homogeneous chain instead?

First allow any positive integer random length $N$, with mean $T$ an integer, independent of the model, the learner's private randomness and the experimental draws. Permit arbitrary exogenous clock information, possibly including $N$ itself, according to a fixed joint law sampled independently with the length. The learner knows when it is time to act. The policies still may remember full histories. Let $W$ be minimax expected cumulative cost through $N$. Write
$$
 q=\mathbb E\min(N,T)/T.
$$

**Theorem 4.** For every such clock and any costs as in (1),
$$
 qR_T\le W\le R_T .
 \tag{12}
$$
Both constants are best possible for each clock, even over finite models and finite signals with binary observed rewards.

**Upper bound.** Use a deterministic-length policy for the first $\min(N,T)$ actions, ignoring the clock. If $N>T$, repeat earlier actions, each overtime draw choosing index $i\le T$ with weight $d_i=\Pr(N<i)$, normalized by $D=\sum_{i=1}^T d_i$. Ignore the new observations. Indeed
$$
 D=\mathbb E(T-N)_+=\mathbb E(N-T)_+
$$
by equal means. If $D=0$ the lengths agree almost surely. Otherwise the expected multiplicity of the original action at $i$, conditional on a full independently generated $T$-round path of the original policy, is $1-d_i+Dd_i/D=1$. This gives exactly its expected cost for each model.

**Lower bound.** Start with a policy for the random length. Sample the complete clock record with density $\min(N,T)/(qT)$ relative to its ordinary law. Run the policy for $m=\min(N,T)$ rounds revealing only the clock information it would normally see at each point. If $m<T$ fill the missing rounds by uniform repetitions from those $m$ actions. Conditional on the original prefix, the expected cost at length $T$ is $T/m$ times its sum of costs. The change of measure cancels this multiplier up to $1/q$. The original prefix costs no more in expectation than the full random-length cost, by nonnegativity. Both transfers are independent of the model and work for arbitrarily close approximations to the infima.

### Sharpness with an observed reward

For an integer $L\ge1$ use two actions and a hidden vector of length $L$ over a prime field of order $P$. Its first entry is a bit and the other entries may take all field values. One action guesses each bit. The observed reward is Bernoulli with mean $1/2+\xi$ for a correct guess and $1/2-\xi$ otherwise, with $0<\xi\le1/4$. Each round also supplies a fresh uniform row and its exact dot product with the vector. Reward randomness is independent of the rows.

Use a uniform prior on the bit and the remaining entries. With probability at least $1-1/(P-1)$ the first $L-1$ rows on the last $L-1$ entries have full rank. The same bound holds for the first $L$ full rows. To see either bound, expose rows of a square matrix successively and sum the conditional failure probabilities $P^{-i}$ for $1\le i$ up to the dimension. An empty matrix has full rank. Conditional on the first good event and those rows, all the first $L-1$ dot products are independent of the bit. Replacing their accompanying rewards by fair coins costs total variation at most $2L\xi$, by sequential coupling, even with adaptive actions and any independent clock history. Before each of the first $L$ actions the bit is therefore unpredictable up to this error. More precisely, conditional on any clock record reaching round $i\le L$, the average mistake probability is at least $1/2-2L\xi-1/(P-1)$. This bound includes the possibility of bad rows.

Against any fixed model, uniform guesses cost $\xi$ per round. Guess uniformly through $L$, then use the exact bit whenever the full square system was invertible and guess uniformly forever otherwise. The expected total cost at a length $M$ equal to $T$ or $N$ is at most
$$
 \xi\big(\mathbb E\min(M,L)+\mathbb E M/(P-1)\big).
$$
The prior lower bound is at least $\xi(1-4L\xi-2/(P-1))\mathbb E\min(M,L)$. Taking $L=T$ and then $P\to\infty$, $\xi\downarrow0$ proves sharpness at $q$. Taking fixed $L\ge T$ and these same limits first, then $L\to\infty$, proves sharpness at one by monotone convergence. These statements concern the infimum and supremum of ratios with $R_T>0$. $\square$

## 7. Which finite clock is best?

Let $N$ count transitions up to and including absorption. Start in a distribution on at most $k$ transient states. Use a time-homogeneous chain with finite mean $T\ge k$ and discard unreachable states. A clock can reveal its current transient state. The statement about the distribution of $N$ does not use a convention on what the learner sees.

**Theorem 5.** If $S$ is a sum of $k$ independent geometric variables on $\{1,2,\ldots\}$ of mean $T/k$ each, then for all real $b$,
$$
 \mathbb E(N-b)_+\ge\mathbb E(S-b)_+ .
 \tag{13}
$$
Consequently, for integer $T$ the highest possible worst-case ratio $W/R_T$ over these clocks, in the sense of maximizing the infimum over problems with positive $R_T$, is (5). Clock states here are for exogenous timing only. There is no bound on learner memory.

For context, [Aldous and Shepp](https://escholarship.org/uc/item/7w51x4rb) established the minimum variance of the Erlang distribution in continuous time and [O'Cinneide](https://doi.org/10.1214/aoap/1177005935) established the corresponding convex order. [Gottlieb and coauthors, §3.1](https://arxiv.org/pdf/2611.07981#page=11) use continuous-time results with discrete absorption and uniformization in a variance argument. Convex ordering after adding exponential holding times would not by itself justify removing them. We prove (13) directly. Randomizing a maturity by a sum of independent exponentials has a long history in stopping and control, see for instance [Bouchard, El Karoui and Touzi](https://arxiv.org/abs/math/0602462).

### Reduction to a descending chain

Let $m_i$ be the mean time remaining from state $i$, including $0$ at absorption. Denote by $\mathcal K$ the set of distinct values, called knots in this proof. Every positive knot is at least one. The Markov property gives $\mathbb E_i m_{\mathrm{next}}=m_i-1$ at transient states. On the interval from zero to the largest knot start at $f_0(x)=x$. Recursively form $f_{r+1}$ by linear interpolation on these knots of the values
$$
 f_{r+1}(x)= f_r((x-1)_+)\quad(x\in\mathcal K).
$$
Each $f_r$ is increasing in the weak sense and convex. Indeed composition with the positive part of a translate preserves these properties for such a function, and the secant slopes on successive knot intervals are nonnegative and nondecreasing.

Conditional Jensen and induction now give
$$
 \mathbb E_i(N-r)_+\ge f_r(m_i).
$$
This is true at $r=0$ and at absorption. For the induction step at a transient state, condition on the first transition, apply the preceding bound with $r$ to the remaining time, and apply Jensen to the random next mean. Initial mixing gives the lower bound $f_r(T)$.

Form a new chain on the knots. From $x>0$ move to the adjacent knots bracketing $x-1$ with probabilities interpolating to mean $x-1$, using a point mass at an exact knot. Initialize analogously with mean $T$. Zero is absorbing. No transition goes up, and the probability of leaving each positive knot is strictly positive. Hence the chain is transient outside zero. Its remaining means equal the knots, by the mean recursion from smaller values after solving for any self-loop. Every Jensen step above is an equality for this chain by linearity between adjacent knots. Thus we only need to bound the residual expectations in this descending chain.

Condition on the path of distinct transient knots visited, ignoring self-loops. Its length $l$ is at most $k$. Given this path the time to absorption is a sum of $l$ independent geometric variables with means $\mu_i\ge1$. At each knot the probability of holding for $r$ steps through departure to a given lower knot factors as its geometric probability times the conditional destination probability, proving the assertion. Write $s=\sum_i\mu_i$ for this conditional mean. Its expectation over paths is $T$.

### Sums of geometric waiting times

Write $Y_l(s)$ for the sum of $l$ equal-mean geometricals with total mean $s\ge l$. We prove three facts for the residual function $\varphi_b(x)=(x-b)_+$.

First, equalizing the $\mu_i$ minimizes expected residual for given $s,l$. One geometric time of mean $\mu$ has the law
$$
 1+\operatorname{Pois}((\mu-1)E),\qquad E\sim\operatorname{Exp}(1),
$$
where the Poisson law is conditional on $E$. This follows by integrating the mass function and includes $\mu=1$. For independent $E_i$ the sum has conditional law $l+\operatorname{Pois}(\sum_i(\mu_i-1)E_i)$. The function
$$
 x\longmapsto\mathbb E\varphi_b(l+\operatorname{Pois}(x))
$$
is nondecreasing and convex. Its first and second derivatives are expectations of the corresponding forward differences, by termwise differentiation on bounded intervals of the exponential series, justified by at most linear growth. Thus the expectation is convex and symmetric in the vector of means. Average its argument over permutations and apply Jensen. The same representation shows that $\mathbb E\varphi_b(Y_l(s))$ is nondecreasing and convex in $s\ge l$.

Second, for $s\ge l+1$,
$$
 \mathbb E\varphi_b(Y_{l+1}(s))\le \mathbb E\varphi_b(Y_l(s)).
$$
At equality of $s$ and $l+1$ this is Jensen since the former variable is constant. Otherwise $Y_l(s)$ has mass $\binom{v-1}{l-1}(l/s)^l(1-l/s)^{v-l}$ at $v\ge l$, by specifying the last success. The ratio of the $l+1$ mass to the $l$ mass on this support is
$$
 C(l,s)\,(v-l)\left(\frac{s-l-1}{s-l}\right)^v
$$
for a positive constant independent of $v$. This ratio starts at zero, increases then decreases in the weak sense, and tends to zero. The integers where it exceeds one form a nonempty finite interval, since the two laws have mass one and differ. Take a secant of $\varphi_b$ through the endpoints of this interval, or a supporting line there for a singleton. The function is below or on the line inside, and above or on it outside. Subtracting the line does not change the difference of expectations by equality of means and masses. Every term in the difference now has the claimed sign.

Third, fix $b\ge k$. Extend $s\mapsto\mathbb E\varphi_b(Y_k(s))$ on $s\ge k$ by zero below $k$. This is convex, since it is nondecreasing and convex above $k$ and has value zero there at $k$. For a path with $s\ge k$ the preceding two facts give this function as a lower bound on its conditional residual. For a path with $s<k$ nonnegativity suffices. Jensen over paths gives the bound at $T$. This proves (13) for integer $b\ge k$ using the descending-chain reduction. For $b\le k$, $(N-b)_+\ge N-b$ and $S\ge k$ give it directly. Interpolation in $b$ gives every other case since both laws are integer valued. This is equivalent to convex order by equality of means and the representation of piecewise linear convex functions by their slope increases, or directly by summing forward differences on the integers.

### The exact factor

The optimizing clock starts with $k$ phases remaining. At each step it loses one phase with independent probability $p=k/T$ and otherwise stays put. Absorption occurs at zero. The case $p=1$ gives length $T$. Otherwise, let $X$ be the number of successes in $T$ independent trials of parameter $p$, continuing the draws even after absorption. The expected extra time is
$$
 \mathbb E(S-T)_+=\mathbb E(k-X)_+/p .
$$
For $Z'\sim\operatorname{Bin}(T-1,p)$,
$$
 \begin{aligned}
 \mathbb E(k-X)_+
 &=k\Pr(X\le k-1)-Tp\Pr(Z'\le k-2)\\
 &= k(1-p)\Pr(Z'=k-1)=k(1-p)\Pr(X=k).
 \end{aligned}
$$
The last equality follows from $Tp=k$. Since $\mathbb E\min(S,T)=T-\mathbb E(S-T)_+$, this proves (5) and, using Theorem 4, its optimality. In particular
$$
 q_{T,1}=1-(1-1/T)^T,\quad
 1-q_{T,k}\le \frac{\sqrt{1-k/T}}{2\sqrt k}.
$$
The inequality uses $\mathbb E(k-X)_+=\mathbb E|k-X|/2$ and Cauchy–Schwarz. For $1\le k\le T/2$ Stirling's two-sided factorial bounds give $\Pr(X=k)\asymp[k(1-k/T)]^{-1/2}$, so the loss has order $k^{-1/2}$. $\square$

## 8. A one-step calculation with prescribed accuracy

Assume finitely many models $I$, finitely many actions, and standard Borel observations. Use the optimizing clock of Section 7. The learner observes the current phase count $j$ and each phase transition, without advance notice of the next transition. Write $W_k$ for its value starting at $k$. For each action $z$ set $\nu_z=\sum_iP_{iz}$, let $p_{iz}$ be the respective densities and define the **unnormalized** update
$$
 x^{z,y}_i=x_i p_{iz}(y),\qquad x\in\mathbb R_+^I .
$$
For each $1\le j\le k$ choose a nonempty finite set $V_j$ of real row vectors on the models. Signed entries are allowed. Write $U_j(x)=\min_{v\in V_j}v\cdot x$ and $U_0=0$. Require for every $j,z,x$
$$
 U_j(x)\le c_z\cdot x+
 \int\left((1-p)U_j(x^{z,y})+pU_{j-1}(x^{z,y})\right)d\nu_z(y),
 \qquad p=k/T .
 \tag{14}
$$
Let $\Psi$ be the supremum, over all these arrays satisfying (14), of $\max_{x\in\Delta(I)}U_k(x)$.

**Theorem 6.** We have
$$
 q_{T,k}R_T\le\Psi=W_k\le R_T.
 \tag{15}
$$
If $r=R_1>0$ and $0<\xi<1$, restrict each $V_j$ to subsets of the rows with entries
$$
 \eta\,(u-j/p),\quad u\in\{0,\ldots,\lceil T/\eta\rceil\},\qquad
 \eta=\xi r/T .
 \tag{16}
$$
The resulting finite maximum $\Psi_{\rm grid}$ lies in $[(1-\xi)W_k,W_k]$. For finite observation spaces and rational data including $\xi$, it can be obtained by finite enumeration and rational linear programming. At $r=0$ repeated play of a one-step minimax action solves the problem at zero cost.

**Proof.** Given a prior $x$, on observing $y$ multiply the normalized posterior by the observation density under $x$. This is precisely $x^{z,y}$. All envelopes are positively homogeneous, including at zero, so the integral in (14) is the expected next envelope on the posterior with independent clock transition. Conditional on the observable history, randomized decisions may be handled by averaging the inequalities over actions. Equivalently expose the learner's private randomness first. Telescope to the earlier of absorption and a deterministic cutoff. The absolute terminal envelope on the simplex is bounded by a finite constant times the indicator of nonabsorption. Letting the cutoff go to infinity gives a Bayes lower bound for every policy and therefore $\Psi\le W_k$.

For the reverse direction let $\mathcal R_j$ be the closure of the set of vectors of expected costs under all policies starting at $j$. This is a compact convex subset of $[0,j/p]^I$, since expected time is $j/p$ and a policy can randomize once between two policies. Define
$$
 F_j(x)=\min_{v\in\mathcal R_j}v\cdot x,\qquad F_0=0.
$$
Finite-dimensional minimax applied to the compact risk set and simplex gives $W_k=\max_{x\in\Delta(I)}F_k(x)$. These functions are continuous. They satisfy (14). To see the upper inequality, fix a first action. For each possible new phase pick finitely many **attainable** risks whose envelope differs from $F$ by at most $\tau$ on the simplex, by a finite net of the compact closure. After the observation and transition, choose a minimizing row with a fixed tie rule. The choice is measurable because the comparisons use finitely many measurable linear scores. Execute its policy with fresh randomness. The cost exceeds the right side for $F$ by at most $\tau\|x\|_1$, since $\int\|x^{z,y}\|_1d\nu_z(y)=\|x\|_1$. Send $\tau$ to zero.

Now round every coordinate of every vector in $\mathcal R_j$ upwards to a multiple of $\eta>0$. The resulting finite set has envelope $G_j$ with
$$
 F_j\le G_j\le F_j+\eta\|\cdot\|_1.
$$
Set $G_0=0$. Subtract $j\eta/p$ from every coordinate of every rounded row at $j$. The resulting $U_j$ satisfy (14). In fact the current envelope loses $j\eta/p$ per unit mass and the continuation loses only
$$
 (1-p)j\eta/p+p(j-1)\eta/p=j\eta/p-\eta .
$$
That difference absorbs the entire rounding error. No strictly positive action cost is needed. Thus the grid maximum is at least $W_k-T\eta$. Sending $\eta$ to zero proves equality and Theorem 4 gives (15). Since $N\ge1$, every policy pays at least $r$ in the worst case from its first step alone. This yields (16).

For a finite observation alphabet the right side of (14) is a minimum of finitely many linear forms. In each form select, separately for every observation, one row for each possible next phase, using the zero row at phase zero. For chosen rows $v_y,w_y$ the right vector has entries
$$
 b_i=c_{iz}+\sum_y P_{iz}(y)\big((1-p)v_{y,i}+p w_{y,i}\big).
$$
The condition for this form at all $x\ge0$ is $b\in\operatorname{conv}(V_j)+\mathbb R_+^I$. Membership suffices by averaging, and strict separation outside this closed upper set has a nonnegative separating normal in the direction of minimization. These are linear feasibility checks, and the maximum on the prior simplex is a linear program below all selected rows at $k$. The same is true of $r$. This proves the finite assertion. For general standard Borel observations, finiteness of the list of arrays does not promise an integration or inequality oracle. $\square$

### Interpretation

One phase gives a geometric length and the same numerical factor $1-(1-1/T)^T$ as Peng's stopping characterization, with the inequalities facing the other way. At the other extreme $k=T$ the length is deterministic. For $0<\delta<1$, take $k=\min(T,\lceil\delta^{-2}\rceil)$ and $\xi=\delta/2$. Equations (5), (15) and (16) locate the minimax regret between $\Psi_{\rm grid}$ and $\Psi_{\rm grid}/(1-\delta)$. This count concerns the number of collections of inequalities. The number of rows or the work to discover them can grow much faster.

Thus for any suggested positive benchmark $B_T$, including a positive value $T D(\epsilon)$, the interval divided by $B_T$ gives an arbitrarily precise multiplicative comparison on finite rational problems. Zero is decided by $R_1$ separately. It is the same action's cost and posterior update that enter (14) together. Sections 2–5 show what can be lost if one instead retains the two separate curves alone.

## 9. A two-action version with a finite proof of the full-order discrepancy

The examples of Sections 2–5 use uniformly bounded likelihood ratios for the single block at $n=1$. For a separate finite argument we allow some signals to have zero probability under other models. We can then use only two actions and signal distributions independent of the action taken. In this setting one can prove the separation using just products, second moments and a comparison of two probability vectors.

**Proposition 7.** For every integer $T\ge1$, let
$$
 d_0=1/64,\qquad 0<a\le1/128,\qquad 4Ta^2\le1/16,\qquad
 m\ge32(5/4)^T
 \tag{17}
$$
with $m$ integral. The following two finite problems share the full experiments up to deterministic recoding, the same reward rows up to permutation, and the common coefficient
$$
 D(\epsilon)=D^-(\epsilon)=a\,\mathbf1_{\{\epsilon^2\ge d_0(2-\sqrt2)\}} .
 \tag{18}
$$
This equality holds in both problems at every radius. The two regrets satisfy
$$
 R_T^{\rm easy}\le 64a,\qquad R_T^{\rm hard}\ge aT/2.
 \tag{19}
$$
For instance take $a=1/(128\sqrt T)$ and $m=32\cdot 2^T$. The ratio has the largest possible order $T$. This example uses a large finite observation alphabet.

**Models.** Identify bits with signs $-1,+1$. An action guesses one sign. In a main model $(u,v,i)$, the signs $u,v$ are arbitrary and $1\le i\le m$. Each round reports a main tag with $u$ and the following mutually independent signs.

* A vector $X$ indexed by $(v',i')$, all coordinates fair except $(v,i)$ whose mean is $1/2$.
* A sign $Y$ with mean $2av$ and a sign $W$ with mean $2a$.

The easy score is $uW$, the hard score is $Y$. In either task the reward is one if the action equals its score, zero otherwise. In the remaining two models, indexed by a sign $u$, an auxiliary tag reveals $u$ with probability $d_0$ and otherwise reads blank. On a revelation $Y$ has mean $2au/d_0$, and on a blank it is fair. Here $X$ is fair coordinatewise with independent entries and $W$ has mean $2a$, both independently of the tag and $Y$. Both scores are $Y$. All tag types and the whole tuple $(X,Y,W)$ are observed. Thus with target sign $s$ the reward mean on guessing $z$ is $1/2+azs$. Interchanging $u$ and $v$ in main models permutes the reward rows between tasks.

**Coefficient.** A policy with mean guess $b\in[-1,1]$ has regret $a(1-bs)$ on a true model. On a reference mixture with average target $\bar s$ its regret is $a(|\bar s|-b\bar s)$. The signal is passive, so eligibility does not depend on the decision.

Take any main model and let a reference put at most half its weight on models with that same target sign. For the hard task use the event that $X_{v,i}$ is positive. Its probability is $3/4$ on the true model, at most $3/4$ on models with the same target and $1/2$ on models of the other target. Thus total variation is at least $1/8$. For the easy task use the event that the main tag displays $u$, which has probability one here and zero on all opposite-target models. In both cases squared Hellinger is at least $1/64$, greater than the threshold in (18).

For a true auxiliary model $u$, let $q_0$ be the total auxiliary weight in the reference and $q_u$ its weight on this very model. On the blank and on its revealed tag the conditional laws are common to all models producing that tag. These two portions give the full Hellinger affinity with the reference,
$$
 (1-d_0)\sqrt{q_0}+d_0\sqrt{q_u}.
$$
If at most half the weight has this same target then $q_u\le1/2$ and the squared distance is at least $d_0(2-\sqrt2)$. Thus below the threshold every eligible target is the strict majority target for the reference. Guessing an optimal sign for the reference works even if no model is eligible. At the threshold the half-and-half auxiliary mixture makes both auxiliary models eligible. They force $a$. A fair guess always suffices. This proves (18).

**Easy rule.** Every nonblank tag in this task gives the correct target. Use a fair guess until one is seen, then play that sign. At each $t$ the cost in expectation is at most $a(1-d_0)^{t-1}$. This proves the first bound in (19).

**Hard lower bound.** Fix $u=+1$. Choose $v$ and $i$ independently and uniformly, once for the entire experiment. Use as a base law the same main tag and $W$ but make all $X$ entries and $Y$ fair and independent. The one-step density of the true model relative to this base is
$$
 L_{v,i}=(1+X_{v,i}/2)(1+2avY).
$$
For the same $v$ and any $i,j$, independence gives
$$
 \mathbb E_0 L_{v,i}L_{v,j}=(1+4a^2)(1+\mathbf1_{\{i=j\}}/4).
$$
Let $M_v$ be the average over $i$ of the product of densities through $t$ rounds. Squaring and using independence in time gives
$$
 \mathbb E_0 M_v^2=(1+4a^2)^t\left(1+\frac{(5/4)^t-1}{m}\right)
 \le \frac{16}{15}\frac{33}{32}=\frac{11}{10}
 \qquad(0\le t\le T).
$$
For example $(1+x)^t(1-tx)\le1$ for $x\ge0$ by induction, proving the first numerical factor by (17). Hence the expected absolute deviation from one is at most $1/2$ by Cauchy–Schwarz, or $|z|\le z^2+1/4$ with $z=M_v-1$.

Because the raw signal never depends on the action, the conditional mean of the next guess can be represented by a single function $b$ of the raw prefix with $|b|\le1$. Indeed one can replay the earlier actions and paid rewards given this prefix and an independent random seed, then average the next action over that seed. Each mixture's expectation of $b$ differs from the base expectation by at most $1/2$. Averaging the signed prediction over the two signs therefore gives at most $1/2$. Each round costs at least $a/2$ under the same prior. Summing and taking a worst fixed model gives the second bound. $\square$

The argument uses no assumption that passive data identify the target quickly. Recognizing which coordinate carries the slight statistical bias can require many observations even though each particular competing model is far away. The count $m$ concerns the number of possible bias locations and is independent of the number of actions.
