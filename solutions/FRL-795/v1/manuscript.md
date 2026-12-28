# When replay teaches an attention head to ignore the evidence it will need next

There is no general plasticity advantage of the indicated attention architecture. On an iid task stream with hidden task boundaries, ordinary updates can train the attention head to the best **order-blind** pre-update predictor and train a flattened ReLU network to the best **ordered** one. The difference is measurable on the same transitions. It survives arbitrarily long training and can stay bounded away from zero as the buffer grows. On a subsequent shift, the trained attention head can require an unbounded amount of additional gradient exposure to make the same improvement as a fresh copy.

We give a family with exact error and policy-loss formulas, a training theorem and a recovery-time law. This answers the universal conjecture negatively. It makes no claim that the reported experiments fail or that every MLP succeeds. Context order, movement of learned parameters, task duration, initialization and the new task distribution all matter.

## 1. Experiment and conclusions

Follow the column-token embedding, FIFO timing and value readout of [Wang, Chandra and Zhang, §§2 and 5](https://arxiv.org/pdf/2503.20018v1#page=6). We use their **written** right multiplication by a row-wise softmax. We discuss the other convention below. In particular, the learner evaluates its TD residual using the old buffer, pushes the new transition and is scored on the new buffer after the update. Its query has a blank reward. There is no positional encoding. We analyze the unmodified semi-gradient update in the paper, without any optimizer modifications. For our examples current and next state have identical features so the update is also SGD on a rescaled square loss.

Choose integers $m\ge n\ge 3$. Each task lasts $m$ transitions. Tasks are independent fair signs $s_i$. In task $i$ a single state returns to itself and pays $s_i$. Fix any $0\le\gamma<1$ and put $d=1/(1-\gamma)$. The state has a scalar zero feature. This loses no state information in a one-state process. The transition column is $(0,0,s_i)^\top$ and the query is zero. The buffer holds the last $n$ transitions, padded on the left initially. The true value is $d s_i$. All examples are observed once. No task index, phase, boundary indication or weight reset is supplied. The same construction also gives ordinary regression when $\gamma=0$.

With raw TD learning rate $d\eta_j$ at individual time $j$, the simultaneous parameter update for prediction $f$ is
$$
 \theta^+=\theta-\eta_j (f-ds_i)\nabla_\theta f.
$$
We use $\eta_j=\epsilon(j+1)^{-a}$, $1/2<a\le1$, for sufficiently small **fixed** $\epsilon>0$. Both learners can use the same schedule. When counting exposure through task $k$ write $e_i$ for the step at the start of task $i$ and $T_k=\sum_{i=2}^k e_i$. Total gradient exposure differs from $mT_k$ by $O(1)$, since within-task step changes are summable. The limit statements below are as $k\to\infty$ with fixed problem parameters.

Put
$$
 H=2m-n+1,\qquad \lambda=1-2/H.
$$
Score each transition by MSVE after updating, as above. The following are limits of **task-averaged expected MSVE**, divided by $d^2$. They also hold for the time averages almost surely. Phase-specific errors are given in the proof.

| Trained learner | Limiting error |
| --- | ---: |
| One attention layer, all weights trained, from an open set | $(n-1)/(2m)+2/(mH)$ |
| Flattened one-hidden-layer ReLU network, all weights trained, from an open set | $2/(mH)$ |

At task end the two entries are equal, with normalized error $4/H^2$. The smooth tanh RNN in §7, on the scaled reward variant, gets $1/m^2$ even at task end. Task averaging is important for the larger gap in the table. At $m=n$ this gap tends to $1/2$. For these learners along a sequence of problems with $n\to\infty$, asymptotically vanishing attention error occurs exactly when $n/m\to0$. The lower bound from mixed buffers applies at **any attention depth** if the learned prediction function settles down, in a sense made precise below. In §9 we compute the **exact** price of changes to the predictor for arbitrary finite sign sequences. It is attainable within the written architecture when parameter paths can be freely selected. Section 10 compares with actual ReLU training on the very same sequences. Both learners here start without accurate fitted responses. We also give a randomized initialization for the MLP.

There is a control version in which the limiting per-decision regret of the two trained controllers is $(n+1)/(2m)$ and $1/m$ respectively. This version has sign feedback recoverable under either action. For unrestricted feedback or shifts, even the information needed to adapt need not be available.

Most significantly, a gap in MSVE need not by itself be loss of plasticity. We exhibit **age-dependent loss of trainability** in the attention network. With $n=12$, after training for $k$ tasks we switch to one fixed, finite, ergodic MRP. The cost in gradient exposure to obtain a fixed small improvement, divided by
$$
                 \sqrt{T_k/\log T_k},
$$
converges to an explicit, strictly positive constant. A fresh head at the very same learning rates needs only bounded exposure. This comparison allows the optimizer to keep updating throughout. Both heads use the same numerical rates. We measure exposure in learning-rate units.

## 2. The cost of losing order

Count the number $j$ of rewards from the present task in the old buffer, truncated at $n$. For tasks after the first, a mixed buffer occurs precisely when the task changes sign and $1\le j\le n-1$. The new buffer has the same total number of mixed phases per flip. Flips form iid fair bits. Indeed an initial sign together with any prescribed string of flip indicators determines all subsequent signs, with the same probability for every string.

At a uniform phase in a task, conditional on a mixed **unordered** buffer, both signs are equally likely. A flip to plus with $j$ new rewards and a flip to minus with $n-j$ new rewards give the same bag. The latest reward, available in the ordered buffer, is exactly the current sign. Before the update a homogeneous buffer of sign $s$ has opposite label only at the first transition after a flip. The conditional probability of this event given homogeneity and its sign is $1/H$. The square-loss optimal fixed pre-update rules therefore predict $d\lambda s$ on homogeneous buffers, and on mixed buffers predict zero without order or $d$ times the newest sign with order. The ordered rule even has the linear formula
$$
 d\left((1-1/H)x_n-x_1/H\right)
$$
for the ordered reward vector $(x_1,\ldots,x_n)$, oldest first. Both rules have homogeneous contribution $2(1-1/H)d^2/m$ to the pre-update loss, with the extra $(n-1)d^2/(2m)$ for the unordered rule. **After** pushing the reward the homogeneous sign is always correct. Its contribution becomes $2d^2/(mH)$ for each of the same trained rules. On any particular post-update phase $j=1,\ldots,n-1$, a flip gives squared error $d^2$ versus zero. All other post-update cases give $4d^2/H^2$ for either. These computations prove the table as soon as we establish the training limits.

The permutation obstruction is exact. If a permutation matrix $P$ fixes the query, replacing $Z$ by $ZP$ conjugates the score matrix by $P$ and commutes through the softmax under either row or column normalization. The layer output is permuted by $P$ too, including the residual. Induction gives identical final query readouts. More generally, for any fixed input statistic $B$ of the ordered history $X$ and square-integrable target $Y$, the loss of the optimal fixed rule from using only $B$ is
$$
 \mathbb E\big(\mathbb E[Y\mid X]-\mathbb E[Y\mid B]\big)^2 .
$$
This follows by expanding the square and conditioning. It vanishes exactly when the conditional mean is retained. An optimizer with moving weights could itself remember the missing order.

Here is a finite-time bound that allows this dependence. Use a fixed order-blind reference function $g$ at the start of task $i-1$, measurable with respect to the past before either of tasks $i-1,i$. For each tested phase of task $i$ let $D$ be the maximum difference of the actual and reference predictions on the finite set of full sign buffers. Write $\overline{\mathbb E}$ for uniform averaging over phases and expectation. For either scoring convention and any training algorithm,
$$
 \left(\overline{\mathbb E}\,(\hat y-Y)^2\right)^{1/2}
 \ \ge\ \left[d\sqrt{(n-1)/(2m)}-
       \left(\overline{\mathbb E}D^2\right)^{1/2}\right]_+ .
$$
Indeed the mixed cases already give the indicated mean square for $g$ as a lower bound by independence and the pairing above. Apply the triangle inequality in quadratic mean. Thus two-task movement tending to zero in quadratic mean suffices for the lower bound. With movement tending to zero in probability one can first clip both predictions to $[-d,d]$, which only reduces the loss and the movement. In particular a random limiting function need not be independent of the data for the obstruction to apply.

## 3. Training the attention head

### 3.1 Exact recurrence

Use a single residual attention layer as defined on [page 3 of the primary paper](https://arxiv.org/pdf/2503.20018v1#page=3). Let $k,q$ be the reward columns of the key and query weights, of any common positive dimension. Write $v$ for the reward-to-reward entry of the value matrix and set
$$
 h=k^\top q,\quad t=\exp h,\quad S=\|k\|^2+\|q\|^2,\quad
 D=S^2-4h^2=\|k+q\|^2\|k-q\|^2 .
$$
All other entries have zero derivative for this layer's readout. The columns $k,q$ matter even though the query token is zero. The query **column** of the attention matrix contains the reciprocals of the **row** denominators. With $p$ positive and $l$ negative rewards in a full buffer, $p+l=n$, the prediction is $v B_p(t)$ with
$$
 B_p(t)=\frac{pt}{l+t+pt^2}-\frac{lt}{p+t+lt^2}.
$$
Thus $B_n=A=n/(1+nt)$, $B_{n-p}=-B_p$, and for $0<p<n$
$$
 B_p=b_p t+O(t^2),\qquad b_p=\frac p{n-p}-\frac{n-p}p,\qquad
 C=\sum_{p=1}^{n-1} b_p^2>0.
$$
Primes below denote derivatives with respect to $h$. In particular $B_p'=b_p t+O(t^2)$ in a mixed buffer, $A'=-a_0 A$ where $a_0=nt/(1+nt)$. The mixed score has the sign of $2p-n$ for all $t>0$, by putting the two fractions over a common denominator. The finitely many padded buffers have bounded scores with derivatives $O(t)$ near zero, by replacing the coefficient of $t$ in each denominator by the number of zero tokens including the query.

For response $y=ds_i$, write
$$
 g_v=(v B_p-y)B_p,\qquad g_h=(v B_p-y)vB_p'.
$$
The update, with the same padded convention as necessary, is exactly
$$
\begin{aligned}
 v^+ &=v-\eta g_v,& k^+&=k-\eta g_h q,& q^+&=q-\eta g_h k,\\
 h^+ &=h-\eta Sg_h+\eta^2 g_h^2 h,&
 D^+ &=D(1-\eta^2 g_h^2)^2 .
\end{aligned}                                                     \tag{1}
$$
We will work on the negative side of the score, writing $R=-h$. Large negative initial scores are useful for proving a uniform theorem. They do not set any training response or require exact balancing of two matrices. For example fix any bounded interval of initial $v$ in $(0,d/(4n))$ bounded away from zero, $D<1$, and $R$ in a sufficiently far but finite open unit interval. All these conditions can hold simultaneously, near $k=-q$. The predictions are initially small even on homogeneous prompts.

### 3.2 The motion after removing the value fit

We prove
$$
 v\longrightarrow v_*=\lambda d/n,\qquad
 t^2 T_k\log T_k\longrightarrow\frac1{C v_*^2}
 \quad\text{almost surely}.                                    \tag{2}
$$
Here the parameters may be read at the end of task $k$ or just before its first transition. We will also prove the finite-time bound
$$
 \mathbb E\big[(v-v_*)^2+t^2\big]\ \le\
 \frac{K}{(1+T_k)\log(2+T_k)}.                                   \tag{3}
$$
Constants denoted by $K,c$ may change between displays. They are positive and independent of training duration. A claim about sufficiently small steps allows dependence on the problem and the indicated fixed initial region. In particular (3) is a rate for the distance of the trained **function** to the optimal fixed unordered pre-update function, uniformly over all sign buffers, in mean squared sup norm. There is no finite parameter limit for $k,q$ as a pair.

For $h<-1$ introduce
$$
 P(h,D)=\int_{h}^{-1}
 \frac{du}{\sqrt{4u^2+D}\,a_0(u)},\qquad
 G=P(h,D)-v^2/2,\qquad W=G^2\log G .
$$
In the integral $a_0(u)=n e^u/(1+n e^u)$. Uniformly for $D\in[0,1]$ and bounded $v$, as $R\to\infty$,
$$
 P\sim G\sim (2n R t)^{-1},\qquad
 \log G\sim R,\qquad
 (2G\log G+G)t\longrightarrow 1/n .                              \tag{4}
$$
These follow by splitting the integral at $u=-R/2$ and integrating the exponential tail, or by comparing derivatives with $(2n R t)^{-1}$. Also $|P_h|+|P_{hh}|\le K/(Rt)$, $|P_D|\le K/(Rt)$ there. For the last estimate one can differentiate under the integral and use $|u|\ge1$.

For bounded $v$, (1) gives $g_v=O(1),g_h=O(t)$, $\Delta h=O(\eta R t)$ and $|\Delta D|\le K\eta^2t^2$. Taylor expansion with the preceding derivative bounds, first in $h$ and then in $D$, gives the uniform identity
$$
 \Delta G=\eta\,(g_h/a_0+v g_v)+O(\eta^2).                         \tag{5}
$$
For example the second order term from $h$ is $O(\eta^2 R t)$, bounded by $K\eta^2$. On a homogeneous buffer the first-order term cancels **sample by sample**, even for the first observation after a flip. On a mixed buffer the $y$ terms in (5) cancel in pairs **over a task** when evaluated at its starting parameters. This uses $B_{n-p}=-B_p$ and the identical new target during the task.

Index tasks from 1, put $F_i=1$ for a sign flip on task $i\ge2$ and zero otherwise. Use subscripts $i$ for parameters and potentials immediately **before** task $i$. Let $\delta_i=e_i-e_{i+1}$, $r_i=e_i^2+\delta_i$, with $e_i=\eta_{(i-1)m}$. Thus $\sum r_i<\infty$, $\delta_i\le K e_i^2$, and the total from task 2 onward can be made arbitrarily small. Holding start values and start steps fixed in a task costs $O(r_i)$ in the task increments. Indeed $m$ is fixed, $v,h$ move by $O(e_i)$, and the functions in (5), including $B_p'/a_0$, have bounded first derivatives in $v,h$ all the way to $t=0$. We get
$$
\begin{aligned}
 G_{i+1}-G_i
   &= e_i F_i v_i^2\,J(t_i)+O(r_i),\\
 J(t)&=\sum_{p=1}^{n-1}\left(B_p^2+B_p B_p'/a_0\right)
       = (C/n)t+O(t^2),\\
 v_{i+1}-v_i
   &=e_i\big[d A_i(m-(n+1)F_i)-M_i(F_i)v_i\big]+O(r_i),\\
 M_i(F)&=(m-(n-1)F)A_i^2+F\sum_{p=1}^{n-1}B_p(t_i)^2 .
\end{aligned}                                                     \tag{6}
$$
For example, on a flip the first homogeneous buffer has the opposite sign, the last $m-n$ pre-update buffers are homogeneous with the right sign, and the mixed scores sum to zero. The factor $M_i$ has a uniform positive lower bound.

Here and below these estimates are genuine bounds on the unstopped process. To see this, first choose a constant $V$ larger than the initial magnitudes and larger by at least two than every absolute equilibrium $|d A_i(m-(n+1)F)/M_i(F)|$ for small $t$. Work on $|v|\le V+1$, $R$ beyond a fixed large cutoff where $G>2$, $J\ge ct$, and (4) gives two-sided bounds. A task starting at $|v_i|\le V$ and at least one unit beyond this cutoff stays in the working region by the individual increment bounds for small $\epsilon$. The affine step in (6) is a convex combination with weight $e_i M_i$ on the equilibrium, so it maps $[-V,V]$ inward by at least $c e_i$. To justify absorbing the error here uniformly, use $r_i/e_i=e_i+\delta_i/e_i$, where $\delta_i/e_i=O(1/i)$ independently of $\epsilon$. For all sufficiently late tasks the error is smaller than this inward margin. On the finite initial segment, including the padded task, direct increments are $O(\epsilon)$ in $v$ and $h$. Finally $G$ loses at most $K\sum r_i$ from its task-2 value, by (6). Start sufficiently far out that this keeps $G$ larger than the maximum possible with $R$ at or below the cutoff plus one inside the working region. These choices, in this order, close the induction. No cap, projection or clipping is used in the updates.

### 3.3 Pathwise and finite-time estimates

By the mean value theorem applied to $G^2\log G$ and (4), (6) implies
$$
 W_{i+1}-W_i
     = e_i F_i v_i^2 L_i + O\big(r_i G_i\log G_i\big),
 \quad c\le L_i\le K,\quad L_i\to C/n^2\ \text{if }t_i\to0.
                                                                    \tag{7}
$$
Here one may use $L_i=J(t_i)$ times the derivative at the intermediate point, since $|\Delta G|$ is uniformly bounded and the starting region can be taken arbitrarily far out. Bounding $G\log G$ by a constant times $1+W$ and iterating the upper inequality, $\prod(1+K r_i)\le\exp(K\sum r_i)$ gives $W_{k+1}\le K(1+T_k)$. Consequently the sum of absolute errors in (7) up through task $k$ is bounded by $K\sqrt{(1+T_k)\log(2+T_k)}$. This is $o(T_k)$ even on atypical paths.

For clarity, here are the probabilistic bounds needed for a matching lower estimate. For a bounded scalar $z_i$ known before task $i$, with $|z_i|\le B$, the sums of $e_i z_i(F_i-1/2)$ converge almost surely and satisfy, through any task, the two-sided tail bound
$$
 2\exp\left(-\frac{2x^2}{B^2\sum_{i\ge2} e_i^2}\right)
 \quad\text{at threshold }x>0.
$$
The exponential estimate follows by conditioning successively and using $\cosh u\le\exp(u^2/2)$. Convergence follows by martingale maximal inequality on tails of summable variance. All task-start quantities here depend only on earlier signs.

Sum the last update in (6) and use bounded $v$. Since the conditional mean of $m-(n+1)F_i$ is $(H-2)/2>0$, the resulting equality implies
$$
 \sum_{i=2}^k e_i |v_i|\ge cT_k
$$
for large $T_k$ except with probability at most $K\exp(-c T_k^2)$. Indeed $A_i$ is bounded below, $M_i$ bounded above, and the centered reward sum just estimated can be taken smaller than half the positive term. Weighted Cauchy–Schwarz then gives $\sum e_i v_i^2\ge cT_k$. Apply the same centered-sum bound with $z_i=v_i^2$ to get $\sum e_i F_i v_i^2\ge cT_k$ except with the same type of tail. By (7),
$$
 \Pr\{W_{k+1}<cT_k\}\le K\exp(-cT_k^2)
$$
for large $T_k$. Almost surely the lower bound holds eventually, directly by convergence of the two centered sums. By (4), $W$ is comparable to $1/(R t^2)$, so the lower bound implies $R\ge c\log T_k$ and $t^2\le K/(T_k\log T_k)$. This proves the $t^2$ estimate in (3), using boundedness on the exceptional event.

For the value estimate, the conditional mean of the bracket in (6) is
$$
 -\bar M_i (v_i-v_*)+O(t_i),\qquad
 \bar M_i=\tfrac12\big(H A_i^2+\textstyle\sum_{p=1}^{n-1}B_p(t_i)^2\big)\ge c,
$$
since the mean reward term is $d A_i (H-2)/2$ and the limiting mean coefficient is $Hn^2/2$.
Squaring, taking conditional expectations and using $2|v_i-v_*|K t_i\le c(v_i-v_*)^2+K' t_i^2$ with sufficiently small $c$, we obtain
$$
 E_{i+1}\le(1-c e_i)E_i+K(e_i\mathbb E t_i^2+r_i),\qquad
 E_i=\mathbb E(v_i-v_*)^2 .
$$
Iterate this bound from the first task with $T_i\ge T_k/2$. The starting error is multiplied by at most $K\exp(-cT_k/2)$. On this last half of exposure, $\mathbb E t_i^2+r_i/e_i\le K/(T_k\log T_k)$ for large $T_k$. Indeed $e_i=O(i^{-a})$, $\delta_i/e_i=O(1/i)$ and $T_i$ grows like $i^{1-a}$ or $\log i$. The weighted sum of products $\sum e_i\prod_{j>i}(1-ce_j)$ over a finite interval is at most $1/c$ by telescoping. This proves (3). Intermediate phases have $O(e_i)$ motion and satisfy the same order.

For almost sure convergence of $v_i$, subtract the conditional mean in (6). The centered terms multiplied by $e_i$ have a convergent sum as above, and the $O(r_i)$ errors are absolutely summable. Iterate the resulting scalar recursion. Its starting multiplier tends to zero. The $O(e_i t_i)$ forcing contributes vanishing tails by $t_i\to0$ and the weighted product bound. For the remaining convergent series use summation by parts, since the products of subsequent factors $1-e_j\bar M_j$ lie in $[0,1]$ and are increasing in the starting index. The absolute contribution after any large index is at most twice the largest absolute partial tail sum. Hence $v_i\to v_*$ almost surely.

Finally divide (7) summed through $k$ by $T_k$. The weighted fraction of flips tends to $1/2$, and the coefficient on a flip tends to $Cv_*^2/n^2$. Thus $W_{k+1}/T_k\to C v_*^2/(2n^2)$. Using (4) gives $R t^2 T_k\to 1/(2 C v_*^2)$ and $R/\log T_k\to1/2$, proving (2). This also proves the table's first line by bounded convergence for the expectation. For the time average use the strong law for the flip indicators and uniform convergence on the finite set of buffers. Parameter growth here accompanies convergence of the forward rule.

**Softmax convention matters.** If instead the last column holds a probability distribution normalized over keys for each query, the zero query gives a uniform column on all $n+1$ positions. A one-layer head is then exactly $v(2p-n)/(n+1)$ on full buffers, with no gradient in key or query. It cannot realize the preceding limiting rule for $n\ge3$. The order obstruction still holds, but the sharpening law (2) is for the printed convention.

## 4. End-to-end learning by a flattened network

Take a single ReLU hidden layer with ordinary trainable input weights and hidden biases, followed by a trainable linear readout without an output bias. Flatten exactly the same tokens. In calculations keep the reward coordinates and append a 1 for the hidden bias. The other coordinates are zero. The $2n$ possible full prompts are the two homogeneous strings and the two orientations of a single change at each of the $n-1$ internal cuts.

Here is a sparse initialization. Place one neuron per prompt. For a change, use its two adjacent coordinates with the two corresponding signs. For a homogeneous string, use the endpoints with their common sign. Give the two signed coordinates coefficients of magnitude $2B$ and bias $-3B$, for a sufficiently large finite $B$. Among possible full prompts this gives preactivation $B$ for just the indicated prompt and at most $-B$ otherwise. On the initial zero-padded single-sign prefixes no detector fires. Initialize all readouts to zero. The signs specify input detectors and encode **no** response for the prediction problem. Every parameter is trainable. A sufficiently small open neighborhood of this initialization works too.

We prove a slightly more general fact, allowing multiple detectors per prompt or missing detectors, and other detectors silent on the training support. Require each detector to have an initial margin of order $B$ for these signs and preactivation between $B/2$ and $2B$ for a match. Require each initial readout to have magnitude at most $d/(4wB)$ for total width $w$. This also bounds the initial absolute prediction by $d$ on every prompt. We now justify the gate invariance, rather than assume it of the training trajectory.

Fix a represented full prompt $x$ with squared augmented norm $c_0=n+1$. Let $b$ be the vector of matching preactivations and $u$ the vector of their readouts. At a visit put $p=u^\top b$ and $e=p-y$. While the gates remain as initialized, other prompts leave these neurons untouched. On this one,
$$
\begin{aligned}
 u^+ &=u-\eta e b, & b^+ &=b-\eta e c_0u,\\
 p^+ &=p-\eta e (\|b\|^2+c_0\|u\|^2-\eta c_0 e p),\\
 b^+ b^{+\top}-c_0 u^+ u^{+\top}
   &=(1-c_0\eta^2 e^2)(bb^\top-c_0 uu^\top).                    \tag{8}
\end{aligned}
$$
We use $p^+$ here for the dot product of the proposed updated preactivations and readouts. For $|p|\le d$, multiplication of the matrix in (8) over visits gives a factor $\rho\in[1/2,1]$ for small $\epsilon$ by square summability. Its trace gives $\|b\|^2\ge c B^2$ with constants allowed to depend on width and problem size. Write $b_0,u_0$ for initialization. Testing the matrix identity against $b/\|b\|$ gives
$$
  \|b\|^2\le \rho\|b_0\|^2+c_0 p^2/\|b\|^2 .
$$
Combining with the trace shows $\|u\|=O(1/B)$. The coefficient on $\eta e$ in the prediction update is then between $cB^2$ and $K B^2$. Choose steps so this gives a convex combination with the new label. In particular $|p^+|\le d$.

For completeness, project (8) onto the space perpendicular to $b_0$ and take the trace. The perpendicular part of $b$ has norm at most $\sqrt{c_0}\|u\|=O(1/B)$. The parallel part must have positive sign since it starts positive, is bounded away from zero by $cB$, and moves at most $K\eta/B$ per update. The trace therefore gives $b=\sqrt{\rho}\,b_0+O(1/B)$ in norm. The change in each hidden row is exactly the change of its matching preactivation times $x/c_0$. On every other input the absolute induced change is bounded by that of the matching preactivation by Cauchy–Schwarz. Choose $\epsilon$ small enough that $1-\rho$ is uniformly as small as needed relative to the initial margin coefficient. These bounds apply to the proposed update as well, since its dot product remains bounded. They preserve every gate by induction. The argument includes all input weights and hidden biases, with no derivative convention at a zero gate needed.

### 4.1 Convergence and a rate under dependent prompts

For each represented prompt, write $p_i$ for its response at task start, $K_i=\|b_i\|^2+c_0\|u_i\|^2$, $L_i$ for its number of pre-update visits in the task and $Y_i$ for the sum of corresponding labels. Equation (8) and the individual increment bounds give
$$
 p_{i+1}=p_i-e_i K_i(L_i p_i-Y_i)+O(r_i).
$$
Each pair $(L_i,Y_i)$ is a bounded function of the two signs $s_{i-1},s_i$. Write $\ell=\mathbb E L_i>0$ and $\theta=\mathbb E Y_i/\ell$. For a particular homogeneous sign, $\ell=H/4$ and $\theta=d\lambda s$. For each mixed prompt $\ell=1/4$ and $\theta$ is $d$ times its newest sign.

The centered term in this recursion is
$$
 \xi_i=K_i\big[(Y_i-\ell\theta)-(L_i-\ell)p_i\big].
$$
It need not be centered given the network at task start. Replace $K_i,p_i$ in it by $K_{i-1},p_{i-1}$ at cost $O(e_{i-1})$. The result is centered conditional on signs through $i-2$. The sums multiplied by $e_i$ thus converge almost surely by applying the summable-variance argument separately to odd and even indices. The replacement costs a summable error in the recursion. Iteration with contraction factors $1-e_i K_i\ell$ as in §3.3 proves $p_i\to\theta$ almost surely. The same lag substitution in $\mathbb E[(p_i-\theta)\xi_i]$ makes this cross term $O(e_{i-1})$, so
$$
 \mathbb E(p_{i+1}-\theta)^2
  \le (1-c e_i)\mathbb E(p_i-\theta)^2+K r_i .
$$
The last-half argument gives a finite-time bound by $K(\exp(-c T_i)+e_{\lfloor i/2\rfloor})$ for $i\ge4$, decreasing $c$ as necessary. Indeed $T_j\ge T_i/2$ implies $j\ge c' i$ for $a<1$. For $a=1$ the bound $e_j\le K\exp(-c T_i)$ suffices. This proves the second line of the table with full coverage. Between task starts predictions change by $O(e_i)$, so the calculation applies to the specified updated-buffer testing protocol too.

**Two random initializations.** Drawing the sparse detectors independently and uniformly with replacement misses at least one of the $2n$ prompts with probability at most $2n\exp(-w/(2n))$. Alternatively use iid symmetric random signs of magnitude $2B$ on **every** reward coordinate and bias $-(2n-1)B$, with zero readout. Only an exact match fires, with preactivation $B$, so this version does not use the list of possible prompts. Coverage failure has probability at most $2n\exp(-w/2^n)$. A missing prompt keeps response zero, and a represented one learns its rule. Thus the normalized limiting post-update error averaged over either initialization is at most the stated full-coverage error plus the corresponding failure probability. The second construction can require exponential width. Neither claim assumes that standard small Gaussian initialization lands in these regions.

## 5. A recurrent net also learns the ordered prediction

Here is a second comparator with a different mechanism. Use an Elman recurrence $h_j=\sigma(W h_{j-1}+a x_j)$, initialized at zero for processing each prompt, where $\sigma$ is coordinatewise hard tanh with fixed range $[-M,M]$. Here $x_j$ is the reward coordinate. The other input columns multiply zeros. Process the $n$ context tokens and the blank query, reading the last hidden coordinate as the prediction. There is no external readout. We train **all** weights by backpropagation through the sequence. This is a particular choice of canonical recurrent model. We do not assume it is the paper's experimental RNN.

First we give a bound used to select a finite $M$ without making a probabilistic safety assumption.

**Projection bound.** For any fixed finite set of unit vectors $u$ in Euclidean space, the updates
$$
 w^+=w+\rho (z-\langle w,u\rangle)u,\qquad 0\le\rho\le1,\quad |z|\le D_0
$$
stay uniformly bounded over all sequences from bounded initial states. For finite horizons expansion as affine maps gives a convex combination of terminal states from keeping or skipping each full projection, so it suffices to prove this for $\rho=1$.

For a collection $I$ use its linear span $V_I$. In the homogeneous problem, any product using every direction in $I$ at least once contracts $V_I$ in norm by a common factor below 1. Prove this by induction on the collection size, the singleton being immediate. Stop a shortest complete prefix just before the last missing direction $u$. The previous product contracts $V_{I\setminus\{u\}}$ by a uniform factor $r<1$ and is the identity on its orthogonal complement. If the norm after also projecting away $u$ could approach 1 on unit vectors in $V_I$, their components in the smaller span would tend to zero. The previous products would change those vectors by $o(1)$. A convergent subsequence would therefore have a unit limit in $V_I$ perpendicular to the smaller span and to $u$, impossible. Take the maximum over the finitely many last directions. Further homogeneous factors have norm at most one.

For bounded offsets, induct on the collection size once more. At a shortest complete prefix the contribution from zero before the last projection is uniformly bounded by induction because a direction is missing. The last projection adds at most $D_0$ in norm. Thus on $V_I$ each such complete block has norm bound $r_I\|w\|+K_I$ with $r_I<1$. Iterate over consecutive shortest complete blocks. The remaining incomplete suffix has uniformly bounded contribution from zero by induction and homogeneous norm at most one. Components outside $V_I$ never change. This proves the bound without restrictions on delays between visits.

**Training.** Use $n$ coordinates. The last one writes the newest sign. Give it input weight 3 times $M$ and a recurrent row initially zero. Other coordinates shift the last coordinate through the first $n-1$ slots, using weight 2 on the predecessor and all other coefficients zero. Thus on each nonzero input the last unit saturates, and a slot whose predecessor stores a sign saturates at that sign one step later. These inequalities have strict margins. For any full sign buffer, immediately before the query the hidden state is $Mx$ in a fixed permutation of the reward coordinates. At the query the last coordinate has preactivation $\beta^\top x$, with $\beta$ equal to $M$ times the corresponding permuted last recurrent row.

As long as the query's last coordinate is unsaturated and the full context fills the saturated register, the **exact** gradient step is
$$
  \beta^+=\beta+\eta_j M^2(y-\beta^\top x)x .
$$
The derivative through the final context state is zero because every coordinate there is saturated, and the query input is zero. This is a projection step with $u=x/\sqrt n$, $z=y/\sqrt n$, $\rho=\eta_j M^2 n$. Apply the projection bound to all sign vectors, initial $\|\beta\|\le1$, and $D_0=d/\sqrt n$. It gives a constant $K$ independent of $M$ whenever $\rho\le1$. Now choose $M>2\sqrt n K+2$, and steps small enough for $\rho\le1$. Then $|\beta^\top x|\le\sqrt n K<M/2$ for the query. At a nonzero token the feedback to the last coordinate has magnitude at most $\sqrt n K$ because all hidden coordinates have magnitude at most $M$. The last unit writes the correct sign. The other rows continue copying by their margins, including under a sufficiently small perturbation of their initialization. The finitely many padded visits before the first full buffer have bounded gradients on a neighborhood of the chosen initial parameters, by the finite number of bounded inputs and recurrent factors. By taking the initial last row sufficiently small and $\epsilon$ sufficiently small, at the first full prompt we retain the strict margins and $\|\beta\|\le1$. One may use any bounded conventional derivative in $[0,1]$ at a hard tanh corner. This proves the induction on the actual unrestricted updates.

Let $\beta_*$ be the linear rule of §2 including the factor $d$. The task-start recursion for the full prompts is
$$
 \beta_{i+1}=\beta_i+e_i M^2\sum_{j\text{ in }i}x_j(y_j-\beta_i^\top x_j)+O(r_i),
$$
where in this display $x_j$ denotes a full ordered sign **vector**. The mean drift evaluated at a fixed $\beta$ is $-M^2\Sigma(\beta-\beta_*)$, with $\Sigma$ the expected task sum of $xx^\top$. This matrix is positive definite. Indeed the homogeneous plus string and the strings obtained by successively changing entries to minus include a spanning set by consecutive differences. All have positive visit probability. The centered increments multiplied by $e_i$ have a convergent sum by the same one-task lag argument as in §4.1, componentwise. Diagonalize $\Sigma$ and iterate each scalar contraction as before, obtaining $\beta_i\to\beta_*$ almost surely. Expanding the squared norm and using the lag substitution in the cross term gives
$$
 \mathbb E\|\beta_{i+1}-\beta_*\|^2\le(1-c e_i)\mathbb E\|\beta_i-\beta_*\|^2+K r_i.
$$
Consequently the trained RNN has the second line of the table and the same form of finite-time bound. Here saturation is useful. It stores order while leaving a trainable query response. It would be unwarranted to infer from these examples a universal ranking among architectures.

## 6. A loss of trainability caused by the previous attention updates

The preceding error gap is about using order. We now hold the architecture fixed and test the extra cost of adapting an **old** head rather than a **fresh** head. We give the new task after $k$ iid training tasks, continuing to update at exactly the same step schedule. No optimizer state is changed. A fresh comparison is a separate run initialized at the start of the test with the same original parameter choice, at the same numerical learning rates. Both runs may start the new task with the old buffer.

Set $n=12$. Use a Markov chain with states $0,1,2,3$. From state 0 jump to 2 or 3 with probabilities $1/2,1/2$. From a positive state move down one. Pay $-1$ at 0 and $+1$ elsewhere. This irreducible aperiodic chain has stationary distribution $(2,2,2,1)/7$, and the same zero feature is used everywhere. The mean of its value function under stationarity is $\mu=3d/7$. A constant prediction $f$ has MSVE
$$
 \operatorname{Var}_{\mathrm{stat}}(V^\pi)+(\mu-f)^2 .
$$
Unlike the initial tasks, there is irreducible state error here. We measure progress in the second term. The best constant is estimable from the reward process.

After flushing the buffer by ordinary updates, the count $p$ of positive rewards in the previous 12 is always 8 or 9, since negative rewards are separated by 3 or 4 steps. Thus $b_8=3/2,\ b_9=8/3$. Write $r$ for the next observed reward under this convention. The stationary cross moment is
$$
 B_*=\mathbb E_{\rm stat}(r b_p)=115/168 .
$$
For example the two rows for $p=8,9$ of the joint distribution with the current state, multiplied by 56, are $(1,5,11,7)$ and $(15,11,5,1)$. They follow by starting in stationarity, advancing 12 transitions and incrementing the count before each transition when the state is positive. Positivity also follows pathwise on each complete run of two or three plus rewards followed by one minus, since $2 b_8-b_9=1/3$.

Choose a sufficiently small **fixed** $\delta>0$. At each time after the flush, evaluate the two possible predictions $v B_8(t), v B_9(t)$ at current parameters. Stop at the first time when both current predictions are at least $\delta$. Evaluate MSVE under the stationary state distribution for each frozen prompt. Let $U_k$ be the sum of $\eta_j$ spent after switching up to that time, including the flush. At the crossing both are below $\mu$ for small enough $\delta$, so on every allowed current prompt this gives excess MSVE at most $(\mu-\delta)^2$. One can also measure first crossing on just the actual post-update buffer after flushing. Either criterion gives
$$
 \frac{U_k}{\sqrt{T_k/\log T_k}}
       \longrightarrow \frac{\sqrt C}{d B_*}.                      \tag{9}
$$
Here and in this section we may couple all shifts by one common trajectory of the new chain, from any starting state, independent of pretraining. Convergence is almost sure in this coupling, hence in probability for fresh test trajectories at each age. The statement concerns an improvement attainable in finite time. It does not presume eventual fitting of every state or monotone improvement thereafter. From the fresh comparison the required exposure is bounded uniformly for all sufficiently late switch times. If one counts all individual pretraining gradient steps by exposure instead of $T_k$, the coefficient in (9) is divided by $\sqrt m$.

### 6.1 Uniform passage bounds

Use $R=-h,\ t=\exp(-R)$ as before, and define $Z=1/(S t)$. Immediately after flushing write $R_0,t_0,v_0,Z_0$ for the starting values in this paragraph. For the trained head, (2) holds with these quantities. Indeed the twelve additional updates have total motion $O(\eta_{km})$ in $v$ and $O(\eta_{km} R t)$ in $h$ by (1), even on the first partially flushed windows. Thus $v_0\to v_*>0$, $R_0\to\infty$, $Z_0\sim 1/(2R_0t_0)$ and $\eta_{km}(1+R_0)\to0$. For the fresh comparison the flushed parameters approach the chosen initial values because the flush has fixed length. Both start with $v_0$ bounded below by a common $2v_{\min}>0$. Choose $v_{\min}$ using the original positive initial interval and $v_*$.

We give the bounds until $vt$ first reaches a small fixed number $b>0$. Work provisionally with $v\ge v_{\min}$, $R_{\min}\le R\le R_0+1$ for a large constant $R_{\min}$, $vt\le b$ and $D\in[0,1]$. On the two mixed prompts, (1) yields
$$
\begin{aligned}
 \Delta v&=\eta t\left(d b_p r+O(t+vt)\right),\\
 \Delta h&=\eta S v t\left(d b_p r+O(t+vt+\eta vt)\right),\\
 \Delta Z&=-\eta v\left(d b_p r+
           O(1/R+t+vt+\eta R vt)\right).
\end{aligned}                                                       \tag{10}
$$
All errors are uniform without a separate upper bound on $v$. For the last line use $\partial_h\log Z=-1-4h/(4h^2+D)=-1+O(1/R)$ and $\partial_D\log Z=O(1/R^2)$. The change in $D$ has magnitude $O(\eta^2 v^2 t^2)$, and the quadratic remainder in the relative change of $Z$ is $O((\eta R vt)^2)$, since the first two log derivatives are bounded. Multiplication by $Z$ gives the stated bound. In particular the relative changes of $v,t$ and $S$ are bounded by $K\eta(1+R_0)$ per step in this region.

Over any complete run of two or three pluses then one minus, all leading prefactors can therefore be evaluated at the start, with vanishing relative error as the switch age increases. The step ratios on such a run tend uniformly to one. Take $R_{\min}$ large, $b$ small, then the switch time sufficiently late. The pathwise signed sum bound gives on each complete run, with $\eta$ the first step of the run,
$$
 \Delta_{\rm run}v\ge c\eta t,\qquad
 \Delta_{\rm run}h\ge c\eta S v t,\qquad
 \Delta_{\rm run}Z\le-c\eta v .
$$
This applies up to the first crossing. The first and last incomplete runs have at most four steps. To check the provisional conditions, within a run $| \Delta h|=o(1)$ and $|\Delta v|/v=o(1)$ uniformly. Thus $R$ cannot increase past $R_0+1$, and $v$ cannot fall below $v_{\min}$, by comparing successive complete runs. Choose $b<v_{\min}e^{-R_{\min}}/2$. Then $vt<b$ forces $R>R_{\min}+\log 2$. Equation (1) preserves the range of $D$. This closes the estimates through the crossing, with overshoot $vt\le b(1+o(1))$. Since $Z$ stays positive, complete runs and the divergent sum of steps imply a finite crossing at cost at most $K Z_0+o(1)$, with an analogous bound from any later complete-run boundary. Take $\delta$ small enough that $b=2\delta/\min(b_8,b_9)$ is permitted, and start the original head sufficiently far out that the initial products are sufficiently small. The two prediction measurements are each bracketed by the first passages of $vt$ through $\delta/(2\max b_p)$ and $2\delta/\min b_p$, with extrema over $p=8,9$. Both predictions at passage are $O(\delta)$. In particular this proves the bounded fresh cost. The choices of the initial region in §3 can be made after fixing these constants.

### 6.2 Leading constant

For the trained head fix $0<\alpha<1$. Stop first at $Z\le\alpha Z_0$. Until then $t\le K_\alpha t_0$ and $R\ge R_0-O_\alpha(1)$. Indeed $Z=e^R/\sqrt{4R^2+D}$, increasing for large $R$ at fixed $D$, with uniform asymptotic $e^R/(2R)$. By the passage bound and $\Delta v=O(\eta t)$ the total change in $v$ up to this stopping rule or the $vt$ threshold, whichever occurs first, is $O_\alpha(t_0 Z_0)=o(1)$. Hence the $Z$ crossing must come first for large $k$. Its overshoot is $o(Z_0)$.

On that segment the last line of (10) reads
$$
 \Delta Z=-\eta(v_* d\, b_p r+o(1))
$$
uniformly. The weighted mean of $b_p r$ is $B_*+o(1)$. To justify this even at the random endpoint, the ordinary centered partial sums on the common shifted trajectory are $o(N)$ almost surely by the finite-state ergodic theorem applied to windows. Summation by parts with any positive nonincreasing steps bounds the centered weighted sum by an arbitrary small constant times total exposure plus a trajectory-dependent constant times the first step. The exposure to this crossing diverges because the change of $Z$ is of order $Z_0\to\infty$ with bounded change per unit exposure. Thus the exposure divided by $Z_0$ tends to $(1-\alpha)/(v_*d B_*)$. The residual budget through the $vt$ threshold is at most $K\alpha Z_0+o(Z_0)$ by the run estimate, with $K$ independent of $\alpha$. Sending $\alpha$ down to zero proves a total ratio $1/(v_*d B_*)$ for both fixed product thresholds. By (2),
$$
 Z_0\sim v_*\sqrt{C T_k/\log T_k}.
$$
This proves (9). The switch cost persists after measuring time in learning-rate units, even though fresh and old networks use the same numerical rates.

## 7. A scalar smooth tanh comparator with no register initialization

The recurrent example above used a deliberate register. To separate that choice from the role of order, scale all rewards by $0<\zeta<1/d$ so the true values $\pm L$, $L=d\zeta$, are strictly inside the conventional tanh range. This gives another valid comparison on identical tokens. For attention, multiply **each** of the three relevant parameter blocks by $\zeta$ to obtain the coordinates of §3. In these coordinates the target magnitude is $L$ and the step is $\zeta^2\eta$. Thus the normalized error table for attention still holds, now divided by $L^2$. The flattened detectors can also be rescaled to read the reward signs, with squared augmented norm $1+n\zeta^2$ in (8).

Use one scalar recurrent unit. Its initial hidden state in a prompt is zero, its recurrence on signs is $h_j=\tanh(u x_j+w h_{j-1})$ with $x_j=\pm1$, and its query output is $\tanh(w h_n)$. The input weight for raw rewards is $u/\zeta$. There is no bias. Train both weights by ordinary backpropagation through all steps, including the last query. Take sufficiently large finite $u>0$ and $w$ in an open interval around zero. We show that almost surely
$$
 \tanh w\to A_*=(1-1/m)L,\qquad
 \frac{e^{2u}}{T_k}\to
 8\zeta^2(L-A_*)w_*\operatorname{sech}^2 w_*\sinh(2w_*),
 \qquad w_*=\operatorname{arctanh} A_* .                         \tag{11}
$$
Hence the prediction tends to $A_*$ times the latest sign on every full prompt. The post-update error divided by $L^2$ tends to $1/m^2$ even phase by phase, also in expectation. This scalar network beats the attention limit for $m\ge n\ge3$. It uses the tanh activation of the experimental RNN, with different depth and width.

### 7.1 A coordinate that removes homogeneous training

By sign symmetry orient all prompts so the newest sign is positive, multiplying the label by the same sign. Write $F_0(w,u)$ for the prediction on an all-plus prompt and $F_j(w,u)$ for a prompt with $j$ positive signs at the end and $n-j$ negative signs at the beginning, $1\le j<n$. Updates in $(w,u)$ for label $y$ are
$$
 \Delta w=\eta(y-F) F_w,\qquad \Delta u=\eta\zeta^2(y-F)F_u .
$$
Put $Y=e^{2u}$. On any fixed compact interval of $w$, the expansion
$$
 F_j=\tanh w - 2w\operatorname{sech}^2 w\, e^{-2w s_j}/Y+O(Y^{-2}),
 \qquad s_1=-1,\quad s_j=1\ (j\ne1)                            \tag{12}
$$
holds, including $j=0$. It is analytic in $1/Y$ near zero with bounded derivatives in $w$ of every fixed order there. Indeed on each nonzero sign $x$, the update is
$x(1-z)/(1+z)$ with $z=Y^{-1}\exp(-2x w h_{j-1})$. The preceding sign determines the displayed coefficient. In particular $F_{j,w}$ is bounded below by a positive constant for large $Y$. The differences $F_j-F_0$ are divisible by $w^2$ as analytic functions near $w=0$, since the derivative there is the same $\tanh u$ on all prompts.

Define the bounded smooth slope
$$
 B(w,Y)=2\zeta^2 Y F_{0,u}/F_{0,w}
       =8\zeta^2 w e^{-2w}+O(1/Y)
$$
and the coordinate $Z(w,Y)$ given by the height at $w=0$ on the integral curve of $dY/dw=B(w,Y)$ through $(w,Y)$. On the chosen compact interval in $w$ and for $Y$ sufficiently large the curve exists throughout, by bounded slope. We have
$$
 Z=Y+O(1),\quad Z_w=-B Z_Y,\quad Z_Y=1+O(Y^{-2}).
$$
The first two derivatives are bounded. Indeed $B$ and its derivatives are bounded with $B_Y=O(Y^{-2})$ by (12), and differentiating the scalar flow in its initial height gives the exponential of the integral of $B_Y$. Differentiating once more gives bounded second derivative on the bounded interval. This construction is only for analysis.

The motion of $w,Y$ is $O(\eta)$ per step, since $F_u=O(1/Y)$. Taylor's formula now gives
$$
 \Delta Z=\eta (y-F_j) Z_Y D_j+O(\eta^2),
 \qquad D_j=2\zeta^2 Y F_{j,u}-B F_{j,w} .
$$
We have $D_0=0$ exactly, and
$$
 D_1=16\zeta^2 w\operatorname{sech}^2 w\sinh(2w)+O(w^2/Y),
 \qquad D_j=O(w^2/Y)\quad (2\le j<n).                            \tag{13}
$$
These uniform remainders at zero follow by subtracting the homogeneous formula. The $u$ derivative of the difference retains the factor $w^2$, and its $w$ derivative is multiplied by $B=O(w)$. The leading term in $D_1$ is positive for either sign of nonzero $w$ and at least $c w^2$ on the compact interval.

### 7.2 Convergence under the online updates

Work in $|w|\le W$ with $\tanh W>L$ and $Y$ sufficiently large. Here and in the next paragraph use $I_i$ for the flip indicator. At the walls of this interval the update of $w$ points strictly inward, uniformly over labels, since $F_{j,w}>0$. Small steps preserve the interval by the same sign on neighborhoods of both walls. We next show invariance of the upper bound $F_0\le L$ at task starts. Initially this holds with slack, and the finite padded segment changes the parameters arbitrarily little for small steps. Updates on homogeneous prompts preserve it since the motion of $F_0$ itself is an interpolation with the oriented label, by the mean value theorem along the update direction. On a flip, the first homogeneous update has target $-L$. At a start with $F_0$ close to $L$ this removes at least $c e_i$ from $F_0$ since $F_{0,w}$ is bounded below. For prompts with one change the remaining positive increases in $F_0$ over the task are at most
$$
 K e_i(L-F_0+1/Y+e_i)
$$
using start values, by (12) and the $O(e_i)$ motion. Choose the starting slack neighborhood small, $Y$ large and steps small to keep this below half the decrease. Outside that neighborhood the total motion is too small to cross $L$. These are conditional bounds in the chosen large-$Y$ region.

If $w\ge0$, monotonicity of the recurrence in each sign gives $F_1\le F_j\le F_0$ on full oriented prompts, with $F_1<F_0$ for $w>0$ at every finite $u$ in this region. Thus $0\le L-F_j\le L-F_1$. If $w<0$ all $F_j$ are negative since the last context state is positive, so $L-F_j\le K(L-F_1)$. On a flip every mixed target is $L$. Summing the formula for $\Delta Z$ at the start values over a task and using (13) therefore gives
$$
 Z_{i+1}-Z_i=e_i I_i Z_Y\sum_{j=1}^{n-1}(L-F_j)D_j+O(r_i),\qquad
 Z_Y\sum_{j=1}^{n-1}(L-F_j)D_j\ge c\, w_i^2(L-F_1).
$$
All quantities on the right are at task start. The error is uniform by bounded derivatives and the bounded individual increments in the $(w,Y)$ coordinates. Hence the total possible drop of $Z$ at task starts is bounded by $K\sum r_i$. Since $Z=Y+O(1)$ and within-task increments are small, choosing $Y$ initially large closes the induction including the large-$Y$ condition. These inequalities also give a finite-time bound on $Y_i$ above by $K(1+T_i)$.

Almost surely $Y_i\to\infty$. Otherwise $Z_i$, a nondecreasing accumulation plus an absolutely summable perturbation, would have a finite limit. On such a bounded path $L-F_1$ has a strictly positive minimum over the admissible compact portion by the strict inequality above for $w>0$ and $L>0$. Thus $\sum e_i I_i w_i^2$ is finite. By the martingale estimate in §3.3 so is $\sum e_i w_i^2$ almost surely on this event. Since $|\Delta w_i|\le K e_i$ and $\sum e_i=\infty$, this implies $w_i\to0$. Indeed each excursion from half a fixed positive magnitude to that magnitude costs a fixed positive exposure, and a final stay above half also contradicts summability. At $w=0$ the mean task drift of $w$ per unit $e_i$ is $(m-1)L\tanh u$, uniformly positive. It stays positive near zero. The centered increments again sum to a convergent series because before a flip decision all prompt responses up to orientation are functions of the known start parameters and the bit $I_i$. Summing this positive drift contradicts bounded $w$.

Finally the limiting mean drift in $w$ is
$$
 m\,\operatorname{sech}^2 w\,(A_*-\tanh w).
$$
Indeed across a task only the first observation on a flip has a negative oriented label. The difference from this drift is $O(1/Y_i)$ for the frozen-parameter average. The displayed function equals $-c(w)(w-w_*)$ with $c(w)$ bounded above and bounded away from zero on the compact interval by the mean value theorem. The scalar recursion argument of §3.3 gives $w_i\to w_*$. Dividing the summed $Z$ equation by $T_k$, using the weighted flip frequency and (13), gives (11). No recurrent weight was held fixed. In this example, increasing the input weight eventually makes the current context sign dominate the recurrent state.

## 8. Decision consequences and limits of generalization

Return to the original rewards. At each decision in a one-state controlled process choose an action $a\in\{-1,1\}$ and receive $r=a s_i$. Within a task the optimal action value is $\gamma d+a s_i$. The signed observation $ar$ is available under either action. Use it as the stored label coordinate. Estimate
$$
 \widehat Q(a)=\gamma d+(1-\gamma)a f
$$
and act greedily with a fixed tie action. The optimal continuation $d$ is known from the model class, even though the sign is unknown. Update on the experienced action by ordinary half-squared loss against $r+\gamma d$. With learning rate $\eta_j/(1-\gamma)^2$ the step on the underlying parameters is **exactly** the one in §1. Thus the controller receives only the chosen reward, yet the training process does not depend on which action was taken. This is control with a known continuation, not a claim about general exploration or learned bootstrap targets.

The attention decision eventually follows the majority sign at every non-tied buffer, because $v$ is eventually positive and the sign formula is exact even as its magnitude shrinks. At a tie the fixed tie action is wrong half the time under the two orientations. Conditional on a flip, of the $m$ pre-update phases the equivalent number of mistakes is $(n+1)/2$. For even $n$ this counts $n/2$ certain mistakes and half a tie. For odd $n$ there are $(n+1)/2$ strict mistakes. With no flip there are none. The flattened and register models eventually follow the latest sign, so only the first decision after a flip is wrong. Each mistake costs two, and the flip probability is $1/2$. This proves the expected per-step regrets in §1 in the limit of averaging over a task, and the almost sure time averages by the law of large numbers for pairs of successive iid signs. In evaluating a copied policy as stationary within its task, multiply these losses by $d$. Taking the limit of a predictor **before** applying the greedy map could give a different answer on mixed buffers.

There is no uniform extrapolation statement over arbitrary task shifts. For example, after a common past take two one-state tasks with actions safe and unknown. Safe pays zero, and unknown pays $+1$ or $-1$. With data only on safe, both laws give the same observations for every buffer size. The squared estimation risk for the unknown reward is at least one in one law by averaging the two squared errors. A stationary randomized policy choosing unknown with probability $p$ loses $d(1-p)$ or $dp$ respectively. Even full order cannot identify information absent from the data. This is a coverage obstruction distinct from the fully informative control example and from the slowdown in (9).

### 8.1 Relation to the empirical question

[Wang, Chandra and Zhang](https://arxiv.org/pdf/2503.20018v1#page=7) report behavior of specific architectures, tasks and optimizers. Their [Table 5](https://arxiv.org/pdf/2503.20018v1#page=14) uses six attention layers and a six-layer tanh RNN in policy evaluation. Their report includes lack of observed learning for the replay MLP and RNN on that experiment. Lack of initial learning and a decline in the ability to learn are different measurements. The any-depth order argument is applicable to their written attention architecture. Our training and shift-time theorems use a single attention layer. They establish a counterexample to the universal explanation, leaving the empirical behavior of the specific deeper models a separate matter.

Permutation invariance of attention without positions is standard, for example in [Lee et al.](https://proceedings.mlr.press/v97/lee19d.html). Bounded products of affine projections are classical, see [Meshulam](https://doi.org/10.1016/0012-365X(95)00055-2). We supplied the elementary version needed here. [Jeong et al.](https://proceedings.neurips.cc/paper_files/paper/2023/file/d72ae75abaa70a3b19c5d4f436c680d1-Paper-Conference.pdf) study cyclic forgetting for linear systems. [Ahn et al.](https://arxiv.org/pdf/2306.00297v2) study the learning of in-context algorithms in linear transformers. [Bai et al.](https://arxiv.org/pdf/2306.04637v2) give constructions and pretraining guarantees. [Vasudeva, Deora and Thrampoulidis](https://arxiv.org/pdf/2402.05738) study gradient-based attention sparsification in classification. [Wang et al.](https://arxiv.org/pdf/2612.16519) distinguish shifts in passive and reactive environments in an empirical study of adaptation without parameter updates. Here the focus is the coupled, sequentially trained predictor, the FIFO scoring order and the later cost of moving away from the rule it learned.

## 9. The exact error at a given amount of change

The optimizer might use its weights as memory. How much must the prediction function move to beat the order obstruction? Here we allow even an optimizer with foreknowledge of the task stream. The cost is charged on **all steps**, including steps between switches.

Take an arbitrary finite sequence of task signs after an initial task filling the buffer. Write $F$ for the number of flips, including a flip away from that initial sign. Let $g_j$ be the function used on the new buffer after update $j$. In this section we optimize over paths of functions, with the initial choice free. Put
$$
 V(g)=\sum_{j=1}^{N-1}\max_{x\in\{-1,1\}^n}
             |g_{j+1}(x)-g_j(x)| .
$$
Here $N$ counts all scored transitions after initialization. Loss is the **sum** of post-update square errors. Call a rule odd if $g(-x)=-g(x)$. Let $\iota$ be one if $n$ is even and zero otherwise. For budget $b\ge0$ the two minima are

| Allowed functions with $V(g)\le b$ | Minimum loss |
| --- | ---: |
| All order-blind functions | $(n-1)L_F(b)$ |
| All odd order-blind functions | $\lfloor(n-1)/2\rfloor L_{2F}(b)+\iota Fd^2$ |

The second line also gives the minimum over **the paper's residual attention stacks with row normalization**, allowing depth $\lceil n/2\rceil$ and arbitrary changes of the weights. For lesser depth it is still a lower bound. Zero loss with odd $n$ and $F>0$ requires and suffices to have budget $2d(2F-1)$ or larger. With even $n$ a nonzero loss is compulsory for an odd rule at a flip even at unlimited budget. The corresponding threshold without oddness is $2d(F-1)$ for $F>0$.

### 9.1 A one-dimensional calculation

$L_r(b)$ denotes minimum squared distance to the alternating vector $(d,-d,d,\ldots)$ of length $r$, under the constraint $\sum_{i<r}|z_i-z_{i+1}|\le b$. Set $L_0=L_1=0$. For $r\ge2$ the following formulas include both changes of regime.

* When $0\le b\le d$, take both endpoints in the target signs, of magnitude $a$. Put the entire interior at $c$. For even $r$ use $a=b/2,\ c=0$. For odd $r$ use $c=(d-b)/r,\ a=c+b/2$. The loss is
$$
       L_r(b)=2(d-a)^2+(r-2)(d^2+c^2)+2dc .
$$
* When $d\le b\le2d(r-1)$, put $\nu=(2d(r-1)-b)/(4r-6)$. Use the target signs with endpoint magnitudes $d-\nu$ and interior magnitudes $d-2\nu$. Then
$$
                      L_r(b)=(4r-6)\nu^2 .
$$
* For $b\ge2d(r-1)$ take the target itself, giving zero loss.

Here is a direct certificate, using the usual dual variables of [one-dimensional total variation denoising](https://lcondat.github.io/publis/Condat-fast_TV-SPL-2013.pdf). Write $y$ for the target, $z$ for the proposed fit and $u_i=\sum_{j\le i}(y_j-z_j)$. In the first case set $\nu=d-a$. We have $u_r=0$ and $|u_i|\le\nu$ for all $i<r$. For small budgets these prefixes are $\nu-(i-1)c$ at odd indices and $\nu-d-(i-1)c$ at even indices. For odd $r$ the latter descend to $-\nu$, and for even $r$ they equal $-b/2$. Only the edge differences at the endpoints can be nonzero. At larger budgets the prefixes alternate exactly between $\nu$ and $-\nu$. In either case
$$
 \sum_{i<r}u_i(z_i-z_{i+1})=\nu b .
$$
This includes $r=2$, which has a single edge. Indeed variation in the second regime is $2(d-\nu)+2(r-2)(d-2\nu)=b$. Therefore every feasible $w$ satisfies
$$
 \langle y-z,w-z\rangle=\sum_{i<r}u_i
 [(w_i-w_{i+1})-(z_i-z_{i+1})]\le0.
$$
Expansion of the two squares proves optimality and uniqueness. Negating all targets negates the fit.

### 9.2 Reduction to the scalar problem

At each flip every mixed bag, indexed by the number $p$ of positive signs, appears exactly once. On successive visits to any one bag the targets alternate. Total variation along a subsequence at one bag is at most $V(g)$ by the triangle inequality. This proves the first lower bound. Set homogeneous answers to their exact values forever. Use the same fitted coordinate on every mixed bag throughout each flip, with the sign of the first target taken into account. Hold the answer between flips. The cost is exactly the scalar variation, proving joint attainability.

For an odd rule the value at the balanced bag must be zero. Consider any complementary mixed pair $p,n-p$ with $1\le p<n/2$. Track the predicted value on the **positive-majority** bag. The loss evaluated at the other bag is the loss on this coordinate with negated target. During a flip the old sign has the majority first and the new sign has it second, independent of the orientation. Thus at the two visits, in chronological order, the effective targets on the positive-majority coordinate are always $-d,+d$. The same coordinate now faces $2F$ alternating targets. To attain all lower bounds together, use the corresponding scalar fit on every mixed positive-majority bag, its negative on the other side and zero at a balance. Use one fitted coordinate throughout the first half of the mixed phases and the next throughout the second half. A tied phase can hold the previous function. As before, keep homogeneous predictions exact. All distances between successive functions are precisely the distances between successive scalar values, allowing repetitions. These constructions are benchmarks for movement, with no assertion that a gradient update implements the selected changes.

Consequently if $F\to\infty$ and $b/(4dF)\to\beta\ge0$, the best odd loss per flip tends to
$$
           d^2\big[\iota+(n-1-\iota)(1-\beta)_+^2\big].
                                                               \tag{12}
$$
In particular, at positive limiting flip density every sublinear amount of movement costs at least $(n-1)d^2$ per flip asymptotically. This applies to arbitrary data-dependent weight paths. For example, bounded weights trained by the indicated attention SGD in a fixed finite network at vanishing step sizes give sublinear movement here by boundedness of the derivatives on compact sets. Convergence to any specific parameter vector is unnecessary.

### 9.3 Realization with the original single-head layers

At every depth the architecture is odd. Simultaneous sign reversal leaves the bilinear scores unchanged, and it negates the residual and values. Section 2 also proves order blindness. To prove the matching inclusion we use the written row convention. Even with just **one** state coordinate available in addition to the reward coordinate, the whole odd space on full sign buffers is attainable.

Let $r$ denote the row extracting reward minus the first feature, and let $w$ be the column with 1 in both of those positions and zero elsewhere. Initially $rZ$ is the reward sequence with a blank query. Use key row $r$, query row $(\log t)r$ and value matrix $vwr$. Since $rw=0$, after the residual update $rZ$ is **identical on every token**. Hence successive layers simply add $v B_p(t)$ to the reward at the query. Each layer may have its own scalar $v,t$.

Write $l=n-p$. Putting the two fractions of §3.1 together gives
$$
 B_p(t)=\frac{p-l}{1+nt}\frac{1}{1+x_p s(t)},\qquad
 x_p=pl,\qquad s(t)=\frac{(1-t^2)^2}{t(n+t)(1+nt)}.
$$
For $p>n/2$ the $D=\lceil n/2\rceil$ numbers $x_p$ are distinct. Choose $D$ distinct $0<t_j<1$. Their $s_j=s(t_j)$ are positive and distinct by strict monotonicity. The square matrix with entries $1/(1+x_p s_j)$ is invertible. A vanishing linear combination, multiplied by $\prod_j(1+x s_j)$, gives a polynomial of degree at most $D-1$ vanishing at $D$ distinct points. Evaluating the resulting zero polynomial at $-1/s_j$ kills all terms except the one with index $j$, forcing that coefficient to vanish. The two exterior factors in $B_p$ are nonzero row and column scalings. Thus with fixed key and query matrices we can choose the value coefficients for **any** prescribed odd response vector. This proves the asserted attainability including the exact movement cost, in prediction space. The proof uses no readout layer or extra tokens.

## 10. A sharp pathwise comparison with actual training

We can also do away with independence for the trained ReLU comparator. Keep one detector per prompt as in §4, starting with zero readouts. Continue to update **both** layers with the same steps, with $1/2<a<1$. Let $N$ be the number of scored transitions, a multiple of $m$, following one full warm-up task that is itself used for training. Let $F$ be the number of sign flips as in §9 and $E_N$ the sum of post-update MSVEs. Set $L=m-n+1$. Uniformly over all streams, for a constant $K$ depending only on the problem, initialization and schedule,
$$
 \frac{F^2}{N-(n-1)F}-K N^a
 \ \le\ \frac{E_N}{4d^2}\ \le\
 \frac{F}{L}+K N^a .                                          \tag{13}
$$
For **each** limiting flip rate $\rho=\lim F/N\in[0,1/m]$, both endpoints after division by $N$ are sharp. They can be attained as limits along single infinite streams.

In particular, for $(n-1)(m-n+1)>4$ and any positive limiting flip rate, the **limsup** of average error for the trained flattened learner lies strictly below the **liminf** of average error for every odd order-blind predictor with sublinear movement. This applies to any depth of the written attention architecture. At the equality boundary, an always-flipping sequence asymptotically ties the ReLU learner with the best sublinearly moving odd rule. When the inequality reverses, that same path gives a strict advantage to the optimal stationary odd rule. These last comparisons allow the best choice of weights for the odd rule. They do not assume SGD attains it.

### 10.1 Two identities for the training path

Fix a full ordered prompt $x$ and let $s$ be its latest sign. Use $p,b,u,c_0$ from (8), now with one active neuron. Set
$$
 z=\frac{d-sp}{2d},\quad D=b^2-c_0u^2,\quad
 A(z,D)=\sqrt{D^2+4c_0d^2(1-2z)^2}=b^2+c_0u^2 .
$$
These are states of this detector immediately **before** a training step on $x$. It is unchanged at steps on other inputs. Section 4 gives $0\le z\le1$ and $B^2/2\le D\le B^2$ pathwise. Write $I$ for the indicator that the training target has sign opposite to $s$. Exactly one such mistake in the newest-sign rule occurs per flip, on the homogeneous pre-update prompt. On every visit,
$$
 z^+-z=\eta A(z,D)(I-z)+O(\eta^2),\qquad D^+-D=O(\eta^2).
$$
For $h(z)=1$ or $h(z)=z$ use the bounded potential
$$
 P_h(z,D)=\int_0^z h(v)/A(v,D)\,dv .
$$
The first two derivatives are bounded on the indicated rectangle. Taylor expansion gives $\Delta P_h=\eta h(z)(I-z)+O(\eta^2)$. This choice absorbs the effect of simultaneous hidden-layer learning. Sum $\Delta P_h/\eta$ over visits to this prompt. By summation by parts against the increasing reciprocal steps this is $O(N^a)$ including the two boundary terms. Summing the remainders costs $O(N^{1-a})$. Apply the argument to each of the $2n$ prompts. Subscripts below refer to the particular prompt visited at that step. Thus
$$
 \sum_{j=1}^N z_j=F+O(N^a),\qquad
 \sum_{j=1}^N z_j^2=\sum_{j=1}^N I_j z_j+O(N^a).             \tag{14}
$$
Both statements hold separately for each prompt with its own visits and count of mistakes. The score on the updated buffer is exactly $4d^2$ times the squared $z$ for the **next** step's old prompt, since the new reward determines its latest sign. Shifting the sum costs at most one normalized summand. This is why (14) concerns $E_N$, despite being proved with pre-update states.

### 10.2 Bounds and sharpness

Exactly $N-(n-1)F\ge N/m$ old prompts are homogeneous. The sum of $z$ over them is $F+O(N^a)$, so Cauchy–Schwarz gives the lower bound, using $F\le N-(n-1)F$. For the upper bound, group each mistake with the preceding $L-1$ visits to its homogeneous prompt. Indeed the departing sign appeared for at least $m$ consecutive transitions. After the first $n$ transitions it supplied at least $m-n$ clean homogeneous pre-update visits before the mistake. The groups are disjoint and lie in the horizon except possibly the first. Within a group the change of $z$ is bounded by a constant times the sum of its steps. Consequently
$$
 \sum I_j z_j \le L^{-1}\sum z_j + O(1+N^{1-a}).
$$
This and (14) prove (13).

For lower sharpness at $\rho>0$ set $q=1/(m\rho)\ge1$. Take alternating runs of plus and minus tasks. In pair number $i\ge1$ give each of the two runs $\lfloor iq\rfloor-\lfloor(i-1)q\rfloor$ tasks. Start after a negative warm-up. At either homogeneous prompt the number of visits in a completed run of $r$ tasks, including the departing mistake, is $mr-n+1$. Therefore throughout the sequence of visits at that prompt the partial sums of $I-\mu$ are bounded, with
$$
                 \mu=1/(mq-n+1)=\rho/(1-(n-1)\rho).
$$
Indeed over $k$ complete runs the count is $k$ out of $m\lfloor kq\rfloor-(n-1)k$ and any partial run has bounded length. Summation by parts, using $\sum|\Delta z|=O(N^{1-a})$ per prompt, gives $\sum I_j z_j=\mu F+O(N^a)$ by (14). This attains the limiting lower endpoint. Zero rate is immediate from (13).

For upper sharpness put $\theta=m\rho$. Concatenate cycles of $\lceil i^q\rceil$ tasks, now choosing $q>a/(1-a)$. In each cycle alternate signs on the first $\lfloor\theta\lceil i^q\rceil\rfloor$ tasks and use a constant sign on the rest. The current cycle is $o(N)$ and the number of cycles met is $O(N^{1/(q+1)})=o(N^{1-a})$. Hence the flip rate converges to $\rho$. On constant pieces the total $\sum z_j$ is $o(N)$ by the first identity of (14) applied separately, with cost at most $O(N^a)$ per piece using the final reciprocal step. On alternating pieces the homogeneous visits are exhausted by the length-$L$ mistake groups except for boundedly many endpoints per piece. Within-group variation costs $O(N^{1-a})$ in total. Mixed visits contribute $O(N^a)$ to $\sum z_j$ on the full path by (14). We get $\sum I_j z_j=F/L+o(N)$, proving the other sharpness assertion.

For example, iid fair signs have limiting rate $1/(2m)$. The corresponding lower endpoint multiplied by $4d^2$ is $2d^2/(mH)$, exactly the trained error in §1. Randomness is one way of achieving the favorable endpoint at that rate. The bounded-discrepancy construction above is another.
