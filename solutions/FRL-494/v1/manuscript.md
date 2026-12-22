# Does the behavior cloning bound survive a fresh policy draw at every step?

**No.** The exponential-weights version of WARM-STAGGER can lose a constant fraction of the return when the conjectured error bound tends to zero. The counterexample has a deterministic optimal expert, binary actions and a stationary transition rule. The failure holds for every training history.

We answer the [question in Section 4.1 of Li and Zhang](https://arxiv.org/pdf/2412.07057v3#page=7) for the [algorithm in FRL-494](../../../questions/FRL-494/v1). Theorem 6 uses the logarithm of the size of the class obtained by choosing a base policy separately at each stage. The proposed improvement replaces this logarithm by that of the original class. Our result leaves their theorem intact.

Sections 1 and 2 give the counterexample and a comparison using exactly the same learned weights. The [Lean certificate](review/scope.md) checks their finite recursions and inequalities. Sections 3 to 6 are written arguments. They predict the learning curve on this game and give matching worst-case bounds up to universal constants when the interactive budget is at most the offline budget.

## 1. The two levels of randomization

Write $N=N_{\rm off}$ for the number of expert trajectories and $K=N_{\rm int}$ for the number of interactive rounds. The class has size $B$ and contains a deterministic expert. Returns over $H$ steps lie in $[0,R]$. Let $J$ average over the randomness of an evaluation episode. With probability at least $1-\delta$ over training, the conjectured offline guarantee would give
$$
 J(\pi^E)-J(\widehat\pi)\le C R \frac{\log(B/\delta)}{N}
$$
for a universal constant $C$. Logs are natural.

The learner keeps policies assigning probability one to all demonstrated actions and starts them at equal weights. Each round uses a fresh rollout. At each step it samples a policy independently from the current weights and takes its action. It asks for one expert action at a uniformly chosen time of the rollout. It multiplies each weight by the likelihood of that expert action at the visited state, then renormalizes.

At deployment, the learner first draws a round uniformly from the $K$ rounds. It uses that round's **pre-update** weights throughout the episode. Those fixed weights still generate a fresh policy index at each step. Conditional on training, $J(\widehat\pi)$ is the average of the $K$ round values. We will bound every one of them.

## 2. A room for each alternative

**Theorem 1.** For each integer $n\ge 1$ there is an instance with
$$
 N=K=n,\qquad H=8n,\qquad B=4n+1,\qquad R=1
$$
on which every training history gives $J(\pi^E)-J(\widehat\pi)\ge 1/4$. If deployment draws a single policy for the whole episode from the very same round weights, the gap is at most $1/(4n)$.

**Construction.** Start uniformly in one of $4n$ rooms. A safe action earns $1/H$ and keeps the player in that room. The other action pays zero and enters a dead state. Both actions there pay zero and leave the player dead. All trajectories earn between zero and one. The expert always chooses safe and earns one from every start in the initial distribution. Any loss from a single deviation followed by expert actions is bounded by one.

Besides the expert, put one specialist for each room in the class. Here a specialist is safe everywhere except in its own room, where it fails. These $4n+1$ policies are distinct and stationary. [Foster, Block and Misra](https://arxiv.org/pdf/2407.15007v2#page=59) use the same policy pattern with different dynamics and feedback. See the [prior-work comparison](review/literature.md) for other ingredients.

**Counting survivors.** Each expert demonstration repeats one room and removes exactly its specialist from the original class. Multiple demonstrations may repeat a room. Every interactive label removes at most one further policy. A label at the dead state removes none. A deterministic policy's likelihood is zero or one, so the weights remain uniform on the survivors. The expert always survives. The number $j$ of surviving specialists satisfies $2n\le j\le 4n$ before every update and even after the last. This argument permits arbitrary sequences of rooms and queried states, so it covers the required random protocol.

**Repeated draws.** Fix such a round. In a room whose specialist survives, the chance to stay alive for one more step is $u=j/(j+1)$. With unit rewards before dividing by $H$, the expected number of safe moves with $t$ steps remaining satisfies
$$
 V_0=0,\qquad V_{t+1}=u(1+V_t).
$$
Induction gives $V_t\le j$ since $u(1+j)=j$. Expected return on each of these rooms is at most $j/H\le 1/2$. Their initial mass is $j/(4n)\ge1/2$. Every other room pays at most one. The gap is at least $1/4$ for the round and hence for the output.

**Single draw.** Hold the chosen policy for the episode. Each specialist loses just $1/(4n)$ in expectation over the initial room. The expert loses zero. The same upper bound holds for any mixture of these episode values. The data, round choice and weights have all stayed fixed.

**Strict contradiction.** Take $\delta=1/2$ and any $C\ge0$. Choose an integer $k>32C$ and let $n=k^2$. Then
$$
 \log(2(4k^2+1))\le 2\log(4k)\le 8k.
$$
The proposed upper bound is at most $8C/k<1/4$. Its failure probability is one. We can take $k$ arbitrarily large. This disproves the proposed sharpening even with equal, growing budgets.

## 3. Predicting the error after each label

The same game admits an exact learning curve for any number $m$ of rooms, horizon $H$ and budgets $N,K$. Keep one specialist per room and the reward $1/H$ for each safe step. Only the number $j$ of surviving specialists matters. Write $u_j=j/(j+1)$. From a fixed pool of size $j+1$, a fresh start is exposed to a surviving specialist with probability $j/m$. Conditional on exposure, the player receives the reward at step $t$ exactly when the first $t$ draws avoid that specialist.

Divide deployment into $b$ fixed nonempty consecutive blocks of equal length, where $b$ divides $H$. Hold each sampled policy for its entire block and resample independently at block boundaries. Training still uses the original stepwise rule. The expected loss from this pool is
$$
 g_b(j)=\frac jm \left(1-\frac1b\sum_{a=1}^b u_j^a\right)
       =\frac jm \left(1-\frac jb (1-u_j^b)\right).
$$
For $j>0$ this increases strictly with $b$ along the allowed choices, since it subtracts the mean of a strictly decreasing sequence. The two extreme schedules give $g_1(j)=j/[m(j+1)]$ and $g_H(j)$.

An offline demonstration reduces $j$ by one with probability $j/m$. An interactive rollout reduces it by one with probability
$$
 r(j)=\frac jm\frac1H\sum_{t=1}^{H}u_j^{t-1}
     =\frac jm\frac{j+1}{H}(1-u_j^H).
$$
Here the queried state must be live **before** taking the action. The label can eliminate a specialist even if that very action kills the player. A late query in a dead state has no effect.

Let $T_f$ take a mass distribution $p$ on counts to the next distribution when the elimination probability is $f(j)$. Its component at $j$ is
$$
 (T_f p)_j=(1-f(j))p_j+f(j+1)p_{j+1},
$$
with the incoming term zero at $m$. Start from a point mass at $m$ and apply $T_f$ with $f(j)=j/m$ a total of $N$ times, obtaining $p^{(0)}$. The training-averaged loss is exactly
$$
 \frac1K\sum_{a=0}^{K-1}\sum_{j=0}^{m} (T_r^a p^{(0)})_j\, g_b(j).
$$
The summation begins at zero because deployment uses pre-update weights. The following percentages come from this finite recursion, rounded to two decimals. All rows use $H=16$.

| Rooms | Demonstrations | Interactive rounds | Draw once | Four blocks | Every step |
| --- | --- | --- | --- | --- | --- |
| 8 | 2 | 2 | 10.70% | 23.16% | 49.03% |
| 8 | 2 | 8 | 10.43% | 22.12% | 44.67% |
| 8 | 8 | 2 | 8.89% | 16.90% | 27.59% |
| 16 | 2 | 2 | 5.83% | 13.61% | 36.12% |
| 16 | 8 | 2 | 5.64% | 12.80% | 30.98% |

A demonstration always labels a live state, while an interactive label can come too late. With two interactive rounds and two demonstrations, doubling the rooms lowers the loss for the original algorithm. With eight demonstrations, the same change raises it. The table makes predictions for this game alone.

## 4. What can replace the conjectured logarithm?

We now allow any instance in the question. Let $m=B-1$ count the alternatives to the expert. For $m=0$ the gap is zero. Take $m\ge1$. Let $b$ be the number of independent policy draws in deployment, with any fixed partition into $b$ nonempty consecutive blocks. Use the same weights within a round and retain the original training procedure. The case $b=H$ is precisely the question. Define
$$
 h=\min\{b,m\},\quad A=h\log(e m/h),\quad L=\log(1/\delta),
 \qquad F=\min\{1,(A+L)/N\}.
$$
For a fixed class size, horizon, block partition, training budgets and confidence level, write $Q$ for the supremum over admissible instances of the upper quantile of the normalized gap $Z=(J(\pi^E)-J(\widehat\pi))/R$. More precisely, for each instance take the infimum of $z$ such that $\Pr(Z\le z)\ge 1-\delta$, then take the supremum. The random variable here depends on training. Evaluation randomness is integrated out. This concerns a fixed learner and deployment rule.

**Theorem 2.** For all positive $H,N,K$, $1\le b\le H$ and $0<\delta<1$, we have $Q\le F$. If $K\le N$ and $0<\delta\le1/16$, then
$$
 F/256\le Q\le F.
$$
In particular, even allowing any positive interactive budget in a uniform offline guarantee, the upper bound has the right order because $K=N$ already forces the lower bound. For a specified budget $K>N$ we make no matching lower-bound claim.

### An upper bound from distinct indices

For a set $S$ of at most $h$ alternatives, call an expert trajectory bad for $S$ when some member assigns probability less than one to some expert action along it. Let $p_S$ be the probability of this event for a fresh expert trajectory. The chance that **every** member of $S$ survives all $N$ demonstrations is $(1-p_S)^N$. This uses independence across demonstrations only. There are
$$
 D=\sum_{a=0}^h {m\choose a}\le (e m/h)^h
$$
such sets. Indeed, putting $x=h/m\le1$ gives $x^h D\le(1+x)^m\le e^h$. A union bound shows that, with probability at least $1-\delta$, each entirely surviving set has $p_S\le(\log D+L)/N$.

On this event fix any ensuing training history. The support of every round is contained in the offline survivors. Before drawing the fresh environment randomness, sample the round and its whole tuple of block indices. Its distinct nonexpert indices form one such $S$, however often an index repeats. Couple evaluation with an expert trajectory using shared starts and the same transitions and rewards as long as actions agree. On trajectories good for $S$, each prescribed policy takes the expert action with probability one at every visited state. Induction gives identical returns. On bad trajectories the shortfall is at most $R$.

Averaging over the tuple and round proves the upper bound. Order and multiplicity may affect a tuple's return. They drop out of this bound because the event covering **all** possible discrepancies uses just its set of indices. Stochastic alternatives are allowed. The proof uses the exact probability-one filter and the independence of the sampled tuple from evaluation randomness.

## 5. A matching family of lower bounds

**The contribution of the class and the number of draws.** Use $m$ specialists. Each episode starts with a fresh subset $S$ of the specialists, including each independently with probability
$$
 q=\frac1{16}\min\left\{\frac1h,\frac{\log(e m/h)}{N}\right\}.
$$
The state records this subset and the current step while the player is alive. A mistake enters a single dead state. Safe actions advance the clock, keeping $S$ fixed, and pay one only on reaching the end safely. All other rewards are zero. After the last decision the state can go to the dead state. Recording the step in the state makes the transition and reward laws stationary. The state space is finite.

The expert is always safe. Specialist $i$ makes a mistake at a live state exactly if $i\in S$. All policies agree at the dead state. They are distinct since singleton subsets have positive probability. The expert earns one, $R=1$, and the gap equals the probability of any mistake.

Pre-sample the $N+K$ independent initial subsets for training. This does not affect conditional rollout laws. Let $M$ count the specialists absent from all those subsets. These specialists survive every round, even if every query is made while the player is alive. Independence across both episodes and specialists gives
$$
 M\sim{\rm Binomial}(m,(1-q)^{N+K}).
$$
For $0\le x\le1/2$, $\log(1-x)\ge-2x$ by integrating the derivative. Since $K\le N$, the mean $\mu$ satisfies
$$
 \mu\ge m e^{-4Nq}\ge m(h/(em))^{1/4}
       \ge e^{-1/4}h\ge 3h/4.
$$
As $\mathbb E M^2\le\mu^2+\mu$, Cauchy–Schwarz on the event $M\ge\mu/2$ gives
$$
 \Pr(M\ge\mu/2)\ge\frac{\mu^2}{4\mathbb E M^2}
 \ge\frac{\mu}{4(1+\mu)}\ge\frac3{28}.
$$
Indeed, the contribution to the mean from the complementary event is at most $\mu/2$.

On this event each round still has $j\ge3h/8$ specialists and the expert at equal weights. Conditional on such a round, let $D_b$ be the number of distinct specialists in the $b$ independent deployment draws, pre-sampled even if the player dies. Then $D_b\le h$ and
$$
 \mathbb E D_b
 =j\left(1-\left(\frac{j}{j+1}\right)^b\right)
 \ge\frac{jb}{j+b}\ge\frac h4.
$$
The first inequality uses $(1+1/j)^b\ge1+b/j$. For the second, $1/j+1/b\le 8/(3h)+1/h<4/h$.

Given these draws, the player fails exactly when the fresh initial subset contains one of the selected specialists. Each block is nonempty. Consequently the conditional probability of failure, averaged over the fresh subset, is
$$
 1-(1-q)^{D_b}\ge 1-e^{-q D_b}\ge qD_b/2.
$$
The last step follows from $1-e^{-z}\ge z/(1+z)$ and $qD_b\le1/16$. Averaging over draws gives a gap of at least $qh/8=\min\{1,A/N\}/128$ in every round. The training event has probability greater than $\delta$, so this lower bound holds for the specified quantile.

**The confidence contribution.** On a second instance a single rare starting branch has mass
$$
 v=\min\{1/4,L/(8N)\}.
$$
All specialists fail there and are safe on the ordinary branch. The expert is always safe. Keep the same terminal reward and add unreachable marker states where different specialists take different patterns of actions, for example one private marker per specialist. These states keep the policy class of size $m+1$ without changing the observed process.

The chance the rare branch never appears in training is at least
$$
 (1-v)^{N+K}\ge e^{-4Nv}\ge\sqrt{\delta}>\delta.
$$
Then every round retains all $m+1$ policies uniformly. In the rare branch the first draw fails with probability $m/(m+1)\ge1/2$. This gives a gap at least $v/2\ge\min\{1,L/N\}/16$.

A supremum over instances is at least the larger of the two lower bounds. Since $\min\{1,A/N\}+\min\{1,L/N\}\ge F$, we obtain $Q\ge F/256$.

## 6. Interpretation and limits

Choosing a new policy at every decision can expose a learner to many distinct mistakes on a single trajectory. The room example isolates this effect with fixed data and weights. The worst-case result quantifies how the number of independent draws interacts with the number of available alternatives. One draw costs order $\log(e m)$ in the class term. Once the number of draws reaches $m$, the term saturates at $m$.

The lower bound concerns the specific deployment and filtering rules. A different learner could select one consistent policy. A long rollout with a fixed policy can also be easy. The sharp-rate construction uses a potentially exponential state space, while the counterexample uses only $4n+1$ states. Bounds for smaller structured state spaces, different filtering thresholds and arbitrarily large fixed interactive budgets require separate analysis.
