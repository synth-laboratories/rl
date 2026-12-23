# The clean cost of an evaluator with a sliding memory

How many observations does a learner need before a recent choice becomes informative? In the Gaussian model of FRL-572, put
$$
b=\max\{\Delta^{-2},(M/\Delta)^{2/3}\},\qquad
L_* = 1+\log_+\!\frac{T}{Kb},\qquad
q_* = \max\left\{\frac{L_*}{\Delta^2},
              \left(\frac{M^2 L_*}{\Delta^2}\right)^{1/3}\right\}.
$$
Here $\log_+(x)=\max(0,\log x)$. The minimax expected clean pseudo-regret is within universal constant factors of
$$
\Delta\min\{T,K q_*\}.
$$
This specifies the logarithm as well. Under almost uninformative early feedback the price per arm can be of order $M^{2/3}\Delta^{1/3}L_*^{1/3}$ in regret. It does not require paying a full window for every arm.

This specializes a finite-memory direction from Faw, Caramanis and Hoffmann. The benchmark scores the stationary means. The observation model resembles that in work on congestion bandits by Awasthi et al., which scores performance under congestion. The lower-bound family below follows the Gaussian alternatives in Lattimore's Theorem 19 up to a common shift. The new issue here is how the observation history changes the amount of information per pull. We stop observations before the limit is exceeded to handle this dependence.

## A more general calculation

Use $K,T\ge 2$, $1\le M\le T$, $0<\Delta\le1/4$ and an arbitrary known nondecreasing function $g:\{0,\ldots,M\}\to[0,1]$ with $g(M)>0$. Denote by $c_t(i)$ the number of occurrences of arm $i$ in the preceding $M$ actions, excluding the current decision and including the supplied history. On choosing $A_t=i$ the only observation is
$$
Y_t=\mu_i g(c_t(i))+Z_t,
$$
where the $Z_t$ are independent standard normals independent of the initial conditions and policy randomization. The means lie in $[0,1]$, the best arm is unique, and all other gaps lie in $[\Delta,2\Delta]$. All model inputs other than the means are known. Optimize over all nonanticipating randomized policies. Take the supremum over means and all initial histories, revealed to the learner without associated observations. Write $V$ for the minimax expected sum of the clean gaps.

Define the information in a run of $n$ pulls beginning with an empty window for that arm, multiplied by $\Delta^2$,
$$
F(n)=\Delta^2\sum_{i=0}^{n-1}g(\min\{i,M\})^2,\qquad
q(z)=\min\{n\ge1:F(n)\ge z\}.
$$
$F(0)=0$ and $q(z)$ is finite for $z>0$. Set $n_0=q(1)$, $L=1+\log_+(T/(K n_0))$ and $q=q(L)$, using $q$ also as a scalar in the rest of the proof. Then
$$
\frac{\Delta}{256}\min(T,Kq)\ \le V\le\ 98\Delta\min(T,Kq).
$$

There are two uses of the same information curve. In a consecutive block the multiplier on its $(i+1)$st observation is at least $g(\min(i,M))$ for any incoming history. On the $(i+1)$st pull of an arm absent from the initial history, even an adaptive policy can have multiplier at most $g(\min(i,M))$. The curve is superadditive since its increments are nondecreasing.

## Upper bound without a union penalty in the number of arms

Run a knockout tournament. At stage $s=1,2,\ldots$ pair the surviving arms in index order, with a bye for a possible last unpaired arm. Sample each paired arm in its own consecutive block of $n_s=4(s+1)q$ pulls. Fix the action list of the entire stage before seeing its observations. For each participating arm form
$$
\widehat\mu=\frac{\sum_{\rm block} g(c_t)Y_t}{\sum_{\rm block}g(c_t)^2}.
$$
Advance the arm with the higher estimate in each pair. When one remains play it for the rest of the horizon. A horizon ending inside a stage simply truncates that action list.

Conditional on the full history at the start of the stage, all multipliers in its action list are fixed. Each estimate has independent Gaussian error with variance at most $\Delta^2/F(n_s)$. If the best arm is playing, the error in its difference from its opponent has variance at most $2\Delta^2/F(n_s)$, with true lead at least $\Delta$. The probability of losing is at most
$$
\exp(-F(n_s)/4)\le\exp(-(s+1)L).
$$
Here a difference of errors is a linear combination of fresh independent normal variables. The exponential inequality follows by applying Markov’s inequality to the exponential of this centered variable, with parameter equal to the lead divided by the variance. Byes cannot eliminate the best arm. Integrating these conditional bounds and summing over the first losses of the best arm gives at most $e^{-L}/(e^L-1)\le e^{-L}$ for losing it in a completed tournament. The tournament can be simulated beyond the horizon for this comparison.

Before stage $s$ there are $\lceil K/2^{s-1}\rceil$ survivors. At any nontrivial stage this is at most $2K/2^{s-1}$. The whole tournament takes at most $48Kq$ pulls, since $\sum_{s\ge1}(s+1)2^{1-s}=6$. Each costs at most $2\Delta$. The expected exploitation cost is at most $2\Delta T e^{-L}\le2\Delta K n_0\le 2\Delta Kq$. This gives the stated upper bound combined with the trivial $2\Delta T$ cap. Both estimates hold under every starting history.

## Lower bound using a truncated experiment

Start with $M$ copies of arm one. In model zero use $\mu_1=1/2$ and every other mean $1/2-\Delta$. In model $j>1$ change just $\mu_j$ to $1/2+\Delta$. All these models belong to the class, including the model where the old best is now second best. Let $r$ be the largest expected regret of a fixed policy on the family, divided by $\Delta$. The first action is chosen with the same law in every model.

Let $N_j$ be the total number of pulls of $j$. In model zero pick $j>1$ with $\mathbb E_0N_j\le r/(K-1)$. In its alternative model $\mathbb E_j(T-N_j)\le r$. Suppose for contradiction $r<\min(T,Kq)/256$. Put
$$
m=\min\{\lfloor q/16\rfloor,\lfloor T/2\rfloor\},\qquad E=\{N_j\le m\}.
$$
Markov's inequality gives $P_0(E)\ge1/2$. Indeed $P_0(E^c)\le r/((K-1)(m+1))$, and the latter is at most the maximum of $16r/((K-1)q)$ and $2r/((K-1)T)$, below $1/8$. In model $j$, $P_j(E)\le 2r/T$.

Stop the transcript after recording the choice of pull number $m+1$ of arm $j$ but **before** its observation, or at the horizon if that choice never occurs. Record which occurred. This handles a crossing on the final action too. The event $E$ is measurable in this transcript. The action kernels given a common past agree, and a recorded $j$ observation with multiplier $w$ has one-step relative entropy $2\Delta^2 w^2$. The chain rule for relative entropy applied to the padded stopped transcript bounds its total relative entropy from model zero to model $j$ by $2F(m)$. This is a pathwise bound on the sum of conditional divergences, not a substitution of a mean sample size into a nonlinear function. As $15m<q$, superadditivity gives $15F(m)\le F(15m)<L$. The bound includes $m=0$.

Here is a direct lower estimate for the divergence $D$ of the stopped laws $P_0,P_j$. Let $U$ denote the logarithm of the density of $P_0$ relative to $P_j$. The laws are mutually absolutely continuous. Both use the same action kernels, and the Gaussian densities are everywhere positive. The likelihood ratio is a product of the ratios of the recorded observation densities. Its logarithm is integrable because at most $T$ observations are taken and the conditional Gaussian shifts are bounded. Taking conditional expectations of the terms in this sum justifies the chain calculation above, including for randomized decisions.

Set $a=P_0(E)$, $b'=P_j(E)$ and $s=\log4+(L-1)/2$. Apply $x+1\le e^x$ to $x=s\mathbf 1_E-U$ and integrate under $P_0$. The integral of $e^{-U}$ is one, and the integral of $e^{-U}\mathbf 1_E$ is $b'$. Thus
$$
D\ge sa-(e^s-1)b'.
$$

By superadditivity, $q\le\lceil L\rceil n_0\le (1+L)n_0\le2e^{(L-1)/2}n_0$. Therefore
$$
e^{(L-1)/2}\min(T,Kq)\le 2T.
$$
For $L=1$ this follows from the cap. Otherwise use $T/(Kn_0)=e^{L-1}$. By the assumed regret bound,
$$
e^s b'\le 8e^{(L-1)/2}r/T<1/16 .
$$
Since $a\ge1/2$ and $\log4\ge3/4$, this forces $D>3/8+(L-1)/4-1/16>2L/15$. But the information calculation gave $D\le2F(m)<2L/15$. This contradiction proves the lower bound for every policy. The event argument also covers a learner that never chooses the informative arm.

## Sliding-window specialization

For $g(i)=i/M$ put $a(z)=\max(z/\Delta^2,(M^2z/\Delta^2)^{1/3})$. Every term in $F(n)$ is at most $\Delta^2$ and at most $\Delta^2 n^2/M^2$, giving $q(z)\ge a(z)$. In $2\lceil a(z)\rceil$ consecutive pulls, every observation in the second half has multiplier at least $\min(a(z)/M,1)$. Thus those observations alone contribute at least $z$ to the information. We get $q(z)\le 2\lceil a(z)\rceil\le3a(z)$ for $z\ge1$, since $\Delta\le1/4$.

In particular $b\le n_0\le3b$, giving $L\le L_*\le L+\log3\le3L$. Both branches of $a$ are nondecreasing and grow by a factor at most three when their argument is tripled. Consequently $q_*/3\le q\le3q_*$. Combining with the bounds for general $g$ gives
$$
\frac{\Delta}{768}\min(T,Kq_*)\le V\le294\Delta\min(T,Kq_*).
$$

The crossover occurs at $M=L_*/\Delta^2$. On the side with longer memory, the information in a short consecutive block grows cubically in its length. At fixed $L_*$, doubling the memory there multiplies the characteristic length by $2^{2/3}$. This describes the scale in the bound. It does not assert a ratio of exact regrets.

The noise has unit scale even when the signal multiplier is tiny. If both signal and noise were multiplied by the same known weight, every observation with positive weight could be divided through to yield an ordinary observation. That experiment has a different information curve.
