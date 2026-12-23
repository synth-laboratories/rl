# The limit of Euclidean softmax flow with tied best actions

Among the best actions, keep only the ones with maximal initial logit. Their limiting weights are uniform. Every other action gets zero. This is a short completion of the reciprocal-coordinate argument in [Barzdukas et al., Appendix A](https://arxiv.org/pdf/2607.03478v1#page=20). The [prior-work discussion](review/literature.md) describes earlier results on amplification and selection.

## Statement

Take the [archived model](../../../questions/FRL-523/v1), allowing any finite, nonconstant vector of real rewards. Write $r_*=\max_i r_i$, $S=\{i:r_i=r_*\}$ and

$$
W=\arg\max_{i\in S}\eta_i(0),\qquad k=|W|,\qquad m=|S^c|>0 .
$$

With $v_i=\exp(-\eta_i)$, choose any $u\in W$. Then

$$
\lim_{t\to\infty} w_i(t)=\frac{\mathbf1_{i\in W}}{k},\qquad
\lim_{t\to\infty}v_i(t)=
\begin{cases}
v_i(0)-v_u(0)&i\in S,\\
+\infty&i\notin S.
\end{cases}
$$

The reciprocal limit within $S$ is zero precisely on $W$. A suboptimal action may initially have the largest logit of all.

## Proof

Let $N$ be the number of components, with one independently trainable logit per component. Use Euclidean gradient ascent on mean reward in continuous time. Put $Z=\sum_i e^{\eta_i}$ and $w_i=e^{\eta_i}/Z$ and $J=\sum_i w_i r_i$. Differentiating the softmax gives $\partial_i w_j=w_j(\mathbf1_{i=j}-w_i)$, so $\dot\eta_i=w_i(r_i-J)$. The field is smooth and each coordinate speed is bounded by the reward range. Local existence and uniqueness therefore extend to all finite positive times. The sum of the logits is constant, hence

$$
\prod_i v_i(t)=C:=\prod_i v_i(0)>0.
$$

Use the reciprocal change of variables from [Barzdukas et al., Appendix A](https://arxiv.org/pdf/2607.03478v1#page=17). Since $\dot v_i=(J-r_i)/Z$,

$$
q(t)=\int_0^t \frac{ds}{Z(s)},\qquad
b(t)=v_u(t),\qquad
v_i(t)=b(t)+a_i+\delta_i q(t),\qquad
a_i=v_i(0)-v_u(0),\quad\delta_i=r_*-r_i.
$$

Here $b$ is positive and decreasing. The offsets $a_i$ are nonnegative on $S$, while outside $S$ either sign is allowed.

If $q$ were bounded, every $v_i$ would have a common finite upper bound $M>0$. The product identity would give $v_i\ge C/M^{N-1}$ for every $i$. Then $Z=\sum_i1/v_i$ would be bounded above, forcing $q$ to increase at least linearly. Thus $q\to\infty$, and every suboptimal reciprocal diverges.

If $b$ had a positive limit, every optimal reciprocal would stay bounded below by that limit. The product would diverge since $m>0$. Consequently $b\to0$ and $v_i\to a_i$ on $S$. Finally
$$
w_i=\frac{b/v_i}{\sum_j b/v_j}.
$$
Each summand in the denominator is identically one on $W$ and tends to zero off $W$. This proves both limits.

When all rewards tie, $m=0$ and the field vanishes. Removing that hypothesis would give a false theorem.

## A quantitative prediction

The allocation rule itself has an important predecessor. [Zombori et al., Theorem 4](https://www.jmlr.org/papers/volume25/23-0868/23-0868.pdf#page=12) established selection of the initially most probable acceptable labels under a related discrete partial-label update. With only two reward levels, the log-probability objective on acceptable labels and expected reward have collinear continuous-time gradients. Here every inferior component can have its own reward gap. The following rates quantify the selection and its effect on a different evaluation score.

For finite time the solution reduces to a scalar equation. Given $q\ge0$, solve
$$
\prod_i (b+a_i+\delta_i q)=C,\qquad b>\max_i(-a_i-\delta_i q).
$$
On this interval the left side increases continuously from zero to infinity. The maximum on the right is nonnegative because $u$ is present. The unique root $b(q)$ yields $t=\int_0^q\sum_i1/(b(y)+a_i+\delta_i y)\,dy$. This also gives a way to compute the predicted shares without integrating the full logit system.

Let $D=\prod_{i\notin S}\delta_i$, $A=\prod_{i\in S\setminus W}a_i$, with empty product one, and $c=(C/(DA))^{1/k}$. Factoring $b^k q^m$ from the product gives $b\sim c q^{-m/k}$. Since $Z\sim k/b$,
$$
\frac{d}{dt}q^{1+m/k}\longrightarrow\frac{(k+m)c}{k^2},
\qquad q\sim\left(\frac{(k+m)c}{k^2}t\right)^{k/(k+m)}.
$$
The derivative limit implies the ratio limit by integration on any tail. Substitution yields
$$
w_i(t)\sim\frac{k}{(k+m)\delta_i t}\quad(i\notin S),\qquad
r_*-J(t)\sim\frac{km}{(k+m)t},
$$
and for each equally rewarded loser
$$
w_i(t)\sim \frac{c}{k a_i}
   \left(\frac{(k+m)c}{k^2}t\right)^{-m/(k+m)}
   \quad(i\in S\setminus W).
$$

### A proof using only integer powers in the formal targets

Write $y=q/b$. For an inferior action $q/v_i\to1/\delta_i$, so $y w_i\to1/(k\delta_i)$ and $y(r_*-J)\to m/k$. Differentiating the quotient gives $\dot y=w_u[1+y(r_*-J)]\to(k+m)/k^2$. By the mean value theorem on long tails, $t/y\to k^2/(k+m)$. These limits give the two $1/t$ coefficients directly.

Finally $b^k q^m\to C/(DA)$ by the conserved product, and $w_i/b\to1/(k a_i)$ for a losing optimizer. Consequently
$$
\lim_{t\to\infty}t^m w_i^{k+m}
=\frac{C}{DA}\left(\frac{k^2}{k+m}\right)^m
\left(\frac1{k a_i}\right)^{k+m}>0.
$$
Taking a positive root recovers the fractional-power statement.

Thus a training reward curve with error of order $1/t$ can conceal substantially slower concentration within the optimal class. For a fixed evaluation score $s_i$ per component, the limiting evaluation score is the average over $W$. This consequence uses fixed components throughout training. It has no shared-feature or stochastic-update guarantee.

## How long does a small initial advantage take to show?

Consider three fixed components with training rewards $(1,1,0)$ and initial logits $(0,-\log(1+h),0)$, where $0<h<1$. Let $\tau(h)$ be the first time that the first component has twice the probability of the second. Then

$$
\lim_{h\downarrow0} h^3\tau(h)=\frac{15}{8}-2\log 2,\qquad
1-J(\tau(h))=\frac{4h^3}{3(1+h)+4h^3}.
$$

This is a small-initial-advantage limit. A fixed-initialization tail equivalent need not give the right constant in this limit.

**Derivation.** The reciprocals are $b,b+h,b+q$, with product $C=1+h$. As $b$ falls strictly from $1$ to zero, the ratio $(b+h)/b$ first reaches two at $b=h$. There $v_3=C/(2h^2)$, which gives the reward formula by normalization.

Set $u=b(b+h)$. The product gives $q=C/u-b$. Since $dt/dq=Z$, changing variables from $q$ to $b$ gives the exact time

$$
\tau(h)=\int_h^1
\left[\frac{2b+h}{u}+\frac{u}{C}\right]
\left[1+\frac{C(2b+h)}{u^2}\right]\,db.
$$

After expansion, the integral of $2(2b+h)/u$ is $2\log((1+h)/(2h^2))$ and that of $u/C$ stays bounded. For the remaining term put $z=b/h$ and $v=z(z+1)$. Its integral multiplied by $h^3$ becomes

$$
C\int_1^{1/h}\frac{(2z+1)^2}{v^3}\,dz.
$$

The integrand equals $-\tfrac12((2z+1)/v^2)' +1/v^2$. The derivative term contributes $3/8$ in the limit. The identity $1/v^2=1/z^2+1/(z+1)^2-2/v$ gives the remaining $3/2-2\log2$. This proves the time limit.

Swapping the first two logits simply permutes the trajectory. Training reward therefore agrees at **every** time under the two initializations. With evaluation scores $(1,0,0)$ the limits instead become one and zero. This example isolates the effect of incomplete reward information with no sampling noise or function approximation.
