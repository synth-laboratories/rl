# When the two leading alternatives explore enough

For a deterministic Gaussian Top Two rule, the fact that a challenger can be ignored many times in a row complicates a proof of sufficient exploration. A useful quantity is the largest count at which *any* challenger has actually been pulled. The balance rule controls the two largest counts. When the means are distinct, these two observations already force linear exploration with an exponential transient. When inferior means tie, the probability that a true winner is missed can instead have a long tail.

## 1. The precise rule and the answers

We study [FRL-347](../../../questions/FRL-347/v1/) in the setting of [Jourdan, equation (2.16)](https://pepite-depot.univ-lille.fr/LIBRE/EDMADIS/2024/2024ULILB011.pdf#page=62) and [condition (2.22)](https://pepite-depot.univ-lille.fr/LIBRE/EDMADIS/2024/2024ULILB011.pdf#page=69). There are $K\ge2$ independent Gaussian reward streams with means $\mu_i$ and unit variance. The best arm $*$ is unique. Unless stated otherwise, other means may coincide. Initialize once per arm and keep sampling indefinitely for the purpose of defining the transients.

Write $t$ for the number of pulls **already made**, so the source round number is $t+1$. Let $N_i=N_i(t)$ and $m_i=m_i(t)$ denote the current counts and sample means. Take $B$ to maximize $m_i$. Choose $C\ne B$ minimizing
$$
I_{B,i}+\lambda\log N_i,\qquad
I_{B,i}=\frac{(m_B-m_i)^2}{2(1/N_B+1/N_i)} .
\tag{1}
$$
Use fixed deterministic tie orders. Pull $B$ if $N_B^2<\sum_{i\ne B} N_i^2$, otherwise pull $C$. There are no extra scheduled pulls. The question uses $\lambda=0$. The improved index with $\lambda=1$ is specified by [Bandyopadhyay et al., p. 5](https://proceedings.neurips.cc/paper_files/paper/2024/file/7aebeabf3c031ab5395db836e0b73473-Paper-Conference.pdf#page=5), whose AT2 and IAT2 also have a separate forced-exploration step. Here we omit that step. The two unforced exploration conjectures in [the same paper, p. 10](https://proceedings.neurips.cc/paper_files/paper/2024/file/7aebeabf3c031ab5395db836e0b73473-Paper-Conference.pdf#page=10) are considered in their Gaussian specialization.

Let $N_0$ denote the first source round from which the empirical winner is always correct and every count is at least $\sqrt{(t+1)/K}$. For $\alpha>0$ let $T_\alpha$ denote the first pull count from which the winner is always correct and every count is at least $\alpha t$. All constants in this paper may depend on the fixed instance, $K$ and the fixed $\lambda\ge0$, but are independent of $t$ and the confidence level. We use natural logarithms.

**Theorem 1 (distinct means).** If all means are distinct, for some $\alpha,c,C>0$,
$$
\mathbb P(T_\alpha>n)\le Ce^{-cn}.
\tag{2}
$$
In particular the answer to FRL-347 is yes, with a finite exponential moment even for the stronger linear condition. The theorem holds at every fixed $\lambda\ge0$.

**Theorem 2 (ties and the logarithmic correction).** Suppose some inferior means tie. Let $\theta$ be the highest mean occurring at least twice, $\mathcal B=\{i:\mu_i>\theta\}$, $r=|\mathcal B|$ and $g_i=\mu_i-\theta$ for $i\in\mathcal B$. For $\lambda>0$ set
$$
F_\lambda(n)=\prod_{i\in\mathcal B}\bar\Phi(\sqrt{2\lambda\log n}+g_i),
\tag{3}
$$
with $\bar\Phi$ the standard normal upper tail. For some $\alpha>0$ and every $a<3/2$ with $a>0$,
$$
c F_\lambda(n)\le\mathbb P(N_0>n)
\le \mathbb P(T_\alpha>n-1)\le C_a\{F_\lambda(n)+n^{-a}\}
\tag{4}
$$
for sufficiently large $n$. If no mean occurs three times, $a$ can be arbitrarily large. Hence the tail has order $F_\lambda(n)$ whenever $r\lambda<3/2$ or every tied group is a pair. In all cases
$$
\mathbb E N_0<\infty\quad\Longleftrightarrow\quad r\lambda\ge1 .
\tag{5}
$$
The same holds for $T_\alpha$. More generally for each $0<p<3/2$ the $p$th moment is finite exactly for $p\le r\lambda$. With ties only in pairs the criterion holds for every $p>0$. The endpoint in (5) is included. In particular the Gaussian IAT2 choice $\lambda=1$ suffices for every instance with a unique best.

**Theorem 3 (uncorrected ties).** At $\lambda=0$ with an inferior tie there is some $\alpha>0$ with $T_\alpha<\infty$ almost surely, yet $N_0$ has no finite positive moment. If no mean occurs three times then
$$
\log\mathbb P(N_0>n)=
-r\log\log n-\sqrt{2\log\log n}\sum_{i\in\mathcal B}g_i
+O(\log\log\log n).
\tag{6}
$$
The same expansion holds for $T_\alpha$. Thus the long apparent failures of the uncorrected rule can coexist with eventual linear exploration on almost every path.

We also analyze tracking of the optimal design and the precision of a stopping rule in the last part of the paper. The stopping results use the pairwise test (28)–(29). Only the attainment statement for moderate deviations with inferior ties uses an extra initial batch. Equations (2)–(6) concern the original infinite sequence of pulls, independently of any termination rule.

[Chen and Ryzhov, Theorems 4.1 and 4.2](https://publicationslist.org/data/ilya.ryzhov/ref-31/2021_ChRy_rates.pdf#page=17) establish pathwise sampling properties, and [their Theorems 4.3 and 4.4](https://publicationslist.org/data/ilya.ryzhov/ref-31/2021_ChRy_rates.pdf#page=24) address asymptotic balance under their hypotheses. They trace the Gaussian rule to the adaptive Welch divergence heuristic of Shin, Broadie and Zeevi. Pathwise sample-count comparisons leave open the size of an exploration transient in expectation. [Jourdan, §2.3.3](https://pepite-depot.univ-lille.fr/LIBRE/EDMADIS/2024/2024ULILB011.pdf#page=70) explains why the BOLD target does not fit the fixed-design or information-directed sufficient-exploration argument. [Bandyopadhyay et al., Appendix J.4](https://proceedings.neurips.cc/paper_files/paper/2024/file/7aebeabf3c031ab5395db836e0b73473-Paper-Conference.pdf#page=75) report numerical failures under ties. We distinguish a divergence of the expected duration from a positive probability of permanent starvation.

## 2. What the balance rule forces

Generate independent tapes of standard normal errors and let $S_i(s)$ be the first $s$ centered rewards summed on tape $i$. We can reason about whole tapes without assuming that a stopped sample mean has its fixed-count distribution. Fix constants
$$
d=\min_{\mu_i\ne\mu_j}|\mu_i-\mu_j|>0,\qquad
D=\max_{i,j}|\mu_i-\mu_j|.
$$
For any $x>0$, the event
$$
\mathcal A_n(x)=\{|S_i(s)|\le\sqrt{x s}\text{ for every }1\le s\le n,\ i\le K\}
$$
fails with probability at most $2Kn e^{-x/2}$.

**Count invariant.** At all times and for every arm,
$$
N_i\le 1+\left(\sum_{j\ne i}N_j^2\right)^{1/2}.
\tag{7}
$$
It holds at initialization. A leader pull is allowed precisely when its count is below the square root before incrementing. A challenger pull is allowed only if the leader already has at least that challenger's count. Other counts do not increase. In particular for $t$ sufficiently large at least two labels have counts at least $b t$, where $b=1/(3K)$ works: the largest count is at most one plus $\sqrt{K-1}$ times the second largest, so the total is at most one plus $2K$ times the second largest.

**Price of a distinct challenger.** Consider a challenger pull at pre-count $s=N_C$. Then $N_B\ge s$. On $\mathcal A_n(x)$, if the two means differ and $s\ge 64x/d^2$, the index of $C$ is at least $d^2 s/16$. On the other hand for every $i\ne B$,
$$
I_{B,i}+\lambda\log N_i\le
C_0(N_i+x)+\lambda\log n ,
\tag{8}
$$
by multiplying the squared gap bound by $\min(N_B,N_i)/2$. Therefore at such a pull with $s\ge C_2(x+\log n)$ every count is at least $c_2 s$, with positive constants depending only on the fixed data. This uses the minimizing property of the chosen challenger.

**A stable best label.** Suppose all counts at some $t\le b n/4$ exceed $64x/d^2$ on $\mathcal A_n(x)$. The empirical leader stays correct through $n$. At least one nonwinner reaches $b n$ by (7), so some challenger pull has pre-count at least $b n-1$ after the leader became correct. If $x\le\epsilon_0 n$ with sufficiently small fixed $\epsilon_0$, (8) implies every final count is at least $\alpha_0 n$ for a fixed $\alpha_0>0$. Moreover the same conclusion follows if a distinct challenger is pulled by time $b n/4$ at pre-count $s\ge C_3(x+\log n)$, by first making every count large enough. Here and below constants and conclusions are for sufficiently large $n$.

**Distinct means.** Put $x=\epsilon n$ with $\epsilon$ small. We show there is a challenger pull at count at least $m=\lfloor\gamma n\rfloor$ for some small fixed $\gamma>0$. Choose $\gamma$ first, then $\epsilon$ so that $m\ge64x/d^2$ and $m\ge C_2(x+\log n)$. If no such pull occurs, every increase at count at least $m$ is a leader pull. Partition time at the first arrivals of labels at count $m$. Between arrivals the set of labels with count at least $m$ is fixed. With distinct means only its highest true mean can receive leader pulls in this set. Thus in a block starting at time $t$ all but one label finish at counts at most $\max(t,m)$, including any label arriving at its endpoint. By (7) the ending time is at most $C_K\max(t,m)$ for a constant depending on $K$ only. Starting at time $m$ and allowing at most $K+1$ blocks gives $n\le C_K^{K+1}m$, impossible for small $\gamma$. This reasoning allows consecutive leader pulls and requires no sampling frequency lower bound for a selected challenger.

The distinct challenger thus found forces every final count above $c_2 m$ by (8), and the empirical winner is correct for small enough $\epsilon$. Summing the exponential failure probabilities over later times proves Theorem 1.

In the sequel take $\alpha_0$ small enough that (8) and the stable-label argument apply. To prove claims for $T_\alpha$ using a single-time failure bound on $\min_i N_i(n)\ge\alpha_0 n$, apply the bound at dyadic times starting at $n$. On a successful endpoint monotonicity gives the count lower bound with $\alpha=\alpha_0/2$ through the next endpoint. At such counts wrong leaders have probability at most $C e^{-cn}$ over the whole dyadic interval by the tape deviation bound. This device is adequate for polynomial tails. For slower tails we will use a persistent obstruction on a tape instead.

## 3. A long interval without a large challenger

The next estimate is needed because the labels of two or more tied empirical leaders may change frequently. A bound on their total number of pulls alone does not identify which pulls were of challengers.

For integers $n\ge m\ge2$ consider the absence of challenger pulls with pre-count at least $m$ up through time $n$. Assume that at all counts between $m$ and $n$ every arm's estimate is within $d/4$ of its true mean. There is an event $\mathcal D_{m,n}$ depending **only on the tapes of labels with tied true means** such that these conditions imply $\mathcal D_{m,n}$, and
$$
\mathbb P(\mathcal D_{m,n})\le C_a(m/n)^a
\tag{9}
$$
for all $0<a<3/2$. When no three means coincide, (9) holds for every $a>0$. Constants may grow with $a$.

### 3.1. Reducing to blocks

Divide the times from $m$ to $n$ into full dyadic intervals $[2^j m,2^{j+1}m]$ and a last remainder. Discard intervals containing a transition to count $m$ by some arm, counting an arrival at the right endpoint in the preceding interval. Merge consecutive surviving intervals to obtain at most $K+1$ disjoint-interior blocks $[t,T]$. On each block the set of high labels, those with count at least $m$, remains fixed. All pulls of high labels are leader pulls, necessarily of a label of highest true mean among the high labels. All low labels retain counts below $m$. A high label that never leads can keep its starting count. A label ending with count larger than $t$ has been pulled as a high leader, since no one arrived during the block.

Write $R=n/m$ and $x=\log(eR)$. Short blocks with $T/t$ below a sufficiently large constant may also be discarded. With that constant fixed, the product of the retained ratios is at least $c_K R$, adjusting $c_K$ for this choice. There are at most $(C x)^{2K+2}$ possible lists of block endpoints. We give necessary events for each block involving the error tapes at deterministic count indices in $[t,T]$. The powers of $x$ in estimates below can be absorbed by an arbitrarily small loss in the exponent in (9).

Fix $0<\rho<1/2$. Put $H=\lceil T(t/T)^\rho\rceil$, and take $T/t$ sufficiently large that $2t\le H<b T/2$. By (7) two labels finish with at least $bT$ pulls. Their true means tie, because both have received high leader pulls. If a third label finishes with at least $H$ pulls, it too is tied with them.

### 3.2. Three or more growing leaders

Consider such a triple. Their minimum empirical mean cannot increase during the block. Only a largest of the three can be updated. The same statement holds for the pair of labels finishing with at least $bT$ pulls. At all tape counts $s$ in $[t,T]$ restrict the absolute centered sums of the tied labels to $B\sqrt{x s}$. The probability of an exception on any block is at most $C_A R^{-A}$ for any prescribed $A$ by choosing $B$ large. Indeed on each dyadic range $[v,2v]$ the upper bound for $\sup_{s\le2v}|S_i(s)|\ge B\sqrt{xv}$ is $2\exp(-B^2 x/4)$ by the exponential martingale. This argument involves only the tied tapes.

Consequently for each of the two large labels,
$$
S_i(s)\ge -B\sqrt{x/(bT)}\,s,\qquad t\le s\le\lfloor bT\rfloor ,
\tag{10}
$$
and on the third tape the corresponding condition holds with $H$ instead of $bT$. To see this, the terminal minimum lower bounds the earlier sample means among the pair or triple, and each required count was visited in this block. The initial counts are at most $t$.

Here is the needed one-dimensional probability bound. Given the tape up to $t$ with $|S_i(t)|\le B\sqrt{xt}$, the chance of these inequalities through a deterministic integer $h\ge2t$, with barrier $-B'\sqrt{x/h}\,s$, is at most
$$
C_A x\,\sqrt{t/h}+C_A R^{-A}.
\tag{11}
$$
Embed the normal increments in Brownian motion. Between integer times the independent Brownian bridges depart from linear interpolation by more than $B''\sqrt{xt}$ with probability at most $2Rt e^{-2(B'')^2 xt}$ in total, which is at most $C_A R^{-A}$ for suitable $B''$. Apart from this, a Brownian motion with drift $v=B'\sqrt{x/h}$ started at height $z\le C\sqrt{xt}$ must stay nonnegative over length $h-t$. Use a nonnegative upper bound for the starting height. By reflection its probability is
$$
\Phi\big((z+v(h-t))/\sqrt{h-t}\big)
-e^{-2vz}\Phi\big((-z+v(h-t))/\sqrt{h-t}\big)
\le C z((h-t)^{-1/2}+v).
$$
This proves (11), with bounded rounding changes. Conditional on the past through tape index $t$, the three continuations are independent. The chance of the necessary conditions for a triple, including the starting bounds, is therefore at most $C x^3(t/T)^{1+(1-\rho)/2}$ plus a term $C_A R^{-A}$.

### 3.3. Only two growing leaders

Otherwise every label except the pair ends below $H$. At any time in the block when one of the pair has count $v$ in $[T/4,T/3]$, the other count differs from $v$ by at most $C_K H$, by (7). Both reach all these counts since the terminal pair contains all but at most $K H$ observations and the same invariant bounds either count by the other plus $1+K H$. Increase the required ratio $T/t$ so that $C_K H<T/16$.

Fix $J$ distinct evenly spaced integer probes $v$ in $[T/4,T/3]$, for a large constant $J$. The block length requirement may depend on $J$. At the moment each label is pulled from count $v$, it is a leader. Comparing it to the other label at the latter's actual count and then doing the reverse comparison yields
$$
|S_1(v)-S_2(v)|\le C_{K,J,A}\sqrt{H x}
\tag{12}
$$
outside an exceptional event of probability at most $C_A R^{-A}$. Here the indices $1,2$ denote the proposed pair. In fact the shifts in partial sums at counts within $C_K H$ of $v$ are at most $C\sqrt{Hx}$ by the forward and backward Gaussian maximal inequalities on these deterministic windows. Changing the divisor in the empirical mean additionally costs at most $C(H/T)\sqrt{Tx}$ after multiplying by $v$, using the bound in §3.2. This is at most $C\sqrt{Hx}$. All the windows are in $[t,T]$.

Given the tapes through index $t$, the difference at the first probe and the increments between successive probes are independent normals up to the fixed conditional mean of the first. Each variance is at least $c_J T$. Conditioning successively at the probes and bounding each density by $C_J/\sqrt T$ gives probability at most
$$
(C_{K,J,A}\sqrt x)^J(t/T)^{\rho J/2}
$$
for (12). This gives arbitrarily large powers even for fixed $\rho$ in the two-label case.

### 3.4. Assembling the estimate

For each possible block list require the indicated tape conditions with any choice of eligible pair or triple per block. Take the union over such lists and include the tied-tape exceptional events. This defines $\mathcal D_{m,n}$. All conditional bounds above are uniform given the tapes through the starting count, with the starting bounds included among the required conditions. Thus probabilities for the consecutive blocks can be multiplied by iterated conditioning. Equivalently discard the common exceptional event, then bound the remaining necessary conditions successively, retaining the additive $C_A R^{-A}$ in (11). Take $A$ large relative to the desired exponent, choose $\rho$ small enough that $1+(1-\rho)/2>a$, and take $J$ large. In the absence of triples omit that restriction on $\rho$. The number of possible labels per block is bounded in terms of $K$, and the product of the block ratios is at least $c_K R$. Absorbing the powers of $x$ proves (9). Neither the identity of the proposed labels nor the random arrival times are conditioned upon when estimating these events.

## 4. Positive logarithmic penalty

### 4.1. Hiding a better arm

We record an elementary estimate. Let $g>0$, $m\to\infty$, $z=\sqrt{2\lambda\log m}$, and let $0\le u\le g/2$ with $uz=O(1)$. On a standard normal tape, the probability that **some** integer $s\ge1$ satisfies
$$
-S(s)/\sqrt s\ \ge\ (g-u)\sqrt s+\sqrt{2\lambda(\log(m/s))_+}
\tag{13}
$$
is at most $C\bar\Phi(z+g)$. Indeed, for $s\le(\log m)^2$ the second term is at least $z-C\log s/\sqrt{\log m}$. Since $\log s\le 2(\sqrt s-1)$, the right side of (13) is at least $z+g-u+(g/4)(\sqrt s-1)$ for large $m$. Comparing Gaussian tails by translating the integration variable proves summability with the claimed bound. Above $(\log m)^2$ the bound $C e^{-c s}$ suffices. The analogous result with $\sqrt{2\lambda(\log(m/s))_+}$ replaced by a constant $z\to\infty$ holds by the same argument. No independence across $s$ is required.

Fix the failure event $E_n=\{\min_i N_i(n)<\alpha_0 n\}$ from §2. Work on $\mathcal A_n(C\log n)$ with $C$ as large as needed. Write $q=\lfloor b n/4\rfloor$ and let $M$ be the largest pre-count at a challenger pull among the first $q$ pulls, or zero in the absence of such pulls. Fix a small $\epsilon>0$. If $M\ge n^\epsilon$, the maximizing pull must compare two truly tied labels by (8) and the stable-label argument, on $E_n$. Its leader has pre-count at least $M$ and empirical mean at most $\theta+u_n$ with $u_n=\sqrt{C\log n/n^\epsilon}$.

If $m\le M<2m$ with $m\ge n^\epsilon$, each $i\in\mathcal B$ at its pre-count $s$ satisfies
$$
m_B\ge m_i,\qquad I_{B,i}\ge \lambda(\log(m/s))_+ .
$$
These inequalities imply (13) with $g=g_i$, $u=u_n$. Thus all $r$ independent tapes of the better arms satisfy their individual rare events. **None of these tapes belongs to a tied group.** Consequently their events are also independent of $\mathcal D_{\lceil 2m\rceil,q}$, which is necessary by §3 because there was no challenger pull with pre-count at least $\lceil2m\rceil$. If $\lceil 2m\rceil>q$ replace that event by the sure event. We have proved
$$
\mathbb P(E_n,\ \mathcal A_n(C\log n),\ m\le M<2m)
\le C_{a'} F_\lambda(m)(m/n)^{a'}
\tag{14}
$$
for every $a'$ admissible in (9). Likewise $M<n^\epsilon$ costs at most $C_{a'}n^{-(1-\epsilon)a'}$ by (9) alone.

For $r\lambda<3/2$, or when ties are only in pairs, take $a'>r\lambda$. For every $\eta>0$ and $m$ sufficiently large,
$$
F_\lambda(m)\le C_\eta F_\lambda(n)(n/m)^{r\lambda+\eta},\qquad m\le n .
$$
This follows from the normal tail bounds $\bar\Phi(y)\asymp y^{-1}e^{-y^2/2}$ for $y\ge1$, or by bounding the logarithmic derivative. Choose $\eta$ and $\epsilon$ sufficiently small and sum (14) over dyadic values starting at $n^\epsilon$ to get $O(F_\lambda(n))$. If $r\lambda\ge3/2$ and triples occur, take $a<a'<3/2$ and use $F_\lambda(m)\le C m^{-r\lambda}$ to get $O(n^{-a})$, choosing $(1-\epsilon)a'>a$. In both arguments $C$ in the tape event can make the exceptional probability negligible. The dyadic reduction of §2 proves the upper bound in (4), since $F_\lambda(2^j n)\le C 2^{-jr\lambda} F_\lambda(n)$.

### 4.2. Keeping every better arm at one pull

Here and in §5 impose on the tapes **outside** $\mathcal B$ the following conditions, simultaneously for all counts $s\ge1$:
$$
|S_i(s)|/s\le d/4,\qquad
|S_i(s)|/\sqrt s\le A\sqrt{\log(e+\log s)} .
\tag{15}
$$
These have probability bounded below by a positive constant for large enough fixed $A$. For the first condition force a fixed number of initial errors to be smaller than $d/8$ in absolute value, then use a union of normal bounds on subsequent increments. The second condition fails with arbitrarily small probability as $A$ grows, by the dyadic maximal estimate of §3.2. In addition, for any small fixed $\eta>0$ require
$$
|S_i(s)|/\sqrt s\le \sqrt{A'+\eta\log(n/s)},\qquad 1\le s\le n.
\tag{16}
$$
On each range $n2^{-j-1}<s\le n2^{-j}$ the failure probability is at most $2\exp(-(A'+\eta j\log 2)/4)$ per tape. Thus for a suitably large $A'$ the intersection still has probability bounded below uniformly in $n$.

On the better tapes require just their first observations to be at most
$\theta-\sqrt{2\lambda\log n+D'}$, for a fixed sufficiently large $D'>0$. This costs at least $c F_\lambda(n)$ in probability by the same normal tail bounds. We prove that they remain at one pull. Until the first attempted return to one of them the leader has true mean $\theta$ by (15). At a challenger pull let $v=N_B$. Every count is at most $v$ by the balance rule, and there is another label of true mean $\theta$ with count $s\le v$. By (16) and the inequality $(a+b)^2\le 2(a^2+b^2)$, its index is at most
$$
2A'+2\eta\log(n/s)+\lambda\log s
\le 2A'+\lambda\log n
$$
when $2\eta\le\lambda$. For $v\ge(\log n)^3$, the index of a better label is at least
$$
\frac{v}{2(v+1)}\left(\sqrt{2\lambda\log n+D'}-A\sqrt{\log(e+\log v)/v}\right)^2
\ge \lambda\log n+D'/2-o(1).
$$
Choose $D'>4A'+2$. When $v<(\log n)^3$ the tied competitor has index $O(\log\log n)$ by (15), while the better labels have index at least $(\lambda/2-o(1))\log n$. Thus there can be no first return up to time $n$. This proves the lower bound in (4) by independence, including for the winner condition by itself.

Finally $F_\lambda(n)$ is comparable to
$$
n^{-r\lambda}(\log n)^{-r/2}
\exp\left(-\sqrt{2\lambda\log n}\sum_{i\in\mathcal B} g_i\right).
$$
The last exponential factor ensures summability of $n^{p-1}F_\lambda(n)$ at $p=r\lambda$ by integration in $\sqrt{\log n}$. The moment claims follow by tail summation. This completes Theorem 2.

## 5. No logarithmic correction

Write $u=\log\log n$ and assume $n$ large. We give both bounds on the logarithmic scale in (6). A separate argument handles the almost sure conclusion with larger groups.

### 5.1. A simultaneous upper bound for taped contrasts

For the lower bound on the tail probability, impose (15) and the following condition for all distinct nonbetter labels $i,j$ of mean $\theta$ and all $s,t\le n$:
$$
\frac{|S_i(s)/s-S_j(t)/t|}{\sqrt{1/s+1/t}}
\le\sqrt{2(u+C\log u)} .
\tag{17}
$$
The joint event has probability bounded away from zero with suitable $C$. Here is a direct proof of the leading constant in (17).

On (15) the absolute standardized sums are at most $2A\sqrt u$ through $n$. Form a grid starting at count $1$ and advancing by $\max(1,\lfloor s/u^4\rfloor)$ at count $s$, truncating at $n$. It has $O(u^4\log n)$ points. Over any intervening integers, changes of the standardized sums relative to the left endpoint are at most $C_1 u^{-3/2}$ except on an event of probability $o(1)$ together with any failure of (15). Indeed the maximal deviation of the numerator on each nontrivial gap has tail at most $2e^{-C_2^2 u/2}$ at $C_2\sqrt{s/u^3}$, and changes of the divisor cost $O(u^{-7/2})$. Choose $C_2$ sufficiently large and take a union bound.

For a ratio of larger to smaller count above $u^4$, the shorter standardized sum by itself bounds the contrast up to $O(u^{-3/2})$ from the longer tape. For ratios at most $u^4$ use the two rounded counts. Each contrast is a linear combination of the standardized sums with weights $\sqrt{t/(s+t)}$ and $-\sqrt{s/(s+t)}$, which change by $O(u^{-4})$ under rounding. The number of relevant pairs on the grid is $O(u^8(1+\log u)\log n)$, since at each point only a factor $2u^4$ in either direction is needed. Every grid contrast and every individual grid value is standard normal. A union bound at $\sqrt{2(u+C_3\log u)}$ with $C_3$ large, followed by a slight enlargement of $C_3$, proves the assertion.

Force the first observations of the better arms below $\theta-\sqrt{2(u+D'\log u)}$ with $D'>C+2$. As before, a tied competitor is available at every challenger pull. At leader count $v\ge u^3$ its score is at most $u+C\log u$ by (17), while each hidden better arm has score at least $u+D'\log u-o(1)$ by (15) and the factor $v/(v+1)$. For $v<u^3$ the tied score is $O(1+\log\log u)$ and the hidden score is at least $(1/2-o(1))u$. Thus no better arm is revisited. This proves the lower bound in (6), including for larger groups, and rules out every positive moment.

### 5.2. High labels under failure

Use $E_n$ from §4, $\lambda=0$, $m=\lceil n^{1/20}\rceil$ and $\mathcal A_n(C\log n)$. Between times $n^{1/3}$ and $n^{9/10}$ choose $K+1$ disjoint consecutive intervals of fixed positive width on the scale $\log t/\log n$. For example take width $\eta=1/(3(K+1))$ starting at exponent $1/3$. Round endpoints down, counting arrivals at the right endpoint in the interval ending there. At least one interval $[t_0,t_1]$ with endpoints $\lfloor n^a\rfloor,\lfloor n^{a+\eta}\rfloor$ has no arrivals at count $m$. Its set of high labels is fixed. If $E_n$ occurs, all increases of high counts in this interval must be at the highest true mean of the high set. Indeed any such leader is of that mean, and a high challenger requires an equally high leader with the same true mean by §2. The interval ends before $b n/4$. At least two labels have grown past $t_0$ by (7), so this highest true mean is tied and at most $\theta$.

Consequently any challenger pulled here with count at least $m$ and score at least $h$ implies for each $i\in\mathcal B$ at some integer $s\ge1$
$$
-S_i(s)/\sqrt{s}\ge (g_i-u_n)\sqrt{s}+\sqrt{2h},
\qquad u_n=\sqrt{C\log n/m}.
\tag{18}
$$
We seek lower bounds on such a score, uniformly over the possible intervals and labels. No conditioning on which interval works is necessary.

### 5.3. Sharp bound with tied pairs

With no triples, exactly two high labels can grow, say $i,j$. Every other count stays at most $t_0$. By (7), whenever one of the pair has count $v$, the other is within $1+K t_0$ of $v$. Both visit all counts in $[n^{a+\eta/3},n^{a+2\eta/3}]$. On a further event of failure probability $O(n^{-A})$ for any prescribed $A$ we allow an exception to the bound
$$
|S_i(s)-S_i(t)|\le C_A\sqrt{|s-t|\log n}
$$
for all tapes and all integers between $0$ and $n$. This follows by a union bound. Thus at the times of the two pulls **from** any such $v$, the signed contrast, with label order fixed, differs from $(S_i(v)-S_j(v))/\sqrt{2v}$ by at most $O(\sqrt{t_0\log n/v})=o(1/\sqrt u)$, using $\mathcal A_n(C\log n)$ for divisor changes.

Take a deterministic grid of integer $v$ in this range at consecutive ratios between $u^4$ and $2u^4$. For each fixed pair, except on an event of probability at most $e^{-u^2}$, there is a grid point at which
$$
|S_i(v)-S_j(v)|/\sqrt{2v}\ge \sqrt{2(u-C_4\log u)} .
$$
Indeed, conditional on the two tapes through the previous grid point, the normal variable has variance at least $1-u^{-4}$. The absolute tail is smallest at zero mean. Each conditional success probability is at least $c e^{-u}u^{C_4-1/2}$, and there are at least $c_\eta e^u/\log u$ trials. Take $C_4\ge5$.

At the two actual pulls from the successful count the same label is strictly lower in empirical mean. Its pull therefore must be as challenger. Its leader belongs to the high pair, and the score is at least $h=u-C_5\log u$ with $C_5>C_4$. This yields (18) on $E_n$ outside all the exceptional events, unioned over the finitely many pairs and intervals.

For the infinite future use the dyadic reduction at $n,2n,4n,\ldots$. The right side of (18) can be made nondecreasing by using $u_n=\sqrt{C\log n/n^{1/20}}$ and starting at large $n$. Thus even a failure at an arbitrarily late endpoint requires **the same** tape crossings, with thresholds taken at $n$, or one of the exceptional events. The sum of exceptional probabilities is $O(\exp(-c u^2))$, by grouping the endpoints according to the integer part of their double logarithm (at most $C e^{j}$ endpoints per group $j$). By the constant-threshold version of (13) and independence, the persistent crossings have probability at most
$$
C\prod_{i\in\mathcal B}\bar\Phi(\sqrt{2(u-C_5\log u)}+g_i).
$$
This gives the upper bound in (6).

### 5.4. Arbitrary tied groups

We still need to exclude infinite starvation when the highest growing group can have more than two labels. We give a lower bound $h=c_K u$ for a realized large challenger score in the interval of §5.2. Its coefficient may be small. The construction only involves the normal noise tapes and works at deterministic calendar times.

Fix an integer $T>10K$ and $0<\zeta<1/4$. In the interior range $[n^{a+\eta/3},n^{a+2\eta/3}]$ choose trial times $v$ at ratios between $(\log n)^3$ and $2(\log n)^3$ with $Tv$ still inside the interval. Take $\beta>0$ small. At a successful trial require simultaneously
$$
\left|S_i(s)/s-i\beta\sqrt{u/v}\right|
\le (\beta/4)\sqrt{u/v},\qquad
\lceil\zeta v\rceil\le s\le Tv,\quad 1\le i\le K .
\tag{19}
$$
There is such a trial for each possible interval except with probability at most $C e^{-u^2}+C n^{-A}$, taking the tape bounds as above.

To verify this, let $v'$ be the previous grid point, with initial $v'=0$. On each disjoint range of indices $Tv'<s\le Tv$ prescribe increments of drift $i\beta\sqrt{u/v}$ on tape $i$ and require their centered partial sums to have absolute maximum at most $(\zeta\beta/16)\sqrt{uv}$. Under the drifted Gaussian law the requirement has probability at least $1/2$ for large $u$ by the maximal inequality. The log likelihood ratio of that law to the original on this event is at most $C_{K,T}\beta^2 u$ by direct substitution. Take $\beta$ small so that the original success probability is at least $e^{-u/2}$. These events involve independent increments across trials. There are at least $c_\eta e^u/u$ trials. The error from the initial tape segment through $Tv'$ is $o(\sqrt{uv})$ under $\mathcal A_n(C\log n)$, as is its missing drift. This proves (19) somewhere, with the claimed exception bound.

During times $v$ through $Tv$, the empirical means of labels with counts at least $\lceil\zeta v\rceil$ have a fixed strict order by true mean and then by label index. All pairs among them are separated by at least $(\beta/2)\sqrt{u/v}$ for large $n$. At time $v$ some label has count at least $v/K$. To rule out a succession of arrivals changing the highest label, take $\zeta<1/(4K)$ and allow at most $K+1$ successive blocks between arrivals at $\lceil\zeta v\rceil$. If no challenger pull occurs at or above that count, only the first label in the current order can grow there in each block. As in §2, the final time would be at most $C_K^{K+1}v$. Choose $T$ larger than this constant at the outset. Thus a challenger is pulled at count at least $\lceil\zeta v\rceil$, with the leader count at least as large. Its score is at least $\zeta\beta^2 u/16$, proving the desired claim.

Using (18) as in §5.3 now gives a probability tending to zero for $T_\alpha>n$ even with larger tied groups. Together with §5.1 this proves Theorem 3.

## 6. How closely does the rule follow the estimated design?

There is a stronger consequence of the transient bounds. It will let us compute the cost of testing with a bounded remainder. We give the analysis with all arms random, without knowledge of the gaps by the learner.

For any vector $y$ with unique winner $j$, put $\Delta_i=y_j-y_i$, $d_i=\Delta_i^{-2}$ for $i\ne j$. Omit $j$ in sums below. Define $x>\max_i d_i$ by
$$
a_i=\frac{d_i}{x-d_i},\qquad
\sum_i a_i^2=1,\qquad
w_j(y)=\frac{1}{1+\sum_i a_i},\quad
w_i(y)=a_i w_j(y).
\tag{20}
$$
The equation decreases continuously from infinity to zero, and $x\ge 2\max_i d_i$. Write
$$
c(y)=2x(1+\sum_i a_i),\qquad \Gamma(y)=1/c(y).
$$
These are the standard Gaussian design and characteristic time of [Garivier and Kaufmann](https://proceedings.mlr.press/v49/garivier16a.html). Indeed for counts $2X,2Y_i$, the least KL to a competing winner is at least one exactly when $X>\max d_i$ and $Y_i\ge Xd_i/(X-d_i)$ for every $i$, by minimizing the two quadratic displacements to a tie. Minimizing the sum over $X$ gives (20) by differentiation. In particular all pair scores at $tw(y)$ with means $y$ equal $t\Gamma(y)$. The functions in (20) are smooth on each unique-winner region, by the strict derivative in the defining equation. This includes ties among inferior means.

**Theorem 4 (tracking).** For each fixed $\lambda\ge0$, even with ties, write $m(t)$ for the vector of empirical means. Then
$$
\|N(t)-t w(m(t))\|_\infty=O_{\mathbb P}(1),
\qquad
\|N(t)-t w(m(t))\|_\infty=O(\log t)\quad\text{almost surely}.
\tag{21}
$$
Define the estimated design arbitrarily at exact empirical ties, a null event. With $J$ the derivative of $w$ at $\mu$ and $Z$ centered normal with covariance $\operatorname{diag}(1/w_i(\mu))$,
$$
\sqrt t\,(m(t)-\mu,\ N(t)/t-w(\mu))\ \Longrightarrow\ (Z,JZ).
\tag{22}
$$

We need the following quantitative pathwise version. Let $\xi_s$ be the centered reward at the $s$th pull and $A_s$ the label pulled. For a small fixed $\kappa>0$ define
$$
V_t=\max_{0\le l\le t}\left(\max_i\left|\sum_{s=t-l+1}^t {\bf1}_{A_s=i}\xi_s\right|-\kappa l\right)_+ .
\tag{23}
$$
The filtration is the history in sampling order, including labels and any independent random seed. For every fixed $l\ge1$, even conditionally at time $t-l$, the inner maximum exceeds $z$ with probability at most $2K\exp(-z^2/(2l))$. This follows by the conditional Gaussian moment generating function since the label is predictable. In particular $\mathbb P(V_t>z)\le C e^{-c z}$ uniformly in $t$.

There are constants $\eta_0>0$, $M<\infty$, $\kappa>0$ and $C$ with the following property. Suppose that for all $s$ from an integer $t_0$ through $t$, all counts are at least $\alpha s$ and all empirical means are within $\eta_0$ of their targets. Here $\alpha$ may be decreased from the preceding theorems. For $t\ge M t_0$,
$$
\|N(t)-t w(m(t))\|_\infty \le C(1+V_t).
\tag{24}
$$
All fixed-instance constants in this argument can be chosen uniformly on compact subsets with a fixed winner and positive minimum winner gap, given a common $\alpha$.

To prove (24) take $\eta_0$ small enough for the winner to stay correct and work on the resulting compact neighborhood. Write $R(s)=\|N_{-*}(s)\|_2$ for the Euclidean norm excluding the true winner. When $N_*<R$ the rule increases $N_*$ by one, leaving $R$ unchanged. Otherwise it increases $R$ by a number between $c_\alpha>0$ and one, by the count lower bound and the difference of squares formula. Thus within $C_\alpha t_0$ steps we have $|N_*-R|\le1$ and this persists. Within this regime, over any $l$ steps the winner count increases by at least $c'_\alpha l-C_\alpha$, by summing the increments and using both endpoints.

At a challenger pull in the regime, use the targets $b_i=a_i(m)N_*$. Their norm is $N_*$. Some nonwinner count must be at most $b_i+2$ for its own target, since increasing each target by two increases the norm by at least two. With $N_*$ fixed the unpenalized score as a function of challenger count $v$ is
$$
\frac{(m_*-m_i)^2 N_* v}{2(N_*+v)} .
$$
Its derivative on the range of current counts and targets is between two strictly positive constants. All targets give the same score and all log penalties at the actual counts differ by at most $\lambda\log(1/\alpha)$. Hence the challenger selected has count at most its own target plus a constant, immediately before its pull.

For each nonwinner take its last pull through time $t$, with pre-time $s=t-l$. We have $s\ge\alpha t-1$ so this argument applies there for sufficiently large $M$. Mean changes over these $l$ pulls satisfy
$$
\|m(t)-m(s)\|_\infty
\le (\alpha t)^{-1}(V_t+\kappa l+\eta_0 l)
$$
by subtracting the old empirical error before dividing the new sum. Consequently
$$
b_i(t)-b_i(s)\ge
c l-C-C'(V_t+(\kappa+\eta_0) l).
$$
First bound Lipschitz constants on a fixed neighborhood, then decrease $\eta_0,\kappa$ so the coefficient of $l$ is positive. Thus $N_i(t)-b_i(t)\le C(1+V_t)$ for every nonwinner. The reverse inequality up to a different constant follows by writing
$$
\sum_i(N_i-b_i)(N_i+b_i)=R^2-N_*^2
$$
and using $|R-N_*|\le1$, $N_i+b_i\ge\alpha t$. Summing the resulting bounds and using (20) yields (24).

Theorems 1–3 and the strong law guarantee a finite random $t_0$ almost surely. The exponential tail for $V_t$ proves both assertions of (21), using Borel–Cantelli for the almost sure one. In particular $N_i(t)/t\to w_i(\mu)$ almost surely. Replacing each stopped tape count by $\lfloor tw_i(\mu)\rfloor$ in the centered sums costs $o_{\mathbb P}(\sqrt t)$ by the forward and backward maximal inequalities on a window of width $\epsilon t$ and then sending $\epsilon$ to zero. The joint normal limit for the estimators and the delta method prove (22).

## 7. A test with an exact second term

Take $\delta<e^{-1}$, $L=\log(1/\delta)$ and $A=L+\tfrac12\log L$. The test below leaves the allocation rule unchanged. Its design uses the fact that under each pairwise null, observations of all other labels can be used in choosing a prior for a likelihood ratio. This saves a half logarithm that would be paid by learning two unrestricted Gaussian coordinates against a common mean.

A half-logarithmic term is classical in one-dimensional mixture testing. See [Pollak and Siegmund](https://doi.org/10.1214/aos/1176343284), [Woodroofe](https://epubs.siam.org/doi/book/10.1137/1.9781611970302) on nonlinear renewal theory, and [Fellouris and Tartakovsky, Theorem 3.1](https://arxiv.org/pdf/1110.0902v2#page=17), which gives a refined minimax constant. For two arms, paired differences already reduce the problem to a scalar sign test. Profiling a composite null by likelihood comparisons also has precedents in [universal inference](https://arxiv.org/abs/1912.11436). Here the problem is to retain the scalar penalty at the optimal multi-arm allocation, with unknown pair centers and a data-dependent choice of both counts.

**Theorem 5 (precision of stopping).** The test is $\delta$-correct and stops almost surely for every unique winner and every fixed $\lambda\ge0$. At each instance where the means are distinct or where $r\lambda\ge1$ in Theorem 2,
$$
\mathbb E_\mu\tau=c(\mu)\left[L+\tfrac12\log L\right]+O(1).
\tag{25}
$$
For every compact set $\mathcal U$ of distinct-mean vectors with nonempty interior,
$$
\inf_{\mathcal P}\ \sup_{\mu\in\mathcal U}
\frac{\mathbb E_\mu\tau_{\mathcal P}}{c(\mu)}
=L+\tfrac12\log L+O_{\mathcal U}(1).
\tag{26}
$$
Here the infimum is over all procedures correct with probability at least $1-\delta$ and terminating almost surely on **all** Gaussian instances with a unique winner. Thus the second coefficient is optimal on every such neighborhood. This is not a pointwise second-order lower bound against policies designed around one instance. Nor does the upper bound assert that an arbitrary existing stopping boundary has the same remainder.

### 7.1. A one-dimensional inverse

For ordered labels $j,i$ consider hypothetical means $y,y-D$ with $D>0$ and outside means $z$ (the remaining $K-2$ means). Take $y>\max z$. At the optimal proportions, the weighted average of the two means is
$$
q(y,D,z)=y-\frac{1}{xD}.
\tag{27}
$$
Here $x$ is given by (20) at this vector. If $K=2$ the map is $q=y-D/2$ on the whole line. For $K>2$ it maps $(\max z,\infty)$ increasingly onto itself. Indeed, holding $D,z$ fixed and differentiating (20) gives
$$
x'=-2x\frac{\sum_{l\ne i,j}a_l^2(1+a_l)/(y-z_l)}
{\sum_{l\ne j}a_l^2(1+a_l)} .
$$
Therefore $q'\ge 1-2\sqrt{d_{\max} d_i}/x>0$, since $x>2d_{\max}$ for more than one competitor. At the lower endpoint $x\to\infty$, and the displacement is bounded above by $D/2$ everywhere. This proves the assertion. Define
$$
p_0(q,D,z)=\frac{y(q,D,z)-q}{D}
$$
using the inverse, extended by zero at and below $\max z$ when $K>2$. This is continuous for $D>0$ and smooth where the inverse is used. For continuity at the boundary note that $1/(xD)\le(y-\max z)^2/(2D)$, and the inverse approaches $\max z$ by monotonicity and continuity on the interior. For $K=2$ simply take $p_0=1/2$.

### 7.2. The test and correctness

For an ordered pair, any $q\in\mathbb R$, $D>0$ and $0<p<1$ use the Gaussian likelihood ratio $R_{ji}(q,D,p)$ at the current data of labels $j,i$. Its numerator means are $q+pD,q-(1-p)D$ and both denominator means are $q$. For every integer $h\ge0$ take the first $\lceil 2^{-h} L\rceil$ samples of each outside tape to form outside averages $z_h$. A term is available once all those samples have been collected. Put
$$
U_{ji}(q)=\sum_{h\ \mathrm{available}}2^{-h-1}
\int_0^\infty\int_0^1 R_{ji}(q,D,p)\,e^{-D}
\frac{\sqrt L\,dp\,dD}{\pi(1+L(p-p_0(q,D,z_h))^2)} .
\tag{28}
$$
The infinite tail with sample size one can be combined into a single term. At each pull count after initialization, stop and return the empirical winner $j$ if it is unique and
$$
\inf_{q\in\mathbb R} U_{ji}(q)\ge K^2/\delta\quad\text{for all } i\ne j.
\tag{29}
$$
This defines a measurable mathematical rule. The infimum may be taken over rationals by continuity, using the unrestricted Gaussian fitted likelihood to dominate on compact $q$ intervals. We analyze the exact integrals and infimum. Efficient numerical certification of the test is a separate question.

Under $\mu_j\le q\le\mu_i$ condition on the entire outside tapes. In the resulting filtration, every fixed ratio process is a nonnegative supermartingale, since a $j$ observation has nonnegative slope against $q$ and an $i$ observation has nonpositive slope. The next reward from either tested tape is still fresh. The **full** sum over all $h$ regardless of availability is therefore a nonnegative supermartingale starting at most at one, since the Cauchy factors are subprobability densities after restriction. It dominates (28) at every time. A wrong answer requires a crossing for the pair of the returned label and the true winner at any fixed intervening $q$. Ville's inequality and a union bound prove the error guarantee.

### 7.3. An estimate uniform over the nuisance mean

We give details of the precision needed in (28). Write
$$
n=N_j+N_i,\qquad P=N_i/n,\qquad
d=m_j-m_i,\qquad \widehat q=m_j-Pd,\qquad
I=I_{j,i}.
$$
A quadratic identity gives
$$
\log R_{ji}(q,D,p)=
I+\frac n2(q-\widehat q)^2
-\frac n2(q-\widehat q+(p-P)D)^2
-\frac{nP(1-P)}2(D-d)^2 .
\tag{30}
$$
In particular $\inf_q U_{ji}(q)\le e^I$ on arbitrary data, evaluating at $\widehat q$. When $P$ is bounded away from zero and one, integration in $D$ at $\widehat q$ improves this to $C e^I/\sqrt n$.

Fix constants $0<c_0<C_0$ and restrict to $c_0 L\le t\le C_0 L$. Suppose the hypotheses of (24) hold, with $\eta_0$ small as needed. Use $j=*$ and let
$$
W=\max_i\max_{s\le \lceil C_0 L\rceil+2}|S_i(s)|/\sqrt L .
$$
Take a fixed $h$ with $2^{-h}<\alpha c_0/2$. Its term is available for large $L$, and its outside estimation error is at most $C W/\sqrt L$. We claim
$$
\left|\log\inf_q U_{ji}(q)-I+\tfrac12\log L\right|
\le C(1+W^2+V_t).
\tag{31}
$$
The upper bound follows already from (30). All constants may depend on the stated interval, and both $P$ and $d$ lie in compact subsets of their open domains.

To lower bound the integral fix $q$, set $b=q-\widehat q$, and restrict $D$ to $[d,d+L^{-1/2}]$. Use $p$ within $c_1 L^{-1/2}$ of
$$
P-\operatorname{sign}(b)\min(|b|/D,\epsilon)
$$
for fixed sufficiently small $\epsilon,c_1>0$. These intervals remain in $(0,1)$. Uniformly over them (30) is at least
$$
I+c L\min(b^2,|b|)-C.
\tag{32}
$$
Indeed if $|b|\le\epsilon D$ the residual in the square is $O(L^{-1/2})$. Otherwise, before the perturbation, the gain in squared distance is $2|b|\epsilon D-\epsilon^2 D^2\ge |b|\epsilon D$, and the perturbation costs $O(|b|/\sqrt L+1/L)$ in squared distance. Restricting to these intervals costs only a factor $c/\sqrt L$ after including the density numerator.

For $|b|$ sufficiently small,
$$
|p-p_0(q,D,z_h)|\le C\left(|b|+\frac{1+W}{\sqrt L}+\frac{1+V_t}{L}\right).
\tag{33}
$$
To see this, at the current mean vector take the design fraction $P^*=w_i(m)/(w_i(m)+w_j(m))$ and $q^*=m_j-P^* d$. Then $p_0(q^*,d,m_{\rm out})=P^*$ by (27), and $|P-P^*|\le C(1+V_t)/L$ by (24). For $K>2$, $q^*$ stays strictly above the highest outside mean, uniformly on the compact neighborhood, as proved by (27). The inverse has bounded derivatives there. If $W/\sqrt L$ or $(1+V_t)/L$ is too large for the neighborhood, (33) holds simply by boundedness after increasing $C$. Thus the denominator in (28) costs at most
$$
C+\log(1+C L b^2)+C(W^2+V_t)
$$
on the log scale, using $\log(1+C(1+V_t)^2/L)\le C'(1+V_t)$. The log term in $b$ is absorbed by (32) with bounded remainder. For $|b|$ bounded away from zero just use the denominator bound $1+L$ and the linear or quadratic gain in (32). This proves (31).

A cruder estimate for all sufficiently large $t\ge c_0 L$ with linear counts and estimates near the truth, without (24), is
$$
\log\inf_q U_{*,i}(q)\ge I-C-\log t-\log(1+L).
\tag{34}
$$
Use the same available term, take widths proportional to $t^{-1/2}$ in both coordinates, and always use the denominator bound $1+L$. In particular the strong law and Theorems 1–3 imply almost sure termination at every fixed confidence level.

## 8. Sampling until crossing

### 8.1. A process with exactly constant drift

Use (20) at the true means, and write $q_i=\mu_*-1/(x\Delta_i)$. Let $Z_{i,t}$ be the cumulative log likelihood ratio of the truth against the comparison that changes just $*,i$ to $q_i,q_i$. With $\Gamma=\Gamma(\mu)$ put
$$
\rho_i=2\Gamma d_i(1+a_i)^2,\qquad Z_t=\sum_{i\ne *}\rho_i Z_{i,t}.
\tag{35}
$$
These weights sum to one, since $d_i(1+a_i)^2=x(a_i+a_i^2)$ and $\sum a_i^2=1$. On a pull of label $i\ne *$ the drift of $Z$ is $\rho_i\Delta_i^2/[2(1+a_i)^2]=\Gamma$. On a winner pull it is $\sum_i\Gamma a_i^2=\Gamma$. Thus $Z_t-\Gamma t$ is a martingale, with conditionally centered Gaussian increments of bounded variance, even before estimates are accurate.

In the regime of (31) all pair scores at time $t$ differ from each other by at most $C(1+V_t)$, by (24), equalization at the estimated design, and bounded count derivatives. Also
$$
I_{*,i}-Z_{i,t}
=\tfrac12\sum_{l\in\{*,i\}}N_l(m_l-\mu_l)^2
-\tfrac n2(\widehat q-q_i)^2 .
$$
The right side has absolute value at most $C(1+W^2)$. Indeed the estimates are within $C W/\sqrt L$ of the truth, the design and its fractions are smooth, and $(1+V_t)/L\le C(1+W)/\sqrt L$ by the tape representation of (23). Combining with (31),
$$
\left|\min_{i\ne *}\log\inf_q U_{*,i}(q)
+\tfrac12\log L-Z_t\right|\le C(1+W^2+V_t).
\tag{36}
$$

### 8.2. Restricting the crossing window

Fix $c_0$ small and $C_0$ large. We show the crossing can be analyzed on $2c_0 L\le\tau\le C_0 L$ with the hypotheses of (24) at both $\tau$ and $\tau-1$, at a cost $O(1)$ in the expectation of $|Z_\tau-A|$.

First, by (30), stopping by $2c_0 L$ requires an empirical pair score at least $L$ there or earlier. At fixed counts the signed standardized contrast is normal with variance one and absolute mean at most $D\sqrt{2c_0 L}$ with $D$ the true range from §2. Choose $c_0$ small. A union bound over count pairs and labels gives probability $C e^{-cL}$ for this event. Next, by (34) and the count and accuracy requirements we have for all $t\ge C_0 L$
$$
\mathbb P(\tau>t)\le\mathbb P(T_\alpha>t)+C e^{-ct}.
\tag{37}
$$
Indeed if counts are linear, exceptions to a fixed accuracy cost exponentially little by the tapes. On accuracy and linear counts all scores are at least a positive constant times $t$. With $C_0$ sufficiently large this gives (29).

In the cases claimed in (25), $\mathbb E T_\alpha<\infty$. Therefore $\mathbb E\tau=O(L)$ and $\mathbb E[\tau{\bf1}_{\tau>C_0 L}]=O(1)$ by (37), tail summation and Markov's inequality. Taking $t_0=\lfloor c_0L/(2M)\rfloor$, all required counts and accuracies from $t_0$ on hold except with probability $O(1/L)$ by the same integrability and the tape bounds. Let $G$ be the intersection of these requirements with the crossing window. The excluded probability is $O(1/L)$ and $\mathbb E[\tau{\bf1}_{G^c}]=O(1)$. Since
$$
\mathbb E(Z_\tau-\Gamma\tau)^2\le C\mathbb E\tau
$$
by stopped martingale isometry, Cauchy–Schwarz yields $\mathbb E[|Z_\tau-A|{\bf1}_{G^c}]=O(1)$.

### 8.3. Controlling selection at the crossing

One cannot insert a random time directly into a fixed-time tail estimate for $V_t$. We give an occupation argument to keep the error bounded rather than logarithmic in $L$. Throughout the argument the underlying allocation is continued even after crossing.

For any $z\ge0$ let $H_z$ be the total number of visits by $Z_t$, $t\ge0$, to $[A-z,A+z]$. Then
$$
\mathbb E H_z\le C(1+z),\qquad
\mathbb E H_z^2\le C(1+z)^2 .
\tag{38}
$$
After a first visit, or conditionally from any visit, the chance of being in the interval $l$ steps later is at most $e^{-c l}$ for $l>4z/\Gamma$, by the conditional exponential bound for the centered increments. Summation gives the first claim also from any visit. Summing over ordered pairs of visits gives the second.

On $G$, (36) at the crossing and one step earlier shows
$$
|Z_\tau-A|\le C(1+W^2+V_\tau+V_{\tau-1}+|\xi_\tau|).
\tag{39}
$$
Here the extra threshold $2\log K$ is included in the constant, and the last term controls the single increment of $Z$. We prove a summable tail for the left side by restricting it to $z\le |Z_\tau-A|\le2z$ for large $z$. In this strip at least one of $W^2,V_\tau,V_{\tau-1},|\xi_\tau|$ must exceed $c z$ for a fixed $c>0$. For $W^2$ the probability is at most $C e^{-c' z}$ by the maximal bound on the entire deterministic tape window. Equivalently one may bound the expected visit count on that event by (38) and Cauchy–Schwarz.

For the other terms consider any possible time $t$ in the strip. Exceeding $c z$ entails a window of some integer length $l\ge1$ ending at $t$ in which
$$
B_{t,l}=\max_i\left|\sum_{s=t-l+1}^t{\bf1}_{A_s=i}\xi_s\right|+|\xi_t|
\ge c'(z+l).
$$
For $V_{t-1}$ extend its witnessing window by the last pull, using the triangle inequality. For $|\xi_t|$ take $l=1$. Given the history at $t-l$, the conditional tail at a threshold $b$ is at most $C e^{-c b^2/l}$ by (23). Moreover $|Z_t-Z_{t-l}|\le C(l+B_{t,l})$ because each centered increment coefficient depends only on the label. In the bin $j\le B_{t,l}<j+1$, the earlier value $Z_{t-l}$ must therefore lie within $2z+C(l+j+1)$ of $A$. Conditioning there and summing over $t\ge l$, (38) bounds the total probability contribution by
$$
C\sum_{l\ge1}\ \sum_{j\ge c'(z+l)-1}(1+z+l+j)e^{-c j^2/l}
\le C' e^{-c'' z}.
$$
The inner sum is over integers. The last estimate follows since $j\ge c'''(z+l)$ for large $z$. This argument charges visits to the enlarged strip **before** the recent noise, so it does not assume independence at the crossing. Summing the strip estimates over dyadic $z$ gives $\mathbb E[|Z_\tau-A|{\bf1}_G]=O(1)$. Together with §8.2 and $\mathbb E Z_\tau=\Gamma\mathbb E\tau$ by isometry and truncation, this proves (25). All constants for distinct means are uniform on the compact sets of (26), by positive minimum separation and bounded range.

### 8.4. The local minimax lower bound

For completeness we show why the coefficient $1/2$ cannot be lowered uniformly on even a small open set. We use the same Gaussian comparison identity as in (35). Take a closed cube of positive side length in the interior of $\mathcal U$ with constant winning label. Give $\mu$ the uniform prior $\Pi$ there. If the displayed supremum in (26) is infinite there is nothing to prove. Otherwise let $P_\mu$ denote the law of the stopped history, including the recommendation, and $Q_i$ the comparison law at the tie in (35), allowing nontermination. The likelihood identity gives
$$
\Gamma(\mu)\mathbb E_\mu\tau
=\sum_i\rho_i(\mu)\,{\rm KL}(P_\mu\Vert Q_i).
\tag{40}
$$
It follows by summing the finite-history log likelihoods and using the zero expectation of the centered stopped sums. Under $Q_i$ the chance of ever returning the original winner is at most $\delta$ by approximation with unique different winners, first at any finite time and then letting time go to infinity.

For each $i$ tilt $\Pi$ by $\rho_i/\mathbb E_\Pi\rho_i$. Condition on $Y=(q_i,\mu_{\rm out})$ under this tilted prior. The comparison law is now fixed. The conditional average of the KL divergence equals the divergence of the conditional mixture from that fixed law plus the conditional information about $\mu$ in the stopped history $\mathcal H$. The first term is at least $\operatorname{kl}(1-\delta,\delta)\ge L-C$ by the recommendation event. We show that the information term, averaged in $Y$, is at least $\tfrac12\log L-C$.

Under the tilt the vector $(Y,\Delta_i)$ has bounded density on a compact set, by the change of variables (27) whose derivative is uniformly positive on the cube. The conditional differential entropy of $\Delta_i$ given $Y$ is bounded below by a constant, since the joint entropy is bounded below and the marginal entropy of $Y$ is bounded above. Also $\Delta_i$ can be estimated from $\mathcal H$ with mean square error $O(1/L)$ under the tilted prior. Indeed both labels $*,i$ receive at least $\lfloor cL\rfloor$ pulls except with probability $C e^{-c'L}$ uniformly on the cube. For either label, change only its mean a bounded distance so another unique label is best (all means are distinct). The event of returning the original winner while taking fewer pulls of the changed arm is determined by the first $\lfloor cL\rfloor$ entries on that tape, the other tapes, and any seed. Its probability under the change is at most $\delta$. The second moment of the tape likelihood ratio is bounded by $\exp(CcL)$ under the changed law. Use Cauchy–Schwarz with small $c$ and add the original error probability. Thus we can take a difference of the first $\lfloor cL\rfloor$ averages when available and zero otherwise. Its mean square error is bounded using the unconditional fixed-prefix variance plus the exceptional probability times a constant.

The Gaussian maximum-entropy bound applied to the residual, or nonnegativity of KL to a normal density centered at this estimate with variance $C/L$, yields
$$
I(\mu;\mathcal H\mid Y)\ge I(\Delta_i;\mathcal H\mid Y)
\ge \tfrac12\log L-C .
$$
This argument uses only the averaged conditional entropy. It does not require a uniform lower bound on an individual fiber length near the boundary of the cube. Average (40) under $\Pi$ and sum with the weights $\mathbb E_\Pi\rho_i$, which add to one. We obtain (26).

## 9. Which procedures can finish early?

There is a pointwise conclusion about quantiles even when the expected transient is infinite. Define the coefficients of the centered increments of (35) by
$$
b_*=\sum_i\rho_i(\mu_*-q_i),\qquad
b_i=\rho_i(\mu_i-q_i)\quad(i\ne *),
\qquad
\sigma^2=\sum_{l=1}^K w_l(\mu)b_l^2,\qquad s_0=\sigma\Gamma^{-3/2}.
$$
Here $\sigma>0$. For $x\in\mathbb R$ put $t(x)=\lfloor L/\Gamma+x s_0\sqrt L\rfloor$.

**Theorem 6 (optimal quantiles and moderate deviations).** For *every* fixed unique-winner instance,
$$
\lim_{L\to\infty}\ \sup_{\mathcal P}
\mathbb P_\mu(\tau_{\mathcal P}\le t(x))=\Phi(x)
\qquad (x\in\mathbb R).
\tag{41}
$$
The procedure (28)–(29) with the allocation (1) attains this limit at every such instance simultaneously, even at $\lambda=0$ with inferior ties. If $z=z_L\to\infty$ and $z=o(\sqrt L)$, then
$$
\begin{aligned}
\lim_{L\to\infty}\ z^{-2}\log\sup_{\mathcal P}
\mathbb P_\mu(\tau_{\mathcal P}\le t(-z))&=-1/2,\\
\lim_{L\to\infty}\ z^{-2}\log\inf_{\mathcal P}
\mathbb P_\mu(\tau_{\mathcal P}>t(z))&=-1/2.
\end{aligned}
\tag{42}
$$
The policy classes are as in (26). For distinct means (1) and (28)–(29) attain both limits in (42). For arbitrary ties we give an attaining procedure for (42) using an additional initial batch depending on the deviation scale. The batch is used only for this last attainment claim.

### 9.1. A policy-independent comparison

Use the same independent noise tapes under the truth and define
$$
n_l^\circ=\lfloor Lw_l(\mu)/\Gamma\rfloor,\qquad
M^\circ=\sum_{l=1}^K b_l S_l(n_l^\circ).
$$
The distribution of $M^\circ$ is normal with variance $\sigma^2 L/\Gamma+O(1)$, regardless of policy. Set $z=1$ for the central limit argument and use the $z$ of (42) otherwise. Write $h=z\sqrt L$. Call probabilities negligible if they are $o(1)$ in the first case and have logarithm divided by $z^2$ tending to $-\infty$ in the second.

For any correct procedure, any fixed $C_0$ and any $\epsilon>0$, outside a negligible exception,
$$
\tau\le L/\Gamma+C_0 h
\quad\Longrightarrow\quad
\Gamma\tau+M^\circ\ge L-\epsilon h .
\tag{43}
$$
All negligible bounds here are uniform over policies. For any fixed alternative $\nu$ in the closure of instances with a different unique best label, the probability under $\mu$ of stopping with log likelihood ratio against $\nu$ below $L-u$ is at most $\delta+e^{-u}$, by splitting on the answer and using the comparison law. Set $u=\epsilon h/2$, which dominates $z^2$. Apply this to the finite set of comparisons in (35), giving $Z_\tau\ge L-u$ outside a negligible event.

On the premise of (43), for every fixed $\eta>0$ we also have
$$
\max_l |N_l(\tau)-n_l^\circ|\le\eta L
\tag{44}
$$
outside an exception of probability $C_\eta e^{-c_\eta L}$. Indeed among vectors $v\ge0$ of total at most $1/\Gamma$ the unique one satisfying
$\sum_l v_l(\mu_l-\nu_l)^2/2\ge1$ for every unique different winner $\nu$ is $w/\Gamma$, by §6. Zero coordinates cannot be feasible, by moving just such a coordinate and taking limits to break any ties. Compactness gives finitely many strict alternatives violating the inequalities by some common positive amount on the set of vectors at distance at least $\eta/2$ from $w/\Gamma$ in maximum norm. The strict violations persist with a sufficiently small fixed relaxation of the total, again by compactness. Use the preceding likelihood bound for these alternatives with $u$ a sufficiently small fixed multiple of $L$. The centered terms through the prescribed time are all smaller than that multiple of $L$ except with exponentially small probability by the tape maximal inequalities. Apply the resulting constraints to $N(\tau)/L$ to obtain (44).

Forward and backward maximal inequalities now show that replacing the centered part of $Z_\tau$ by $M^\circ$ costs at most $\epsilon h/2$ except with probability bounded by
$$
C_\eta e^{-c_\eta L}+C\exp(-c\epsilon^2 z^2/\eta)
$$
on the premise of (43). The constants in the second term are independent of $\eta$. Taking a limit superior and then sending $\eta$ to zero proves negligibility. This proves (43).

For the central limit, (43) gives the upper bound in (41) on letting $\epsilon$ decrease to zero. For the early probability in (42) it gives the upper bound by a normal tail. For the late probability, the event
$$
M^\circ<-\Gamma s_0 h-2\epsilon h
$$
forces $\tau>t(z)$ apart from a negligible event. This gives the lower bound in the second line of (42), by $\Gamma s_0=\sigma/\sqrt\Gamma$ and then $\epsilon\downarrow0$.

### 9.2. Hitting the bounds

For distinct means use the unmodified allocation. For the central limit, with or without ties, the same allocation suffices. At deterministic $t=t(x)$ or $t=t(\pm z)$ we claim
$$
\left|\min_{i\ne *}\log\inf_q U_{*,i}(q)+\tfrac12\log L
-\Gamma t-M^\circ\right|\le\epsilon h,\qquad B=*
\tag{45}
$$
apart from a negligible event. Indeed (36) applies there with the required probability by §§2–5 and the tape bounds. For moderate deviations with distinct means the exception from transient and mean accuracy is exponentially small in $L$. Also $W^2+V_t>\epsilon' h$ has negligible probability by (23) and maximal inequalities, since $h/z^2\to\infty$. For (44) at time $t$ use (24) and consistency, with probability of a fixed fractional error in counts exponentially small in $L$ for distinct means. The preceding maximal argument for replacement by $M^\circ$ then applies unchanged. At $t$, (45) gives a sufficient condition for stopping by that time in terms of $M^\circ$ alone up to $\epsilon h$ and a deterministic $O(\log L)$ offset. With $\epsilon\downarrow0$ this attains the opposite bounds in (41) and (42).

To achieve (42) for arbitrary ties, first sample each arm $\lceil h\rceil$ times in round-robin order. Thereafter use (1), with test (29) after initialization. For each $\delta$ the balanced initialization satisfies (7) and provides a fixed integer starting time. The arguments of §§2–5 for almost sure linear growth continue to apply at sufficiently late times, since these initial counts are then smaller than all the thresholds used in the interval arguments. The error argument is unchanged.

At $t_0=K\lceil h\rceil$ and thereafter all counts are at least $h$, so all means are uniformly within any fixed small tolerance except with probability $C e^{-ch}$, negligible on this scale. On this event the correct leader is never displaced. For every $s\ge C_1 t_0$ there is a nonwinner at count at least $bs$ by (7), and its pull from count $\lceil bs\rceil-1$ after initialization is a challenger against the winner. Under fixed small mean tolerance its score is at least $c s$, as in §2. Every other label then has count at least $c' s$ since its score is at most a fixed multiple of its count plus $\lambda\log s$. Here $C_1,c'$ do not depend on $L$. Thus (24) can be used from $C_1 t_0$ with fixed constants after decreasing the mean tolerance. Since $t_0=o(L)$ this proves (45) with negligible exceptional probabilities. No knowledge of the gaps is needed. The extra initial observations for this extension do not enter (41), (25), or the answer to the original exploration question.
