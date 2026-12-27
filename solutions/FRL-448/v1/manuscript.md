# Two actions and perturbed coins can keep Howard iteration slow

## 1. Answer

Yes. The lower bound survives changes to **every** positive probability, even when each decision is binary and each random transition starts as a fair coin.

**Theorem.** For each integer $d\ge 1$ there is a reachability Markov decision process on
\[
                 N=32d^2+62d+21
\]
states, a specified initial policy and two absorbing states, one the goal. Every other state has either two deterministic actions or one action tossing a fair coin. Under every support-preserving row perturbation of size at most $1/(256d)$, Howard's simultaneous strict-improvement algorithm takes exactly
\[
                 (d+19)2^d-(5d+19)
                 \tag{1}
\]
rounds. The entire policy sequence is the same. At a tie the current action stays in place. Every policy reaches one of the absorbing states almost surely.

In particular the claim in the question holds with radius $1/N$ for sufficiently large $d$. In fact a radius $1/(64\sqrt N)$ works, and the number of rounds is at least $\exp((\log 2)\sqrt N/11)$. The proof uses $32d^2\le N\le115d^2$. Each model has at most $2N$ state-action pairs. The robustness is pointwise, so every distribution supported on the indicated perturbations inherits the bound.

### Relation to earlier counters

The question is from [Christ and Yannakakis, §7](https://arxiv.org/pdf/2212.00083v1#page=37). Their [Theorem 3](https://arxiv.org/pdf/2212.00083v1#page=26) gives a robust lower bound for a total-reward construction. Their [Theorem 4](https://arxiv.org/pdf/2212.00083v1#page=30) gives an exponential worst-case bound for reachability, and they also study single-switch rules. We use the idea of a delayed bit and two stages to keep a newly set bit out of the old readout during a reset. The relevant precursors include [Fearnley's delayed improvements](https://arxiv.org/pdf/1003.3418v1) and the [bit and appeal construction](https://arxiv.org/pdf/2212.00083v1#page=14) of Christ and Yannakakis.

The difficulty is to force the order of the switches using only probabilities, when any directly specified tiny probability might be set to zero. In the construction below the only comparisons between nearly equal numbers use either a common endpoint or a chain of probabilities bounded away from zero. Each inactive bit has a list of binary decisions. It takes one round to reset the whole list, but the number of rounds needed to traverse it grows with the bit index. A small probability suppresses one alternative while the list is incomplete. Once the list transmits, a feedback equation cancels that same small probability exactly. A single chain of binary comparisons reports the maximum in the required round. No choice among a growing number of actions is needed.

## 2. The transition graph

Write each state name also for its probability of hitting the goal under the current policy. The goal and the other absorbing state have values $1$ and $0$. A fixed state $Z$ tosses a coin between them. The notation
\[
             R_k(u,v)
\]
means $k$ fresh coin states. A head continues toward $u$, which is reached after $k$ heads. The first tail goes to $v$. After any allowed perturbation the entry value is $p u+(1-p)v$, where $p$ is the product of the $k$ head probabilities on that chain. This identity holds even if one exit leads back to the entrance. Different chains may be perturbed differently.

A pair $[u,v]$ denotes a decision state whose action zero goes to $u$ and whose action one goes to $v$. Its value is its **selected** successor's value. One round evaluates the entire current policy exactly, then switches each decision with a strictly better opposite action. All decisions use that same old evaluation. The perturbation convention keeps the deterministic actions deterministic.

Number the bits from $1$ (least significant) to $d$. Set
\[
 \begin{split}
  k_i&=12(d-i)+6,\qquad t_i=2^{-k_i},\\
  L_i&=d+4i+8,\qquad M=12d+6,\qquad K=M+L_d .
 \end{split}                                                        \tag{2}
\]
Let $D_{d+1}=W_0=Z$, $X=W_d$ and $Y=D_1$. These equalities are aliases for states. A common list of fixed coin states is given by
\[
 P_0=0,\qquad
 P_j=R_1(P_{j-1},X)\quad (1\le j\le K+4),\qquad F=P_{K+4}.
 \tag{3}
\]
Thus $P_j$ uses the **same earlier list** for every reference to $P_{j-1}$. In particular $P_j=(1-p_j)X$, where $p_j$ is the product along the first $j$ coins.

Here is the entire remaining graph. A symbol on the right denotes the indicated state even when it occurs later in the table.

| State | Successors or coin chain | Role |
| --- | --- | --- |
| $U_i$ | $R_{k_i}(1,D_{i+1})$ | Raise the suffix value |
| $S_i$ | $R_{k_i+6}(0,B_i)$ | Charge for displaying bit $i$ |
| $H_i$ | $R_{K+10}(U_i,T_{i,L_i})$ | Delay an improvement |
| $B_i$ | $[F,A_i]$ | Reset or use the selected input |
| $A_i$ | $[Y,H_i]$ | Read the old value or close the cycle |
| $T_{i,j}$ | $[P_{M+j},T_{i,j-1}]$ | Forward one position, $1\le j\le L_i$, $T_{i,0}=B_i$ |
| $C_i$ | $[D_{i+1},S_i]$ | First stage of the suffix readout |
| $D_i$ | $[D_{i+1},C_i]$ | Second stage of the suffix readout |
| $W_i$ | $[W_{i-1},S_i]$ | Maximum along the prefix |

Start every decision at action zero. For the count, the private coin chains have $\sum_i (2k_i+6+K+10)=29d^2+30d$ states. The common list has $K+4=17d+18$ states. The decisions number $\sum_i(5+L_i)=3d^2+15d$. Adding the two sinks and $Z$ gives the claimed $N$.

Every selected graph has a positive-probability path from every state to a sink. In particular $S_i$ can reach failure, $U_i$ can reach success, and $H_i$ can reach $U_i$. Each $P_j$ can reach failure. From the $W$ list one reaches $Z$ or some $S_i$, and the same holds for the $C,D$ lists. This covers both choices of $A_i$ and $B_i$, and then all of $T$. The internal coin states have the same property. In a finite graph, fixing the policy and taking the minimum probability over one such path per state gives a positive probability of absorption within $N$ steps from every state. Iterating proves the almost sure claim and uniqueness of the solution to the selected value equations with the sink values fixed.

## 3. Margins that hold throughout the perturbation box

Each chain used in the construction has length at most $17d+24\le41d$. Write $\rho_i,\kappa_i,\alpha_i$ for the success products defining $U_i,S_i,H_i$. For any product of length $l$ under consideration, including in (3),
\[
              \tfrac12\,2^{-l}\ \le\ p\ \le\ 2\,2^{-l}.             \tag{4}
\]
Indeed the factors relative to the fair probability lie between $1-1/(128d)$ and $1+1/(128d)$. Bernoulli's inequality gives a product lower bound of $1-41/128>1/2$ for the relative factors. The upper bound follows since $1+x\le1/(1-x)$ here.

Write $\tau=2^{-M}=t_1/4096$. In particular
\[
 \tfrac12 t_i\le \rho_i\le 2t_i,\qquad
 t_i/128\le\kappa_i\le t_i/32,\qquad
 \sum_{j<i} 2t_j < t_i/2000 .                                    \tag{5}
\]
The last bound uses $2/(4096-1)<1/2000$. The losses $\kappa_i$ are strictly increasing in $i$ for every perturbation.

### The value of a word

For any set $I$ of currently displayed bits, compute reference values from the top down. Start with $z_{d+1}=Z$. For $i=d,\ldots,1$, put
\[
 u_i=z_{i+1}+\rho_i(1-z_{i+1}),\qquad
 s_i=(1-\kappa_i)u_i,\qquad
 z_i=\begin{cases}s_i&i\in I,\\ z_{i+1}&i\notin I.\end{cases}
 \qquad x=z_1.                                                    \tag{6}
\]
An unused $s_i$ in (6) is a candidate for adding that bit. The actual $S_i$ for an inactive bit is evaluated from its own $B_i$.

All $z_i$ and $u_i$ lie in $[2/5,3/5]$. For the upper bound, none can exceed $Z+\sum_i 2t_i<3/5$, since $Z$ is within $1/256$ of $1/2$ and $t_d=1/64$. For the lower bound, at every index
\[
 u_i-z_{i+1}\ge t_i/5,\qquad
 u_i-s_i=\kappa_i u_i\le t_i/32,\qquad
 s_i-z_{i+1}>t_i/8.                                              \tag{7}
\]
Thus the suffix values only increase on descending the indices and are at least $Z$. In particular $u_i-s_i\ge t_i/320$. Three comparisons will be used repeatedly.

* If $i\in I$ then $u_i>x$ since the distance from $s_i$ to $x$ is less than $t_i/2000$. The largest displayed $s_i$ occurs at $\min I$.
* If $i\notin I$ and $B_i\le x$, then $S_i\le(1-\kappa_i)x<z_{i+1}$. Indeed the loss on $x$ is at least $t_i/320$ and $x-z_{i+1}<t_i/2000$.
* For $k=\min(\{1,\ldots,d\}\setminus I)$, setting $k$ and clearing all smaller bits changes the reference root from $x$ to $x'=s_k$. Here
\[
          x'-x>t_k/9,\qquad u_j\le x+t_j/32\quad(j<k).             \tag{8}
\]
For the first inequality apply (7) and subtract at most the sum in (5). For the second use $s_j\le x$ since $j<k$ is set. No comparison subtracts independently approximated copies of a higher-bit contribution. The suffix starting above $k$ is literally shared.

### Clocks

Whenever $2/5\le X\le3/5$, the local clock offers $P_{M+j}$ increase strictly in $j$, and
\[
 X-\tau\le P_{M+1}<\cdots<P_K<F<X,\qquad
             P_K+\alpha_i<F .                                  \tag{9}
\]
For the last inequality use
\[
 F-P_K\ge X(1/2-2/16)2^{-K},\qquad \alpha_i\le 2^{-K}/512 .
\]
Also, if a clock ends in its local offer, its $H_i$ satisfies
\[
                  X-2\tau < H_i < F.                            \tag{10}
\]
Indeed $H_i$ differs from that offer by at most $\alpha_i<\tau$.

Call action one on the clock **forward**. When only a prefix of length $r<L_i$ is forward and $B_i\ge F$, the first local position switches and all others stay as they were. The preceding value is $B_i$ at each forward position and at the first local one. Every later position sees a strictly smaller local offer immediately before it. When instead $B_i<P_{M+1}$ every position strictly prefers local, since each predecessor is either $B_i$ or an earlier offer. These are simultaneous comparisons.

If the clock is all forward and $B_i,A_i$ both take action one, then
\[
               B_i=A_i=H_i=(1-\alpha_i)B_i+\alpha_i U_i .
\]
Its unique solution is $B_i=U_i$. If $B_i$ goes to $A_i$ and $A_i$ still goes to $Y$, then $H_i-Y=\alpha_i(U_i-Y)$ with the same all-forward clock. The sign of this quantity can initiate a large value jump in one policy update.

## 4. Policies between increments

We give the switch sequence. The equalities used in this description are equalities of selected paths or consequences of the selected equations. In particular the two alternatives of an inactive $D_i$ will often have exactly equal values. The tie rule matters.

Represent the integer $b$ by the set $I$ of positions of its ones, with weights $2^{i-1}$. Let $h=\min I$ when $I$ is nonempty and $h=0$ otherwise. Until the last word, write $k$ for the smallest missing bit. Set the age $r$ of a word to zero at initialization or just after the preceding reset round. Age $r$ means the policy before the next round. For $0\le r\le L_k$ the policies are as follows.

1. At an active bit $i\in I$, $B_i,A_i,C_i,D_i$ and its entire clock take action one.
2. At every inactive bit exactly the first $r$ clock positions take action one. The $B_i$ states choose $F$ until age $h+1$, then choose $A_i$. Their $A_i$ states choose $H_i$ for $r<h$, then $Y$.
3. At an inactive position $i$, $C_i,D_i$ both take action one exactly when $i<h-r$. Else both skip directly to $D_{i+1}$.
4. If $I$ is empty, all $W_i$ choose their predecessor. Otherwise $W_1$ chooses $S_1$, $W_h$ chooses $S_h$ and all other positions choose their predecessor. If $h=1$ this specifies just one choice of a displayed score.

For the empty word at age zero this gives the prescribed initial policy. We verify the evolution through the ages and then show that the three rounds starting at $L_k$ produce the next word.

### During the first few rounds

For any active bit (6) gives its actual $B_i=u_i$ and $S_i=s_i$. To see this, the clock and feedback equation give $B_i=U_i$. Every position at or above $h$ has the correct suffix action on $D_i$, so induction from $Z$ yields the reference values for that part of the graph. For a nonempty word $W_h$ takes $S_h$ and its value reaches $W_d$. For the empty word $W_d=Z$. Thus $X=x$ in all cases.

If $r<h-1$, the positions $1$ through $h-r-1$ still have both suffix actions set. Their principals $B_i$ take $F$, and
\[
                  Y=S_1=(1-\kappa_1)F<X-2\tau.                   \tag{11}
\]
Indeed $F>2/5$ since $X\ge Z\ge 1/2-1/256$ and $X-F<\tau$, so the loss is at least $t_1/320$. If $r\ge h-1$ or $I$ is empty, all the inactive suffix actions skip and $Y=X$. In this paragraph and the following age comparisons a negative bound such as $h-1$ for $h=0$ is read as an integer.

Every inactive clock still ends locally for $r<L_k$. Hence $H_i<F$ by (10). While (11) holds, $A_i$ prefers $H_i$ to $Y$, and $B_i$ prefers $F$ to the current $A_i$. When $Y$ first equals $X$ at age $h-1$ for $h>0$, $A_i$ switches to $Y$ and $B_i$ still sees the old $H_i<F$. In the next round $B_i$ switches to $A_i$. At the initial empty word $A_i$ already chooses $Y$ and $B_i$ switches in the first round. These switches prove the timing in item 2. In particular, at each of these evaluations all inactive principals have the same value, either $F$ or $X$. Both choices let their clocks advance one place per round. Active $B_i=u_i>X$ and $H_i=u_i>Y$ keep their choices. Their clocks remain forward.

### Clearing lower suffix choices

Suppose some inactive suffix choices still take action one. Let $m=h-r-1\ge1$ be their largest index. At those positions $D_i=C_i=S_i$. Their values decrease strictly from $1$ to $m$ because they use a common $B_i=F$ and increasing losses $\kappa_i$. Also $D_{m+1}=X$. Hence at $m$ both decisions switch to $D_{m+1}$. Below $m$ both keep their current actions since $S_i>S_{i+1}=D_{i+1}$. This clears exactly one position per round.

Every already cleared inactive position keeps its choices. Its suffix successor is $z_{i+1}$, the candidate $S_i$ is smaller by (5)–(7), and $D_i$ sees $C_i=D_{i+1}$, a tie. Every active position strictly prefers the selected score to skipping by (7). These comparisons justify item 3 for the next age.

### Checking the prefix choices

When $I$ is empty all $S_i<Z$. If $h=1$ then $S_1=x$, above all the other scores by (6)–(7). When $h>1$, the lower inactive scores decrease strictly from $S_1$ through $S_{h-1}$ and all are below $x$. Furthermore
\[
              S_1\ge x-\tau-t_1/32>Z
\]
since $x-Z>t_h/8$ and $t_h\ge4096t_1$. At $h$, $S_h=x$, which exceeds every later score. Thus all the choices on $W$ are optimal. This proves item 4 without a waiting time for the prefix comparisons. The interval argument now applies through age $L_k$, at which all the early changes are long past because $L_k>d+1$. Each earlier round changes at least one clock.

## 5. The three rounds that increment the counter

In this section $x$ and $x'$ refer to (8). The higher inactive clocks continue to advance during the first two rounds. At their end every such clock still has a local last position since $L_i\ge L_k+4$ for $i>k$.

### First round, from age $L_k$

Exactly one inactive clock is all forward, the one at $k$. At the current policy $B_k=A_k=Y=x$. Its alternative at $A_k$ has advantage $\alpha_k(u_k-x)>0$ by (8). The other inactive clocks are incomplete, so the only switches are $A_k$ and the first local position of each of those clocks. In the next evaluation $B_k=U_k=u_k$ by the feedback equation and $S_k=s_k=x'$.

### Second round, from age $L_k+1$

The suffix still skips $k$ and hence $Y=x$. The new score has yet to reach $X$. Here is why the binary prefix takes exactly one update.

* If $k>1$, position one was active and all later $W$ positions were forwarding. They still deliver $x$. Only $W_k$ sees a better alternative, namely $S_k=x'$.
* If $k=1$ and the old word was empty, all $W$ positions were forwarding $Z$. Only $W_1$ sees a better alternative.
* If $k=1$ and the old word was nonempty, its least active position $h$ exceeds one. $W_1$ already selects $S_1$ and the positions through $h-1$ now transmit the new $x'$. The choice of $S_h$ at $W_h$ still delivers the old $x$ to the root. Just $W_h$ switches, to forwarding.

In each case the new selector policy will display $x'$ after the round. The other scores do not change in this evaluation. The old active bits use the old suffix, higher inactive bits read $Y$, and only $k$ has closed its cycle. $C_k$ switches because $S_k>D_{k+1}$. Crucially $D_k$ sees a tie, since the selected action of $C_k$ still leads to $D_{k+1}$. At $k$, $B_k=H_k=u_k>x'>x$ protects both decisions and the clock. All remaining comparisons are the old ones, except for the advancing higher clocks.

### Third round, from age $L_k+2$

Now $X=x'$ while $Y=x$. $C_k$ selects $S_k$, but $D_k$ still selects $D_{k+1}$. The principal values are $u_k$ at $k$, the unchanged $u_j$ at old active bits and $x$ at higher inactive bits. The $W$ list is already choosing the correct prefix maxima. $D_k$ switches, and $C_k$ keeps its choice. All lower suffix decisions are still set, since $D_k$ still skips and the old chain is unchanged. All higher suffix choices remain optimal. For a higher inactive position this also follows by comparing its principal $x$ with $x'$ and applying the inactive-score inequality to the new word.

By (8), for $j<k$ one has $B_j\le x+t_j/32<x'-2\tau$. At an inactive position $j>k$ one has $B_j=x<x'-2\tau$. Thus at **all** positions that should be inactive in the new word, $B_j$ sees the old $A_j$ below the new $F$ and switches to $F$. Each such clock switches or stays local throughout by (9). At the lower bits $H_j=u_j>x=Y$, so their $A_j$ stay at $H_j$. At higher inactive bits (10) gives $H_j>x'-2\tau>x$, so their $A_j$ switch to $H_j$. This last change happens simultaneously with the choice of $F$ at $B_j$. The decisions do not use each other's new values.

At $k$ and the higher active bits $B_j=u_j>x'$ by the active-score inequality for the new word. Their feedback choices and clocks persist. The result is exactly the policy of §4 at age zero for
\[
                      I'=\{k\}\cup\{j\in I:j>k\}.
\]
In particular, every lower $C,D$ pair still takes action one, ready for the clearing sequence. If $k=1$, there are no such pairs. The prefix choice at $1$ is already correct when $k>1$, since its new score exceeds $Z$ as proved in §4.

## 6. Counting and scope

The operation $I\mapsto I'$ adds one to the binary integer, so every word is visited in order. At the all-ones word all clocks are forward, all principal and suffix pairs select action one, and only $W_1$ selects its local score. Equations (6)–(9) show directly that no strict improvement is available. Each previous word contributed exactly $L_k+3$ change rounds. A carry into position $k$ occurs $2^{d-k}$ times, because the lower positions and the zero at $k$ are prescribed while the higher positions are free. Hence the total is
\[
       \sum_{k=1}^d 2^{d-k}(d+4k+11)=(d+19)2^d-(5d+19),
\]
as asserted.

The invariant fixes actions, including at every tie. This is why perturbations can be chosen adversarially even at many different probability scales. In fact an adversary could change the coins within the box before each evaluation, as long as that evaluation and all its comparisons use the same probabilities. The strict gaps can be exponentially small. The claim concerns exact Howard updates. It does not assume a numerical stopping tolerance, allow new edges at originally zero entries, or establish a constant perturbation radius.
