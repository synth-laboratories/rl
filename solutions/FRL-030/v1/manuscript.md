# Greedy improvement can fail after repeated excursions

## Abstract

He and coauthors ask whether two policy improvement results for single excursions extend to repeated switching. We address the weak statewise guarantee for one deployment. For every interior discount and every interior pair of switching parameters there is a deterministic four-state decision process with two actions in which the switching controller dominates the baseline. The unique stationary policy greedy for its exact value is strictly worse than the baseline at one state. The second policy used in switching can itself be uniquely greedy at the baseline. The loss comes from evaluating a continuation with the wrong preceding mode. We give a numerical instance and a parameterized construction. The claim concerns exact policy evaluation and one greedy step.

## The two evaluation rules

In a finite discounted Markov decision process, write $T_a v(s)=r(s,a)+\gamma\mathbb E[v(S')\mid s,a]$. Let $T_p$ average this over the stationary policy $p$. Fix $0<\gamma,\beta,\lambda<1$. The baseline $\mu$ has value $v=T_\mu v$. Choose a policy $\pi$ satisfying $T_\pi v\ge v$ statewise.

Before each action sample a mode. After mode one, choose mode one with probability $\beta$. After zero, choose it with probability $q=(1-\lambda)\beta$. Use $\pi$ in mode one and $\mu$ in mode zero. Let $u,w$ be the values conditional on the preceding mode being one or zero. Thus the initial value is $u$ and

$$
\begin{aligned}
u&=\beta T_\pi u+(1-\beta)T_\mu w,\\
w&=qT_\pi u+(1-q)T_\mu w.
\end{aligned}
$$

Conditioning on the first choice gives these equations even when the policies happen to select the same action. The pair map is a contraction in the joint maximum norm. Bounded discounted tails identify its unique solution with the expected return. Iteration from $(v,v)$ gives $u,w\ge v$ by monotonicity.

The question is whether a stationary $g$ greedy for $u$ must satisfy $v_g\ge v$. The improvement argument would work if $T_g u\ge u$. But $g$ compares actions with continuation $u$, while the controller values the baseline branch with continuation $w$. The following example fails the conclusion itself.

## An exact example

Take all three parameters equal to $1/2$. Entries give immediate reward and next state. The baseline takes action zero everywhere. The final two columns give the policies greedy for $v$ and $u$, respectively.

| State | Action 0 | Action 1 | $u$ | $w$ | $\pi$ | $g$ |
|---|---|---|---:|---:|---:|---:|
| $d$ | $0,d$ | $-159,x$ | 0 | 0 | 0 | 1 |
| $x$ | $0,y$ | $312,d$ | 324 | 330 | 1 | 1 |
| $y$ | $0,z$ | $384,d$ | 576 | 672 | 1 | 0 |
| $z$ | $0,d$ | $6144,d$ | 3072 | 1536 | 1 | 1 |

The baseline is worth zero. At $x$, switching prices the baseline branch at $672/2=336$. Ordinary greedy selection prices it at $576/2=288$ and instead takes 312. At $d$ the estimated gain of entering is $-159+324/2=3$. On deployment the actual value solves

$$
v_g(d)=-159+\tfrac12(312+\tfrac12v_g(d))=-4.
$$

## Every interior triple

Keep the transitions. Replace action-one rewards in table order by $-L,R,J,K$. Set

$$
\begin{aligned}
h&=1-\gamma^2, & K&=8h, & J&=4\gamma qh,\\
Y&=(2-\beta)J, & W&=(2-q)J, & R&=\gamma(Y+W)/2,\\
b&=(1-\beta)\gamma^2q(\beta-q), &&& L&=\gamma(R+bh).
\end{aligned}
$$

All these quantities are positive and $W>Y$. The first greedy policy is forced by the signs of the immediate rewards, since $v=0$. It takes action zero only at $d$. At $d$ both modes stay and earn zero. At $z$ the values are $\beta K,qK$. At $y$ the baseline continues to $z$ and the target takes $J$. Substitution gives $u(y)=Y$ and $w(y)=W$, since $\gamma qK=2J$. Therefore at $x$

$$
\begin{aligned}
u(x)&=\beta R+(1-\beta)\gamma W=R+2bh,\\
w(x)&=qR+(1-q)\gamma W.
\end{aligned}
$$

Indeed $(1-\beta)\gamma(W-Y)/2=2bh$. The ordinary greedy choices are strict. At $d$ the gain from action one is $\gamma bh$. At $x$ we have $R>\gamma Y$. At $y$ the gain from action zero is $\gamma\beta K-J=4\gamma h(2\beta-q)>0$. At $z$ action one gains $K$. Consequently $g$ alternates between $d$ and $x$ when started at $d$, and

$$
v_g(d)=\frac{-L+\gamma R}{1-\gamma^2}=-\gamma b<0.
$$

This refutes the guarantee throughout the open parameter cube. Multiplying the rewards at the half-parameter point by 1024 gives the table. Any common positive rescaling and common additive shift preserve the greedy comparisons and the sign of the performance difference.

## What the proof establishes

[He et al., Definitions 3.1–3.2 and Theorems 3.5–3.7](https://arxiv.org/pdf/2611.13275v1#page=4) specify the switch and the single-excursion result. Their [Proposition C.2](https://arxiv.org/pdf/2611.13275v1#page=19) shows why a sufficient inequality can fail. In their example greedy deployment still improves on the baseline. Here deployment itself loses.

In [the Lean file](lean/Solution.lean), `checkedBadIteration` proves the stronger construction above. Greediness at $v$ implies the local hypothesis by comparison to the baseline action. The separate `checkedBadUpdate` proves the exact local-improvement formulation directly, using a different choice of target and rewards. Both include uniqueness of evaluation and the final greedy policy. The argument uses no claim about eventual convergence, approximation from samples or the single-excursion endpoint. A natural remaining question is what extra continuation information suffices for safe deployment.

[Prior work](review/literature.md) · [Scope correspondence](review/scope.md) · [Version and credits](README.md)
