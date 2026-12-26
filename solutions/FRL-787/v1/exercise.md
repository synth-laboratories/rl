# Worked examples for finite-memory POMDP control

These examples illustrate the support condition, the witness tail, and the active-probe and tracking bounds in [the manuscript](manuscript.md).

*Human technical review is pending. No priority claim is made.*

### Reference definitions

The persistent memory cardinality is $J=2^B$. The current observation is a free input to a decision. A witness label is defined from the true filtered belief, with an injective optimal action map for each witness observation. $E_J(p)=\sum_{i>J}p_{(i)}$ is the resulting classification error with a freely chosen single-stage encoder and decoder.

## Common mistakes

1. **Treating an impossible observation as infinite TV sensitivity.** The exact correction is constant when the observation is feasible at only one state. Infinite sensitivity can occur when tiny prior mass moved between two feasible states survives correction and all other mass is removed.
2. **Charging only the diameters of individual action kernels.** These control prediction error under the same action. A single grid must cover the predictions across all actions.
3. **Counting current readout as persistent memory.** A freshly revealed label can be guessed even when its label is outside the register's codebook.
4. **Using a stationary or deterministic restriction in the converse.** The model permits time-dependent randomized action and update kernels. The label-counting and active-probe constraints apply directly to them.
5. **Interpreting a computed controller gap as the optimal gap.** It certifies an upper bound on $D_e(B)$. A separate converse can prove equality in a special case.

## Questions

1. Take two equally weighted anchor states and an observation with identical positive likelihood at both states. For two feasible observation symbols and $\gamma=0.9$, find the least possible threshold for $\delta$ in the source certificate and compare its bias term to the trivial value bound.
2. Let $p=(0.45,0.35,0.15,0.05)$. Find the optimal two-state classification error and a dual threshold. In a reveal model with $\gamma=0.9$ and $p_{\rm reset}=0.1$, compute $D_e(1)$.
3. For an active-probe model with $w=(0.45,0.45,0.10)$, $\gamma=0.8$, no resets, and $B=1$, compare the lower and achievable upper bounds at $c=0.1$. Then compute the exact gap at $c=1.8$ and explain why knowing the observation timing matters.
4. In the noisy tracking model with $n=16,m=1,J=2$, find the projected one-step law and the maximizing shift. Compute the full-memory, fixed quotient and shifted quotient success rates conditional on one erasure since the last clean beacon.
5. Consider the two-tier example with $N=16,J=4,\epsilon=0.18$. Compute both the relaxed Fano result for the all-label witness and the conditional result for the light-tail witness.

## Worked answers

1. $\delta_{\min}=3.6/4.6=18/23$, and the condition requires $\delta>\delta_{\min}$. An uninformative observation leaves both the prior point mass and its smoothed version unchanged, so $\beta_\delta\ge\delta/2$. The ratio of the bias term $4R_{\max}\beta_\delta/(1-\gamma)^2$ to $R_{\max}/(1-\gamma)$ is at least $20\delta$, already greater than one in the allowed interval.
2. Use labels one and two as representatives, so $E_2(p)=0.20$. Taking $\lambda=0.35$ gives $0.35+0.35+0.15+0.05-2(0.35)=0.20$. In the reveal model $D_e(1)=0.81(0.20)/0.10=1.62$. On reveal steps a controller can always act on the current observation.
3. At low cost, $\beta=0.8$, $K=2$, and $\Delta_0=2.65$. The other quantities in §4.2 are $\Delta_A=0.32$, $\Delta_B=22/225$, $\Delta_C=0.04$, and $\Delta_L=4/225$. The epoch multiplier is one, so $4/225\le D_e(1)\le0.04$. At high cost, $c=1+\beta$ and $\Delta_0=0.95$, so $D_e(1)=0.32$. The first post-probe observation carries the label before it has to be stored. The missed-tail loss starts two steps after the initial probe.
4. Modulo two, the increments $-1,0,1$ give masses $1/3$ at zero and $2/3$ at one. The shift is one. At one erasure, the success probabilities are respectively $1/3,\ (2/16)(1/3)=1/24,\ (2/16)(2/3)=1/12$. The shifted quotient still has a gap to full-memory localization.
5. Partition into four groups with one heavy and three light labels each. Every code has mass $1/4$, so conditional residual entropy is $h_2(0.18)+0.18\log_2 3\approx0.96537$, making the all-label Fano bound zero. The light-tail law is uniform on 12 labels and has residual entropy at least $\log_2 3$. Equal groups of three attain equality. Its conditional Fano bound is $(\log_2 3-1)/\log_2 12\approx0.16317$ and its event frequency at a blank must be included in the discounted bound.
