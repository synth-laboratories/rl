# Deploying one policy after learning from noisy expert actions

**FRL-163 · Research manuscript · Human review pending**

**Yes, for finite or countable state and action spaces.** The episode count can depend logarithmically on the number of policies, with a single Markov policy from the class returned for deployment. Use the training algorithm of [Lee, Gil and Kang, Algorithm 1](https://arxiv.org/pdf/2612.38141v1#page=7). At the end, choose any policy with the largest weight. No extra interactions, knowledge of the transition law or search over new policies are required.

The logarithmic rate for the original imitation question is due to Lee, Gil and Kang. Their deployment rule samples a round and a policy for an entire episode. Their class permits dependence on the history. The extra issue in [the catalogue entry](../../../questions/FRL-163/v1/question.json) is the Markov output requirement. An episode-level mixture need not be Markov on the given states. For example, draw a fair coin before a two-step episode in one state and use the same action at both steps. Both action marginals are fair but the actions always agree. A time-dependent Markov policy with these marginals agrees only half the time.

The result below gives a simultaneous guarantee for every final maximizer and every sample size. It also controls the probability of drawing a bad policy from the last weights.

## 1. Protocol and result

Let the finite class of known Markov policies be indexed by \(i\). One index \(*\) is the expert. Policies may be stochastic and depend on the stage. Use a fixed initial law, a shared unknown transition law and horizon \(H\). We present the proof for finite or countable alphabets. Write \(P_i\) for the joint law of all states and executed actions in one episode following \(i\). Our convention for squared Hellinger distance is
\[
 D(p,q)=1-\sum_x\sqrt{p(x)q(x)}
       =\tfrac12\sum_x(\sqrt{p(x)}-\sqrt{q(x)})^2.
\]
At each visited state and stage, after the rollout, the learner gets an auxiliary action drawn independently from \(\tilde\pi_*=(1-\eta)\pi_*+\eta\nu\). Neither these labels nor hidden rewards drive its transitions. The parameters \(0\le\eta<1\) and \(\nu\) are known. Use the same transformation for each candidate. Assume \(\nu(a)\le\kappa(\pi_*(a)+\pi_i(a))\) on their joint positive support, meaning whenever the sum is positive, at every state and stage. Set
\[
 L=\frac{2(1-\eta+2\eta\kappa)}{(1-\eta)^2}.
\]

Fix positive prior weights \(b_i\) summing to one. Initialize \(w_1=b\). Each round \(t\) draw \(j\sim w_t\), execute \(j\) for the whole episode and collect the labels. Update
\[
 w_{t+1}(i)\ \propto\ w_t(i)
 \prod_{h=1}^H\sqrt{\tilde\pi_{i,h}(Y_{t,h}\mid S_{t,h})}.
\]
The learner can normalize on every round because the true candidate has positive observed likelihood almost surely. At any stopping time \(n\ge1\) return a maximum of \(w_{n+1}\). Under a uniform prior this selects a maximum of the pooled label likelihood evaluated on all visited histories. At deployment the chosen policy uses only the stage and current state.

**Theorem.** With probability at least \(1-\delta\), simultaneously for every \(n\ge1\) and every maximum-weight candidate \(m\),
\[
 D(P_*,P_m)\le 2362\,L\,\frac{\log[2/(\delta b_*)]}{n}.
 \tag{1}
\]
The same event gives an additional term \((207/2)Ls/n\) for any candidate whose log weight is within \(s\) of the maximum. For uniform weights, a log-likelihood tolerance of \(\tau\) corresponds to \(s=\tau/2\). Taking \(b_i=1/|\Pi|\) proves the required episode bound. For a singleton class choose its sole element without sampling. Each episode uses at most \(H\) labels, and evaluating the weights can take time linear in class size per step.

## 2. Evidence from a rollout

For a path \(x\) let \(p_i^x\) be the product law of an independent clean label at each of its visited histories under candidate \(i\). Define \(\tilde p_i^x\) using the noisy kernels. Put
\[
 f_i(x)=D(p_*^x,p_i^x),\qquad \tilde f_i(x)=D(\tilde p_*^x,\tilde p_i^x),
 \qquad g_i(Q)=\mathbb E_Q f_i,\quad \tilde g_i(Q)=\mathbb E_Q\tilde f_i.
\]
The product laws hold conditional on the rollout because the labels do not control it. The following comparisons are prior results.

1. [Lee et al., Lemmas 7–8](https://arxiv.org/pdf/2612.38141v1#page=13) give \(g_i(Q)\le L\tilde g_i(Q)\). For the linear bound the comparison holds directly along a fixed path.
2. [Lee et al., Theorem 3 and Eq. (4)](https://arxiv.org/pdf/2612.38141v1#page=8) give
\[
 \sum_i w_i D(P_*,P_i)
 \le 240\sum_{i,j}w_iw_j g_i(P_j).
 \tag{2}
\]
Their two terms exchange \(i\) and \(j\), so the averages coincide for arbitrary common weights.
3. [Sriraman et al., Lemma 4, pp. 46–47](https://arxiv.org/pdf/2606.30923v1#page=46) give
\[
 D(P_*,P_i)\le\tfrac92 g_i(P_*).
 \tag{3}
\]
Take the expert as their rollout policy. The two augmented processes have this same path law and the respective product laws for auxiliary labels. This use of the expert rollout is only a mathematical comparison.

Define the conditional law \(\mu_t=\sum_j w_t(j)P_j\) just before drawing the next policy. Put
\(\Phi_t=\sum_i w_t(i)\tilde g_i(\mu_t)\) and \(\mu=n^{-1}\sum_{t=1}^n\mu_t\).
These are random probability laws used in the analysis. The learner has no need to compute them.

## 3. Two likelihood processes

Let \(R_{ti}\) be the square root of the ratio of the noisy label likelihood for candidate \(i\) to that for the expert in round \(t\). The convention on zero denominators is immaterial under the true law. Conditioning first on the path and then averaging over that path yields
\[
 \mathbb E_{t-1} R_{ti}=1-\tilde g_i(\mu_t).
\]
Indeed averaging the root likelihood ratio over the expert labels gives the affinity, including when the two laws have different supports. The conditioning field includes the learner's previous randomization but precedes the draw of its current candidate.

Write \(r_{ni}=b_i\prod_{t\le n}R_{ti}\), \(Z_n=\sum_i r_{ni}\), \(G_{ni}=\sum_{t\le n}\tilde g_i(\mu_t)\) and \(F_n=\sum_{t\le n}\Phi_t\). Then \(r_{n*}=b_*\), \(w_{n+1}(i)=r_{ni}/Z_n\) and \(\mathbb E_{t-1}(Z_t/Z_{t-1})=1-\Phi_t\). The two processes
\[
 U_n=Z_n\exp(F_n),\qquad V_n=\sum_i r_{ni}\exp(G_{ni})
\]
are nonnegative supermartingales starting at 1. This follows from \(\exp(u)(1-u)\le1\) applied to the normalizer ratio and each individual ratio. The first process controls average rollout quality as in the proof of [Lee et al., Lemma 2](https://arxiv.org/pdf/2612.38141v1#page=22). The second controls the individual candidates at the time of selection.

With probability at least \(1-\delta\), both processes stay at most \(A=2/\delta\) for all \(n\). Indeed stop either process at its first crossing or a deterministic deadline, whichever comes first. Its expectation is at most one, so the crossing probability by that deadline is at most \(1/A\). Let the deadline increase and take a union bound.

On this event \(Z_n\ge b_*\) and every maximizing \(m\) has \(r_{nm}\ge b_*\). The two process bounds imply
\[
 F_n\le B,\qquad G_{nm}\le B,\qquad B=\log(A/b_*).
\]
For an approximate maximizer the second right side becomes \(B+s\). The same calculation gives a tail bound for a single draw from the last weights. For any \(s\ge0\),
\[
 \sum_{i:\,G_{ni}>B+s}w_{n+1}(i)
 \le V_n \exp(-B-s)/Z_n\le \exp(-s).
 \tag{4}
\]
The countable set of times is covered by one event. There is no union bound over horizons or training duration.

## 4. One policy from the class

By convexity of squared Hellinger distance in the second law, (2) and the noise comparison,
\[
 D(P_*,\mu)\le 240 L F_n/n,\qquad
 g_m(\mu)\le L G_{nm}/n.
\]
To transfer the second bound to expert paths, for \(x,y\ge0\) and \(0\le f\le1\) use
\[
 xf\le23\,yf+\frac{23}{22}(\sqrt x-\sqrt y)^2.
\]
For \(f=1\) the slack is \((\sqrt x-23\sqrt y)^2/22\). Multiplication and the bound \(f\le1\) give the general case. Sum over paths with \(x=P_*\), \(y=\mu\) and \(f=f_m\). By (3),
\[
 D(P_*,P_m)
 \le\tfrac92\left[23\,g_m(\mu)+\tfrac{23}{11} D(P_*,\mu)\right]
 \le2362\,L\,B/n+\tfrac{207}{2}Ls/n .
\]
This proves (1). The same inequality applies to all candidates satisfying \(G_{ni}\le B+s\), so (4) bounds the conditional chance of exceeding this risk when sampling from the last weights. One can freeze that sampled candidate for every subsequent episode.

**Arbitrary known replacement noise.** Without domination, Lee et al., Lemma 8(b) bound clean evidence by the increasing concave function
\[
 \psi(u)=\frac{2u}{(1-\eta)(1-\exp(-1))}
    +\frac{\sqrt{2\eta H u}}{(1-\eta)\sqrt{1-\exp(-1)}}.
\]
Apply Jensen over paths, independent weighted candidates and rounds. For an exact mode the bounds on \(D(P_*,\mu)\) and \(g_m(\mu)\) become \(240\psi(B/n)\) and \(\psi(B/n)\) respectively. Thus \(2362\psi(B/n)\) works for the same returned policy. The factor \(H\) can now matter.

The approximation claim here concerns numerical selection accuracy in a realizable class. The proof uses \(r_{n*}=b_*\) twice. An expert outside the class would require a different argument. [Prior work](review/literature.md) and [formal scope](review/scope.md) give the attribution and verification boundary.
