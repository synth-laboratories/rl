# Exercise: When a value target erases evidence about the best arm

Consider a known horizon-four MDP family. The first transition from $s_0$ emits a bit string $X\in\{0,1\}^d$ equal to an unknown key $\theta$. The next move is forced and leads to a singleton state $z$. Choose an arm $A\in\{0,1\}^d$ at $z$. The terminal reward $B$ is Bernoulli with mean $\tfrac12+\Delta\mathbf1\{A=\theta\}$ for an unknown $\Delta\in[0,1/4]$. The scalar learner uses value-regression predictors and responses, prior actions and rewards, and the current state. The observation learner may retain all observed states.

## Questions

1. Compute $V^*_P$ on the observation layer and show that evaluating any fixed Markov policy there is constant in $X$. Which entries of the actual regression data can reveal the key?
2. Describe an observation-predictive maximum likelihood rule with at most $1/4$ expected regret. What changes if the learner may replan using the current episode's observation?
3. Give two ways a raw-state input could invalidate a scalar-feedback lower bound. Explain why a common decision state prevents one of these ways under current-state policies.
4. Write the reduced transcript KL between the null $\Delta=0$ and an alternative with key $\theta$ and gap $\Delta>0$. Derive a worst-case lower bound for $K$ episodes and $M=2^d$ arms.
5. In a related family, suppose $D_j(x)=2^{-d}(1+\epsilon x_j)$ on $\{-1,+1\}^d$, and the arm gap for index $j$ is $\epsilon/2$. Under a uniform reference $D_0$, show why one adaptive $m$-valued probe costs at most $4\epsilon^2\ln m$ summed reverse KL over the $d$ alternatives in each episode for $0<\epsilon\le1/2$.
6. Explain why likelihood ratios can use the probability of both $X$ and $B$, even when actions are chosen adaptively.

## Worked answers

1. At $z$, the optimal arm gets mean $1/2+\Delta$. The forced transition has value exactly that of $z$, so this is $V_P^*(x)$ for every $x$. A fixed Markov policy uses one arm distribution at $z$ regardless of $x$, so its expected reward is also constant at $x$. The received scalar on the first transition and the feature and response on the reset are independent of the raw label once the target is fixed. At the arm transition the observation-dependent data reduce to $A$ and $B$, which may give evidence about the key through their joint law.
2. Play any arm on episode one. Keep only key models with nonzero likelihood for the episode's first observation and choose that unique key in future episodes. Any selected gap-zero model has an arm tie that can be resolved in favor of its key. Regret is at most the first episode's gap, at most $1/4$. Replanning at the first observation allows the learner to choose the correct arm starting with episode one, giving zero regret.
3. In the version with the decision at the observation state, a policy can play $A=X$. The singleton version puts the arm decision at the same current state under every key, so the state argument alone cannot encode the key. A policy with raw-history memory can still play the previously observed $X$. A model selector can likewise read the key when comparing candidates if raw history is available alongside the scalar objective. The lower bound fixes the admissible inputs to these selections.
4. Let $N_\theta$ count pulls of arm $\theta$. Conditional on the same reduced history and the learner's random seed, the policy uses the same arm kernel under the two models. Thus
   $$
   \mathrm{KL}(\mathbb P_0\|\mathbb P_\theta)=
      \mathbb E_0 N_\theta\,
      \mathrm{KL}(\mathrm{Ber}(1/2)\|\mathrm{Ber}(1/2+\Delta))
      \le (8/3)\Delta^2\,\mathbb E_0 N_\theta .
   $$
   If $\Delta\le1/4$, the inequality follows from the exact expression $-\tfrac12\ln(1-4\Delta^2)$. Pinsker bounds the increase in $\mathbb E_\theta N_\theta$ by $K$ times the square root of half the KL. Average over $\theta$, use $\sum_\theta N_\theta=K$ and concavity of the square root. The average pulls of the correct arm are at most $K/M+K\Delta\sqrt{4K/(3M)}$. Taking $\Delta=\min\{1/4,(\sqrt3/8)\sqrt{M/K}\}$ makes the second term at most $K/4$. Since $M\ge2$, the average expected regret is at least $\Delta K/4$. This proof uses the reduced histories, whose common support follows from the Bernoulli probabilities even though the raw observations under different keys are disjoint.
5. Conditional on the preceding reduced history and the seed, the probe is a fixed partition. A cell $C$ with uniform mass $p_C$ has mass $q_{j,C}=p_C+\epsilon\,\mathbb E_{D_0}[X_j\mathbf1_C]$ under $D_j$, and $q_{j,C}\ge(1-\epsilon)p_C$. The level-one inequality gives $\sum_j(\mathbb E_{D_0}[X_j\mathbf1_C])^2\le 2p_C^2\ln(1/p_C)$. Apply $\mathrm{KL}\le\chi^2$ with denominators $q_{j,C}$ to obtain total reverse KL at most $2\epsilon^2H(v(X))/(1-\epsilon)\le4\epsilon^2\ln m$. The bound holds on every eligible past history, so it can be summed by the conditional KL chain rule. The reward part adds at most $(2/3)K\epsilon^2$ when summed across alternatives because the total number of arm pulls is $K$.
6. The same action probability multiplies the environment's transition terms at a fixed history. In a likelihood ratio it cancels. Conditional on the current observation and action, the expected square root of the reward likelihood ratio is the Bernoulli affinity, at most one. Integrating over the observation gives the first-transition affinity bound. Iteration over episodes and a union bound over times and a parameter grid yield the simultaneous estimate needed before choosing a likelihood maximizer or an optimistic model.
