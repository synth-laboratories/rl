# Worked Example, Scaling Prediction, and Common Mistake — FRL-495 v1

## Part 1: A Hand-Computable Needle-Cycle Example ($K = 1, L = 4, H = 4, \mu = 4$)

Consider a single 4-state cycle $C = \{s_0, s_1, s_2, s_3\}$ with binary actions $A = \{0, 1\}$, horizon $H = 4$, and uniform initial state $P_0(s_j) = 1/4$.
- **Transitions (known to the learner):** Action $0$ advances around the cycle ($s_j \mapsto s_{(j+1) \bmod 4}$); action $1$ stays at $s_j$.
- **Unknown needle $j^* \in \{0, 1, 2, 3\}$ (uniform prior):** The expert $\pi_{j^*}^E$ plays $1$ at $s_{j^*}$ and $0$ at the other three states. Reward is $r(s_j, a) = \mathbf{1}\{j = j^* \text{ and } a = 1\}$. The supplied class $\mathcal{B} = \{\pi_0^E, \pi_1^E, \pi_2^E, \pi_3^E\}$ has size $B = 4$.
- **Budget:** $N = 2$ rounds (one rollout and one single-state expert label per round, no rewards observed).

### Questions

1. **Recoverability & expert return:** Compute $V_1^E(s_j)$ for each $j \in \{0, 1, 2, 3\}$ when $j^* = 0$, compute the expected expert return $J(\pi^E)$, and verify the exact recoverability constant $\max_{s, a, h} (V_h^E(s) - Q_h^E(s, a)) = 4$.
2. **Information limit after $N = 2$ labels:** Even if the learner walks around the entire cycle during each 4-step rollout and adapts its behavior and query rule, why can it query at most $2$ distinct states? If $j^*$ is not among the $2$ queried states, what is the exact posterior over $j^*$?
3. **Deployment gap (including time-dependent policies):** Given unqueried set $U \subseteq \{0, 1, 2, 3\}$ of size $|U| = 2$, prove that *every* randomized time-dependent Markov (or mixture) deployment policy $\widehat\pi$ achieves expected return at most $H / |U| = 2$, forcing conditional gap at least $1/2 = H / 8$. Compute the exact Bayes-optimal deployment return when $U = \{0, 2\}$ (opposite states) vs. $U = \{0, 1\}$ (adjacent states).
4. **Falsifiable scaling prediction (STAGGER vs. Algorithms 1 & 3):** Compare the upper bounds of STAGGER ($O(\min(H, \mu H \ln B / N))$), Algorithm 1, Algorithm 2, and Algorithm 3 across the following parameter tuples:
   - Regime (a) Small class: $N = 100, H = 100, B = 4, \mu = 100$.
   - Regime (b) Large class, moderate-high $\mu$: $N = 10^4, H = 10^3, B = 10^9, \mu = 100$.
   - Regime (c) Large class, extreme $\mu = H$: $N = 10^6, H = 10^4, B = 10^{20}, \mu = 10^4$.
   What testable effect occurs if you keep $(N, H, B)$ fixed in Regime (c) and increase $\mu$ from $10$ to $10^4$ under STAGGER vs. Algorithm 3?
5. **Common mistake (Why naive greedy $\arg\max_h q_t(s_{t,h})$ fails):** On the deterministic decoy-chain MDP $s_0 \to s_1 \to \dots \to s_{39} \to s_{40}$ ($s_{40}$ absorbing, $M = 40$, $H = 80$, $A = \{0, 1, 2\}$, $r(s_{40}, a) = \mathbf{1}\{a = 1\}$, $r(s_i, a) = 0$ for $i < 40$, $\mu = 1$, $N = 20$), the policy class $\mathcal{B}$ ($B = 82$) contains $\pi^E$ ($0$ on decoys, $1$ on $s_{40}$), the all-$0$ policy, and two decoy policies per $s_i$ ($i < 40$) that output $1$ and $2$ on $s_i$ and $0$ elsewhere. Compare the exact expected imitation gap of:
   - Majority vote + naive greedy query $h_t = \arg\max_{h \in [H]} q_t(s_{t,h})$;
   - Algorithm 2 (majority vote + uniform time query);
   - Algorithm 3 at $\mu = 4$ (where the same MDP is still admissible).

---

## Worked answers
**1. Recoverability and expert return.**
For $j^* = 0$, the forward distances $d(j, 0) = (0 - j) \bmod 4$ are $d(0,0) = 0$, $d(3,0) = 1$, $d(2,0) = 2$, $d(1,0) = 3$. With $H = 4$, $V_1^E(s_j) = 4 - d(j, 0)$ gives $(4, 1, 2, 3)$ on $(s_0, s_1, s_2, s_3)$, so
$$
J(\pi^E) = \frac{4 + 1 + 2 + 3}{4} = \frac{5}{2} = 2.5.
$$
At $h = 1, s = s_0, a = 0$: action $0$ earns $0$ and moves to $s_1$, which takes $3$ more steps to return to $s_0$ and therefore earns $V_2^E(s_1) = \max(0, 3 - 3) = 0$. Thus $V_1^E(s_0) - Q_1^E(s_0, 0) = 4 - 0 = 4$. At any $h \ge 2$ at $s_0$, $V_h^E(s_0) - Q_h^E(s_0, 0) = \min(5 - h, 4) \le 4$; at $j \ne 0$, action $1$ delays arrival by one step, losing at most $1$. Hence the exact recoverability constant is $\mu = 4$.

**2. Information limit and exact posterior.**
Each round issues exactly one expert query after the rollout, so after $N = 2$ rounds the set $Q$ of queried states satisfies $|Q| \le 2$. Because $(P_0, P)$ do not depend on $j^*$, on any transcript $w$ where all queries returned $0$ (which occurs with probability $(4 - |Q|)/4 \ge 1/2$ under the null-oracle coupling), every $j \in U = \{0, 1, 2, 3\} \setminus Q$ produces the exact same transcript probability, while every $j \in Q$ produces probability $0$. By Bayes' rule, $j^* \mid (\mathcal{H}_2 = w) \sim \mathrm{Unif}(U)$ with $|U| \ge 2$.

**3. Deployment gap (general upper bound and exact DP values).**
For any deployment policy $\widehat\pi$, let $T_j(\widehat\pi) := \mathbb{E}_{\widehat\pi}[\sum_{h=1}^4 \mathbf{1}\{s_h = s_j, a_h = 1\}]$. At each step $h \in \{1, 2, 3, 4\}$ the agent occupies one state, so $\sum_{j=0}^3 T_j(\widehat\pi) \le 4$. Under $j^* \sim \mathrm{Unif}(U)$ with $|U| = 2$,
$$
\mathbb{E}[J(\widehat\pi) \mid \mathcal{H}_2 = w] = \frac{1}{|U|}\sum_{j \in U} T_j(\widehat\pi) \le \frac{4}{2} = 2,
$$
so the conditional imitation gap is at least $\frac{5}{2} - 2 = \frac{1}{2} = \frac{H}{8}$—even for arbitrary time-dependent or mixture policies. Exact dynamic programming over all deployment policies gives even sharper values:
- **Opposite unqueried states $U = \{0, 2\}$:** From $s_0$ or $s_2$, staying all 4 steps yields $4 \cdot \frac{1}{2} = 2$; from $s_1$ or $s_3$, advancing 1 step to the next state in $U$ and staying 3 steps yields $3 \cdot \frac{1}{2} = \frac{3}{2}$. Averaging over uniform starts gives exact Bayes-optimal return $\frac{2 + 3/2 + 2 + 3/2}{4} = \frac{7}{4} = 1.75$ and conditional gap $\frac{5}{2} - \frac{7}{4} = \frac{3}{4} = 0.75$.
- **Adjacent unqueried states $U = \{0, 1\}$:** Optimal returns from $(s_0, s_1, s_2, s_3)$ are $(2, 2, 1, \frac{3}{2})$, averaging to $\frac{13}{8} = 1.625$ and conditional gap $\frac{7}{8} = 0.875$.
(Hence the learner's optimal training strategy is to query two *adjacent* states so $U$ is opposite, still suffering exact Bayes risk $\frac{1}{2} \cdot \frac{3}{4} = \frac{3}{8} = 0.375$, strictly above our universal proof bound $\frac{1}{2} \cdot \frac{1}{2} = 0.25$ and Construction I's $p = 1/2$ floor $H/32 = 0.125$.)

**4. Scaling comparison and falsifiable prediction.**
Evaluating the analytical upper bounds $\mathrm{STAGGER} = \min(H, \mu H \ln B / N)$, $\mathrm{Alg1} = \min(H, H(B-1)/N)$, $\mathrm{Alg2} = \min(H, \mu H \lfloor \log_2 B \rfloor / N)$, and $\mathrm{Alg3} = \min(H, \frac{2e-1}{e-1}\frac{\mu H \ln B}{N \ln \mu})$ against $\Psi = \min(H, HB/N, \frac{\mu H \ln B}{N \ln(\mu+1)})$:

| Regime | $(N, H, B, \mu)$ | $\Psi$ | STAGGER | Alg 1 | Alg 2 | Alg 3 | Best (Algs 1–3) | STAGGER / Best |
|---|---|---|---|---|---|---|---|---|
| (a) Small class | $(100, 100, 4, 100)$ | $4.00$ | $100.00$ (saturated) | **$3.00$** | $100.00$ | $77.73$ | **$3.00$** | **$33.3\times$** |
| (b) Large class, $\mu=100$ | $(10^4, 10^3, 10^9, 100)$ | $44.90$ | $207.23$ | $1000.00$ | $290.00$ | **$116.19$** | **$116.19$** | **$1.78\times$** |
| (c) Large class, $\mu=10^4$ | $(10^6, 10^4, 10^{20}, 10^4)$ | $499.99$ | $4605.17$ | $10000.00$ | $6600.00$ | **$1290.99$** | **$1290.99$** | **$3.57\times$** |

**Falsifiable prediction:** Fixing $(N, H, B)$ in the large-class non-saturated regime ($B \gg \mu$, $N \gg \frac{\mu \ln B}{\ln(\mu+1)}$) and increasing $\mu$ from $10$ to $10^4$ (a $1000\times$ increase), worst-case imitation gap under STAGGER scales linearly as $\Theta(\mu)$ (rising $1000\times$), whereas under Algorithm 3 (with threshold $\alpha = \frac{\ln \mu}{\mu}$ dropping from $0.230$ at $\mu = 10$ to $0.000921$ at $\mu = 10^4$ and $p_{\mathrm{coin}} \approx 0.39 \to 0.43$) the worst-case gap scales strictly sublinearly as $\Theta(\mu / \ln \mu)$ (rising only $1000 / 4 = 250\times$).

**5. Common mistake — Decoy-chain failure of naive greedy querying.**
On the decoy chain ($M = 40, H = 80, B = 82, N = 20$):
- **Naive greedy $\arg\max_h q_t(s_{t,h})$:** Along the deterministic trajectory $(s_0, \dots, s_{39}, s_{40}, \dots, s_{40})$, every unqueried decoy $s_i$ ($i < 40$) has vote counts $(|\mathcal{V}_t|-2, 1, 1)$ and disagreement fraction $q_t(s_i) = 2 / |\mathcal{V}_t|$, while the sole rewarding state $s_{40}$ has vote counts $(|\mathcal{V}_t|-1, 1, 0)$ and disagreement fraction $q_t(s_{40}) = 1 / |\mathcal{V}_t|$. For all $t = 1, \dots, 20$, the majority vote plays $0$ everywhere (earning $0$ vs. $\pi^E$'s return $40$), and greedy querying exclusively queries unqueried decoys, eliminating only $2$ decoy policies per round and **never** querying $s_{40}$. Its exact imitation gap is **$40.00 = H / 2$** (zero progress across all 20 rounds!).
- **Algorithm 2 (uniform time query):** In each round, $s_{40}$ occupies the final $40$ of $80$ time steps, so $h_t \sim \mathrm{Unif}([80])$ hits $s_{40}$ with probability $1/2$. The first round hitting $s_{40}$ observes $y_t = 1$, eliminates all $81$ wrong policies immediately ($\mathcal{V}_{t+1} = \{\pi^E\}$), and achieves $0$ regret on all remaining rounds. The expected number of rounds before hitting $s_{40}$ is $\sum_{t=0}^{19} 2^{-t} = 2(1 - 2^{-20})$, giving exact expected imitation gap
  $$
  \frac{40}{20} \cdot 2\bigl(1 - 2^{-20}\bigr) = \frac{1{,}048{,}575}{262{,}144} \approx 3.999996 \le 4.00.
  $$
- **Algorithm 3 at $\mu = 4$:** Here $\alpha = \frac{\ln 4}{4} \approx 0.34657$. Every decoy has $q_1(s_i) = \frac{2}{82} \approx 0.02439 < \alpha$, so $\sigma_t = H + 1$: Algorithm 3 refuses to chase small decoys, automatically falls back to uniform querying, and achieves the same $\approx 4.00$ gap (a $10\times$ reduction over naive greedy). This illustrates why the threshold $\alpha = \frac{\ln \mu}{\mu}$ and coin-flip mixture in Algorithm 3 are mathematically indispensable.
