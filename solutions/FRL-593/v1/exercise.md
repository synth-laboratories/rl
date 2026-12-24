# Worked Example: Reverse-KL Deterioration Floor at $K = 1{,}000$

Fix the win-probability target $q = 3/4$, error tolerance $\varepsilon = 1/16$, initial margin $\Delta = 1/32 = (1 - q)/8$, singleton group partition $G = \{\{1\}, \dots, \{K\}\}$ (so $K_{\max} = 1$), and natural logarithms ($b = e$). Then
$$B = \frac{q(1 - q)}{\Delta^2} = \frac{(3/4)(1/4)}{(1/32)^2} = 192, \qquad M = \ln\!\left(\frac{1}{\varepsilon}\right) + \ln\ln B = \ln 16 + \ln\ln 192 \approx 4.432243.$$
Now take $K = 1{,}000$ strategies and set the deterioration rate to
$$\lambda = \frac{\Delta}{4{,}000} = \frac{1}{128{,}000}, \qquad \text{so } \frac{\Delta}{\lambda} = 4{,}000.$$
Notice that for candidate constant $C = 1$, the deterioration screening condition of FRL-593 is comfortably satisfied:
$$B\bigl(K_{\max} M + 1/\varepsilon\bigr) = 192 \cdot (4.432243 + 16) \approx 3{,}922.99 < 4{,}000 = \frac{\Delta}{\lambda}.$$
Choose any practice budget $N \ge \lceil B(K M + 1/\varepsilon) \rceil = 854{,}063$ (or even $N = 10^{100}$). Define the offset $\eta = \min\bigl((q - 1/2)/2,\, \Delta/8,\, \lambda/2\bigr) = \lambda / 2 = 1 / 256{,}000$ and baseline $p_0 = q - \eta = 3/4 - 1/256{,}000 \approx 0.7499961$, and consider the $1{,}001$ environments $\mathcal{E}_0$ (all strategies at constant win probability $p_0$) and $\mathcal{E}_i$ ($i \in \{1, \dots, 1{,}000\}$, where strategy $i$ has win probability $\max(p_0,\, q + \Delta - \lambda N_n(i))$ and all $j \ne i$ stay at $p_0$).

## Common Mistake

Two tempting arguments suggest that $\log K$ should be removable from the deterioration bound $\Delta / \lambda$:

1. **Using the wrong direction of KL divergence:** Under the null environment $\mathcal{E}_0$, validity gives $\sum_{i=1}^K \mathbb{P}_0(\hat{J} = i) \le \varepsilon$, so some strategy $i^*$ satisfies $\mathbb{P}_0(\hat{J} = i^*) \le \varepsilon / K$, while under $\mathcal{E}_{i^*}$ success gives $\mathbb{P}_{i^*}(\hat{J} = i^*) \ge 1 - \varepsilon$. If one bounds $\mathrm{KL}(\mathbb{P}_0 \,\|\, \mathbb{P}_{i^*})$ (forward direction) instead of $\mathrm{KL}(\mathbb{P}_{i^*} \,\|\, \mathbb{P}_0)$ (reverse direction), the data processing inequality yields
   $$\mathrm{kl}\!\left(\frac{\varepsilon}{K} \,\Big\|\, 1 - \varepsilon\right) = \frac{1}{16{,}000}\ln\!\left(\frac{1}{15{,}000}\right) + \left(1 - \frac{1}{16{,}000}\right)\ln\!\left(\frac{15{,}999}{1{,}000}\right) \approx 2.7718 < \ln 16 \approx 2.7726,$$
   which stays bounded above by $\ln(1/\varepsilon)$ for **all** $K$ and fails to expose any $\ln K$ barrier.
2. **Importing stationary Good-Arm Identification intuition:** In stationary stochastic bandits ($\lambda = 0$), identifying a single good arm above $q$ among $K$ arms also requires $\Omega(B \ln(K/\varepsilon))$ pulls of the good arm $i^*$ to beat the null hypothesis $\mathcal{E}_0$. When $\lambda = 0$, however, that $\ln K$ cost is invisible in the **total** sample complexity $N$ because $K \ln(1/\varepsilon) + \ln K = \Theta(K \ln(1/\varepsilon))$. Once $\lambda > 0$, pulling strategy $i^*$ degrades it toward the floor $p_0$, capping the information extractable from strategy $i^*$ before it becomes identical to $\mathcal{E}_0$—no matter how large $N$ is.

## Questions

1. **Class membership and floor time:** Verify that $\mathcal{E}_0$ is persistent and that every $\mathcal{E}_i$ ($1 \le i \le 1{,}000$) belongs to the success class for $(\Delta, \lambda, G) = (1/32, 1/128{,}000, \{\{1\}, \dots, \{1{,}000\}\})$. Exactly how many plays of strategy $i$ under $\mathcal{E}_i$ occur before $V_n^{(i)}(i)$ reaches the floor $p_0$?
2. **Reverse vs. forward KL at $K = 1{,}000$:** Compute the reverse binary KL divergence $\mathrm{kl}(1 - \varepsilon \,\|\, \varepsilon / K) = \mathrm{kl}(15/16 \,\|\, 1/16{,}000)$ and its elementary lower bound $(1 - \varepsilon)\ln(K/\varepsilon) - \ln 2$ from Lemma 1(6). Compare both against the forward divergence $\mathrm{kl}(1/16{,}000 \,\|\, 15/16) \approx 2.7718$.
3. **Trajectory KL cap and contradiction at $\Delta / \lambda = 4{,}000$:** Evaluate the budget-independent trajectory KL upper bound of Lemma 5,
   $$R = \frac{1}{B}\left(\frac{\Delta}{3\lambda} + \frac{81}{64}\right),$$
   at $B = 192$ and $\Delta / \lambda = 4{,}000$. Compare $R$ with $\mathrm{kl}(15/16 \,\|\, 1/16{,}000)$ from Question 2 to conclude that **no** adaptive rule (even knowing $\Delta, \lambda, G$ and given $N = 10^{100}$) can satisfy both guarantees of FRL-593 at $K = 1{,}000$, $\Delta / \lambda = 4{,}000$.
4. **Effect of changing $K_{\max}$:** Keep $q = 3/4$, $\varepsilon = 1/16$, $\Delta = 1/32$, $K = 1{,}000$, and $C = 1$, but replace the singleton partition $G$ ($K_{\max} = 1$) with the single-block partition $G' = \{\{1, \dots, 1{,}000\}\}$ ($K_{\max} = 1{,}000$). Does the instance with $\Delta / \lambda = 4{,}000$ still satisfy the screening condition $\Delta / \lambda \ge C B(K_{\max} M + 1/\varepsilon)$? Why does the disproof of FRL-593 nonetheless hold for **every** fixed integer $K_{\max} \ge 1$?
5. **Why validity on $\mathcal{E}_0$ and abstention-as-failure are essential:** Explain which step of the obstruction breaks if we drop either (a) validity on all-below-$q$ environments (so $\mathcal{E}_0$ is excluded from the validity requirement), or (b) the rule that abstention counts as failure for success.

## Worked answers

**1.** Since $\eta = 1/256{,}000 > 0$, we have $p_0 = 3/4 - 1/256{,}000 \in (1/2, 3/4)$ and $q + \Delta = 25/32 < 1$, so all win probabilities lie in $[p_0, 25/32] \subset (1/2, 1)$.
- Under $\mathcal{E}_0$, $V_n^{(0)}(j) = p_0 < q$ identically for all $n, j$, so $V_{t+r}^{(0)}(j) < q \implies V_{t+s}^{(0)}(j) = p_0 \le q$ holds deterministically; hence $\mathcal{E}_0$ is persistent.
- Under $\mathcal{E}_i$, $V_n^{(i)}(j) = p_0$ is constant for $j \ne i$ and $V_n^{(i)}(i) = \max(p_0,\, q + \Delta - \lambda N_n(i))$ is non-increasing along every trajectory, so $\mathcal{E}_i$ is persistent. At $n = 0$, $V_0^{(i)}(i) = q + \Delta = 25/32$. When strategy $a$ is played in game $n + 1$, $V_n^{(i)}(j)$ changes only if $j = a = i$ (which belongs to $i$'s singleton group $\{i\}$), and then drops by at most $\lambda$ via $0 \le \max(p_0, x) - \max(p_0, x - \lambda) \le \lambda$. Thus $\mathcal{E}_i$ belongs to the success class for $G$ (and indeed for every partition of $\{1, \dots, 1{,}000\}$).
- Since $q + \Delta - k\lambda \le p_0 = q - \eta$ iff $k \ge (\Delta + \eta)/\lambda = 4{,}000 + 1/2 = 4{,}000.5$, strategy $i$'s win probability strictly exceeds $p_0$ for $k = 0, 1, \dots, 4{,}000$ ($4{,}001$ plays) and equals $p_0$ identically once $N_n(i) \ge 4{,}001$.

**2.** Direct evaluation at $a = 15/16$ and $b = 1/16{,}000$ gives
$$\mathrm{kl}\!\left(\frac{15}{16} \,\Big\|\, \frac{1}{16{,}000}\right) = \frac{15}{16}\ln(15{,}000) + \frac{1}{16}\ln\!\left(\frac{1{,}000}{15{,}999}\right) \approx 9.014804 - 0.173269 = 8.841535.$$
The elementary lower bound from Lemma 1(6) is
$$\frac{15}{16}\ln(16{,}000) - \ln 2 \approx \frac{15}{16}(9.680344) - 0.693147 = 8.382175.$$
Both are more than $3\times$ larger than the forward divergence $\mathrm{kl}(1/16{,}000 \,\|\, 15/16) \approx 2.7718$, and unlike the forward divergence (which stays below $\ln 16 \approx 2.7726$ for all $K$), the reverse divergence grows unboundedly as $\frac{15}{16}\ln K + O(1)$.

**3.** Substituting $B = 192$ and $\Delta / \lambda = 4{,}000$ into Lemma 5 gives
$$R = \frac{1}{192}\left(\frac{4{,}000}{3} + \frac{81}{64}\right) = \frac{1{,}334.598958}{192} \approx 6.951036.$$
(The exact cumulative KL along the ramp $\sum_{k=0}^{4{,}000} \mathrm{kl}(\max(p_0, q+\Delta - k\lambda) \,\|\, p_0)$ is even smaller, $\approx 3.551695$.) Because
$$8.841535 \approx \mathrm{kl}\!\left(\frac{15}{16} \,\Big\|\, \frac{1}{16{,}000}\right) > 6.951036 \approx R,$$
Lemma 5 and Theorem 1 yield an immediate contradiction: any valid and successful rule at $K = 1{,}000$ must satisfy $\Delta / \lambda \ge 3 \cdot 192 \cdot 8.841535 - 243/64 \approx 5{,}088.93 > 4{,}000$. Even the explicit logarithmic bound of Theorem 1 gives $\Delta / \lambda \ge \frac{45}{16}\cdot 192 \cdot \ln(16{,}000) - 576 \ln 2 - 4 \approx 4{,}824.13 > 4{,}000$. Notice that $N$ never enters $R$, so no increase in the practice budget $N$ can rescue the rule.

**4.** Under the single-block partition $G'$ ($K_{\max} = 1{,}000$), the $C = 1$ screening threshold jumps to
$$B(K_{\max} M + 1/\varepsilon) = 192 \cdot (1{,}000 \cdot 4.432243 + 16) \approx 854{,}062.75 \gg 4{,}000,$$
so $\Delta / \lambda = 4{,}000$ no longer satisfies the screening condition when $K_{\max} = K = 1{,}000$. However, FRL-593 requires the guarantee to hold for **all** strategy counts $K \ge 2$ and **all** partitions $G$ of $\{1, \dots, K\}$. For any fixed integer $K_{\max} \ge 1$ and any candidate constant $C \in \mathbb{R}$, Theorem 2 holds $K_{\max}$ fixed (holding $D = \max(1, C(K_{\max} M + 1/\varepsilon))$ constant), chooses $K \ge \max\bigl(2, K_{\max}, \lceil \exp(\frac{16}{45}(D + 3\ln 2 + 1)) \rceil\bigr)$, and uses the explicit partition $G = \{\{1, \dots, K_{\max}\}\} \cup \{\{j\} : K_{\max} < j \le K\}$, which has largest group size equal to $K_{\max}$ while letting $\ln K$ exceed $\frac{16}{45}(D + 3\ln 2 + 1)$.

**5.** Both boundary rules in `question.json` are essential:
- *(a) Dropping validity on all-below-$q$ environments:* If $\mathcal{E}_0$ is removed from the validity class (for example, if every environment were promised to contain at least one strategy starting at $q + \Delta$), the pigeonhole bound $\sum_{i=1}^K \mathbb{P}_0(\hat{J} = i) \le \varepsilon$ is no longer available to pin down a strategy $i^*$ with null recommendation probability $\le \varepsilon / K$.
- *(b) Not counting abstention as failure for success:* If abstention ($\hat{J} = \bot$) counted as success, the trivial rule that stops immediately at $\tau = 0$ and always abstains would achieve $0$ validity error and $100\%$ "success" in every environment for every $N \ge 1$ and $\lambda \ge 0$.
