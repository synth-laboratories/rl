# Exercise · From interference to a pass-at-$k$ crossover

Use the binary shared-logit model with two responses per training group. Let $L>0$ and start from an easy logit $X=0$ and rare logit $Y=-L$. The prompt masses are both $1/2$. A mixed group supplies a step $s_1=\eta/2$. Test pass-at-$k$ uses $k$ independent samples from one realized policy. The second and third questions change the model as indicated.

1. Compare the Gram matrices $K_1=\begin{pmatrix}1&-1\\-1&2\end{pmatrix}$ and $K_2=\begin{pmatrix}1&-2\\-2&5\end{pmatrix}$. Check that both allow joint success in principle. Which guarantees it almost surely? For $K_2$ and $\eta=2\log2$, give the leading negative log probability of joint success. For $k=\lceil e^{3L}\rceil$, find the logarithmic coverage-loss time exponent. Give the asymptotic crossover budget of the limiting expected test score.
2. In the capped shared-logit control model, let $G=2$, $\eta=2\log2$, $z_0=0$ and let the mass of prompts for which token one is correct be $3/4$. Optimize expected pass-at-$2$ after two groups. Compute the three possible final probabilities under an optimal controller, their masses, and the expected terminal score. Give the resulting entropy distribution.
3. Use the unrestricted three-strategy example $Q=I_3$, $\mu=(.5,.3,.2)$ and $w^0=(.25,.65,.10)$. Compare the policy maximizing pass-at-one under coordinatewise floors $.8w^0$ with $w^A=(.41,.49,.10)$. At which integer budget does the floor policy first lose to the base? Why does $w^A$ have zero minimax price at the same pass-at-one? Which prompt loses under $w^A$?
4. Suppose a target is visited twice in training. In the simulated process fed conditional failures for that prompt, it has probability $1/10$ at the first visit. Its first failure group determines the second probability, which is $1/5$ or $1/2$ with probability $1/2$ each under the conditional failure law. For $G=2$, compute the probability of no discovery. Then explain why that calculation says something different about exact zero support in a parameterized gate.

## Answer key

**1. Two different training outcomes with identical initial entropy.** Both determinants are one and both leading diagonal entries are positive. Thus $K_j$ is positive definite, and along the shared parameter direction $\sum_i(K_j^{-1}\mathbf1)_i u_i$ both logits increase together. For $K_1$ the pressures are $1/2$ on the easy prompt and $1$ on the rare prompt. Equality is on the almost-sure success side. For $K_2$ they are $2/5$ and $2$. The easy prompt succeeds almost surely, while the rare prompt can lose all informative updates with positive probability.

For $K_2$, $b+c=7$ and $s_1=\log2$, so $-\log\rho_L\sim L^2/(14\log2)$. For $\ell=3$, $(a/b)(\ell-1)=1$, meaning $\log\tau/L\to1$ in probability at any fixed covered-probability level $\gamma\in(0,1)$. The crossing of the limiting expected score is at
$$
k_*=\frac{L-\log L+\log\log2}{\log2}+o(1).
$$
The first strictly negative integer-budget change is at $\lfloor k_*\rfloor+1$ for the exact crossing. These statements concern eventual rescue, a first hitting time in training groups and a test sampling budget, respectively.

**2. The capped controller at a finite horizon.** For the score $1-\frac34(1-p)^2-\frac14p^2$, the continuous optimal $p$ equals $3/4$ and its logit is $\log3$. The adjacent grid points have $p=2/3$ and $p=4/5$, with scores $29/36$ and $81/100$. The latter wins. Accept up to two rightward mixed opportunities and suppress all leftward opportunities. The success probabilities per trial on the first and second edge are $(3/4)\,2(1/2)(1/2)=3/8$ and $(3/4)\,2(2/3)(1/3)=1/3$. After two trials the policy probabilities $1/2$, $2/3$ and $4/5$ have masses $25/64$, $31/64$ and $1/8$. Therefore
$$
\mathbb E P_2=\frac{25}{64}\frac34+\frac{31}{64}\frac{29}{36}+\frac18\frac{81}{100}
=\frac{22591}{28800}.
$$
The binary entropies at these three probabilities have exactly the same masses.

**3. The floor and the minimax objective.** The objective is $.5w_1+.3w_2+.2w_3$. Assign every slack coordinate to the highest coefficient, giving $w^F=(.40,.52,.08)$. Both $P_1(w^F)$ and $P_1(w^A)$ equal $.372$, compared with $.34$ at the base. For integer $k$ the sign of $P_k(w^F)-P_k(w^0)$ is the opposite of the sign of the integer
$$
5(60^k-75^k)+3(48^k-35^k)+2(92^k-90^k).
$$
Its exact signs for $1\le k\le11$ are negative. At $k=12$, $5\cdot75^{12}+3\cdot35^{12}+2\cdot90^{12}<2\cdot92^{12}$. The inequality propagates to every larger $k$ because each of the three bases on the left is smaller than $92$. The floor policy first loses at $12$, as certified by `Coverage.first_loss`.

From $w^0$ to $w^A$, a transfer of $.16$ from prompt two's strategy to prompt one's strategy improves every aggregate score. The first success probability stays lower than the second, and has the larger evaluation mass. The directional gain for each $k$ is positive since the derivative per unit success is $k(1-p)^{k-1}$. Along the segment from $w^F$ to $w^A$, all increases occur at lower success probabilities than the decrease. The weighted increases sum to $.009$, exactly the magnitude of the weighted decrease. Hence $w^A$ also beats $w^F$ for every $k>1$. Prompt two falls from $.65$ to $.49$ relative to the base, despite the zero worst aggregate loss. The combined statements are certified by `Coverage.frontier_separation`.

**4. Conditioning on the correct histories.** The no-discovery probability is
$$
(9/10)^2 \left[\tfrac12(4/5)^2+\tfrac12(1/2)^2\right]=\frac{7209}{20000}.
$$
The mixture inside the brackets uses the conditional failure-token history, whose weight in the original law is the first factor. For a gate initially at zero, the first all-failure group contributes no direct positive evidence. Shared updates elsewhere can still change the gate and make a later discovery possible. The graph and span tests describe that activation in their respective architectures.

[Full argument](manuscript.md) · [Verification scope](review/scope.md)
