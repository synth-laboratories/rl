# FRL-596 · Uniform equilibrium with strategic excursions

## 1. Result

Call a nonempty set of live states a trap if at each member some joint action puts probability one on the set. The actions can differ by state. A live state is one at which play has not yet reached a permanent payoff.

**Theorem.** Consider a finite public-monitoring stochastic game with any finite number of players. Suppose its live states can be ordered in blocks so that transitions from each block stay inside, go to an earlier block, or give a permanent payoff. Suppose no block has a nonempty proper subset that is a trap. There is a uniform equilibrium payoff from every state. In particular, for each $\varepsilon>0$ a single behavioral profile satisfies the question's inequalities for all sufficiently long horizons, all starts and all unilateral behavioral deviations.

One can use the strongly connected components of the graph of all possible live transitions. Splitting off a permanent state with action-dependent rewards is legitimate after fixing a Nash equilibrium of its stage game. In a two-state live component the hypothesis says **neither state has a joint action that keeps play there with certainty**. For example, one joint action can switch for sure while another can switch, stay or terminate with positive probabilities. The theorem allows every state's rewards and exit payoffs to be different. The method leaves unrestricted games with a proper trap inside a strongly connected component open.

The starting point is [Cardozo, Sections 2–8](https://arxiv.org/pdf/2612.27766v1). We use his price, local comparison and degree arguments. Three extra issues arise here. Return times can depend on deviations. A continuation adjustment changes the incentives at every state before return. Finally, players choosing at different states cannot conduct a simultaneous lottery there. We use a stopping-time penalty, a comparison of two occupation vectors, and separate menu optimizations along deterministic cycles to handle these issues. No mediator, observations of mixed strategies or external public coins are assumed.

## 2. A clock that works against deviations

First consider one block with permanent exits. Rescale all payoffs to $[-1/2,1/2]$. Denote the live payoff by $g$, exit probability by $p$, conditional permanent receipt by $r$, and live transition probabilities by $P_{st}$. Entries depend on state and action profile. We use expectations of $pr$ even when the conditional expectation at zero hazard is arbitrary. The exit date still pays $g$. A different bounded payment that date affects averages by a vanishing amount.

Choose an anchor $o$. An episode starts at $o$ and ends at the first exit or transition back to $o$, inclusive. For **any** target $b$, the waiting time for $b$ or exit has a uniform geometric tail, including under arbitrary history-dependent joint play. Indeed, start with all states except $b$ and repeatedly retain just the states with some action keeping play in the previous set for sure. The decreasing chain empties in at most the block size $m$. With $\rho>0$ the smallest positive atom of the table including exit, a descent of ranks hits $b$ or exits within $m$ steps with probability at least $\rho^m$. Restart after each failure. One extra step handles a positive return. In particular, if $N$ is episode length, $\mathbb E[N^2\exp(cN)]$ is bounded uniformly for some $c>0$.

Write $x$ for a stationary product, independent across players at each visit. Let $K$ be its live transition matrix with the anchor column zeroed. Define

$$
d(x)=e_o^\top(I-K)^{-1},\quad q(x)=\sum_s d_s(x)p_s(x),\quad
H_i(x,z)=\sum_s d_s(x)\mathbb E_x[p(r_i-z)]_s .
$$

Thus $d_s$ counts expected visits, including the initial one, and $q$ is the probability of exit in the episode. All entries and sums are bounded and Lipschitz in the rows by the geometric bound and the resolvent identity. Against fixed stationary opponents any additive episode criterion with bounded per-step rewards is optimized by a deterministic stationary response, even among arbitrary behavioral deviations. Truncated Bellman iteration converges uniformly by the tail estimate, and choosing maximizing actions at its limiting fixed point attains the bound. The same reasoning gives the performance difference formula. For per-step scores $k_s$, let $V=(I-K)^{-1}k$ at a reference policy. Under any replacement policy with entries denoted by primes, the change from $o$ is

$$
d'\big(k'+K'V-V\big).
\tag{1}
$$

If $q(x)=0$, all states have positive visit counts. Indeed the states reachable before returning include $o$ and would otherwise form a proper trap. Hence all rows have zero hazard. We call these products safe. The live chain at such a product is irreducible. At a safe $x$ write $v_i(x)$ for the greatest conditional mean receipt for $i$ from any single pure action of $i$ at any state against the other players' row, among replacements with positive hazard. Use $-\infty$ for the empty maximum.

## 3. Individual bounds on the real clock

Define $G_i(x,z)=\sum_s d_s(x)(\mathbb E_x g_{si}-z)$. For $u>0$ take the minimum over stationary product opponents of the maximum over pure stationary responses of

$$
\frac{H_i(x,0)+uG_i(x,0)}{q(x)+u\sum_s d_s(x)} .
$$

Its limit $\ell_i$ as $u\downarrow0$ exists by bounded semialgebraicity, using rational matrix inversion, quantifier elimination and one-variable monotonicity. For any $z<\ell_i$ and all small $u\ge0$, every stationary product opposition permits a response with $H_i(x,z)+uG_i(x,z)\ge0$. At $u=0$ this holds also for $z=\ell_i$, by finiteness of the response list and continuity. When $z>\ell_i$, there are $a>0$ and $u_0>0$ such that for any $0<u\le u_0$ the minimizing opposition ensures

$$
H_i(x,z)+uG_i(x,z)\le -a(q(x)+u\,\mathbb E N).
\tag{2}
$$

This linear score bound holds against arbitrary responses by episode optimality. We suppress $i$ in the punishment proof.

**Punishment lemma.** From $o$, opponents can keep expected total reward through every date $T$ below $T(\ell+\eta)+C_\eta$ for any $\eta>0$.

Take $z=\ell+\eta/3$ with $\eta$ small. At episode start let $S$ be the cumulative excess over $z$ at live dates. Use (2) with $u(S)=\alpha\min(1,\exp(\beta S))$. Define $V(S)=\int_{-\infty}^S u(t)\,dt$. During the episode the increment $B$ of $S$ satisfies $|B|\le2N$, and

$$
V(S+B)-V(S)\le u(S)B+2\beta u(S)N^2\exp(2\beta N).
$$

Choose $\beta$ small enough that the expected remainder is at most $au(S)/2$ conditionally, then $0<\alpha\le u_0$ so that $V(0)=\alpha/\beta<\eta/3$. Thus the sum of $V$ and the excess permanent receipt on exit is a supermartingale at episode endpoints, frozen after exit. Stop at the end of the episode covering date $t$ or at an earlier exit. This takes at most $t$ episodes. At that stop the expected exit excess, zero on survival, is at most $V(0)$ and $\mathbb E V\le V(0)+2$. The expected positive part of the stopped live excess is at most $(V(0)+2)/\alpha$.

Let $M_T$ be the longest episode starting by $T$ (including its whole length). The tail bound and a union bound over at most $T$ episodes give $\mathbb E M_T=O(\log(T+1))$, uniformly in responses. Replacing the stopped live excess at $T$ by the actual one costs at most $2M_T$. Summing the endpoint exit excesses for $t=1,\ldots,T$ counts the permanent excess too early only for dates in the single exiting episode, costing at most $2M_T$ in total. This gives the lemma, absorbing the logarithmic term into $\eta T/3+C_\eta$. These opponents use only public history and independent private draws.

## 4. Pricing the return

Use public trees from $o$ ending on exit or at a leaf at $o$ paying the artificial vector $\ell$. Allow unbounded depth with tails tending uniformly to zero over compliance and all unilateral responses. Include the immediate leaf. Take the compact closure $\mathcal K$ of triples $(U,Z,b)$ of prescribed expected terminal payment, separate supremal response payments and prescribed leaf probability. Bounded-depth approximation in expected terminal scores is uniform for any one such tree. Grafting finitely many suffixes at random times with these tail bounds preserves admissibility. Closure permits limiting triples when this is done with approximating trees.

Set $\mu=\min_{\mathcal K}\max(b,\max_i(Z_i-U_i))$. If $\mu=0$, choose trees approaching $(w,w,0)$. At a sufficiently large finite cutoff use arbitrary actual play if unfinished, losing arbitrarily little even under deviations. At genuine leaves through the cutoff, assign one player for punishment. To see the error bound, put a prior on identities and pure contingent responses. For each such leaf let $\nu$ be its prescribed mass and $\nu_i$ its mass conditional on identity $i$. Conditional responses have behavioral realizations. For distinct players the product $\nu_i\nu_j=\nu\nu_{ij}$, with $\nu_{ij}$ the mass under both behavioral changes, since chance and all realized actions are public. If $a_i=\lambda_i\nu_i$ for prior weights $\lambda_i$, then

$$
\left(\sum_i a_i-\max_i a_i\right)^2\le \nu\sum_{i\ne j}\lambda_i\lambda_j\nu_{ij}.
$$

Summing square roots by Cauchy–Schwarz gives at most $\sqrt b$ missed mass. Finite minimax followed by choosing the most probable assignee gives a deterministic assignment with error at most $2\sqrt b$ against every response, as in [Cardozo, Section 2](https://arxiv.org/pdf/2612.27766v1#page=5). The punishment lemma applies at every genuine leaf. The fixed cutoff costs a vanishing fraction of a long horizon, and compliance loses at most $b$ plus the truncation error there. Thus $w$ is a uniform equilibrium payoff from $o$.

Assume $\mu>0$. Fix $0<h<\min(\mu/4,1/8)$ and let

$$
F_i=\ell_i-h/2,\quad z_i^*=\ell_i-h/4,\quad
\mathcal P=\prod_i[F_i,1],\quad W=8(n+1)/h
$$

where $n$ counts players. Use the continuous price

$$
L(D)=\min_{\mathcal K}
\left(\|U-D\|_1+b+W\sum_i(Z_i-D_i-h)_+\right).
$$

The immediate leaf bounds $L$ by $2n+1$. Hence every minimizing triple has $\|U-D\|_1+b>2h$, by the definition of $\mu$. Call an input regular if a continuous motion on a relative neighborhood starts at the identity and strictly lowers $L$ for every sufficiently small positive time, uniformly in the neighborhood.

An ordinary solution at $D$ is a stationary product at which each supported action at each state maximizes the episode Bellman score with terminal $D$ on return and $r$ on exit. Existence follows from Brouwer applied to simplex projection of each policy plus its row scores, with policy evaluation continuous by Section 2. Write $Y_i=D_i+H_i(x,D_i)$. For fixed opponents the maximizing value as a function of return payment is increasing and 1-Lipschitz in the weak sense, and is at least $\ell_i$ at return payment $\ell_i$ by Section 3. Thus $Y\in\mathcal P$. Prepending this episode to a minimizing suffix multiplies the first two costs by $1-q$ and cannot increase any penalty, since the response value at return payment $Z_i$ is at most $Y_i+(Z_i-D_i)_+$. Consequently

$$
L(Y)\le L(D)-2h q(x).
\tag{3}
$$

A safe solution has $v(x)\le D$ by the Bellman comparisons at every state.

## 5. Safe motion and short attempts

Fix a safe $x$ with $v(x)\le D$. From any state, playing $x$ until $o$ or exit and then using a leaf bounds each response payment by $E_i=\max(v_i(x),\ell_i)\le D_i+h/2$. Indeed each possible exit has conditional mean at most $v_i(x)$ given the state, past and the responding player's action, and the waiting time has the uniform tail bound. This return rule also works on surviving off-support moves. To schedule a prescribed row at a given state we first travel there at $x$ and then, after the scheduled draw, travel to the next specified state or back to $o$. Travel at a supported action is hazard free even if a player controls the travel times. An off-support action during travel triggers the return rule immediately on survival and pays at most $E_i$ including possible exit that date. The same bound increases by $o(1)$ for an off-support action against a row converging to its row of $x$. This implements a finite schedule with uniform tails. A player cannot avoid a scheduled comparison forever.

A neighbor replaces a nonempty set of players at **one** state by specified off-support actions, with positive hazard and zero hazard at every proper subreplacement. Denote its receipt by $R_J$. An owner is the replacing player for a singleton. For a finite mixture $\pi$ of neighbors assume every singleton pays its owner $D_i$. For $z$ sufficiently close to $D$ set

$$
Y_t(z)_i=z_i+t\sum_{J\text{ not owned by }i}\pi_J(R_{Ji}-z_i).
$$

For $0<t\le h/32$ whenever $Y_t(z)\in\mathcal P$,

$$
L(Y_t(z))\le L(z)-ht.
\tag{4}
$$

Here are the details that permit using [Cardozo's short-block estimate, Lemma 2](https://arxiv.org/pdf/2612.27766v1#page=6) with this schedule. Use many independent attempts at each indicated state. Give a block conditional hazard $u_J=t\pi_J/(1-t\sum_{I<J}\pi_I)$ by taking per-attempt hazard $a=1-(1-u_J)^{1/M}$ over $M$ attempts. Each participant substitutes independently with probability $(a/p_J)^{1/|J|}$ for neighbor hazard $p_J$. Only full substitution can exit. In the absence of alarms the prescribed payment and leaf probability become $(1-t)U+t\sum\pi_J R_J$ and $(1-t)b$.

Compute response benchmarks backwards from $z_i+h$, updating $B^-$ to the expected payment of a prescribed attempt with survival value $B^+$, except that $B^-=B^+$ for a singleton's owner. Their distance from $z_i+h$ is at most $2t$. On observing a supported own action, add its conditional expected payment with survival value $B^+$ minus $B^-$ to that player's running balance. If any balance exceeds $\xi>0$ or any action is unsupported, use the return rule on survival. A supported balance crossing is determined for its owner before seeing other current draws. Including exit, that action followed on survival by the return rule pays at most $E_i+o(1)<B^-$ since the row approaches the baseline. The same holds for unsupported actions. Otherwise, at incoming balance $c\le\xi$, backward induction bounds a response by

$$
B^-+\xi-c+(Z_i-z_i-h)_+.
$$

Indeed for increment $d$ with $c+d\le\xi$ the extra term after survival is nonnegative and at most $\xi-c-d+(Z_i-z_i-h)_+$. A different alarm only lowers this upper bound. Travel preserves the bound with no balance change. This proves the comparison against responses exploiting the full timing information.

For compliance, owner increments on own singleton attempts are nonpositive. The remaining increments are centered with variance at most $4a\beta_M$, where $\beta_M$ is the largest supported conditional hazard among these comparisons. It tends to zero by minimality, including for a member of a nonsingleton substitution. Presample the scheduled draws independently of travel. The maximal inequality and $\sum a\le-\log(1-t)$ show the alarm probability tends to zero at fixed $\xi$. Pass first to the compact limit and then let $\xi$ decrease to zero. For every retained block the benchmark change is

$$
u_J(R_{Ji}-B^+)\le t\pi_J(R_{Ji}-z_i)+(4t-h)u_J.
$$

Thus the penalties do not increase. The singleton omission changes the contracted first two costs by at most $t\|z-D\|_\infty$, proving (4).

If the mixture pays at least $F_i$ at each binding floor $D_i=F_i$, the motion stays feasible on a neighborhood for small time and $D$ is regular. We will also use the following sequence test. Suppose $y\to x$ has positive episode hazard, limiting conditional exit receipts at least the binding floors (a lower limit suffices), and every exterior action used along a subsequence pays its owner $D_i$ at $x$. Here exterior means positive unilateral hazard at $x$. Then $D$ is regular. Indeed decompose the exit law by state and list of draws outside the limiting supports. A proper positive-hazard sublist at that state outweighs a longer list by a diverging factor whenever the latter occurs. Zero limiting hazard of a list means zero hazard on every compatible supported profile. Thus all limiting mass is on neighbors. The factor $d_s(y)$ is common for comparisons at the same state. Compactness gives the required mixture. The same argument works with any bounded positive state weights having positive limits.

## 6. Sustaining live play and excluding large families

Write $\bar g_i=\sum_s d_s(x)\mathbb E_x g_{si}/\sum_s d_s(x)$ at a safe product. If $v_i(x)\le\ell_i\le\bar g_i$ for all players, $\bar g$ is a uniform equilibrium payoff. For clarity, solve the finite Poisson equation

$$
b_s^i=\mathbb E_x g_{si}-\bar g_i+\sum_t P_{st}(x)b_t^i
$$

by summing expected excess until the anchor with $b_o^i=0$. Monitor for each player the sums of conditional means of $g_i-\bar g_i+b^i_{\rm next}-b_s^i$ given that player's action and the current state under $x$. Set the next bias to zero at exit. Flag off-support actions immediately. Also flag the player if its sum exceeds $\alpha t$ at any $t\ge M$. On survival after a flag use $x$ until reaching $o$ or exiting and, at $o$, punish the first flagged player, breaking ties deterministically.

Under compliance the monitored increments are bounded martingale differences until the alarm. Under any deviation the opponents' sums still have this property up to and including the deviator's flag if their alarms are suppressed. Thus a union of exponential tail bounds makes the cost of alarms of compliant players uniformly small as $M$ grows. With those alarms suppressed, the deviator's sum through its flag or $T$ is at most $\alpha T+O(M+1)$ by the last passing check. The realized sum differs in expectation by zero since inclusion of each date is predictable, and biases telescope at bounded cost. At the flag the action and the earlier history determine the event before the opposing draws. Any exit then has conditional mean at most $\ell_i$. The return rule until $o$ has uniformly bounded expected duration and any exit there has the same bound. The subsequent punishment therefore bounds total remaining reward above by the remaining length times $\ell_i+\eta$ plus a uniform constant, also for a truncation during travel. Without alarms compliance earns $T\bar g_i+O(1)$. Taking small tolerances, large $M$, then large $T$ proves the assertion.

Call $x$ protected if for each $i$ with $v_i(x)<z_i^*$ the live mean and all positive-hazard receipts after a single replacement by another player are at least $z_i^*$ for $i$. It suffices to find a protected $x$ with $v(x)<F$ for each $h$. Compactness as $h\downarrow0$ gives the preceding inequalities by continuity at actions with positive limiting hazard. Suppose, to the contrary, no such $x$ exists for the fixed $h$. For a protected safe $x$ write $O_x=\{D:v(x)<D\}$. At its wall $v(x)\le D$ with equality for some owner, the corresponding singleton pays its owner $D_i$. The other binding floors are protected. By (4) there is a descent keeping the tied coordinate fixed, outside $O_x$. It works through $t=h/32$ starting at the wall, since every coordinate below $z_i^*$ is protected and the others have at least $h/4$ slack above the floor. Thus the decrease is at least $h^2/32$.

Let $\mathcal S$ be the closure of safe products having either a supported pure profile at some state with a random next state, or two nonconstant player draws **at the same state**. Enlarge to $\mathcal B$ by including safe products where two players at a common state each have at least two safe replies there, meaning replies of zero hazard against the given opponents. Both sets are closed. At every protected $x\in\mathcal B$, **all** inputs with $v(x)\le D$ are regular. We establish the comparisons needed for this assertion.

**A local lottery.** For $x\in\mathcal S$ the price is convex near $D$. Take any two nearby inputs with minimizing triples. At an approximating product travel to the specified state and make a bounded centered update of a lottery weight $w\in(0,1)$. With public transition randomness use a centered variable conditional on the realized joint action, zero except at the indicated profile. With two mixers take the product of two independent centered variables, one for each player. In either case normalize the variable $R$ to have absolute value at most one and equal one with positive probability under compliance. Even conditional on any supported action by a single player it has mean zero. Update to $w-wR$ when $w\le1/2$ and $w+(1-w)R$ otherwise. On reaching an endpoint travel back and use its suffix. Repeat up to a fixed count and on timeout use a leaf after travel. Use the original return rule on off-support draws.

Here approximating rows can have new supported actions. All supported moves are safe. Including the triggering exit, an off-support move against the approximating row followed by the original return rule pays at most $E_i+o(1)$, uniformly by continuity of the unnormalized one-step scores. This is below either input plus $h$ for that player. Thus the weighted average of the two response caps $\max(Z_i,z_i+h)$, with current weight, gives an upper bound by conditional expectation, including during travel. Compliance reaches an endpoint with probability tending to one and with the desired limiting probabilities. Compact closure and convexity of the cost at these caps give the claimed convexity. In particular a nonregular input here must be a relative local minimum.

**Two incompatible changes.** At $x\in\mathcal B\setminus\mathcal S$ take the state with two such players. Its row is pure since a mixer and another player's safe alternative would produce a safe rectangle with two mixers. A pair of their alternatives must exit with positive probability for the same reason. For $\|z-D\|_\infty<h/16$, put $C_i=z_i+h$. Make a single signal at this state by one of these players choosing an alternative with probability $\lambda\le h/32$, travelling as before. Off-support moves pay at most $E_i+\lambda<C_i-h/4$ including return. If a minimizing triple has $e=Z_i-C_i>0$, choose a signaler other than $i$ and set $\lambda=\min(h/32,4e/h)$. Travel back to a leaf on a signal, otherwise to the suffix. Even after the signal a deviating $i$ can obtain at most $E_i$ on the way to the leaf. At the signal row it has just one supported action. Thus its bound drops by at least $\lambda h/4$, other response penalties do not increase, and the first two costs increase by at most $(n+1)\lambda$. This contradicts optimality since $W\lambda h/4=2(n+1)\lambda$. Therefore all $Z_i\le C_i$ there.

Any two such inputs agreeing in the signaler's coordinate now permit mixing their suffixes with weight at most $h/32$ on the second one. The signaler cannot benefit by changing that weight since its caps coincide. Every other player has its weighted cap. This gives the convexity inequality on that initial segment. In particular, at a nonregular $D$ no cheaper nearby point can agree in a signaling coordinate. Otherwise, for each nearby starting point adjust the cheaper endpoint in just that coordinate to match the start, retaining strict improvement by continuity. The initial segments would give regularity.

Take the pair of alternatives with receipt $R$. Every binding player $i$ at this input with $R_i<F_i$ must have an alternative at this state. If it had none, give the pair their alternatives independently with small positive probability there. Every other own action there has strictly negative score $p(r_i-z)$ in expectation for $F_i<z<\ell_i$ close to $\ell_i$, and the prescribed one now does too. Other states have nonpositive scores. A response with nonnegative episode score from Section 3 would have to avoid this state and every exit. This violates the trap condition. Consequently each harmed binding player can signal. At least one such player exists or (4) gives regularity. From nearby $z$ follow the segment to $R$ up to the first of these binding floors, using time

$$
\min_{i:\ D_i=F_i,\ R_i<F_i}\frac{z_i-F_i}{z_i-R_i}.
$$

This tends to zero and other constraints hold. The endpoint shares a signaling coordinate with $D$. By (4) and the slice comparison, $L(z)\ge L(D)$. Again any nonregular point in question is a local minimum.

**From the comparisons to exclusion.** For this fixed protected product the closed complement of $O_x$ is nonempty by supposition. Its wall has a descent in that complement. Inside $O_x$ a nonregular point must be a local minimum by the previous paragraphs. The path argument of [Cardozo, Section 4.3](https://arxiv.org/pdf/2612.27766v1#page=13) now applies verbatim at the level of sets. For precision, take the least possible maximum price $a$ (infimum over paths) from such a minimum to the complement. If equal to the starting price, the nonregular points at that level in $O_x$ form a relatively closed and open subset of $\{L\le a\}$ containing the start and missing the complement, by wall regularity and local minimality. Otherwise take the closure of the start's component of $\{L<a\}$. Every level-$a$ boundary point inside $O_x$ is regular since cheaper points approach it. At a regular point of level $a$, all nearby points of price at most $a$ lie in the closure of the same strictly lower component, and those below $a$ lie in that component itself, by the continuous local descent. A wall point in this closure would allow reaching the complement below $a$ via its wall descent. Thus this closure too is relatively closed and open in the closed sublevel and misses the complement. In either case compact separation gives a neighborhood whose boundary has minimum price greater than $a$, a contradiction.

## 7. Choosing deterministic menus

At a safe product outside $\mathcal B$, at any state either a pure row has no alternative safe reply, or just one player has a menu of at least two safe replies against pure opponents. All supported pure transitions are deterministic. Every safe alternative also has deterministic transition, since mixing it in could otherwise approximate the product by members of $\mathcal S$. All choices on a menu have the same successor. Indeed fix pure supported choices elsewhere. Every resulting deterministic map is a single cycle through every state by the trap condition. Changing one image in a permutation cannot give another permutation.

For every state, player $i$ and pure opposing background with a full menu $A$ of at least two safe replies all sending play to the same state with certainty, choose a distribution $t_A$ on it. For $a\in A$ denote by $f_{jc}(a)$ the expectation of $p(r_i-z_i^*)$ if opponent $j$ changes to $c$ at the background. Maximize stage payoff to $i$ subject to

$$
\mathbb E_t f_{jc}\ge0\quad(j\ne i,\ c\text{ any action of }j).
\tag{5}
$$

If infeasible choose any split. Otherwise linear programming duality gives constants $\lambda_{jc}\ge0$ with

$$
g_i(a)+\sum_{j,c}\lambda_{jc}f_{jc}(a)\le \mathbb E_{t_A} g_i
\quad(a\in A).
\tag{6}
$$

Use as labels the finite list of safe products outside $\mathcal B$ with each such menu at its selected split. Count a product just once. A product in this list may have splits at different states owned by different players.

We record when (5) must be feasible. Suppose $x$ is safe, $v_i(x)<z_i^*$, and the background occurs as $x_{s,-i}$. Choose $z^*_{i}<z'<\ell_i$. If (5) is infeasible there is a nonnegative weighted sum strictly negative for every menu action, by separation. Perturb each opponent independently from the background toward its listed actions with probabilities $\epsilon$ times those weights. The expected score $p(r_i-z')$ on each menu action has strictly negative first coefficient. All outside actions had strictly negative scores already. Other states have nonpositive scores under the unchanged opponents. A nonnegative episode score would require a response avoiding both exit and $s$, impossible as in Section 6.

## 8. Coupled Bellman equations

We use one continuous system on the product of policy simplexes. For policy $y$ and player $i$ define local tests on a pure own action $a$ at $s$ against $y_{s,-i}$ by

$$
f_{g,s}(a)=\mathbb E[g_i-z_i^*],\qquad
f_{sjc}(a)=\mathbb E_{a,c,y_{s,-\{i,j\}}}[p(r_i-z_i^*)].
$$

There is one live test $F_g=G_i(y,z_i^*)$ and one test $F_{sjc}=d_s(y)\mathbb E_{y_{si}} f_{sjc}$ per replacement. Let $w_r=(-F_r)_+$ over this list, $e_i^2=\sum_r w_r^2$ and

$$
J_{si}(a)=w_g f_{g,s}(a)+\sum_{j,c} w_{sjc} f_{sjc}(a).
$$

Then $\sum_s d_s(y)\mathbb E_{y_{si}} J_{si}=-e_i^2$. Choose a continuous cutoff $\chi$ between zero and one equal to one near $\mathcal B$ and zero near all labels. If one set is empty choose accordingly. For $0<\delta<1/2$ put $\theta=\delta\chi(y)$ and form the per-stage scores

$$
k_{si}(a)=\mathbb E_{a,y_{s,-i}}[p(r_i-D_i)]+\theta J_{si}(a).
$$

Evaluate the episode using these scores, writing $V_i=(I-K(y))^{-1}\mathbb E_y k_i$. Add the continuation $K_s(a,y_{s,-i})V_i$ to the action score.

For a menu as in Section 7 let $l$ be the owner's mass outside the menu plus the sum of opponents' probabilities of departing from its background at this state. When $l<\delta^2$ let $t$ be the conditional split on the menu. Add to menu actions the centered vector

$$
(1-l/\delta^2)\big[t_A-t-\langle t,t_A-t\rangle\mathbf 1\big].
\tag{7}
$$

Do this separately at each state. For each owner at a state at most one background can be active. The correction has mean zero. Let $S$ denote all corrected scores. With $Q$ the Euclidean projection to the product of simplexes, solve

$$
u-Q(Qu+S(D,Qu))=0.
\tag{8}
$$

All roots are policies $y$ supported on maximizing actions in every row. The map has degree one on a large cube by straight homotopy to a translation of the identity. In an active menu the expected uncorrected action score under $t$ equals the row value $V_{si}$, since the correction is centered and every used action attains the maximum. Comparison with $t_A$ bounds its uncorrected score above by

$$
V_{si}-(1-l/\delta^2)\|t_A-t\|_2^2 .
\tag{9}
$$

We next address a detail particular to several states. A limiting policy having positive episode hazard need not be far from a deterministic menu at some other state. Nevertheless it is an ordinary solution. Along any converging sequence of roots with $\delta\to0$ and $D'\to D$, the values converge to those without tests by bounded occupation. On every persistently active menu all limiting uncorrected scores coincide because the entire menu has zero hazard and the same successor at the limiting background. Their common score is the limiting row value by the centered comparison. All other action comparisons pass to the limit unaltered. Taking subsequences to fix the active list proves ordinary optimality at every state. Thus (3) applies to any limit with positive hazard. At a safe limit $x$, $V_i\to0$, $v(x)\le D$, and each exterior action used infinitely often has receipt $D_i$ for its owner. Indeed it cannot belong to a persistently active menu.

## 9. Comparing two different occupation laws

Here the departure of opponents from a menu may be small but much larger than the hazard of an entire episode. We need a fourth-order error.

**Comparison lemma.** Suppose $y\to x$ with $x$ safe, $v_i(x)<z_i^*$ and $\delta\downarrow0$. Pass to a subsequence fixing the active menus of $i$. For some stationary response $t_i$, equal to the selected split at these states and using only safe replies at $x$ everywhere, we have, with $d'=d(t_i,y_{-i})$,

$$
H_i((t_i,y_{-i}),z_i^*)+\theta\sum_s d'_s\mathbb E_{t_{si}}J_{si}
\ \ge\ -C(\theta^2 e_i^2+\delta^4).
\tag{10}
$$

The lemma needs no root assumption. It also holds for an arbitrary declared subset of menus with $l<\delta^2$ and any $0\le\theta\le\delta$.

**Proof.** Suppress the player index and fix $z^*<z'<\ell$. Set $b=\theta e$, $u=\theta w_g$. Construct auxiliary stationary product opponents. At an inactive state independently replace opponent $j$ by $c$ with probability $\theta w_{sjc}$ (mutually exclusive choices within a player). At an active state start from the **pure background** and use probabilities $u\lambda_{jc}$ from (6), which is available by Section 7. All probabilities are feasible eventually. Section 3 gives a pure stationary response with nonnegative episode score at $z'$ with live coefficient $u$. Take a subsequence on which this response is fixed. Its limiting policy against $x_{-i}$ has zero episode hazard. Otherwise all its positive hazards pay strictly less than $z'$ and the limiting score is negative. Thus every state has positive limiting occupancy and the response uses only safe replies. At active states replace that response by $t_A$, leaving its other actions fixed, to get $t_i$. Its limiting policy is also safe.

Write $\widehat d$ for the auxiliary occupancy before the last replacement, $\widehat k_s$ for its local unperturbed-incentive score $p(r-z')+u(g-z')$ in expectation, and $k'_s$ for the local summand of the left side of (10) before multiplying by $d'_s$. At inactive states let $p_s$ be the response hazard against the original $y_{-i}$. Uniformly, with $\Delta=z'-z^*>0$,

$$
\widehat k_s\le k'_s-\Delta p_s+C b p_s+C b^2,\qquad
|\widehat k_s|\le C(p_s+b).
\tag{11}
$$

In fact the unchanged term loses $\Delta p_s$, removal of original mass costs at most $Cbp_s$, a single replacement at $z'$ contributes at most its test at $z^*$ times its replacement probability up to second-order errors, and two replacements or the change in the live term cost $O(b^2)$. At active states, using (6) for the pure response,

$$
\widehat k_s\le u(\mathbb E_{t_A}g-z^*)+C b^2,\qquad
|\widehat k_s|\le C b .
$$

Here every first-order replacement is bounded above by its score at $z^*$ and is charged at rate $u\lambda_{jc}$. Against the original opponents the target split has nonnegative single-replacement scores at the background by (5). The total probability of two departures is $O(\delta^4)$. The weighted tests and live term change by at most $C b\delta^2$ from their background values. Hence

$$
k'_s\ge u(\mathbb E_{t_A}g-z^*)-C(\delta^4+b\delta^2).
\tag{12}
$$

The two live transition rows differ by $O(b+\delta^2)$ at **every** state. At active states this uses the common successor of all menu choices. Thus the resolvent identity gives $\|\widehat d-d'\|_\infty\le C(b+\delta^2)$ and $\min_s d'_s$ stays bounded below by a positive constant. The error from changing occupations in $\sum\widehat d_s\widehat k_s$ is at most

$$
C(b+\delta^2)\left(\sum_{s\text{ inactive}}p_s+b\right).
$$

Absorb the terms proportional to $p_s$ using $\Delta d'_s p_s$ in (11). The remainder is $O(b^2+\delta^4)$ by $2b\delta^2\le b^2+\delta^4$. The nonnegative auxiliary score proves (10). All subsequent uses may pass to these subsequences, or argue by contradiction on a violating subsequence.

**Labels are protected.** Apply (10) at the constant policy of a label for any player with $v_i<z_i^*$, declaring all its own menus active and choosing $\theta=\delta$. Every other state has just one safe reply for this player. Thus $t_i=x_i$ and (10) gives $\delta e_i^2\le C(\delta^2 e_i^2+\delta^4)$. Letting $\delta$ decrease gives $e_i=0$. All states have positive occupation, so this is protection.

## 10. Which roots can return?

Consider the compact graph of limits of roots of (8) with $\delta\downarrow0$. At a nonregular $D$ every safe limit $x$ is a label strict at $D$. To prove this, use the preceding notation along the convergent sequence, allowing $D'\to D$. Against $y_{-i}$ let $q'_i$ be the episode hazard of the comparator from (10). For $v_i(x)<z_i^*$, apply (1) using (9) at active states and ordinary maximization elsewhere. This yields

$$
H_i(y,D'_i)\ge
(\theta-C\theta^2)e_i^2+(z_i^*-D'_i)q'_i-C\delta^4 .
\tag{13}
$$

In particular at a binding floor the middle hazard term is nonnegative eventually. If $q(y)/\delta^4$ were unbounded, a subsequence would give limiting conditional receipts at least the binding floors by (13). Every exterior action used infinitely often pays its owner $D_i$ by Section 8. The sequence test would give regularity. This reasoning also applies with no binding floors. Hence

$$
q(y)=O(\delta^4),\qquad e_i=O(\delta^{3/2})
\quad\text{for binding players when }\chi(y)=1.
\tag{14}
$$

If $x\notin\mathcal B$, at each menu every opposing departure and every off-menu own move has strictly positive limiting unilateral hazard. By the positive visits at $x$, their individual masses are $O(\delta^4)$. Thus (7) acts with coefficient tending to one. Since all uncorrected menu scores tend to zero, (9) forces the selected split. This makes $x$ a protected label. A tie would give wall descent, hence strictness.

If $x\in\mathcal B$, $\theta=\delta$ eventually. A failure of protection implies some $i$ with $v_i(x)<z_i^*$ has $e_i$ bounded away from zero. This player is nonbinding. By (13) and (14), $q'_i\ge c\delta$ for some $c>0$. Form a new policy by mixing the comparator into $i$'s row with weight $\delta$ at **every** state. Its occupations tend to $d(x)>0$. The comparator term contributes at least $c'\delta^2$ to its hazard because the comparator occupations are bounded above. For any binding $j$, the comparator row's expected score $p(r_j-z_j^*)$ at each state is bounded below by $-C\delta^{3/2}$ by the replacement tests of $j$ in (14) and positive visits. Thus the new episode score for $j$ at $z_j^*$ is at least $-C(\delta^4+\delta^{5/2})$, using bounded occupation ratios for the old part. Dividing by the new hazard gives a lower limit on conditional receipts of at least $z_j^*$. The comparator added only replies safe at $x$, so the exterior owner condition persists. This again contradicts nonregularity. Hence $x$ is protected, which contradicts Section 6 for $\mathcal B$.

Conversely, each strict label $x$ is an isolated root of degree $+1$ in a fixed ball for nearby inputs and all sufficiently small $\delta$. In such a ball $\chi=0$. The only corrections that can act belong to the label's menus, since any other active background along a sequence converging to the label would give a second menu or a different pure background there. Each exterior score is strictly negative relative to a supported one, uniformly after shrinking the ball, by strictness, continuity of evaluation and the bound on the correction by twice the split distance. Interpolate the scores to $x-y-2\mathbf 1_{\rm exterior}$. The same strict exclusions persist. With exterior mass zero the prescribed hazards vanish, all evaluations are zero and each menu has coefficient one. Both endpoints on the menu give $t_A-t$ up to an additive constant. The maximizing condition forces $t=t_A$. At the final endpoint the projected map is constant $x$, giving the claimed index by homotopy. These isolators also isolate the labels in the limiting fiber.

## 11. Global conclusion and starting states

We detail the topological transfer to indicate exactly where the one-state proof enters. Use output $D+H(y,D)$ coordinatewise, clipped to $\mathcal P$ for arbitrary projected rows. On limiting roots clipping is inactive and the output is either the input itself or strictly cheaper by (3). For any component $V$ of a strict sublevel, the degree $k_V$ of roots sending an input in $V$ into $V$ is well defined at sufficiently small positive perturbation, locally in the input, and constant on $V$. Indeed the limiting outputs avoid the boundary. Compactness gives isolating neighborhoods and homotopy invariance within them. The same holds for grouping outputs into several disjoint open targets covering all limiting outputs. Locally only finitely many targets are needed by compactness. At a price minimum $v$ in $V$ (the boundary is at the sublevel cutoff) there are no cheaper outputs in $V$. By Section 10 the count is $k_V=|A(v)|$, where $A(y)$ is the list of strict labels at $y$.

We use the component count of [Cardozo, Proposition 3 and its proof](https://arxiv.org/pdf/2612.27766v1#page=18). It is a statement about these degrees, the price and the label regions. The hypotheses just checked are continuous output and compact limiting graph with strict decrease off the returning fiber, isolated positive unit indices at nonregular inputs, and a common wall decrease with a path preserving nonstrictness. For completeness the transfer argument is as follows.

If $k_V\ne|\bigcap_{y\in V}A(y)|$, choose a failing component, over all levels, meeting the fewest boxes of a fixed finite relative open box cover on which price oscillation is less than $h^2/32$. Some label strict at $v$ is lost. Let $E$ be its nonstrict region and $a$ the infimum of maximum price over paths in $V$ from $v$ to $E$. Its wall descent gives $a\ge L(v)+h^2/32$ and $a$ is below the defining cutoff of $V$. Among components of $\{L<a\}$ in $V$ let $B$ be the union of those meeting $E$. Each such component $H$ misses a whole cover box containing $v$, since that box lies in the strictly lower component of $v$. Hence each $H$ satisfies the count.

In the compact set $K=V\cap\{L\le a\}$ consider inputs outside $E\cup\overline B$ sending degree zero into each such $H$ separately. The set contains $v$ and is relatively open by grouping outputs into the individual $H$ and the complement of $\overline B$. At a regular limit point the local descent incidence of Section 6 prevents membership in $\overline B$ or $E$. In the latter case the wall descent enters a component meeting $E$. In either case all nearby sublevel points would be in $\overline B$. A nonregular limit point belongs to no boundary of a strict label region. The strict list is locally constant and contains the chosen label. Excise its list of isolators. Remaining limiting outputs are strictly cheaper, so the remaining degrees into the same individual targets are locally constant and zero for the indicated $H$, as seen from the approaching inputs. If the point lies in $\overline B$, take a nearby input in one such $H$. All strict labels now return into $H$ with index one. Thus $k_H$ equals the local list size, impossible since the list common to $H$ omits the chosen label. This proves relative closedness too. Compact separation as in Section 6 contradicts the definition of $a$.

Taking a cutoff above every price, total degree one therefore forces a label strict throughout the box, including at $F$. This contradicts the supposition in Section 6. Passing to the safe limit or using the tree case proves existence from the anchor.

For every other start first play a stationary equilibrium up to exit or the first visit to $o$, paying the anchor's uniform equilibrium payoff on that visit. Existence follows by the same projected Bellman argument as in Section 4, now on states other than $o$. The initial period has uniformly bounded expected length. Use the anchor profile on arrival, ignoring the preceding history. Even a conditional response using the full history is covered by the uniform bound. Specifically, a continuation with tolerance $\eta$ and minimum horizon $T_0$ contributes at most $\eta T+T_0$ total error at any remaining horizon up to $T$, for the respective upper or lower comparison. The initial period changes the comparison to the auxiliary terminal payment by at most its expected length, including paths not yet stopped. This yields uniform equilibrium payoffs for all starts.

Finally substitute earlier blocks' equilibrium payoffs as permanent receipts on entering them. In the actual game restart their profiles at entry. At a fixed accuracy, replacing such a receipt at any random entry has the same $\eta T+T_0$ bound in total for compliance and in the upper direction for deviations. The estimates condition on each entry history and the remaining horizon. Induction over finitely many blocks, dividing the error allowance among them, proves the theorem.

## 12. Boundary of the method

A proper trap can hide states even at zero episode hazard, destroy the uniform waiting-time bound, and let one deterministic choice change the successor without preserving a cycle. The occupation comparison and the component count here do not settle that case. For example, a two-state strongly connected live graph with both a sure self-loop and a sure switch at each state can have infinite waiting time for the other state. Taking a small exogenous chance of switching and then sending it to zero does not justify a common horizon threshold for the original table.

The proof uses the ordinary finite-dimensional projection, degree, linear programming and semialgebraic monotonicity theorems. The accompanying formal certificate isolates finite inequalities and structural steps. The stochastic strategy construction, limiting and topological existence arguments should be assessed from this manuscript. No priority or human review is claimed.
