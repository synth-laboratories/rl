# The price of a fixed feedback schedule in stochastic bandits

## A lower bound for actual reward instances

**Yes.** Five announced batches suffice for the power $7/4$. A longer construction gives the power $2$ with a universal constant and $O(\log\log\alpha)$ batches. Conditional on the labeling, all rewards are independent Bernoulli draws, and the player sees each individual outcome at the end of its batch.

Qiao and Wu ask in [Appendix A](https://arxiv.org/pdf/2611.17500v1#page=15) whether a numerical obstruction in their analysis can occur on actual instances and constrain every algorithm. Their [Theorem 4](https://arxiv.org/pdf/2611.17500v1#page=5) gives the power $3/2$. Their [Proposition 4](https://arxiv.org/pdf/2611.17500v1#page=26) compares two sums for abstract sequences. We hide a distinguished arm among several groups of near substitutes. At each step a comparison experiment makes that arm exchangeable with one group for one more allocation decision.

Two methodological precedents are [Tao, Zhang and Zhou, Lemma 27](https://arxiv.org/pdf/1904.03293v2#page=27), who exchange distributions across rounds for pure exploration, and [Karpov and Zhang, Corollary 3](https://homes.luddy.indiana.edu/qzhangcs/papers/aaai24-dist-bandit-regret.pdf#page=3), who translate a collaborative regret lower bound into a batched one. Here the sizes and gaps of the groups are chosen together so that the complexity of very small gaps does not overwhelm the loss forced by the last batch.

### Statement

Choose any integer $a\ge 2^{60}$ and positive integer $k$. Use $2k+1$ batches of lengths $b_j=a^j$ for $1\le j\le 2k+1$. Thus $T=\sum_j b_j$ and the maximum of $b_1$ and the ratios of a batch length to the entire previous length is $\alpha=a$. The first length and the second ratio both equal $a$. Each later denominator includes the preceding batch.

There is an arm count $2\le N\le a^k$ and a distribution over permutations of a single multiset of Bernoulli means such that every randomized learner has expected regret, averaged over the permutation, of at least

$$
\frac{3c}{16} a^{\,2-2^{-k}} D,\qquad
c=2^{-24},\qquad D=\sum_{\Delta>0}\frac{1}{\Delta}.
$$

Here $R$ is the random sum of the gaps of the selected arms over all pulls. For each fixed labeling the expected shortfall in cumulative reward equals $\mathbb E R$ by conditioning on the choice of each batch. The sum defining $D$ counts arms with multiplicity. Each gap $\Delta$ is the best mean minus the mean of that arm. The learner can know $T$, the entire schedule and even the multiset in advance. It can assign any sequence of arms to a batch depending on past observations and its randomization. In particular, for each learner there is a fixed labeling attaining the bound in expectation over rewards and the learner. This last choice can depend on the learner.

At $k=2$ this answers the five-batch question with lower-bound constant $3c/16$. Given a desired minimum scale $a_0$, take an integer $a\ge\max\{a_0,2^{60}\}$. For $k=\lceil\log_2\log_2 a\rceil$ we have $a^{-2^{-k}}\ge 1/2$, so the bound is at least $(3c/32)a^2 D$. Here $\log(NT)$ grows as $O(\log a\log\log a)$. The quadratic power of the [known upper bound](https://arxiv.org/pdf/2611.17500v1#page=4) is therefore necessary in this sense. Whether its extra logarithm is needed remains a separate question. The construction does not assert a quadratic penalty for every schedule.

### Groups of arms

Write $Q=a^k$. For $0\le i\le k$ put

$$
w_i=2^{i-k},\qquad x_i=i-1+2^{-i},\qquad
d_i=c w_i^4 a^{-x_i},\qquad
M_i=\lfloor Q w_i d_i\rfloor .
$$

Take $M_i$ arms of mean $1/2-d_i$ in group $i$ and a single distinguished arm of mean $1/2$. Assign these roles uniformly at random to the $N=1+\sum_i M_i$ labels.

The first exponent is zero and $2x_i=i+x_{i-1}$ for $i\ge1$. Consecutive exponents differ by at least $1/2$, so $d_i/d_{i-1}\le16/\sqrt a<1$. In particular all means lie in $[1/4,3/4]$. The raw group sizes $Qw_i d_i$ decrease since their successive ratios are at most $32/\sqrt a$. The last raw size is $ca^{1-2^{-k}}\ge64$. Hence $M_i\ge64$ and $M_i\ge Qw_i d_i/2$ throughout. Using $\sum_i w_i<2$ gives

$$
D=\sum_i M_i/d_i\le 2Q,\qquad
N\le 1+2c Q\le Q .
$$

The allocation of complexity across groups matters. Groups encountered early can receive very small weights. Their effect on the final exponent is repeatedly halved.

### How far one may change the distinguished arm

Write $P_{k+1}$ for the true joint experiment, including the random permutation, the learner and the rewards. Under $P_i$ for $0\le i\le k$ give the distinguished arm mean $1/2-d_i$, leaving the rest unchanged. Keep the same learner and all its inputs in every experiment, including any information about the true multiset. The comparisons only evaluate this decision rule on alternative data. They require no performance guarantee for the rule under these other laws.

Let $C_j$ count pulls of the distinguished label up through and including batch $j$. Conditional on the vector of means in experiment $P_i$, the distinguished label is uniform among $M_i+1$ identical arms. It remains uniform given all decisions and rewards because the learner never sees the hidden mark and the data distribution within the group is independent of the mark. Hence for every $j$

$$
\mathbb E_i C_j \le \frac{\sum_{l=1}^j a^l}{M_i+1}\le \frac{2a^j}{M_i}.
$$

The key distinction is between committing to a pull and observing its outcome. Suppose an event uses the hidden labels, the actions through batch $j+1$ and the rewards through batch $j$, and requires $C_j\le r$. In comparing two laws with different means $p,q$ for the distinguished label, its probability changes by at most $2\sqrt{r}|p-q|$ for $p,q\in[1/4,3/4]$.

To see this, generate separate independent reward sequences for each label and a common random seed for the learner. To decide the event we need at most $\lfloor r\rfloor$ rewards of the distinguished arm. If its count through the first $j$ batches would exceed this limit, the event has already failed. The next batch's choices require no rewards from that batch. Conditional on the labeling, the other random inputs have the same law, so the difference is bounded by total variation between two Bernoulli products of length $\lfloor r\rfloor$.

Indeed the single-draw sum of squared differences of square roots is at most $2(p-q)^2$ by rationalizing each difference. For $m$ independent draws this sum is at most $m$ times the single-draw value, since the affinity $\sum_x\sqrt{P(x)Q(x)}$ multiplies and $1-u^m\le m(1-u)$ on $[0,1]$. Total variation is bounded by the square root of that sum by Cauchy–Schwarz applied to the difference and sum of square roots. This proves the claimed, slightly looser constant.

### Successive comparisons

Define thresholds

$$
r_0=\frac{32a^k}{w_0M_0},\qquad
r_{i+1}=\frac{32a^{k+i+1}}{w_iM_i}\quad(0\le i\le k).
$$

Let $E_i$ require $C_{k+l}\le r_l$ for all $0\le l\le i$. In $P_0$ the probability of $E_0$ is at least $1-w_0/16$ by the mean bound and Markov's inequality. In $P_i$ adding the next constraint costs at most $w_i/16$, since it concerns $C_{k+i+1}$.

Now compare $P_i$ and $P_{i+1}$ on $E_{i+1}$. This event includes the old constraint $C_{k+i}\le r_i$ and uses no rewards from batch $k+i+1$. The distinguished mean changes by at most $d_i$. Thus

$$
P_{i+1}(E_{i+1})\ge P_i(E_i)-w_i/16-2\sqrt{r_i}d_i.
$$

The last term is at most $w_i/32$. For $i=0$ the lower bound on group size gives $r_0d_0^2\le64c w_0^2$. For $i\ge1$ it gives

$$
r_i d_i^2\le
64c\frac{w_i^8}{w_{i-1}^6}
a^{i+x_{i-1}-2x_i}
=4096c w_i^2=w_i^2/4096.
$$

Summing costs the initial $w_0/16$ and at most $(3/32)\sum_i w_i$ thereafter, in total at most $1/4$. Under the true experiment $E_{k+1}$ therefore holds with probability at least $3/4$.

### Regret

The last threshold is $32a^{2k+1}/M_k\le a^{2k+1}/2$. On the event just obtained, at most half of the final batch can have been devoted to the unique best arm. Every other arm has gap at least $d_k$. Nonnegativity of all gaps now gives

$$
\mathbb E R\ \ge\ \frac38 a^{2k+1}d_k
=\frac{3c}{8}Q\,a^{2-2^{-k}}
\ \ge\ \frac{3c}{16}D\,a^{2-2^{-k}}.
$$

This uses the sum of mean gaps, so no claim about concentration of the realized reward is required. The prior is uniform on a finite set and $D$ is the same for all permutations. Averaging gives the stated fixed-instance conclusion.

### Connection to the formal statement

The proof uses finite probability tables. Fixing all the learner's random coins selects a deterministic policy on the finite set of possible histories of pulls and binary outcomes. There are finitely many such policies, so an arbitrary distribution of seeds induces a finite mixture. Include the true unordered multiset as fixed advice, unchanged across labelings and comparison experiments.

For each comparison, first fix a policy, the labeling and reward tapes for all other labels. Sample the marked tape only as needed. Return false as soon as its permitted length would be exceeded at the old checkpoint. No reward of the newly chosen batch is needed. The resulting test is a binary tree of depth at most the old cap rounded down, with leaf values zero or one. Padding a shorter branch with unused draws preserves its value. A common random split can implement each step of a finite mixture, by splitting off one positive-weight atom and normalizing the rest. These are the leaf, coin and shared cases in the formal test.

For each cut in experiment $P_i$, first generate the unmarked groups of equal means, the policy and a full history. Each possibility gives one row, weighted by its probability. Use one column per arm of mean $1/2-d_i$. Enter its total pulls, and flag the column if making it the distinguished arm satisfies all old caps but violates the new one. The row sum of pulls is bounded by the prefix length. Uniformity of the hidden mark makes the flagged fraction, averaged over rows, exactly the probability lost at the cut. For the first cut the old event is certain.

For the final table take as rows the true outcomes, including the mark, with their probabilities. Store the counts played from each group in the last batch and flag $E_{k+1}$. The marked count in the last batch is no larger than its cumulative count. The table's mean gap cost is a lower bound on the full cost. These constructions justify the inputs to the checked comparison and final-charge arguments. The passage from a randomized protocol to these tables is part of the written proof.
