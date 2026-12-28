# What one more inference step buys

This question combines two different experiments. One pays for autoregressive tokens and asks which graph computations a parallel vote can perform. The other pays for samples, lets the history affect future draws, and asks how close a selected action can come to a comparator. In both experiments the information available **before the next draw** matters.

* On the graph side, the proportional vertex-query simulation is false. We give a bounded-depth, logarithmic-precision Transformer using a growing, sublinear number of tokens on the very two-path distribution from the paper. Its worst-case advantage there is positive but exponentially small. A second construction gets perfect classification on randomly relabeled pairs of identical connected components using a growing number of tokens, while even a much larger budget of neighborhood queries gives exactly chance accuracy. We also give a circuit size tradeoff, an exact allocation rule and examples requiring different allocations. The query-model refutation does not settle general worst-case connectivity in constant circuit depth.
* On the sampling side, the scalar lower benchmark in the question is false for general comparators. For any finite set of answers we give the **exact** minimax expected regret, hence the exact sample complexity, without a margin or small-error condition. The result is a control problem on the sets the sampling policy reaches. It handles unknown comparators and unknown models as specified below. With unrestricted prompt design, the benchmark up to a logarithm uses the **convex hull** of the reference policies. With sample-built histories the entire parallel cost can be unavoidable. Under the paper's favorable margin assumption we remove the square-root overhead, replacing it with an additive discovery cost, and give matching examples.
* For imperfect reward models we give an exact reduction at every uniform score-error radius, including the limiting risk under unrestricted manipulation. We also distinguish the best possible policy from the behavior of the particular reward-filtered algorithm. We give a necessary and sufficient condition for permanent failure with any finite collection of accepted decoys. A second finite test distinguishes polynomial and exponential recovery, even with tied likelihoods. For two references, when a reference that never hits the goal has a nonconstant tie against one that does, we quantify the cost of the starting prior uniformly in the budget. With one decoy we get the full leading asymptotic, including ties. In one three-reference family even the number of feedback rounds needed to match sequential performance changes from logarithmic to linear at an exact threshold.

## 1. Specify the experiment before choosing a budget

[Mirtaheri et al., §§2–3](https://arxiv.org/pdf/2505.21825v2#page=4) give a list of undirected edges and distinguished vertices $s,t_1,t_2$, exactly one of the last two connected to $s$. A vertex query reveals all neighbors of a vertex named by the algorithm. Its other computation and its choice of names are unrestricted. The proposed abstraction allows $O(T)$ such queries for a chain of $T$ tokens. We count a token even if it just supplies random bits. Unless stated otherwise we use polynomial-size networks, constant depth per generation, a polynomial-size vocabulary, $O(\log n)$-bit parameters and activations, and fresh randomness. We give direct constructions below. A bound on serial tokens alone does not charge the full cost of a wide forward pass.

[Yu et al., §3 and Algorithm 1](https://arxiv.org/pdf/2512.04558v1#page=4) put a finite prior $w$ on reference distributions $q_i$ for a fixed original prompt. Keep positive-prior indices only. For a history of answers $h$ with positive likelihood the next distribution is
$$
 p_h(a)=\sum_i w_i(h)q_i(a),\qquad
 w_i(h)=\frac{w_i\prod_{z\in h}q_i(z)}
                   {\sum_j w_j\prod_{z\in h}q_j(z)} .
$$
Repeated answers in a history enter with multiplicity. Each fresh call to this kernel returns a new draw, conditionally on the submitted history. In particular starting again with the empty history draws from $p_0=\sum_iw_iq_i$. The original prompt stays fixed. Queries at zero likelihood are excluded because Bayes' rule there supplies no prediction.

We first take a finite action alphabet $A$. Rewards are in $[-1,1]$ with a unique maximum at 1, as in Assumption 3.1. A policy samples $n\ge1$ times and returns a **sampled** action. This restriction is used in the paper's lower-bound proof. We cover both this convention and, separately, what goes wrong without it. Purely parallel draws have $h$ empty. In a sample-built history one can for example use any ordered subsequence of earlier draws. In unrestricted prompt design one can instead supply arbitrary positive-likelihood histories, paying only for the oracle calls. These meanings of the query protocol give different answers. No free synthetic histories are used in the burn-in upper bound.

Fix a comparator distribution $\pi$ or a nonempty class $\Pi$ that contains the comparator. A guarantee uniform over rewards refers to the supremum of expected regret
$$
               \pi r-\mathbb E r(\widehat a),\qquad
               \pi r=\sum_{a\in A}\pi(a)r(a).
$$
For a singleton class the comparator is specified. Taking $\Pi$ to contain every point mass means comparing to the unknown optimum. For a fixed known reward function, a reward-agnostic minimax lower bound need not be necessary. We give both pointwise guarantees and uniform ones.

## 2. A vertex-query simulation fails

### 2.1 Direct Transformer implementation

Here are implementation details shared by the two constructions. They use ordinary causal softmax attention, pointwise affine maps with ReLU and residual channels. A special end-of-input position precedes generation. Edge endpoint names and position types can be separate fields on a token. With the two IDs on consecutive tokens one can instead collect the ordered input symbols in distinct position slots. All input sizes and bounds on the number of positions are polynomial. Padding to a fixed input length for a given size is harmless.

At each position form local binary fields. With one-hot positional and symbol codes a ReLU of their sum minus 1 writes the conjunction to the corresponding position-symbol slot. Give one attention head zero scores. At the last position the uniform weights give a vector of slots with entries either zero or the reciprocal of the prefix length. For maximum length $P$, use the ramp
$$
                (4Px-1)_+-(4Px-2)_+ .
$$
It recovers the bits exactly even with absolute error $1/(8P)$ in the averages. There is only one nonzero summand per slot. The exact nonnegative integer threshold at $k$ on an integer count $u$ is
$$
                (u-k+1)_+-(u-k)_+ .
$$
Thus any fixed number of stages of unbounded fan-in counts and Boolean threshold tests on the recovered fields costs constant depth. At each subsequent layer one can write fresh coordinates, zeroing the attention contribution when only a local map is needed. All widths are polynomial in the constructions, all counts are polynomially bounded, and logarithmic precision with a sufficiently large constant implements the ramps and sums. This argument also works with one-hot positions including the tokens emitted so far, so the decoder can select the rule for the next position. It does not encode the input in a high-precision real.

A count's parity is the sum of its positive threshold bits with coefficients $+1,-1,+1,-1,\ldots$. Equality of names, counting degrees, an AND over incident edges and an OR over vertices use a constant number of such stages. We use fair independent $b$-bit tokens, $b=\max(1,\lfloor\log_2 n\rfloor)$, obtained by equal logits on an alphabet of size $2^b$. Token bits are fields of the vocabulary embedding. To use a shared input and output vocabulary, round its size up to a power of two large enough to encode all its input symbols. Draw uniformly across that alphabet at the random steps and take the low $b$ bits. Every bit string has the same number of preimages. At the answer step parse the high bit as the binary answer, or use a final two-symbol mask if literal answer tokens are required. We allow a final bit readout of the computed logits. Equivalently, one can sample a final token and return its leading bit. In that convention use identical logits within each half of the alphabet, equal across halves for a fair fallback, and a positive logit difference favoring the computed bit otherwise. The latter gives conditional correctness $1/2+\xi$ for some $\xi$ bounded below by a positive constant. Equal halves are sampled with exact symmetry, for example by splitting with one fair bit when tied. A logarithmic logit gap makes the conditional error inverse polynomial. We state the exact formulas with a deterministic readout ($\xi=1/2$) or give the factor explicitly.

### 2.2 The same two paths, with arbitrary labels and edge order

Consider two disjoint paths of $L$ vertices each, $n=2L$. Orient them so that $s$ is on the left and $t_1,t_2$ are the two right endpoints. Randomize the assignment of the right endpoints fairly, and permute the remaining names uniformly, with no side information about the answer. This is the symmetric two-path experiment of [Theorem 5](https://arxiv.org/pdf/2505.21825v2#page=25), using the vertex indexing in its proof.

For $2q<L-1$ every algorithm making at most $q$ neighborhood queries has success $1/2$. Fix its random bits. A queried vertex touches at most two boundaries between successive columns of the two-row array of vertices. Choose the first untouched boundary after running the algorithm. Exchange the two suffixes strictly to its right. Only the two edges across the boundary change, and no queried vertex is incident to either. The entire transcript is therefore unchanged by induction. The columns occupied by queried vertices do not change, so the choice of boundary is unchanged on applying the map twice. This is a measure-preserving involution of the labeled arrays and switches the correct answer. The same proof permits arbitrary free computation between queries.

Now generate $n-2$ independent fair bits in
$$
                    T=\lceil(n-2)/b\rceil+1
$$
tokens including the final answer. One bit guesses which target is connected to $s$. Give $s$ and the guessed target color zero, the other target color one, and assign the remaining $n-3$ bits as colors of all other vertices, in order of name. Ignore excess bits in the last random token. In one forward pass check equality of colors across **every** edge. When the test passes output the guess. On failure use a fresh fair bit. The test needs only the operations of §2.1. In the deterministic readout convention reserve one additional fallback bit, increasing the token count by at most one, or read an independent fair bit at the last step.

On any promised graph with $c$ components there are exactly $2^{c-2}$ valid assignments, since the two distinguished components have forced colors and all others are free. Every valid assignment gives the right answer. Hence the success probability is
$$
                        \frac12+\xi\,2^{c-n}.                         \tag{1}
$$
In particular it is strictly above chance for every labeling of the two paths. Here $T=\Theta(n/\log n)$ is superconstant, while every fixed multiple of $T$ lies below the query barrier for large $n$. This refutes the proportional simulation even for preserving **average accuracy exactly**. Equation (1) has exponentially small advantage on two paths. That distinction matters for simulations with allowed approximation error.

### 2.3 Constant advantage with hidden layer identities

Here is a stronger separation on another family of the promised connectivity problems, with ordinary uncolored edges. Make $L$ columns of two roots each. Between columns $j$ and $j+1$ put one of the two perfect matchings according to an independent fair bit $u_j$. At each root in column $j$ attach the same identifying tree to both rows. For example, attach $4j+4$ leaves, $1\le j\le L$. The root degree uniquely identifies the column even at the ends. There are two isomorphic components. Use one first-column root as $s$ and the two last-column roots as the targets. Uniformly randomize names and edge order.

Even give a query algorithm the identities of every vertex in the two-row diagram, including the trees, before the matchings are drawn. Each query sees at most two matching bits. With $2q<L-1$, some bit is still fair, conditional on its transcript. This follows either by deferred decisions or by flipping the first unqueried bit. That flip switches the answer. Accuracy stays exactly $1/2$.

A Transformer infers every column by counts, ranks the two roots within it by numeric name and tests whether the matching between consecutive columns crosses **in those local rankings**. Changing the rankings is just renaming the two rows separately at each column. The exclusive-or of the crossing bits, applied to the rank of $s$, gives the rank of the connected target. This is a direct constant-depth computation by §2.1. For a genuinely growing trace one can emit one parity per consecutive block of the $L-1$ matchings, with $\lceil\log_2 L\rceil$ blocks, and compute the final answer from just those parities and the endpoints. With deterministic decoding every step is exact. With sampled decoding, giving each intended bit failure probability at most $n^{-3}$ and taking a union bound gives $1-o(1)$ success. Here $n=\Theta(L^2)$, so even the superconstant trace has length $o(L)$.

The number of vertices can be reduced to $O(L\log^2 L)$. Write $k=\lceil\log_2(L+1)\rceil$. At each root attach $4k+8$ ordinary leaves and $k$ marker vertices. Marker $i$, $1\le i\le k$, has $2i+$ bit $i$ of the column index in attached leaves. Marker degrees are in disjoint pairs and below every root degree. All index bits are recovered by a constant number of adjacent degree tests. The same argument now separates the logarithmic-length computation from $\Omega(n/\log^2 n)$ vertex queries. No names encode advice about the matching bits.

These examples disprove the query abstraction as a universal bound. They preserve the distinction between learning this computation from data and the existence of weights implementing it.

## 3. What can be concluded about parallel allocation

### 3.1 A circuit barrier that includes growing lengths

Here is a replacement necessary condition. Take a family in which the next-token draw at any specified prefix is implemented by a constant-depth threshold circuit of size $A(n)$ using fresh unbiased random bits. Include tokenization, position lookup and rounding in this cost. For polynomial-width, fixed-depth, logarithmic-word networks with local fixed-arity arithmetic and polynomial sums, the ordinary rounded implementation has $A(n)=n^{O(1)}$. Each local operation is a polynomial-size truth table. Polynomially many common-scale bounded integers can be summed by thresholding the total, with replicated bit wires for their polynomially bounded positional weights, and then decoding it. A common fixed-point scale with a logarithmic number of bits has exactly this property. Stable softmax can subtract a maximum before evaluating local exponentials. We state the theorem in terms of the sampler circuit to avoid assuming that arbitrary real-valued sampling hardware has this property.

For vocabulary size $v\ge2$ and $K$ independent chains of at most $T$ generated symbols, suppose majority succeeds on every promised input with probability at least $1/2+\eta$. Count the answer symbol in $T$ and let $M$ be the binary input length. Then there is a deterministic nonuniform threshold circuit for the promise problem, at constant added depth, of size at most
$$
   O\!\left((1+M)\eta^{-2}K v^T
              [A(n)+T\log v+1]^{O(1)}\right).                       \tag{2}
$$
Indeed for every possible prefix, compute the draw for its next symbol simultaneously. For each possible complete trace check the conjunction that all draws on its prefixes choose the specified symbols. Exactly one trace is consistent for each random tape. Its law is the original autoregressive law since a draw at an unreached prefix was unused. The final answer is an OR over consistent accepting traces. One may even share the same coins across all prefixes of a given length in a chain. Take majority and replicate the whole computation independently $\lceil (M+1)/\eta^2\rceil$ times. Hoeffding's inequality and a union bound over at most $2^M$ inputs give a fixed choice of coins correct on every promised input. There is no extra multiplicative depth in $T$. For an approximate per-draw sampler with uniform total variation error $\delta$, coupling along the realized prefixes permits replacing $\eta$ by $\eta-KT\delta$ when positive. This sign matters when using approximations in a lower-bound argument.

In particular, under $\mathsf L\not\subseteq\mathsf{TC}^0$ in the nonuniform sense, polynomially many chains cannot guarantee inverse-polynomial advantage on all sufficiently large inputs when $T\log v=O(\log n)$ and $A(n)$ is polynomial. Here is a deterministic promise reduction. A fixed deterministic logspace decider has polynomially many configurations and takes at most that many steps before halting on each input. Form a polynomial number of time layers of all configurations, keeping halted ones unchanged. Connect each configuration forward to its unique successor at the next layer, using an arbitrary fixed default for invalid configurations. Connect the last layer to two sinks according to its accept bit. Forget orientations. The sink eventually reached is constant along every edge, so the initial configuration is connected to exactly its correct sink. For a fixed configuration the transition depends on at most a constant number of input symbols. Thus the graph and its edge list are available by a constant-depth polynomial-size projection with Boolean gates. This proves the implication directly, with no reliance on the behavior of a promise solver off the promise. The reduction even works with two isomorphic components. Make two copies, join each copy's accept sink to the other's reject sink, and use the initial configuration and both target sinks of the first copy. Each original vertex lies in its own sink's component, and each copy has exactly two components counting a possibly isolated sink. The new cross edges thus leave exactly two components. Exchanging copies is an isomorphism between them, and the original targets remain separated. For fixed alphabet the length range includes $\Theta(\log n)$ even though the depth is fixed. More generally (2) gives an explicit resource tradeoff against any size lower bound at the indicated circuit depth. For polynomial alphabet and a growing $T$, the qualitative complexity assumption alone need not contradict that size bound.

### 3.2 Optimal allocation given the actual decoder and cost

Let $p_T(x)$ be conditional one-chain correctness on graph instance $x$. Assume independent chains of equal length, fair tie-breaking and zero separate aggregation cost. Take positive costs with only finitely many feasible lengths at each budget and at least one feasible length. With infinite feasible sets use a supremum and check attainment separately. Define for $k=2j+1$
$$
 D_k(p)=\sum_{i=j+1}^{2j+1}\binom{2j+1}{i}p^i(1-p)^{2j+1-i}.
$$
For an even vote $D_{2j}=D_{2j-1}$ by randomly deleting one vote. Conditioning on the first $2j+1$ votes gives
$$
 D_{2j+3}(p)-D_{2j+1}(p)
    =\binom{2j+1}{j}\,[p(1-p)]^{j+1}(2p-1).                       \tag{3}
$$
These functions are increasing in $p$ by a common-uniform coupling. To maximize **worst-case** accuracy set $p_T=\inf_x p_T(x)$. For each feasible length take
$$
 k_T=\begin{cases}
 \text{largest odd integer at most }\lfloor B/\operatorname{Cost}(T)\rfloor,
       &p_T\ge1/2,\\
 1,&p_T<1/2 .
 \end{cases}
$$
Return a length maximizing $D_{k_T}(p_T)$ and the corresponding $k_T$. If all lengths are worse than chance and a free guess is allowed, guess. In the distributional version, use $\mathbb E_x D_k(p_T(x))$. For any fixed length a scalar expectation of (3) at each $j$ supplies all increments. Taking the best partial sum handles heterogeneous accuracies, including sub-chance instances. In general powering the **mean** accuracy gives an incorrect answer. With a finite precision decoder the inputs and prefix tree can be enumerated to compute the quantities exactly for dyadic transition probabilities. No efficiency claim for this enumeration is needed. With a finite parameter budget one can also enumerate the decoders before taking the outer optimum.

For a useful closed comparison, let $\eta_T=p_T-1/2\in(0,1/4]$. To reach error at most $\delta<1/4$ the least budget, up to universal factors, is
$$
            \log(1/\delta)\min_T
             \frac{\operatorname{Cost}(T)}{\eta_T^2}.
$$
The upper bound follows from Hoeffding's inequality with odd rounding. For the lower bound test a coin of bias $+\eta_T$ against its reflection. The two errors of majority are equal. By the log-sum inequality their binary relative entropy after the decision is at least $(1-2\delta)\log((1-\delta)/\delta)$. Before the decision the divergence is
$2k\eta_T\log((1+2\eta_T)/(1-2\eta_T))\le16 k\eta_T^2$.
This proves the comparison. For (1) on two paths, ordinary majority therefore takes $\Theta(4^{n-2})$ chains for constant error. If the acceptance flag can be passed out of each chain, taking the first verified certificate and guessing when all fail instead has error $\tfrac12(1-2^{2-n})^k$ with exact readout. In this particular construction the flags and verified answers are the only information needed by that aggregation rule. At the opposite extreme, following a path by one previous-vertex and current-vertex update per step gives an exact linear-length chain. Looking up the neighbor other than the predecessor is a constant-depth operation on the fields of §2.1.

There is no common allocation $(K^*(B),T^*(B))$ determined by depth and precision alone. Even with linear cost, budget $3t$ and superconstant $t$, a decoder that first reaches a constant accuracy strictly between chance and one at length $t$ and then plateaus prefers three votes to any single chain. A decoder that stays at chance until $3t$ and then becomes exact needs the single long chain. Both profiles are realized on §2.3 by using a length test, a fair fallback, the parity circuit and in the first case an independent error coin. These examples concern a fixed decoder offered at different lengths. If the weights can be redesigned, the optimum instead depends on the allowed network resources. For the tagged family a single exact pass suffices. For general graphs (2) gives a necessary size bound and the configuration-reachability argument gives the stated conditional obstruction. Neither the query experiment nor the budget inequality supplies the missing best general-graph circuit sizes.

## 4. Why selecting a reference by its favorite answer fails

Write
$$
 E_M(\pi,q)=\sum_{a\in A}(\pi(a)-Mq(a))_+
            =\max_{S\subseteq A}(\pi(S)-Mq(S)),\qquad
 M^\epsilon_{\pi,q}=\inf\{M\ge1:E_M(\pi,q)\le\epsilon\}.
$$
Use infinity for an empty feasible set. [Theorem 4.3 of Yu et al.](https://arxiv.org/pdf/2512.04558v1#page=6) and [Theorem 4.6 in the conference version](https://proceedings.mlr.press/v306/yu26h.html) select $i^\star$ maximizing the probability of the unique best action. Both lower bounds expressly take the comparator to be the **point mass at that action**. Under this hypothesis a direct proof is available. Every conditional success probability is at most $q_{i^\star}(a^\star)$. When $1\le n<M^\epsilon_{\pi,q_{i^\star}}$ even the union bound gives miss probability greater than $\epsilon$. Taking all other rewards equal to $-1$ proves the claim. Extending the argument to the general comparator in the question would need control of the other actions in the truncated tail. This fails even with full support.

Let $q_1=(1-u,u)$, $q_2=(u,1-u)$, $0<u<1/4$, with equal prior and uniform comparator $\pi$. Then $p_0=\pi$ and $M^\epsilon_{\pi,p_0}=1$. Regardless of which action is best, the selected reference has
$$
                 M^\epsilon_{\pi,q_{i^\star}}=(1/2-\epsilon)/u
$$
for $0<\epsilon<1/4$. One unfiltered draw has zero expected regret for **every** reward in the class. The proposed generalization of the lower bound therefore fails, and even the direction of the asserted comparison between the two thresholds can reverse. For point comparators concentrated on the optimum, the threshold ordering does hold, but the strictness assertion in both versions needs qualification. Distinct references may give the same probability to that action, e.g. $(1/2,1/3,1/6)$ and $(1/2,1/6,1/3)$ when the first action is best.

When extending the proof in Appendix A.2 to general comparators there is also an issue of quantifier order. The distribution of an algorithm's output may depend on the reward function. Choosing a reward by comparing that output law to $\pi$ requires a separate argument that the chosen reward induces the proposed law. The next result avoids that circularity.

## 5. An exact no-margin replacement

A **sampling plan** chooses each legal query using earlier samples, earlier queries and internal random bits, without seeing rewards. It can be adaptive. Write $R_n$ for the nonempty set of actions drawn by time $n$, and $H_Q(S)=\Pr_Q(R_n\cap S\ne\varnothing)$ for a plan $Q$. The legal choices are specified at each history and are independent of rewards. In particular this allows an algorithm to decide which past samples to append using their rewards, as long as those histories would be legal choices regardless of their rewards. Put $b_\Pi(S)=\sup_{\pi\in\Pi}\pi(S)$.

**Exact minimax theorem.** With exact reward observations and a sampled output the minimax regret is
$$
 \mathcal R_n(\Pi)=
     2\inf_Q \max_{S\subseteq A}\big\{b_\Pi(S)-H_Q(S)\big\}.            \tag{4}
$$
The minimax on the left permits fully reward-adaptive sampling, output selection and randomization. Finite query menus give a minimum. With unknown sampling law in a specified class $\mathcal P$, put $\sup_{p\in\mathcal P}$ **inside** the infimum, using $H_{Q,p}$ and the relevant comparator class for that $p$. No model identity is supplied to the plan in that version. For a closed finite experiment, the least $n$ for which the right side is at most the requested regret is exactly the sample complexity. In nonclosed experiments we specify the convention at equality separately.

**Lower bound.** Given any algorithm, run its sampling decisions with every reward reported as $-1$. This defines a single plan $Q$ without knowing $S$. To test a nonempty $S$, pay $-1$ outside it and $1-\zeta$ inside except at one point of $S$ paying 1, where $0<\zeta<1$. Up to the first visit to $S$, the observations under these rewards coincide with the fictitious ones. Coupling the draws and internal randomness shows that the hit probability is exactly $H_Q(S)$. On a miss the output must pay $-1$. Hence regret is at least $(2-\zeta)\pi(S)-2H_Q(S)$. Send $\zeta$ to zero and take the suprema. The full set already gives a zero bound in the limit. This proof does not require a discontinuous tie instance to belong to the reward class.

**Upper bound.** Run $Q$ and return the best draw. For $S_t=\{a:r(a)\ge t\}$, layer integration gives the exact regret
$$
               \int_{-1}^1\big[\pi(S_t)-H_Q(S_t)\big]\,dt .
$$
Every integrand is bounded by the maximum in (4). Taking the infimum proves equality, including the unknown-model version. The plan still adapts to the drawn answers. Its statistics can reveal which model or reference is useful. The equality concerns the worst reward in the stated unstructured class. If the high rewards are promised to identify a useful reference, the lower-bound alternatives may violate that promise.

With no sampled-output constraint a known comparator could simply be sampled internally for zero regret. Even when the optimal action is unknown the miss argument would have to charge the probability of a correct unsampled guess as well. The framework in Appendix A.2 of the source explicitly uses the sampled-output premise.

### 5.1 Computing the optimum and the price of a feedback round

Use the full tree of reward-free sample histories with legal queries as controls, or any sufficient state that records $R_t$ and determines the legal kernels and next state. With unrestricted repetition of previously seen symbols and no other history constraint, the state is just the visited set. With ordered subsequences and a length limit one can keep the original sequence. Assign mass 1 to the initial state. At each state $s$ at time $t$, split its mass $x_{t,s}$ into nonnegative $z_{t,s,h}$ over legal histories $h$. Send $z_{t,s,h}p_h(a)$ to the successor for action $a$. Sum all incoming masses. Minimize $d$ subject to these linear equations and
$$
        \sum_{s:R_n(s)\cap S\ne\varnothing} x_{n,s}
                    \ \ge\ b_\Pi(S)-d\qquad(S\subseteq A).           \tag{5}
$$
The value is half of (4). Normalize the outgoing masses at visited states to implement an optimal plan. Conversely every plan gives feasible flows, including one using private random seeds, by conditioning on the state. For finite uncertain models one can mix over deterministic contingent plans and add one block of constraints per model. Independently optimizing model-specific outgoing fractions would reveal the hidden model and is generally invalid.

This also solves the finite parallel–sequential allocation problem in the sampling experiment. With $k$ calls before any new answer is seen, a control is a vector of $k$ legal histories chosen from the same state and the transition samples the product kernel. A joint randomized choice of vector is allowed. Record all results for the next round. A finite budget, remaining rounds, cache contents or time-dependent prices can be included in the state. For a fixed $K$-by-$T$ layout use the corresponding allowed controls, enforcing any required sharing or isolation of past answers. For example, one batch of empty histories gives
$$
            \mathcal R_n(\Pi)/2=
                \max_S\{b_\Pi(S)-1+(1-p_0(S))^n\}.                  \tag{6}
$$
Independent private chains with a fixed per-chain plan and no inter-chain communication give $H(S)=1-(1-H_{\rm chain}(S))^K$. To optimize with a strict independence or identical-plan constraint one must enforce this product, since a common random choice of all branches may improve coverage.

A dual formula avoids guessing which answer sets are hard. For a distribution $\lambda$ over subsets, use terminal utility
$U_\lambda(R)=\sum_S\lambda_S{\bf1}\{S\cap R\ne\varnothing\}$.
Let $V_n(U)$ be maximum expected terminal utility under the controls above, computed by ordinary backward induction. Finite minimax gives
$$
 \mathcal R_n(\Pi)/2=
    \max_{\lambda}\left[\sum_S\lambda_S b_\Pi(S)-V_n(U_\lambda)\right].
$$
For a specified comparator $\pi$, there is a further exact reduction:
$$
 \mathcal R_n(\{\pi\})/2=
       \max_{u\in[0,1]^A}\left[\pi u-V_n\left(R\mapsto
                   \max_{a\in R}u(a)\right)\right].                \tag{7}
$$
Indeed put $u(a)=\Pr_\lambda(a\in S)$. The first term is $\pi u$, and $U_\lambda(R)\ge\max_{a\in R}u(a)$. A common uniform threshold on $u$ attains equality simultaneously for all $R$. Thus nested sets suffice in the dual even though the allocation is adaptive.

### 5.2 A selector that never reads the scores

For a fixed known sampling law and specified comparator, (4) remains exact even if an adversary can replace **every** reward observation. For the upper bound, fix $Q$ and couple its random set to one draw from $\pi$. The smallest probability that the draw falls outside the set is
$$
                          \max_S\{\pi(S)-H_Q(S)\}.
$$
To verify this, use a flow network from a source to action nodes with capacities $\pi(a)$, membership edges from actions to sets of capacity 2, and edges from sets to the sink of capacity $\Pr_Q(R_n=R)$. The cheapest cut with source-side action set $S$ pays $1-\pi(S)+H_Q(S)$. By max-flow min-cut the maximal mass matched within sets is one minus the displayed deficit. Couple the remaining mass arbitrarily. Given the observed set, sample from the conditional law of the coupled draw. On failure replace it by any set member. This is a legal score-free selector whose law is within the deficit in total variation of $\pi$. Every bounded reward then gives the desired regret. The previous lower bound still applies when truthful scores are allowed among the attacks.

The fixed-set transport step is classical. Related linear programs and subset cuts occur for multi-draft speculative sampling, including [Hu et al.](https://arxiv.org/abs/2502.18779) and [Thomas and Pal](https://arxiv.org/abs/2511.15898). In (4) the distribution of the set itself is chosen by an adaptive policy, and the lower bound starts from a fully reward-dependent algorithm. A score-free selector for each given comparator need not give a **single** successful selector when the comparator is unknown. Section 8 quantifies the difference.

## 6. Which probabilities can be purchased?

### 6.1 Arbitrary positive-likelihood prompts

For a known model under unrestricted history design, the closure of the single-call randomized kernels is exactly
$$
                    \mathcal C=\operatorname{conv}\{q_i:w_i>0\}.
$$
One inclusion is Bayes' formula. Merge identical references. For the other inclusion, for each $i$ use deterministic histories supported on $q_i$ with relative symbol counts tending to $q_i$ and with every symbol in its support eventually present. A rival that vanishes on this support drops out. For every other rival the log likelihood ratio per symbol converges to the strictly positive relative entropy of $q_i$ against the rival. Hence $p_h\to q_i$. Randomizing the histories realizes arbitrary convex combinations in the limit. For fixed finite horizon one can approximate the corresponding controlled process in total variation to arbitrary accuracy by coupling at each of the $n$ steps. Thus (5) can use a finite menu of the reference kernels directly, with an **infimum** convention if a vertex is only approachable. A strictly feasible error bound transfers to finite prompts. At exact equality one must check whether there is an attaining policy in the original menu.

For a specified comparator and $0<\epsilon<1$ define
$$
         M_{\mathcal C}^\epsilon=\inf_{q\in\mathcal C}M^\epsilon_{\pi,q}.
$$
For any policy with uniform regret at most $2\epsilon$,
$$
                          n\ge M_{\mathcal C}^\epsilon .            \tag{8}
$$
Use its null-reward plan in (4). The expected average sampling law $\bar q$ belongs to $\mathcal C$. By a union bound on visits, $H_Q(S)\le n\bar q(S)$ simultaneously for all $S$. This proves (8) even with sample-built histories. In finite dimensions the minimum scale, when finite, is attained by compactness. It can also be obtained by minimizing $\sum_i\alpha_i\ge1$ over $\alpha_i\ge0$ with $\sum_a(\pi(a)-\sum_i\alpha_i q_i(a))_+\le\epsilon$.

For the converse, if $E_M(\pi,q)\le\epsilon$, take repeated independent draws from $q$. For $x=q(S)$, the deficit in (6) is bounded by
$$
                  \min(1,Mx+\epsilon)-1+(1-x)^n .
$$
This is convex up to $x=(1-\epsilon)/M$ and decreasing beyond. Its maximum is at most $\max(\epsilon,\exp(-n(1-\epsilon)/M))$. This proves sufficiency in the closure with
$$
              n=\left\lceil\frac{M_{\mathcal C}^\epsilon}{1-\epsilon}
                                     \log(1/\epsilon)\right\rceil.  \tag{9}
$$
The same calculation holds for a pointwise comparison, using the actual level sets of any fixed reward. It also works if each conditional distribution dominates $q$ times a factor $\alpha\in(0,1]$, by replacing $x$ in the miss term by $\alpha x$. Independence is unnecessary for that inequality, since the probability of missing again given any earlier misses is at most $1-\alpha x$. These estimates respect the reward range of length two.

The logarithmic factor can be necessary. For a single reference with optimum mass $p\in(0,1)$ and comparator concentrated on that action, the exact minimax error is $2(1-p)^n$ by (6). When optimizing over all positive-likelihood histories and a known point comparator at $a$, replace $p$ by $\max_i q_i(a)$ for the infimum. Each conditional chance is at most that maximum and the kernel can be approximated at every step. A prompt-length cap can change this formula substantially.

**A finite deterministic construction.** Fix target $j$, with $w_j>0$, and merge equal laws. Put $v_i=w_i$ times the likelihood of the current prompt under reference $i$. Define
$$
D=\sum_{i\ne j}\sqrt{v_i/v_j},\qquad
\rho=\max_{i\ne j}\sum_x\sqrt{q_j(x)q_i(x)} .
$$
Use $\rho=0$ if there is no rival. Each affinity is less than 1 by expanding the sum of squared differences of the square roots. Under a hypothetical next letter sampled from the target, the expected updated $D$ is at most $\rho D$, including zero-probability cells. So there exists a letter of positive target mass with updated value at most $\rho D$. Choose a minimizer among the eligible letters at every step. The total posterior odds against the target after $n$ letters are at most $\rho^{2n}D_0^2$, since the sum of squares is bounded by the square of the sum for nonnegative terms. In particular the total variation distance between the resulting predictive law and $q_j$ is bounded by $\rho^{2n}D_0^2/(1+\rho^{2n}D_0^2)$. This gives an explicit length bound. It presupposes knowledge of the mixture and freedom to write a positive-likelihood history.

Minimization of this potential need not minimize posterior odds for a fixed length. For unnormalized prior $(1,3,27)$, let the three laws, multiplied by 3, be $(0,1,2),(1,0,2),(1,1,1)$ with the first as target. Use zero-based letters. The initial choice compares $\sqrt{27}$ to $\sqrt3+\sqrt{27/2}$ and strictly prefers letter 1. Thereafter it strictly prefers 2. The resulting odds are $27/2$, while the string $(2,2)$ attains $39/4$. The other two eligible strings $(1,1)$ and $(2,1)$ give $27$ and $27/2$ respectively.

### 6.2 Using only previously drawn symbols

For any integer $k\ge2$ consider two references with probabilities $1/k$ and $1-1/k$ in the prior. One always emits the best answer, one always emits a different answer. Use a point comparator at the best answer. Until success, any nonempty sample-built history has zero posterior probability of the useful reference. Restarting at the unconditioned prompt is optimal. The exact worst error is $2(1-1/k)^n$, even though $M^\epsilon_{\pi,q_{i^\star}}=1$. In particular the full parallel cost can be necessary for arbitrarily small error. The same obstruction survives full support. If the two chances of the best answer are $1-u$ and $u$ with $0<u<1/2$, repeating the other answer can only decrease the chance of the best one. The exact worst error becomes $2(1-p_0(a^\star))^n$. For $u=k^{-2}$ this is still order $k\log(1/\epsilon)$ in sample complexity. In both examples the learner could already know the reference probabilities and identity of the target action.

## 7. The square root can be removed when discovery is possible

In the pinned [Theorem 5.5, Eq. (5.1)](https://arxiv.org/pdf/2512.04558v1#page=8) and the [conference paper, Theorem B.3 on p. 19](https://raw.githubusercontent.com/mlresearch/v306/main/assets/yu26h/yu26h.pdf#page=19), the radical covers the entire product $\bar n(M_{\rm LLM}-M_{i^\star})$. The catalogue displays $\bar n$ outside the radical. We use the stronger paper bound for comparisons below. Both Algorithm 2 analyses use a threshold set $H$ whose answers favor a specific reference $q_j$ by log likelihood margin $\Delta>0$ against all other references. Write $p=p_0(H)>0$. Let
$$
   m=\max\!\left(0,\left\lceil
         \frac{\log((1-w_j)/w_j)}{\Delta}\right\rceil\right)
$$
with $m=0$ at $w_j=1$. Sample at the empty history until $m$ threshold successes have occurred. Append only the successes. After burn-in use this filtered history and keep appending threshold successes. Each stored answer must have positive likelihood under $q_j$, as follows from the margin for reachable answers.

**Additive bound.** For $0<\epsilon<1$ and any comparator with $M=M^\epsilon_{\pi,q_j}<\infty$, a sufficient total number of calls for regret at most $4\epsilon$ is
$$
 \underbrace{\left\lceil\frac{2m+8\log(1/\epsilon)}{p}\right\rceil}_{n_0}
 \quad+\quad
 \underbrace{\left\lceil\frac{2M\log(1/\epsilon)}{1-\epsilon}
                                                \right\rceil}_{n_1}. \tag{10}
$$
Skip the first term when $m=0$. There is no support condition on the comparator. This argument only uses the threshold to steer the sampler. It makes no assumption on the comparator's mass at the unique optimum. The burn-in test needs the cutoff and $m$, while $p$ and $M$ occur in the performance guarantee.

To prove (10), couple the initial phase to $n_0$ independent empty-history draws up to the stopping time. The count has mean at least $2m+8\log(1/\epsilon)$, so a multiplicative Chernoff bound gives probability at most $\epsilon$ of fewer than $m$ hits. After $m$ hits, the ratio of all other posterior mass to the mass of $j$ is bounded by
$$
                          \frac{1-w_j}{w_j}e^{-m\Delta}\le1 .
$$
It never increases thereafter. Conditional on any successful burn-in there are at least $n_1$ remaining draws whose kernels dominate $q_j/2$. Apply the final observation following (9) to the first $n_1$ such calls and bound the loss on burn-in failure by two. Keeping the best reward over the entire run can only improve the result.

**A smaller constant in the discovery cost.** Let $X$ count successes on $n$ independent empty-history calls. Markov's inequality applied to $2^{-X}$ gives
$$
\Pr(X<m)\le 2^m (1-p/2)^n\le\exp(m-np/2).
$$
Thus $np\ge 2m+2\log(1/\epsilon)$ suffices. The coefficient 8 in the sufficient bound of (10) can be reduced to 2 by this argument. The calls in the second phase and the error allowance are unchanged. As above, $m=0$ needs no discovery phase.

Even the uniform margin can be replaced here by a **pointwise steering condition**. Suppose for the actual process, with probability at least $1-\delta$, a stopping time is reached by call $n_0$ after which for the next $n_1$ draws every continuation has $p_h(S_t)\ge\alpha q(S_t)$ on the level sets of this reward. The required condition at the stopping time must be observable from the past, or certified for each stopped history in a good collection. Then regret is at most
$$
        2\delta+2\max\{\epsilon,\exp(-\alpha n_1(1-\epsilon)/M)\}
$$
whenever $E_M(\pi,q)\le\epsilon$. Freeze the good prefix instead of continuing to append if that preserves the useful kernel. An unconditional high-probability statement about a random **future** kernel sequence cannot simply be inserted into a conditional miss product.

### 7.1 Both additive costs can be necessary

Let the three actions be goal, marker and common, with rewards $1,1/2,-1$ respectively. The comparator always picks the goal and the threshold is $1/2$. For integers $k,s\ge4$ let the good reference have prior $1/k$. Its probabilities for the first two actions are $1/s,1/2$. Divide both by $k$ for the other reference. Give the remaining probability to common. This is a full-support model. Every accepted answer gives log ratio $\log k$, so one suffices to reach posterior weight at least one half. Here $p=(1/2+1/s)(2/k-1/k^2)=\Theta(1/k)$, $M^\epsilon_{\pi,q_j}=\max(1,(1-\epsilon)s)$, and $M^\epsilon_{\pi,p_0}=\Theta(ks)$ for $\epsilon\le1/4$.

Until an accepted answer, every nonempty history made of observed answers decreases the posterior chance of the good reference. Hence a policy restricted to sample-built histories sees only common answers with probability at least $(1-p)^n$. Independently, no prompt can put more than $1/s$ on the goal. The probability of failing to see it is at least $(1-1/s)^n$. Each such failure costs at least $1/2$. Thus regret is at least
$$
                \max\{2(1-p)^n,\tfrac12(1-1/s)^n\}.
$$
Since $p\le1/2$, this and (10) give exact order $(k+s)\log(1/\epsilon)$ for target regret $\epsilon\le1/8$ (use $\epsilon/4$ in the upper bound). When $k=s$, the parallel cost grows quadratically in $k$ at fixed error, the square-root term with burn-in of order $k$ grows as $k^{3/2}$, and the true cost is linear in $k$. The lower bounds hold even with known parameters. The sample-built requirement for the first term is essential.

## 8. Imperfect scores and manipulation

We now specialize to comparison with the unknown optimum. The objective here is expected **true reward**. The tool reports a fixed score $\widehat r(a)$ on a sampled answer, with $|\widehat r(a)-r(a)|\le\delta$ for every action and $0\le\delta\le1$. Scores may be systematically wrong. No stochastic independence or calibration is assumed. The sampling kernels and legal history choices are as in §5. The policy can adapt its prompts and its final choice to the scores.

### 8.1 Exact reduction to binary feedback

Consider the following finite experiment. An adversary chooses a nonempty set $S\subseteq A$ and $a\in S$. After a draw $x$ the policy sees just $x$ and whether $x\in S$. It must return a sampled member of $S$ if it saw one. Write $P(S)$ for its hit probability and $P_x(S)$ for the probability it returns $x$, with the membership set fixed at $S$. Then the exact minimax regret with imperfect scores is
$$
 \inf_Q \max_{\varnothing\ne S\subseteq A,\ a\in S}
   \big[2(1-\delta)(1-P(S))+2\delta(1-P_a(S))\big].              \tag{11}
$$
Here $Q$ includes the adaptive membership-based choices and the final rule. The objective can be optimized by a finite linear program over deterministic contingent plans, with one row per $(S,a)$. This involves no continuous adversarial choice of reward values. The same expression permits minimax uncertainty about the kernels as in (4).

For the upper bound set $S=\{x:\widehat r(x)\ge1-\delta\}$ and use the binary policy. The optimum belongs to $S$, and other members have true reward at least $1-2\delta$. Missing $S$ costs at most 2 and returning a decoy in $S$ costs at most $2\delta$. These events have probabilities $1-P(S)$ and $P(S)-P_a(S)$. This gives (11).

For the lower bound take true rewards $1$ at $a$, $1-2\delta$ on $S\setminus\{a\}$, and $-1$ elsewhere. Report $1-\delta$ on $S$ and $-1$ outside. The observations carry exactly the membership information and give no indication of $a$ within $S$. Returning a seen member of $S$ in preference to an outsider can never increase the loss on these instances. For $\delta>0$ the optimum is unique and the loss is exactly the expression in (11). At $\delta=0$ use the limiting argument from (4) with all point comparators. The best possible exact-score loss is twice the smallest worst single-action miss probability. In the binary game, queries up to a first hit can be run on an all-negative transcript so the worst set also reduces to a singleton. This proves the endpoint too.

At $\delta=1$ the answer is exactly $2(1-\sup_Q\min_a P_Q(\widehat a=a))$ where $Q$ can ignore all scores and returns a sampled answer. Indeed the set $A$ hides every optimum on the same transcript. Conversely a policy can ignore scores and, under arbitrary true reward, loss is at most twice the probability of failing to return the optimum. This value holds even with **completely arbitrary** scores, including adaptive deception, since reporting zero is enough for the lower bound. In particular the risk is at least $2(1-1/|A|)$. If the union of supports is smaller than $A$ it is two. For any $\delta>0$ the set $A$ gives the lower bound $2\delta(1-1/|A|)$.

### 8.2 Closed form for uniform draws

For $n$ independent draws from the uniform law on $d$ actions, the answer simplifies to
$$
 \max_{1\le k\le d}
 \left[
   2(1-\delta)(1-k/d)^n+
   2\delta\left(1-\frac{1-(1-k/d)^n}{k}\right)
 \right].                                                       \tag{12}
$$
Indeed for fixed $|S|=k$, the hit probability is forced and some member of $S$ has return probability at most $P(S)/k$. Returning the first passing draw achieves equality for every member, by symmetry. This gives the optimal floor $2\delta(1-1/d)$ as $n$ grows, and for finite $n$ gives an exact tradeoff between discovery and false positives. Under unrestricted prompts for point-mass references at all actions, one can instead request a uniform sequence **without** replacement up to $n\wedge d$ distinct answers. Replace $(1-k/d)^n$ by
$\binom{d-k}{n\wedge d}/\binom d{n\wedge d}$.
To prove optimality choose a uniform size-$k$ set and a uniform optimum within it. On the all-negative transcript at most $n\wedge d$ distinct answers can be tried, so the average miss probability is at least this hypergeometric ratio. The hidden optimum is uniform within $S$ even conditional on the binary transcript and the algorithm's private randomness, giving average success at most the hit probability divided by $k$. Again the first passing draw attains the bound.

A very small **average** score error under an initial distribution gives no comparable uniform control on a filtered path. For instance give the goal prior probability $1-p$ and a bad action probability $p$ under the empty prompt, with one point-mass reference for each. True rewards are $1,-1$, and scores $1-\varepsilon,1$. The initial mean squared score error is $(1-p)\varepsilon^2+4p$. Append only actions scoring 1 and select the highest-scoring action. The expected true regret after $n$ calls is exactly $2[1-(1-p)^n]$. Once the bad action appears it becomes the sole output of the updated kernel. This tends to the maximum possible regret for each $p>0$, although the initial score error can be arbitrarily small. The initial queries are independent until the first accepted draw, so this example also shows how a fixed wrong ranking alone can spoil parallel best-of-$n$.

## 9. How the reward filter itself fails or recovers

The minimax program optimizes the policy. There is also a sharp answer for [Algorithm 3](https://arxiv.org/pdf/2512.04558v1#page=7) with one accepted decoy and an arbitrary finite number of references. Use exact scores for now. Let $g$ be the goal, $a$ the decoy, and suppose exactly $\{g,a\}$ pass the threshold. All other answers are discarded from the context. Work until the first $g$. Put
$$
 m_i=q_i(a),\quad e_i=q_i(g),\quad Q=\max_i m_i>0,\quad
 Z_j=\sum_i w_i m_i^j,\qquad Z_0=1.
$$
Interpret the zeroth power as 1 even at zero. After $j$ stored decoys the probabilities of advancing, succeeding and holding are respectively
$$
 u_j=Z_{j+1}/Z_j,\qquad h_j=\sum_i w_i m_i^j e_i/Z_j,\qquad
 r_j=1-u_j-h_j .
$$
No other feature of past failures affects the next law. By Cauchy–Schwarz, $u_j$ is nondecreasing and at least $u_0>0$. Let
$$
 W=\sum_{i:m_i=Q}w_i,\qquad
 h=\sum_{i:m_i=Q}w_i e_i/W,\qquad r=1-Q-h,\qquad s=1-h.
$$
Then $u_j\to Q$, $h_j\to h$, $r_j\to r$ exponentially fast, with exact constancy after the first step if the only smaller likelihood is zero.

### 9.1 Permanent failure and the full asymptotic tail

Let $P_n$ be the probability that $n$ draws miss $g$. Each visited stage eventually leaves its holding loop almost surely, and conditional on leaving, the chance of advancing instead of succeeding is $u_j/(u_j+h_j)$. Therefore
$$
 \lim_{n\to\infty}P_n=\prod_{j=0}^\infty\frac{u_j}{u_j+h_j}>0
 \quad\Longleftrightarrow\quad
               e_i=0\text{ for every }i\text{ with }m_i=Q .          \tag{13}
$$
Indeed a positive $h$ keeps the factors bounded away from 1 eventually. At $h=0$ the ratios $h_j/u_j$ are summable. For $Q=0$, excluded above, no decoy ever enters and $P_n=(1-p_0(g))^n$.

There is an exact rate, including a polynomial prefactor. Set
$$
 R=\max\{s,\sup_{j\ge0}r_j\},\qquad
 D={\bf1}\{s=R\}+\#\{j\ge0:r_j=R\}.
$$
Since $r=s-Q<s$, the count is finite and $D\ge1$. Then
$$
              P_n\sim C\,\binom{n+D-1}{D-1}R^n,\quad C>0 .          \tag{14}
$$
Thus a high early rejection probability can govern the whole tail even when the limiting posterior is excellent. Ties at the slowest rate have a measurable effect.

Here is a proof including a prescription for $C$. Let $F_j(z)$ generate the miss probabilities starting from stage $j$, including coefficient 1 at time zero. The recursion and its path expansion are
$$
 F_j(z)=\frac{1+u_j z F_{j+1}(z)}{1-r_jz},\qquad
 F_J(z)=\sum_{k\ge0}\frac{Z_{J+k}}{Z_J}
            \frac{z^k}{\prod_{i=J}^{J+k}(1-r_i z)} .                \tag{15}
$$
The second equality groups the paths by the number $k$ of additional stored decoys, with any nonnegative number of rejections at each of $k+1$ stages. The advancing probabilities telescope. The identities first hold for $|z|<1$ or as formal series.

Choose $J$ large enough that $\sup_{i\ge J} r_i<s$. For a disk of radius slightly larger than $1/s$, the product
$$
                 B_J(z)=\prod_{i=J}^\infty\frac{1-rz}{1-r_i z}
$$
converges uniformly, with exponentially small truncation error. Indeed the denominators are uniformly bounded away from zero there and the factors differ from one by $O(\theta^i)$ for some $\theta<1$. Also $Z_{J+k}/Q^{J+k}=W+O(\theta^k)$, enlarging $\theta$ within $(0,1)$ as needed. In the path expansion factor out $(Qz/(1-rz))^k/(1-rz)$. The remaining coefficient function is
$$
                   \frac{WQ^J}{Z_J} B_J(z)+O(\theta^k)
$$
uniformly on that disk. On $|z|\le1/s$ one has $|Qz/(1-rz)|\le1$. Shrink the enlarged disk slightly while retaining radius greater than $1/s$, so the residual series converges there by a geometric bound. Summing the leading geometric series gives
$$
                F_J(z)=\frac{WQ^J B_J(z)}{Z_J(1-sz)}
                           +\text{an analytic remainder}.
$$
The leading numerator at $1/s$ is positive. In particular there is exactly one pole on the first circle of convergence and it is simple.

Now apply the first recursion in (15) backwards. If $r_j$ exceeds the current tail rate, the new first pole is simple at $1/r_j$, with leading numerator $1+u_jF_{j+1}(1/r_j)/r_j>0$. A tie adds one to the pole order, multiplying the previous leading coefficient by $u_j/R$ at the current rate $R$. A smaller $r_j$ keeps the order and multiplies that coefficient by $u_j/(R-r_j)$. This yields exactly the $R,D$ above and defines $C$ as the final leading coefficient in powers of $(1-Rz)^{-1}$. After subtracting the principal part the series is analytic on a larger disk. Its coefficients are exponentially smaller by Cauchy's bound. The series coefficients of the principal part give (14). For $h=0$ this argument also recovers the positive limiting mass.

For instance with equally likely $(m_i,e_i)=(1/4,1/2),(1/8,1/8)$ the initial rejection probability equals $s=1/2$, then strictly decreases. Thus $D=2$ and the tail is asymptotic to $C(n+1)2^{-n}$. Increasing the first goal probability to $5/8$ instead makes $r_0=7/16>s=3/8$ the unique dominant rate.

As another example let two equally likely references have $(m_i,e_i)=(1/2,1/4),(3/4,0)$. The unconditional probability of the goal is $1/8$. Independent restarts hit it almost surely, but filtering with the decoy fails with positive limiting probability despite access to **exact** rewards. For strictly positive $e_i$, (14) gives eventual recovery. It need not be rapid. An arbitrarily small goal likelihood in the most decoy-prone component makes $R$ arbitrarily close to 1.

**A real recurrence proof.** The following second proof of (14) only uses real sequences. It applies to abstract ladders with advance and hold probabilities $u_j>0,r_j\ge0$ satisfying $r_j+u_j\le1$.

Let $F_j(0)=1$ and $F_j(n+1)=r_j F_j(n)+u_j F_{j+1}(n)$. Assume $u_j\ge b>0$ and $|r_j+u_j-s|\le s A\theta^j$ for $0<s\le 1$, $A\ge0$ and $0\le\theta<1$. In the one-decoy model divide each decoy likelihood by the maximal value $Q>0$. Pick a maximizing atom of weight $w>0$ and let $\theta$ be the largest normalized nonmaximal likelihood, or 0 when there is none. The normalized denominator is in $[w,1]$. The contribution of nonmaximal terms to it, and to the goal numerator, is between 0 and $\theta^j$. The limiting goal probability is in $[0,1-Q]$. Subtracting this limiting fraction times the denominator bounds the goal probability error by $\theta^j/w$. The assumptions therefore hold with $b=wQ$, $A=1/(sw)$ and $s$ as in (14).

**The later stages.**

Put $\delta=\max(0,1-(1-\theta)b/(2s))<1$. For all sufficiently large $J$ and all $j\ge J$ one has $r_j+\theta u_j\le s\delta$ and $A\theta^J<1-\delta$. Indeed the deficit from $s$ is at least $(1-\theta)b-sA\theta^j$. Let $X_j(n)=F_j(n)/s^n$. The forward difference in $n$ is bounded by
$$
 |X_j(n+1)-X_j(n)|\le A\theta^j\delta^n .
$$
The case $n=0$ is an assumption. For the induction step apply the recursion at the two successive times and use $r_j+\theta u_j\le s\delta$. Thus $X_J(n)$ has a limit within $A\theta^J/(1-\delta)<1$ of 1. It is positive, and the remaining error at time $n$ is bounded by $A\theta^J\delta^n/(1-\delta)$. In particular every $r_j$ for $j\ge J$ is strictly below $s$.

**Passing back one level.**

Write $H_d(n)=R^n\binom{n+d}{d}$. Suppose $F_{j+1}(n)/H_d(n)\to C>0$ and $R>0$. Put $r=r_j$ and $u=u_j$.

If $r<R$, use $H=H_d$. Then $(H(n+1)-rH(n))/H_d(n)\to R-r$. If $r=R$, use $H=H_{d+1}$ and the normalized difference equals $R(1+d/(n+1))\to R$ by Pascal's identity. In both cases
$$
 \frac{F_j(n+1)-rF_j(n)}{H(n+1)-rH(n)}\longrightarrow c,
$$
where $c=uC/(R-r)$ or $c=uC/R$, respectively. The denominator is eventually positive. For each $\epsilon>0$ and sufficiently large $N$, multiply the error bound by the denominator and iterate. For $D(n)=F_j(n)-cH(n)$,
$$
 |D(n+N)|\le\epsilon H(n+N)+r^n|D(N)|.
$$
The ratio $r^n/H(n+N)$ vanishes by geometric decay in the first case and the factor $\binom{n+N+d+1}{d+1}\ge n+1$ in the second. This proves $F_j/H\to c$.

If $r>R$, divide the recurrence by $r^{n+1}$ and sum. The limit of $F_j(n)/r^n$ is $1+(u/r)\sum_{n\ge0}F_{j+1}(n)/r^n>0$, finite by the ratio test since $F_{j+1}(n+1)/F_{j+1}(n)\to R$. The new rate is $r$ with exponent zero.

Start at $J$ with rate $s$ and exponent zero. The three transitions prove that the final rate is the maximum of $s$ and all $r_j$, and the exponent is its multiplicity less one. This includes the nonzero limiting failure probability at $s=1$. For $s<1$ all rates are strictly below one and the tail is summable. This argument proves the full leading equivalent without making a claim about the analytic continuation itself.

### 9.2 An exact interior optimum for independent restarts

Suppose a controller can run independent filtered chains and keep the best answer. Equal chains of length $t$ have joint miss probability $P_t^K$. With unit sample cost and budget $B$ the best equal layout minimizes $P_t^{\lfloor B/t\rfloor}$ over $1\le t\le B$. Allowing unequal chains, the minimum satisfies $J_0=1$ and
$$
                    J_B=\min_{1\le t\le B} P_t J_{B-t}.
$$
For an error exponent per sample the relevant quantity is $-\log P_t/t$. The best exponent is its supremum, by taking weighted averages for the converse and repeating a fixed length for the direct bound. In particular whenever (13) gives permanent failure but $p_0(g)>0$, there is a **finite** maximizing length.

Here is a family with a nontrivial interior optimum. Use three references with prior probabilities $1-\sigma,\alpha\sigma,(1-\alpha)\sigma$, for $0<\alpha,\sigma<1$. The first always emits a common answer. The second draws the goal and decoy equally. The last always emits the decoy. Use rewards $1,0,-1$ for goal, decoy and common, and append goal or decoy. Write $a_0=1-\sigma$. Until the first accepted answer the calls are independent. After the first decoy, all answers are appended and the first reference is excluded. Summing over the number of initial rejections, for $\sigma\ne1/2$ we get
$$
 \begin{aligned}
 P_t &=a_0^t+\sum_{i=1}^t a_0^{i-1}
     \big[(1-\alpha)\sigma+\alpha\sigma\,2^{-(t-i+1)}\big]\\
     &=1-\alpha+\alpha a_0^t+
       \frac{\alpha\sigma}{1-2\sigma}(a_0^t-2^{-t}).
 \end{aligned}                                                    \tag{16}
$$
The first expression covers the missing parameter as well. In any full-budget layout with these chains expected regret is the joint miss probability plus $a_0^B$, since this last term is the probability of seeing only common answers. Thus the optimization for unrestricted chain lengths is identical for true regret.

At $\sigma=3/5,\alpha=5/6$, $P_t=1/6+(5/2)2^{-t}-(5/3)(2/5)^t$. The unique minimum of $P_t^{1/t}$ occurs at $t=3$. Indeed the first five values of $P_t$ are $3/4,21/40,149/400,1121/4000,9109/40000$. Cubing each of the other four gives strictly more than $(149/400)^t$. For $t\ge6$, $P_t\ge1/6>(149/400)^2$. Thus for any multiple of three the optimal layout uses **only triples**, even among unequal independent restarts.

There is also a sharp scaling regime in which the optimal individual length diverges. Fix $0<\alpha<1$ and let $\sigma\downarrow0$. An optimal exponent length satisfies
$$
 t_\star\sqrt{\sigma}\ \longrightarrow\sqrt{2/(1-\alpha)},\qquad
 \max_t\frac{-\log P_t}{t}
   =\alpha\sigma-\alpha\sqrt{2(1-\alpha)}\,\sigma^{3/2}
      +o(\sigma^{3/2}).                                           \tag{17}
$$
To prove this let $s=-\log(1-\sigma)$. The first two terms in the second line of (16) give an upper bound on the exponent by
$-\log(1-\alpha+\alpha e^{-st})/t\le\alpha s$.
The inequality is strict at every positive $st$, and the quotient divided by $s$ stays uniformly below $\alpha$ when $st$ is bounded below away from zero, by continuity and the limit zero at infinity. For bounded integer $t$ the last term of (16) further reduces the leading coefficient of $\sigma$ to $\alpha[1-(1-2^{-t})/t]$. Lengths of order $\sigma^{-1/2}$ reach leading coefficient $\alpha$ by direct expansion. Hence every optimizing sequence satisfies $t\to\infty$ and $st\to0$.

Along **any** such sequence Taylor expansion gives
$$
 \alpha s+\frac{\log P_t}{t}
 = \frac{\alpha(1-\alpha)}2\,s^2t\,(1+o(1))
       +\frac{\alpha\sigma}{t}(1+o(1)).
$$
For the first term expand $\log(1-\alpha+\alpha e^{-x})$ at zero with remainder $O(x^3)$. For the second take the logarithm of one plus the last term of (16) divided by the preceding sum, using $2^{-t}\to0$. Both terms are positive for small $\sigma$. Comparing to a rounded length $\sigma^{-1/2}$ bounds $t\sqrt{\sigma}$ above and away from zero. Its possible limit points minimize $(1-\alpha)x/2+1/x$ on positive $x$. The unique minimizer and $s=\sigma+O(\sigma^2)$ give (17).

For $B\sigma\to\infty$, the best equal-length layout for miss probability satisfies the same limit for $T^*$ and
$K^*\sim B\sqrt{\sigma}\sqrt{(1-\alpha)/2}$. Indeed at the rounded candidate the per-budget rounding loss is at most $O(\sqrt{\sigma}/B)=o(\sigma^{3/2})$. No choice benefits from rounding down its number of chains. The same localization and limit-point proof therefore applies.

### 9.3 Optimal use of feedback rounds on the same mixture

Independent restarts differ from pooling the answers across chains. Take the same family and let $0<\sigma<1/(2-\alpha)$. Allow **all** sample-built histories that include the empty history and any single earlier answer. Histories must have positive likelihood. Suppose at most $J$ batches of simultaneous calls are allowed, with full adaptation between batches.

Before any accepted answer the best choice is the empty history. Submitting only common answers gets another common answer with certainty. Once a decoy is available and the goal is unseen, the optimal prompt is a **single** decoy, reused for each remaining call. Indeed $j\ge1$ decoys give goal probability
$\alpha 2^{-j}/[2(1-\alpha+\alpha2^{-j})]$, strictly decreasing in $j$. The first probability $\alpha/[2(2-\alpha)]$ exceeds the raw one $\alpha\sigma/2$. No valid history mixes common and decoy. Drawing the goal ends the problem, and having seen a decoy cannot hurt since old answers may be ignored. These comparisons also prove optimality by backward induction within a fixed number of remaining rounds. The policy uses no unobserved answers or knowledge of future draws.

Put
$$
   a_0=1-\sigma,\qquad c=1-\alpha\sigma/2,\qquad
   z=1-\alpha/[2(2-\alpha)] .
$$
A deterministic allocation is specified by batch sizes $b_1,\ldots,b_J$ along the all-common branch, with zero sizes permitted and total $B$. Set $t_i=b_1+\cdots+b_i$ and $t_0=0$. Upon seeing a decoy use all remaining calls with the best history. The exact miss probability is
$$
 P(b_1,\ldots,b_J)
     =a_0^B+\sum_{i=1}^J
        a_0^{t_{i-1}}(c^{b_i}-a_0^{b_i})z^{B-t_i}.                  \tag{18}
$$
The summands distinguish the first batch that contains a decoy and no goal after only common answers. Minimizing (18), then adding $a_0^B$, gives optimal regret. Private randomization merely mixes allocations before the first informative batch. One can compute the minimizing integer schedule by the recursion
$$
 V_1(B)=c^B,\qquad
 V_j(B)=\min_{0\le b\le B}
       \{(c^b-a_0^b)z^{B-b}+a_0^b V_{j-1}(B-b)\}.
$$

For fixed $J$ and $B\to\infty$ the solution has a simple form. Define $A=-\log a_0$, $C=-\log c$, $Z=-\log z$, $u=A-C>0$, $v=Z-C>0$ and $S_J=\sum_{i=0}^{J-1}(u/v)^i$. Then
$$
 \frac{b_i^\star}{B}\longrightarrow\frac{(u/v)^{i-1}}{S_J},
 \qquad
 \min P=\Theta(e^{-B E_J}),\qquad E_J=Z-v/S_J.                     \tag{19}
$$
Indeed for positive batch size the probability factor $c^{b_i}-a_0^{b_i}$ lies between $(1-a_0/c)c^{b_i}$ and $c^{b_i}$. With $x_i=t_i/B$ the rate of the $i$th summand is therefore
$C+u x_{i-1}+v(1-x_i)$, up to $O(1/B)$. To ensure all these rates are at least $E$, necessarily $x_i\le (u/v)x_{i-1}+(Z-E)/v$. Iterating gives $1\le S_J(Z-E)/v$. Equality requires equality at every step, since $u/v>0$. The equalizing fractions are the claimed ones, and $E_J=A-u(u/v)^{J-1}/S_J<A$. Omitting a zero batch gives strictly lower achievable rate because $S_J$ increases strictly. Rounding the optimal cumulative times changes the exponents by bounded amounts. This proves the two-sided constant-factor bound and, by compactness and the equality condition, convergence of every sequence of optimal fractions. Adding the all-common term for true regret keeps the same result.

As the number of feedback rounds grows, $E_J$ increases to $\min(A,Z)$. At equal rates $A=Z$ the gap is $v/J$, otherwise it is geometrically small. With full sequential feedback the miss probability is explicitly
$$
  a_0^B+(c-a_0)\sum_{j=0}^{B-1}a_0^j z^{B-1-j}.
$$
Thus the gain from another feedback round has an exact allocation and a rate on a mixture where one unmodified filtered trajectory can fail forever.

### 9.4 Exactly how many rounds recover sequential performance?

The constants in a fixed-$J$ exponent could hide most of the cost when the round budget is growing. Keep $\alpha,\sigma$ fixed in the strict regime of §9.3. Write $P^\star(B,J)$ for the least miss probability with $1\le J\le B$, set $r=c/z>1$ and put $\kappa=u/v$. There is a change in the required number of rounds according to whether the two sequential bottlenecks are tied.

* If $A\ne Z$, there are positive constants depending **only on this mixture** such that, simultaneously for every $B,J$,
$$
                   P^\star(B,J)\asymp \exp(-BE_J).               \tag{20}
$$
Put $\tau=\min(\kappa,1/\kappa)$. The ratio to the optimum with full feedback stays bounded along a budget sequence if and only if $B\tau^J=O(1)$. The number of rounds needed for a bounded factor is logarithmic, with leading coefficient $1/\log(1/\tau)$.
* If $A=Z$, let $l=\lfloor B/J\rfloor$ and $e=B-Jl$. Then the exact optimum is
$$
     P^\star(B,J)=z^B\left[1+(J-e)(r^l-1)+e(r^{l+1}-1)\right].    \tag{21}
$$
Now the ratio stays bounded if and only if $B/J=O(1)$. A linear number of rounds is necessary.

Both criteria hold for true regret as well, since the miss event contains the all-common event. For example at $\alpha=2/3$ the transition occurs at $\sigma=1/4$, strictly inside the allowed range. The cost difference is present even though the goal is recognizable without error and every batch may reuse any previously observed answer.

To prove these claims telescope the negative terms of (18) against the all-common term to get
$$
 \frac{P}{z^B}=1+\sum_{i=1}^J
            (a_0/z)^{t_{i-1}}(r^{b_i}-1).                         \tag{22}
$$
At equality of $A,Z$ all weights are 1. Moving one call from a longer to a shorter batch strictly improves the sum whenever the lengths differ by at least two. This proves (21). At $J=B$ the factor in brackets is $1+B(r-1)$. Convexity gives the lower bound $1+J(r^{B/J}-1)$ for any $J$, proving the necessity. Bounded batch lengths prove sufficiency.

For the other case define
$$
 y_i=v t_i-u t_{i-1},\qquad
 \lambda_i=\kappa^{J-i}/S_J,\qquad
 \mathcal H_J=-\sum_i\lambda_i\log\lambda_i .
$$
Then $\sum_i\lambda_i y_i=vB/S_J$ by cancellation. For positive batch lengths each summand of (22) lies between $(1-1/r)e^{y_i}$ and $e^{y_i}$. Weighted arithmetic-geometric mean applied to $e^{y_i}/\lambda_i$ therefore gives a lower bound
$$
         (1-1/r)\exp(vB/S_J+\mathcal H_J)
$$
on $P/z^B$. Deleting empty batches first only increases the lower bound with the entropy term omitted, since $S_J$ increases. This proves the lower half of (20).

For the matching bound, the entropy $\mathcal H_J$ is uniformly bounded when $\kappa\ne1$. In one of the two orders the weights are proportional to $1,\tau,\ldots,\tau^{J-1}$. Their entropy is at most $-\log(1-\tau)-\tau\log(\tau)/(1-\tau)$ by the finite geometric series and its first moment. Put
$$
        d=\frac{\log(1/\kappa)}{v-u}>0.
$$
When $B\ge dJ$, choose real lengths
$$
       b_i=d+(B-dJ)\frac{\kappa^{i-1}}{S_J}.                       \tag{23}
$$
They sum to $B$ and satisfy $y_{i+1}-y_i=v b_{i+1}-u b_i=\log(1/\kappa)$. Hence $e^{y_i}/\lambda_i$ is constant. The arithmetic-geometric mean bound on the sum of the exponentials is now an equality. Round cumulative times down to integers, retaining $t_J=B$. This changes each $y_i$ by at most $u+v$ and still permits the upper estimate by $e^{y_i}$ even for an empty batch. Thus (22) is bounded above by a fixed multiple of $\exp(vB/S_J)$. In contrast, rounding the fixed-round equal-rate fractions without the offset in (23) can lose an unbounded factor. For instance when $\kappa<1$ and $J=B$, there are order $\log B$ initial equal-rate lengths at least two. All retain a positive integer length after rounding, each contributing at least a constant multiple of $\exp(vB/S_B)$ in (22).

If $B<dJ$ and $B\ge 2d$, apply the construction with $j=\lfloor B/d\rfloor$ rounds. The remaining rounds can be empty. Directly summing the geometric progression gives
$$
       E_\infty-E_j=\frac{|u-v|\tau^j}{1-\tau^j},
       \qquad E_\infty=\min(A,Z).
$$
Consequently $B(E_J-E_j)$ is bounded by a mixture-dependent constant, proving the same upper estimate. Finitely many smaller budgets are covered by increasing this constant. This completes (20). Taking $J=B$ there gives $P^\star(B,B)\asymp e^{-BE_\infty}$. Dividing the two estimates and using the displayed exact gap proves the claimed round threshold.

### 9.5 A bound uniform through the transition

The constants in (20) need not stay controlled if the mixture itself changes with the budget and $A-Z$ crosses zero. There is a finite-sample answer to that issue. Keep $1\le J\le B$ and the strict assumptions on $\alpha,\sigma$ in §9.3. Put
$$
 m=\max(u,v),\quad D=|u-v|,\quad
 \tau=\min(u,v)/m,\quad W_J=\sum_{i=0}^{J-1}\tau^i,\quad
 \eta_{B,J}=B\tau^J/W_J .
$$
These definitions include the tie. Then the following two-sided estimate holds at every budget.
$$
 (1-e^{-v})W_J
 \ \le\ \frac{P^\star(B,J)}{z^B\exp(vB/S_J)}
 \ \le\ \left[1+e^{u+v}\left(1+\frac{1+D}{m}\right)\right]W_J.
$$
The middle quantity is also at least 1. A single integer policy attains the stated upper bound. Give every round one call and distribute the remaining calls by rounded cumulative geometric weights,
$$
 t_i=i+\left\lfloor (B-J)\frac{S_i}{S_J}\right\rfloor,\qquad i=0,\ldots,J,
 \qquad S_0=0 .
$$
It applies even at $J=B$.

For the proof let $q=a_0/z=e^{v-u}$ and $L_i$ denote (22) truncated at $i$. Thus $L_0=1$ and
$$
 L_i=L_{i-1}+q^{t_{i-1}}(r^{b_i}-1).
$$
By induction $L_i\ge q^{t_i}$ since $r>q$, and $L_J\ge L_i\ge q^{t_{i-1}}r^{b_i}=e^{y_i}$, even for empty batches. The identity $\sum_i\lambda_i y_i=vB/S_J$ already proves the lower bound 1. For the stronger estimate, an optimum uses no empty batch. If one exists, $B\ge J$ guarantees a batch of at least two calls. Split this batch into positive parts $a,b$ and remove an empty one. At prefix length $t$ the reduction in (22) is $q^t(r^a-q^a)(r^b-1)>0$. With positive lengths, $\max_i\lambda_i=1/W_J$, so (22) and convexity yield
$$
 L_J\ge(1-e^{-v})\sum_i e^{y_i}
 \ge(1-e^{-v})W_J\sum_i\lambda_i e^{y_i}
 \ge(1-e^{-v})W_J\exp(vB/S_J).
$$

For the proposed schedule, $S_i=1+(u/v)S_{i-1}$ and the floor operations imply
$$
 y_i\le v(B-J)/S_J+v+u+(v-u)(i-1).
$$
Also $v/S_J\ge\max(0,v-u)$. Summing the exponentials, reversing the order when $v>u$, gives
$$
 L_J\le1+\exp(vB/S_J+u+v)\sum_{i=0}^{J-1} e^{-Di}.
$$
For $D>0$ the last sum $H$ is at most $\min(J,1+1/D)$, since $e^D\ge1+D$. Now $J-W_J=\sum_{i<J}(1-\tau^i)\le J(D/m)W_J$, so $H/W_J\le H/J+HD/m\le1+(1+D)/m$. At $D=0$, $H=W_J=J$. This proves the estimate on both sides of the transition.

**Moving parameters.** Along any budget sequence on which $u,v$ stay bounded above and bounded away from zero, a bounded factor relative to full feedback is possible if and only if $\eta_{B,J}=O(1)$. Indeed
$$
 vB/S_J=B\max(0,v-u)+m\eta_{B,J},\qquad
 \eta_{B,B}\le1,\qquad W_J\le W_B\le W_J(1+\eta_{B,J}).
$$
The identity follows by summing the geometric series, including $u=v$ directly. For the inequalities, each of the $B$ terms in $W_B$ is at least $\tau^B$ and all terms after $J$ are at most $\tau^J$. Hence the ratio is between constant multiples of $\exp(m\eta_{B,J})/(1+\eta_{B,J})$ and $\exp(m\eta_{B,J})$. Adding the all-common term to get regret changes comparisons by at most a factor of two. For $\tau<1$ the test uses $\eta_{B,J}=B(1-\tau)/(\tau^{-J}-1)$, with continuous extension $B/J$ at a tie. For example if $1-\tau$ is of order $B^{-\beta}$ with fixed $0<\beta<1$, the least order of rounds for a bounded factor is $B^\beta\log B$. If $B(1-\tau)$ stays bounded the least order is $B$. The compactness condition on $u,v$ matters when the raw success probabilities also degenerate.

**Exact computation.** All values up to $(B,J)$ can be obtained in $O(BJ)$ real arithmetic operations, in addition to the finite bounds. Set $U_j(n)=P^\star(n,j)/z^n$, allowing empty batches for any $n$, and start with $U_1(n)=r^n$. Taking the last batch gives
$$
 U_j(n)=\min_{0\le i\le n}\{U_{j-1}(i)-q^i+(q/r)^i r^n\}.
$$
This is a standard lower envelope of lines, related to the [least weight subsequence problem](https://epubs.siam.org/doi/10.1137/0216043). The slopes $(q/r)^i$ decrease strictly while the query points $r^n$ increase. Store lines with increasing abscissae of first optimality. Before each query insert the new line, removing the last line while its intersection with the newcomer is no later than its own start. Such a line can never be needed in the future. At the query, remove front lines whose successor is already preferable. Each line enters and leaves at most once per layer. Precompute powers by multiplication. This proves the count, with $O(B)$ storage for values and optionally $O(BJ)$ for predecessor indices. Bit complexity depends on the representation of the probabilities.

## 10. A criterion for arbitrary accepted decoys

With several acceptable answers, concentrating on the one with the highest total decoy probability can give the wrong conclusion. We give an exact classification including equality cases. The alphabet and the number of positive-prior references are finite. Fix the filter and keep all its accepted answers in order, as in Algorithm 3 of the preprint. The goal is to **hit** a given nonempty set $G$, which can be a single correct answer. Write $D$ for the set of accepted actions outside $G$. The remaining outcomes leave the history unchanged until success. The goal can even be rejected by the filter, since we stop upon seeing it. Thus this analysis also describes discovery with fixed, corrupted passing scores. Conditions for returning a good draw given bad scores are a separate matter, addressed in §8.

For each reference define
$$
 f_i(x)=q_i(x)\quad(x\in D),\qquad m_i=\sum_{x\in D} f_i(x),
       \qquad e_i=q_i(G).
$$
Merge identical **vectors** $f_i$, summing the prior weights and averaging $e_i$ with those weights. This preserves the experiment up to the first goal because the relative weights in such a group never change. If all $m_i$ are zero, the raw miss probability after $n$ calls is $(1-\sum_i w_i e_i)^n$. Otherwise retain zero-mass references at time zero only. For $m_i>0$ define the law $p_i=f_i/m_i$ on $D$. Call $i$ stable if for every other merged index $k$,
$$
          \sum_{x:p_i(x)>0} p_i(x)\log\frac{f_k(x)}{f_i(x)} <0.    \tag{24}
$$
A zero numerator on the support gives $-\infty$. For $m_k>0$ the left side is $\log(m_k/m_i)-{\rm KL}(p_i\Vert p_k)$. Thus equal expected log likelihood at a distinct rival fails the test.

**Theorem.** The filter misses the goal forever with positive probability if and only if at least one stable index has $e_i=0$. Its exact failure probability is
$$
    \sum_{i\ {\rm stable},\ e_i=0}
        w_i\,\mathbb E_{p_i^{\otimes\infty}}
         \prod_{t=0}^\infty\frac{m_i}{M_t+H_t}.                    \tag{25}
$$
Here $w_i(t)$ is the ordinary mixture posterior computed using the first $t$ decoys on the indicated path, $M_t=\sum_k w_k(t)m_k$ and $H_t=\sum_k w_k(t)e_k$. Every expectation in (25) is finite and strictly positive. For a single decoy the stable index is the merged group of maximal $m_i$, recovering (13). With several decoys even an index of small mass can be stable.

For instance take two references with $f_1=(1/4,1/100)$, $f_2=(1/100,1/2)$ and $e_1=0,e_2=1/4$. Put the remaining mass on a rejected answer. Both are stable. The first index causes permanent failure for every positive prior despite having smaller $m_i$. For a borderline example take $f_1=(1/5,1/5)$ and $f_2=(2/5,1/10)$ with the same $e_i$. At the first index the ratio is 2 or $1/2$ with equal probabilities. That index is unstable by equality. The filter eventually hits the goal almost surely. A non-strict inequality in (24) would predict the wrong outcome.

### 10.1 A process that always advances

At stage $t$, suppress repetitions of rejected answers. The next event has probability $H_t/(M_t+H_t)$ of success, and each decoy $x$ occurs with probability
$\sum_i w_i(t)f_i(x)/(M_t+H_t)$.
A holding loop ends almost surely at every reached stage, because $M_0>0$ and after the first decoy $M_t$ is at least the smallest strictly positive $m_i$. To study the infinite path define an auxiliary law $Q$ that always draws a decoy from
$$
              P_t(x)=\sum_i w_i(t)f_i(x)/M_t.
$$
Use the original update $w_i(t+1)=w_i(t)f_i(x)/\sum_k w_k(t)f_k(x)$. Under $Q$ the probability of missing through $n$ events in the original experiment is the expectation of
$$
                   L_n=\prod_{t=0}^{n-1}M_t/(M_t+H_t).
$$
In particular the measure of infinite failure paths is $d\nu=L_\infty dQ$ by bounded convergence. Here $Q$ discards the success hazard step by step. It need not equal the law conditional on permanent failure.

Under $Q$, conditional on the past $\mathcal F_t$,
$$
 \mathbb E[w_i(t+1)\mid\mathcal F_t]=w_i(t)m_i/M_t,\qquad
 \mathbb E[M_{t+1}-M_t\mid\mathcal F_t]
       ={\rm Var}_{w(t)}(m)/M_t.                                  \tag{26}
$$
These follow by cancellation. Thus the sum over time of expected conditional drifts of $M_t$ is at most one. All coordinates of $w(t)$ converge almost surely. Indeed when at least two masses differ, let $\gamma$ be the least positive separation of distinct masses. The sum over coordinates of absolute conditional drifts at time $t$ is at most
$$
    \frac{\sum_{i,k}w_i(t)w_k(t)|m_i-m_k|}{M_t}
          \le\frac{2{\rm Var}_{w(t)}(m)}{\gamma M_t}.
$$
If all masses coincide every drift vanishes. In either case the accumulated drifts converge absolutely almost surely with integrable total variation. Subtract them from each bounded coordinate. The resulting martingale is bounded in $L^1$, so it converges almost surely by the martingale convergence theorem.

The limiting posterior is a vertex. On a path where the limiting decoy law gives $x$ positive mass, $x$ occurs infinitely often almost surely. One can use the conditional Borel–Cantelli lemma, or stop at the first drop below a rational lower bound on its conditional probability and bound the probability of avoiding it for $h$ further trials by a geometric power. Along those infinitely many updates a coordinate with positive limit must have
$f_i(x)=\sum_k w_k(\infty)f_k(x)$,
by continuity and convergence of successive weights. For the other symbols every surviving coordinate already gives zero mass. Thus all surviving vectors are identical, and they were merged at the outset.

### 10.2 Why ties cannot sustain a false posterior

Write $E_i=\{w_i(t)\to1\}$. Only indices with $m_i>0$ are possible. On $E_i$ with $e_i>0$, $L_\infty=0$. It remains to identify $\nu$ on $E_i$ with $e_i=0$. A change of measure requires care since the posterior is formed from selectively retained observations.

On an iid $p_i$ path write
$$
                   B_n=\prod_{t<n}m_i/(M_t+H_t).
$$
For any event $C$ determined by the first $n$ decoys there is an exact identity
$$
 \mathbb E_Q[{\bf1}_C w_i(n)L_n]
                  =w_i\,\mathbb E_{p_i^{\otimes\infty}}[{\bf1}_C B_n]. \tag{27}
$$
Indeed the numerator of the path probability telescopes to the mixture likelihood. Multiplying by the final posterior selects exactly the term for $i$. This also handles paths that lose index $i$ by a zero likelihood.

Under $Q$ on $E_i$ the sequence $B_n$ is bounded almost surely. By (26),
$\sum_t{\rm Var}_{w(t)}(m)/M_t<\infty$ almost surely. Eventually $w_i(t)\ge1/2$. The pairwise variance formula then gives
$\sum_t\sum_{k:m_k\ne m_i} w_k(t)<\infty$,
including the trivial case of coincident masses. Hence $\sum_t|M_t-m_i|<\infty$ and the positive parts of the log factors in $B_n$ are summable. This does **not** require summability of $H_t$.

For $b\ge1$ let $D_n(b)$ impose $B_j\le b$ for $j\le n$ and let $D_\infty(b)$ be their intersection. Apply (27) to a fixed cylinder intersected with $D_n(b)$ and let $n$ tend to infinity. The left side converges to $\nu(C\cap E_i\cap D_\infty(b))$. The right side is at most $w_i b$ times the iid probability of $C$. This domination extends from the cylinder algebra to all measurable events by the monotone class theorem. Taking the union over integer $b$ proves that $\nu$ restricted to $E_i$ is absolutely continuous with respect to the iid law.

Under that iid law, log posterior odds of a rival relative to $i$ are initial log odds plus the sum of iid log ratios in (24). A zero numerator eventually eliminates the rival. Otherwise the strong law gives exponential separation for nonzero means. At a zero mean the log ratio cannot be constant on the support unless the rival agrees with $f_i$ there. In that constant case the rival's odds never decrease, even if it has additional support. For a nonconstant zero-mean ratio the partial sums have positive infinite limsup almost surely by the iid law of the iterated logarithm, since the alphabet is finite. In neither case can the odds tend to zero. Thus the iid probability of $E_i$ is zero unless $i$ is stable. Absolute continuity proves necessity, including the tie case.

Conversely, for a stable index the iid path drives each rival's odds to zero exponentially fast or eliminates it in finite time. When $e_i=0$, both $M_t-m_i$ and $H_t$ are absolutely summable, so $B_n$ converges to a finite, strictly positive random variable. In (27) with $C=D_n(b)$ the right side now converges by domination. Send $b$ to infinity by monotone convergence on both sides. The result is exactly the $i$th term of (25), finite because $\nu$ has mass at most one. This proves sufficiency and the formula.

### 10.3 A finite test for exponential versus polynomial failure tails

The boundary in (24) admits a further classification. Assume some decoy can occur. Call $i$ **weakly stable** when all means in (24) are nonpositive. Among those with zero goal probability, test whether a single distribution $\eta$ on the support of $p_i$ satisfies
$$
   \sum_x \eta(x)\log\frac{f_k(x)}{f_i(x)} <0
      \quad\text{for every rival tied at zero in (24)}.             \tag{28}
$$
Terms need only be computed on the support. A tied rival is positive everywhere on this support and has $m_k>m_i$. Indeed the divergence identity implies $m_k\ge m_i$, and equality requires identical vectors. The test is a finite linear program maximizing a common slack. Equality of log means and strict positivity of the optimal slack are exact mathematical tests. Numerical tolerances alone cannot decide a tie. For rational inputs the former test can clear the exponent denominators and compare two rational products. The latter may require a certificate for a linear program with logarithmic coefficients. With no ties the test passes by convention. We call an index satisfying (28) **separable**. This definition is used only for weakly stable indices.

Let $P_n$ be the probability of no goal by the $n$th **raw** call. The following alternatives are exhaustive.

1. If a stable index has $e_i=0$, the limit of $P_n$ is strictly positive.
2. Otherwise, if a weakly stable separable index has $e_i=0$, there are constants $c,C>0$ and $0<l\le h<\infty$ such that $c n^{-h}\le P_n\le C n^{-l}$ for $n\ge1$.
3. In every other case $P_n\le C\exp(-cn)$ for some $c,C>0$. There is also an exponential lower bound, since at least one decoy has positive probability and can occur on every draw.

The constants may depend on the fixed problem, including the prior. In particular the test identifies the order of $\log(1/P_n)$ in both vanishing cases, including the borderline where the filter succeeds almost surely but requires polynomially many samples in the reciprocal miss tolerance. No regularity or full support away from the tied coordinates is needed.

Hereafter count events, so each decoy advances the index by one and a goal kills the path. Write $A_n$ for survival of $n$ events and $P'_n=\Pr(A_n)$. We may return to raw calls at any time using
$$
             P'_n\le P_n\le P'_{\lfloor\beta n/2\rfloor}
                                       +e^{-\beta n/8},            \tag{29}
$$
where $\beta$ is the minimum of $M_0$ and the smallest positive $m_i$. At every pre-goal step an event occurs with probability at least $\beta$. Use independent uniforms to generate these indicators and extend the indicators as ones after success. Their sum dominates a binomial count with mean $\beta n$. This proves (29). The exponential lower bound in the third case can be seen by fixing one decoy of initial probability $p>0$. After repetitions its probability never decreases, by the moment inequality of §9. The probability of a string of $n$ copies is at least $p^n$.

### 10.4 Polynomial lower bound inside a feasible cone

Fix a weakly stable separable $i$ with zero goal probability and a nonempty tie set. Under iid $p_i$ draws, let $X$ be the vector of single-step log ratios of all tied rivals to $i$. It is bounded and centered. Some vector $x_0$ in the linear span of its possible values has every coordinate negative, by (28). We give a direct lower bound on the probability of keeping the log ratios sufficiently negative. This avoids any assumption that the covariance is nonsingular.

First force a fixed initial string from the support. One can include every support symbol, eliminate rivals with a zero there, and make the cumulative log ratios against **all** remaining rivals strictly negative. For this, mix $p_i$ with a small positive proportion of the witness in (28), approximate by positive rational frequencies, and take the corresponding counts. Repeat the string as often as needed to provide fixed initial negative log ratios.

Use independent blocks of lengths $b_j=\lceil N q^j\rceil$, $j\ge0$, for large $N$ and a fixed $q>1$ specified below. In a block of length $b$ require the following.

* Every tied sum at the end is at most $-a\sqrt b$ for a constant $a>0$. Every centered partial sum, including those of the other finite log ratios, has absolute value at most $K\sqrt b$ throughout the block.
* Every finite negative-mean ratio has total log increment at most half its negative mean times $b$.

There is a common lower bound $\rho>0$ on the probability of these requirements. The centered normal limit of the tied sums divided by $\sqrt b$ has support equal to the span just described, since a null direction has zero inner product with every possible centered vector. A neighborhood of $x_0$ gives strictly positive probability. Choose $K$ large using Kolmogorov's maximal inequality and a union bound so that the probability removed is smaller than half this bound. Increase $N$ so the second requirement follows from the partial-sum bound.

Choose $q$ sufficiently near one that
$\sum_{k<j}\sqrt{b_k}/\sqrt{b_j}\to1/(\sqrt q-1)>(K+2)/a$.
The earlier decreases then dominate all permitted positive fluctuations for large $j$. Negative-mean coordinates have preceding decreases of order $\sum_{k<j} b_k$. By lengthening the fixed initial string for the finitely many early blocks, every rival's odds throughout block $j$ are bounded by $C_0 e^{-c_0\sqrt{b_j}}$ with fixed positive constants. The assertion includes the prior odds. Thus on these paths
$\sum_{t<n}|M_t+H_t-m_i|$
is bounded uniformly in $n$ by a constant plus a multiple of $\sum_j b_j e^{-c_0\sqrt{b_j}}<\infty$. Consequently $B_n$ in (27) is bounded below by a positive constant, using $\log x\le x-1$. To cover $n$ draws takes only $O(1+\log n)$ blocks. We may impose the restriction for a whole last block even if it goes past $n$ in the iid construction. By independence, the right side of (27) with $C$ the whole space is at least $c n^{-h}$ for some finite $h$. The left side is at most $P'_n$. This proves the lower bound.

### 10.5 Matching classification from above

We give details because an unlikely early history can drive a rival's posterior odds extremely low before a nearly tied part of the process takes over. A proof that starts the odds afresh at each change of regime could miss this effect.

For each index put $a_i(n)=\mathbb E[{\bf1}_{A_n}w_i(n)]$ in the event process. Thus $P'_n=\sum_i a_i(n)$. On surviving prefixes, multiplying the posterior by the survival indicator gives the one-step expectation
$$
 \mathbb E[{\bf1}_{A_{t+1}}w_i(t+1)\mid\mathcal F_t]
             ={\bf1}_{A_t}w_i(t)\frac{m_i}{M_t+H_t}.              \tag{30}
$$
We prove by induction on the distinct positive masses in increasing order that all $a_i(n)$ decay at least polynomially in case 2, exponentially in case 3. Zero-mass terms vanish after one event. Fix the next mass $m$, write
$U_t=\sum_{k:m_k<m}w_k(t)$,
and suppose the assertion holds for the smaller masses. Extend weights multiplied by the survival indicator as zero after killing.

**Excluding smaller masses.** In case 2 put $t_0=\lceil n^{1/4}\rceil$. In case 3 put $t_0=\lceil\delta n\rceil$ for a sufficiently small fixed $\delta>0$ to be chosen. Except for paths of the claimed small probability, all surviving prefixes in $2t_0\le t\le n$ have $U_t\le n^{-2}$. Indeed $U_t{\bf1}_{A_t}$ is a nonnegative supermartingale by (30), since the mean in the lower group is at most $M_t$. The probability of ever exceeding $1/2$ from $t_0$ onward is at most $2\sum_{k:m_k<m}a_k(t_0)$ by the maximal inequality. Before such an exceedance, if the lower group is present its mean lies a fixed gap below the other group's mean. Its ratio to $M_t+H_t$ is then at most $1-\xi$ with a fixed $\xi>0$, since the other group has at least half the weight and $M_t\le1$. Kill the path also at an exceedance and iterate (30) for $t_0$ steps. The expected surviving lower mass at $2t_0$ is at most $(1-\xi)^{t_0}$. Another maximal inequality at threshold $n^{-2}$ gives the claim. If there are no smaller masses the claim is immediate. In the rest of the proof restrict to prefixes satisfying $U_t\le n^{-2}$ from $t_1=2t_0$ onward, accounting for discarded paths only once. On these prefixes
$$
             \frac{m}{M_t+H_t}\le (1-n^{-2})^{-1}.                \tag{31}
$$

**Testing a rival.** Consider a mass-$m$ zero-goal index $i$ for which some rival has positive mean log ratio, or in case 2 a nonconstant zero-mean log ratio. Each of these rivals has bounded log ratio on the support of $p_i$. Let $L$ bound its absolute value and let $R>0$. On surviving prefixes where $w_i(t_1)>0$, the log odds of the rival at $t_1$ are at least $\log(w_k/w_i)-Lt_1$. If the posterior of $i$ ever falls below $e^{-R}$ between $t_1$ and $n$, its expected final contribution on those restricted paths is at most $2e^{-R}$ for large $n$. Stop at its first such drop and iterate (30) with (31) for the remaining steps, killing paths that violate the restriction. This controls the entire event without a factor of $n$.

Otherwise apply (27) conditionally starting at $t_1$. The initial weight is at most one and the subsequent likelihood multiplier is at most two by (31). To keep $w_i(t)\ge e^{-R}$ on every prefix, the partial sums of the chosen iid log ratio after $t_1$ must all stay below
$$
                    b=R+Lt_1+|\log(w_k/w_i)|.
$$
For positive mean take $R=\delta n$ with $\delta$ sufficiently small. In case 3 the same choice of $\delta$ is used in $t_0$. There are only finitely many positive means to consider. The last sum has mean at least twice $b$ for large $n$, so Hoeffding's inequality gives exponential decay. In case 2 with a nonconstant zero mean take $R=2\log n$. For a centered walk of bounded increments with positive variance the probability of staying below $b$ up to time $N$ is at most $C(b+1)/\sqrt N$ when $0\le b\le\sqrt N$. Indeed stop on exiting $[-\sqrt N,b]$. The stopped martingale stays in $[-\sqrt N-L,b+L]$. Stopping also at any finite time, its second moment is at most $(\sqrt N+L)(b+L)$ because its mean is zero. Subtracting variance times stopped time from the square and then letting the time cap increase bounds the expected exit time by this quantity divided by the variance. The probability of exiting below is at most $(b+L)/\sqrt N$ by the mean identity. Markov's inequality for the exit time proves the estimate. With $N=n-t_1$ this gives polynomial decay. A zero starting weight contributes zero throughout.

**Closing the induction.** The tested indices just treated have the required bounds on $a_i(n)$, including the removal of the prefix restriction. In case 2 every remaining mass-$m$ index with $e_i=0$ must have a tied rival whose log ratio is identically zero on its support. Otherwise it was tested or was stable. In case 3 every remaining such index is weakly stable and fails (28). In both situations there is a fixed $c_i>0$ such that on every history
$$
                   \sum_{k:m_k>m}w_k(t)\ge c_i w_i(t).            \tag{32}
$$
Indeed when $w_i(t)>0$ all decoys were in its support. If (28) fails, at least one tied rival has nonnegative sum of log ratios on the empirical distribution, including zero sum at the empty history. A constant tie has this property too. Its prior odds thus give a lower bound, and all tied rivals have strictly greater mass.

To make the last estimate explicit, let $W_t$ be the total weight of the tested indices of mass $m$, and let $V_t$ be the total weight of all higher-mass indices and of mass-$m$ indices with positive goal probability. By (32) there is a finite $K\ge1$ with $1\le U_t+W_t+K V_t$. There is also a $g>0$ such that
$$
                 M_t+H_t\ge m-m U_t+g V_t
$$
by taking the minimum positive excess among the coordinates counted in $V_t$ (any $g>0$ if none). When $U_t+W_t$ is smaller than a fixed sufficiently small constant, $M_t+H_t$ therefore exceeds $m$ by a uniform positive amount. Otherwise the probability of a surviving path in this exceptional set is bounded by a constant times the expected surviving $U_t+W_t$, already of the claimed order. Equation (30) gives for each remaining index
$$
                  a_i(t+1)\le (1-\xi')a_i(t)
                      +C'\,\mathbb E[{\bf1}_{A_t}(U_t+W_t)]
$$
for some $\xi'>0$. On the exceptional set the next weighted survival probability is at most one. Summing the geometric convolution preserves polynomial decay, and also exponential decay with a possibly smaller exponent. This proves the induction and the classification.

### 10.6 The borderline can have an exact inverse square-root rate

For the borderline example after (25), use equal priors. Then $P_n=\Theta(n^{-1/2})$. In fact, under $p_1$ the posterior odds of reference 2 are $2^{S_t}$ with $S_t$ a simple symmetric random walk starting from zero. Here $m_1=2/5$, $m_2=1/2$, $e_2=1/4$. By (27),
$$
 a_1(n)=\tfrac12\mathbb E\prod_{t=0}^{n-1}
              \frac{1+2^{S_t}}{1+(15/8)2^{S_t}} .                 \tag{33}
$$
Each factor is at most one, and at most $16/23$ on a nonnegative visit. There are at least $\max_{0\le t<n} S_t$ such visits, so the upper bound follows from the maximum estimate in §10.5 by summing against a geometric weight. Explicitly the probability of maximum $j$ is at most $C(j+1)/\sqrt n$ for all $j\ge0$, enlarging $C$ for $j\ge\sqrt{n-1}$.

For the reverse inequality require the walk to remain nonpositive up to time $n$, an event $E$ of probability $\binom n{\lfloor n/2\rfloor}2^{-n}\asymp n^{-1/2}$ by reflection and Stirling's formula. The probability of staying nonpositive to time $t$ and ending at $-j$ is at most $C(j+1)/(t+1)^{3/2}$. Indeed reflection gives the difference between the simple walk probabilities at $-j$ and $-j-2$, and for compatible parity this difference is the first probability times $2(j+1)/(t+j+2)$. Surviving the rest from $-j$ has probability at most $C(j+1)/\sqrt{n-t+1}$ by the same maximum bound. Consequently
$$
 \mathbb E\left[{\bf1}_E\sum_{t<n} 2^{S_t}\right]
 \le C'\sum_{j\ge0}2^{-j}(j+1)^2
   \sum_{t<n}\frac{1}{(t+1)^{3/2}\sqrt{n-t+1}}=O(n^{-1/2}),
$$
splitting at $n/2$. The conditional expectation of the sum given $E$ is bounded. Each log factor in (33) is at least $-(15/8)2^{S_t}$, so Jensen's inequality on $E$ proves the lower bound. To bound $a_2$ use (30). When the second weight is less than half it is bounded by the first. Otherwise $M_t+H_t\ge23/40$. Thus
$a_2(t+1)\le(5/4)a_1(t)+(20/23)a_2(t)$,
which gives the same upper rate. Equation (29) finishes the proof for raw draws.

As a contrast, add a third reference with $f_3=(1/10,2/5)$ and $e_3=1/4$ at any positive weight, retaining both old references at positive weights. Now the two tie directions for index 1 are opposite. They cannot both have strictly negative averages under any choice of $\eta$. The criterion gives exponential recovery. A second rival has improved performance by preventing the filter from concentrating on the misleading reference.

### 10.7 A sharp law for every starting prior at a two-reference tie

Suppose reference 1 never hits the goal, reference 2 hits with probability $\epsilon>0$, and the log ratio in (24) at reference 1 is centered and nonconstant. The following estimate allows any finite decoy alphabet. It applies at every positive prior, even one depending on the budget. It uses raw calls throughout.

Write $S=\{x:f_1(x)>0\}$ and $Y_x=\log(f_1(x)/f_2(x))$ there. Centering means $f_2>0$ on $S$ and $\sum_S f_1 Y=0$. Put
$$
 z=\log(w_1/w_2),\quad a=1-\epsilon,\quad
 M_i(s)=1-m_i-e_i+\sum_{x\in S} f_i(x)\exp(sY_x).
$$
Here $0<a<1$. There is a unique $\theta>1$ with $M_2(\theta)=1$. For every $n\ge1$, the **excess miss probability** over using reference 2 alone satisfies
$$
 P_n(z)-a^n\asymp
 \begin{cases}
   \min\{1,(1+z)/\sqrt n\},& z\ge0,\\[2pt]
   e^z a^n+e^{\theta z}/\sqrt n,&z<0.
 \end{cases}                                                       \tag{34}
$$
Both comparison constants depend only on the two fixed references. In particular the negative side distinguishes the cost of the initial mixture from that of rare histories on which the misleading reference recovers. The two terms in the excess cross at $z=(n\log a+\tfrac12\log n)/(\theta-1)$ when this is negative. For the example in §10.6, $2^\theta=(15+\sqrt{161})/4$. At fixed prior the inverse square-root rate holds without symmetry, a lattice hypothesis or common support. A prior with $z$ of order $\sqrt n$ favoring the misleading reference can keep failure bounded away from zero.

We prove the estimate with finite-time comparison functions. For background, [Buck](https://arxiv.org/pdf/1811.11681v2#page=1) studies persistence for centered walks with absorption. [Korshunov](https://www.lancaster.ac.uk/staff/korshuno/publications/sibam_2004.pdf#page=1) studies exponential tilting for asymptotically homogeneous Markov chains. The inverse square-root scale and the exponential root method are classical. Here even the distribution of the next increment depends on the posterior, and a draw outside $S$ can eliminate the first reference permanently.

**Transition operator.** Let $\bot$ denote elimination. For real $z$ put $p(z)=e^z/(1+e^z)$ and $p(\bot)=0$. Define
$$
 \begin{aligned}
 T_i g(z)&=(1-m_i-e_i)g(z)+\sum_{x\in S} f_i(x)g(z+Y_x)
                       +\sum_{x\notin S} f_i(x)g(\bot),\\
 T g(z)&=p(z)T_1g(z)+(1-p(z))T_2g(z),\qquad Tg(\bot)=a g(\bot).
 \end{aligned}
$$
The sums are over decoys. The missing mass goes to a goal of continuation value zero. Hence $P_n=T^n{\bf1}$, $P_{n+1}\le P_n$, and $T{\bf1}=a+\epsilon p$. In particular $E_n=P_n-a^n$ obeys
$$
             E_{n+1}=T E_n+\epsilon p\,a^n,\qquad E_0=0.           \tag{35}
$$
This gives $E_n(z)\ge\epsilon p(z)a^{n-1}$. Strict convexity and centering give $M_1(s)>1$ for $s>0$. Also
$\sum_S f_2=\sum_S f_1 e^{-Y}>m_1$, so $M_2(1)=a-(m_2-m_1)<a$. Since some $Y_x>0$, strict convexity and divergence at positive infinity give the asserted root. Set $D=\max_S |Y_x|$ and $v=\sum_S f_1 Y^2>0$.

**An upper bound starting near or above zero.** Set $R=\sqrt n+2D+1$. For $0\le x\le R$ let $b(x)=2Rx-x^2$. Extend it by zero below zero and by $R^2$ above $R$, with $b(\bot)=0$. We claim that for sufficiently large constants $H,C$ independent of $n$,
$$
           \sum_{j=0}^{n-1} P_j(z)\le V(z)=C(HR+b(z)).
$$
For $D\le z\le R-D$, $T_1$ subtracts $v$ from $HR+b(z)$ in expectation. The second operator cannot increase this function there. Indeed
$\sum_S f_2Y=\sum_S f_1 e^{-Y}Y\le\sum_S f_1Y=0$,
the quadratic is concave with nonnegative slope, and elimination or a goal cannot increase the value. Thus $V-TV\ge Cv/2$ in this region. For $z<D$ the upward change of $b$ is at most $2RD$ and the goal probability is at least $\epsilon/(1+e^D)$. Taking $H$ large makes $V-TV\ge1$ here, including at $\bot$. Finally $V\ge n$ when $z\ge R-D$ by $b(R-D)=R^2-D^2$ and $C\ge1$. The claim follows by induction on the length of the sum up to $n$, using the recursion $g\mapsto1+Tg$ wherever $V<n$. Monotonicity gives $nP_n(z)\le V(z)$, which proves the positive-side upper bound and gives $O(n^{-1/2})$ on any fixed compact interval.

**A lower bound starting near or above zero.** Let $c=e^{-D}/2$, choose a fixed $K>0$ sufficiently large and put
$$
 \phi(z)=\begin{cases}
    x-c+c e^{-x/2},& x=z-K>0,\\
    0,&z\le K\text{ or }z=\bot.
 \end{cases}
$$
For $x>0$, $x/2\le\phi(z)\le x$. At a negative overshoot of the cutoff, replacing the analytic expression by zero only increases the value, since it is increasing on $[-D,\infty)$ and vanishes at zero. Thus
$$
 T_1\phi(z)-\phi(z)\ge c e^{-x/2}(M_1(-1/2)-1)
$$
for $z>K$. The coefficient is positive by strict convexity. As $T_2\phi\ge0$ and $(1-p)/p=e^{-K-x}$, we get $T\phi\ge\phi$ by taking $K$ large enough that $e^{-K}\sup_{x>0}x e^{-x/2}\le c(M_1(-1/2)-1)$.

We also need a direct finite-horizon estimate far to the right. For any $L>0$, write $u_+=\max(u,0)$. For all real $z$ and all $t\ge0$,
$$
  1-P_t(z)\le\frac{A t+4(K+L-z)_+^2}{L^2},\qquad A=4v+16.          \tag{36}
$$
The claim holds at zero. Where the new bound is less than one, $z>K+L/2$, so the whole contribution of reference 2 is at most $e^{-L/2}\le16/L^2$. For reference 1 use the induction hypothesis and the inequality $(u-y)_+^2\le u_+^2-2u_+y+y^2$. Centering cancels the linear term and the second moment costs at most $4v/L^2$. This proves (36).

Now set $L=\sqrt{2An}$. For durations up to $n$, the survival probability is at least $1/2$ when $z\ge K+L$. For $K<z<K+L$ it is at least $\phi(z)/(2(L+D))$. Indeed this bound holds initially, holds on the reachable upper boundary through $K+L+D$ by (36), and vanishes below the cutoff. Induct using $T\phi\ge\phi$. These estimates prove the claimed lower scale for $P_n$ on $z\ge K+1$. On any remaining fixed compact interval, force a fixed number of copies of a decoy with $Y_x>0$ to reach $K+1$. Each copy has probability at least $\min(f_1(x),f_2(x))>0$. The bound for the remaining time is at least the bound obtained using $n$ calls from the new state. For sufficiently large $n$, subtracting $a^n$ preserves a fixed fraction of the lower bound everywhere on this half-line and compact interval. For the finitely many smaller $n$ use (35) and the uniform positive lower bound on $p$. This proves the positive side of (34) and $E_n\asymp n^{-1/2}$ on any fixed compact interval.

**A rare upward excursion from below.** Write $h_s(z)=e^{s z}$, $h_s(\bot)=0$ for $s>0$. For finite $z$,
$$
 T h_s(z)/h_s(z)=p(z)M_1(s)+(1-p(z))M_2(s).
$$
Choose a constant $\rho$ with $M_2(1)<\rho<a$. On $z<-B$ with $B$ sufficiently large, $Th_1\le\rho h_1$. On this same half-line
$$
  T h_\theta\ge h_\theta,\qquad
  T(h_\theta-C_0 h_{\theta+1})\le h_\theta-C_0 h_{\theta+1}.        \tag{37}
$$
Indeed the first excess is $(M_1(\theta)-1)p(z)h_\theta(z)\le (M_1(\theta)-1)h_{\theta+1}(z)$. Both $M_i(\theta+1)$ exceed one. Choose $C_0$ large enough and then increase $B>D$ until the second comparison function is at least $h_\theta/2$ on $z\le-B+D$. These comparisons also hold at elimination with value zero.

Start at $z<-B$. Let $\tau$ be first entry into $[-B,\infty)$ before hitting the goal, with $\tau=\infty$ otherwise. Entry must lie in $J=[-B,-B+D]$. Stop (37) at entry or at time $k$, counting a goal as zero. Iterating the inequalities gives constants $c_1,C_1>0$ with
$$
 \Pr_z(\tau<\infty)\le C_1 e^{\theta z},\qquad
 \Pr_z(\tau\le k)\ge c_1 e^{\theta z}-C_1 e^z\rho^k,\qquad
 \Pr_z(k<\tau<\infty)\le C_1 e^z\rho^k.                           \tag{38}
$$
For the first estimate use the positive minimum of the second comparison function on $J$ and let the finite time cap increase. For the second use the maximum of $h_\theta$ on $J$. On continuing paths $h_\theta\le h_1$ and the expected remaining $h_1$ is bounded by $e^z\rho^k$ by iteration with entry paths removed. For the last estimate apply the first bound from each remaining state at time $k$. This also justifies all three bounds when elimination is possible.

Choose $0<\lambda<1$ with $\rho^\lambda<a$ and set $k=\lfloor\lambda n\rfloor$. Unroll (35) until entry or the end of the budget. Contributions before entry are nonnegative and at most
$$
              \epsilon e^z\sum_{t<n} a^{n-1-t}\rho^t
                \le \frac{\epsilon}{a-\rho}e^z a^n.
$$
The contribution at entry is the expectation of $\mathbf{1}_{\tau\le n}E_{n-\tau}(Z_\tau)$, where $Z_\tau$ is the log odds on entry. For $\tau\le k$ the compact interval estimate makes this integrand comparable to $1/\sqrt n$ on the entry event. For later entries it is at most one. By (38), $\rho^k\le a^n/\rho$ gives the required upper bound. The same early entries give
$$
          E_n(z)\ge c_2 e^{\theta z}/\sqrt n-C_2 e^z a^n.
$$
Equation (35) also gives $E_n(z)\ge c_3 e^z a^n$ there. Combining the inequalities with positive weights proves the two-term lower bound. The interval $[-B,0]$ is covered by the compact estimate, since $a^n\sqrt n$ is bounded. This completes (34).

## 11. Relation to prior results and limits

The query bounds in [Mirtaheri et al.](https://arxiv.org/abs/2505.21825v2) are bounds within the specified access models. Section 2 challenges the proposed simulation on p. 5. It leaves intact the combinatorial claim that a neighborhood transcript is uninformative below the cut threshold. The construction spends width on the whole edge list. It does not show a cheap implementation in terms of total arithmetic operations or learnability under the training methods evaluated in the paper. The constant advantage construction also changes the graph family. The distinction matters for approximate simulation on the original two plain paths.

Transcript enumeration at logarithmic length is already in [Merrill and Sabharwal, Theorem 4 and Appendix E](https://arxiv.org/abs/2503.03961) and [Gai, Block and Risteski, Lemma 1 and Appendix D.2](https://arxiv.org/abs/2610.27157v1). Equation (2) uses this method with randomized samplers, an explicit vocabulary, amplification, a sampling tolerance and the undirected two-target promise. The deterministic enumeration and the derandomization principle are established techniques. Results for [hard attention](https://arxiv.org/abs/2502.02393) have different architectural hypotheses. The ability to carry out serial algorithms with thought tokens is studied by [Zhiyuan Li et al.](https://arxiv.org/abs/2402.12875) and [Yanhong Li et al.](https://arxiv.org/abs/2606.19697). Our direct examples use discrete tokens, uniform softmax aggregation and threshold circuits implemented in fresh channels. We have no unconditional general connectivity size lower bound against those circuits.

The coverage scale and risks of optimizing learned scores have an extensive history. [Huang et al.](https://arxiv.org/abs/2503.21878) study expected reward, imperfect evaluation and pessimistic sampling. [Sriraman and Block](https://arxiv.org/abs/2603.05739) distinguish win rate. [Mukherjee et al.](https://arxiv.org/abs/2510.18982) analyze verification, coverage and transport, and [Setlur et al.](https://arxiv.org/abs/2502.12118v2) compare access to verification with learning to imitate traces. We hold the sampling kernels fixed as functions of submitted histories. We analyze the uniform reward game, and separately a specified policy's probability of reaching a fixed set. We do not estimate a verifier from data. The binary experiment in (11) uses uniform score error and the known attainable maximum 1. Transport for a given random set, truncation by $E_M$, finite minimax, and planning by occupation measures are established tools. Equations (4)–(7) connect them by handling rewards that can change the sampling policy itself.

[Yu et al.](https://arxiv.org/abs/2512.04558v1) introduce the posterior sampling and filtering problem used here. Their [ICML version](https://proceedings.mlr.press/v306/yu26h.html) also discusses how misspecification can be amplified. Section 7 uses the same favorable likelihood direction and a different stopping analysis. The general guarantee (4) needs neither a known threshold nor identifiability. It does require an explicit query protocol and an unstructured reward class. Sections 9–10 instead keep the passing set fixed. The independent restart optimization, the optimal pooled controller and the original history filter have different state and communication restrictions even on exactly the same prior.

The likelihood test (24) has a conceptual precedent in the study of endogenous misspecified Bayesian learning. For example [Fudenberg, Lanzani and Strack](https://economics.mit.edu/sites/default/files/inline-files/General_Misspecification.pdf) relate long-run play to likelihood-optimal beliefs and strictness. In this filter, removing unaccepted outcomes induces an explicit normalized process, with an additional probability of stopping at the goal. The drift identity (26), likelihood change (27) and treatment of tied rivals distinguish permanent failure, polynomial tails and exponential tails in this finite experiment. These conclusions apply to the stated posterior update. Retaining negative evidence, forgetting old decoys, limiting history length or learning the reference family changes the process. A general exact polynomial exponent in the multiple-tie case is left open.
