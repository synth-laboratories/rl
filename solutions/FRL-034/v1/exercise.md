# Can a code hide an intervention?

An agent observes a finite Markov decision process at stationarity, with every state having positive probability. It uses independent draws of one shared stochastic encoder to maximize mutual information between codes $k$ steps apart. It can afford one symbol per state.

1. Why does this alphabet size make the raw endpoint information attainable?
2. Why is a forward row comparison alone insufficient to describe **all** maximizers?
3. The control criterion calls two states merged when their entire code laws agree. Why does a proof about sharing just one symbol settle the criterion?
4. Suppose the next-state probabilities under an action differ at destination $j$. Construct a state reward for which the two optimal action values differ.
5. **Change the experiment.** Keep the two fair, independent endpoint states of the coin example. Give the two encoder calls access to the same independent fair random bit. Can the resulting code information exceed the raw endpoint information? Identify the proof step that breaks.

## Answer key

1. A deterministic injection is invertible on its image, so both endpoints can be recovered from their own codes.
2. Equality of the density ratios must also hold when changing the second endpoint. The encoder used there is the very same map. Equal columns of the density ratio are equivalent to equal reverse transition rows.
3. Equal rows of a stochastic encoder share a positive symbol. Conversely any pair matching both lag tests can be merged exactly by one deterministic maximizing encoder while separating all other states. Existence of that encoder supplies the necessity direction.
4. Take $f=\mathbf1_{\{j\}}$ and $r=f-\gamma Mf$, where $Mf(i)$ is the largest one-step expectation of $f$ over actions. Then $Q^\star_r(i,a)=P_a(i,j)$.
5. Yes. Both calls can output the shared bit and ignore the states. The raw information is zero and the codes share one bit. Conditional independence fails, so the product of the two channel entries is no longer the conditional law of the code pair. This does not contradict the original result.
