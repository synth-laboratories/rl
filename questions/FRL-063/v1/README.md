# How much can occasional steering increase visits to a rare state?

FRL-063 · Revision 1 · Conjecture · Posed 3 Jun 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-063.html)

Exploration › Biased random walks · A fixed steering rule · Stationary probability

A walker can choose the next neighbor only on a small fraction of steps. Can one fixed rule make a rare target much more common in the long run?

## Formulation

Fix ε strictly between zero and one. On a finite connected simple undirected graph, a walker chooses a uniform neighbor unless an independent coin grants control with probability ε. A stationary controller then chooses a neighbor, possibly at random. Let p be the target’s stationary probability without control and q its stationary probability under the rule.

$$
q\ge p^{1-\varepsilon+\delta},\quad \delta\to 0\quad(p\to 0)
$$

Does every sequence of graphs and targets with p tending to zero admit such rules? Each rule may use the graph, target and ε.

## What the evidence establishes

- **Haslegrave et al. · 4 Aug 2021** · [Conjectures 4.1–4.2, p. 11](<https://arxiv.org/pdf/2006.02475v2#page=11>) — The authors distinguish this limit from an exact power guarantee at all target frequencies. The stronger statement fails.
- **Haslegrave et al. · 4 Aug 2021** · [Theorem 4.3, p. 11](<https://arxiv.org/pdf/2006.02475v2#page=11>) — The bound q ≥ p^(1−ε)/(16 t_mix) suffices when log t_mix is negligible compared with log(1/p). Mixing refers to the ordinary lazy walk at tolerance 1/4.

A strategy tailored to a fixed deadline may change with the time remaining. The conjecture concerns a single transition rule and its stationary law.

## Source

John Haslegrave, Thomas Sauerwald, John Sylvester · [Time Dependent Biased Random Walks](<https://arxiv.org/pdf/2006.02475v2#page=11>) · arXiv 2006.02475v2 · Conjecture 4.2, p. 11.

[Original formulation · 2020 preprint, p. 9](<https://arxiv.org/pdf/2006.02475v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-063) · [All questions](../../../README.md)
