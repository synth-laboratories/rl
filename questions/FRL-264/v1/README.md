# Can choosing the less visited of two neighbors speed up grid coverage by an unbounded factor?

FRL-264 · Revision 1 · Conjecture · Posed Oct 2006 · [FrontierRL](https://frontierrltheory.com/questions/frl-264.html)

Exploration › Count-based exploration · Square torus · Expected cover time

A walker on a wraparound grid can sample two moves and prefer the destination it has visited fewer times. Avin and Krishnamachari conjectured that this simple rule would make full coverage progressively faster relative to ordinary random walking as the grid grows.

## Formulation

Take the L-by-L square torus with four nearest neighbors at each site. Start a single walker at the origin and count that visit. At each step sample two neighbors of the current site independently and uniformly with replacement. Move to the proposed site with fewer total visits and increment its count. Break ties uniformly among the proposals, following the later restatement of the rule. The cover time is the number of moves until every site has been visited. The comparison walk starts at the same site and chooses one uniformly sampled neighbor at every step. Expectations are over the walk randomness.

$$
\mathbb E[\tau_{\mathrm{count}}(L)] = o\!\left(L^2(\log L)^2\right)
$$

The question is whether the ratio of the two expected cover times tends to zero as L grows. The conference paper gives the order in terms of n = L² sites. Its general definition leaves tie-breaking arbitrary, and the displayed variant follows the uniform tie convention.

## What the evidence establishes

- **Dembo et al. · Sept 2004** · [Section 1.1, Theorem 1.1 and preceding paragraph, p. 2](<https://annals.math.princeton.edu/wp-content/uploads/annals-v160-n2-p02.pdf#page=2>) — For the ordinary walk on the same torus, the cover time divided by L squared times log squared L converges in probability to four over pi. Combined with Aldous’s concentration around the mean, this gives the asymptotic expected cover time.
- **Avin & Krishnamachari · 29 Sept 2007** · [Section 3, Lemma 1, p. 5](<https://tzin.bgu.ac.il/~avin/papers/prw_cn.pdf#page=5>) — On a complete graph with self-loops, the same two-choice rule asymptotically halves the expected cover time. This is a constant-factor gain under a geometry where any site can be proposed at each step.
- **Georgakopoulos et al. · 28 May 2021** · [Section 1.2, Theorem 1.3 and following paragraph, p. 3](<https://www.cambridge.org/core/services/aop-cambridge-core/content/view/6792931BB35F640A3DF2844D33BC8AF2/S0963548321000183a.pdf/the-power-of-two-choices-for-random-walks.pdf#page=3>) — A controller with the same two-neighbor proposals can cover the torus in expected time linear in the number of sites. Its strategy uses a route chosen from the full graph. The paper records the count-based conjecture separately.
- **Bukh & Dubroff · 18 May 2026** · [Discussion of Proposition 4 and Proposition 5, p. 3](<https://arxiv.org/pdf/2605.18712v1#page=3>) — A controller that can sometimes choose any neighbor achieves linear expected cover time on grids. The authors also identify the two-proposal visit-count rate as an open problem.

A map-based route or a rule that compares every neighboring site changes the information available when choosing a move.

## Source

Chen Avin, Bhaskar Krishnamachari · [The power of choice in random walks: An empirical study](<https://tzin.bgu.ac.il/~avin/papers/prw_cn.pdf#page=16>) · Computer Networks 52(1) · Section 8, Conjecture 1, p. 16.

[Original formulation · MSWiM 2006, p. 9](<https://anrg.usc.edu/www/papers/AvinKrishnamachari_Elsevier.pdf#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-264) · [All questions](../../../README.md)
