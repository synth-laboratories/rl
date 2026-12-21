# Can deeper minimax lookahead preserve infinitely many win probabilities?

FRL-253 · Revision 1 · Open question · Posed 20 Jun 2018 · [FrontierRL](https://frontierrltheory.com/questions/frl-253.html)

Planning › Random minimax trees · Alternating random game tree · Number of fixed points

Increasing the search depth changes the root win probability in a randomly branching game. Can a single branching law preserve infinitely many leaf win probabilities while changing others?

## Formulation

Draw a Galton–Watson tree cut off at even depth 2n. At every internal node the number of children has the same positive-integer distribution M and is independent of the other counts. There is no moment assumption. Each leaf independently takes value zero with probability x and one otherwise, independently of the tree. Back up minima at even levels and maxima at odd levels, with zero interpreted as a win for the first player. Put G(z)=E[z^M] and R(z)=1−G(z). The two-level backup is f=R∘R. If f fixes x, then the root has win probability x at every even depth under that leaf law.

$$
\exists\,\mathcal L(M):\quad f\not\equiv\mathrm{id},\qquad |\{x\in[0,1]:f(x)=x\}|=\infty
$$

Does a single offspring law give a nonidentity backup with infinitely many fixed points? The source notes that interior analyticity and pairing under R would force these points to accumulate at both endpoints.

## What the evidence establishes

- **Martin & Stasiński · 6 Dec 2019** · [Section 2, Figure 2.1, p. 6](<https://ora.ox.ac.uk/objects/uuid%3A36b8d532-627e-4e4a-8df5-422d58fb3dc1/files/m836206c3dcd9b848d762e42506d39607#page=6>) — A mixture of one-child and three-child nodes already gives examples with several isolated fixed points.
- **Martin & Stasiński · 6 Dec 2019** · [Theorem 1.2, continued on PDF p. 5, p. 4](<https://ora.ox.ac.uk/objects/uuid%3A36b8d532-627e-4e4a-8df5-422d58fb3dc1/files/m836206c3dcd9b848d762e42506d39607#page=4>) — For independent uniform terminal values and a nonidentity backup, the limiting law has atoms at exactly the fixed points unstable from at least one side. This identifies which fixed points matter for that limit.
- **Khan et al. · 21 Dec 2005** · [Section 1, Theorem 1 and preceding paragraph, p. 3](<https://luc.devroye.org/ECP-2005-1760.pdf#page=3>) — For constant branching, the backup has a single interior fixed point, and the scaled root value has a nondegenerate limit near the corresponding quantile.
- **Angel et al. · 12 May 2026** · [Theorem 1.4, with the model on p. 1, p. 2](<https://arxiv.org/pdf/2605.11539v1#page=2>) — A later model proves fixed-point properties for the payoff distribution on regular trees with independent edge rewards. Its path payoffs and distributional map differ from independent terminal Bernoulli draws.

The alternating recursion uses the same offspring law for both players and the same deterministic depth cutoff for every terminal payoff.

## Source

James B. Martin, Roman Stasiński · [Minimax functions on Galton-Watson trees](<https://ora.ox.ac.uk/objects/uuid%3A36b8d532-627e-4e4a-8df5-422d58fb3dc1/files/m836206c3dcd9b848d762e42506d39607#page=9>) · Combinatorics, Probability and Computing 29(3), accepted manuscript · Section 2.2, Question 5, p. 9.

[Original formulation · 2018 preprint, p. 9](<https://arxiv.org/pdf/1806.07838v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-253) · [All questions](../../../README.md)
