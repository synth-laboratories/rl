# Can a walker find the nth smallest heap key with linear travel?

FRL-308 · Revision 1 · Open question · Posed 12 Oct 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-308.html)

Exploration › Local tree search · Explorable heap · Edge traversals

In a heap, few nodes may need inspection but moving between them can be costly. The authors ask whether the walker must sometimes travel farther than a constant times the requested rank, even with unrestricted memory.

## Formulation

A walker starts at the root of an infinite binary tree with a left and a right child at each node, and receives a positive integer n. The nodes carry distinct real keys, each child having a larger key than its parent. A node’s key is revealed on a visit. The walker can traverse one edge to a child or to its parent if it has one. The heap is fixed before the walker’s random draws. The walker may keep unrestricted memory and must terminate and return the exact nth smallest key with probability one on every input. Let C_A(T,n) count all edge traversals of algorithm A on heap T, including repetitions. Only travel is charged.

$$
\exists A\quad \sup_T \mathbb E[C_A(T,n)]=O(n)
$$

This is the linear-travel version of the authors’ question about a superlinear lower bound without a space limit. Is there a single algorithm whose expected travel is bounded by one constant times n on every admissible heap and positive rank n? The expectation is over the walker’s own randomness.

## What the evidence establishes

- **Borst et al. · 5 Nov 2024** · [Theorem 1, p. 7](<https://link.springer.com/content/pdf/10.1007/s10107-024-02145-5.pdf#page=7>) — The authors give a randomized algorithm with expected travel O(n log³ n) and O(log n) memory for keys fixed in advance.
- **Borst et al. · 5 Nov 2024** · [Theorem 6, p. 21](<https://link.springer.com/content/pdf/10.1007/s10107-024-02145-5.pdf#page=21>) — With at most g storage units, expected worst-case travel is at least a constant times n times the logarithm of n to base g+1. Storing one key or an O(log n)-bit integer costs one unit and the current position is free. This gives superlinear lower bounds under tight storage caps.
- **Karp et al. · Oct 1986** · [Section 1, Algorithm B guarantee, p. 2](<https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/KSW86/KSW86.pdf#page=2>) — The original search model on integer-key heaps had a Las Vegas algorithm with expected travel n exp(O(√log n)) and O(√log n) memory.

Allowing the walker to query arbitrary nodes without traversing edges gives the ordinary random-access heap-selection problem.

## Source

Sander Borst, Daniel Dadush, Sophie Huiberts, Danish Kashaev · [A nearly optimal randomized algorithm for explorable heap selection](<https://link.springer.com/content/pdf/10.1007/s10107-024-02145-5.pdf#page=3>) · Mathematical Programming 210 (2025) · Section 1, paragraph before Motivation, p. 3.

[Original formulation · October 2022 preprint, p. 2](<https://arxiv.org/pdf/2210.05982v1#page=2>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-308) · [All questions](../../../README.md)
