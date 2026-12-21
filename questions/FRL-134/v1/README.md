# How hard is reaching a goal by pulling blocks that can fall?

FRL-134 · Revision 1 · Open question · Posed 8 Jun 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-134.html)

Planning › Puzzle planning · Deterministic grid reachability · Decision complexity

A player moving through a grid of falling blocks may pull one block or move without pulling. How does that choice affect the complexity of deciding whether the player can reach a target?

## Formulation

An explicitly given rectangular grid contains fixed and movable unit blocks, one player, and a target cell. A move steps one cell horizontally or vertically into an empty cell. If a movable block is immediately behind the player relative to the step, the player may pull it into the vacated cell. After each move, movable blocks fall downward under gravity. The player’s movement is unaffected by gravity. Fixed blocks occupy entire cells and the player can only pull movable blocks. Decide whether some finite legal sequence reaches the designated target cell. The number of moves and the final positions of the blocks are unrestricted.

$$
G\in\mathrm{NP}\qquad \forall L\in\mathrm{PSPACE},\quad L\le_p G
$$

Let G consist of boards on which the player can reach the target. Does either displayed statement hold? NP membership would give NP-completeness. PSPACE-hardness would give PSPACE-completeness.

## What the evidence establishes

- **Ani et al. · Dec 2020** · [Lemma 2.3, p. 5](<https://www.jstage.jst.go.jp/article/ipsjjip/28/0/28_929/_pdf#page=5>) — Reachability for this family is in PSPACE. A planner can store a current arrangement and a counter using polynomial space.
- **Ani et al. · Dec 2020** · [Theorem 4.1, p. 9](<https://www.jstage.jst.go.jp/article/ipsjjip/28/0/28_929/_pdf#page=9>) — Reachability with optional one-block pulls, fixed blocks and gravity is NP-hard.
- **Ani et al. · Dec 2020** · [Theorem 3.3 and Corollary 3.4, p. 8](<https://www.jstage.jst.go.jp/article/ipsjjip/28/0/28_929/_pdf#page=8>) — Optional pulling with gravity is PSPACE-complete when the player can pull up to two blocks in a line or when thin walls are allowed and the player can pull up to one block.
- **Ani et al. · May 2022** · [Section 5, p. 21](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol226-fun2022/LIPIcs.FUN.2022.3/LIPIcs.FUN.2022.3.pdf#page=21>) — BoxDude is PSPACE-complete under a different set of gravity rules in which the player pushes boxes horizontally.

Adding thin walls, making every possible pull compulsory, or requiring the blocks to finish at specified locations defines a different problem.

## Source

Joshua Ani, Sualeh Asif, Erik D. Demaine, Yevhenii Diomidov, Dylan Hendrickson, Jayson Lynch, Sarah Scheffler, Adam Suhl · [PSPACE-completeness of Pulling Blocks to Reach a Goal](<https://www.jstage.jst.go.jp/article/ipsjjip/28/0/28_929/_pdf#page=9>) · Journal of Information Processing 28 · Section 5, Question 1, p. 9.

[Original written question · June 2020 preprint, p. 16](<https://arxiv.org/pdf/2006.04337v1#page=16>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-134) · [All questions](../../../README.md)
