# Does side-view Sokoban with gravity have polynomial-size certificates?

FRL-185 · Revision 1 · Open question · Posed 3 Jul 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-185.html)

Planning › Puzzle planning · Side-view Sokoban · Decision complexity

In this side-view version of Sokoban, the player and boxes fall under gravity. Can every solvable level be certified using polynomial time and a polynomial-size witness?

## Formulation

An instance of BoxDuderino is an explicitly given rectangular side-view grid with fixed bricks, one player, and equally many movable boxes and marked target cells. The player walks horizontally, can climb onto an adjacent one-cell step with clearance, and can push a single adjacent box one cell horizontally into a vacant cell. The player and boxes fall vertically when unsupported. Boxes cannot be lifted or pulled. The boxes are interchangeable and the model has no rugs. A solution reaches a configuration with one box on each target at the same time. An exit, if marked, has no role in the goal. The size parameter is the length of the explicit grid encoding.

$$
L_{\rm BoxDuderino}\,\in\,\mathrm{NP}
$$

Is the language of solvable levels in NP? A polynomial bound on shortest solution lengths would suffice. The certificate can use another representation. The paper also asks whether the language is PSPACE-hard, which would give PSPACE-completeness.

## What the evidence establishes

- **Barr et al. · 3 Jul 2021** · [Theorem 2, p. 6](<https://www.cs.ucf.edu/courses/cot6410/Spring2022/SampleTopics/Games/CLAIMED_JesseChehal_BlackDudePuzzles.pdf#page=6>) — Solvability is in PSPACE for every version of the game considered in the paper, including BoxDuderino.
- **Barr et al. · 3 Jul 2021** · [Corollary 5, p. 9](<https://www.cs.ucf.edu/courses/cot6410/Spring2022/SampleTopics/Games/CLAIMED_JesseChehal_BlackDudePuzzles.pdf#page=9>) — BoxDuderino is NP-hard even without the extra rug mechanic used in the paper's intermediate construction.
- **Ani et al. · May 2022** · [Section 1, BoxDuderino comparison, and Section 5, p. 4](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol226-fun2022/LIPIcs.FUN.2022.3/LIPIcs.FUN.2022.3.pdf#page=4>) — With the same side-view push, fall and climb rules, the version whose goal is reaching the exit is PSPACE-complete. The paper leaves the storage objective open.
- **Culberson · 4 Apr 1997** · [Abstract and Section 1, p. 2](<https://www.sokoban.dk/wp-content/uploads/2016/02/Sokoban-is-PSPACE-complete.pdf#page=2>) — Ordinary top-down Sokoban with the same storage goal is PSPACE-complete.

Requiring the player to reach an exit gives BoxDude. Letting the player lift boxes also changes the decision problem.

## Source

Austin Barr, Calvin Chung, Aaron Williams · [Block Dude Puzzles are NP-Hard (and the Rugs Really Tie the Reductions Together)](<https://www.cs.ucf.edu/courses/cot6410/Spring2022/SampleTopics/Games/CLAIMED_JesseChehal_BlackDudePuzzles.pdf#page=12>) · CCCG 2021 author manuscript · Section 6, opening paragraph and second bullet, p. 12.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-185) · [All questions](../../../README.md)
