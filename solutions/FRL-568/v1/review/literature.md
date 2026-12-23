# Prior work check · FRL-568

[Perchet, Rigollet, Chassang and Snowberg, Theorem 2](https://www.sylvainchassang.org/assets/papers/batched_bandits.pdf#page=11) give a geometric schedule for two arms. [Esfandiari, Karbasi, Mehrabian and Mirrokni](https://arxiv.org/pdf/1910.04959v2#page=12) explicitly ask whether the improvement extends to more arms. Their [Algorithm 1 and Theorem 1](https://cdn.aaai.org/ojs/16901/16901-13-20395-1-2-20210518.pdf#page=4) already give the elimination method and an inverse-gap sum. This submission changes the growth ratio and uses cumulative targets with truncation. It also makes the confidence union independent of the total number of available arms.

[Gao, Han, Ren and Zhou](https://proceedings.neurips.cc/paper_files/paper/2019/file/20f07591c6fcb220ffe637cda29bb3f6-Paper.pdf#page=2) give minimax and minimum-gap results. A minimum-gap expression can overcharge an instance with one very close competitor and many easy arms. [Qiao and Wu](https://arxiv.org/pdf/2611.17500v1#page=4) study externally imposed batch lengths, where the learner cannot implement this schedule in general.

The result claims the requested upper bound with a uniform constant. It makes no claim that the grid or constant is optimal, or that every choice of parameters improves on the trivial regret cap.

The search through 23 December 2026 included preprints and public claims. We found no matching proof under all the stated conditions. This is a provisional literature assessment. Priority remains unverified.
