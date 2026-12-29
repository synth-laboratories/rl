# Feature priming, screening and online loss

Reviewed on 29 December 2026. Human technical review is pending. Priority remains unestablished.

## The original problem

[Warmuth and Amid, §2 and Figure 1](https://proceedings.mlr.press/v195/warmuth23a/warmuth23a.pdf#page=2) describe three ways to prime a least-squares refit. The third uses the multivariate minimum-norm solution. The authors ask about competitive regret bounds and optimal priming, and suggest raising the scores to a power. In Figure 1 the labels average three sign columns. Each displayed loss averages over the whole data matrix. The online criterion in this catalogue instead tests each fit on a fresh example. The precise logarithmic and Gaussian formulations come from the catalogue. Gaussian inputs fall outside the bounded instance model. The paper discusses ridge in connection with noise.

## The adversarial answer

* [Xu, Fu, Zhang and Tao, Theorems 3 and 4](https://arxiv.org/pdf/2608.17573#page=4) give an interpolation obstruction and a single adversarial sequence with clipped loss of order at least $\min(T,d)$ for a coordinate target. Theorem 3 includes the zero-penalty identity in (12) under nuisance feasibility. The pairing used for clipping comes from their Lemma 2 and Theorem 3. The construction even defeats adaptive mixtures of the three classical rules. This covers the worst-case negative answer for the unpenalized two fits. The same paper studies much wider classes of priming methods.
* [Lemmas Q.1 and Q.2](https://arxiv.org/pdf/2608.17573#page=61) give the corresponding ridge identity and monotonicity. [Theorem E.2 and Corollary Q.7](https://arxiv.org/pdf/2608.17573#page=66) already give expected clipped loss at least $32T/81$ against randomized past-dependent ridge schedules on a paired Hadamard design for powers at least one, with $d$ of order $T^2$ at power one. Each random query is followed by its negative. Here **all** entries across all rows are independent. The penalty floor, the finite bound for each coordinate, and the limiting curve under this sampling law are the issues we investigate.
* [Section 7 of their paper](https://arxiv.org/pdf/2608.17573#page=12) credits [512 Lab](https://doi.org/10.5281/zenodo.25391101) with a positive diagonal implementation of entropy projection giving logarithmic regret and with sharper results for particular rules. This credit is based on that account. We could not independently inspect the cited Zenodo document. We make no claim to have settled optimal regret for general priming.

## Random designs and alternative refits

[Warmuth, Kotłowski, Jones and Amid, Appendix D.4 and Theorem 10](https://mwarmuth.bitbucket.io/pubs/C122.pdf#page=35) analyze least squares followed by a primed ridge fit with a tuned penalty for a noisy batch problem. This manuscript charges the loss after every noiseless prefix and also considers a penalty chosen from the history.

[Wang and Leng](https://arxiv.org/pdf/1506.01782#page=6) use the absolute high-dimensional least-squares projection scores for screening. [Fletcher, Rangan and Goyal](https://arxiv.org/pdf/0804.1839#page=5) analyze measurement requirements for recovering support, including by maximum correlation. We study accumulated prediction loss while information arrives. A procedure may make good predictions without identifying the entire support at a given length.

[Kaushik and coauthors](https://arxiv.org/pdf/2406.02769#page=3) analyze least-squares reweighting with sample splitting. [Work on linear recursive feature machines](https://arxiv.org/pdf/2610.09196#page=4) studies a regularized matrix update in multi-output regression. In the present question the same rows determine both the diagonal scales and the second fit. The proposed comparison takes the first fit's ranking as a constraint even on refits that use the full history.

The search covered priming, individual and mixed sparse online rules, maximum correlation, projection screening, iterative reweighting and recursive feature machines. The proposed refinements concern independent rows, including a finite bound for each fixed unit coordinate, the fixed-power transition, prediction under the ranking constraint, and a finer calculation for one Gaussian coordinate. The asymptotics use a fixed target and charge raw loss. The independent-sign obstruction also covers clipping.
