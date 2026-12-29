# Prior results and credit

## Where the question comes from

[Zhang, Yang and Başar, pp. 10–11](https://arxiv.org/pdf/1906.00729v1#page=10) prove results on nested updates. Their Theorem 5.2 uses a restricted initial maximizer, an inner minimization for the controller and projection on the maximizer side. The [closing discussion](https://arxiv.org/pdf/1906.00729v1#page=30) calls for analysis of GDA. Their [Algorithm 5](https://arxiv.org/pdf/1906.00729v1#page=52) includes the simultaneous Euclidean and natural formulas. Their [Algorithm 4](https://arxiv.org/pdf/1906.00729v1#page=51) also experiments with updating the controller first, using a block of controller steps before the disturbance update. FRL-626 supplies the global quantifiers. The manuscript considers one gradient evaluation per player, in either order or simultaneously. The catalogue shorthand about maximizing on the inside should be read with care when comparing with that specific theorem.

[Lin, Jin and Jordan](https://www.jmlr.org/papers/volume26/22-0863/22-0863.pdf#page=11) study two-timescale methods in structured minimax problems. The question here uses a common step, a stability domain and an infinite sum. The examples do not challenge guarantees for nested or separated updates.

## Previous instability examples

There is directly relevant work on zero-sum instability. [Zhang, Hu and Başar, §§3.1–3.2](https://proceedings.neurips.cc/paper_files/paper/2020/file/fb2e203234df6dee15934e448ee88971-Paper.pdf#page=5) show how greedy alternation in robust adversarial learning can destabilize linear quadratic systems. Example 3.6 even begins from a robustly stabilizing controller. It uses blocks of natural-gradient updates close to best responses. Their positive method uses two loops. Prior observations of instability, including with small steps, belong to this literature.

[Mazumdar et al.](https://arxiv.org/pdf/1907.03712#page=2) study the failure of convergence in general-sum linear quadratic games. See also [Thömmes et al.](https://arxiv.org/pdf/2612.18251#page=2) on general-sum policy gradient dynamics, and their [continuous-time work](https://arxiv.org/pdf/2612.16431#page=1). In the submission's main example the game is zero sum, both scalar players affect the state, the saddle is strict and the initial controller has strict disturbance attenuation. The proposed additional statement is an obstruction for every adaptive shared simultaneous step from a fixed start, with sharp finite gradient-time order and a contrasting exact recovery rule when the controller moves first.

## Polynomial approximation

The minimization in (6), interpolation at zero and the use of extremal Chebyshev nodes have long precedents in polynomial iteration theory. See [Carson, Liesen and Strakoš, §2](https://www.karlin.mff.cuni.cz/~strakos/download/2024_CarLieStr.pdf#page=7) and the Greenbaum result cited there on sharpness for a given spectrum. We make no originality claim for these spectral techniques. [Agarwal, Goel and Zhang](https://proceedings.mlr.press/v139/agarwal21a.html) study the stability of differently ordered Chebyshev step sizes for convex quadratic optimization. Here the order also specifies which player evaluates a new gradient within a round. The proposed application links the least required polynomial degree to repeated cubic losses of stability margin, including the change when an update order can be switched.

Searches covered same-step and alternating LQ games, stability of robust adversarial policy gradients, nonconvergence and polynomial residual bounds. They did not identify an earlier proof of the stated margin laws. The literature check is bounded. Priority remains unestablished and human review remains pending.
