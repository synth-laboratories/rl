# The experiment and the proof boundary

At each episode start, the learner knows a class of normalized advantages and possible optimal start values. It sees the state at each grid time and receives either the episode return or sampled running rewards and a terminal payoff. It may hold an action for several grid intervals. The comparator can use continuous state feedback. These are restrictions on representation and information. Counting smooth parameters of the raw diffusion coefficients would allow the negative example in Section 7.

## The formal target

The Lean proof of the regret accounting starts after the concentration step. In a block of $m$ episodes the radius is $C\sqrt m+\epsilon m$. Divide the summed response by this radius and multiply the summed feature vector by $R$ divided by the radius. Divide parameters by $R$. The resulting linear score is the realized residual sum in units of the radius.

The hypotheses specify a trace of these tests. The true parameter and each later candidate pass earlier constraints. Each block followed by another block crosses the threshold under its own candidate. The selected parameters are within two of the truth after scaling. The energy budget holds coordinate by coordinate. The inequalities comparing the value gap with the observed residual, and bounding the excess over the threshold by the final episode, are inputs.

The target derives a bound on the number of blocks and on the sum of the gaps. It uses a finite matrix determinant argument. The formal elementary upper estimate uses a dimension factor in bounding a determinant by its entries. With $B=1+R^2F^2N$ and total dimension $D=d+1$ it suffices that $D\le B$ and $B^D\le2^K$. These follow from (7) for $D\le N$. For larger dimension the manuscript's trivial regret bound suffices. No assumption bounds the number of informative directions by the number of blocks or supplies the desired block count. For example one can take distinct coordinate tests on erroneous candidates, each optimistic about a different action and correct on all earlier actions.

Further finite calculations concern the grid and lower examples. The pointwise terms in these arguments have to be combined with analytic estimates in the paper.

## What remains in the manuscript

* Itô's formula, existence and verification of the continuous policy values, measurability of the choices, the simultaneous martingale event and the derivation of the trace from the algorithm.
* Construction and stability of the high-order grid rules, weak approximation under held actions, and the kernel extension.
* The Gaussian laws, changes of measure, coupling of entire observations, and the statistical lower bounds. For the change of clock the uncorrected off-index transitions coincide. With the bounded terminal payoff and drift correction, the paper uses a high-probability coupling event.
* All claims of matching expected orders and computational scope. The algorithm may require nonconvex optimization over the normalized class. At first order Section 6.2 permits growing time Lipschitz constants in the coefficients. The sampled-reward construction in Section 6.1 avoids this dependence.

The bounds leave open more efficient optimization, stronger sensors and uniform estimates as the physical horizon changes without fixed structural bounds. Priority is unestablished and human review is pending.
