# Formal scope

## Two routes

`VaryingSizes.two_routes` concerns an arbitrary finite tree of randomized decisions. The long route has deterministic total cost $1/2$. Choosing the short one reveals a bit of mean $1/2+u$ or $1/2-u$. Each node can choose any probability for the short route and any continuation after each possible observation. The function `tries` computes expected short-route counts. The two displayed count expressions in the conclusion give expected regret against the respective optimal routes.

For any nonnegative constants $C,K$, the theorem supplies $0<u\le1/4$ with outside gap at least $1/4$ in the first world. For arbitrarily large integer $m$, at horizon $m^4$ every such tree violates the logarithmic bound $C\log(m^4)$ in the first world or the square-root bound $K m^2$ in the second. Here $m$ is a horizon parameter. The proof uses the one-observation cost and a recursive test of how often the long route is played. It works directly with the decision tree. Applying it to a loss-sequence guarantee and relating it to leading coefficients are interpretation steps in the manuscript.

## Simultaneous stochastic decision

`ordered_prices` takes a nonempty finite family of nonempty binary actions, and intervals for the costs. It selects rows by minimizing the tilted score in (8), then obtains one probability law that satisfies (7) for all ordered optima in the box. It indexes rows by coordinate, permitting repeated thresholds and an arbitrary feasible fallback at an empty face. Every true optimum has an appropriate nonempty face. The formal order threshold may lie anywhere above or at all inside means and strictly below all outside means.

`threshold_game` uses fractional challengers satisfying the two tests in (9). It proves the expected fee bound with the factor 16. For a finite list the proof minimizes squared positive violations over a compact simplex. A profitable descent direction would contradict minimality. The finite intersection property gives one play for all tests. The proof uses elementary finite averages and a positive-part inequality also used in FRL-646. The small network in `witness_cost` and `witness_forces` checks the first two exercise calculations, including the exclusion of every positive ferry probability.

## Remaining arguments

General action families in the impossibility argument, the use of the hybrid FTRL theorem, the dual characterization of prices, the LP implementation, statistical confidence and regret accounting, the correlated-path construction, and the full weighted FTPL calculation require the manuscript. Human review and priority are pending.
