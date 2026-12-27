# FRL-767 · Oracle-efficient learning in factored MDPs

An exact auxiliary factored planner suffices for an episodic learner with variance-based leading order $H\sqrt{DK}$ up to logarithms containing the flat state and action counts. Here $D$ sums the transition parent-cell counts and $K$ is the episode count. The learner avoids enumerating flat states and can use Markov policies. In contrast, if logarithms are restricted to compact dimensions, the acyclic lower family shows an extra factor as large as $\sqrt{\min(W,d)}$, where $W$ is the largest factor alphabet and $d$ the number of factors. [Manuscript §§2–5](manuscript.md)

For unknown scopes, the upper bound charges errors to the candidate scope and cell used. Separate examples show a square-root cost in the number of candidate scopes and an obstruction to adapting to the smallest scope. The manuscript gives a finite-experiment minimax characterization for a specified graph or union and direct path lower bounds. Exact planning queries may have an exponentially small action gap. [Manuscript §§4, 6–8](manuscript.md)

The [formal scope](review/scope.md) identifies the checked components and the [exercise](exercise.md) works through the planning query. Human technical review is pending. Priority remains unestablished.
