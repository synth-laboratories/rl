# Sharp Characterization of Ordinal Trajectory-Ranking Equivalence in Finite Discounted MDPs

**Sharp five-part characterization.** Fix a finite Markov Decision Process (MDP) with nonempty finite state space $S$, nonempty finite action space $A$, nonempty initial-state support $S_0 \subseteq S$, total transition support $E \subseteq S \times A \times S$, and discount factor $\gamma \in (0, 1)$. Two deterministic bounded reward tables $R, R' : S \times A \times S \to \mathbb{R}$ induce the exact same weak order on all infinite feasible trajectories $\Xi$,
$$G_R(\xi) \le G_R(\zeta) \quad \Longleftrightarrow \quad G_{R'}(\xi) \le G_{R'}(\zeta) \qquad \text{for all feasible } \xi, \zeta \in \Xi,$$
**if and only if** their state-wise Graph-Directed Iterated Function Systems (GDIFS) of feasible returns are intertwined by a **Bellman conjugacy** (Theorem 1). Across the structural regimes of $(S_0, E, \gamma, R)$, this global functional characterization yields exact downstream affine/potential-shaping rigidity on interval strongly connected components (Theorem 3, Corollaries 3.1–3.4) and exact finite open polyhedral cones in finite-lookahead and $\gamma < 1/2$ tie-free regimes (Theorem 4). Conversely, for **every** $\gamma \in (0, 1)$, cardinal rigidity strictly reduces the open Infinite Target Discounted-Sum Problem (`TDS`) on an explicit deterministic MDP, and neither the equivalence relation $\equiv_{\mathrm{ord}} \subseteq \mathcal{R} \times \mathcal{R}$ nor the cardinal-rigidity locus is **semialgebraic**—even on strongly connected MDPs (Theorem 5)—proving that the dynamical GDIFS structure of Theorem 1 is mathematically unavoidable.

Every lemma, theorem, corollary, counterexample, and worked example in Sections 3–8 (including Lebesgue one-point interior differentiability of continuous monotone functions, the three-way sharp $\gamma = 1/3$ vs. $\gamma = 1/2$ thresholds, the four-way $\gamma < 1/2$ structural-stability equivalence, the exact `TDS` reduction, the measure-zero fractal rigid locus $\mathcal{Q}_\beta$, and literal multivariate non-semialgebraicity without external quantifier-elimination axioms) is formally verified in standalone Lean 4.24.0 + Mathlib (`Solution.lean`, 11 certified targets, standard axioms only); see [the correspondence audit](review/scope.md).

---

## 1. Exact Problem Statement

We resolve FRL-120 (Revision 1, Edition 2026.8), posed in Section 5.1 (first open direction after Theorem 3.11, p. 9; originally March 2022 preprint, Remark C.7, p. 21) of Joar Skalse, Matthew Farrugia-Roberts, Stuart Russell, Alessandro Abate, and Adam Gleave, *Invariance in Policy Optimisation and Partial Identifiability in Reward Learning* (ICML 2023, PMLR 202):

> Fix a finite MDP with a known initial-state support, a known transition support, and discount $\gamma$ in $(0, 1)$. A feasible trajectory starts in the initial support and follows an infinite sequence of transitions with positive kernel probability. Its return $G_R$ is the discounted sum of a bounded deterministic reward $R(s, a, s')$, which may depend on the successor state. If the model has terminal states, they are represented by absorbing states with zero subsequent reward. Keep the support and discount fixed and compare the weak order of all feasible trajectories under $R$ and $R'$, with every tie preserved:
> $$G_R(\xi) \le G_R(\zeta) \quad \Longleftrightarrow \quad G_{R'}(\xi) \le G_{R'}(\zeta) \qquad \text{for all feasible } \xi, \zeta.$$
> Give necessary and sufficient conditions in terms of the transition support, discount and reward tables for the two weak orders to agree. The data consist of the complete exact order.

---

## 2. Executive Summary of Main Results

1. **Exact Global Necessary & Sufficient Characterization (Lemma 4.1 & Theorem 1 — GDIFS Bellman Conjugacy):**
   On the feasible subgraph $(S_{\mathrm{feas}}, E_{\mathrm{feas}})$, the state-wise return sets $(K_s(R))_{s \in S_{\mathrm{feas}}}$ form the unique nonempty compact fixed point of the 1D GDIFS $K_s(R) = \bigcup_{e=(s,a,s') \in E_{\mathrm{feas}}} (R(e) + \gamma K_{s'}(R))$. Two reward tables satisfy $R \equiv_{\mathrm{ord}} R'$ **if and only if** there exist bounded maps $f_s : K_s(R) \to \mathbb{R}$ ($s \in S_{\mathrm{feas}}$) and a strictly increasing map $f : K(R) \to \mathbb{R}$ ($K(R) = \bigcup_{s_0 \in S_0} K_{s_0}(R)$) satisfying initial gluing $f|_{K_{s_0}(R)} = f_{s_0}$ and the **Bellman-conjugacy functional equation**
   $$f_s\big(R(e) + \gamma x\big) = R'(e) + \gamma f_{s'}(x) \qquad \forall e = (s, a, s') \in E_{\mathrm{feas}},\; \forall x \in K_{s'}(R).$$
   Whenever these exist, $f$ and all $f_s$ are unique and automatically strictly increasing homeomorphisms onto $K(R')$ and $K_s(R')$, while $R'$ is completely unconstrained on $(S \times A \times S) \setminus E_{\mathrm{feas}}$.

2. **Exact Conic Geometry & Indifference Subspace (Theorem 2):**
   Every equivalence class $[R]_{\equiv_{\mathrm{ord}}} \subseteq \mathbb{R}^{S \times A \times S}$ is a convex cone determined by sign-agreement on the compact occupancy-difference set $\mathcal{D} = \mathcal{M} - \mathcal{M}$ and invariant under the exact indifference subspace $V_0 = \mathcal{D}^\perp = [0]_{\equiv_{\mathrm{ord}}}$ consisting of $k$-initial potential shapings plus arbitrary perturbations on infeasible transitions $(S \times A \times S) \setminus E_{\mathrm{feas}}$ (with $\Phi(s_\bot) = 0$ at absorbing terminal states constrained to zero reward).

3. **Exact Rigidity & Structural Decomposition in the Interval-SCC Regime (Lemma 6.1, Theorem 3, & Corollaries 3.1–3.4):**
   - **Downstream Interval Rigidity (Theorem 3):** For any strongly connected component (SCC) $C$ of $(S_{\mathrm{feas}}, E_{\mathrm{feas}})$ whose internal return set $K_{u_0}^C(R)$ contains a non-degenerate interval $[a, b]$ ($a < b$)—for instance whenever some $u \in C$ has two cycles $C_1, C_2$ in $C$ with distinct cycle-repetition returns and $\gamma^{|C_1|} + \gamma^{|C_2|} \ge 1$ (Lemma 6.1)—**every** $R' \equiv_{\mathrm{ord}} R$ is rigidly constrained on the *entire downstream reachability cone* $\mathrm{Reach}(C)$ to
     $$R'(e) = c_C R(e) + \gamma \Phi(s') - \Phi(s) \qquad \forall e = (s, a, s') \in E_{\mathrm{feas}} \text{ with } s \in \mathrm{Reach}(C)$$
     for a unique $c_C > 0$ and unique $\Phi : \mathrm{Reach}(C) \to \mathbb{R}$.
   - **Exact Characterization for Single Interval-SCCs (Corollary 3.1):** When $S_{\mathrm{feas}} = \mathrm{Reach}(C)$, $R' \equiv_{\mathrm{ord}} R$ holds iff $R'(e) = c R(e) + \gamma \Phi(s') - \Phi(s)$ on $E_{\mathrm{feas}}$, $\Phi(s_1) = \Phi(s_2)$ whenever $K_{s_1}(R) \cap K_{s_2}(R) \neq \emptyset$, and exact open gap-margin bounds $\ell_{12} < (\Phi(s_2) - \Phi(s_1))/c < u_{12}$ hold whenever $K_{s_1}(R) \cap K_{s_2}(R) = \emptyset$. Even on a complete 2-state graph for every $\gamma \in (0, 1)$, successor-dependent rewards can separate $K_{s_1}(R)$ and $K_{s_2}(R)$, permitting non-constant $\Phi$ on $S_0$ (Counterexample 1).
   - **DAG-to-Terminal-SCC Decomposition (Corollary 3.2):** When every cycle lies in a terminal SCC and every terminal SCC is an interval-SCC or constant-return terminal SCC, $R' \equiv_{\mathrm{ord}} R$ reduces to independent positive scales per terminal interval-SCC plus strictly increasing piecewise-affine gluing of finitely many entry-path pieces (explaining both tree freedom and touching-interval slope kinks, Counterexample 2).
   - **Sharp Thresholds $\gamma = 1/3$ vs. $\gamma = 1/2$ (Corollaries 3.3–3.4):**
     - For **single-state MDPs ($|S| = 1$)**, full-$\mathcal{R}$ cardinal rigidity $[R]_{\equiv_{\mathrm{ord}}} = \mathbb{R}_{>0} R + V_0$ holds universally iff $\gamma \ge 1/3$.
     - For **complete-graph MDPs ($S_0 = S$, $E = S \times A \times S$)** within the successor-independent subspace $\mathcal{R}_{\mathrm{SI}}$, $[R]_{\equiv_{\mathrm{ord}}} \cap \mathcal{R}_{\mathrm{SI}} = \{ c R + k : c > 0, k \in \mathbb{R} \}$ holds universally iff $\gamma \ge 1/3$ (sharpening Skalse & Abate, UAI 2023, Theorem 2 from $1/2$ to $1/3$).
     - For **complete-graph MDPs with $|S| \ge 2$** and $R \in \mathcal{R}_{\mathrm{SI}}$ inside the **full successor-dependent space $\mathcal{R}$**, universal cardinal rigidity $[R]_{\equiv_{\mathrm{ord}}} = \mathbb{R}_{>0} R + V_0$ holds **iff $\gamma \ge 1/2$** (strictly failing for every $\gamma \in [1/3, 1/2)$ via non-constant potential shaping on $S_0$).
     - For **general multi-state SCCs**, **$\gamma = 1/2$ is sharp** for rigidity from two distinct-reward self-loops, proving that $\operatorname{int}(K_{u_0}^C(R)) \neq \emptyset$ in Theorem 3 cannot be weakened to $\operatorname{int}(K_{u_0}^C(R) - K_{u_0}^C(R)) \neq \emptyset$ (Counterexample 3).

4. **Exact Finite Polyhedral Cone Characterization for Finite-Lookahead & $\gamma < 1/2$ Tie-Free Regimes (Theorem 4):**
   Whenever $R$ has finite lookahead $D \in \mathbb{N}$ (which for $\gamma \in (0, 1/2)$ is **equivalent** to injectivity of $G_R$ on $\Xi$, **equivalent** to structural stability $R \in \operatorname{int}([R]_{\equiv_{\mathrm{ord}}})$, and **equivalent** to a uniform normalized margin), $[R]_{\equiv_{\mathrm{ord}}}$ is an **explicit finite open polyhedral cone** defined solely by finitely many strict linear inequalities $\langle R', d \rangle > 0$ between $(D + 1)$-prefix plus stationary-lasso trajectories. When $\Xi$ is finite, every $[R]_{\equiv_{\mathrm{ord}}}$ is an open face of the finite hyperplane arrangement $\mathcal{A}(\mathcal{M})$. Even on 1-state 3-action MDPs (e.g., $\gamma = 1/4$), this produces non-lexicographic finite-lookahead open cones such as $t' \in (1/9, 2/15)$ (Example 7.4).

5. **Exact Hardness & Impossibility of Finitary Algebraic Characterization for Every $\gamma \in (0, 1)$ (Theorem 5):**
   For **every** discount factor $\gamma \in (0, 1)$, choosing $L \ge 1$ with $\beta = \gamma^L < 1/2$ (resp. $< 1/7$):
   - On an explicit $(L + 2)$-state deterministic 2-action MDP with successor-independent rewards, testing cardinal rigidity ($[R_t]_{\equiv_{\mathrm{ord}}} = \mathbb{R}_{>0} R_t + V_0$) is **strictly equivalent** to the open Infinite Target Discounted-Sum Problem $t \in C_\beta$ (Boker, Henzinger, & Otop, LICS 2015; `arXiv:2511.22979`), and pairwise equivalence $R_{t_1} \equiv_{\mathrm{ord}} R_{t_2}$ ($t_1 \le t_2$) holds iff $t_1 = t_2$ or $[t_1, t_2] \cap C_\beta = \emptyset$.
   - On an explicit $L$-state **strongly connected** deterministic 3-action MDP with single initial state, the rigid locus in a 1-parameter slice $R_t$ is an infinite, closed-in-$(0, 1)$, Lebesgue-measure-zero fractal set $\mathcal{Q}_\beta$.
   - Consequently, for **every** $\gamma \in (0, 1)$, neither $\equiv_{\mathrm{ord}} \subseteq \mathcal{R} \times \mathcal{R}$ nor $\{ R \in \mathcal{R} : [R]_{\equiv_{\mathrm{ord}}} = \mathbb{R}_{>0} R + V_0 \}$ is **semialgebraic**: no finite Boolean combination of polynomial equations and inequalities, finite hyperplane arrangement, or finite list of algebraic transformation families can characterize $R \equiv_{\mathrm{ord}} R'$ in general.

---

## 3. Formal Setup and Notation

Fix:
- nonempty finite sets $S$ (states) and $A$ (actions),
- a nonempty initial-state support $S_0 \subseteq S$,
- a transition support $E \subseteq S \times A \times S$ satisfying the MDP totality condition $\forall s \in S,\; \forall a \in A,\; \exists s' \in S,\; (s, a, s') \in E$,
- a discount factor $\gamma \in (0, 1)$.

For an edge $e = (s, a, s') \in S \times A \times S$, write $\operatorname{src}(e) := s$ and $\operatorname{tgt}(e) := s'$.

**Definition 3.1 (Feasible trajectories and subgraph).**
1. For any state $s \in S$, the set of infinite feasible paths starting at $s$ is
   $$\Xi(s) := \Big\{ \eta : \mathbb{N} \to E \ \Big|\ \operatorname{src}(\eta(0)) = s \text{ and } \forall t \in \mathbb{N},\; \operatorname{tgt}(\eta(t)) = \operatorname{src}(\eta(t+1)) \Big\}.$$
   The set of all feasible trajectories is $\Xi := \bigcup_{s_0 \in S_0} \Xi(s_0)$.
2. Equipped with the subspace topology inherited from the product space $E^\mathbb{N}$ (where $E$ carries the discrete topology), each $\Xi(s)$ and $\Xi$ is a nonempty compact metrizable space (closed in compact $E^\mathbb{N}$, nonempty because every state has out-degree $\ge 1$).
3. The **feasible state set** $S_{\mathrm{feas}} \subseteq S$ is the set of states reachable from $S_0$ by a finite directed path in $(S, E)$ (including length-$0$ paths, so $S_0 \subseteq S_{\mathrm{feas}}$). The **feasible transition set** is $E_{\mathrm{feas}} := \{ e \in E : \operatorname{src}(e) \in S_{\mathrm{feas}} \}$. Equivalently, $S_{\mathrm{feas}}$ and $E_{\mathrm{feas}}$ are the exact sets of states and transitions occurring along at least one $\xi \in \Xi$.

**Definition 3.2 (Returns, occupancy vectors, and ordinal equivalence).**
Let $\mathcal{R} := \mathbb{R}^{S \times A \times S}$ be the finite-dimensional space of deterministic reward tables (automatically bounded since $S, A$ are finite), and let $\mathcal{R}_{\mathrm{SI}} := \{ R \in \mathcal{R} : \forall s, a, s', s'',\; R(s, a, s') = R(s, a, s'') \}$ denote the subspace of successor-independent reward tables.
1. For $R \in \mathcal{R}$ and any infinite path $\eta \in \Xi(s)$, its discounted return is
   $$G_R(\eta) := \sum_{t=0}^\infty \gamma^t R(\eta(t)).$$
   For a finite feasible path $\pi = (e_0, \dots, e_{k-1})$ of length $|\pi| = k \ge 1$ (with $\operatorname{tgt}(e_t) = \operatorname{src}(e_{t+1})$), write $\operatorname{end}(\pi) := \operatorname{tgt}(e_{k-1})$ for its final vertex, $G_R(\pi) := \sum_{t=0}^{k-1} \gamma^t R(e_t)$, and $T_\pi^R(x) := G_R(\pi) + \gamma^k x$ (abbreviated $T_e^R(x) = R(e) + \gamma x$ for a single edge $e$). For the length-$0$ empty path $\pi$ based at $s$, put $\operatorname{end}(\pi) := s$, $G_R(\pi) := 0$, and $T_\pi^R(x) := x$.
2. For any state $s \in S_{\mathrm{feas}}$ and any infinite path $\eta \in \Xi(s)$, define the **discounted transition-occupancy vector** $\mu(\eta) \in \mathbb{R}^{S \times A \times S}$ coordinatewise by
   $$\mu(\eta)_e := \sum_{t=0}^\infty \gamma^t \mathbf{1}\{\eta(t) = e\}, \qquad e \in S \times A \times S.$$
   Then $G_R(\eta) = \langle R, \mu(\eta) \rangle$ for all $R \in \mathcal{R}$ and $\eta \in \Xi(s)$. Write $\mathcal{M} := \mu(\Xi)$ and $\mathcal{D} := \mathcal{M} - \mathcal{M} = \{ \mu(\xi) - \mu(\zeta) : \xi, \zeta \in \Xi \}$.
3. Two reward tables $R, R' \in \mathcal{R}$ are **trajectory-order equivalent**, written $R \equiv_{\mathrm{ord}} R'$, if
   $$\forall \xi, \zeta \in \Xi, \qquad G_R(\xi) \le G_R(\zeta) \iff G_{R'}(\xi) \le G_{R'}(\zeta).$$
   Denote the equivalence class of $R$ by $[R]_{\equiv_{\mathrm{ord}}} := \{ R' \in \mathcal{R} : R' \equiv_{\mathrm{ord}} R \}$.

**Remark 3.3 (Continuity and terminal absorbing states).**
For every $R \in \mathcal{R}$, the map $G_R : \Xi(s) \to \mathbb{R}$ is continuous: if $\eta, \eta'$ agree on steps $0, \dots, N-1$, then $|G_R(\eta) - G_R(\eta')| \le \frac{2 \|R\|_\infty}{1-\gamma} \gamma^N$. Likewise $\mu : \Xi \to \mathcal{R}$ is continuous, so $\mathcal{M}$ and $\mathcal{D}$ are compact subsets of $\mathcal{R}$. If a state $s_\bot \in S_{\mathrm{feas}}$ represents a terminal state (i.e., every feasible edge leaving $s_\bot$ returns to $s_\bot$, and rewards lie in $\mathcal{R}_{\mathrm{term}} := \{ R \in \mathcal{R} : \forall e \in E_{\mathrm{feas}},\; \operatorname{src}(e) = s_\bot \implies R(e) = 0 \}$), then $K_{s_\bot}(R) = \{0\}$; in every potential-shaping representation $R'(e) = c R(e) + \gamma \Phi(\operatorname{tgt}(e)) - \Phi(\operatorname{src}(e))$ on $E_{\mathrm{feas}}$, enforcing $R, R' \in \mathcal{R}_{\mathrm{term}}$ forces $(\gamma - 1)\Phi(s_\bot) = 0$, hence $\Phi(s_\bot) = 0$. (When $|A| \ge 2$ and rewards are restricted to $\mathcal{R}_{\mathrm{term}}$, trajectories differing only in actions taken after reaching $s_\bot$ tie identically; to apply Theorem 4(3)'s injectivity criterion inside $\mathcal{R}_{\mathrm{term}}$, one collapses duplicate zero-reward self-loops at $s_\bot$ to a single absorbing transition.)

---

## 4. Theorem 1: Exact Global GDIFS Bellman-Conjugacy Characterization

Let $\mathcal{K}(\mathbb{R})$ be the space of nonempty compact subsets of $\mathbb{R}$ with the Hausdorff metric $d_H$, and endow $\mathcal{K}(\mathbb{R})^{S_{\mathrm{feas}}}$ with the complete metric $d_\infty((A_s), (B_s)) := \max_{s \in S_{\mathrm{feas}}} d_H(A_s, B_s)$ (following the graph-directed IFS formalism of Mauldin & Williams, *Trans. AMS* 1988).

**Lemma 4.1 (GDIFS Fixed-Point Characterization of Return Sets).**
For any $R \in \mathcal{R}$, define the return sets $K_s(R) := G_R(\Xi(s))$ for $s \in S_{\mathrm{feas}}$, and $K(R) := G_R(\Xi) = \bigcup_{s_0 \in S_0} K_{s_0}(R)$. Then the tuple $(K_s(R))_{s \in S_{\mathrm{feas}}}$ is the **unique** fixed point in $\mathcal{K}(\mathbb{R})^{S_{\mathrm{feas}}}$ of the $\gamma$-contractive Bellman set operator $\mathcal{T}_R$:
$$(\mathcal{T}_R(A))_s := \bigcup_{e = (s, a, s') \in E_{\mathrm{feas}}} \big( R(e) + \gamma A_{s'} \big), \qquad s \in S_{\mathrm{feas}}.$$

*Proof.*
Since $\Xi(s)$ is nonempty and compact and $G_R$ is continuous, each $K_s(R)$ belongs to $\mathcal{K}(\mathbb{R})$. Because every $s \in S_{\mathrm{feas}}$ has at least one outgoing edge in $E_{\mathrm{feas}}$ and $\Xi(s) = \bigcup_{e=(s,a,s') \in E_{\mathrm{feas}}} \{ e \cdot \eta' : \eta' \in \Xi(s') \}$, applying $G_R$ yields $K_s(R) = \bigcup_{e=(s,a,s') \in E_{\mathrm{feas}}} (R(e) + \gamma K_{s'}(R)) = (\mathcal{T}_R(K(R)))_s$.
For contraction: for any $A, B \in \mathcal{K}(\mathbb{R})^{S_{\mathrm{feas}}}$ and $s \in S_{\mathrm{feas}}$, standard properties of Hausdorff distance under finite unions and similarities give
$$d_H\big((\mathcal{T}_R(A))_s, (\mathcal{T}_R(B))_s\big) \le \max_{e=(s,a,s') \in E_{\mathrm{feas}}} d_H\big(R(e) + \gamma A_{s'}, R(e) + \gamma B_{s'}\big) = \gamma \max_{e=(s,a,s') \in E_{\mathrm{feas}}} d_H(A_{s'}, B_{s'}) \le \gamma d_\infty(A, B).$$
Taking the maximum over $s \in S_{\mathrm{feas}}$ shows $d_\infty(\mathcal{T}_R(A), \mathcal{T}_R(B)) \le \gamma d_\infty(A, B)$ with $\gamma \in (0, 1)$. For any fixed point $X \in \mathcal{K}(\mathbb{R})^{S_{\mathrm{feas}}}$, $d_\infty(X, K(R)) \le \gamma d_\infty(X, K(R))$ forces $d_\infty(X, K(R)) = 0$, hence $X_s = K_s(R)$ for all $s \in S_{\mathrm{feas}}$ since closed bounded sets at Hausdorff distance $0$ coincide. $\blacksquare$

**Theorem 1 (Exact GDIFS Bellman-Conjugacy Characterization).**
Let $R, R' \in \mathcal{R}$. Then $R \equiv_{\mathrm{ord}} R'$ **if and only if** there exist bounded functions $f_s : K_s(R) \to \mathbb{R}$ ($s \in S_{\mathrm{feas}}$) and a strictly increasing function $f : K(R) \to \mathbb{R}$ such that:
1. **(Initial gluing)** $f|_{K_{s_0}(R)} = f_{s_0}$ for every $s_0 \in S_0$; and
2. **(Bellman conjugacy)** For every feasible transition $e = (s, a, s') \in E_{\mathrm{feas}}$ and every $x \in K_{s'}(R)$,
   $$f_s\big(R(e) + \gamma x\big) = R'(e) + \gamma f_{s'}(x).$$

Moreover, whenever (1)–(2) hold, $f$ and every $f_s$ ($s \in S_{\mathrm{feas}}$) are **unique** and are automatically **strictly increasing homeomorphisms** $f : K(R) \to K(R')$ and $f_s : K_s(R) \to K_s(R')$, satisfying $f_s(G_R(\eta)) = G_{R'}(\eta)$ for all $\eta \in \Xi(s)$ and $f(G_R(\xi)) = G_{R'}(\xi)$ for all $\xi \in \Xi$. The values of $R'$ on $(S \times A \times S) \setminus E_{\mathrm{feas}}$ are completely unconstrained.

*Proof.*
**($\Rightarrow$ Necessity).** Assume $R \equiv_{\mathrm{ord}} R'$. For any $\xi, \zeta \in \Xi$, $G_R(\xi) = G_R(\zeta)$ iff $G_R(\xi) \le G_R(\zeta)$ and $G_R(\zeta) \le G_R(\xi)$, iff $G_{R'}(\xi) \le G_{R'}(\zeta)$ and $G_{R'}(\zeta) \le G_{R'}(\xi)$, iff $G_{R'}(\xi) = G_{R'}(\zeta)$. Thus there is a unique well-defined strictly increasing surjection $f : K(R) \to K(R')$ satisfying $f(G_R(\xi)) = G_{R'}(\xi)$ for all $\xi \in \Xi$.

Fix any $s \in S_{\mathrm{feas}}$ and choose a finite feasible path $\alpha$ from some $s_0 \in S_0$ to $s$, of length $k = |\alpha|$. For any $\eta_1, \eta_2 \in \Xi(s)$, the concatenations $\alpha \cdot \eta_1, \alpha \cdot \eta_2$ lie in $\Xi$, and
$$G_R(\alpha \cdot \eta_1) - G_R(\alpha \cdot \eta_2) = \gamma^k \big(G_R(\eta_1) - G_R(\eta_2)\big), \qquad G_{R'}(\alpha \cdot \eta_1) - G_{R'}(\alpha \cdot \eta_2) = \gamma^k \big(G_{R'}(\eta_1) - G_{R'}(\eta_2)\big).$$
Since $\gamma^k > 0$, we obtain
$$\forall \eta_1, \eta_2 \in \Xi(s), \qquad G_R(\eta_1) \le G_R(\eta_2) \iff G_{R'}(\eta_1) \le G_{R'}(\eta_2). \tag{4.1}$$
Hence there is a unique well-defined strictly increasing bijection $f_s : K_s(R) \to K_s(R')$ such that $f_s(G_R(\eta)) = G_{R'}(\eta)$ for all $\eta \in \Xi(s)$. Since $K_s(R')$ is compact, $f_s$ is bounded on $K_s(R)$. For every $s_0 \in S_0$ and $\eta \in \Xi(s_0) \subseteq \Xi$, $f(G_R(\eta)) = G_{R'}(\eta) = f_{s_0}(G_R(\eta))$, proving condition 1. For every $e = (s, a, s') \in E_{\mathrm{feas}}$ and $x \in K_{s'}(R)$, write $x = G_R(\eta')$ for some $\eta' \in \Xi(s')$; then $e \cdot \eta' \in \Xi(s)$, so
$$f_s(R(e) + \gamma x) = f_s(G_R(e \cdot \eta')) = G_{R'}(e \cdot \eta') = R'(e) + \gamma G_{R'}(\eta') = R'(e) + \gamma f_{s'}(x),$$
proving condition 2.

**($\Leftarrow$ Sufficiency and uniqueness/homeomorphism).** Suppose bounded maps $f_s : K_s(R) \to \mathbb{R}$ ($s \in S_{\mathrm{feas}}$) and a strictly increasing map $f : K(R) \to \mathbb{R}$ satisfy conditions 1 and 2. Let $B := \max_{u \in S_{\mathrm{feas}}} \sup_{x \in K_u(R)} |f_u(x)| < \infty$. Fix $s \in S_{\mathrm{feas}}$ and any $\eta = (e_0, e_1, \dots) \in \Xi(s)$ with $e_t = (s_t, a_t, s_{t+1})$ ($s_0 = s$). Writing $\eta_{\ge t} := (e_t, e_{t+1}, \dots) \in \Xi(s_t)$, induction on $T \ge 0$ using condition 2 yields
$$f_s(G_R(\eta)) = \sum_{t=0}^{T-1} \gamma^t R'(e_t) + \gamma^T f_{s_T}\big(G_R(\eta_{\ge T})\big).$$
Since $|\gamma^T f_{s_T}(G_R(\eta_{\ge T}))| \le B \gamma^T \to 0$ as $T \to \infty$, taking $T \to \infty$ gives
$$f_s(G_R(\eta)) = \sum_{t=0}^\infty \gamma^t R'(e_t) = G_{R'}(\eta) \qquad \forall s \in S_{\mathrm{feas}},\; \forall \eta \in \Xi(s). \tag{4.2}$$
In particular, $f_s$ is uniquely determined and maps $K_s(R)$ onto $K_s(R')$. For any $\xi \in \Xi$ starting at $s_0 \in S_0$, condition 1 and (4.2) give $f(G_R(\xi)) = f_{s_0}(G_R(\xi)) = G_{R'}(\xi)$. Since $f$ is strictly increasing on $K(R)$, for all $\xi, \zeta \in \Xi$:
$$G_R(\xi) \le G_R(\zeta) \iff f(G_R(\xi)) \le f(G_R(\zeta)) \iff G_{R'}(\xi) \le G_{R'}(\zeta),$$
so $R \equiv_{\mathrm{ord}} R'$. By (4.1), every $f_s$ is then a strictly increasing bijection $K_s(R) \to K_s(R')$.

Finally, for any closed subset $F \subseteq K_s(R')$, its preimage $G_{R'}^{-1}(F)$ is closed in the compact space $\Xi(s)$ by continuity of $G_{R'}$, hence compact. Because $f_s \circ G_R = G_{R'}$ and $G_R$ is surjective onto $K_s(R)$, $f_s^{-1}(F) = G_R(G_{R'}^{-1}(F))$ is the continuous image of a compact set, hence compact and therefore closed in $K_s(R)$. Thus $f_s$ is continuous; as a continuous bijection from compact $K_s(R)$ to Hausdorff $K_s(R')$, $f_s$ is a homeomorphism (and identically for $f$). Invariance on $(S \times A \times S) \setminus E_{\mathrm{feas}}$ is immediate because $G_{R'}(\xi)$ evaluates $R'$ only along edges in $E_{\mathrm{feas}}$. $\blacksquare$

---

## 5. Theorem 2: Conic Geometry and Exact Indifference Subspace

Define $\operatorname{sign}(x) := 1$ if $x > 0$, $-1$ if $x < 0$, and $0$ if $x = 0$.

**Theorem 2 (Convex Cone Structure and Indifference Subspace).**
1. For all $R, R' \in \mathcal{R}$,
   $$R \equiv_{\mathrm{ord}} R' \iff \forall d \in \mathcal{D},\quad \operatorname{sign}\langle R', d \rangle = \operatorname{sign}\langle R, d \rangle.$$
2. Every equivalence class $[R]_{\equiv_{\mathrm{ord}}}$ is a convex cone in $\mathcal{R}$ (closed under positive scalar multiplication and nonempty finite addition, i.e., positive linear combinations).
3. The orthogonal complement $V_0 := \mathcal{D}^\perp = \{ \Delta R \in \mathcal{R} : \langle \Delta R, d \rangle = 0\; \forall d \in \mathcal{D} \}$ coincides with $[0]_{\equiv_{\mathrm{ord}}}$ and equals exactly
   $$V_0 = \Big\{ \Delta R \in \mathcal{R} \ \Big|\ \exists \Phi : S \to \mathbb{R},\; \exists k \in \mathbb{R} \text{ s.t. } \Phi|_{S_0} \equiv k \text{ and } \forall (s, a, s') \in E_{\mathrm{feas}},\; \Delta R(s, a, s') = \gamma \Phi(s') - \Phi(s) \Big\}.$$
4. For every $R \in \mathcal{R}$, $[R]_{\equiv_{\mathrm{ord}}}$ is invariant under translation by $V_0$ and positive scaling: $\mathbb{R}_{>0} R + V_0 \subseteq [R]_{\equiv_{\mathrm{ord}}}$.

*Proof.*
(1) Since $\mathcal{D} = \{\mu(\xi) - \mu(\zeta) : \xi, \zeta \in \Xi\}$ is symmetric ($\mathcal{D} = -\mathcal{D}$) and $\langle R, \mu(\xi) - \mu(\zeta) \rangle = G_R(\xi) - G_R(\zeta)$, agreement of weak orders is equivalent to sign agreement on $\mathcal{D}$.
(2) If $\operatorname{sign}\langle R_1, d \rangle = \operatorname{sign}\langle R_2, d \rangle = \operatorname{sign}\langle R, d \rangle$ for all $d \in \mathcal{D}$ and $\lambda_1, \lambda_2 > 0$, then $\operatorname{sign}\langle \lambda_1 R_1 + \lambda_2 R_2, d \rangle = \operatorname{sign}(\lambda_1 \langle R_1, d \rangle + \lambda_2 \langle R_2, d \rangle) = \operatorname{sign}\langle R, d \rangle$.
(3) Suppose $\Delta R$ has the stated potential form with $\Phi|_{S_0} \equiv k$. For any $\xi = (e_0, e_1, \dots) \in \Xi$ with $e_t = (s_t, a_t, s_{t+1}) \in E_{\mathrm{feas}}$,
$$G_{\Delta R}(\xi) = \lim_{T \to \infty} \sum_{t=0}^{T-1} \gamma^t (\gamma \Phi(s_{t+1}) - \Phi(s_t)) = \lim_{T \to \infty} (\gamma^T \Phi(s_T) - \Phi(s_0)) = -\Phi(s_0) = -k,$$
since $\Phi$ is bounded on finite $S$ and $\gamma \in (0, 1)$. Thus $\langle \Delta R, \mu(\xi) - \mu(\zeta) \rangle = (-k) - (-k) = 0$ for all $\xi, \zeta \in \Xi$, so $\Delta R \in \mathcal{D}^\perp$.

Conversely, suppose $\Delta R \in \mathcal{D}^\perp$. Then $G_{\Delta R}(\xi) = c$ is a constant independent of $\xi \in \Xi$. For any $s \in S_{\mathrm{feas}}$, pick a feasible finite path $\alpha$ from some $s_0 \in S_0$ to $s$. For any $\eta_1, \eta_2 \in \Xi(s)$, $c = G_{\Delta R}(\alpha \cdot \eta_1) = G_{\Delta R}(\alpha) + \gamma^{|\alpha|} G_{\Delta R}(\eta_1)$ and identically for $\eta_2$, so $G_{\Delta R}(\eta_1) = G_{\Delta R}(\eta_2)$. Define $\Phi(s) := -G_{\Delta R}(\eta)$ for any $\eta \in \Xi(s)$ when $s \in S_{\mathrm{feas}}$, and $\Phi(s) := 0$ when $s \notin S_{\mathrm{feas}}$. Then for every $s_0 \in S_0$, $\Phi(s_0) = -c$ (constant on $S_0$), and for every $e = (s, a, s') \in E_{\mathrm{feas}}$ and $\eta' \in \Xi(s')$,
$$-\Phi(s) = G_{\Delta R}(e \cdot \eta') = \Delta R(e) + \gamma G_{\Delta R}(\eta') = \Delta R(e) - \gamma \Phi(s') \implies \Delta R(e) = \gamma \Phi(s') - \Phi(s).$$
(4) Follows immediately from (1)–(3) since $\langle c R + \Delta R, d \rangle = c \langle R, d \rangle$ for $c > 0$ and $\Delta R \in V_0$. $\blacksquare$

Comparing expected returns over all trajectory lotteries $\Delta(\Xi)$ compares linear functionals on $\operatorname{conv}(\mathcal{M})$, for which $[R] = \mathbb{R}_{>0} R + V_0$ always holds (Skalse et al., ICML 2023, Theorems 3.9 and 3.11). We say $R \in \mathcal{R}$ is **cardinally rigid** on $\Xi$ when $[R]_{\equiv_{\mathrm{ord}}} = \mathbb{R}_{>0} R + V_0$.

---

## 6. Theorem 3: Downstream Interval Rigidity and Sharp Thresholds

Let $C \subseteq S_{\mathrm{feas}}$ be a strongly connected component (SCC) of the feasible directed multigraph $(S_{\mathrm{feas}}, E_{\mathrm{feas}})$ with internal edge set $E(C) := \{ e \in E_{\mathrm{feas}} : \operatorname{src}(e) \in C \text{ and } \operatorname{tgt}(e) \in C \}$. For each $u \in C$, let $\Xi_C(u)$ be the set of infinite paths starting at $u$ using only edges in $E(C)$, and let $K_u^C(R) := G_R(\Xi_C(u)) \subseteq K_u(R)$. Denote by $\mathrm{Reach}(C) \subseteq S_{\mathrm{feas}}$ the set of all states reachable from $C$ via directed paths in $(S_{\mathrm{feas}}, E_{\mathrm{feas}})$ (so $C \subseteq \mathrm{Reach}(C)$).

We call $C$ an **interval-SCC for $R$** if there exists $u_0 \in C$ such that $K_{u_0}^C(R)$ contains a non-degenerate closed interval $[a, b]$ with $a < b$.

**Lemma 6.1 (Explicit Cycle-Covering Criterion for Interval-SCCs).**
Suppose some $u \in C$ admits $r \ge 1$ directed cycles $C_1, \dots, C_r$ in $E(C)$ based at $u$, of lengths $L_1, \dots, L_r \ge 1$, and $a < b$ such that
$$[a, b] \subseteq \bigcup_{i=1}^r T_{C_i}^R([a, b]).$$
Then $[a, b] \subseteq K_u^C(R)$ and $C$ is an interval-SCC for $R$. In particular, this holds whenever $u$ has two cycles $C_1, C_2$ in $E(C)$ with distinct cycle-repetition returns $x_i := \frac{G_R(C_i)}{1 - \gamma^{L_i}}$ ($x_1 \neq x_2$) and
$$\gamma^{L_1} + \gamma^{L_2} \ge 1.$$

*Proof.*
Fix any $y_0 \in [a, b]$. By the covering assumption, inductively pick $i_k \in \{1, \dots, r\}$ and $y_{k+1} \in [a, b]$ such that $y_k = T_{C_{i_k}}^R(y_{k+1}) = G_R(C_{i_k}) + \gamma^{L_{i_k}} y_{k+1}$. Concatenating the cycles $C_{i_0} C_{i_1} \cdots$ produces an infinite path $\eta \in \Xi_C(u)$; after $N$ concatenated cycles of total length $S_N := \sum_{k=0}^{N-1} L_{i_k} \ge N$, $y_0 - G_R(\eta) = \gamma^{S_N}(y_N - G_R(\eta_{\ge S_N})) \to 0$ as $N \to \infty$, since $y_N \in [a, b]$ and $G_R(\eta_{\ge S_N})$ are uniformly bounded. Hence $y_0 = G_R(\eta) \in K_u^C(R)$. For $r = 2$ with $x_1 < x_2$, setting $I := [x_1, x_2]$ gives $T_{C_1}^R(I) = [x_1, x_1 + \gamma^{L_1}(x_2 - x_1)]$ and $T_{C_2}^R(I) = [x_2 - \gamma^{L_2}(x_2 - x_1), x_2]$, which cover $I$ iff $x_1 + \gamma^{L_1}(x_2 - x_1) \ge x_2 - \gamma^{L_2}(x_2 - x_1) \iff \gamma^{L_1} + \gamma^{L_2} \ge 1$. $\blacksquare$

**Theorem 3 (Downstream Interval Rigidity Theorem).**
Let $C \subseteq S_{\mathrm{feas}}$ be an interval-SCC for $R$, and let $R' \equiv_{\mathrm{ord}} R$. Then there exist a **unique** positive constant $c_C > 0$ and a **unique** potential function $\Phi : \mathrm{Reach}(C) \to \mathbb{R}$ such that:
1. For every $s \in \mathrm{Reach}(C)$ and every $x \in K_s(R)$, the Bellman-conjugacy map from Theorem 1 satisfies
   $$f_s(x) = c_C x - \Phi(s)$$
   (equivalently, $G_{R'}(\eta) = c_C G_R(\eta) - \Phi(s)$ for all $\eta \in \Xi(s)$);
2. For every feasible transition $e = (s, a, s') \in E_{\mathrm{feas}}$ with $s \in \mathrm{Reach}(C)$,
   $$R'(e) = c_C R(e) + \gamma \Phi(s') - \Phi(s).$$

Moreover, $(c_C, \Phi|_{\mathrm{Reach}(C)})$ is already uniquely determined by condition (2) alone.

*Proof.*
By hypothesis, there exist $u_0 \in C$ and $a < b$ such that $[a, b] \subseteq K_{u_0}^C(R) \subseteq K_{u_0}(R)$. Let $\{f_s\}_{s \in S_{\mathrm{feas}}}$ be the strictly increasing homeomorphisms from Theorem 1.

**Step 1 (Differentiability at one interior point).**
Since $f_{u_0}$ is strictly increasing and continuous on $K_{u_0}(R)$, its restriction $f_{u_0}|_{[a, b]}$ is continuous and monotone on $[a, b]$. By Lebesgue's differentiation theorem for monotone functions (equivalently, decomposing the associated Stieltjes measure into its absolutely continuous and singular parts via Radon–Nikodym and Besicovitch/Vitali differentiation), $f_{u_0}|_{[a, b]}$ is differentiable at Lebesgue-almost every point of $(a, b)$. Since $\lambda((a, b)) = b - a > 0$, there exists an interior point $y \in (a, b)$ at which $f_{u_0}$ is differentiable, with finite derivative $c_C := f'_{u_0}(y) \in [0, \infty)$.

**Step 2 (Recurrent zoom along a coding trajectory in $C$).**
Since $y \in (a, b) \subseteq K_{u_0}^C(R)$, choose an infinite path $\eta = (e_0, e_1, \dots) \in \Xi_C(u_0)$ with $G_R(\eta) = y$. Since $C$ is finite, by the pigeonhole principle there exist a vertex $v^* \in C$ and a strictly increasing sequence $n_k \to \infty$ such that $\operatorname{src}(e_{n_k}) = v^*$ for all $k \ge 1$. For each $k$, put $\pi_{n_k} := (e_0, \dots, e_{n_k - 1})$ (a finite path in $E(C)$ of length $n_k$ from $u_0$ to $v^*$) and $y_k := G_R(\eta_{\ge n_k}) \in K_{v^*}^C(R) \subseteq K_{v^*}(R)$, so $y = T_{\pi_{n_k}}^R(y_k) = G_R(\pi_{n_k}) + \gamma^{n_k} y_k$.

**Step 3 (Global affinity on the entire return set $K_{v^*}(R)$).**
Set $D := \operatorname{diam}(K_{v^*}(R)) < \infty$ (finite since $K_{v^*}(R)$ is nonempty and compact). Fix arbitrary $x_1, x_2 \in K_{v^*}(R)$ and arbitrary $\varepsilon > 0$. By differentiability of $f_{u_0}$ at the interior point $y \in (a, b)$, there exists $\delta > 0$ such that $(y - \delta, y + \delta) \subseteq (a, b)$ and
$$\forall z \in (y - \delta, y + \delta), \qquad \big|f_{u_0}(z) - f_{u_0}(y) - c_C(z - y)\big| \le \varepsilon |z - y|.$$
Choose $k$ large enough that $\gamma^{n_k} D < \delta$. For each $i \in \{1, 2\}$, define $z_i := T_{\pi_{n_k}}^R(x_i) \in K_{u_0}(R)$ (valid for all $x_i \in K_{v^*}(R)$, including returns of trajectories that exit $C$). Then
$$|z_i - y| = \big|T_{\pi_{n_k}}^R(x_i) - T_{\pi_{n_k}}^R(y_k)\big| = \gamma^{n_k} |x_i - y_k| \le \gamma^{n_k} D < \delta,$$
so $z_i \in (y - \delta, y + \delta) \subseteq (a, b)$ and therefore
$$\big|f_{u_0}(z_i) - f_{u_0}(y) - c_C \gamma^{n_k}(x_i - y_k)\big| \le \varepsilon |z_i - y| \le \varepsilon \gamma^{n_k} D \qquad (i = 1, 2).$$
Subtracting $i = 1$ from $i = 2$ via the triangle inequality yields
$$\big|(f_{u_0}(z_2) - f_{u_0}(z_1)) - c_C \gamma^{n_k}(x_2 - x_1)\big| \le 2 \varepsilon \gamma^{n_k} D.$$
Iterating Bellman conjugacy (Theorem 1(2)) along $\pi_{n_k}$ gives $f_{u_0}(z_i) = G_{R'}(\pi_{n_k}) + \gamma^{n_k} f_{v^*}(x_i)$ ($i = 1, 2$), hence $f_{u_0}(z_2) - f_{u_0}(z_1) = \gamma^{n_k}(f_{v^*}(x_2) - f_{v^*}(x_1))$. Substituting and dividing by $\gamma^{n_k} > 0$,
$$\big|(f_{v^*}(x_2) - f_{v^*}(x_1)) - c_C(x_2 - x_1)\big| \le 2 \varepsilon D.$$
Since $\varepsilon > 0$ is arbitrary, $f_{v^*}(x_2) - f_{v^*}(x_1) = c_C(x_2 - x_1)$ for all $x_1, x_2 \in K_{v^*}(R)$. Fixing any $x_0 \in K_{v^*}(R)$ and putting $b_{v^*} := f_{v^*}(x_0) - c_C x_0$ gives $f_{v^*}(x) = c_C x + b_{v^*}$ for all $x \in K_{v^*}(R)$.

**Step 4 (Positivity of $c_C$, propagation to $\mathrm{Reach}(C)$, and uniqueness).**
By strong connectivity of $C$, there is a finite path $\rho$ in $E(C)$ from $v^*$ to $u_0$. Then $T_\rho^R(a) < T_\rho^R(b)$ are two distinct points in $K_{v^*}(R)$; strict monotonicity of $f_{v^*}$ yields $0 < f_{v^*}(T_\rho^R(b)) - f_{v^*}(T_\rho^R(a)) = c_C(T_\rho^R(b) - T_\rho^R(a))$, forcing $c_C > 0$.

Now let $s \in \mathrm{Reach}(C)$ be arbitrary. Since $C$ is strongly connected and $v^* \in C$, there exists a finite path $\sigma$ in $E_{\mathrm{feas}}$ from $v^*$ to $s$. For every $x \in K_s(R)$, $T_\sigma^R(x) \in K_{v^*}(R)$, so iterating Theorem 1(2) along $\sigma$ gives
$$G_{R'}(\sigma) + \gamma^{|\sigma|} f_s(x) = f_{v^*}\big(G_R(\sigma) + \gamma^{|\sigma|} x\big) = c_C\big(G_R(\sigma) + \gamma^{|\sigma|} x\big) + b_{v^*},$$
whence $f_s(x) = c_C x - \Phi(s)$ for all $x \in K_s(R)$, with $\Phi(s) := -\gamma^{-|\sigma|}(c_C G_R(\sigma) + b_{v^*} - G_{R'}(\sigma))$.

For any $e = (s, a, s') \in E_{\mathrm{feas}}$ with $s \in \mathrm{Reach}(C)$, we have $s' \in \mathrm{Reach}(C)$. Picking any $x \in K_{s'}(R)$ (nonempty) and applying Theorem 1(2):
$$c_C(R(e) + \gamma x) - \Phi(s) = f_s(R(e) + \gamma x) = R'(e) + \gamma f_{s'}(x) = R'(e) + \gamma(c_C x - \Phi(s')),$$
which simplifies to $R'(e) = c_C R(e) + \gamma \Phi(s') - \Phi(s)$. Finally, if any $(c', \Phi')$ satisfies condition (2) on $\mathrm{Reach}(C)$, telescoping along every $\eta \in \Xi(s)$ ($s \in \mathrm{Reach}(C)$) gives $G_{R'}(\eta) = c' G_R(\eta) - \Phi'(s)$, hence $c' x - \Phi'(s) = c_C x - \Phi(s)$ for all $x \in K_s(R)$; evaluating at $a < b \in K_{u_0}(R)$ forces $c' = c_C$, and then evaluating at any $x \in K_s(R)$ forces $\Phi'(s) = \Phi(s)$ for every $s \in \mathrm{Reach}(C)$. $\blacksquare$

### Corollaries and Sharp Counterexamples for Theorem 3

**Corollary 3.1 (Exact Characterization for Single Interval-SCC / Downstream-Covered MDPs).**
Suppose $S_{\mathrm{feas}} = \mathrm{Reach}(C)$ for an interval-SCC $C$ of $R$ (in particular, whenever $(S_{\mathrm{feas}}, E_{\mathrm{feas}})$ is strongly connected and $K_{u_0}(R)$ contains an interval). For each pair $(s_1, s_2) \in S_0^2$ with $K_{s_1}(R) \cap K_{s_2}(R) = \emptyset$, define the exact extended-real gap margins
$$\ell_{12} := \sup\big\{ x_2 - x_1 : x_1 \in K_{s_1}(R),\; x_2 \in K_{s_2}(R),\; x_2 < x_1 \big\} \in [-\infty, 0),$$
$$u_{12} := \inf\big\{ x_2 - x_1 : x_1 \in K_{s_1}(R),\; x_2 \in K_{s_2}(R),\; x_2 > x_1 \big\} \in (0, +\infty].$$
Then $R' \equiv_{\mathrm{ord}} R$ **if and only if** there exist $c > 0$ and $\Phi : S_{\mathrm{feas}} \to \mathbb{R}$ such that:
1. $R'(e) = c R(e) + \gamma \Phi(\operatorname{tgt}(e)) - \Phi(\operatorname{src}(e))$ for all $e \in E_{\mathrm{feas}}$ (with $R'$ arbitrary outside $E_{\mathrm{feas}}$); and
2. For every $s_1, s_2 \in S_0$:
   - if $K_{s_1}(R) \cap K_{s_2}(R) \neq \emptyset$, then $\Phi(s_1) = \Phi(s_2)$;
   - if $K_{s_1}(R) \cap K_{s_2}(R) = \emptyset$, then $\ell_{12} < \frac{\Phi(s_2) - \Phi(s_1)}{c} < u_{12}$.

In particular, if $|S_0| = 1$ or the overlap graph on $S_0$ (connecting $s_1, s_2$ whenever $K_{s_1}(R) \cap K_{s_2}(R) \neq \emptyset$) is connected, then $R$ is cardinally rigid: $[R]_{\equiv_{\mathrm{ord}}} = \mathbb{R}_{>0} R + V_0$.

*Proof.*
($\Rightarrow$) By Theorem 3, (1) holds and $G_{R'}(\xi) = c G_R(\xi) - \Phi(s_0)$ for all $s_0 \in S_0$ and $\xi \in \Xi(s_0)$. Hence for all $s_1, s_2 \in S_0$, $x_1 \in K_{s_1}(R)$, $x_2 \in K_{s_2}(R)$, $x_1 \le x_2 \iff c x_1 - \Phi(s_1) \le c x_2 - \Phi(s_2) \iff \frac{\Phi(s_2) - \Phi(s_1)}{c} \le x_2 - x_1$. If $x_1 = x_2$ occurs, both inequalities force $\Phi(s_1) = \Phi(s_2)$. If $K_{s_1}(R) \cap K_{s_2}(R) = \emptyset$, compactness separates the two closed sets by a strictly positive distance, so $\ell_{12}$ (if finite) is an attained negative maximum and $u_{12}$ (if finite) is an attained positive minimum; strict preservation of $x_1 < x_2$ and $x_1 > x_2$ is therefore equivalent to $\ell_{12} < \frac{\Phi(s_2) - \Phi(s_1)}{c} < u_{12}$.
($\Leftarrow$) Conversely, (1) yields $G_{R'}(\xi) = c G_R(\xi) - \Phi(s_0)$ for $\xi \in \Xi(s_0)$, and (2) ensures $x_1 \le x_2 \iff c x_1 - \Phi(s_1) \le c x_2 - \Phi(s_2)$ for all $s_1, s_2 \in S_0$, $x_i \in K_{s_i}(R)$, i.e., $R' \equiv_{\mathrm{ord}} R$. Overlap-graph connectivity forces $\Phi$ to be constant on $S_0$, hence $R' - c R \in V_0$. $\blacksquare$

**Counterexample 1 (Non-constant $\Phi$ on $S_0$ on complete graphs for every $\gamma \in (0, 1)$).**
Fix any $\gamma \in (0, 1)$, $S = S_0 = \{0, 1\}$, $A = \{0, 1\}$, and complete support $E = S \times A \times S$. Pick $P > \frac{1}{1-\gamma}$, define $\Psi(0) = 0, \Psi(1) = -P$, and set the successor-dependent reward $R(s, a, s') := a + \gamma \Psi(s') - \Psi(s)$. By telescoping, $K_0(R) \subseteq [0, \frac{1}{1-\gamma}]$ and $K_1(R) = P + K_0(R) \subseteq [P, P + \frac{1}{1-\gamma}]$, so $K_0(R) \cap K_1(R) = \emptyset$, $\ell_{01} = -\infty$, and $u_{01} = P - \frac{1}{1-\gamma} > 0$. Setting $\Phi(0) = 0$ and $\Phi(1) = \delta$ for any $\delta \in (-\infty, P - \frac{1}{1-\gamma}) \setminus \{0\}$ gives $R'(s, a, s') := R(s, a, s') + \gamma \Phi(s') - \Phi(s) \equiv_{\mathrm{ord}} R$, yet $R' \notin \mathbb{R}_{>0} R + V_0$ because $\Phi|_{S_0}$ is non-constant. This shows why Skalse & Abate (UAI 2023, Theorem 2) requires successor-independence.

**Corollary 3.2 (DAG of Transient States Feeding Terminal Interval or Constant-Return SCCs).**
Suppose $(S_{\mathrm{feas}}, E_{\mathrm{feas}})$ has no non-terminal cycles (every SCC containing at least one edge is terminal), and every terminal SCC $C_1, \dots, C_r$ is either an interval-SCC for $R$ or a **constant-return terminal SCC** ($|K_v^{C_i}(R)| = 1$ for every $v \in C_i$; write $K_v^{C_i}(R) = \{x_v\}$). Then the set $\Pi$ of finite paths starting in $S_0$ that enter a terminal SCC for the first time at their final vertex (including the length-$0$ path at $s_0$ whenever $s_0 \in S_0$ already belongs to a terminal SCC) is **finite**, and $K(R) = \bigcup_{\pi \in \Pi} I_\pi$ where $I_\pi := G_R(\pi) + \gamma^{|\pi|} K_{\operatorname{end}(\pi)}^{C(\pi)}(R)$ and $C(\pi)$ denotes the terminal SCC containing $\operatorname{end}(\pi)$. Then $R' \equiv_{\mathrm{ord}} R$ **if and only if**:
1. On each terminal interval-SCC $C_i$, $R'(e) = c_i R(e) + \gamma \Phi(\operatorname{tgt}(e)) - \Phi(\operatorname{src}(e))$ for all $e \in E(C_i)$ for some $c_i > 0$ and $\Phi : C_i \to \mathbb{R}$; and on each constant-return terminal SCC $C_i$, every $K_v^{C_i}(R') = \{x'_v\}$ ($v \in C_i$) is also a singleton, setting $c_i := 1$ and $\Phi(v) := x_v - x'_v$; and
2. The finitely many affine pieces $g_\pi(x) := c_{C(\pi)} x + b_\pi$ on $I_\pi$ (where $b_\pi := G_{R'}(\pi) - c_{C(\pi)} G_R(\pi) - \gamma^{|\pi|} \Phi(\operatorname{end}(\pi))$) glue into a strictly increasing function on $K(R)$: for all $\pi, \pi' \in \Pi$ and all $x \in I_\pi$, $y \in I_{\pi'}$, $x \le y \iff g_\pi(x) \le g_{\pi'}(y)$.

*Proof.*
Because no transient state lies on a cycle, every path in $\Pi$ is simple and has length at most $|S_{\mathrm{feas}}|$, so $\Pi$ is finite. Every $\xi \in \Xi$ has a unique prefix $\pi \in \Pi$ before entering a terminal SCC (length $0$ if $\operatorname{src}(\xi(0))$ already lies in a terminal SCC), yielding $K(R) = \bigcup_{\pi \in \Pi} I_\pi$ and $G_{R'}(\pi \cdot \eta) = G_{R'}(\pi) + \gamma^{|\pi|}(c_{C(\pi)} G_R(\eta) - \Phi(\operatorname{end}(\pi))) = g_\pi(G_R(\pi \cdot \eta))$. Necessity follows from Theorems 1 and 3 on each terminal SCC; sufficiency is immediate from the return formula. $\blacksquare$

**Counterexample 2 (Piecewise-affine kink on a full interval $K_{s_0}(R) = [0, 2]$).**
Let $S = \{s_0, s_1, s_2\}$, $S_0 = \{s_0\}$, $A = \{0, 1\}$, $\gamma = 1/2$: from $s_0$, action $0$ goes to $s_1$ (reward $0$) and action $1$ goes to $s_2$ (reward $1$); at $s_1$ and $s_2$, both actions self-loop with $R(s_i, a, s_i) = a$. Then $K_{s_1}(R) = K_{s_2}(R) = [0, 2]$ and $K_{s_0}(R) = [0, 1] \cup [1, 2] = [0, 2]$. Defining $R'$ identically except $R'(s_2, 1, s_2) = 10$ gives $f_{s_0}(x) = x$ on $[0, 1]$ and $f_{s_0}(x) = 1 + 10(x - 1)$ on $[1, 2]$—strictly increasing, preserving the touching tie at $x = 1$, yet non-affine with a slope kink at $1$.

**Corollary 3.3 (Sharp Universal Rigidity Thresholds on 1-State and Complete-Graph MDPs: $\gamma = 1/3$ vs. $\gamma = 1/2$).**
1. **Single-state MDPs ($|S| = 1$, full space $\mathcal{R}$):** If $|S| = 1$ and $\gamma \ge 1/3$, then every $R \in \mathcal{R}$ is cardinally rigid in full $\mathcal{R}$: $[R]_{\equiv_{\mathrm{ord}}} = \mathbb{R}_{>0} R + V_0 = \{ c R + k : c > 0,\; k \in \mathbb{R} \}$. Conversely, for every $\gamma \in (0, 1/3)$ and $|A| \ge 3$, there exists $R \in \mathcal{R}$ with $[R]_{\equiv_{\mathrm{ord}}} \supsetneq \mathbb{R}_{>0} R + V_0$.
2. **Complete-graph MDPs within the successor-independent subspace $\mathcal{R}_{\mathrm{SI}}$:** If $S_0 = S$, $E = S \times A \times S$, and $\gamma \ge 1/3$, then for every $R \in \mathcal{R}_{\mathrm{SI}}$,
   $$[R]_{\equiv_{\mathrm{ord}}} \cap \mathcal{R}_{\mathrm{SI}} = \{ c R + k : c > 0,\; k \in \mathbb{R} \} = (\mathbb{R}_{>0} R + V_0) \cap \mathcal{R}_{\mathrm{SI}}$$
   (sharpening Skalse & Abate, UAI 2023, Theorem 2 from $\gamma \ge 1/2$ to $\gamma \ge 1/3$). Conversely, for every $\gamma \in (0, 1/3)$ and $|S \times A| \ge 3$, there exists $R \in \mathcal{R}_{\mathrm{SI}}$ admitting non-affine $R' \in [R]_{\equiv_{\mathrm{ord}}} \cap \mathcal{R}_{\mathrm{SI}}$.
3. **Complete-graph MDPs with $R \in \mathcal{R}_{\mathrm{SI}}$ in the full successor-dependent space $\mathcal{R}$:** Suppose $S_0 = S$, $E = S \times A \times S$, and $|S| \ge 2$. Then $[R]_{\equiv_{\mathrm{ord}}} = \mathbb{R}_{>0} R + V_0$ holds in full $\mathcal{R}$ for **all** $R \in \mathcal{R}_{\mathrm{SI}}$ **if and only if $\gamma \ge 1/2$**.

*Proof.*
**Parts 1 and 2 ($\gamma \ge 1/3$ sharp on full shifts).** Both Part 1 ($|S| = 1$, $\Sigma := A$) and Part 2 ($R, R' \in \mathcal{R}_{\mathrm{SI}}$ on the complete graph, $\Sigma := S \times A$) reduce to the full shift $\Sigma^\mathbb{N}$ over a finite alphabet $\Sigma$ with return $G_r(\omega) = \sum_{t=0}^\infty \gamma^t r(\omega_t)$ and $r, r' : \Sigma \to \mathbb{R}$.
- *At most 2 distinct values:* If $r$ is constant, comparing $(x, x^\omega) \sim (y, x^\omega)$ for all $x, y \in \Sigma$ forces $r'$ to be constant, so $r' = c r + k$. If $r$ takes exactly two distinct values $r_{\min} < r_{\max}$, the tie $(x, x^\omega) \sim (y, x^\omega)$ forces $r'(x) = r'(y)$ whenever $r(x) = r(y)$, while $G_r(a_{\min}^\omega) < G_r(a_{\max}^\omega)$ forces $r'(a_{\min}) < r'(a_{\max})$, giving $r' = c r + k$ with $c = \frac{r'(a_{\max}) - r'(a_{\min})}{r_{\max} - r_{\min}} > 0$.
- *At least 3 distinct values and $\gamma \ge 1/3$:* Pick $a_{\min}, a_{\max} \in \Sigma$ achieving $r_{\min} = \min r < \max r = r_{\max}$, so $r'(a_{\min}) < r'(a_{\max})$. Normalize both $r$ and $r'$ by positive scaling and constant shift so $r(a_{\min}) = r'(a_{\min}) = 0$ and $r(a_{\max}) = r'(a_{\max}) = 1$.

  **Signed-digit lemma for $\gamma \in [1/3, 1)$:** Let $M := \frac{1}{1-\gamma}$. For every $y \in [-M, M]$, there exists $(d_k)_{k=0}^\infty \in \{-1, 0, 1\}^\mathbb{N}$ with $\sum_{k=0}^\infty \gamma^k d_k = y$. Indeed, set $y_0 := y$ and inductively: if $y_k > \gamma M$ set $d_k := 1, y_{k+1} := (y_k - 1)/\gamma$; if $y_k < -\gamma M$ set $d_k := -1, y_{k+1} := (y_k + 1)/\gamma$; otherwise set $d_k := 0, y_{k+1} := y_k / \gamma$. Since $\gamma \ge 1/3 \iff 2\gamma M \ge 1 \iff -\gamma M \le \gamma M - 1$, each branch maintains $y_{k+1} \in [-M, M]$, so $y = \sum_{j=0}^{k-1} \gamma^j d_j + \gamma^k y_k \to \sum_{j=0}^\infty \gamma^j d_j$.

  Fix any $a \in \Sigma$ and set $t := r(a) \in [0, 1]$. If $t = 0$ (resp. $t = 1$), the tie $(a, a_{\min}^\omega) \sim a_{\min}^\omega$ (resp. $(a, a_{\max}^\omega) \sim a_{\max}^\omega$) forces $r'(a) = t$. If $t \in (0, 1)$, since $\gamma \ge 1/3$ implies $\gamma M = \frac{\gamma}{1-\gamma} \ge 1/2$, either $t \le \gamma M$ or $1 - t \le \gamma M$.
  - If $t \le \gamma M$, then $-t/\gamma \in [-M, 0]$, so by the signed-digit lemma write $-t/\gamma = \sum_{k=0}^\infty \gamma^k (u_k - v_k)$ with $u_k, v_k \in \{0, 1\}$. Put $c_0 := a_{\min}, c_1 := a_{\max}$, $\xi := (a, c_{u_0}, c_{u_1}, \dots)$, $\zeta := (a_{\min}, c_{v_0}, c_{v_1}, \dots)$. Then $G_r(\xi) - G_r(\zeta) = t + \gamma \sum_{k=0}^\infty \gamma^k (u_k - v_k) = 0$; preserving the tie gives $0 = G_{r'}(\xi) - G_{r'}(\zeta) = r'(a) - t$, so $r'(a) = t$.
  - If $1 - t \le \gamma M$, symmetrically write $(1 - t)/\gamma = \sum_{k=0}^\infty \gamma^k (u_k - v_k)$ and compare $(a, c_{u_0}, \dots)$ with $(a_{\max}, c_{v_0}, \dots)$ to obtain $r'(a) = t$.
  Thus $r' = r$ everywhere after positive affine normalization.

- *Sharpness for $\gamma < 1/3$:* If $\gamma \in (0, 1/3)$ and $|\Sigma| \ge 3$, pick distinct $a_0, a_1 \in \Sigma$ and set $r(a_0) = 0, r(a_1) = 1/2$, and $r(a) = 1$ for $a \notin \{a_0, a_1\}$. Because $\frac{\gamma}{1-\gamma} < 1/2$, for any $t' \in (\frac{\gamma}{1-\gamma}, 1 - \frac{\gamma}{1-\gamma})$ the reward $r'$ with $r'(a_0) = 0, r'(a_1) = t', r'(a) = 1$ satisfies $\min(t', 1 - t') > \frac{\gamma}{1-\gamma}$, so both $G_r$ and $G_{r'}$ induce the exact same lexicographic weak order on $\Sigma^\mathbb{N}$ induced by $r(a_0) < r(a_1) < r(a)$, non-affine whenever $t' \neq 1/2$.

**Part 3 (Complete graph, $R \in \mathcal{R}_{\mathrm{SI}}$ inside full $\mathcal{R}$: exact threshold $\gamma = 1/2$).**
- *Sufficiency ($\gamma \ge 1/2$):* Let $R \in \mathcal{R}_{\mathrm{SI}}$ with $R(s, a, s') = r(s, a)$. If $r$ is constant, $[R]_{\equiv_{\mathrm{ord}}} = V_0 = \mathbb{R}_{>0} R + V_0$. Otherwise normalize $R$ so $\min r = 0$ and $\max r = 1$, attained at $(s_{\min}, a_{\min})$ and $(s_{\max}, a_{\max})$. Because $E = S \times A \times S$, $C = S$ is a single SCC, and from any $(s, a)$ we can follow $(s, a, s_1)$ by any infinite sequence in $\{(s_{\min}, a_{\min}), (s_{\max}, a_{\max})\}$. Since $\gamma \ge 1/2 \iff \frac{\gamma}{1-\gamma} \ge 1$, greedy binary expansion covers $[0, \frac{1}{1-\gamma}]$ with $\{\sum_{k=0}^\infty \gamma^k b_k : b_k \in \{0, 1\}\}$, giving $[r(s, a), r(s, a) + \frac{\gamma}{1-\gamma}] \subseteq K_s(R)$ for every $s \in S$. Thus $C = S$ is an interval-SCC, and since $0 \le r(s, a) \le 1 \le \frac{\gamma}{1-\gamma}$, we have $1 \in \bigcap_{s \in S} K_s(R)$, so Corollary 3.1 gives $[R]_{\equiv_{\mathrm{ord}}} = \mathbb{R}_{>0} R + V_0$ in full $\mathcal{R}$.
- *Necessity ($\gamma < 1/2$ and $|S| \ge 2$):* Fix any nonempty proper subset $S_1 \subsetneq S$ and set $R(s, a, s') := \mathbf{1}\{s \in S_1\} \in \mathcal{R}_{\mathrm{SI}}$. Then $K_s(R) \subseteq [0, \frac{\gamma}{1-\gamma}]$ for $s \notin S_1$ and $K_s(R) \subseteq [1, \frac{1}{1-\gamma}]$ for $s \in S_1$. Since $\frac{\gamma}{1-\gamma} < 1$, put $\delta := \frac{1 - 2\gamma}{2(1-\gamma)} > 0$, $\Phi(s) := \delta \mathbf{1}\{s \in S_1\}$, and $R'(s, a, s') := R(s, a, s') + \gamma \Phi(s') - \Phi(s) \in \mathcal{R}$. Then $G_{R'}(\xi) = G_R(\xi) - \Phi(\operatorname{src}(\xi(0)))$ keeps the two sets strictly separated ($1 - \delta > \frac{\gamma}{1-\gamma}$), so $R' \equiv_{\mathrm{ord}} R$. Yet evaluating on $(s_0, a, s_0)^\omega$, $(s_0, a, s_1)(s_1, a, s_1)^\omega$, and $(s_1, a, s_1)^\omega$ ($s_0 \notin S_1, s_1 \in S_1$) refutes $G_{R'} = c G_R - k$, showing $R' \notin \mathbb{R}_{>0} R + V_0$. $\blacksquare$

**Corollary 3.4 / Counterexample 3 (Sharpness of $\gamma = 1/2$ and Necessity of $\operatorname{int}(K_{u_0}^C(R)) \neq \emptyset$ in Theorem 3).**
For **every** $\gamma \in (0, 1/2)$, choose $L \ge 2$ such that $2\gamma + \gamma^L < 1$. Let $G$ be the strongly connected $L$-state deterministic MDP on $S = \{s_0, s_1, \dots, s_{L-1}\}$ with $S_0 = \{s_0\}$ and $A = \{0, 1, 2\}$, where at $s_0$ actions $0, 1$ self-loop ($e_0 = (s_0, 0, s_0)$ with reward $0$, $e_1 = (s_0, 1, s_0)$ with reward $1$) and action $2$ moves to $s_1$ with reward $w$, while at each $s_i$ ($1 \le i \le L - 1$) every action moves deterministically to $s_{(i+1) \bmod L}$ with reward $0$. Let $\mathcal{W}$ be the class of all $3^{L-1}$ length-$L$ cycles starting with $(s_0, 2, s_1)$ and returning to $s_0$.
1. Whenever $\gamma \in [1/3, 1/2)$, the **difference set** $K_{s_0}^C(R_w) - K_{s_0}^C(R_w)$ contains the full interval $[-\frac{1}{1-\gamma}, \frac{1}{1-\gamma}]$ (via $\{e_0, e_1\}^\mathbb{N}$ and the signed-digit lemma).
2. Nevertheless, for **every** $w, w' \in \left(\frac{\gamma}{1-\gamma},\; 1 - \frac{\gamma^L}{1-\gamma}\right)$ (a nonempty open interval since $2\gamma + \gamma^L < 1$), we have $R_w \equiv_{\mathrm{ord}} R_{w'}$ even though $R_{w'} \notin \mathbb{R}_{>0} R_w + V_0$ for $w' \neq w$.

*Proof.*
For $w \in (\frac{\gamma}{1-\gamma}, 1 - \frac{\gamma^L}{1-\gamma})$, $\min K_{s_0}(R_w) = 0$ and $\max K_{s_0}(R_w) = \frac{1}{1-\gamma} =: M$. The three branch images $[0, \frac{\gamma}{1-\gamma}]$, $[w, w + \frac{\gamma^L}{1-\gamma}]$, and $[1, \frac{1}{1-\gamma}]$ are strictly pairwise disjoint. Every $\xi \in \Xi(s_0)$ decomposes uniquely into a coarse token sequence in $\{e_0, \mathcal{W}, e_1\}^\mathbb{N}$; trajectories with identical coarse sequences tie under every $R_w$, and distinct coarse sequences are ordered strictly lexicographically with $e_0 < \mathcal{W} < e_1$. Hence all $w$ in the open interval induce the identical weak order. Evaluating on $e_0^\omega$, $e_1^\omega$, and $W^\omega$ ($W \in \mathcal{W}$) shows $R_{w'} \in \mathbb{R}_{>0} R_w + V_0 \implies w' = w$. $\blacksquare$

---

## 7. Theorem 4: Finite-Lookahead Open Polyhedral Cones and the $\gamma < 1/2$ Structural Stability Equivalence

For any $\xi \neq \zeta \in \Xi$, let $k(\xi, \zeta) := \min \{ t \in \mathbb{N} : \xi(t) \neq \zeta(t) \}$ be their first step of divergence.

**Definition 7.1 (Lassos and finite lookahead).**
1. A **stationary edge selector** is a map $\pi : S_{\mathrm{feas}} \to E_{\mathrm{feas}}$ with $\operatorname{src}(\pi(s)) = s$ for all $s \in S_{\mathrm{feas}}$. Following $\pi$ from $s$ generates a unique infinite trajectory $\lambda_\pi(s) \in \Xi(s)$ (a **lasso**). Let $\Lambda(s) := \{ \lambda_\pi(s) : \pi \text{ is a stationary edge selector} \}$, a finite subset of $\Xi(s)$ independent of $R$.
2. For $D \in \mathbb{N}$, let $\mathcal{P}_D$ be the finite set of ordered pairs $(u, v)$ of feasible finite paths of length $D + 1$ with $u(0) \neq v(0)$ such that either $(\operatorname{src}(u(0)), \operatorname{src}(v(0))) \in S_0 \times S_0$ or $\operatorname{src}(u(0)) = \operatorname{src}(v(0)) \in S_{\mathrm{feas}}$.
3. We say $R \in \mathcal{R}$ has **finite lookahead $D \in \mathbb{N}$** if for every $(u, v) \in \mathcal{P}_D$, the sign $\sigma_R(u, v) := \operatorname{sign}(G_R(u \cdot \eta_1) - G_R(v \cdot \eta_2)) \in \{+1, -1\}$ is non-zero and constant across all $(\eta_1, \eta_2) \in \Xi(\operatorname{end}(u)) \times \Xi(\operatorname{end}(v))$.
4. When $R$ has finite lookahead $D$, define the **finite** set of prefix-plus-lasso difference vectors
   $$\mathcal{F}_D(R) := \Big\{ \sigma_R(u, v) \big(\mu(u \cdot \lambda_1) - \mu(v \cdot \lambda_2)\big) \ \Big|\ (u, v) \in \mathcal{P}_D,\; \lambda_1 \in \Lambda(\operatorname{end}(u)),\; \lambda_2 \in \Lambda(\operatorname{end}(v)) \Big\} \subseteq \mathcal{R}.$$

**Lemma 7.2 (Lasso Attainment of Bellman Extrema).**
For every $R' \in \mathcal{R}$ and every $s \in S_{\mathrm{feas}}$, both $\min_{\eta \in \Xi(s)} G_{R'}(\eta)$ and $\max_{\eta \in \Xi(s)} G_{R'}(\eta)$ are attained in the finite set $\Lambda(s)$.

*Proof.*
Let $V^*(s) := \sup_{\eta \in \Xi(s)} G_{R'}(\eta)$, which satisfies the Bellman equation $V^*(s) = \max_{e=(s,a,s') \in E_{\mathrm{feas}}} (R'(e) + \gamma V^*(s'))$. Selecting a maximizing edge $\pi^*(s)$ at each $s \in S_{\mathrm{feas}}$ and telescoping along $\lambda_{\pi^*}(s)$ gives $V^*(s) = \sum_{t=0}^{T-1} \gamma^t R'(e_t) + \gamma^T V^*(s_T) \to G_{R'}(\lambda_{\pi^*}(s))$. Applying the same argument to $-R'$ gives attainment of the minimum in $\Lambda(s)$. $\blacksquare$

**Lemma 7.3 (Injectivity and Lower Bound of $\mu$ for $\gamma < 1/2$).**
If $\gamma \in (0, 1/2)$, then for all $\xi \neq \zeta \in \Xi$ with $k = k(\xi, \zeta)$,
$$\gamma^k \frac{1 - 2\gamma}{1 - \gamma} \le \|\mu(\xi) - \mu(\zeta)\|_\infty \le \gamma^k \frac{1}{1 - \gamma}.$$
In particular, $\mu : \Xi \to \mathcal{R}$ is injective.

*Proof.*
Since $\xi(t) = \zeta(t)$ for $t < k$, the upper bound follows from $\sum_{t=k}^\infty \gamma^t = \frac{\gamma^k}{1-\gamma}$. For $e := \xi(k) \neq \zeta(k)$,
$$\mu(\xi)_e - \mu(\zeta)_e = \gamma^k + \sum_{t=k+1}^\infty \gamma^t \big(\mathbf{1}\{\xi(t)=e\} - \mathbf{1}\{\zeta(t)=e\}\big) \ge \gamma^k - \sum_{t=k+1}^\infty \gamma^t = \gamma^k \frac{1 - 2\gamma}{1 - \gamma} > 0. \qquad \blacksquare$$

**Theorem 4 (Finite-Lookahead Polyhedral Cone Characterization & $\gamma < 1/2$ Structural Stability).**
1. **(General $\gamma \in (0, 1)$ — Exact Polyhedral Cone):** If $R \in \mathcal{R}$ has finite lookahead $D \in \mathbb{N}$, then its equivalence class is the **exact finite open polyhedral cone**
   $$[R]_{\equiv_{\mathrm{ord}}} = \big\{ R' \in \mathcal{R} : \forall d \in \mathcal{F}_D(R),\; \langle R', d \rangle > 0 \big\}.$$
2. **(General $\gamma \in (0, 1)$ — Finite Trajectory Space):** $\Xi$ is finite **if and only if** every vertex belonging to an SCC of $(S_{\mathrm{feas}}, E_{\mathrm{feas}})$ containing at least one edge has out-degree $1$ in $E_{\mathrm{feas}}$. Whenever $\Xi$ is finite, $\mathcal{D}$ is finite and for **every** $R \in \mathcal{R}$ (with or without ties), $[R]_{\equiv_{\mathrm{ord}}}$ is an open face of the finite central hyperplane arrangement $\mathcal{A}(\mathcal{M}) = \{ d^\perp : d \in \mathcal{D} \setminus \{0\} \}$.
3. **(Exact Equivalence for $\gamma \in (0, 1/2)$):** When $\gamma \in (0, 1/2)$, for **every** $R \in \mathcal{R}$ the following four conditions are equivalent:
   - (a) $G_R : \Xi \to \mathbb{R}$ is **injective** (no ties between distinct feasible trajectories);
   - (b) $R \in \operatorname{int}([R]_{\equiv_{\mathrm{ord}}})$ in $\mathcal{R}$ (**structural stability** under small perturbations of $R$);
   - (c) $\inf_{\xi \neq \zeta \in \Xi} \gamma^{-k(\xi, \zeta)} |G_R(\xi) - G_R(\zeta)| > 0$ (**uniform normalized margin**);
   - (d) $R$ has **finite lookahead** $D \in \mathbb{N}$ (hence $[R]_{\equiv_{\mathrm{ord}}}$ is the finite open polyhedral cone of Part 1).

*Proof.*
**Part 1.** ($\subseteq$) For $R' \equiv_{\mathrm{ord}} R$, any $(u, v) \in \mathcal{P}_D$, and any $\lambda_1 \in \Lambda(\operatorname{end}(u))$, $\lambda_2 \in \Lambda(\operatorname{end}(v))$, prepending a common prefix from $S_0$ when $(u, v)$ starts at a common state $s \in S_{\mathrm{feas}}$ gives $\sigma_R(u, v)(G_{R'}(u \cdot \lambda_1) - G_{R'}(v \cdot \lambda_2)) > 0$, i.e., $\langle R', d \rangle > 0$ for all $d \in \mathcal{F}_D(R)$.
($\supseteq$) Assume $\langle R', d \rangle > 0$ for all $d \in \mathcal{F}_D(R)$, and let $\xi \neq \zeta \in \Xi$ with $k = k(\xi, \zeta)$. Put $u := \xi_{k..k+D}$, $v := \zeta_{k..k+D}$, $\eta_1 := \xi_{\ge k+D+1}$, $\eta_2 := \zeta_{\ge k+D+1}$; then $(u, v) \in \mathcal{P}_D$. Assuming without loss of generality $\sigma_R(u, v) = +1$, Lemma 7.2 gives $\lambda_1^* \in \Lambda(\operatorname{end}(u))$ minimizing $G_{R'}$ and $\lambda_2^* \in \Lambda(\operatorname{end}(v))$ maximizing $G_{R'}$, so
$$G_{R'}(u \cdot \eta_1) - G_{R'}(v \cdot \eta_2) \ge G_{R'}(u \cdot \lambda_1^*) - G_{R'}(v \cdot \lambda_2^*) = \langle R', \mu(u \cdot \lambda_1^*) - \mu(v \cdot \lambda_2^*) \rangle > 0,$$
whence $G_{R'}(\xi) > G_{R'}(\zeta)$.

**Part 2.** If some vertex $s$ in an edge-containing SCC $C$ has two distinct outgoing feasible edges $e_1 \neq e_2$, picking a cycle $\alpha$ at $s$ inside $C$ and an infinite path $\beta$ starting with the edge not opening $\alpha$ yields infinitely many distinct trajectories $\alpha^n \cdot \beta$ after a prefix from $S_0$ to $s$. Conversely, if every vertex in every edge-containing SCC has out-degree $1$, then every infinite trajectory enters an SCC after at most $|S_{\mathrm{feas}}|$ transient steps and is uniquely determined thereafter, leaving finitely many trajectories in $\Xi$. Finiteness of $\mathcal{D}$ and the hyperplane-arrangement description then follow directly from Theorem 2(1).

**Part 3 ($\gamma \in (0, 1/2)$).**
- **(d) $\Rightarrow$ (b):** By Part 1, $[R]_{\equiv_{\mathrm{ord}}}$ is a finite intersection of open half-spaces containing $R$, hence open in $\mathcal{R}$.
- **(b) $\Rightarrow$ (a):** If $G_R(\xi) = G_R(\zeta)$ for $\xi \neq \zeta \in \Xi$, Lemma 7.3 gives $d := \mu(\xi) - \mu(\zeta) \neq 0$ with $\langle R, d \rangle = 0$; arbitrarily small perturbations $R + \varepsilon d$ satisfy $\langle R + \varepsilon d, d \rangle > 0$ and leave $[R]_{\equiv_{\mathrm{ord}}}$, contradicting $R \in \operatorname{int}([R]_{\equiv_{\mathrm{ord}}})$.
- **(a) $\Rightarrow$ (c):** If (c) fails, there exist $\xi_n \neq \zeta_n \in \Xi$ with $k_n = k(\xi_n, \zeta_n)$ and $\gamma^{-k_n} |G_R(\xi_n) - G_R(\zeta_n)| \to 0$. Either $k_n = 0$ infinitely often (by compactness of $\Xi \times \Xi$ and closedness of $\{\xi(0) \neq \zeta(0)\}$, a subsequential limit gives distinct tying trajectories in $\Xi$), or $k_n \ge 1$ infinitely often (stripping the length-$k_n$ prefix gives pairs in $\Xi(s_n) \times \Xi(s_n)$ with distinct first edges; passing to a constant state $s^* \in S_{\mathrm{feas}}$ and taking a subsequential limit and prepending a path from $S_0$ to $s^*$ again produces distinct tying trajectories in $\Xi$), contradicting (a).
- **(c) $\Rightarrow$ (d):** Given uniform margin $c > 0$, choose $D \in \mathbb{N}$ with $\gamma^{D+1} \frac{2(\max R - \min R)}{1-\gamma} < c$ (or $D = 0$ if $|\Xi| \le 1$). Then for every $(u, v) \in \mathcal{P}_D$, any two pairs of continuations shift $G_R(u \cdot \eta_1) - G_R(v \cdot \eta_2)$ by strictly less than $c$, while $|G_R(u \cdot \eta_1) - G_R(v \cdot \eta_2)| \ge c$ by (c), keeping the sign nonzero and constant. $\blacksquare$

**Example 7.4 (Explicit non-lexicographic finite-lookahead open cone for $\gamma = 1/4$).**
On the 1-state 3-action MDP with $A = \{0, 1, 2\}$, $\gamma = 1/4$, and $R = (0, 1/8, 1)$, the order is **not** lexicographic because $G_R(1, 0^\omega) = 1/8 < 1/4 = G_R(0, 2, 0^\omega)$. Yet $R$ has finite lookahead $D = 1$, and evaluating $\mathcal{F}_1(R)$ on normalized $R'_{t'} = (0, t', 1)$ yields the exact open interval $R'_{t'} \equiv_{\mathrm{ord}} R \iff t' \in (1/9, 2/15)$, cut out by $(1, 0, 0^\omega) > (0, 1, 2^\omega)$ ($t' > 1/9$) and $(1, 1, 2^\omega) < (0, 2, 0^\omega)$ ($t' < 2/15$).

---

## 8. Theorem 5: Exact Reduction of the Target Discounted-Sum Problem and Non-Semialgebraicity for Every $\gamma \in (0, 1)$

For $\beta \in (0, 1/2)$, let $C_\beta := \left\{ \sum_{k=0}^\infty w_k \beta^k : w \in \{0, 1\}^\mathbb{N} \right\} \subset \left[0, \frac{1}{1-\beta}\right]$ be the self-similar Cantor set of discounted binary sums. The **Infinite Target Discounted-Sum Problem (`TDS`)** (Boker, Henzinger, & Otop, LICS 2015, pp. 750–761; expanded archival version `arXiv:2511.22979`) asks, given rational $\beta \in (0, 1/2)$ and rational $t$, whether $t \in C_\beta$; its general decidability remains open and is linked to $\beta$-expansions and Schmidt's conjecture.

A subset $X \subseteq \mathbb{R}^N$ is **semialgebraic** if it belongs to the finite Boolean algebra of subsets of $\mathbb{R}^N$ generated by polynomial positivity sets $\{ x \in \mathbb{R}^N : p(x) > 0 \}$ ($p \in \mathbb{R}[x_1, \dots, x_N]$)—equivalently, any finite Boolean combination of polynomial equations and inequalities ($p > 0$, $p \ge 0$, $p = 0$).

**Theorem 5 (Universal Hardness and Non-Semialgebraicity Barrier for Every $\gamma \in (0, 1)$).**
Fix **any** discount factor $\gamma \in (0, 1)$.

1. **(Exact Reduction of `TDS`):** Let $L \ge 1$ be any integer such that $\beta := \gamma^L < 1/2$. There exists an explicit deterministic $(L + 2)$-state, 2-action MDP $M_L(\gamma)$ with single initial state $S_0 = \{s_0\}$ and a 1-parameter **affine** family of successor-independent rewards $R_t \in \mathcal{R}_{\mathrm{SI}}$ ($t \in \mathbb{R}$) such that:
   - $\lambda(C_\beta) = 0$;
   - for every $t \in \mathbb{R}$, $[R_t]_{\equiv_{\mathrm{ord}}} = \mathbb{R}_{>0} R_t + V_0 \iff t \in C_\beta$; and
   - for all $t_1 \le t_2$, $R_{t_1} \equiv_{\mathrm{ord}} R_{t_2} \iff t_1 = t_2 \text{ or } [t_1, t_2] \cap C_\beta = \emptyset$.

2. **(Non-Semialgebraicity on Strongly Connected MDPs):** Let $L \ge 1$ be any integer such that $\beta := \gamma^L < 1/7$. There exists an explicit strongly connected deterministic $L$-state, 3-action MDP $G_L(\gamma)$ with single initial state $S_0 = \{c_0\}$ and a 1-parameter **affine** family of successor-independent rewards $R_t \in \mathcal{R}_{\mathrm{SI}}$ ($t \in (0, 1)$) such that the set of cardinally rigid parameters
   $$\mathcal{R}_{\mathrm{rig}} := \big\{ t \in (0, 1) : [R_t]_{\equiv_{\mathrm{ord}}} = \mathbb{R}_{>0} R_t + V_0 \big\}$$
   coincides with the critical ratio set $\mathcal{Q}_\beta$, which is an infinite, closed-in-$(0, 1)$ set of **Lebesgue measure zero** containing $\{\beta^k : k \ge 1\}$, with $(0, 1) \setminus \mathcal{Q}_\beta$ open and locally constant under $\equiv_{\mathrm{ord}}$.

3. **(Impossibility of Finitary Algebraic Characterization):** For **every** $\gamma \in (0, 1)$, there exist finite deterministic MDPs—both $M_L(\gamma)$ with an absorbing terminal state and strongly connected $G_L(\gamma)$—for which **neither** the equivalence relation $\{ (R, R') \in \mathcal{R}^2 : R \equiv_{\mathrm{ord}} R' \}$ **nor** the cardinal-rigidity locus $\{ R \in \mathcal{R} : [R]_{\equiv_{\mathrm{ord}}} = \mathbb{R}_{>0} R + V_0 \}$ is **semialgebraic** (and neither 1D slice $C_\beta \cap (0, 1)$ nor $\mathcal{Q}_\beta$ is a finite union of closed intervals).

*Proof.*
**Part 1.** Set $S := \{s_0, s_\bot, c_0, \dots, c_{L-1}\}$, $S_0 := \{s_0\}$, $A := \{0, 1\}$, with deterministic transitions $(s_0, 0, c_0)$, $(s_0, 1, s_\bot)$, $(s_\bot, a, s_\bot)$, and $(c_i, a, c_{(i+1) \bmod L})$ for all $i, a$. Define $R_t \in \mathcal{R}_{\mathrm{SI}}$ on all of $S \times A \times S$ by $R_t(s_0, 1, s') := \gamma t$, $R_t(c_0, 1, s') := 1$, and $0$ elsewhere. Feasible trajectories starting with $(s_0, 1, s_\bot)$ all have return $\gamma t$, while trajectories starting with $(s_0, 0, c_0)$ and selecting $w_k \in \{0, 1\}$ on the $k$-th visit to $c_0$ have return $\gamma \sum_{k=0}^\infty w_k \beta^k \in \gamma C_\beta$.

For any $R' \equiv_{\mathrm{ord}} R_t$, preserving ties in $s_\bot$ and at $c_1, \dots, c_{L-1}$ forces $R'(s_\bot, 0, s_\bot) = R'(s_\bot, 1, s_\bot) =: r_\bot$ and $R'(c_i, 0, c_{(i+1)\bmod L}) = R'(c_i, 1, c_{(i+1)\bmod L}) =: r'_i$ ($1 \le i \le L - 1$), while $R'(c_0, 1, c_{1 \bmod L}) > R'(c_0, 0, c_{1 \bmod L})$. Scaling by $c := (R'(c_0, 1, c_{1 \bmod L}) - R'(c_0, 0, c_{1 \bmod L}))^{-1} > 0$, putting $r_0 := c R'(c_0, 0, c_{1 \bmod L})$ and $r_i := c r'_i$, and setting the cycle potential $\Phi(s_\bot) := \frac{c r_\bot}{1 - \gamma}$, $\Phi(c_0) := \frac{1}{1-\gamma^L}\sum_{i=0}^{L-1} \gamma^i r_i$, $\Phi(c_{i+1}) := (\Phi(c_i) - r_i)/\gamma$ ($0 \le i \le L - 2$), and $\Phi(s_0) := c R'(s_0, 0, c_0) + \gamma \Phi(c_0)$ satisfies the wrap-around identity $r_{L-1} + \gamma \Phi(c_0) - \Phi(c_{L-1}) = 0$. Adjusting infeasible entries (inside $V_0$) reduces $R'$ modulo $\mathbb{R}_{>0} \cdot + V_0$ to $R_{t'}$ for a **unique** $t'$ (uniqueness verified on the all-$0$ cycle, all-$1$ cycle, and stopping trajectories). Hence $R_{t_1} \equiv_{\mathrm{ord}} R_{t_2}$ ($t_1 \le t_2$) holds iff $t_1 = t_2$ or $[t_1, t_2] \cap C_\beta = \emptyset$; because $C_\beta$ is closed, $[R_t]_{\equiv_{\mathrm{ord}}} = \mathbb{R}_{>0} R_t + V_0 \iff t \in C_\beta$. Covering $C_\beta$ at depth $n$ by $2^n$ intervals of length $\frac{\beta^n}{1-\beta}$ gives $\lambda(C_\beta) \le \frac{(2\beta)^n}{1-\beta} \to 0$.

**Part 2.** Set $S := \{c_0, \dots, c_{L-1}\}$, $S_0 := \{c_0\}$, $A := \{0, 1, 2\}$, with strongly connected deterministic transitions $(c_i, a, c_{(i+1)\bmod L})$, and define $R_t \in \mathcal{R}_{\mathrm{SI}}$ by $R_t(c_0, 1, s') := t$, $R_t(c_0, 2, s') := 1$, and $0$ elsewhere ($t \in (0, 1)$). The identical cycle potential normalization reduces every $R' \equiv_{\mathrm{ord}} R_t$ modulo $\mathbb{R}_{>0} \cdot + V_0$ to a unique $R_{t'}$ ($t' \in (0, 1)$). Returns on $\Xi$ depend only on $(a_k) \in \{0, 1, 2\}^\mathbb{N}$ at $c_0$: $G_{R_t}(\xi) = t \mu_1(\xi) + \mu_2(\xi)$, where $\mu_j(\xi) = \sum_{k=0}^\infty \beta^k \mathbf{1}\{a_k = j\}$ satisfies $\mu_0 + \mu_1 + \mu_2 = \frac{1}{1-\beta}$. Defining
$$\mathcal{Q}_\beta := \left\{ -\frac{\mu_2(\xi) - \mu_2(\zeta)}{\mu_1(\xi) - \mu_1(\zeta)} : \xi, \zeta \in \{0, 1, 2\}^\mathbb{N},\; \mu_1(\xi) \neq \mu_1(\zeta) \right\} \cap (0, 1),$$
every $t \in \mathcal{Q}_\beta$ admits a tie pinning down $t' = t$ (hence $t \in \mathcal{R}_{\mathrm{rig}}$); conversely, if $t \in (0, 1) \setminus \mathcal{Q}_\beta$, then $\beta < 1/7 < 1/2$ and Lemma 7.3 imply $G_{R_t}$ is injective on the reduced 1-state 3-action $\beta$-shift, so Theorem 4(3) gives $\varepsilon > 0$ with $R_{t'} \equiv_{\mathrm{ord}} R_t$ for all $t' \in (t - \varepsilon, t + \varepsilon) \cap (0, 1)$ (hence $t \notin \mathcal{R}_{\mathrm{rig}}$ and $(0, 1) \setminus \mathcal{Q}_\beta$ is open). For every $k \ge 1$, comparing $(1, 0^\omega)$ and $(0^k, 2, 0^\omega)$ yields $\beta^k \in \mathcal{Q}_\beta$, so $\mathcal{Q}_\beta$ is infinite.

For $\lambda(\mathcal{Q}_\beta) = 0$: stripping the common prefix of $\xi \neq \zeta$ writes every $q \in \mathcal{Q}_\beta$ as $-(\sum_{k=0}^\infty \beta^k b_k)/(\sum_{k=0}^\infty \beta^k a_k)$ with $(a_k, b_k) \in D_7^\mathbb{N}$, where $|D_7| = 7$ and $(a_0, b_0) \neq (0, 0)$. Put $\tau := \frac{\beta}{1-\beta} < \frac{1}{6}$. If $a_0 = 0$ and $b_0 \neq 0$, then $|q| \ge \frac{1 - \tau}{\tau} > 5 > 1$, contradicting $q \in (0, 1)$. Thus $a_0 \neq 0$, so $|\Delta\mu_1| \ge 1 - \tau$ and $|\Delta\mu_1|, |\Delta\mu_2| \le \frac{1}{1-\beta}$. Any two continuations sharing an $n$-prefix $p \in D_7^n$ ($a_0 \neq 0$) have ratios differing by at most $\frac{4 \beta^n}{(1-\beta)^2(1-\tau)^2} =: K_\beta \beta^n$. Summing over the at most $7^n$ prefixes yields $\lambda(\mathcal{Q}_\beta) \le K_\beta (7\beta)^n \to 0$.

**Part 3 (Elementary self-contained proof without quantifier elimination).**
On either $M_L(\gamma)$ (with $S_* := C_\beta \cap (0, 1)$, $\beta < 1/2$) or $G_L(\gamma)$ (with $S_* := \mathcal{Q}_\beta$, $\beta < 1/7$), $S_* \subseteq (0, 1)$ is infinite and has Lebesgue measure $0$, and the affine slice $t \mapsto R_t = a + t b$ satisfies: (i) $R_t$ is cardinally rigid iff $t \in S_*$; (ii) for every $t \in S_*$ and $h > 0$ with $t + h < 1$, $R_t \not\equiv_{\mathrm{ord}} R_{t+h}$; and (iii) for every $t \in (0, 1) \setminus S_*$, there exists $\varepsilon > 0$ such that $R_t \equiv_{\mathrm{ord}} R_{t+h}$ for all $h \in (0, \varepsilon)$.

- *Non-semialgebraicity of the cardinal-rigidity locus $X := \{ R : [R]_{\equiv_{\mathrm{ord}}} = \mathbb{R}_{>0} R + V_0 \}$:* Suppose $X$ were semialgebraic, determined by a finite set $A$ of multivariate polynomials $p \in \mathbb{R}[\mathcal{R}]$. Pulling back each $p \in A$ along $t \mapsto a + t b$ yields univariate polynomials $q_p(t) := p(a + t b) \in \mathbb{R}[t]$, whose combined root set $F$ (over $q_p \neq 0$) is finite. Because $S_*$ is infinite, pick $t^* \in S_* \setminus F$. Then there is $\delta > 0$ with $(t^* - \delta, t^* + \delta) \subseteq (0, 1) \setminus F$; by the intermediate value theorem, every $q_p$ ($p \in A$) has constant sign on $(t^* - \delta, t^* + \delta)$, forcing $(t^* - \delta, t^* + \delta) \subseteq S_*$, contradicting $\lambda(S_*) = 0$.
- *Non-semialgebraicity of the binary relation $E := \{ (R, R') : R \equiv_{\mathrm{ord}} R' \} \subseteq \mathcal{R}^2$:* Suppose $E$ were semialgebraic, determined by a finite set $A$ of polynomials $p \in \mathbb{R}[\mathcal{R} \times \mathcal{R}]$. Pulling back each $p \in A$ along the 2D diagonal affine map $(t, h) \mapsto (a + t b,\; a + (t + h) b)$ gives a polynomial $Q_p(t, h) = \sum_{j \ge 0} c_{p, j}(t)\, h^j \in (\mathbb{R}[t])[h]$. For each $p \in A$ with $Q_p \neq 0$, let $k_p := \min \{ j : c_{p, j} \neq 0 \}$ be the lowest $h$-degree with nonzero coefficient polynomial $c_p(t) := c_{p, k_p}(t) \in \mathbb{R}[t] \setminus \{0\}$. Let $F \subset \mathbb{R}$ be the finite union of the real roots of $\{ c_p : p \in A,\; Q_p \neq 0 \}$. Since $S_*$ is infinite, pick $t^* \in S_* \setminus F$, and choose $\delta > 0$ so $(t^* - \delta, t^* + \delta) \subseteq (0, 1) \setminus F$. Since $\lambda(S_*) = 0$, there exists $t_0 \in (t^* - \delta, t^* + \delta) \setminus S_*$. For every $p \in A$ with $Q_p \neq 0$, $c_p$ never vanishes on the segment joining $t^*$ and $t_0$, so $c_p(t^*) > 0 \iff c_p(t_0) > 0$. Moreover, for any $t \notin F$, $Q_p(t, h) = h^{k_p}(c_p(t) + O(h))$ has the exact same sign as $c_p(t)$ for all sufficiently small $h > 0$. Picking sufficiently small $h_1, h_2 > 0$ (with $t^* + h_1 < 1$ and $(R_{t_0}, R_{t_0 + h_2}) \in E$ by (iii)) gives $p(R_{t^*}, R_{t^* + h_1}) > 0 \iff p(R_{t_0}, R_{t_0 + h_2}) > 0$ for every $p \in A$. Hence $(R_{t^*}, R_{t^* + h_1}) \in E$, contradicting (ii).
- *Non-finite-union-of-intervals:* Any finite union of closed intervals of Lebesgue measure $0$ is a finite set of singletons, contradicting infinitude of $S_*$. *(Equivalently, Tarski–Seidenberg projection yields the same contradiction via 1D semialgebraicity of $S_*$.)* $\blacksquare$

---

## 9. Summary Table of Exact Regimes for FRL-120

| Regime / Graph & Discount Structure | Exact Necessary & Sufficient Characterization of $R' \equiv_{\mathrm{ord}} R$ | Reference |
| --- | --- | --- |
| **General finite MDP, arbitrary $\gamma \in (0, 1)$** | Existence of bounded $f_s : K_s(R) \to \mathbb{R}$ and strictly increasing $f : K(R) \to \mathbb{R}$ with $f|_{K_{s_0}} = f_{s_0}$ and $f_s(R(e) + \gamma x) = R'(e) + \gamma f_{s'}(x)$ on $E_{\mathrm{feas}}$ | Lemma 4.1, Theorem 1 |
| **Convex-geometric / conic form (all $\gamma$)** | $\operatorname{sign}\langle R', d \rangle = \operatorname{sign}\langle R, d \rangle\ \forall d \in \mathcal{D}$; $[R]_{\equiv_{\mathrm{ord}}}$ is a convex cone invariant under $V_0$ ($k$-initial potential shaping + infeasible-edge mask) | Theorem 2, Remark 3.3 |
| **Interval-SCC $C$ (e.g., $\gamma^{L_1} + \gamma^{L_2} \ge 1$ on two distinct-return cycles in $C$)** | On $\mathrm{Reach}(C)$: $R'(e) = c_C R(e) + \gamma \Phi(s') - \Phi(s)$ ($c_C > 0$); if $S_{\mathrm{feas}} = \mathrm{Reach}(C)$, exact initial-state overlap/gap inequalities on $\Phi|_{S_0}$ | Lemma 6.1, Theorem 3, Cor. 3.1 |
| **Transient DAG + terminal interval/constant-return SCCs** | Independent scales $c_i > 0$ per terminal interval-SCC + strictly increasing piecewise-affine gluing of finitely many pieces | Cor. 3.2 |
| **1-state MDP ($|S| = 1$, full $\mathcal{R}$), $\gamma \ge 1/3$** | $[R]_{\equiv_{\mathrm{ord}}} = \mathbb{R}_{>0} R + V_0$ (**sharp**: fails for every $\gamma < 1/3$ with $|A| \ge 3$) | Cor. 3.3(1) |
| **Complete graph, within $\mathcal{R}_{\mathrm{SI}}$, $\gamma \ge 1/3$** | $[R]_{\equiv_{\mathrm{ord}}} \cap \mathcal{R}_{\mathrm{SI}} = \{ c R + k : c > 0,\; k \in \mathbb{R} \}$ (**sharp**: fails for every $\gamma < 1/3$ with $|S \times A| \ge 3$) | Cor. 3.3(2) |
| **Complete graph ($|S| \ge 2$), $R \in \mathcal{R}_{\mathrm{SI}}$ in full $\mathcal{R}$** | $[R]_{\equiv_{\mathrm{ord}}} = \mathbb{R}_{>0} R + V_0$ for all $R \in \mathcal{R}_{\mathrm{SI}}$ **iff $\gamma \ge 1/2$** (fails for $\gamma \in [1/3, 1/2)$ via non-constant $\Phi$ on $S_0$) | Cor. 3.3(3) |
| **Multi-state SCC with two self-loops, $\gamma < 1/2$** | Non-affine equivalents exist for every $\gamma < 1/2$ (**sharpness of $\gamma = 1/2$** and of $\operatorname{int}(K^C) \neq \emptyset$) | Cor. 3.4 |
| **Finite lookahead $D$ ($\iff$ tie-free $\iff$ open cone when $\gamma < 1/2$)** | Exact finite open polyhedral cone $\{ R' : \langle R', d \rangle > 0\; \forall d \in \mathcal{F}_D(R) \}$ (prefix + lasso facets) | Lemmas 7.2–7.3, Theorem 4 |
| **Finite $\Xi$ (every edge-containing SCC has out-degree $1$)** | Open face of the finite central hyperplane arrangement $\mathcal{A}(\mathcal{M})$ | Theorem 4(2) |
| **Low-entropy / Cantor SCCs (occurs for *every* $\gamma \in (0, 1)$)** | Non-semialgebraic fractal partition; cardinal rigidity strictly reduces the open Infinite Target Discounted-Sum Problem $t \in C_{\gamma^L}$ | Theorem 5 |

---

## References

- David Abel, Will Dabney, Anna Harutyunyan, Mark K. Ho, Michael L. Littman, Doina Precup, and Satinder Singh (2021). *On the Expressivity of Markov Reward.* Advances in Neural Information Processing Systems (NeurIPS 2021).
- Suguman Bansal, Swarat Chaudhuri, and Moshe Y. Vardi (2022). *Comparator Automata in Quantitative Verification.* Logical Methods in Computer Science 18(3):1–28.
- Udi Boker, Thomas A. Henzinger, and Jan Otop (2015 / 2025). *The Target Discounted-Sum Problem.* Proceedings of the 30th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2015), pp. 750–761 (DOI: `10.1109/LICS.2015.74`); expanded archival manuscript `arXiv:2511.22979`.
- Tjalling C. Koopmans (1960). *Stationary Ordinal Utility and Impatience.* Econometrica 28(2):287–309.
- R. Daniel Mauldin and S. C. Williams (1988). *Hausdorff Dimension in Graph Directed Constructions.* Transactions of the American Mathematical Society 309(2):811–829.
- Joar Skalse and Alessandro Abate (2023). *On the Limitations of Markovian Rewards to Express Multi-Objective, Risk-Sensitive, and Modal Tasks.* Proceedings of the 39th Conference on Uncertainty in Artificial Intelligence (UAI 2023), PMLR 216:1974–1984.
- Joar Skalse, Matthew Farrugia-Roberts, Stuart Russell, Alessandro Abate, and Adam Gleave (2023). *Invariance in Policy Optimisation and Partial Identifiability in Reward Learning.* Proceedings of the 40th International Conference on Machine Learning (ICML 2023), PMLR 202:32033–32058 (original preprint `arXiv:2203.07475v1`, March 2022).
