# FRL-148: a small change in dynamics and constraints exposes a hidden reward difference

Model-generated. No human has reviewed it.

**Answer.** Yes. The displayed statement holds for every source instance. Two theorems are proved, both also in Lean.

- **Theorem A** (`frl148`, steps 1 to 4): the statement as posed, for every source instance. A change in one row of the transition law is enough. The thresholds stay at b₀ by choice; the same kernel and the same rewards also work for every threshold vector close to b₀ (`frl148_uniform`).
- **Theorem B** (`frl148_fixed_pair`, step 5): if the expert lies in the interior of the domain of f, then one fixed pair of rewards in C works for every ε, and its two rewards can be as close to each other as we like. So the effect does not come from huge rewards.

## The source of the question, and why this statement is the right one

The paper is Schlaginhaufen and Kamgarpour, *Identifiability and Generalizability in Constrained Inverse Reinforcement Learning* (ICML 2023, [paper](https://proceedings.mlr.press/v202/schlaginhaufen23a/schlaginhaufen23a.pdf), [arXiv:2306.00629](https://arxiv.org/abs/2306.00629)).

- **Definition 4.11** says that inverse reinforcement learning generalizes to a set of transition laws 𝒫 and a set of thresholds ℬ if any two rewards that explain the expert at (P₀,b₀) have the same optimal occupancies for all P in 𝒫 and all b in ℬ. So it does *not* generalize when one pair of rewards in C differs at one (P,b) in 𝒫 × ℬ.
- **Corollary 4.13** proves that it does not generalize for a neighborhood 𝒫 of P₀ and **all** thresholds, ℬ = ℝᵏ.
- **Footnote 5** says: "For the unrestricted reward class R = Rⁿᵐ, we expect the same result to hold even if B is only a neighborhood of constraint thresholds. However, a rigorous proof would require continuity of P → RL(r), which we leave open to future work."

Put the footnote into Definition 4.11: for every neighborhood of P₀ and every neighborhood of b₀ there are r, r' in C and (P,b) in these neighborhoods with different optimal occupancies. This is the displayed statement, and Theorem A proves it.

**What the paper covers already.** Without costs the thresholds play no role, and Corollary 4.13 is then the full answer. In its proof (Appendix C.6) the thresholds are taken so large that no cost is active. The new part here is the case with costs and thresholds that stay near b₀.

## Notation

- P is a transition law, ν the start law, γ in (0,1) the discount, Ψ the cost table, and μ(s,a) an occupancy.
- The flow of μ under P is Flow_P(μ)(s) = Σ_a μ(s,a) − γ Σ_{s',a} P(s | s',a) μ(s',a).
- **Fact 1.** μ is the normalized discounted occupancy of some stationary policy under P exactly when μ ≥ 0 and Flow_P(μ) = (1−γ)ν. This is known (Puterman 1994). The Lean file proves it from the discounted series.
- **Fact 2.** For one fixed action rule σ : S → A and every g : S → ℝ, there are state weights x such that the table Lx, which puts x(s) on (s, σ(s)) and 0 elsewhere, has Flow_P(Lx) = g. Reason: the equation is x = g + γ Qᵀx, where Q is a stochastic matrix. In the sum of absolute values, γQᵀ shrinks every vector by the factor γ < 1, so the linear map x ↦ x − γQᵀx has kernel zero and is onto.

The weights x may be negative. We only add small multiples of Lx to positive tables.

## Step 1. Choose the kernel

Let μ₀ be the source occupancy that is positive and satisfies all costs strictly. Take any state s₀ and two actions a₀ ≠ a₁. Let σ always choose a₁. There is a state s₁ with P₀(s₁ | s₀,a₀) < 1, because there are at least two states.

Put d = δ_{s₁} − P₀(· | s₀,a₀), so d(s₁) > 0. For η in (0,1) let P be equal to P₀ except in the row (s₀,a₀), where

    P(· | s₀,a₀) = P₀(· | s₀,a₀) + η d = (1−η) P₀(· | s₀,a₀) + η δ_{s₁}.

This row is a probability vector. No assumption on zeros of P₀ is needed; P₀ can be deterministic. In every norm, ‖P − P₀‖ = η · constant, so it is below ε for small η. For every table μ,

    Flow_P(μ) = Flow_{P₀}(μ) − γ η μ(s₀,a₀) d.                                  (1)

## Step 2. Two feasible points at the target

Take x from Fact 2 with Flow_{P₀}(Lx) = d, and put

    μ_a = μ₀ + η γ μ₀(s₀,a₀) Lx.

Lx is zero at (s₀,a₀), so μ_a(s₀,a₀) = μ₀(s₀,a₀). By (1), Flow_P(μ_a) = (1−γ)ν + ηγμ₀(s₀,a₀)d − γημ₀(s₀,a₀)d = (1−γ)ν. For small η the table μ_a is positive and satisfies all costs strictly, because μ₀ does. Fix such an η.

Now let e be the table with 1 at (s₀,a₀) and 0 elsewhere. Take y with Flow_{P₀}(Ly) = Flow_P(e) and put h = e − Ly. Since Ly is zero at (s₀,a₀), its flows under P and P₀ are the same, so Flow_P(h) = 0, and h(s₀,a₀) = 1. For small τ > 0 the table

    μ_b = μ_a + τ h

is also positive, satisfies all costs strictly and has the right flow. So μ_a and μ_b lie in F(P,b₀), and they lie in F(P,b) for every b close to b₀. Their masses at (s₀,a₀) differ by τ.

## Step 3. The two rewards

Let w(s,a) = 1{s = s₁} − γ P₀(s₁ | s,a). This is potential shaping with the indicator of s₁. For every μ,

    Σ w μ = Flow_{P₀}(μ)(s₁).

On F(P₀,b₀) this is the constant (1−γ)ν(s₁). Take any r₀ in C and any real T. Then r₀ + T w has the same source maximizer as r₀, so it is in C. This is the only fact about C that we use, so an expert on an active cost constraint is no special case.

On F(P,b), (1) gives

    Σ w μ = (1−γ)ν(s₁) + c μ(s₀,a₀),   with c = γ η d(s₁) > 0.                 (2)

So shaping that was invisible at the source rewards visits to (s₀,a₀) at the target. Let J(μ) = Σ r₀μ − f(μ). This function is continuous on the compact simplex, so |J| ≤ B there. Put

    T = (4B+1)/(cτ),    r = r₀ + T w,    r' = r₀ − T w.

## Step 4. The maximizers differ

F(P,b) is nonempty, compact and convex, and f is continuous and strictly convex, so each of r and r' has exactly one maximizer. Suppose that both have the same maximizer μ. Compare μ with μ_b under r and with μ_a under r', and use (2):

    J(μ_b) + T c μ_b(s₀,a₀) ≤ J(μ) + T c μ(s₀,a₀),
    J(μ_a) − T c μ_a(s₀,a₀) ≤ J(μ) − T c μ(s₀,a₀).

Add them. The terms with μ(s₀,a₀) cancel, and the result is J(μ_a) + J(μ_b) + T c τ ≤ 2 J(μ). Therefore 4B + 1 = T c τ ≤ 4B. This is a contradiction, so the maximizers differ. ∎

## Step 5. One fixed pair of rewards for every ε (Theorem B)

Assume that μᴱ lies in the interior of the domain X of f.

**The expert is positive.** Suppose that μᴱ has a zero entry. Let μ₀ be the positive source occupancy. A small step from μᴱ away from μ₀, along the line through both, makes that entry negative. So μᴱ is on the relative boundary of the source occupancy polytope. By assumption ‖∇f(x)‖ → ∞ when x in the interior of X goes to μᴱ. But f is convex and its gradient is bounded near μᴱ: if |f| ≤ M on a ball of radius 2d > 0 around μᴱ inside X, then f(x ± du) ≥ f(x) ± d ∇f(x)·u gives |∇f(x)·u| ≤ 2M/d for every x in the ball of radius d and every unit vector u. This is a contradiction, also when the limit is read with x ≠ μᴱ.

**The pair.** Let s = ∇f(μᴱ) and J(μ) = Σ sμ − f(μ). By strict convexity, μᴱ is the only maximizer of J on all of X. So s is in C. By step 3, s' = s + tw is in C for every t. Fix any t > 0. The distance from s to s' is t times a constant, so it can be as small as we like. The pair s, s' does not depend on ε.

**The target.** Given ε, raise every threshold by the same δ > 0 with ‖b − b₀‖ < ε. Now the costs of μᴱ are strictly below b, also when some of them equal b₀. Use the kernel P of step 1 with a small η. As in step 2, μ̃ = μᴱ + ηγμᴱ(s₀,a₀) Lx is feasible at the target.

**Both optima stay near the expert.** Let U be the set of all μ in the interior of X that are positive and satisfy the costs strictly for b. U is a neighborhood of μᴱ. The simplex without the interior of U is compact, so there is κ > 0 with J ≤ J(μᴱ) − κ on the simplex outside U. By (2), on the target set the reward s + t'w differs from s by a constant plus t'cμ(s₀,a₀), where 0 ≤ t' ≤ t and c = γηd(s₁). So a maximizer μ* of s or of s' at the target satisfies J(μ*) ≥ J(μ̃) − tc. For small η, J(μ̃) > J(μᴱ) − κ/2 and tc < κ/2. Hence J(μ*) > J(μᴱ) − κ, and μ* is in U.

**The optima differ.** Suppose that s and s' have the same maximizer μ*. It is positive, its costs are strictly below b, and it is in the interior of X. Let h be the direction of step 2, with Flow_P(h) = 0 and h(s₀,a₀) = 1. Then μ* + τh is feasible for all small τ of both signs, so the derivative along h is zero for both rewards:

    Σ s h = ∇f(μ*)·h    and    Σ s h + t Σ w h = ∇f(μ*)·h.

So t Σ w h = 0. But by (1), Σ w h = Flow_{P₀}(h)(s₁) = c h(s₀,a₀) = c > 0. This is a contradiction. ∎

Here the neighborhood of thresholds has a real use: raising the limits a little switches off the costs that are active at the expert.

## What the proofs use, and what they do not

- Theorem A does not use that f is differentiable, that its gradient diverges, or that its domain is closed. Strict convexity is used only to make each maximizer unique. If f is only continuous on the simplex, the argument shows that the two sets of maximizers have no common point.
- Theorem A uses one source occupancy that is positive and strictly feasible, two states, two actions, and γ in (0,1).
- Neither proof needs the continuity of the map from P to the optimal occupancy that the footnote mentions. In Theorem A the factor T takes over the objective. In Theorem B the margin κ at the expert is enough.
- Theorem B uses differentiability at the expert and near it, and the diverging gradient only to show that the expert is positive.

## Limits

- In Theorem A the rewards grow when ε becomes small: T grows like 1/(ητ). Theorem B shows that this growth is not necessary when the expert is in the interior of the domain. It covers each bounded reward class that contains s = ∇f(μᴱ) and s + tw for some t ≠ 0. For other bounded classes nothing is claimed.
- In Theorem B the first reward is a special one, the gradient at the expert. Not every reward in C can take its place. Example: two states, two actions, a positive expert in the interior of the domain, and two costs that are both active at the expert and whose normals are linearly independent modulo the flow equations, so that the expert is a corner of the feasible set. Take a reward in C with both multipliers strictly positive. At every target that is near enough, this reward and all rewards close to it then have the same corner of that target as optimum. The corner itself can move with the target. (This remark is not checked in Lean.)
- If the expert is not in the interior of the domain (for example when the domain is only the simplex, which has no interior), Theorem B says nothing and Theorem A still holds.
- For a fixed pair the difference between the two optimal occupancies goes to 0 with ε when the distances of the question are measured in genuine norms, because both converge to the expert. (This remark is not checked in Lean.) This agrees with the approximate transfer near P₀ in Theorem 3.11 of the 2024 paper of the same authors. Only equality fails.
- The change in the transition law matters. Suppose that P = P₀, the expert is positive and satisfies the source costs strictly, and the expert is in the interior of the domain. Then, by Theorem 4.5 of the paper, C is ∇f(μᴱ) plus all shapings of P₀. All these rewards differ by a constant on every F(P₀,b), so changing the thresholds alone shows nothing. (This remark is not checked in Lean.)
