# Diagnose a cycling policy

A state has three action probabilities $p=(0.141,0.00575,0.85325)$, the softmax of logits $x$. The action with best exact continuation value is action zero. Update the logits to $x+h(e_0-p)$. Throughout the example $\gamma=0.9999$.

## Questions

1. With $h=32$, how do the log odds of action one against action two change? What if both nongreedy logits were reduced equally?
2. Two updates with labels zero and one have produced logits $z$ with $z-x=(A,B,-A-B)$ and $A,B>0$. What condition on $w=\sigma(z)$ lets a third update with label two recover $x$? What step works?
3. Six successor states have three-phase value profiles equal to the permutations of $(0,1/2,1)$. Can a single fixed transition row have expected successor values $(1/4,1/2,3/4)$ over the phases? Exhibit one.
4. The true action gap in a row is greater than $0.0005$. If all rewards change by at most $10^{-9}$, could this reverse the ranking of the winner for a fixed policy?
5. Each state receives a strictly positive weight on every step. Does that alone imply divergent cumulative effective weight? Why does the construction give divergence?
6. A tabular policy has forty actions, but only two are ever picked as greedy labels after some finite time in each state. Under exact evaluation and the coverage condition, could it have the same kind of cycle? Which part of the proof establishes the answer?

## Answer key

1. The change is $32(0.85325-0.00575)=27.12$. The rare wrong action improves enormously relative to the common wrong one. Equal reductions would leave their log odds fixed.
2. The two decreases must obey $h_2w_0=A$ and $h_2w_1=B$. Thus $w_0/w_1=A/B$ is necessary and sufficient. Take $h_2=A/w_0$. The logits have invariant sum, which supplies the third equation.
3. Yes. Use weight $3/4$ on $(0,1/2,1)$ and $1/4$ on $(1,1/2,0)$. The same weights give the requested expectation at all three phases.
4. No. Discounting bounds the absolute change of each action value by $10^{-9}/(1-\gamma)=10^{-5}$. A gap can shrink by at most twice this.
5. No. A single state could get a positive summable sequence even at unit scalar step. In the example a fixed positive scalar multiplies positive shares repeating every three steps. Every three steps supply the same positive amount.
6. No. The [written argument in Section 9](manuscript.md) conditions on the recurrent labels and shows the values converge to the optimum. This part is outside the Lean certificate.
