# Exercise · Strict records and a hidden walk

## Two ranks

A player requests a rank in \(\{1,2\}\). A rule then chooses \(w>0\). At any prefix the player may stop and collect the larger of two sums. The first adds the weights of ranks strictly below every later rank. The second adds the reciprocal weights of ranks strictly above every later rank. The last rank contributes to both. The horizon is two.

1. Given first rank \(1\) and weight \(a\), what can the player collect by stopping? What happens if the next rank is \(1\) again?
2. If the next rank is \(2\), what constraints does a guaranteed cost at most \(t\) impose on \(a\) and the new weight \(b\)?
3. Prove that the minimax cost is \(\sqrt{2}\). Give an optimal rule after either first request.
4. A block \(U\) stores \(F_U(k)\), the sum over its strict lower records with rank below \(k\). What is \(F_{UV}(k)\) when the next block \(V\) has minimum rank \(l\)? Test the formula on the tie in question 1.

5. Let an observed walk have independent innovations \(X_{i+1}-\rho X_i\) of law \(N(0,\omega^2)\), each independent of the observed past through time \(i\). A second walk \(Y\) is hidden. For a real \(b_i\) computed from \(X_1,\ldots,X_i\), why can the test multiply by \(\exp\{b_i(X_{i+1}-\rho X_i)-\omega^2 b_i^2/2\}\) at step \(i\)? Which quantities in the paper may depend on \(Y_i\)?
6. The paper finds \(5-7\gamma^\star\le e-(2\gamma^\star-1)B\), where \(0.42<B<0.43\). Why does a positive evaluation of \(5-7t-e+(2t-1)B\) at \(t=0.580275433\) establish a **lower** bound on the exponent?

## Answer key

1. The first prefix pays \(\max(a,1/a)\). After a tie the old record disappears from both sums. A new weight of one therefore gives a payoff of one, independent of \(a\).
2. The scores are \(a+b\) and \(1/b\). Stopping at the first step requires \(a\ge1/t\), and continuing requires \(b\ge1/t\) and \(a+b\le t\).
3. Thus \(t\ge 2/t\). Take \(a=b=1/\sqrt{2}\) on the increasing path, with weight one on a tie. After first rank \(2\), use reciprocal weights on the reflected path. This reaches \(\sqrt{2}\) in the worst case. This example appears in [Noarov, Example 2.4](https://arxiv.org/pdf/2612.31356v1#page=26).
4. Earlier records must pass the new strict threshold \(l\), so \(F_{UV}(k)=F_U(\min(k,l))+F_V(k)\). For a repeated \(1\) the first contribution is zero even when \(k>1\). Using a weak comparison would overcount.
5. Conditional on the observed history the multiplier has expectation one by the Gaussian exponential moment formula. Iteration gives expectation one for the product, even for unbounded polynomial functions of the history. The change of law and the two auxiliary test polynomials per memory may use both walks. The likelihood multiplier must use the observed walk alone.
6. The affine function has slope \(2B-7<0\) and is nonpositive at \(\gamma^\star\). Positivity at \(t\) forces \(t<\gamma^\star\). The separate obstruction in Part C concerns the strength of an upper-bound argument. It does not imply that \(\gamma^\star>3/5\).

[Paper](manuscript.md) · [Formal scope](review/scope.md)
