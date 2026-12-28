# Why endpoints can miss the worst case

Work in the scaled two-action family of §4 of the [manuscript](manuscript.md). Put \(q=7/64\), \(s_r=\sqrt{1-r^2}\), and
\[
 f_r(p)=r(p-q)-s_r|p-q|,\qquad 0\le p\le1 .
\]
A challenger selects any \(p'\in[0,1]\) and earns advantage \(f_r(p')-f_r(p)\).

1. Which \(p\) minimizes the worst advantage at \(r=-1,1\)?
2. At this \(p\), evaluate the advantage of \(p'=0\) and \(r=-15/17\).
3. Why can no choice of \(p\) have worst regret below \(17/32\) on the full interval?

## Answer key

The two endpoint regrets are \(p\) and \(1-p\). They balance at \(1/2\).

The stated correlation has \(s_r=8/17\). At \(p=1/2\) the challenger gains
\[
 \frac{15}{17}\frac12+\frac8{17}\left(\frac12-2q\right)
 =\frac{39}{68}.
\]
This exceeds both \(1/2\) and \(17/32\).

For \(p\le15/32\) the positive endpoint alone yields at least \(17/32\). For \(p\ge15/32\), the challenger at zero with \(r=-15/17\) earns \((23p-16q)/17\), increasing from \(17/32\). The manuscript checks that no other challenger earns more at the crossing, completing the argument for optimality.
