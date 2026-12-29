# Exercise · One change, many possible switches

## Sampling improving states

There are $b>0$ improving states at the current policy. Empty trials leave the policy unchanged. The set of improving states stays fixed until there is a change.

1. At every trial mark each improving state independently with probability $1/2$. Find the distribution of the first nonempty subset and the expected number of trials up to that point. Evaluate the probability of switching exactly one state when $b=3$.
2. Now choose a uniform $k$-subset, where $1\le k\le b$. A set $R$ of $q$ improving states is being watched. With $s=k/b$, prove that the probability of marking every member is at most $s^q$. Bound the probability of missing all of them. Does the argument still work if the size is chosen after seeing the history?

## Timing a passage

In each trial the new watch set has $q$ members and is chosen before the marks. Write $Z$ for the number marked. Assume the joint bounds from question 2 for each subset of the watch set. The conditional value $s$ may vary from trial to trial in $[1/N,1]$.

3. Prove that $\mathbb E[2^{-Z}]\le(1-s/2)^q$ conditional on the information just before marking. Why would marginal probabilities alone be insufficient?
4. Stop on first reaching $\sum s\ge u$ with $u>0$ and write $W=\sum Z$. Bound $\Pr(W\le qu/8)$ by $\exp(-3qu/8)$. Explain why optional stopping causes no integrability issue here.

## Repairing a word

A symbol occurs in 32 labeled checks. A set $E$ of $s$ faulty symbols meets at least $30s$ distinct checks. Let $r_j$ be the number of affected symbols in check $j$.

5. Bound the total incidences in checks with $r_j\ge2$, then the number of faulty symbols with at least twelve such incidences. Why does this argument leave a question about formerly correct symbols?
6. Suppose the same expansion estimate applies to $E\cup U$, where $U$ has $u'$ formerly correct symbols each sharing at least twelve checks with $E$. Prove $5u'\le s$. If expansion is guaranteed only up to $8c$ symbols with $s\le c$, explain how to handle a larger suspect set.

## Answer key

1. Each fixed nonempty subset is the first change with probability $\sum_{r\ge0}2^{-br}2^{-b}=1/(2^b-1)$. The number of trials has a geometric distribution with mean $1/(1-2^{-b})$. At $b=3$, three of the seven nonempty subsets are singletons, giving $3/7$.
2. For $q>k$ the first event is impossible. Otherwise the probability is $\prod_{j=0}^{q-1}(k-j)/(b-j)\le(k/b)^q$. The complementary sample is uniform of size $b-k$, so missing the set has probability at most $(1-s)^q$. Condition on the history and the chosen size. The draw must still be uniform under that conditioning.
3. With miss indicators $M_i$, expand $\prod_{i\in R}(1+M_i)/2^q$. Each subset term has expectation at most $(1-s)^{|S|}/2^q$, giving the bound. For two positions marked or missed together with equal probability, the expectation is $5/8$, larger than $(3/4)^2$ despite the correct marginals.
4. The running value $2^{-W}\exp(q\sum s/2)$ is a nonnegative supermartingale by part 3 and $1-t\le e^{-t}$. The stopping time is at most $\lceil Nu\rceil$. Summing the one-step inequalities up to that bound gives $\mathbb E[2^{-W}]\le\exp(-qu/2)$. On the stated event $2^{-W}\ge 2^{-qu/8}$. Apply Markov's inequality and use $\log 2\le1$.
5. The excess $\sum_{j:r_j>0}(r_j-1)$ is at most $32s-30s=2s$. Each $r_j\ge2$ satisfies $r_j\le2(r_j-1)$, giving at most $4s$ incidences and at most $s/3$ such symbols. A correct symbol can share many checks with $E$ while contributing no affected incidence to this count.
6. The union meets at most $32s+20u'$ checks because each added symbol brings at most twenty new ones. Comparing with $30(s+u')$ gives $5u'\le s$. When $s>0$, a violation already occurs on $\lfloor s/5\rfloor+1$ suspect symbols. The smaller union lies in range. When $s=0$, no symbol can share a check with $E$.
