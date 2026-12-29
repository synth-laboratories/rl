# A comparator at an angle

Let $d=2$, $W=I/2$ and $L=\operatorname{diag}(0,1)$. Put $u=(\sqrt{3}/2,1/2)^\top$, $U=uu^\top$ and $X=\operatorname{tr}(WL)I-L$.

1. Check that $U$ is a valid comparator. Do $U$ and $L$ commute?
2. Compare $\operatorname{tr}(U X^2)$ and $(\operatorname{tr}(U X))^2$. What does their difference measure?
3. Start one account at $Z=W$ with rate $\eta=1/2$. Compute $\exp(\log Z+\log(I+\eta X))$ and its trace. Which commutation relation did this computation use?
4. For two arbitrary accounts $Z_i$ with positive rates $\eta_i$, assume $I+\eta_i X$ is positive definite for each rate. Suppose the update satisfies $\operatorname{tr}Z_i^+\le\operatorname{tr}Z_i+\eta_i\operatorname{tr}(Z_iX)$. How should one choose $W$ before seeing the loss so that the two linear terms cancel for every $L$?

## Answer key

1. The vector $u$ has norm one. Its projector is positive semidefinite and has trace one. Its off-diagonal entries are $\sqrt{3}/4$, so the $(1,2)$ entries of $UL$ and $LU$ are $\sqrt{3}/4$ and zero.
2. The eigenvalues of $X$ are $1/2$ and $-1/2$, with probabilities $3/4$ and $1/4$ under $U$ in this basis. The second moment is $1/4$. The mean is $1/4$, whose square is $1/16$. The gap $3/16$ is the variance of that two-point distribution. A rank-one comparator can have a strict gap.
3. The initial account is a scalar multiple of the identity, so it commutes with $X$. The update is $Z(I+\eta X)=\operatorname{diag}(5/8,3/8)$, of trace one. This calculation needs no commutation between $U$ and $L$. In subsequent rounds the account may fail to commute with the increment, and the proof uses Golden–Thompson.
4. Take $M=\sum_i\eta_i Z_i$ and $W=M/\operatorname{tr}M$. Then
$$
 \sum_i\eta_i\operatorname{tr}(Z_iX)
 =\operatorname{tr}(M)\operatorname{tr}(WL)-\operatorname{tr}(ML)=0.
$$
Consequently the sum of the two updated traces is at most the starting sum. This calculation permits an arbitrary finite number of active accounts.
