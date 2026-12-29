# How can the witness change?

Consider a learner with two features and two possible inputs $x_+=(1/2,1/2)$ and $x_-=(1/2,-1/2)$. At each input a nonnegative estimated width can only decrease. Three successive decreases are represented by
$$
 v_1=(8,7),\qquad v_2=(6,-6),\qquad v_3=(1,0).
$$
The decrease at $x$ in round $j$ is $x^\top v_j$. Let $f_j(x)=\sum_{i\ge j}x^\top v_i$, with $f_4=0$.

1. Check that the decreases are nonnegative at both inputs. With $\rho=1/2$ and $\alpha=1/4$, find a witness to $f_j(x)>(1+\rho)f_{j+1}(x)+\alpha$ for each round.
2. A reverse construction begins with the square $C_4=[-1/8,1/8]^2$ and forms $C_j=C_{j+1}+[-v_j,v_j]$. Let $h_C(x)=\max_{y\in C}x^\top y$. Express $h_{C_{j+1}}(x)$ in terms of $f_{j+1}(x)$ at the two inputs. Show $x^\top v_j>\rho h_{C_{j+1}}(x)$ at the witnesses.
3. Explain why adding each segment multiplies the area by at least $1+\rho$. Why use reverse order?

## Answer key

1. At $x_+$ the decreases are $15/2,0,1/2$. At $x_-$ they are $1/2,6,1/2$. Suitable witnesses are $x_+,x_-,x_+$ in order. The first two comparisons are $15/2>1/2$ and $6>1/2$ for the decrease versus $\rho f_{j+1}+\alpha$. The last one is $1/2>1/4$.
2. The square contributes $1/8$. Each remaining segment contributes $|x^\top v_i|=x^\top v_i$. Thus $h_{C_{j+1}}(x)=1/8+f_{j+1}(x)$, and the claim follows from $\alpha>\rho/8$.
3. On a line parallel to $v_j$ an old chord has length at most $2h_{C_{j+1}}(x)\|v_j\|/(x^\top v_j)$. The witness makes this at most $2\|v_j\|/\rho$. Adding the segment increases its length by $2\|v_j\|$. Integrate along parallel lines to get the area comparison. The sum of the **later** decreases is bounded at the witness. There is no comparable bound on the earlier decreases there. Working backward puts exactly the later segments in the old body.
