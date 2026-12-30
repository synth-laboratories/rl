# Learning which server works

Two systems each have 200 queues, two servers and 200 links. Each queue can use just one server. In the first system the servers each look after 100 queues. In the second one server looks after a single queue and the other looks after 199.

These systems can have very different worst-case backlogs. To see the scale of the difference, replace 100 by $m$ and let the traffic slack $\varepsilon$ be at most $1/(8m)$. The proposed analysis gives order $1/(m\varepsilon)$ for the balanced network and $1/\varepsilon$ for the unbalanced one. Each of the many queues using a common server reserves a margin. On a dedicated server a single queue can use nearly all the capacity.

## How much can uncertainty cost?

In a general network, a queue may have many choices with unknown success probabilities. Let $M$ be the number of links, $N$ the number of queues and $K$ the number of servers. The proposed policy keeps the expected total number of waiting jobs, averaged over **every prefix**, below a constant times $M/\varepsilon$. It works both with matchings and when multiple servers can attempt different jobs in the same queue.

For $N,K\ge2$ the manuscript gives the worst case over graphs with the same counts, for sufficiently small slack compared with $\min(1,K/N)$. Its order is
$$
 \frac{\min\{M,M-N+K,K^2\}}{\varepsilon}.
$$
In particular, if there are at least as many servers as queues, the edge bound is sharp. With many more queues the number of servers can be a better guide. The manuscript gives a separate result for a single server.

## How the policy learns

Imagine a scheduler that knows the rates. On any one link, how many jobs per slot would it successfully serve? The proof uses uncertainty about this quantity. A successful observation gives evidence about both the usefulness of the link and whether it is worth trying. The resulting decision rule solves a convex problem. It uses past arrivals to give busy queues a different scale from quiet ones.

The question's formula counts ordinary congestion as well as learning. The [source paper, equation (6)](https://arxiv.org/pdf/2308.07817v1#page=9) subtracts a comparison policy. The manuscript checks that the cost of learning alone can still have the stated order on large complete square networks.

For individual networks the proposed method of approximating the exact value can require extremely large games. The [formal scope](review/scope.md) covers part of the decision argument. Human review and priority are pending.
