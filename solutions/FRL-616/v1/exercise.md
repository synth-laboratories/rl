# A row hides a column

There are $A\ge2$ rows and $B\ge4$ columns. One row $i$ pays one everywhere except in column $j$, where it pays zero. A different row $l$ pays $\theta\in\{0,1\}$ at $j$ and zero elsewhere. Every remaining row pays zero. The row player maximizes.

1. For a column strategy assigning mass $t$ to $j$, compute the best response. Find a saddle in each case.
2. Given $j$ and $t$, predict zero for $t\ge 3/4$ and one otherwise. Show that a mistake implies a loss of at least $1/4$ for the column player.
3. Suppose you observe one noisy entry per play, with mean equal to the corresponding payoff. Which collections of averages would you ask for in three successive batches? Why can a choice of experiments for the second batch have difficulty locating $(l,j)$?

## Answer key

The best response pays $\max\{1-t,\theta t\}$. At zero, assigning all mass to $j$ secures value zero and row $l$ guarantees it. At one, put half the mass on $j$ and the rest on any other column. Mixing $i,l$ equally secures the value $1/2$.

A mistake at zero implies $1-t>1/4$. A mistake at one implies $t-1/2\ge1/4$.

First estimate the row averages against uniform columns. Row $i$ averages at least $3/4$ while any other row averages at most $1/4$. Next sample the entries in row $i$ to find its exception $j$. Then sample the remaining rows against $j$ to detect the bit and, when needed, find $l$. At the start of the second batch, knowing $i$ alone still leaves the pair $(l,j)$ unspecified. This observation motivates the proof. A sample lower bound also has to account for accidentally testing that pair and for partial information about $j$ from the first batch.
