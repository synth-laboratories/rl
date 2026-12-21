# Is choosing the best scores beyond a planning window NP-hard?

**Yes.** Even a game with three moves and two buttons can make this problem hard. The planner can see exactly what each button will do for the next two moves. To decide what to do now, it assigns a score to each state just beyond that window.

## Why the first plan can miss a good opportunity

Imagine a coin that pays one point for heads and zero for tails. One route sends you straight to the coin with a small bonus. Another lets you wait until you see the toss, then choose between the coin and a guaranteed quarter point.

The flexible route earns one point on heads and a quarter point on tails. Its average is $5/8$. The direct route earns $1/2$ plus a bonus smaller than $1/8$. You would like to take the flexible route. But on the first move, the planner must compare its options using fixed scores. It cannot yet see the toss.

## How three comparisons can clash

Suppose three different coin states are called A, B and C. Each has the same payoff law. To get the better route in three different situations, the planner would like to score A above B, B above C and C above A. No table can do all three.

It might try assigning a very high score to the guaranteed quarter point. So the game also offers a second kind of choice, equally often. Here it sends you directly to a coin or directly to the quarter point. Inflating the safe score can make you give up a fair coin. That mistake costs $1/4$ on average, more than the gain from the first choice.

## What makes the problem hard

Give each arrow in a directed graph this pair of choices. The best score table gets credit for exactly as many arrows as can point downhill in a single ordering. On the triangle the answer is two. On arbitrary graphs, finding that number is NP-hard.

The environment is known and the game is short. The difficulty comes from using **one table across many decisions**. The [proof](manuscript.md) gives the exact best return and explains why ties cannot improve it.
