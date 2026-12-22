# How does the replay mix change the next policy?

A learner sees two rooms, left and right. Either action places it in the named room. Starts and commands are independent and uniform. The command stays fixed. The probabilities of choosing left from the two rooms are $(1/4,3/4)$ for a left command and $(1/2,1/8)$ for a right command. Let the discount be $24/25$. A clock stops with probability $1/25$ before each move, independently of the trajectory.

## Questions

1. For a fixed command let $(u,v)$ be its pair of action probabilities. If the initial left probability is $x$, find the chance of being on the left when the clock stops. Evaluate it under each command for $x=1$, $0$ and $1/2$.
2. At the clock time, observe the current room and the move the collector would make. If both are left, what is the probability of a left command? How does the answer change if the move is right?
3. Start a fresh clock in the room reached by the observed move. Average the probability of stopping on the left using the command weights from question 2. Which move wins? Repeat for an observation starting on the right.
4. Derive the updated policy and compute its match rate and the original one. For a Gaussian kernel on the coordinates zero and one with bandwidth $\sigma$, how does the return change?
5. Keep evaluation uniform. Change the training set so one trajectory in ten has a left command, preserving the conditional laws. Does the same policy win? Would adding more data at the old mix change the exact score?

## Worked answers

**1.** The left probability evolves by $x_{n+1}=v+(u-v)x_n$. Multiplying by the clock probabilities and summing gives
$$
 D(x)=\frac{(1-\gamma)x+\gamma v}{1-\gamma(u-v)}.
$$
The three values are $19/37,18/37,1/2$ under the left command and $1/4,3/16,7/32$ under the right command.

**2.** At the left room, the two command weights before normalization are proportional to $(1/2)(1/4)$ and $(7/32)(1/2)$ for a left move. The equal prior cancels. The posterior probability of a left command is $8/15$. For a right move the weights are proportional to $(1/2)(3/4)$ and $(7/32)(1/2)$, giving $24/31$.

**3.** From the left room, compare
$$
 \frac{8}{15}\frac{19}{37}+\frac{7}{15}\frac14
 \quad\text{and}\quad
 \frac{24}{31}\frac{18}{37}+\frac{7}{31}\frac{3}{16}.
$$
The second is larger by $2609/91760$. The move to the right wins for a left goal. Starting on the right, the posterior weights for a left command are $96/121$ and $32/207$. The two scores are about $0.459$ and $0.234$, so the move to the left wins.

**4.** For right goals the continuation match probabilities are the complements of those for left goals. The two full Gaussian scores for opposite goals sum to $1+e^{-1/(2\sigma^2)}$. The updated policy switches for a left goal and stays for a right goal. It matches with probability $1/2$ at every step. Originally the match rate was $(1/2+25/32)/2=41/64$. The Gaussian return falls by $9(1-e^{-1/(2\sigma^2)})/64$.

**5.** No. For each observed state and action pair, divide the previous odds of a left command by nine. At the left room this changes the two posterior probabilities to $8/71$ and $8/29$. Substituting them into question 3 gives a higher score for moving left. The right room still favors moving left for a left goal, as the [positive right-room gap](manuscript.md) shows. The new policy always goes to its goal. Its sole chance to miss is at time zero, with probability $(1/25)(1/2)=1/50$. More observations at the old mix leave the exact population score unchanged.
