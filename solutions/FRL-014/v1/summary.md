# How much must a controller remember?

**Yes.** The known bound is tight for every fixed sensor guarantee strictly between zero and one. In the worst case, the controller must retain on the order of $(\log K)^2$ bits to get within any fixed positive error of the best expected score. Here $K$ caps the horizon and the numbers of states, actions and observations. At a guarantee of one, the current observation and clock suffice.

## A game of delayed recall

Imagine a screen that shows eight numbers, each between zero and three. After the last number disappears, you learn which position matters. You must enter the number you saw there, one bit at a time. A mistake ends the game.

The machine can run the game with very little memory. It chooses the secret position and the answer in advance, then supplies fresh random numbers at the other positions. To you the list looks exactly like eight independent random draws. If you want to be right every time, you have to prepare for all eight possible questions. The machine only has to prepare for one.

## What if the machine usually gives away the answer?

Now suppose the screen also flashes the entire internal state with probability 99% at each step. That includes the secret position and answer. Most rounds are easy. Occasionally you have to play an entire round without a flash.

In a long enough game, those rare rounds matter. The proof increases both the length of the list and the number of bits in each number in proportion to $\log K$. A counting argument shows that a small memory loses a substantial fraction of rounds with no flash. The game fits enough independent draws into the horizon to make at least one error likely, even for a controller that adapts after every round.

This is a claim about **memory during play**. The controller can know the rules and spend unlimited time planning. The construction is deliberately extreme. It gives no estimate of how often a real game will present such a memory test.

The [paper](manuscript.md) gives the construction and connects it to the published question. [Lean](lean/Solution.lean) checks the lower bound in the finite model. The [scope review](review/scope.md) identifies the written steps and the upper bound due to Dobson, Jog and Shiu. Human technical review is pending.
