# A delayed block payment

A learner starts a block with 1.25 reward units unpaid. During the block it generates 13 units and receives 12.5. The maximum lag is two rounds and each round generates at most one unit.

1. How much remains unpaid at the end?
2. Why is the worst absolute discrepancy two instead of four?
3. The learner sees a surprisingly large payment halfway through a block. What goes wrong with the proof if that observation ends the block?
4. What happens to balances at interior boundaries when discrepancies are summed over consecutive blocks?

## Answer key

**1.** The closing balance is \(1.25+13-12.5=1.75\).

**2.** Both endpoint balances lie in \([0,2]\). Their difference belongs to \([-2,2]\). Adding two separate absolute bounds would waste the common sign.

**3.** The event that this is the closing time now depends on the newly generated rewards. Conditioning only on the visited state path no longer fixes the length independently of those rewards. A new concentration argument would be needed.

**4.** Each interior balance cancels between consecutive blocks. Only the outer endpoints survive. The learner still needs a separate error allowance when fitting each individual block.

[Block argument](manuscript.md)
