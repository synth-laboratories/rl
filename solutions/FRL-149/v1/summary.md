# Answer

A prescribed shift is realizable exactly when its change from time zero equals the successor-weighted continuation drift for every action. First reconstruct the only possible mean reward table by working backward from the time-zero target. Evaluate that table and the baseline at offsets 1 and t+1. Subtracting their value differences removes the stationary immediate reward. The remaining equality is the test, not a search over rewards. It concerns all states and times, not just observed histories.

Separately, every initial slice extends iff the discount tail is constant or transitions are action-independent.
