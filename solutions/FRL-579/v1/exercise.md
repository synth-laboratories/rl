# Three calls and one tie rule

A perfect classifier competes with one that is right half the time. Each label is independently correct with probability $3/4$. Use the score in the proof. Count a zero total gap as a failure.

1. What are the probabilities of a positive, zero and negative gap on one fresh item?
2. What is the probability of a strict win if all three calls are made on that item?
3. What is the probability of a strict win if one call is made on each of three independent fresh items?

## Answer key

**1.** With probability one half the models agree. The positive, zero and negative probabilities are $3/8,1/2,1/8$.

**2.** The models must disagree and the majority must be correct. The probability is $(1/2)((3/4)^3+3(3/4)^2/4)=27/64$.

**3.** A win has either one positive and two zero gaps or at least two positive gaps. The probability is $3(3/8)(1/2)^2+3(3/8)^2(5/8)+(3/8)^3=153/256$.
