# Breaking an equality without crossing a third policy

Start in state zero. At each step, the current state number is the reward. State one is absorbing and the discount is $1/2$. At zero a fixed policy takes an action with success probability $q$ of moving to one and otherwise stays at zero.

## Questions

1. Derive the value at zero in terms of $q$.
2. Three policies A, B and C have success probabilities $1/3,1/3,2/3$ for their respective actions. How far can the first probability increase without reversing its comparison with the third?
3. Remove C. Can there still be a pair of nonconstant rankings that differ but never strictly reverse?
4. Suppose the two policies instead earn the same constant expected immediate reward $c$ at every state. Can transition changes break that tie?

## Answer key

1. At one the value is $2$. The value $V$ at zero solves $V=(q\cdot2+(1-q)V)/2$, giving $2q/(1+q)$.
2. This function increases strictly on the unit interval. The first probability can rise as far as $2/3$, where the first and third policies tie. For any strictly intermediate value C remains the unique best policy.
3. No. With two policies, any nonconstant ranking is strict. Two distinct strict rankings reverse the single comparison.
4. No. Their values are both $c/(1-\gamma)$ at every state under every kernel, regardless of how different their actions are.
