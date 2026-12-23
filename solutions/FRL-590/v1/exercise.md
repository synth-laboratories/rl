# Why use two reports from one worker?

For one item let $x$ be its fixed hidden sign and $M$ an ability in $[0,1]$. Each report equals $x$ with probability $(1+M)/2$. Take independent reports given the item.

1. What does the product of two reports estimate?
2. Let the independent count $N$ be Poisson with mean $\lambda$ and put $p=\Pr(N=2)$. Let the score equal the product divided by $p$ when $N=2$ and zero otherwise. What is its second moment?
3. With $d$ items and $\lambda=d^{-1/3}$, what order of minimax expected loss per item follows from the two-sided rate?

## Answer key

**1.** Each mean is $xM$. Independence gives product mean $x^2 M^2=M^2$.

**2.** The squared value on selection is $1/p^2$. Its expectation is $1/p=2e^\lambda/\lambda^2$.

**3.** The minimax expected total loss has order $d^{1/2+1/3}=d^{5/6}$, so the loss per item is of order $d^{-1/6}$.
