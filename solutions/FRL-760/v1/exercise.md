# How far can a hidden reward tilt?

A policy change has displacement \(d=(3,4)\) from a given baseline in a two-dimensional occupancy space. The proxy points along \((1,0)\). Hidden rewards are unit vectors within an angle \(\theta\) of that direction.

1. For \(0\le\theta\le\pi/2\), what is the worst hidden gain?
2. Find the largest safe angle.
3. Would taking half of the same step improve that safety threshold?

## Answer key

**1.** The worst gain is \(3\cos\theta-4\sin\theta\). For a fixed first coordinate the adversary chooses the negative second coordinate. Over the permitted arc, the minimum occurs at angle \(-\theta\).

**2.** Require the gain to be nonnegative. This gives \(\theta\le\arcsin(3/5)\), about \(36.87^\circ\), with equality safe.

**3.** No. Scaling the displacement by a positive number scales every hidden gain by that number and leaves all signs unchanged. Changing direction can improve safety, as in the [three-action example](manuscript.md).
