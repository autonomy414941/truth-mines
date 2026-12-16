# Ajjanagadde's entropy conjecture on Sidon sets

Status: solved

## Result

Lean. [PR #643](https://github.com/tomato414941/truth-mines/pull/643) proves [Gu (2018), Conjecture 5.8](https://arxiv.org/pdf/1809.07364#page=24) of Ganesh Ajjanagadde. If X and Y are independent with arbitrary laws on the same finite Sidon set, then uniform inputs maximize H(X+Y). For positive Rényi order a, this universal statement holds exactly if a≤1 or 2^a≤4a−2, up to and including the threshold near 3.65986. Gu's Proposition 5.9 covers identical inputs and a range through about 1.29856. Proposition 5.10 gives a binary obstruction beyond the larger root. [MathDB](https://mathdb.com/p/340478/ajjanagadde-s-entropy-conjecture-for-sums-from-sidon-sets) lists the Shannon problem. All 9 modules passed builds, compiled audits and the static gate.

## Proof

Lean. Simultaneously average probabilities at indices i,j in both laws. The sums with a third index come in pairs whose masses are simply averaged. By concavity of f(x)=(1−a)x^a this does not lower the total score. For the three affected sums from i,j alone with masses x,b,y one has 4xy≤b². Bring x,y closer until equal or until 4xy=b². This leaves the binary problem with two identical inputs. After rescaling, the masses are (1+t)²,2(1−t²),(1−t)². With u=(1+t)/(1−t), the derivative has the sign of (1−a)[u^a−u^(1−a)−2^(a−1)(u−1)]. Compare the first two terms with their secant in a from 1/2 to 1 by convexity. This gives the sharp order condition. Pick a maximizing pair with minimum total squared norm to force uniformity. Take a right-hand limit at a=1. The proof also formalizes the known failure beyond the larger root via the derivative near u=1.

This solves the Sidon problem. Gu's neighboring conjectures on the binary cube have many more collisions per sum and need a separate approach.
