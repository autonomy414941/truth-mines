# The sharp entropy order range for sums from Sidon sets

Let X and Y be independent random variables with arbitrary laws on the
same nonempty finite Sidon set in an abelian group. Every sum determines
its unordered pair of summands, with repeated elements allowed.

**Shannon entropy H(X+Y) is maximized when both laws are uniform.**
More generally, for a positive Rényi order a, the uniform pair is
optimal on every such set if and only if

    a ≤ 1   or   2^a ≤ 4a − 2.

This includes the larger root of 2^a = 4a−2, about 3.65986. All
entropies use natural logarithms. We allow zero masses.

[Gu, Section 5.2](https://arxiv.org/pdf/1809.07364#page=24) records
the Shannon statement as Conjecture 5.8 of Ganesh Ajjanagadde.
Proposition 5.9 there proves an identical-input result through order
about 1.29856. Proposition 5.10 gives failure above the larger root
using two equally biased binary inputs. We prove sufficiency through
the larger root for arbitrary independent laws and formalize the binary
obstruction for the converse.

## Lean statements

* [Statement.lean](Statement.lean) defines the Sidon property for an indexing
  v of the set. This property forces v to be injective. For a finite
  Sidon subset one can take the subtype inclusion. The output mass
  at s sums pᵢqⱼ over all ordered pairs with vᵢ+vⱼ=s.
* [Statement.lean](Statement.lean) / [Solution.lean](Solution.lean) contains
  `TruthMines.Results.SidonEntropy.ajjanagadde` and `renyi_le`. The latter
  uses the Shannon definition at order one.
* [Statement.lean](Statement.lean) / [Solution.lean](Solution.lean) gives the equivalence
  `TruthMines.Results.SidonEntropy.sharp`, with a witness on {0,1} in the
  integers for each excluded order.

## Proof

For a≠1 maximize the sum of f(x)=(1−a)x^a over the output masses.
This concave score has the correct sign on either side of one.

Take two indices i,j and average their probabilities simultaneously
in p and q. For each third index k this averages the two output masses
for {i,k} and {j,k}, which improves the score by concavity. The three
masses x,b,y from the remaining affected pairs {i,i}, {i,j}, {j,j}
satisfy 4xy≤b² by independence. Their total is unchanged. The averaging
step puts them in proportions 1:2:1.

If b is at least half the total, concavity alone suffices. Otherwise
keep b fixed and bring x,y closer until 4xy=b², which can only raise
the score. After rescaling, the three masses are now

    (1+t)²,   2(1+t)(1−t),   (1−t)²,      0≤t≤1.

At 0<t<1 put u=(1+t)/(1−t). The derivative of the score has the sign of

    (1−a) [u^a − u^(1−a) − 2^(a−1)(u−1)].

For u≥1 the function a ↦ u^a−u^(1−a) is convex from a=1/2 onward.
Compare with the secant between 1/2 and 1. Below 1/2 the difference
of powers is already nonpositive. This proves that the derivative is
nonpositive throughout the stated order range. At an excluded order,
the derivative in u of the bracket at u=1 is strictly negative. Hence
a sufficiently small positive bias increases the score.

Finally, choose a maximizing pair with minimum total sum of squared
probabilities. The averaging step would reduce this secondary objective
unless both laws were uniform. The Shannon case follows by taking
a right-hand limit at order one.
