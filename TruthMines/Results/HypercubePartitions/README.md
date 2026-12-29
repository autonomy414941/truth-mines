# Optimal binary coverings at every length

Write $B(n,r)=\sum_{j=0}^r\binom nj$ and let $K(n,r)$ be the minimum
number of radius-$r$ Hamming balls covering the binary cube. For each
fixed positive integer $r$ we prove

$$\lim_{n\to\infty}\frac{K(n,r)B(n,r)}{2^n}=1.$$

This proves [Conjecture 1.1 in Krivelevich, Sudakov and Vu,
*Covering codes with improved density*](https://www.math.tau.ac.il/~krivelev/covcodes.pdf#page=1).
The conjecture concerns arbitrary centers and the limsup over all
lengths. The proof gives a partition of the entire cube into at least
$B(n,r)/(1+\varepsilon)$ classes for each $\varepsilon>0$ and all
sufficiently large $n$. Every sphere of **exact** radius $r$ meets every
class. The smallest class is therefore an asymptotically optimal code.
The construction allows nonlinear classes.

## Background

* [Östergård](https://doi.org/10.1006/eujc.1996.0093) studied the
  $r$-domatic number, the largest number of colors that can occur in
  every closed ball, and proved the radius-one asymptotic. The
  partition here attains the volume bound asymptotically at all fixed
  radii, even with exact distance.
* [Green, Problem 40](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=21)
  distinguishes the linear subsequence question, arbitrary centers,
  and prescribed lengths. [Guillaume Baud and Left to Solve](https://github.com/lefttosolve2/open-math-agents/blob/84cb2dae964ed1dc2ec15751fc66c02cb14cee41/proofs/Green40.green_40.f_eq_one_for_all.lean)
  prove that the linear liminf is one at each radius. Their finite
  exact-weight templates are the input to our construction.
* [*Asymptotically Optimal Binary Linear Coverings*, Corollary 1.2](https://github.com/Jz-zzz123/Green-open-problem-40/blob/12d2a0f0df991935819c544b2b2c31e4e77d774b/main.tex#L112)
  reports that the optimal linear density has subsequential limits
  $[1,2]$ and gives an upper bound of two on the limsup for arbitrary
  centers. [Section 8](https://github.com/Jz-zzz123/Green-open-problem-40/blob/12d2a0f0df991935819c544b2b2c31e4e77d774b/main.tex#L601)
  asks whether the latter density converges to one.

## Construction

Fix $r$ and an integer accuracy parameter $m\ge1$. Choose $d$ columns
$v_i$ in $\mathbb F_2^s$ such that each vector is a sum of exactly $r$
columns with distinct indices and

$$d^r\le (1+5/m)^r r!\,2^s.$$

The parameters $d,s$ are now fixed. Split the input into $d$ equal
blocks, ignoring unused coordinates. Pick a prime $q\ge d$ and distinct
addresses $a_i\in\mathbb F_q$. Each block has a label $g$ in $\mathbb F_q$
that can be changed to **any** prescribed value, including its current
value, by flipping exactly one bit. Color the word $x$ by

$$\left(\sum_i \operatorname{parity}(x_i)v_i,\quad
\left(\sum_i g(x_i)a_i^j\right)_{0\le j<r}\right).$$

To reach a target, represent the required binary displacement by $r$
columns. The corresponding blocks have distinct addresses, so the
Vandermonde matrix on them is invertible. Solve for the $r$ required
label changes over $\mathbb F_q$. One flip per selected block realizes
them and simultaneously toggles the chosen parities. The color count
is $2^s q^r$. The label field can have odd characteristic because the
bits act on the labels through a choice of flip, independently of
the binary arithmetic on the parities.

### Labels reachable by one flip

Choose a prime $p$, let $H=2^k$, and take $\ell=\lfloor H/p\rfloor>0$.
A group of $H$ bits has positions indexed by $\mathbb F_2^k$.
The sum of indices at the set bits can be made arbitrary in one flip.
Index zero permits a flip even when that sum is to stay the same.
Map this sum onto $\mathbb F_p\times\mathbb Z/\ell\mathbb Z$.

Use $p+1$ groups, one per line through zero in $\mathbb F_p^2$.
Multiply each group's first label component by a fixed generator of
its line and add the resulting vectors. Also add all the second
components separately. A desired displacement in the plane lies on a
line, with any line available for zero displacement. Changing just the
group for that line can also prescribe the change in the separate sum.
This gives $p^2\ell$ reachable values on $(p+1)H$ bits. Map them onto
$\mathbb F_q$ for any prime $q\le p^2\ell$.

### Using all sufficiently large lengths

Put $X=\lfloor n/d\rfloor$. For a sufficiently large fixed $L$ choose
$H$ dyadic with $L\le X/H<2L$. Take $p$ close to
$\lfloor X/H\rfloor-1$ from below, then $q$ close to $p^2\ell$ from
below. The prime number theorem supplies both choices. With $L$ fixed,
$p$ stays bounded while $\ell$ tends to infinity. The estimates give

$$d(p+1)H\le n,\qquad n+r\le (1+1/m)^4 d q.$$

Thus $B(n,r)\le (n+r)^r/r!\le (1+5/m)^{5r} 2^s q^r$.
Choosing $m$ first makes the loss arbitrarily small. The reverse bound
on covering density follows by counting centers and subsets of at most
$r$ flipped coordinates.

## Lean proof

The main declarations in [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean) are
`all_lengths_partitions`, `all_lengths_coverings` and `tendsto_minDensity`.
[Blocks.lean](Blocks.lean) constructs the labels,
[Lift.lean](Lift.lean) proves the exact-distance coloring property, and
[Scales.lean](Scales.lean) chooses parameters using the repository's
prime number theorem.

[Templates.lean](Templates.lean) adapts the finite part of the cited
proof by Guillaume Baud and the Left to Solve contributors under the
[Apache License 2.0](LICENSE-APACHE). The port records injectivity of
the original block indices in the interpolation lemma. The full
template proof is checked locally with the rest of the construction.
