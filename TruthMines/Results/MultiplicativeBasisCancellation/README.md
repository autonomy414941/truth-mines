# Sharp one-dimensional direct-summand cancellation for multiplicative bases

We answer Question 8 and refute Conjecture 8 of Ivan Kaygorodov, Abror
Khudoyberdiyev and Ramziddin Yusupov, *Algebras with a multiplicative
basis: 2-dimensional algebras, embeddings, and open questions*,
[arXiv:2612.38449v1](https://arxiv.org/abs/2612.38449), pp. 33--36.

An algebra is a vector space with a bilinear multiplication (no
associativity or unit assumption). A multiplicative basis allows any
scalar coefficient, including zero. We use actual direct product
algebras with the componentwise product.

Cancellation holds after adding a zero-product algebra of arbitrary
dimension. In contrast, adjoining a one-dimensional idempotent algebra
can create a multiplicative basis even when the original algebra has
none. For a one-dimensional auxiliary algebra the least possible original
dimension is three, and counterexamples exist in every dimension at least
three. This refutes unrestricted Conjecture 8; we do not determine the
smallest original dimension with an auxiliary algebra of arbitrary dimension.

## Proof

**The zero-product case.** Suppose a basis of A x D is multiplicative and
the product on D is zero. All basis vectors which occur as nonzero
product targets lie in A. Project those vectors to A: they are linearly
independent. Extend this family to a basis of A using projections of the
remaining vectors of the multiplicative basis. All nonzero products of
the resulting basis vectors are multiples of one of the retained
targets. This proves cancellation, with no dimension or characteristic
restriction beyond the existence of finite bases in the hypothesis.

**The three-dimensional counterexample.** On C^3 use coordinates (a,b,c)
and multiplication
```
v * w = M(a_v b_w, b_v a_w, c_v c_w),
M = [[(1+i)/4, (1-i)/4, -i],
     [(1+i)/4, (1-i)/4,  i],
     [(1-i)/4, (1+i)/4,  0]].
```
Its direct sum with C is the complex algebra of the following four
element quasigroup:
```
0 1 3 2
2 0 1 3
3 2 0 1
1 3 2 0
```
Indeed, use the three nonconstant Walsh sign vectors of length four
divided by four, in the order (first, third, second), and the constant
sign vector divided by four; replace the first two coordinates (x,y)
by (x-iy,x+iy). The corresponding four original point vectors form a
strict multiplicative basis of the direct product.

Here M is invertible and every square lies in the plane H defined by
a+b=2c; the only nonzero square-zero lines are the first two coordinate
axes. If a multiplicative basis contains either square-zero line then,
by left and right multiplication with a basis vector having nonzero
opposite coordinate, it contains M e_1 and M e_2 as its other two
lines. None of these three lines lies in H, but every nonzero square
does. This is impossible.

Thus all three basis squares are nonzero, and the basis has either
one or two lines in H. If it has two, write their independent vectors
as (t-iz,t+iz,t), (T-iZ,T+iZ,T). Both cross-products are outside H and
must be proportional. Since their H-defining functional values are
opposites, the proportionality factor is minus one, implying tT=zZ=0.
Consequently the two lines are (1,1,1) and (-i,i,0). The square of
(1,1,1) lies in neither line.

If the basis has just one line in H, the square of its vector lies on
that line. Normalize it to w=(1-iz,1+iz,1); the zero last coordinate
case is impossible. The square relation gives z(1+z^2)=2, so z=1 or
z^2+z+2=0. Right multiplication by w is invertible and sends basis
lines to basis lines. It fixes the line of w with eigenvalue 1/z.
Its trace minus this eigenvalue is -1 or 1, hence the remaining two
basis lines cannot be swapped and must be eigenlines.

Any other basis vector with square proportional to w can also be
scaled to last coordinate 1; its first two coordinates then equal
(1-iz)x and (1+iz)/x for a nonzero x different from 1. The right
eigenvector equation gives
```
(1-iz)x^2 + (1-i(1+z))x + 1 = 0,
x^2 + (1+i(1+z))x + (1+iz) = 0.
```
Put C=-i(2+z)-z-z^2. Eliminating the quadratic term gives Cx=z^2.
There are two other basis lines, so both give the same x: C cannot vanish
since z is nonzero. The normalized vectors coincide, contradicting their
linear independence. This rules out a multiplicative basis. Adding a zero-product summand preserves the
counterexample by the first part, giving every larger dimension.

**Minimality.** In dimension at most one every algebra has a
multiplicative basis. In dimension two, work in a multiplicative basis
of A x C and express the idempotent (0,1) in that basis. If any of its
three coefficients is zero, omit a vector with nonzero coefficient.
The two remaining A projections are linearly independent, and the
omitted projection lies in one of their two lines. Projecting every
product then gives a multiplicative basis of A.

Otherwise normalize all nonzero C-coordinates to one. Two vectors in
the pure A summand already form a multiplicative basis. With exactly
one pure A vector a and the two mixed projections b,c, the vectors
a and c-b form a basis. The line Ca is a two-sided ideal, and mixed
products are b or c, so (c-b)^2 lies in the line of c-b.

With three mixed vectors, the multiplication has a three-element magma
table. All coefficients of (0,1) are nonzero, and left and right
multiplications by every basis vector preserve (0,1). Hence every row
and column is a permutation and every coefficient is equal. In
particular the three A projections p_0,p_1,p_2 sum to zero. For z
satisfying z^2+z+1=0, the two independent vectors p_0-z p_1
and p_0-z^2 p_1 form a multiplicative basis. In the kernel proof one
only needs the first two rows and columns of the Latin square.
Adjacent values must differ, and if the off-diagonal values agree
then the two diagonal values must differ: otherwise the third column
would repeat a value. These conditions leave twelve blocks of order
two, for which the four products of the two vectors are scalar
multiples of one of the two vectors by the cubic-root identities.
No external enumeration or solver is used.

## Prior work

The target is explicitly open in the cited paper, and the unrestricted
Conjecture 8 asserts the opposite of our counterexample. Proposition 48
of that paper proves cancellation for a zero one-dimensional summand
under A^2=A or dim A<=2; the first argument removes both conditions.
The idempotent case is left open there. Calderón Martín and Navarro
Izquierdo, *Arbitrary algebras with a multiplicative basis* (2015),
[doi:10.1016/j.laa.2015.01.021](https://doi.org/10.1016/j.laa.2015.01.021),
prove results on decompositions into suitable ideals, not cancellation
of arbitrary prescribed summands.

A subsequent public report from December 24,
[MBMath issue #2](https://github.com/khudoyberdiyevabror/MBMath/issues/2),
claims and supplies a verification project for the two-dimensional
idempotent case. We do not claim that result as new. Our independent
structural proof is included to establish the sharp threshold with the
same native definitions. The counterexample in dimension three, its
extension to every larger dimension, and arbitrary-dimensional
zero-product cancellation are the new mathematical delta.

The author preprint (latest v1), recent public literature including
direct-summand cancellation, active/recent repository pull requests, current main, and the authors'
public [MBMath](https://github.com/khudoyberdiyevabror/MBMath) repository
and issues were checked on 2026-12-26. No counterexample matching this
result was found. The authors' Lean code is neither copied nor imported. This is not an exhaustive claim
about unindexed manuscripts.
