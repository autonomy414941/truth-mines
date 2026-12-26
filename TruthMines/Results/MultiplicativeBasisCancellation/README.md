# Sharp direct-summand cancellation for multiplicative bases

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
none, and the least possible original dimension is three. Counterexamples
exist in every dimension at least three.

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
Multiply the second equation by C^2 and substitute: its left side is
-12 if z=1 and -4 if z^2+z+2=0. This contradiction rules out a
multiplicative basis. Adding a zero-product summand preserves the
counterexample by the first part, giving every larger dimension.

**Minimality.** If dim A <= 2 and A x C has a multiplicative basis,
normalize every nonzero C-coordinate to 1. A basis vector in the pure
C summand, or two in the pure A summand, immediately gives a
multiplicative basis of A by projection. With one pure A vector a
and the two mixed projections b,c, the vectors a and c-b form a
multiplicative basis: Ca is a two-sided ideal and every mixed product
is b or c, so (c-b)^2 is a multiple of c-b.

With three mixed vectors, A x C has a three-element magma basis.
Write its central idempotent (0,1) as a linear combination of them
with coefficient sum 1. If the support has one element, there is a
pure C vector. With two, the two coefficients are both 1/2 (each
left and right action permutes the two support elements, and unequal
coefficients force contradictory actions on their intersection).
The corresponding A projections are opposite, and one of them
together with the third projection forms a multiplicative basis.
With support three, each multiplication row and column is a
permutation. Every three-element Latin square is an affine
quasigroup on F_3, and the central idempotent coefficients are all
1/3. The two nonconstant Fourier vectors give the required
multiplicative basis of A: the Fourier product is zero unless the
two exponents after division by the respective affine coefficients
agree, and otherwise is a scalar multiple of the Fourier vector
with that common exponent.

## Prior work

The target is explicitly open in the cited paper, and the unrestricted
Conjecture 8 asserts the opposite of our counterexample. Proposition 48
of that paper proves cancellation for a zero one-dimensional summand
under A^2=A or dim A<=2; the first argument removes both conditions.
The idempotent case is left open there. The 2015 result of
Aragón, Calderón and collaborators on decomposition of commutative
or anticommutative algebras with multiplicative bases concerns a
basis-adapted ideal decomposition, not arbitrary nonassociative
direct summands.

The author preprint (latest v1), recent public literature including
direct-summand cancellation, active/recent repository pull requests
and current main were checked on 2026-12-26. No counterexample
matching this result was found. This is not an exhaustive claim
about unindexed manuscripts.
