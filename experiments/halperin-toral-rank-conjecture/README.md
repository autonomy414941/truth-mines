# An exponential obstruction to the grading bound for toral rank

There are indecomposable, naturally graded rational Lie algebras of
nilpotency class three for which the Deninger–Singhof bound, maximised
over all positive integral multigradings, falls exponentially below
the toral-rank target. The same obstruction occurs for compatible
integral multigradings of the rational minimal models of simply
connected closed smooth manifolds with free torus actions.

For a grading of a Lie algebra by weights \(\alpha\), let
\(p=\prod_\alpha(1-x^\alpha)^{d_\alpha}\), where \(d_\alpha\) is the
dimension at weight \(\alpha\). Write \(\|p\|_1\) for the sum of the
absolute values of its coefficients. The inequality
\(\dim H^*(\mathfrak g)\ge \|p\|_1\) follows by taking the Euler
characteristic of each weight subcomplex. The target in the Lie-algebra
version of the conjecture is \(2^{\dim Z(\mathfrak g)}\).
[Deninger and Singhof (1988)](https://www.numdam.org/item/BSMF_1988__116_1_3_0.pdf)
used this bound for two-step Lie algebras. In the final paragraph of
the introduction of [Ames, Cagliero and Cruz, arXiv:1208.6588v3](https://arxiv.org/abs/1208.6588v3),
the authors leave open the existence of a positively graded Lie
algebra with \(\|p\|_1<2^{\dim Z(\mathfrak g)}\) for every grading.
Their three-step examples have a longer grading that reaches the
target. The construction below gives three-step examples with a strict
deficit for every integral multigrading. The inequality for the actual total Betti
number in Halperin's conjecture remains open.

## Subspace with scalar infinitesimal stabilizer

Work over \(\mathbb Q\), or any characteristic-zero extension. Take
\(s\ge 2\), \(m\ge 2s+3\), and a vector space
\[
L=A\oplus B,\qquad
A=\bigoplus_{j=0}^{s-1}A_j,\qquad B=\bigoplus_{i=0}^{m-1}B_i.
\]
Each displayed summand \(A_j,B_i\) is a copy of the two-dimensional
coordinate space. Put \(k=2s\), \(n=k+2m\) and \(t_j=j+1\). Define maps
\(T_{ji}\) between the coordinate spaces. Use \(t_j^i I\) throughout
except at the two entries
\[
T_{1,m-2}=2^{m-2}\begin{pmatrix}1&0\\0&2\end{pmatrix},
\qquad
T_{1,m-1}=2^{m-1}\begin{pmatrix}1&1\\0&1\end{pmatrix}.
\]
Let \(E_j\subset L\) be the graph of \(x\mapsto(T_{ji}x)_i\) from
\(A_j\) to \(B\). For any displayed plane \(R=B_i\) or \(E_j\), write
\(\omega_R\) for the wedge of its two coordinate vectors. Set
\[
P=\Lambda^2 A+\sum_i\mathbb Q\omega_{B_i}
             +\sum_j\mathbb Q\omega_{E_j}\ \subseteq\ \Lambda^2 L .
\]

We first check that the \(m+s\) lines project independently to
\(\Lambda^2 B\). After quotienting \(B\) by the image of any one of the
planes, the images of the other lines are still independent. Call the
indices \(0,\ldots,m-3\) ordinary and let \(e_i,f_i\) be the coordinate
basis in \(B_i\). The coefficient of \(e_a\wedge f_\ell\) at two
distinct ordinary indices in the projected \(E_j\) wedge is
\(t_j^{a+\ell}\). The coordinate plane wedges have zero coefficient
there.

- In \(B\), take \(a=0\) and \(\ell=1,\ldots,s\). The Vandermonde matrix
  on the distinct nonzero \(t_j\) has full rank after scaling the
  columns. The remaining coordinate wedges are independent.
- In \(B/B_i\), use the smallest remaining ordinary index for \(a\).
  After discarding \(a\) and \(i\), there are at least
  \(m-4\ge 2s-1\) ordinary indices in at most two intervals. Use \(s\)
  consecutive indices in a longest interval for \(\ell\). This again
  gives a Vandermonde matrix after column scaling. The coordinate
  wedges other than \(\omega_{B_i}\) are independent.
- In \(B/\overline E_j\), where \(\overline E_j\) is the projection of
  \(E_j\), eliminate coordinate zero by subtracting \(T_{ji}\) times
  that coordinate from coordinate \(i\ge1\). For a proposed relation,
  let \(a_0\) be the coefficient of the projected \(B_0\) wedge and
  \(b_h\) the coefficients of the projected \(E_h\) wedges for
  \(h\ne j\). At \(e_1\wedge f_\ell\), \(\ell=2,\ldots,s+1\), the
  relation reads
  \[
  a_0t_j^{1+\ell}
  +\sum_{h\ne j} b_h(t_h-t_j)(t_h^\ell-t_j^\ell)=0 .
  \]
  These indices are ordinary because \(m\ge2s+3\). The Vandermonde
  matrix for the powers \(t_h^\ell\) forces
  \(b_h(t_h-t_j)=0\) for each \(h\ne j\), and then \(a_0=0\).
  The remaining wedges come from the distinct coordinate planes
  \(B_i\), \(i\ge1\).

It follows that \(P\cap(A\wedge L)=\Lambda^2 A\) and
\(\dim P=b=\binom{k}{2}+m+s\). For each displayed \(R\) we also have
\(P\cap(R\wedge L)=\mathbb Q\omega_R\). Project an element of that
intersection to \(\Lambda^2(B/\overline R)\). Independence there
kills the other plane coefficients. Subtract the \(\omega_R\) term and
use the injection \(\Lambda^2 A\to\Lambda^2(L/R)\), which holds since
\(R\cap A=0\).

Now suppose \(D:L\to L\) satisfies \(D^{(2)}P\subseteq P\), where
\(D^{(2)}(x\wedge y)=Dx\wedge y+x\wedge Dy\). For each pair of
independent vectors in \(A\), their wedge derivative has zero mixed
component relative to \(A\oplus B\). In \(A\otimes B\) the two
terms have independent \(A\) factors, so both \(B\) projections vanish.
Therefore \(D(A)\subseteq A\). The same argument modulo each plane
\(R\), using \(P\cap(R\wedge L)=\mathbb Q\omega_R\), gives
\(D(R)\subseteq R\). In particular \(D\) acts on \(B\) by one block
\(C_i\) per \(B_i\). The image of \(E_0\) in \(B=L/A\) is the
diagonal plane, so all \(C_i\) are a common matrix \(C\). The image of
\(E_1\) in \(B\) has coordinate-zero map \(I\), so \(C\) must commute
with each \(T_{1i}\). Commuting with the diagonal twist forces \(C\) to
be diagonal, and commuting with the shear forces the diagonal entries
to be equal. The projection \(E_j\to B\) is injective, so \(D\) acts by
the same scalar on each \(E_j\) and then on \(A_j\).

## Lie algebra and all gradings

Let \(V=L^*\), \(W=\Lambda^2 V\), and define \(U\) by its dual
\[
U^*=\ker(A\otimes\Lambda^2 A\xrightarrow{\wedge}\Lambda^3 A)
       \ \oplus\ \bigoplus_{R=B_i,E_j} R\otimes\mathbb Q\omega_R
       \quad\subseteq V^*\otimes W^*.
\]
The sum is direct by independence in the second tensor factor.
Define the bracket on \(\mathfrak g=V\oplus W\oplus U\) by
\([v,v']=v\wedge v'\) and by the map \(V\otimes W\to U\) dual to the
inclusion \(U^*\subseteq V^*\otimes W^*\). Extend by skew-symmetry and
set all other brackets of summands to zero. All tensors in \(U^*\)
have zero wedge in \(\Lambda^3 V^*\). Evaluating the Jacobi sum on three
vectors in \(V\) against these tensors gives precisely that wedge
condition. For a triple containing a vector in \(W\) or \(U\), all
nested brackets in the Jacobi sum vanish.

The lower central terms after \(\mathfrak g\) are \(W\oplus U\),
\(U\), and zero. Here \([V,W]=U\) as its dual is injective, and
\([V,V]\) spans \(W\). The center is \(P^\perp\oplus U\) with
\(P^\perp\subseteq W\). A central vector has zero \(V\) component
since its bracket with \(V\), modulo \(U\), is given by the free wedge.
A vector in \(W\) commutes with \(V\) exactly when it annihilates \(P\).
For the latter equivalence, each \(\omega_R\) appears in
\(R\otimes\mathbb Q\omega_R\), and for basis vectors \(a,a'\) of \(A\)
the tensor \(a\otimes(a\wedge a')\) belongs to the first summand of
\(U^*\). The dimensions are
\[
w=\binom n2,\qquad u=\dim U=\frac{k(k^2-1)}3+2(m+s),\qquad
z=\dim Z(\mathfrak g)=w-b+u .
\]
The first term of \(u\) follows by subtracting \(\binom k3\) from
\(k\binom k2\), since the wedge map is surjective. The Lie algebra
is indecomposable. In a direct sum of two nonzero nilpotent ideals,
each summand contributes a nonzero class to the abelianization.
Two such classes from opposite summands would have a nonzero wedge
in \(W\), contrary to their commuting.

Every derivation preserves the lower central filtration and the center.
Its action on \(W\) in the associated graded algebra is induced by its
action on \(V\) through the wedge. Preservation of the center then
makes the dual action on \(V^*=L\) preserve \(P\) infinitesimally.
The preceding calculation shows that the action on \(V\) is scalar.
By the brackets, the actions on the successive quotients are
multiplication by \(\lambda,2\lambda,3\lambda\). For any integral
multigrading, apply this to the derivation that multiplies by the
weight in each coordinate. The multiset of weights on the full Lie
algebra is consequently \(\alpha,2\alpha,3\alpha\) with
multiplicities \(n,w,u\), for some integer vector \(\alpha\). A
nonzero \(\alpha\) gives an injective substitution \(T\mapsto x^\alpha\)
and preserves the coefficient norm of
\[
p_0(T)=(1-T)^n(1-T^2)^w(1-T^3)^u .
\]
If weight zero is allowed and \(\alpha=0\), the Euler polynomial
vanishes. The argument also works for Laurent polynomials from signed
integer weights.

## Finite example and exponential deficit

With \(s=5\) and \(m=15\), the successive dimensions are
\((n,w,u)=(40,780,370)\), the full Lie algebra has dimension \(1190\),
and \(z=1085\). Exact multiplication of the three factors with their
displayed multiplicities gives
\[
2^{1080}\le\|p_0\|_1<2^{1081}=2^{z-4}.
\]
The verifier computes the coefficient norm in integers and checks the
plane wedge ranks and the two-twist centralizer modulo 101. These
maximal ranks hold over \(\mathbb Q\) as well. The arguments above
give the center dimension and apply the finite rank checks to every
integral multigrading. Run the verifier with

~~~
python3 -E -B -O verify.py
~~~

The following two negative controls must fail. The first removes a
twist required for the scalar-stabilizer proof. The second asks the
coefficient norm to be strictly below \(2^{1080}\).

~~~
python3 -E -B -O verify.py --omit-shear
python3 -E -B -O verify.py --target-exponent 1080
~~~

For the infinite family take integers \(h\ge2\), \(k=2h^2\) and
\(n=8h^3\), so \(s=h^2\), \(m=4h^3-h^2\) meet the hypotheses.
Then \(w\sim 32h^6\), \(u/w\to1/12\), \(z/w\to13/12\), and
\(n+b=o(w)\). On \(|\xi|=1\) set \(r_j(\xi)=|1-\xi^j|/2\).
The continuous function \(r_2r_3^{1/24}\) has maximum
\(\gamma<1\), since the equations \(\xi^2=-1\) and
\(\xi^3=-1\) have no common solution. For large \(h\) we have
\(u\ge w/24\). Cauchy–Schwarz on the coefficient vector and Parseval's
identity now give
\[
\frac{\|p_0\|_1}{2^z}
\le \sqrt{1+\deg p_0}\, 2^{n+b}\gamma^w
\le \exp(-c z)
\]
for some \(c>0\) and all sufficiently large \(h\).
The degree is \(n+2w+3u\), so the square-root factor is subexponential.

## Free torus actions

Give the Chevalley–Eilenberg generators dual to \(V,W,U\) the
cohomological degrees \(3,5,7\), respectively. All degrees are odd
and the differential raises the new degree by one, since it splits a
generator of natural weight \(j\) into two of total weight \(j\).
This gives a simply connected minimal Sullivan algebra \(C\) with
finite cohomology. Its top exterior monomial defines a Poincaré
duality class in degree \(N=3n+5w+7u\). Indeed the trace extracting
that monomial vanishes on \(dC\). A quadratic term of \(d\) never
contains the generator it replaces, so applying \(d\) to a monomial
cannot produce the full exterior monomial. The pairing given by
this trace on \(C\) is perfect and compatible with \(d\), hence it
descends to a perfect pairing on cohomology.

Choose homogeneous central vectors and dual generators \(c_i\),
\(1\le i\le z\), relative to a graded complement of the center.
The annihilator of the center generates a subalgebra \(C'\), and
\(C=C'\otimes\Lambda(c_1,\ldots,c_z)\) as graded algebras. Centrality
implies that \(d\) of any generator lies in \(C'\). Over
\(S=\mathbb Q[t_1,\ldots,t_z]\) with \(|t_i|=2\), extend \(d\) to
\(D\) by \(Dt_i=0\) and \(Dc_i=dc_i+t_i^{j_i+1}\), where \(j_i\) is
the natural weight of \(c_i\). This squares to zero. Filter by
decreasing exterior word length in \(C'\). The differential on the
associated graded fixes \(C'\) and acts on \(S\otimes\Lambda(c_i)\)
as the Koszul differential on \(t_i^{j_i+1}\). These powers form
a regular sequence, so its cohomology is the finite-dimensional
quotient \(S/(t_i^{j_i+1})\). The filtration has finite length, hence
\((S\otimes C,D)\) has finite cohomology.

For the finite example, \(N-z=5525\) is odd. In the infinite family,
take odd \(h\ge3\). Then \(n,w,u\) are even and \(b\) is odd, so
\(N-z=3n+4w+6u+b\) is odd. Proposition 2.7 of
[Amann and Zoller, arXiv:1910.04746v2](https://arxiv.org/abs/1910.04746v2)
uses Poincaré duality of the fiber and finite cohomology of the
extension to realise it by a free \(T^z\)-action on a simply
connected closed smooth manifold with minimal model \(C\).
In the principal-bundle construction, the classes of the \(t_i\)
form a basis of rational \(H^2\) of the simply connected base.
One can choose the Chern classes to be a basis of integral
\(H^2\), changing the rational basis of the \(t_i\) by an invertible
matrix. By the universal coefficient theorem and the Hurewicz
isomorphism, evaluating these classes maps \(\pi_2\) of the base
onto \(\mathbb Z^z\). The homotopy sequence of the bundle then gives
simple connectivity of the total space.

Finally consider an integral multigrading of \(C\) compatible with
cohomological degree, multiplication and the differential.
The augmentation ideal and its powers are homogeneous. The
differential from indecomposables to the second associated graded
piece is the quadratic differential dual to the original bracket,
so the multigrading on indecomposables gives one on the Lie algebra
with the same weights, by grading the dual basis. The Euler
polynomial can be computed in the associated graded for the
augmentation filtration because weight multiplicities are additive.
That associated graded algebra is exterior on the indecomposables,
with odd generators, so its Euler polynomial is the same product
as above. This gives the same upper bound on the Euler-polynomial norm
for every compatible integral multigrading of \(C\).
