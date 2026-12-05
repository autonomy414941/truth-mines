# A fixed-locus bound for finite equivariant maps

The vanishing order of a finite equivariant map at a fixed point bounds
the codimension of the fixed locus of an additive action. This gives a
criterion for the vanishing of negative derivations of weighted
Artinian complete intersections in characteristic zero, with no
restriction on the number of generators or the formal dimension.

## Fixed-locus theorem

Let \(X\) be an irreducible affine variety of dimension \(n\) over an
algebraically closed field \(k\) of characteristic zero. Let \(\Phi\)
be an algebraic action of \(\mathbb G_a\) on \(X\) fixing \(o\). Let
\(F:X\to k^m\) be a finite equivariant map for the target action
\(\exp(tN)\), with \(N\) nilpotent. Suppose each coordinate of \(F\)
belongs to \(\mathfrak m_o^e\), where \(\mathfrak m_o\) is the ideal of
\(o\) in \(k[X]\) and \(e\ge 1\). Write \(Z=X^{\mathbb G_a}\) and
\(r=n-\dim_o Z\). Then \(Z\) and \(F^{-1}(\ker N^e)\) agree as reduced
sets in a neighborhood of \(o\). In particular,
\[
\operatorname{rank}N^e\ \ge\ r\ \ge\ \operatorname{rank}N-(m-n).
\tag{1}
\]

### Proof

Equivariance gives \(F(Z)\subseteq\ker N\). Restriction of a finite
map to a closed subvariety preserves its dimension, so
\(\dim_o Z\le m-\operatorname{rank}N\). This is the right inequality.

Write \(Y=F^{-1}(\ker N^e)\), which contains \(Z\). Suppose an
irreducible component \(C\) of \(Y\) through \(o\) has a point outside
\(Z\). Then \(\dim C\ge1\). Take a finite Noether normalization of
\(C\) and a line through the image of \(o\) that is not contained in
the image of \(C\cap Z\). The latter image is proper and closed since
\(C\cap Z\) has smaller dimension and the map is finite. Each component
of the inverse image of the line through \(o\) has dimension at
least one by Krull's height theorem and dimension at most one by
finiteness. Each such curve maps onto the line, so its generic point
lies outside \(Z\). Normalize one of these curves
and complete at a point above \(o\) to get an arc \(p(s)\in X(k[[s]])\)
with \(p(0)=o\), whose generic point lies in \(Y\setminus Z\).

Embed \(X\) in affine space with \(o=0\), and expand the action in the
ambient coordinates:
\[
\Phi_t(v)=v+\sum_{j=1}^{L}t^j c_j(v).
\]
The coefficients of each \(c_j(p(s))\) vanish at \(s=0\), and at least
one is nonzero. Let \(b>0\) be the minimum of
\(\operatorname{ord}_s c_{ji}(p(s))/j\) over the nonzero scalar
coefficients, with \(i\) indexing the ambient coordinates. After
replacing \(s\) by \(u^\ell\) for a positive integer \(\ell\) with
\(\ell b\in\mathbb Z\), substitute \(t=u^{-\ell b}\tau\). All entries
of \(\Phi_t(p(u^\ell))\) now lie in \(k[[u]][\tau]\), and at least one
nonconstant coefficient is a unit. Reduction modulo \(u\) gives a
nonconstant polynomial curve \(\gamma(\tau)\) in \(X\) with
\(\gamma(0)=o\). The defining equations of \(X\) still hold because
they held over \(k((u))[\tau]\) before reduction.

Over \(k((u))[\tau]\), equivariance and
\(N^e F(p(u^\ell))=0\) give
\[
F(\Phi_{u^{-\ell b}\tau}(p(u^\ell)))=
\sum_{j=0}^{e-1}\frac{u^{-\ell b j}\tau^j}{j!}N^jF(p(u^\ell)).
\]
The left side has coefficients in \(k[[u]]\). Its reduction
\(F(\gamma(\tau))\) therefore has degree less than \(e\) in
\(\tau\). Every element of \(\mathfrak m_o\) pulls back along
\(\gamma\) to a multiple of \(\tau\). By the vanishing-order
hypothesis, \(F(\gamma(\tau))\) is divisible by \(\tau^e\), so it
vanishes identically. The fiber \(F^{-1}(0)\) is finite and cannot
contain the image of a nonconstant curve.

It follows that each component of \(Y\) through \(o\) lies in \(Z\).
Removing the finitely many other components gives the local equality.
The linear subspace \(\ker N^e\) has codimension
\(\operatorname{rank}N^e\), so its inverse image is cut out by that
many functions. Another application of Krull's height theorem yields
\(r\le \operatorname{rank}N^e\).

## Negative derivations

Let \(R=k[x_1,\ldots,x_n]\) have positive weights \(a_i\) and
irrelevant ideal \(\mathfrak m=(x_1,\ldots,x_n)\). Let
\(I=(f_1,\ldots,f_m)\subseteq\mathfrak m^e\) be
\(\mathfrak m\)-primary, where \(e\ge 2\) and the \(f_i\) are
homogeneous of weights \(b_i\). Let \(S_+\) denote the positive
degrees of monomials in \(R\). Fix an integer \(d>0\). If
\[
b_i-b_j-d\notin S_+\qquad\text{for all }i,j,
\tag{2}
\]
then a nonzero degree-\(-d\) derivation of \(R/I\) requires
\(m-n\ge e-1\). For an Artinian complete intersection
(\(m=n\)), the degree-\(-d\) derivations vanish. In particular, for
these complete intersections all negative derivations vanish if
\[
\max_i b_i-\min_i b_i\ \le\ \min_i a_i.
\tag{3}
\]

To prove this, lift the image of each generator to a homogeneous
polynomial of degree \(a_i-d\), allowing the zero lift. The resulting
derivation \(\Delta\) on \(R\) preserves \(I\). The images in \(R/I\)
have zero constant term. Indeed, if the image of \(\overline x_i\)
under the derivation were a nonzero scalar \(c\), applying it to
the first vanishing power \(\overline x_i^{\,h}=0\) would give
\(hc\overline x_i^{\,h-1}=0\), a contradiction. Since \(I\) has
no constant term, a degree-zero lift of a zero image also vanishes.
Thus \(\Delta\)
fixes the origin. It lowers positive weight and is locally
nilpotent, so \(\exp(t\Delta)\) acts on \(k^n\).

Write \(\Delta f_i=\sum_j g_{ij}f_j\) with coefficients of weights
\(b_i-d-b_j\), by taking homogeneous parts of any expression in
the ideal. Condition (2) makes them scalars or zero. Choose the
scalar matrix \(N=(g_{ij})\) with entries zero whenever
\(b_j\ne b_i-d\). It is nilpotent since each row uses only strictly
lower relation weights. Consequently \(F=(f_1,\ldots,f_m)\) is
equivariant for \(\exp(tN)\). This argument also applies whenever
a lift stabilizes the span of the \(f_i\): taking homogeneous parts
of the scalar expressions gives such a matrix.

The map \(F\) is finite. Choose finitely many homogeneous
representatives of a vector-space basis of \(R/I\). In any
homogeneous degree, subtract a scalar combination of those
representatives to get an element of \(I\), and express it as a
sum of the \(f_i\) times polynomials of smaller weight. Induction
on weight shows that the representatives generate \(R\) over
\(k[f_1,\ldots,f_m]\).

If the original derivation is nonzero then the fixed locus of the
action on \(k^n\) is proper, hence \(r\ge 1\). By (1), \(N\) has a
Jordan block of size at least \(e+1\). Each block of size \(h\)
contributes \((h-1)-\max(h-e,0)\) to
\(\operatorname{rank}N-\operatorname{rank}N^e\). The block of size
at least \(e+1\) contributes \(e-1\), and (1) bounds the total
by \(m-n\). Finally, (3) guarantees (2) for each \(d>0\), since
the least element of \(S_+\) is \(\min_i a_i\).

For rational coefficients one can extend scalars to an
algebraic closure. A nonzero rational derivation remains nonzero.
For even cohomological degrees and positively elliptic spaces,
Meier's Theorem A turns this vanishing into the collapse in
Halperin's conjecture. The argument gives no general dimension cutoff.
[Meier](https://link.springer.com/article/10.1007/BF01450686),
[Kennard–Wu, Section 2](https://arxiv.org/abs/2104.04086).

## Degree profiles with arbitrarily many generators

For \(q\ge 3\) let \(x_i,y_i\), \(1\le i\le q\), have weights
\(q,q+1\), respectively, and let \(B=q(q+1)\). Take \(2q\) relations
\[
y_i^q-x_i^{q+1}\quad (1\le i\le q),\qquad
\sum_{i=1}^q x_i^j y_i^{q-j}\quad (1\le j\le q).
\]
Their weights are \(B\) and \(B-j\). Over an algebraic closure, each
equation \(y_i^q=x_i^{q+1}\) gives
\((x_i,y_i)=(t_i^q,t_i^{q+1})\), taking \(t_i=y_i/x_i\) when
\(x_i\ne0\). The other equations are power sums in the \(t_i\) with
exponents \(B-q,\ldots,B-1\). If \(u_1,\ldots,u_\ell\) are the
distinct nonzero \(t_i\) with multiplicities \(m_i\), the first
\(\ell\) of these sums, ordered by increasing exponent, form a
Vandermonde system on the vector \((m_i u_i^{B-q})_i\). It is
invertible, which contradicts \(\ell>0\) in characteristic zero.
The origin is the only common zero. The \(2q\) equations are
therefore a homogeneous system of parameters in a polynomial ring
and hence a regular sequence. The spread in (3) is exactly \(q\).
Doubling all weights gives even generator degrees and formal
dimension \(q(4q^2-q-3)\), starting at \(90\) for \(q=3\), from the
sum of the relation weights minus the sum of the generator weights.

The semigroup condition also covers some larger spreads. For
\(q\ge4\), take any homogeneous Artinian complete intersection with
weights drawn from \(q,q+1\) and relation degrees drawn from
\(q(q-2),q^2-1\). The smaller relation degree exceeds \(q+1\),
so every relation belongs to \(\mathfrak m^2\). Pure powers give
examples with those degrees.
A nonzero negative derivation would have \(d=1\), since every
generator must map to a positive degree and \(q\) is the only
positive monomial degree strictly below \(q+1\). The only positive
candidate among the differences \(b_i-b_j-1\) is \(2q-2\),
which lies strictly between \(q+1\) and \(2q\). It is outside
\(S_+\), so (2) applies even though the spread is \(2q-1\).

## Sharpness and limits

Let \(X=k^2\) and act by \((x,y)\mapsto(x,y+t x^a)\), with \(a\ge1\).
The map with coordinates
\[
F_j=x^{a(e-j)}y^j\qquad (0\le j\le e)
\]
is finite because it includes \(x^{ae}\) and \(y^e\). Its order at
the origin is \(e\). Its target action has \(N F\) with entries
\(jF_{j-1}\), where the first entry is zero. This is one Jordan
block of size \(e+1\). The fixed locus is the line \(x=0\), and
(1) is an equality on both sides. The same monomial family,
with the variables interchanged, appears in Chen–Yau as an example
for their generalized Halperin conjecture.
[Chen–Yau, Example 1.8](https://www.mathnet.ru/eng/sm10201).

Use weights \(1,a+1\) on \(x,y\). The derivation \(x^a\partial_y\)
has degree \(-1\) and descends to a nonzero derivation when \(e\ge2\),
since \(x^a\notin(F_0,\ldots,F_e)\). Here \(m-n=e-1\).
Taking \(e=1\) gives a nontrivial action on \(X\) even when \(m=n\),
with a zero derivation on the quotient.
Dropping \(F_e\) produces an infinite fiber over zero, and the
remaining block has \(N^e=0\) even though \(r=1\).

The relation-span condition is essential to the bound on \(m-n\).
With weights \(1,3\) and \(h\ge3\), the derivation \(x^2\partial_y\)
preserves \(I=(x^3,x^2y,y^h)\) and is nonzero on the quotient.
Here \(m-n=1\) and \(I\subseteq\mathfrak m^3\). The image of
\(x^2y\) is \(x^4\), outside the scalar span of the relations.
In characteristic \(p>0\), the Artinian complete intersection
\((x^p,y^p)\) with weights \(p+1,p+2\) satisfies (2) for \(d=1\),
but \(x\partial_y\) descends to a nonzero derivation because the
derivatives of the two \(p\)-th powers vanish.

## Prior work and replay

Kennard–Wu prove the general formal-dimension bound of \(20\).
Papadima–Păunescu use reducedness of the quotient by the first
\(n-1\) relations in degree order. Chen–Yau–Zuo impose a lower
bound on each relation degree, and Chen–Yau develop that approach
further.
[Kennard–Wu](https://arxiv.org/abs/2104.04086),
[Papadima–Păunescu, journal abstract](https://www.sciencedirect.com/science/article/pii/S0021869396902343),
[Chen–Yau–Zuo, Main Theorem A](https://archive.ymsc.tsinghua.edu.cn/pacm_download/89/9361-TAMS19.pdf),
[Chen–Yau, Theorem 1.3](https://www.mathnet.ru/eng/sm10201).

Kraft–Procesi use a stable span of homogeneous relations to define
a finite equivariant map for a connected reductive group. Bonnet
studies the induced morphism of invariant quotients for finite
equivariant maps. Estimate (1) concerns the fixed locus of an
additive action and its dependence on the order of vanishing of the
map. The accompanying search record gives the queries and returned
results.
[Kraft–Procesi, Remark 2.4, Theorem 3.1 and Corollary 4.2](https://www.numdam.org/item/10.5802/aif.1115.pdf),
[Bonnet, Theorem 1.4](https://arxiv.org/abs/math/0604148).

The proof above is algebraic. The verifier uses exact arithmetic
for the shear action and its ranks, the degree profiles, and sample
values of a normalized orbit for the action
\(\Phi_t(x,y,z)=(x,y+tx,z+ty+t^2x/2)\).
For the latter it uses the quadratic Veronese map and rescales
\(p(s)=(s^2 A,sB,0)\) by \(t=\tau/s\).
It requires Python 3 and the standard library. Each
`--negative-control` value below must exit nonzero.

    python3 -E -B -O experiments/equivariant-relation-space-obstruction/verify.py
    python3 -E -B -O experiments/equivariant-relation-space-obstruction/verify.py --negative-control nonfinite
    python3 -E -B -O experiments/equivariant-relation-space-obstruction/verify.py --negative-control low-order
    python3 -E -B -O experiments/equivariant-relation-space-obstruction/verify.py --negative-control lost-orbit-term
