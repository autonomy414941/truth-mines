# Weight one and full row rank in Chowdhury's arc matrices

At the first eight-point case in characteristic three, two sufficient conditions
for the MDS extension test give different answers even after quantifying over
**all arcs over one field**. An exhaustive proof over the field of order nine
gives the counterexample. A construction on a normal rational curve explains
why this separation disappears over every larger field of the same
characteristic. In general, the same curve gives the converse to Fan's
field-independent full-row-rank theorem and examples with no coordinate unit
anywhere in the column space.

## The matrix and the quantifiers

Let \(G=(v_i)_{i\in X}\) be an arc in \(F^k\). Thus \(m=|X|\ge k\), and every
\(k\) columns form a basis. Write \(b=k-1\). The rows of \(M=M_G^{\uparrow e}\)
are the \(b\)-sets \(C\subset X\). The columns are disjoint pairs \((U,S)\)
with \(|U|=e\) and \(|S|=b-1\). Fix an order on \(X\), use it within \(C\),
and put
\[
 M(C;U,S)=\mathbf1_{\{S\subset C,\ C\cap U=\varnothing\}}
                 \prod_{u\in U}\det(v_u,v_C).
\]
The empty product is one. Write \(R(G)\) for full row rank and \(W(G)\) for
the existence of a standard coordinate vector in the column space. Equivalently,
\(W(G)\) holds if some coordinate vanishes on the entire left kernel, by
finite-dimensional linear duality. A left-kernel vector with every coordinate
nonzero therefore disproves \(W(G)\).

Changing coordinates by \(T\in\mathrm{GL}_k(F)\) scales the matrix by
\(\det(T)^e\). Rescaling the point representatives by \(a_i\ne0\) scales row
\(C\) by \((\prod_{i\in C}a_i)^e\) and column \((U,S)\) by
\(\prod_{u\in U}a_u\). Reordering \(X\) relabels the rows and columns and
contributes the sign of the reordering inside each \(C\), raised to \(e\).
These operations preserve rank and the number of coordinate vectors in the
column space.

Immediately after Theorem 1.15, Chowdhury proposes the implication
\[
   (\forall G\ W(G))\quad\Longrightarrow\quad(\forall G\ R(G))
\]
at fixed \(q,k,e\), with \(0\le e\le q-2k+4\) and \(m=2k-3+e\).
Both quantifiers range over the same arcs in \(\mathbb F_q^k\). An example
satisfying \(W(G)\) and failing \(R(G)\) proves only the individual
separation. Theorem A also establishes the universal antecedent.
[Chowdhury, EJC 23 (2016), P4.29, Definition 1.3 and text following Theorem 1.15](https://doi.org/10.37236/5713).

## Theorem A. The fixed-field counterexample

For \((q,k,e,m)=(9,5,1,8)\), every arc satisfies \(W(G)\), and some fail
\(R(G)\). The two projective equivalence classes of unordered arcs give
the following complete table.

| Plane eight-arcs through the chosen frame, counted as sets | Rank of \(M\) | Coordinate units in its column space |
|---:|---:|---:|
| 105 | 69 | 10 |
| 210 | 70 | 70 |

Here \(8=2k-3+e\) and \(e=1\le q-2k+4=3\). This disproves the implication
within its stated parameter range.

**Proof by exhaustive finite arithmetic.** We give two enumerations with
different normalizations, field presentations and linear systems. Each covers
the universal quantifier.

1. Pass to the projective plane by Gale duality. If \(H\) is a full-rank
   \(3\times8\) matrix, choose \(K\) with row space \(\ker H\), viewed as
   a space of row vectors under transposition. The five columns of \(K\)
   indexed by \(C\) are dependent exactly if there is a nonzero vector in
   \(\ker K=\operatorname{row}(H)\) supported on \(C\). Such a vector exists
   exactly if a nonzero linear functional kills the three complementary
   columns of \(H\). Thus the arc condition passes in both directions.
   Taking the orthogonal complement twice gives the inverse operation.
   A permutation acts identically on both coordinate label sets and a
   diagonal scaling acts by its inverse on the dual. This gives a bijection
   on equivalence classes.
2. In \(\mathbb F_3[i]/(i^2+1)\), normalize the first nonzero coordinate of
   a projective point to one. Among the 91 plane points fix the three basis
   points and \((1,1,1)\). Any ordered four arc points can be sent uniquely
   to this frame by a projectivity. Indeed, use the first three as a basis
   and diagonally scale the three nonzero coordinates of the fourth.
   Append the four extra points in increasing order outside all secants of
   the current set. This visits each framed set once. Its equivalence class
   within the enumeration consists exactly of the sets obtained by mapping
   each ordered quadruple in it to the fixed frame, since the preimage of
   the frame determines a projectivity.
3. For one representative of each class write \(H=[I_3\mid B]\) and take
   \(K=[-B^{\mathsf T}\mid I_5]\). Form all \(\binom84=70\) rows and
   \(8\binom73=280\) columns of \(M_K^{\uparrow1}\) using raw determinants.
   Echelon reduction of its columns gives the rank. Reducing each coordinate
   vector against the same basis decides its membership. The first verifier
   executes these three steps and obtains the table.

For an independent exhaustive calculation, normalize five chosen columns of
the original five-dimensional arc to \(I_5\), and the sixth to \(\mathbf1\)
by row and column scaling. Write the last two columns as \(a,b'\). For
\([I_5\mid\mathbf1,a,b']\) the arc condition is that every square minor of
the three-column tail be nonzero, by expansion along the identity columns.
In particular the entries of \(a\) are distinct and nonzero. Permute the
five coordinates and scale \(a\) to a sorted representative of a five-subset
of \(\mathbb F_9^*\) modulo scalar multiplication. Scale \(b'_0=1\), then
enumerate its four remaining distinct entries and test the tail minors.
These operations preserve the normalized form. Representatives may repeat
an equivalence class, which does not affect either universal test.

Use \(z^2=z+1\) over \(\mathbb F_3\). For each of the resulting matrices
write \(M^{\mathsf T}x=0\) over \(\mathbb F_3\) using the basis \(1,z\).
Multiplication by \(a+vz\) has matrix
\(\left(\begin{smallmatrix}a&v\\v&a+v\end{smallmatrix}\right)\). The ternary
rank is twice the original rank by restriction of scalars. Both component
functionals at a coordinate belong to the ternary equation row span exactly
when that coordinate vanishes on the kernel. Otherwise the coordinate
projection of the kernel is all of \(\mathbb F_9\) by field linearity. This computes \(W\) directly
from the dual equations. The second verifier finds 63 normalized arrays,
21 with profile \((69,10)\) and 42 with profile \((70,70)\). For concrete
examples encode \(u+vz\) by the integer \(u+3v\), with \(0\le u,v<3\).
Both profiles occur already with \(a=(1,2,3,4,5)\); the two respective
choices for \(b'\) are \((1,4,6,7,3)\) and \((1,3,4,6,7)\). ∎

## Theorem B. The unique odd-field separation at eight points

Fix \(k=5,e=1,m=8\). Among admissible odd prime powers \(q\ge7\), every arc
satisfies \(R\) exactly when its field has characteristic \(p\ge5\). Every
arc satisfies \(W\) exactly when \(p\ge5\) or \(q=9\).

**Proof.** When \(p\ge5\), fix any target four-set \(C_0\), choose \(u\)
outside it and use only columns with \(U=\{u\}\). Rows containing \(u\)
vanish. On the other seven points the column block is a diagonal scaling of
the inclusion matrix \(I(C,S)=\mathbf1_{S\subset C}\), by the nonzero row
factors \(\det(v_u,v_C)\). Give the three-set \(S\) a coefficient
\(a_{|C_0\cap S|}\), with
\[
     (a_0,a_1,a_2,a_3)=(-3,1,-1,3)/12.
\]
Two four-sets on seven points have intersection size \(r\in\{1,2,3,4\}\).
Counting which element of \(C\) is dropped gives
\(r a_{r-1}+(4-r)a_r\), omitting the zero-multiplier term at \(r=4\).
Its four possible values are \(0,0,0,1\). The inclusion matrix therefore
generates the target coordinate vector. Undoing the row scaling leaves a
nonzero multiple of that vector. Every row can be targeted, proving \(R\).

In characteristic three the smallest admissible field is \(\mathbb F_9\),
covered by Theorem A. For \(q=3^h,\ h\ge3\), let \(\theta\) have degree \(h\)
over \(\mathbb F_3\). Choose any eight of the nine nodes
\(a+d\theta\) with \(a,d\in\mathbb F_3\) and take their normal-rational-curve
columns \((1,t,t^2,t^3,t^4)\). They form an arc by the Vandermonde determinant.

For any four chosen nodes \(D\), \(e_2(D)=\sum_{i<j\in D}t_i t_j\ne0\).
Before substituting \(\theta\), this is a polynomial of degree at most two.
Its constant and quadratic coefficients are \(e_2\) of the four intercepts
and of the four slopes. For four elements of \(\mathbb F_3\), \(e_2\)
vanishes exactly when at least three are equal. Indeed, two entries must be
equal, translation preserves \(e_2\) since \(3=6=0\), and translating the
repeated entry to zero leaves the product of the other two. Vanishing of
both coefficients would force three equal intercepts and three equal slopes.
Those triples overlap in at least two positions, contradicting distinctness
of the grid points. The nonzero polynomial survives in degree \(h\ge3\).

To check the left kernel explicitly put \(\Delta(C)=\prod_{i<j\in C}(t_j-t_i)\)
and \(w_C=e_2(X\setminus C)/\Delta(C)\), writing \(e_2\) on indices for the
corresponding symmetric function of their nodes. This is Pullagurla's formula.
Here is a direct verification using the normalization proved in the next section.
In the square-zero algebra there, \(L_0^2L_1^2\) has coefficient
\((2!)^2e_2(D)=e_2(D)\) at each four-set \(D\). Both \(L_0\) and \(L_1\)
kill this element since \(L_j^3=0\). Pairing by complementary monomials
annihilates every normalized column, and division by \(\Delta(C)\) transfers
the vector to the raw matrix. Every entry of \(w\) is nonzero by the grid
argument. No coordinate unit can lie in the column space. ∎
[Pullagurla, Theorem 4](https://doi.org/10.5281/zenodo.24834840).

## Theorem C. The field-independent converse to Fan's rank theorem

Fix an odd prime \(p\), \(k=b+1\ge2,\ e\ge0,\ m\ge k\). Put
\[
     m_0=b+e,\qquad m_1=b+e+\min\{b-1,(e+1)(p-2)\}.
\]
If \(m>m_1\), every \(m\)-point subarc of a normal rational curve in
characteristic \(p\) is rank deficient, whenever such a subarc exists.
Over a finite extension of \(\mathbb F_p\) there is such a subarc whose
column space contains **no** coordinate unit. If \(m<m_0\), every column
is zero since no \(b\)-set can avoid an \(e\)-set.

Consequently, each of the following properties holds exactly for
\(m_0\le m\le m_1\): full row rank for all arcs over all finite extensions
of \(\mathbb F_p\), and the existence of a coordinate unit for all such arcs.
The constructions below prove necessity. The positive
result **on** the interval, for arbitrary arcs, is Fan's Theorem 4.4; its
application is the only external rank theorem used in this corollary.
[Fan, Theorem 4.4](https://arxiv.org/html/2610.03740v2#S4.SS4).

**Normal-rational-curve calculation.** Take distinct finite nodes \(t_i\)
and \(v_i=(1,t_i,\ldots,t_i^b)\). Suppose \(m\ge b+e\). Divide row \(C\)
by \(\Delta(C)^e\), and column \((U,S)\) by
\(\prod_{u\in U,s\in S}(t_s-t_u)\). Since
\(\det(v_u,v_C)=\Delta(C)\prod_{c\in C}(t_c-t_u)\), the resulting entry
for \(C=S\cup\{i\}\) is \(\prod_{u\in U}(t_i-t_u)\), including the zero
entry if \(i\in U\). All rows not containing \(S\) vanish. For fixed \(S\),
these polynomials span \(F[T]_{\le e}\). Choose \(e+1\) nodes outside \(S\)
and take the products omitting one chosen node at a time. Evaluation on those
nodes gives an invertible diagonal matrix.

Define a graded commutative algebra and an ideal by
\[
 A=F[X_i:i\in X]/(X_i^2:i\in X),\quad
 L_j=\sum_i t_i^jX_i\ (0\le j\le e),\qquad J=(L_0,\ldots,L_e).
\]
Write \(X_S=\prod_{i\in S}X_i\). In the squarefree monomial basis the
normalized column space is exactly \(J_b\), since it is spanned by the
coefficient vectors of \(X_SL_j\) for \(|S|=b-1\). In particular its
codimension is \(\dim(A/J)_b\). This applies to a projective parameter set
after extending the field, if necessary, to choose a point outside it as
infinity. An invertible substitution of the two parameters on degree-\(b\)
homogeneous binary forms acts invertibly on the coordinate vectors, up to
point scalings. Rank and coordinate-unit membership descend because each is
tested by ranks of matrices over the original field (append the unit as a
column for the membership test).

When \(m>m_1\), at least one of the two integer inequalities below holds.

* **Interpolation, \(m\ge2b+e\).** Write \(P(T)=\prod_i(T-t_i)\). Set
  \(w_C=\Delta(C)^2/\prod_{i\in C}P'(t_i)\), with every entry nonzero.
  Its pairing with \(X_SL_j\), up to the common factor
  \(\Delta(S)^2/\prod_{s\in S}P'(t_s)\), is
  \[
      \sum_i \frac{t_i^j\prod_{s\in S}(t_i-t_s)^2}{P'(t_i)}.
  \]
  For \(S=\varnothing\) the products equal one. Otherwise the omitted
  indices in \(S\) contribute zero. For a polynomial \(f\) of degree
  \(\le m-2\), the coefficient of \(T^{m-1}\) in
  \(f(T)=\sum_i f(t_i)P(T)/((T-t_i)P'(t_i))\) gives
  \(\sum_i f(t_i)/P'(t_i)=0\). Apply this with degree
  \(j+2(b-1)\le m-2\). This proves deficiency for every affine choice
  and gives full support. In particular one can use any finite field of
  characteristic \(p\) with at least \(m\) elements for the construction.
* **Frobenius, \(m-b\ge (e+1)(p-1)\).** In \(A\), \(L_j^p=0\) since
  \(X_i^2=0\). If \(A_b=J_b=J_1A_{b-1}\), factor squarefree monomials to
  get \(A_{\ell+1}=A_1A_\ell\) and hence \(A_\ell=J_1A_{\ell-1}\) for all
  \(b\le\ell\le m\). Iteration gives \(A_m=J_1^{m-b+1}A_{b-1}=0\):
  every product of more than \((e+1)(p-1)\) generators repeats some \(L_j\)
  at least \(p\) times. But \(X_X\) is a basis of \(A_m\). This proves
  deficiency for every choice of nodes.

To obtain **full support** on the Frobenius side, set
\(s=m-b-(e+1)(p-1)\). Take the element of \(A_{m-b}\)
\[
  Q=\left(\prod_{j=0}^{e}L_j^{p-1}\right)
       \sum_{|S|=s}\left(\prod_{i\in S} t_i^{e+1}\right)X_S .
\]
Every \(L_j\) kills \(Q\). For each \((m-b)\)-set \(D\), the coefficient
of \(X_D\), as a polynomial in the nodes, is \(((p-1)!)^{e+1}\) times a
sum of distinct monomials. Their exponents on \(D\) use each value
\(0,\ldots,e\) exactly \(p-1\) times, and \(e+1\) exactly \(s\) times.
The factorials count orderings within the \(L_j\) powers. The sum is
nonempty even if \(s=0\), and the common coefficient is invertible.

One finite specialization works for all \(D\) simultaneously. Number the
indices \(i=0,\ldots,m-1\), put \(B=e+2\), take \(\theta\) of degree \(B^m\)
over \(\mathbb F_p\), and set \(t_i=\theta^{B^i}\). The nodes are distinct,
since a nonzero difference of their powers has degree below \(B^m\).
Each monomial just described becomes a power of \(\theta\) with a distinct
base-\(B\) exponent in \([0,B^m-1]\) for fixed \(D\). Thus every coefficient
is a nonzero polynomial evaluated below the degree of \(\theta\).
The functional \(v\mapsto[X_X](vQ)\) on \(A_b\) kills \(J_b\); its value
on \(X_C\) is the nonzero coefficient of \(X_{X\setminus C}\) in \(Q\).
Row normalization preserves full support on returning to the raw left
kernel. These constructions prove the converse and the stronger failure of
the weight-one test. For \(m<m_0\), distinct nodes in a sufficiently large
finite field furnish arcs as well. ∎

## What the results decide

Chowdhury recorded the deficient eight-point example over \(\mathbb F_9\);
Ball gave individual arcs separating the two criteria and observed cases
beyond the conjectured range with no unit. Pullagurla's Theorem 4 identifies
the deficient eight-point arcs in characteristic three by membership in a
normal rational curve and supplies their kernel formula. Theorem A decides
the universal antecedent over the same fixed field; Theorem B decides it
over every admissible odd field at these parameters. Theorem C concerns
sharpness across extension fields at arbitrary parameters. A normal
rational curve has \(q+1\) parameter points over \(\mathbb F_q\); none of
these examples supplies a \((q+2)\)-arc over \(\mathbb F_q\). The MDS
length conjecture outside its established ranges remains open.
[Chowdhury](https://arxiv.org/abs/1511.03623) ·
[Ball, Theorem 1.1 and discussion of Conjecture 1](https://arxiv.org/abs/1603.05795) ·
[Pullagurla, Theorem 4](https://doi.org/10.5281/zenodo.24834840) ·
[Fan, Theorem 1.1 and Lemma 5.1](https://arxiv.org/abs/2610.03740).

## Reproduction

Run from this directory with standard-library Python.

    python3 -E -B -O verify.py
    python3 -E -B -O independent.py
    python3 -E -B -O check_obstructions.py

The first two programs implement the two proofs by enumeration in Theorem A
and share no code. The third checks the seven-point inclusion coefficients,
both sides of the interpolation threshold, and all 280 raw column pairings
for each explicit kernel vector over the fields of orders 9 and 27. Changing
one entry of either vector makes at least one raw pairing nonzero. Five formal
Frobenius products check the coefficient counts and annihilation, including
positive slack and three distinct linear forms. The
general-parameter conclusions follow from the algebraic proofs.
