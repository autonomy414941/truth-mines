# Addendum: generic finiteness after fixing three nonresonant real masses

This result uses the full-depth checks in *Finiteness on two exceptional
six-body mass families* (revised 16 December 2026), not the invalid
site argument in the older draft. It is distinct from the individual
rational-fibre statement. It gives no assertion on either of the two
resonance loci below.

**Claim.** Let \(a,b,c>0\) be fixed real masses. Suppose that for no
permutation of \((a,b,c)\) does either equation hold:
\[
  \frac{1}{\sqrt{c}}=\frac{1}{\sqrt{a}}+\frac{1}{\sqrt{b}},
  \qquad c^2(a+b)^4=(ab)^3.
\]
Then there is a nonzero \(G\in\mathbb Q(a,b,c)[X,Y,Z]\) such that the
normalized signed six-body fibre is finite at every positive real
\((a,b,c,x,y,z)\) with \(G(x,y,z)\ne0\).
In particular this applies when \(a=b=c>0\), and also when
\((a,b,c)=(1,1,2)\). It does not single out an individual fibre;
the rational-fibre theorem takes explicit arithmetic hypotheses instead.

## Proof

Set \(F=\mathbb Q(a,b,c)\), as a subfield of \(\mathbb R\). At the
generic point of the fixed-triple affine slice use
\[
 K=F(U,V)(t),\qquad m=(a,b,c,t,Ut^{12},Vt^{144}),
 \qquad \nu=\mathrm{ord}_t .
\]
The three last masses generate \(K\) over \(F\): use \(t=m_4\),
\(U=m_5/m_4^{12}\), \(V=m_6/m_4^{144}\). Thus this is the function
field of the intended three-dimensional slice, not of a smaller
one-parameter specialization. The primary curve-place valuation and
\(\nu\) form the same composite valuation as in the revised note.
Every depth equation and every integer check is unchanged; only the
coefficient residue field changes to \(F(U,V)\). This field is
orderable extending the given ordering of \(F\): for example, choose
two real numbers algebraically independent over the countable field
\(F\) as the images of \(U,V\). Every residue of a mass sum of
fixed labels is positive. Every residue in an algebraic extension
of \(K\)'s valuation is algebraic over \(F(U,V)\): apply a minimal
polynomial to a unit and divide all its coefficients by a nonzero
coefficient of minimal valuation before reducing. The resulting
polynomial is nonzero and annihilates the residue. Consequently
the leading-coefficient field embeds into \(\mathbb C\) fixing the
chosen real image of \(F(U,V)\).

It remains to replace the two explicit finite-field arithmetic tests:

1. **Unshared fixed triangle.** The characteristic-zero depth and
   site balances give simultaneously \(u_{12}+u_{23}+u_{31}=0\) and
   \(u_{ij}^4/(m_im_j)^2\) constant over the triangle, where the masses
   denote their residues. After common scaling in \(\mathbb C\),
   these are fourth roots of unity times
   \(\sqrt{ab},\sqrt{bc},\sqrt{ca}\). Three nonzero such terms
   cannot sum to zero unless on a common (real or imaginary) axis.
   There one length must be the sum of the other two. Divide by
   \(\sqrt{abc}\) to get the first forbidden relation.
2. **Fixed triangle sharing one auxiliary depth.** In the same
   notation as the displayed fixed-triangle cube ratios in the revised note, the cube ratios
   are \(A:-B:-C\) with positive \(A=(ab)^2/(a+b)\),
   \(B=(bc)^2/a\), \(C=(ca)^2/b\). Normalize the first root to
   \(A^{1/3}>0\). The remaining two, after negating them, are
   \(B^{1/3}\) and \(C^{1/3}\) times cube roots of unity. If one
   phase is nonreal, reality of their sum forces both nonreal and
   conjugate with equal magnitudes; then their sum is negative.
   Hence both phases are one, which gives
   \(A^{1/3}=B^{1/3}+C^{1/3}\) or
   \((ab)^3=c^2(a+b)^4\).
3. **Mixed cells.** The same two exact enumerators give 24
   consistently oriented two-leaf cells and no three-leaf cell.
   Their residue equation in the note is \(-1=(m_I/m_J)S^2\)
   with \(S\ne0\) a residue of a unit in \(K\), hence in the
   *ordered base* residue field \(F(U,V)\), not an arbitrary
   residue field extension. The right side is positive, impossible.

Thus the normalized signed system with all distances inverted has
zero-dimensional generic fibre. Its coordinate algebra is finite
over \(K\). Let \(R=F[X,Y,Z]\) be the mass-parameter coordinate
ring; each of the finitely many generators of the finite-type
algebra over \(R\) satisfies a monic polynomial over \(K\), and
finitely many coefficients and any torsion in these identities can
be cleared by inverting a single nonzero \(G\in R\). The localized
coordinate ring is then finite as an \(R_G\)-module, so each of its
fibres is finite. This proves the claim.

## Scope

Tomar, Hexagon 2611.00377v1, Theorem 1.1 p. 2 and Remarks 6.14/7.14
pp. 19/28, excludes the entire triple-equal and mass-sum loci in his
nonvanishing criterion. Liu–Liu, arXiv:2612.21783v1, Theorem 1(2)
and Corollaries 5–6, prove generic finiteness on every allowed
hyperplane and after any fixed pair; the last part of §3.6 allows
finitely many exceptions for the third mass after the first two
are fixed, without identifying these specific triples. The claim
above is conditional on two explicit equations and says nothing
where either vanishes. An actual signed curve exists at
\((1,1,1/4,1,1)\) in the five-body modified Roberts example, cited
in Liu–Liu §3.4. There is no inference from that signed curve
to a physical six-body counterexample.
