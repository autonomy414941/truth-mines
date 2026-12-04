# The transition exponent for balanced repetitions of an orthonormal basis

For every fixed dimension \(d\ge2\), the first transition of the finite \(p\)-frame potential occurs at distance of order \(1/N\) below 2, uniformly over nonzero residues of the number \(N\) of unit vectors modulo \(d\). We give finite bounds and all equality cases on the repeated-basis side. The proof works over the real and complex fields.

## Statement

Fix \(\mathbb F=\mathbb R\) or \(\mathbb C\) and \(d\ge2\). Write \(N=kd+r\), \(0\le r<d\). For a configuration \(X=(x_i)_{i=1}^N\) in the unit sphere of \(\mathbb F^d\), put
\[
 F_p(X)=\sum_{i,j=1}^N|\langle x_i,x_j\rangle|^p,\qquad
 B=(d-r)k^2+r(k+1)^2=N^2/d+\Delta,\qquad \Delta=r(d-r)/d.
\]
A balanced repeated basis has multiplicity \(k\) on \(d-r\) lines and \(k+1\) on the other \(r\) lines of an orthonormal basis. It has energy \(B\) at every positive exponent. Omitting the diagonal subtracts \(N\) from both energies.

**Theorem.** Suppose \(0<p<2\) and write \(\delta=2-p\).

1. If \(\delta N\ge 32768d^4\), then \(F_p(X)\ge B\), with equality precisely for balanced repeated bases, up to a common isometry, ordering, and individual unit scalars.
2. If \(0<r<d,\ k\ge r\) and \(\delta N\le (d-r)/(4d(d+1))\), there is a real configuration with \(F_p(X)\le B-\Delta/2\).
3. If \(r=0\) and \(N\ge d\), the conclusion of part 1 holds for every \(0<p<2\).

For \(N>16384d^4\), define \(p_*^{\mathbb F}(d,N)\) as the supremum of the exponents in \((0,2]\) at which a balanced basis minimizes. Part 1 supplies a nonempty interval, and \(k\ge d>r\) permits part 2. Every competing energy is nonincreasing and continuous in \(p>0\), while the balanced energy is constant. Consequently the set of optimality is an initial interval containing its positive upper endpoint. Since each real configuration is also a complex one, \(p_*^{\mathbb C}\le p_*^{\mathbb R}\).

At every \(0<p<p_*^{\mathbb F}\) the balanced basis is the unique minimizer up to the symmetries in part 1. A configuration with any squared overlap strictly between zero and one has strictly larger energy at \(p\) than at \(p_*^{\mathbb F}\), where its energy is at least \(B\). When all squared overlaps are zero or one, the energy is the sum of squared multiplicities of orthogonal lines. Integer balancing gives equality precisely in the stated cases. The choice of the \(r\) more frequent lines is absorbed by a common orthogonal or unitary change of basis.

If \(0<r<d\), part 2 gives strict loss of optimality at \(2-(d-r)/(4d(d+1)N)\). Since the optimality interval includes its endpoint, parts 1 and 2 imply
\[
 \frac{d-r}{4d(d+1)N}\ <\ 2-p_*^{\mathbb F}(d,N)\ \le\ \frac{32768d^4}{N}.
\]
The constants are sufficient bounds. The estimate leaves open monotonicity in cardinality and the exact dependence of the threshold on dimension and residue.

## A rounding inequality for the quadratic energy

Let \(P_x=xx^*\), \(s_{ab}=\operatorname{tr}(P_{x_a}P_{x_b})\), and set
\[
 S=\sum_a P_{x_a},\qquad F_2=\operatorname{tr} S^2,\qquad
 M=\sum_{a,b}s_{ab}(1-s_{ab}).
\]
Thus \(0\le s_{ab}\le1\). The trace identity
\[
 \|S-(N/d)I\|_F^2=F_2-N^2/d
\]
gives the quadratic Welch bound. We prove the following deterministic inequality for every configuration when \(N\ge8d^2\):
\[
                     B-F_2\ \le\ 8192d^4\,M/N.                 \tag{1}
\]
The key to the factor \(1/N\) is to compare the energies of the original and rounded frame operators after subtracting their common scalar part.

It suffices to treat \(F_2\le B\). Then
\(\|S-(N/d)I\|_{\mathrm{op}}\le\sqrt{\Delta}\le\sqrt d/2\) and \(S\succeq 3N I/(4d)\), since \(N\ge2d^{3/2}\). If \(M>N/(32768d^3)\), (1) follows from \(B-F_2\le\Delta\le d/4\). Assume henceforth \(M\le N/(32768d^3)\). Put
\(\zeta=1/(64d)\) and \(\eta=\zeta^2/2\).

**Finding \(d\) clusters.** Call an index good if its row sum in \(M\) is at most \(\eta\). At most \(M/\eta\le N/(4d)\) indices are bad. Removing their projectors gives \(S_{\rm good}\succeq NI/(2d)\). For each good anchor \(a\) and every point \(x\), the squared overlap \(s=|\langle a,x\rangle|^2\) is either at most \(\zeta^2\) or at least \(1-\zeta^2\). Indeed \(\min(s,1-s)\le2s(1-s)\). We call these alternatives low and high.

Choose a maximal collection of pairwise low good anchors. There are at most \(d\), since the Gram matrix of any \(d+1\) would have smallest eigenvalue at least \(1-d\zeta>0\) by Gershgorin's theorem. By maximality every good point has a high overlap with at least one anchor. If there were fewer than \(d\) anchors, a unit vector perpendicular to their span would have squared overlap at most \(\zeta^2\) with each good point, contradicting \(S_{\rm good}\succeq NI/(2d)\). Here we use the component orthogonal to an anchor, of norm at most \(\zeta\).

The \(d\) anchors \(a_1,\dots,a_d\) have Gram matrix bounded below by \((1-(d-1)\zeta)I\). Their frame operator has the same eigenvalues, so even a bad point cannot be low to all \(d\) anchors. A point high to an anchor satisfies \(\|P_x-P_a\|_{\mathrm{op}}\le\zeta\), by the rank-one identity \(\|P_x-P_y\|_{\mathrm{op}}=\sqrt{1-|\langle x,y\rangle|^2}\) (diagonalize on their span). A point cannot be high to two anchors since \(\sqrt{1-\zeta^2}>2\zeta\). Assign each point to its unique high anchor.

**Mass outside the principal lines.** Let \(n_i,S_i\) be the size and frame operator of cluster \(i\), and let \(\lambda_i,v_i\) be its top eigenvalue and a corresponding unit eigenvector. Every point outside cluster \(i\) has low squared overlap with \(a_i\). Hence
\[
 3N/(4d)\le \langle a_i,Sa_i\rangle\le n_i+\zeta^2 N,
 \qquad n_i\ge N/(2d).
\]
Within one cluster, \(\|P_x-P_y\|_{\rm op}\le 2\zeta\) by the triangle inequality through the anchor. Thus \(s_{xy}\ge1-4\zeta^2>1/2\). Write \(M_i\) for the contribution to \(M\) from ordered pairs within cluster \(i\). Since \(S_i\) is positive with trace \(n_i\), \(\operatorname{tr}S_i^2\le\lambda_i n_i\). It follows that
\[
 n_i(n_i-\lambda_i)\le n_i^2-\operatorname{tr}S_i^2
     =\sum_{x,y\in i}(1-s_{xy})\le 2M_i.
\]
For the total mass outside the principal lines this gives
\[
 T:=\sum_i(n_i-\lambda_i)\le 4dM/N.                         \tag{2}
\]
In the small-\(M\) case, \(T\le4/(32768d^2)<1\).

**Rounding.** Set \(A=\sum_i n_i P_{v_i}\) and \(D=A-S\). Then \(\operatorname{tr} D=0\) and \(\|D\|_*\le2T\) in trace norm: writing \(T_i=n_i-\lambda_i\), each cluster's difference has eigenvalues \(T_i\) and the negatives of its remaining eigenvalues, whose sum in absolute value is \(T_i\). Also \(\operatorname{tr} A^2\ge\sum_i n_i^2\ge B\), the last inequality being integer balancing of \(d\) counts summing to \(N\). The \(v_i\) need not be orthogonal. Expanding around \(S\) gives
\[
 B-F_2\le2\operatorname{tr}((S-(N/d)I)D)+\|D\|_F^2
 \le 2\sqrt d\,T+4T^2 \le (2\sqrt d+4)\,4d\,M/N.
\]
The coefficient is smaller than \(8192d^4\) for \(d\ge2\), proving (1).

## The two sides of the transition

For \(0<s\le1\), \(s^{1-\delta/2}-s\ge(\delta/2)s(-\log s)\ge(\delta/2)s(1-s)\). At \(s=0\) the inequality holds by continuity for \(0<\delta<2\). Thus \(F_p\ge F_2+\delta M/2\). Under the hypothesis of part 1 we have \(N\ge8d^2\), so (1) gives \(F_p>B\) whenever \(M>0\). If \(M=0\), each pair is collinear or orthogonal. There are at most \(d\) lines, and the energy is the sum of their squared multiplicities, with zeros appended to make \(d\) counts. Integer balancing gives exactly the asserted equality cases. When \(r=0\), the quadratic Welch bound alone and the same strict penalty prove part 3.

For part 2, take \(k-r\) copies of an orthonormal basis and \(r\) copies of a regular unit simplex of size \(d+1\) in the same space. Such a simplex is obtained by centering the \(d+1\) coordinate vectors of \(\mathbb R^{d+1}\) and normalizing in the hyperplane perpendicular to the all-ones vector. Its frame operator on that hyperplane is \((d+1)I/d\). The combined \(N\) vectors are tight and have \(F_2=N^2/d\).

Here \(\delta<1\). For \(0<t\le1\) and \(1\le u\le2\), \(0\le-t^u\log t\le1\) (maximize \(-t\log t\)); the values at zero are constant. Each ordered pair contributes at most \(\delta\) more at \(p=2-\delta\) than at 2. Pairs consisting of two ordinary basis vectors contribute exactly the same. At most \(2r(d+1)N\) ordered pairs involve a simplex vector, so the increase is at most \(2r(d+1)N\delta\le\Delta/2\). This proves the claimed strict comparison, also in complex space since it contains the real configuration.

## Relation to prior work and verification

See [the literature comparison](sources.md) and the [unedited registry report](prior-work.md). The [verification notes](verification.md) describe the exact controls and independent reviews. Run the controls from this directory.

```sh
python3 -E -B -O verify.py
```
