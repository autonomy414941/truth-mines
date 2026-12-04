# When does a weighted cyclic shift have a least numerical range?

Let \(S(w)_{j,j+1}=w_j\), with indices modulo \(n\) and all other entries zero. Write \(W(S)=\{x^*Sx:\|x\|_2=1\}\). A *least rearrangement* of weights \(w\) is an ordering whose numerical range is contained in the numerical range of every ordering of the same multiset.

**Theorem.** Every multiset of \(n\) nonnegative weights admits a least rearrangement if and only if \(n\le5\). In every dimension \(n\ge6\), every neighborhood of \((1,\ldots,1)\) contains an open set of positive weight vectors for which no least rearrangement exists. In particular there are counterexamples with pairwise distinct positive rational weights arbitrarily close to \(1\).

This answers the least-range existence question in §7 of Chien, Kirkland, Li and Nakazato. Their Theorems 4.4 and 5.3 supply the positive cases in orders four and five. Marionnet had already observed a numerical counterexample in order six (journal Remark 4.1). The question concerns a least element for one fixed multiset, so exhibiting two incomparable ranges alone would be insufficient. [Original paper](https://arxiv.org/pdf/2304.06050) · [Related results and priority](sources.md)

## Support directions and small dimensions

Use the doubled Hermitian part throughout:
\[
 H_\theta(w)=e^{i\theta}S(w)+e^{-i\theta}S(w)^*,\qquad
 \lambda_\theta(w)=\lambda_{\max}(H_\theta(w)).
\]
The support value in the convention \(\max_{z\in W}\operatorname{Re}(e^{i\theta}z)\) is \(\lambda_\theta/2\). Convexity and compactness make inclusion equivalent to comparison in every direction. The dihedral group \(D_n\) acts on the edge indices by cyclic shifts and reversals. A shift is a unitary relabeling. Reversal gives a relabeling of the transpose, and \(W(A^T)=W(A)\) by conjugating the test vector. All dihedrally equivalent orders therefore have the same support in each direction.

For \(n=1,2,3\) there is a single orbit of orders. For \(n=4,5\) the determinant expansion gives
\[
 \det(xI-H_\theta)=x^n-x^{n-2}\sum_jw_j^2+
 x^{n-4}M_2(w)-2\Big(\prod_jw_j\Big)\cos(n\theta),
 \qquad
 M_2(w)=\sum_{\{i,j\}\text{ disjoint edges}}w_i^2w_j^2 .
\]
Indeed the nontrivial permutation cycles in a determinant term are disjoint edge transpositions or one of the two directed full cycles. Choose an ordering maximizing \(M_2\). For every ordering \(v\), the chosen characteristic polynomial is at least that of \(v\) on \(x>0\), so is positive above the largest eigenvalue of \(H_\theta(v)\). That eigenvalue is nonnegative by trace zero and positive when some weight is nonzero, since then the Hermitian matrix is nonzero. This proves the inclusion directly, including zero or repeated weights. The explicit sorted patterns of the original low-dimensional results also pass to repeated or zero weights by continuity.

## Two perturbations of the constant cycle

Fix \(n\ge6\), put \(\zeta=e^{2\pi i/n}\), and write \(w=\mathbf1+\epsilon c\), where \(c\in\mathbb R^n\) and \(\epsilon>0\). Define
\(\widehat c_m=\sum_{j=0}^{n-1} c_j\zeta^{-mj}\) and \(f_m(j)=\zeta^{mj}/\sqrt n\). These modes diagonalize \(H_\theta(\mathbf1)\), with eigenvalues \(2\cos(\theta+2\pi m/n)\). The matrix element of the perturbation \(V=H_\theta(c)\) is
\[
 f_m^*V f_l
 =n^{-1}\big(e^{i\theta}\zeta^l+e^{-i\theta}\zeta^{-m}\big)\widehat c_{m-l}.
\]

At \(\theta=\pi/n\), the top eigenspace has basis \(f_0,f_{-1}\). The diagonal entries of the compression of \(V\) are both \(2\cos(\pi/n)\widehat c_0/n\), and the off-diagonal entry has modulus \(2|\widehat c_1|/n\). Thus
\[
 \lambda_{\pi/n}(\mathbf1+\epsilon c)
 =2\cos(\pi/n)+\frac{2\epsilon}{n}
 \big(\cos(\pi/n)\widehat c_0+|\widehat c_1|\big)+O(\epsilon^2).
 \tag{1}
\]

At \(\theta=0\), \(f_0\) alone spans the top eigenspace. The second-order coefficient is \(\sum_{m\ne0}|f_m^*Vf_0|^2/(2-2\cos(2\pi m/n))\), giving
\[
 \lambda_0(\mathbf1+\epsilon c)=
 2+\frac{2\epsilon}{n}\widehat c_0+
 \frac{\epsilon^2}{n^2}\sum_{m=1}^{n-1}\cot^2(\pi m/n)|\widehat c_m|^2
 +O(\epsilon^3).
 \tag{2}
\]
To express the coefficient using distances along the cycle, the ordering-dependent part of (2)'s quadratic coefficient is
\[
 -\frac{4}{n^2}\sum_{i<j}c_ic_j (j-i)(n-j+i).
\]
Indeed for \(1\le r<n\), Parseval applied to the indicator of \(\{0,\ldots,r-1\}\) gives \(\sum_{m=1}^{n-1}\sin^2(\pi mr/n)/\sin^2(\pi m/n)=r(n-r)\). Subtracting the contribution of \(1\) from \(\csc^2\) to obtain \(\cot^2\) adds only an order-independent term, since both \((\sum c_i)^2\) and \(\sum c_i^2\) are invariant under permutations. For the ordinary support \(\max_{z\in W(S)}\operatorname{Re}z=\lambda_0/2\), the ordering-dependent quadratic term is therefore \(-2\epsilon^2 n^{-2}\sum_{i<j}c_ic_j(j-i)(n-j+i)\).

For both expansions the unperturbed top cluster has a positive gap to its complement. To see the perturbation formulas, decompose along the top eigenspace \(E\) and its orthogonal complement \(F\). Write the unperturbed top eigenvalue as \(b\). For the top eigenvalue \(\lambda=b+O(\epsilon)\), elimination of its \(F\)-component gives the matrix on \(E\)
\[
 bI+\epsilon V_{EE}+\epsilon^2 V_{EF}
 (\lambda I-H_\theta(\mathbf1)_{FF}-\epsilon V_{FF})^{-1} V_{FE}.
\]
The inverse is bounded and equals \((bI-H_\theta(\mathbf1)_{FF})^{-1}+O(\epsilon)\). When \(\dim E=2\), the upper first-order bound follows from this equation and the matching lower bound by testing a top eigenvector of \(V_{EE}\). When \(\dim E=1\), the equation itself supplies the second-order coefficient. A fixed \(c\) has finitely many permutations, so a common sufficiently small positive \(\epsilon\) works for all of them.

## Arrangements with vanishing first Fourier coefficient

Put \(L=\{c\in\mathbb R^n:\widehat c_1=0\}\). Its stabilizer among coordinate permutations is exactly \(D_n\). Indeed \(L^\perp\) is the column span of the matrix with rows \((\cos(2\pi j/n),\sin(2\pi j/n))\). Its columns are orthogonal with squared norms \(n/2\). A permutation preserving this span therefore acts on the right by a two-dimensional orthogonal matrix permuting the vertices of the regular \(n\)-gon. Its vertex action is a rotation or a reflection. Conversely all these actions preserve \(L\).

For \(P\notin D_n\), \(L\cap P^{-1}L\) is consequently a proper subspace of \(L\). Outside their finite union, a vector \(c\in L\) satisfies \(|\widehat{Pc}_1|>0\) for every \(P\notin D_n\). Formula (1) then gives the original order a strictly smaller support at \(\pi/n\) than every nondihedral ordering.

## An adjacent transposition improves the other direction

Let \(Q\) be the real symmetric Fourier multiplier with eigenvalues \(q_0=0\) and \(q_m=\cot^2(\pi m/n)\) for \(m\ne0\). By Parseval the quadratic coefficient in (2) is \(c^TQc/n\). Let \(T\) swap indices \(0,1\), let \(h=e_0-e_1\) and let \(d(c)=h^Tc\). On \(L\) the linear forms \(d(c)\) and \(d(Qc)\) are independent. In fact the two real vectors \(c^{(m)}_j=\cos(2\pi mj/n)\), \(m=2,3\), belong to \(L\) and satisfy
\[
 d(c^{(m)})=1-\cos(2\pi m/n)>0,\qquad
 d(Qc^{(m)})=q_m\,d(c^{(m)}).
\]
Here \(0<2\pi/n<3\pi/n\le\pi/2\), so \(q_2>q_3\), including \(q_3=0\) at \(n=6\). In order five the modes \(2\) and \(3\) are conjugate and have the same multiplier.

Since \(Tc=c-d(c)h\),
\[
 (Tc)^TQ(Tc)-c^TQc=-2d(c)d(Qc)+d(c)^2 h^TQh .
 \tag{3}
\]
Independence lets us prescribe \(d(Qc)=1\) and any sufficiently small \(d(c)>0\) on \(L\). Hence the strict negativity in (3) holds on a nonempty relatively open subset of \(L\). A finite union of proper linear subspaces has empty interior there. Choose \(c\) from this open subset outside all the exceptional subspaces above.

Now fix \(\epsilon>0\) sufficiently small to keep the weights positive, to give every nondihedral permutation strictly larger support than the original order at \(\pi/n\), and to give \(T\) strictly smaller support at \(0\) by (2) and (3). The first comparison exhausts the candidates for a least range. The second eliminates the entire dihedral orbit. This proves nonexistence at the real weights \(w\).

Finally, for any two real weight vectors \(w,v\),
\[
 |\lambda_\theta(w)-\lambda_\theta(v)|\le 2\|w-v\|_\infty
\]
by the Rayleigh principle and the norm of a weighted shift. With \(\epsilon\) already fixed, all the finitely many strict comparisons persist on a ball about \(w\) in the full weight space. It contains vectors with pairwise distinct positive rational coordinates. Taking the initial \(\epsilon\) arbitrarily small places such open sets in every neighborhood of the constant vector. In particular, the rational approximation is made in the ambient weight space after both strict inequalities have been established at real weights. This completes the proof.

## Explicit rational controls

For the next table put the unique largest weight at edge \(0\). All unspecified weights are \(1\), and the two middle weights have the same value. The two listed pairs are the unique minimizing locations of these middle weights, up to reflection. Each cutoff separates the smallest doubled support from all competing orbits.

| Order | Middle, largest weights | Pair at \(0\) flux | Cutoff | Pair at \(\pi\) flux | Cutoff |
|---|---|---|---|---|---|
| 6 | \(2,3\) | \((2,4)\) | \(141/40\) | \((2,3)\) | \(17/5\) |
| 8 | \(3,5\) | \((3,5)\) | \(13013/2500\) | \((3,4)\) | \(2081/400\) |

Flux denotes \(n\theta\). Distributing the vertex phases by diagonal unitary conjugation puts the flux on the closing edge alone, with sign \(+1\) or \(-1\). For a listed cutoff \(s\), the winning signed adjacency matrix has top eigenvalue below \(s-1/100000\); every other orbit has top eigenvalue at least \(s+1/100000\). The verifier checks these inequalities by Sylvester's criterion on all six orbits for \(n=6\) and all twelve for \(n=8\). Thus any perturbation with sup norm less than \(1/200000\) preserves the separation between the original classes. For explicit distinct rational counterexamples add \(j/2000000\), \(0\le j<n\), to the entries of the sorted multiset. Every perturbed ordering inherits an original class under each of the two comparisons.

From this directory run:

~~~sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
~~~
