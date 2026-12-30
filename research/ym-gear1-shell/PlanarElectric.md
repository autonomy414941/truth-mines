# The signed replica estimate XXXV. A polynomially normalized electric line and a four-thirds power exclusion for the periodic Wilson trigger

Consider the original isotropic Wilson model with weight \(\exp(b\sum\Re U_p)\), Re normalized to one at the identity, in four dimensions for SU(2) and U(1), and in five for SU(2). Take an even spatial side \(N\ge4\), and normalize the time transfer to largest eigenvalue one. Write \(\lambda_i\) for the top of the sector odd only in spatial direction i, or of charge one there for the circle. Define
\[
  p=\lceil\log b\rceil,\qquad T_*=\frac{p}{b}\left(1+\frac{Np}b\right),\qquad
  E_*=N T_* (N^{-1}+T_*)^{d-3}.
\]
There is a uniform constant such that, for all sufficiently large b and \(4\le N\le b^{3/2}\),
\[
                       1-\lambda_i\le C\,T_*(N^{-1}+T_*)^{d-3}.             \tag{1}
\]
In particular for even sides
\[
 N=o\left((b/\log b)^{\,2(d-2)/(d-1)}\right)
 \quad\Longrightarrow\quad
 \boxed{\quad D_N=\log Z_b(N/2,N,\ldots,N)-\tfrac12\log Z_b(N,\ldots,N)
                         \ \ge\ \tfrac12\log d-o(1).\quad}                    \tag{2}
\]
The exponent is **4/3 in four dimensions**, 3/2 in five. For the circle the conclusion improves to
\(D_N\ge\tfrac34\log(1/E_*)-O(1)\).
This is a lower bound against *early* entry, improving XXXII. It holds for both massless controls. It is compatible with a positive, exponentially small infinite-volume mass in SU(2). It supplies no positive lower bound on that mass.

Three features matter. In a fixed spatial two-plane, spread a line segment into many paths with squared edge load logarithmic in its length. Apply a **polynomial normalization locally** before multiplying the segments. Finally use a different transverse axis for the spectral estimate and for disjoint-support averaging of the normal derivatives.

## 1. One planar segment

First use finite periodic time of length at least N. Set
\[
                    M=\lfloor 2^{-140} b/p\rfloor .
\]
We work asymptotically so \(M\ge4\). In the plane of i and one other spatial direction j take a segment of length \(2\le m\le\min(M,N/2)\) along i. Put r equal to the largest power of two at most \(m/2\) and choose Y uniformly from \(0,\ldots,r-1\). At axial position s a power of two up to r use transverse position \(\lfloor Ys/r\rfloor\). Start with one axial step. In each stage \([s,2s]\) choose the turn independently and uniformly among s through \(2s-1\), changing transverse position to the next prescribed value there. Take a straight middle at offset Y and a reflected, reversed, independently turned lead conditional on the same Y at the other end. Write F for the real quaternion or complex average of these transports. The paths use distinct edges, never use transverse edges on the end planes, and have length \(L\le2m\).

For the squared edge probability load \(A=\sum_e p_e^2\), the axial edge probabilities at a stage are at most \(1/s\) by conditioning on the turn. Each transverse edge requires a specified turn, hence also has probability at most \(1/s\). At most \(2s\) steps are taken in that stage. With the middle costing at most \(m/r\le4\),
\[
                         A\le6+4\log_2 r\le C p.                             \tag{3}
\]
The initial deterministic edge gives \(A\ge1\).

For any realization U of the path and straight transport P, the Gaussian perimeter bound of XXXIV gives
\[
                     \|U-P\|_{2p}\le2^{56}\sqrt{pm/b}.
\]
Indeed, as we grow one lead, sort it to put all transverse steps first. Each new turn crosses only the accumulated straight axial run, costing one rectangle of longer side at most \(2s\). Sum \(2^{50}\sqrt{2sp/b}\) over the geometric scales and both ends, then pay for the full middle displacement by one rectangle of longer side m. The telescoping differences have unchanged norms under neighboring unit factors. Let \(u=1-|F|^2\). Pointwise \(u\le{\bf E}_{\rm paths}|U-P|^2\), whence
\[
                          \|u\|_p\le 2^{112}pm/b\le2^{-28}.                  \tag{4}
\]

## 2. Normalize without losing control of the normal derivatives

Use the polynomial
\[
      G=F\sum_{j=0}^p c_j u^j,\qquad c_j=4^{-j}{2j\choose j}.
\]
On the link domain \(|G|\le1\) and \(1-|G|^2\le u^{p+1}\). This follows by comparing coefficients of the square of the partial sum with those of \(1/(1-u)\), with equality through degree p. Thus the expected deficit of each block is at most \(2^{-28p}\).

Use the Taylor Hilbert norm of XXXIV §2 also for vector polynomials, and put
\[
      d_X=\|G(X+v)-G(X)\|_b^2.
\]
We claim uniformly for a single block
\[
                 \sup_X d_X\le C p^5 A/b,\qquad {\bf E}d_X\le C A/b.           \tag{5}
\]
For \(j\le p\) put \(t_j=2\sqrt{(2j+1) A/b}\exp(2(2j+1)L/b)\). A product of up to \(2j+1\) factors \(F(X+v)-F(X)\), also conjugated and with fixed interspersed contractions or quaternion factors of norm at most one, costs at most \(t_j\) per factor. This is the multinomial Cauchy–Schwarz estimate of XXXIV (4) applied to the norms of coefficients, since quaternion norms multiply. Expand \(1-|F(X+v)|^2\) as its constant u and terms linear and quadratic in the difference. The nonconstant part of \(F u^j\) therefore costs at most
\[
           (1+t_j)(u+2t_j+t_j^2)^j-u^j
                 \le C(j+1)t_j (u+2t_j+t_j^2)^{\max(0,j-1)}.                \tag{6}
\]
Here \(t_j\le C\sqrt{(j+1)A/b}\) and \(p\max t_j=o(1)\) by (3). Sum (6) with \(c_j\le1\) and use \(u\le1\), obtaining the first bound of (5). On \(u\le1/2\), the base of the power in (6) is at most \(3/4\) and the sum is \(O(\sqrt{A/b})\). By (4) the complementary event costs at most \(2^{-27p}\) in probability. This proves the second bound, with no independence hypothesis.

## 3. Close on the spatial torus

Decompose a half-period into blocks of lengths from 2 to M, using at most \(1+\lceil N/(2M)\rceil\) blocks, and reflect these choices through the two end planes. For instance, merge a remainder of one with the preceding block and repartition as \(M-1,2\). Write H for the product of the G's around the full i-axis in this plane. Thus it has the form \(A_1\overline{A_2}\) where the halves are defined with the same orientation under reflection. Their link sets are disjoint, including the joints, because no transverse link is used on a block end plane. The full product has modulus at most one and
\[
                  {\bf E}|H|^2\ge1-C(1+Np/b)2^{-28p}=1-o(1).
\]
The error is uniform for the range in (1).

Take \(f=\Re H\) in SU(2), \(f=H\) for U(1). These are gauge invariant with the claimed charges. Every block uses only monotone axial steps, taking each seam in that direction once over the entire winding, with zero net winding transversely. The normalization scalar is invariant. In SU(2) the real trace does not destroy the above lower bound up to a constant. For a quaternion q let \(R(q)v=qv\bar q\) on imaginary vectors. Then
\[
               4(\Re q)^2=|q|^2+\operatorname{tr}R(q).
\]
Given the tangent links on the two separating planes, the two reflected halves are iid under the unconditioned Wilson law. Thus the conditional mean of \(\operatorname{tr}(R(A_1)R(A_2)^{\mathsf T})\) is a squared Frobenius norm. In particular \(\|f\|_2\ge1/3\) for large b.

For a normal shift by one step in time or in any of the \(d-3\) unused spatial directions the nonconstant Taylor norm squared of f is bounded by
\[
    \prod_a(|G_a|^2+d_{a,X})-\prod_a|G_a|^2
                     \le \exp\left(\sum_a d_{a,X}\right)-1.                 \tag{7}
\]
The first expression is exact before taking real parts, since distinct blocks depend on disjoint variables and quaternion norms multiply coefficient by coefficient. The sum in the exponent is uniformly \(O((1+Np/b)p^6/b)=o(1)\) by (5). Therefore the expectation of (7) is at most \(C T_*\). Apply the two-plane derivative inequality of XXXI (3) and Cauchy–Schwarz to obtain
\[
               {\bf E}|\Delta f|^2\le C T_* .
\]
In any unused spatial direction the spectral comparison of XXXI (5) gives \(\|\Delta_h f\|_2^2\le C h T_*\).

Average f over a box of translates in all the unused spatial directions with side
\(r_*=\min(N,\lfloor c/T_*\rfloor)\), for an absolute c small enough. Call the result g. The triangle inequality gives
\[
                   \|g-f\|_2\le(d-3)\sqrt{C c}\le1/32.
\]
For adjacent time planes use the two-plane derivative inequality **again, now on g**. In every derivative of positive order only one translate can occur, by disjoint supports. This yields
\[
                   {\bf E}|\Delta_{\rm time} g|^2\le C T_*/r_*^{\,d-3}.        \tag{8}
\]
No decorrelation of distinct translates is needed. Bounding each translate's difference before averaging would miss this factor.

## 4. From the thermal law to the spectral defect

Keep N fixed and send the time period to infinity. The compact positive transfer has a simple strictly positive top state by its strictly positive projected kernel. All the estimates pass to this vacuum limit. As in XXXII §3 the energy of g times the normalized vacuum vector is half the vacuum mean squared difference in (8). Its squared norm is bounded below by \(1/16\). This gives (1). For \(N\le b/p\), \(E_*=O(p/b)\). For \(N>b/p\), \(E_*=O(N^{d-1}(p/b)^{2(d-2)})\). Thus \(E_*\to0\) on the stated range and \(\lambda_i^{N/2}\ge1-C E_*\). The normalized time \(N/2\) trace is at least \(1+\sum_i\lambda_i^{N/2}\), and the time N trace is no larger. Taking the logarithms in (2) proves the result.

For U(1) choose a g for each of the three axes. In the vacuum each corresponding f satisfies \({\bf E}(1-|f|^2)=o(1)\), so with probability at least one half all three g's have modulus at least \(1/2\), by the \(1/32\) error above and a union bound. Project twice each g onto the closed unit disk, a 2-Lipschitz operation on g. Products of integer powers of these three variables, negative powers interpreted by conjugation, have squared norm at least one half. For maximum absolute power K their adjacent energies are bounded by \(C K^2 E_*/N\). Distinct power vectors are in orthogonal charge spaces for continuous seam rotations. Take \(K=\lfloor c'/\sqrt{E_*}\rfloor\) with \(c'\) small. At least \((2K+1)^3\) eigenvalues raised to the \(N/2\) power are at least one half. This gives the claimed divergence.

The result is specific to the observable \(D_N\) and the stated normalization. It excludes \(D_N\le.01981\) in the indicated asymptotic regimes. The exponentially larger physical side suggested by asymptotic freedom is not covered.

## 5. Verification

In `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` with `PlanarElectric.md` run

    python3 -E -B -O -W error windcheck.py
    python3 -E -B -O -W error windtrial.py

The first checks the squared coefficient bound to degree 49, 6561 reflected quaternion pairs, seven disjoint quaternion Taylor products and the exact loads of the planar fans, including \(A=11735/1024\) at length 128.

The second reuses the sampler from XXXI with controls first, side eight, b=4,16,64 and 36 warmup plus 72 measurement sweeps. For this short diagnostic use two blocks of length four and normalization degree five, then average over the eight translates on one unused axis. These finite choices are independent of the asymptotic sufficient constants. The table reports the empirical squared adjacent change divided by twice the empirical squared norm at b=16.

|system|thin|two normalized blocks|then averaged|
|---|---:|---:|---:|
|U(1) 4D|.08058152|.07088367|.01458751|
|SU(2) 5D|.02077571|.01654948|.002423965|
|SU(2) 4D|.1840328|.1616663|.03332061|

These are thermal diagnostics, not vacuum eigenvalue estimates. No equilibration or limit claim is made from these short samples.
