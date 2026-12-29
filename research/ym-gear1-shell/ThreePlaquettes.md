# The signed replica estimate IV. A short-period Wilson certificate through 1.196 by a change of interpolation variable and three marked plaquettes

This concerns the **ordinary unperturbed isotropic Wilson law**. The reference volume has spatial side 4, periodic times 3 and 6. Write
\[
  w(b)= Z_b(3,4,4,4)/\sqrt{Z_b(6,4,4,4)}-1.
\]
I obtain the following upper bounds using the endpoint and moment inputs below.

| interval of b | upper on w |
|---|---:|
| [1.195, 1.19595] | .02096412 |
| [1.19595, 1.196] | .02097194 |

In particular the criterion \(w\le.020975\) applies. With the earlier Wilson interval and the short-period propagation theorem this extends the lattice gap interval to **[0, 1.196]**. The rate supplied at the right endpoint is at least .001 on all integer spatial cubes of side at least 4. We do not transfer this improvement to perturbed laws here. No new step-scaling observable is used. The upper end is still well short of the weak-coupling window.

## 1. Precisely which estimates are inputs

Write \(n=192\) for both the number of spatial links and the number of spatial plaquettes on the three-torus of side 4. Use full traces \(\chi_p\), spatial probability \(\mu_h\propto\exp(h\Phi/2)\) against normalized Haar with \(\Phi=\sum_p\chi_p\). The normalized temporal link kernel has eigenvalues \(r_j(b)=I_{j+1}(b)/I_1(b)\) at twice-spin j, and \(q=r_1\). The kinetic operator uses the product of the link kernels with gauge projection. Denote the same kernel on spatial probability by T for the physical temporal parameter. In particular the constant trial \(F=\langle1,T1\rangle\) is a sum of squares of spatial moments times Haar kinetic eigenvalues. Projection off constants on spatial probability is denoted by P.

The following are previous finite estimates being used, not recomputed by the companion code.

1. Throughout \([1.19,1.20]\), the \(n\)-plaquette **covariance matrix** of the full traces has operator bound \(G=1.47334572\). In particular \(\operatorname{Var}\Phi\le nG\), and \((\log Z_{\rm sp})''\le48G\).
2. At \(v_0=1.19,\ v_1=1.20\), the centered Schatten 3 bounds for the comparison kinetic kernel are \(C_0=.359082804406,\ C_1=.449186990092\). The first uses spatial parameter 1.19 and the second permits the upper spatial endpoint in \([1.195,1.20]\). It suffices that the bounds dominate the true centered Wilson norms. This follows by positive form comparison at each endpoint.
3. At \(a_0=1.195\) in the temporal kernel, for every spatial \(h\in[a_0,1.20]\), use the previously checked constant-trial lower input \(F_0=1.482309942\) **from the single and pair masks only**, with the following detail from the two-mark proof. Put \(M=\mathbf E\Phi,\ m=M/n\). One has \(m\ge2q(a_0)\). Write
\[
 N=\sum_p(\mathbf E\chi_p)^2,\quad D=\sum_{p<r}\mathbf E\chi_p\chi_r,
 \quad C=\sum_{\rm adj}\mathbf E\chi_{\rm hex},\qquad L=D-C/2.
\]
There are 1,152 adjacent pairs, with \(\chi_{\rm hex}\) the trace after reduction across the common edge. In the earlier notation the certified lower expression before any final downward rounding or the prefactor at most one is
\[
                 1+q_*^4 U+q_*^6 B^2/1152+k^2/J\ge F_0,
\]
where \(q_*\le q(a_0),\ N\ge U,\ C\ge B>0,\ \sum_p\operatorname{Var}\chi_p\le V,\)
\[
 2k=191 U-V-B,\qquad 0\le k\le\min(Jq_*^4,2Jq_*^6B/1152),\qquad J<460000000 .
\]
For the last inequality one can bound the earlier \(J=17184/q_*^8+864/(g_2 q_*^6)\) from above using \(q_*\ge q(a_0)-2\cdot10^{-9}\), \(g_2\ge r_2(a_0)-.0065\). The actual Wilson \(r_2(a_0)\) is larger. The actual single and pair contribution including the constant is at least
\[
                   1+q_*^4 N+q_*^6 C^2/1152+L^2/J.
\]
In fact the singles are orthogonal by their parity masks. Split each neighboring product into its shared-link singlet, half the reduced trace, and the perpendicular spin-one term with squared norm \(3/4\). The disjoint products have norm one. Cauchy in the inverse kinetic metric gives the price J for their sum after removing the singlets. These are all supported on masks that are single plaquette boundaries or sums of two. The positive Wilson spectrum needs no signed-kernel prefactor.

We also use the external short-period implication at .020975 and the previous interval up through 1.195. None of the estimates below assume a measured infinite-volume mass.

## 2. Interpolation in the fundamental link eigenvalue

For \(a_0\le b\le H\le1.20\) take
\[
       \theta=\frac{\log(q(H)/q(v_0))}{\log(q(v_1)/q(v_0))}.
\]
On this interval \(\log q\) is increasing and strictly concave both in v and in \(\log v\). Moreover \(\log r_j(v)\) is convex in \(\log q(v)\) for **all** \(j\ge1\). Indeed put \(B_i=v I_{i+1}/I_i,\ E_i=v^2-2i B_i-B_i^2\). The first and second \(\log v\) derivatives of \(\log r_j\) are
\[
           m_j=j+B_{j+1}-B_1,\qquad d_j=E_{j+1}-E_1 .
\]
These formulas follow from the Bessel derivative and recurrence. The companion encloses \(m_1,-d_1,d_j m_1-m_jd_1\ (2\le j\le9)\) strictly above .04 on 64 intervals by monotonicity of the positive series for each \(I_i\).

The same enclosure gives \(m_1<1,\ -d_1>.18\). For \(j\ge10\), \(m_j>j-1.2\) and \(d_j\ge -v^2\) since each \(B_i\) is increasing. Therefore \(d_jm_1-m_jd_1>-1.44+8.8\cdot .18>0\). This last argument bypasses the comparison tail during interpolation. At H the product of the true temporal multipliers on Haar is dominated **with no curvature charge per link** by the geometric interpolant of the true endpoint operators. The physical kernel at b is smaller in form since successive Bessel ratios increase. Indeed each \(I_{i+1}/I_i\) is the first moment under a tilt by \(e^{v u}\) of a positive density proportional to \((1-u^2)^{i-1/2}\) on \([-1,1]\).

For clarity, let R denote the true diagonal kinetic operator on gauge-invariant Haar space and put \(f_h=d\mu_h/d\lambda\). Use the two-copy operator
\[
       M_{\sqrt{f_h\otimes f_h}}\,\mathcal V R^{1/2},\qquad
           \mathcal Vg(U,W)=(g(U)-g(W))/\sqrt2.
\]
Its squared Schatten 6 norm equals the centered Schatten 3 norm by the covariance Gram identity. Interpolate the positive diagonals on the left and right geometrically. Imaginary powers are isometric, so Schatten interpolation gives the geometric mean, first on finite kinetic truncations and then by passage to the limit. The spatial endpoint is \(h_1=v_0+(b-v_0)/\theta\in[b,v_1]\) by concavity of \(\log q\) in v. Replacing the geometric interpolation of spatial densities by \(f_b\) costs a constant by the exponential-family identity. Two density factors, their square roots, and the final squaring of the norm give a total multiplier at most \(\exp(48 G(v_1-v_0)^2\theta(1-\theta))\). Thus
\[
 \|P T P\|_3\le C_0^{1-\theta}C_1^\theta
               \exp(48G\cdot10^{-4}\theta(1-\theta))=:C_H.                   \tag{1}
\]
By the variational principle the excited eigenvalues of T are bounded termwise by those of its compression, and the top eigenvalue is at least F. Dropping the excited terms from the time-six denominator therefore gives \(w\le(C_H/F)^3\). Even with just \(F_0\) this gives \(w<.020973\) through 1.19570.

## 3. A lower variance on the spatial torus

Use the product of the unit three-spheres, with imaginary unit quaternions as orthonormal generators. Then \(\Delta\Phi=-12\Phi\). Set
\[
 A=\mathbf E|\nabla\Phi|^2,\quad H_2=\mathbf E|\operatorname{Hess}\Phi|^2,\quad
 \mathcal L=-\Delta-\tfrac h2\nabla\Phi\cdot\nabla .
\]
All expectation signs here refer to \(\mu_h\). Integrating by parts and applying Bochner with Ricci tensor twice the metric gives
\[
 A=24M/h,\qquad \mathbf E(\mathcal L\Phi)^2=2H_2-8A.
\]
Indeed if \(J_1=\mathbf E\,\operatorname{Hess}\Phi(\nabla\Phi,\nabla\Phi)\), the second left side is \(12A-hJ_1\) and integration of \(\Delta|\nabla\Phi|^2/2\) gives \(-hJ_1/2=H_2-10A\).

For a link e the diagonal Hessian block is \(-(\sum_{p\ni e}\chi_p)I_3\), with four incident faces. Its mean squared norm is at most \(3(4G+16m^2)\). For distinct links there is at most one common plaquette. Its mixed block has squared norm \(8+\chi_p^2\). Indeed after independent rotations and possible signs at the two links its entries are \(2\operatorname{Re}(e_i e_j P)\) in an imaginary quaternion basis, for holonomy P. There are 12 ordered pairs of distinct links per plaquette. Thus
\[
             H_2\le n(96+24G+60m^2).
\]
Apply Cauchy to \(A=\mathbf E[(\Phi-M)\mathcal L\Phi]\). Since \(A/n\ge20m,\ 2\ge m\ge 2q(a_0)>.564\),
\[
 \operatorname{Var}\Phi\ge
 \frac{n(20m)^2}{192+48G+120m^2-160m}>115 .                                  \tag{2}
\]
The middle function increases on this range since \(2(192+48G)-160m>0\).

We can now credit the previously discarded variance **in the old tangent inequality**. Exactly,
\[
  2L=191N-\sum_p\operatorname{Var}\chi_p+\operatorname{Var}\Phi-C,
\]
by isotropy. If \(k\ge4500\), apply the tangent to \(L^2/J\) at k and to the C square at B. The coefficients of \(N-U,C-B\) are nonnegative by the input checks. The added credit is \(k\operatorname{Var}\Phi/J\). If \(k<4500\), use the direct bound \(2L\ge191 n(2q(a_0))^2-nG-2304+\operatorname{Var}\Phi>9000+\operatorname{Var}\Phi\) and \(N\ge U,\ C\ge B\). This gives at least the same minimum improvement
\[
                             P_*=\frac{4500\cdot115}{460000000}=.001125.
\]
The argument adds this to a lower bound before any old downward rounding. In changing the temporal parameter from \(a_0\) to \(b\ge a\ge a_0\) every nonconstant term retained in these masks gains at least \((q(a)/q(a_0))^4\). Each of these masks has at least four odd links and every positive spin multiplier is q times a product of increasing successive ratios. This argument acts on the actual orthogonal mask contributions, leaving the spatial law fixed at \(h=b\).

## 4. Three marked plaquettes

On Haar take \(Y=\sum_{p<r<s}\chi_p\chi_r\chi_s\). A parity mask is the set of links odd under individual link sign flips, computed by symmetric difference. Each triple mask is disjoint as an index from all masks of §1. The full individual-link sign involutions preserve product Haar and commute with the kinetic diagonal. Consequently the new contribution can be added orthogonally in the kinetic Gram form even though the **spatial Wilson density** does not preserve the individual signs. Specifically, Cauchy applied to the spatial density gives the extra lower bound
\[
                              (\mathbf E Y)^2/\langle Y,R_b^{-1}Y\rangle_{\rm Haar}.
\]
The inverse is only used on a finite representation polynomial.

Here are the finite counts. Classify each triple by the number i of touching pairs, counting a pair if it shares a link. No parity mask occurs more than twice.

| i | triples | triples in repeated masks |
|---|---:|---:|
|0|953792|0|
|1|197376|0|
|2|8832|768|
|3|1280|512|

The companion enumerates all \(1,161,280\) masks directly, including the disjointness check against the singles and pairs. For an additional count check, each plaquette has 12 neighbors, 768 triples share one common edge, and 512 form corners around three axes. The repeated masks are exactly complementary triples on a cube. To see the last fact, a closed nonempty set of at most six distinct plaquettes needs at least four other plaquettes around one chosen square. Its cardinality is even, for example by the mod-two periodic one-cochain \(\alpha_i(x)=\sum_{j<i}x_j\) whose curl is identically one. Thus it has six. Each of the four edges has exactly one other incident face. Opposite neighbors cannot meet along an edge, so each of the four must meet both adjacent neighbors and the sixth face to close its three remaining edges. This forces all four onto the same side perpendicular to the initial square, and the final face opposite it.

Set \(q_a=q(a),\ d=q_a^2/r_2(a)>1\). Each product of three distinct traces has squared Haar norm one, integrating a private edge for each plaquette. A link of multiplicity one has spin label 1, multiplicity two allows 0 or 2, and multiplicity three allows 1 or 3. At a double link the inverse kinetic price relative to \(q_a^{-2}\) is at most d. At a triple it is at most \(d^3\), since \(q_a^3/r_3(a)<d^3\) in the checked rows. A triple link counts as three touching pairs. Since all multipliers increase, this also bounds the cost at b. Giving repeated masks a factor two by Cauchy within that mask yields
\[
 \langle Y,R_b^{-1}Y\rangle\le q_a^{-12}\mathcal B,\qquad
 \mathcal B=953792+197376d+9600d^2+1792d^3.                                   \tag{3}
\]

For the numerator, set \(S_j=\sum_p\chi_p^j\). Then \(6Y=\Phi^3-3\Phi S_2+2 S_3\). We have \(\mathbf E S_2\le nG+M^2/n\), \(\operatorname{sd}(S_2)\le2n\) by its range, and \(|S_3|\le8n\). The cubic tangent at M leaves remainder \((\Phi-M)^2(\Phi+2M)\), nonnegative except at \(\Phi<-2M\). The normalized Haar partition before undoing the exponential tilt is at least one by Jensen. Thus the probability of that tail is at most \(e^{-bM}\), and its contribution to a negative remainder is at most \((4n)^3 e^{-bM}<10^{-40}\). These estimates give
\[
  \mathbf E Y\ge N_a=
  \big[M_a^3-10^{-40}-3M_a(nG+M_a^2/n)-6n\sqrt{nG}-16n\big]/6,\quad M_a=2n q_a.
\]
Here we use the same plaquette lower argument \(m\ge2q(b)\) at the actual coupling, from positivity of the derivative of the normalized vertical transfer in three dimensions. For detail, treating a spatial axis as time, hold the horizontal law fixed. On each link the normalized nonconstant kinetic multipliers increase, so the derivative of the normalized time-four trace is nonnegative by positivity. The removed single-link normalizers have logarithmic derivative \(q(b)\). By symmetry this lower bounds each half trace. The cubic expression is increasing on \(M\ge M_a\) by differentiation.

## 5. Final comparison and reproduction

Combining the mutually orthogonal tests gives the lower bound at \(a\le b\le H\)
\[
                      F\ge 1+\big(q_a/q(a_0)\big)^4(F_0-1+P_*)+
                                      q_a^{12}N_a^2/\mathcal B.                \tag{4}
\]
Use the left endpoint for a, the right for H. For the two respective rows of §1's application, (4) gives \(F>1.49078149,\ 1.49225365\). With (1) the quotients cubed are below .02096412 and .02097194. No monotonicity of w in the coupling is assumed. The multiplicative two-gate comparison has \(|Z_3^2-Z_6|/(Z_3^2+Z_6)=((1+w)^2-1)/((1+w)^2+1)\) on the matched Wilson pair.

Run qbbridge.py and threefloor.py with python-flint, assertions enabled. Besides the 64 interval cells they check the integer parities, all numerical inequalities for the new bounds and the final comparison.
