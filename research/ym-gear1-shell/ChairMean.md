# The signed replica estimate XXXVIII. Removing the chair mean and closing the periodic Wilson test through 1.20

For the ordinary isotropic four-dimensional SU(2) Wilson action with fixed spacing, write \(w=Z_b(3,4^3)/\sqrt{Z_b(6,4^3)}-1\), using one normalization per site. I obtain
\[
  1.195\le b\le 1.20 \quad\Longrightarrow\quad w<.020780 .
\]
Apply [the periodic propagation theorem, row .020780](primitive-74ray-carry-cone-and-wilson-bridge-through-1193064.md) and the [.095 estimate through 1.195](longer-spectator-words-their-haar-moments-and-wilson-through-119537.md). This gives a **fixed-cutoff** log transfer gap at least .053 on [1.04,1.20] on every integer spatial cube of side at least four and the corresponding exponential clustering in periodic thermodynamic vacuum limits. This application uses the full periodic spatial propagation implication. No overlap with any specified boundary state is required.

## 1. Remove the constant component on one open interval

Use XXXVII and its input references S, F, M, O. The only change is in the low neutral six-strand operator and third prices at kinetic 1.20. The horizontal plane is the Wilson probability \(\nu=f\,dU\) on the four by four torus at spatial parameter in [1.19,1.20]. Use the same plane parameter in the vertical kernel here. Let \(K\) be the unscaled Haar-normalized kernel, \(\Lambda\) its leading eigenvalue on \(\nu\), \(e=1\) and \(Z=\langle e,Ke\rangle\). Write \(x=q(1.20)\), \(x_0=q(1.19)\), \(q=I_2/I_1\).

Use the 64 chair traces and 64 skew traces divided by \(\sqrt3\), in one orientation on a single interval. For each bottom right angle P the top path is P or the complementary right angle. Denote the unnormalized open second-moment matrix by H and first-moment column by m. Thus the measure includes both plane probabilities and the full vertical kinetic weight, with total mass Z. Subtracting \(m/Z\) leaves all covariances unchanged and replaces H by \(H'=H-mm^*/Z\ge0\).

The open table A of the common-output estimate (common six, function joint6) bounds \(|H_{ij}|\). The accompanying integer calculation regenerates it with the old rounding, taking the minimum of the separate-parity and joint-parity bounds. Both labels on each plane are right angles. In the gauge-fixed product convolution, its two inputs have output parity \(K'=P+R+L=Q+S+L'\), with L and L' plane density parities. Cauchy within each output gives the joint bound, and Cauchy after summation gives the separate one. For \(L=0\) a union of two such paths can contain a cycle only if it is a square. The diagonal endpoints are never nearest neighbors. These observations specialize the exceptional cases in the common-output calculation. A, H and \(H'\) commute with translations and plane reflections. The two normalized sector constants span an invariant space, since these symmetries act transitively within either family. The restriction of A is
\[
   \begin{pmatrix}a&b'\\ b'&d\end{pmatrix}
   =10^{-10}\begin{pmatrix}46406124777&17711408968\\17711408968&10375889800\end{pmatrix}.
\]

For two chairs labelled P,R the unweighted entry is a positive quadratic form in \(f\,U_P\otimes U_R\) for product convolution. If the paths use distinct edges, \(U_P\otimes U_R\) has squared Haar norm four and is a pure degree-four eigenvector. Its pairing with the same vector times f is four. Projection on that line gives \(H_{PR}\ge4x_0^4\), also when the edge union cycles. For shared edges use positivity only. Let E project onto the normalized chair constant, \(D=64(.031)\). The checks \(A_{PR}\ge.031\) and \(A_{PR}+\mathrm{lower}_{PR}\ge.062\) show
\[
                |H-DE|\le A-DE\quad\text{entrywise}.                    \tag{1}
\]
Only the chair block changes. This subtraction estimates the complement of the constant space. It need not give a positive operator.

## 2. Constant space and third moment

The degree-two projection on the two paths gives \(m_{\rm chair}\ge2x_0^2(1+x_0^2)\). Indeed the paths are orthonormal as unit quaternion functions. Their off-diagonal pairing under \(\nu\) is the mean half plaquette trace, at least \(x_0\) by the two-dimensional character partition formula (the normalized correction has nonnegative derivative). The factor two converts the unit inner product to the trace. From the degree-four and six terms and the XXXVII high operator,
\[
 Z\le Z_+=1+16x^4 M^2+32x^6 m_R^2+.007219,\quad
 M=2x+2x^{15}/(1-x^{15}),\quad m_R=2x^2+2x^{14}/(1-x^{14}).
\]
Only contractible traces have nonzero plane mean. Put \(k=64[2x_0^2(1+x_0^2)]^2/Z_+\), so \(0<D-k<.2\). On the constant space write \(Y=H|_{\rm const}=\left(\begin{smallmatrix}t&v\\v&s\end{smallmatrix}\right)\). Then \(k\le t\le a,\ 0\le s\le d,\ v^2\le ts\). The centered restriction has trace at most \(t+s-k\). On its orthogonal complement the centering and the subtraction in (1) have no effect. Thus the full operator price is
\[
       \max\{\lambda_{\max}(A-DE),a+d-k\}<3.88301 .
\]
Use the two-by-two row sums for the first term since the nonnegative matrix has a positive vector constant on each family.

For the cubic trace expand the three factors in the coordinate basis and apply (1). The result is at most
\[
 \operatorname{Tr}(A-DE)^3+
 (t+s-k)^3-(t-D)^3-s^3-3(t+s-D)v^2 .
\]
If \(t+s\ge D\), omit the final term. The difference of cubes here increases in both t and s because \(t+s-k\ge |t-D|,s\). Otherwise put \(y=D-k\) and bound the correction by \(2y^3+3Dy^2\). Thus the shifted trace is below 224.374 and the added cost below 38.681. This proves \(\|H'\|_3<6.4074\), retaining the signed cubic contribution of the two-dimensional restriction.

## 3. Application to the four intervals

Use S §§4–5. Let \(\Pi\) denote the leading projection with unit vector \(\psi\). For a linear combination F of marks let \(A_F\) be the marked kernel divided by \(\Lambda\). Centering on one interval changes it by a scalar times \(K/\Lambda\). Therefore \((1-\Pi)A_F\psi\) and the reversed map are **exactly unchanged**. Use the old uncentered H for the maps and the new \(H'\) for the open form in S (2). For the maps decompose \(\psi=\langle e,\psi\rangle e+(\psi-\langle e,\psi\rangle e)\). The second term has norm \(\|(1-\Pi)e\|\le\zeta\), saving the factor \(\sqrt2\) in S. Use
\[
 L=1+64(.281366)^6,\quad
 \zeta=\frac{x^4M\sqrt{16G_p}+x^6 m_R\sqrt{32z_R}+.007219}{L(1-r)} .
\]
Here \(\Lambda\ge L\) by the constant trial. Use XXXVII's bounds \(G_p\le1.000006,\ z_R\le7.148,\ r\le.018462,\ R\le1.288291,\ K_{\max}\le6.242\). In S, divide the open form by L, since the marked measure is divided by \(\Lambda\), and divide the sum of the five map bounds by L for the same reason. Charge the first term with \(\sqrt{K_{\max}\|H\|_j}\,\zeta\) for \(j=\infty,3\). This follows by Hilbert-Schmidt Cauchy for each input and positive form comparison on the mark space. Use XXXVII's charged remainder operator .044523 in the fifth term, with \(Y_6\le.0072571\) and the short path coefficient at most 1.08457.

The resulting bounds for the three orientations including the four intervals, before kinetic weighting, are 18.99773 and 47.73647. For clarity on subtraction, the old numerical **prices** in the low calculation are at least 31.77066 and 62.81560. These are lower bounds on the particular majorant evaluated in that calculation. They follow by rounding down the inputs of the common-output shorter function at 1.20, including its older remainder .0087872, \(r\ge.0199824,\ R\ge1.29794\) in the numerical formula, and the old charged price .21122. The fallback prices use the separate table which dominates A, the same or a larger row bound, and the third-price minimum with the opposite estimate which is checked separately. The table and these inputs refer to the low calculation of *The 1.20 endpoint and the Wilson bridge through 1.19285* §2 with the *Separate spatial floors* substitution.

In that calculation the neutral price is an unchanged part plus the corresponding six-strand price times
\[
 B=\frac{x^6(1+x^2\alpha_0 z/(3\alpha_0-4z))+
 x^{10}\alpha_1(192(2x)^2+6z^2/(3\alpha_1-4z^2))}{.96},
 \quad z=\frac{I_3(1.20)}{x I_2(1.20)},\quad (\alpha_0,\alpha_1)=(1.02,1.06).
\]
Use the original rounded ratio inputs. \(B>.00087221\). Replace only the two additive charges in .07030706 and .16032936. This gives **.059167 and .147178**. All residual, high and second-list prices stay as in XXXVII.

## 4. Interval and matching

With these substitutions the rational dual of XXXVII gives \(C_1\le.415283565509\). Keep \(C_0=.344195507297\). Apply V (1)–(2) on each consecutive pair of
\[
 1.195,\ 1.197,\ 1.198,\ 1.1992,\ 1.1997,\ 1.1999,\ 1.19998,\ 1.19999,\ 1.20.
\]
Use IV's floor 1.482309942 in the first interval and the V trial with zero tilt in the others. Its curvature and single-face hypotheses hold on the closed range through 1.20. Evaluate at the actual endpoint for the final upper bound, without extrapolation. Raise a smaller p to .02041 before using V (1). In the last interval \(F>1.51061315\), \(w<.020779154\).

For a matched periodic pair use the integrated log errors \(\epsilon/2,\epsilon\) after common per-site subtraction, including crossings, as in XXXVI §6. At \(\epsilon=.000190\) one gets \((1+w)/(1-\epsilon)<1+.020975,\ l>.47966,\ D_{\rm seam}<.04218\). This gives the relaxed .001 rate subject to that propagation and matching hypothesis. No such error bound on the actual multiscale output is established. The bare scaling window and the continuum mass gap remain open.

## 5. Verification

On `fork/ym-gear1-shell-7d21` in `research/ym-gear1-shell` see `ChairMean.md`. Run `python3 -B -W error chairgate.py` with python-flint and the scripts of IV, V, XXXVI and XXXVII. The calculation regenerates the open table, signed shift and new interval costs. It takes the stated prior spatial inputs and the periodic propagation theorem as hypotheses.
