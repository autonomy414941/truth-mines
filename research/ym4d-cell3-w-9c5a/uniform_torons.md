# A uniform SU(2) torus integral with a general transported kinetic metric

31 December 2026, w-9c5a. This is a terminal-scale theorem with a proof independent of the descent to that scale. It recovers the known fixed-lattice leading constants while allowing both the terminal lattice size and the flat kinetic kernel to vary. The uniformity is used to compare a growing auxiliary grid to the **fixed** coarse Wilson integrals in the block sandwich. The estimates concern weak terminal coupling only.

## 1. Statement

Identify SU(2) with the unit quaternions with unit-round metric and Haar probability, \(v_G=2\pi^2\). The Lie norm is Euclidean, \([x,y]=2x\times y\). Let \(P_i\) be the four periods, \(p=\max P_i\), \(P_i\ge c p\), \(P_i\ge 2\), \(V=\prod_i P_i\). The main cases are \(P=(p,p,p,p)\) and \(P=(p,p,p,p/2)\). Let
\[
 B\to\infty,\qquad W=e^{(\log\log B)^2},\quad
 t=W/\sqrt B,\quad z\in[B/2,2B],\quad p^4\log B=o(W^2).
\]
Write \(r(A)=|1-A|\) and \(k(A)=\operatorname{Im}A\). Use either ordinary plaquettes or one center twist in plane \(14\), realized by \(-1\) on the \(14\) faces crossing both seams, \(+1\) elsewhere. Write \(F_f(U)=\sigma_f U_f\). Let \(I_\sigma\) be the integral of a nonnegative density with any extensive scalar removed. Assume the following.

* On \(\max_f r(F_f)\le t\) its value is \(\exp(-z S_\sigma+o(1))\) uniformly, with
\[
       S_\sigma(U)= \tfrac{c_d}2\sum_f r(F_f)^2+
                         \tfrac12\|J_U k(F)\|^2 .                       \tag{1}
\]
Here \(c_d\ge c_0>0\) and \(c_d\le C\). \(J_U\) is a periodization of common real translation-invariant cover rows with adjoint transports along prescribed paths. Include all channel weights by square roots. The rows and columns have uniform absolute exponential bounds in path length, including the distance of each read from its anchor. All coefficients are scalar on color, with any oriented changes of face convention included. At flat field use \(H=c_d I+J^*J\), \(H(0)=I\) in frequency coordinates. Equivalently the lower and upper ellipticity bounds, flat covariant symbol, and path-Lipschitz estimates proved below can be assumed directly.
* On the complement the density is at most \(\exp(-c_1 W^2)\) with \(c_1>0\). The same theorem holds if it is set to zero on any part of that complement.

Put \(w_i=e^{i k_i}-1\), \(\Delta(k)=|w|^2\), \(d(k)=w\wedge\) on one-forms, and
\[
 D_H(k)=\det\big(d(k)^*H(k)d(k)+ww^*\big)/\Delta(k)^4,\quad D_H(0)=1,
 \qquad h_H=\int_{\mathbb T^4}\log D_H(k)\,\frac{d^4k}{(2\pi)^4}.
\]
Use a scalar twisted Laplacian \(\Delta_\phi\) with eigenvalues \(\Delta((2\pi n_i+\phi_i)_i/P)\) for one full grid of integer frequencies (componentwise division). A prime omits the zero eigenvalue. The three characters \(\Phi\) have phases \((\pi,0,0,0),(0,0,0,\pi),(\pi,0,0,\pi)\). Define
\[
                    \mathcal B=v_G^{-3V}(2\pi/z)^{9V/2}
                                         \exp[-3V h_H/2].
\]
For growing \(p\), uniformly in the stated data,
\[
 \begin{split}
 I_+&=(1+o(1))\mathcal B\,
          \frac{\pi^4}{(2\pi)^{9/2}}\,
          \frac{V^{3/2}}{(\det'\Delta_0)^3}\, z^{3/2}\log z ,\\
 I_-&=(1+o(1))\mathcal B\,
                         \frac{2}{\prod_{\phi\in\Phi}\det\Delta_\phi}.
 \end{split}                                                         \tag{2}
\]
For bounded \(p\) these same formulas hold with the determinant of \(D_H\) left as an exact mesh product: replace \(\exp[-3V h_H/2]\) by \(\prod_k D_H(k)^{-3/2}\) on the periodic mesh in \(I_+\), and by \(\prod_{\phi\in\Phi,k\in{\rm grid}_\phi}D_H(k)^{-1/2}\) in \(I_-\). In particular no replacement is necessary at any size for the Wilson cost itself.

With \(h_\Delta=\int\log\Delta(k)\,d^4k/(2\pi)^4\), both cases imply the uniform estimate
\[
 \log I_\sigma= V\left[-3\log v_G+\tfrac92\log(2\pi/z)
                         -3h_\Delta-\tfrac32 h_H\right]
             +{\bf1}_{\sigma=+}\big[\tfrac32\log z+\log\log z\big]+O(1).
                                                                         \tag{3}
\]
All constants may depend on the fixed aspect lower bound and row and ellipticity data. In particular no power of the terminal side is hidden in the \(O(1)\).

## 2. Determinants and twisted frequencies

For \(k\ne0\), the matrix in \(D_H\) is bounded above and below by positive multiples of \(\Delta I\), by the identity for the ordinary curl plus gradient. Its longitudinal eigenvalue is \(\Delta\); the transverse determinant is \(D_H\Delta^3\). The exponential bounds and \(H(0)=I\) imply
\[
        |\partial^a\log D_H(k)|\le C_a |k|^{1-|a|}
                           \quad(0<|k|\le1).
\]
Indeed divide the matrix by \(\Delta\) and use the identity plus \(d^*(H-I)d/\Delta\). On dyadic annuli of radius \(b\) the Fourier coefficient at \(x\) is bounded by \(Cb^5(1+b|x|)^{-6}\) by six integrations by parts with a smooth partition. Thus the Fourier coefficients are \(O((1+|x|)^{-5})\). Summing over the dual periods gives, uniformly even in the phases,
\[
             \sum_{{\rm grid}_\phi}\log D_H=Vh_H+O(1/p).                \tag{4}
\]

For \(\phi\in[-\pi,\pi]^4\) one also has
\[
 \log\det{}'\Delta_0=Vh_\Delta+2\log p+O(1),\qquad
 \log\det\Delta_\phi=Vh_\Delta+2\log|\phi|+O(1)\quad(\phi\ne0).          \tag{5}
\]
To see this, smoothly replace \(\log\Delta\) by \(-2\log p\) inside radius \(1/(2p)\), changing nothing outside radius \(1/p\). The integral changes by \(O(p^{-4})\), by rescaling that ball. The \(L^1\) norm of each sixth derivative is \(O(p^2)\), since on the interpolation annulus the function relative to the replacement constant is bounded with the rescaled derivatives. The sum over the dual periods of the nonzero Fourier coefficients times \(V\) is \(O(V p^2 p^{-6})=O(1)\). At most the \(n=0\) value needs repair. Omitting it at zero costs \(+2\log p\). At a nonzero phase giving a point inside the ball, the repair is \(2\log|\phi|+O(1)\) by bounded aspect. Outside, \(|\phi|\) is bounded below. This proves (5). In (2), \(V^{3/2}p^{-6}\asymp1\), which proves (3) once (2) is established.

## 3. The flat orbits and their tube geometry

Use the product round metric on \(G^{4V}\). The flat set \(F_f=1\) is described in the coordinate-order tree gauge of the fundamental box. Off seams all links are the identity and on the positive \(i\)-seam they are a common \(A_i\). Indeed the interior plaquettes are flat, and moving one seam link in any transverse direction without wrapping that direction encounters only flat, untwisted faces. The equations at double crossings give commuting \(A_i\), except \(A_1A_4=-A_4A_1\) for the single twist.

The same path comparisons on the good domain cost at most \(C p^2t\) for the off-seam and seam link estimates and the signed commutator tests. For instance compare a positive coordinate path with the path to an endpoint by adjacent swaps. For one seam compare with a based winding followed by a positive nonwrapping path. In this rearrangement no transverse coordinate reaches its own seam. Compare two based windings in either order by the spanning rectangle, including its one signed crossing when appropriate. Costs add because the norm is bi-invariant and all signs are central. Put \(b=C p^2t\).

For ordinary commuting tuples write \(A_i=\cos\theta_i+\mathbf n\sin\theta_i\) with one unit imaginary direction \(\mathbf n\). This parametrizes the regular locus when \(h=\max_i|\sin\theta_i|>0\). There are 16 central tuples. Every approximately commuting tuple with error \(b\) is \(O(\sqrt b)\) from an exact one. If the largest imaginary part has norm at most \(\sqrt b\), choose the nearest signs. Otherwise use its direction: the cross product bound forces all perpendicular components to be \(O(\sqrt b)\), then normalize in the common plane.

Two exactly anticommuting quaternions have zero real parts and perpendicular unit imaginary directions. In the approximate case conjugating one by the other takes it within \(b\) of its negative, so each real part is \(O(b)\). The anticommutator now controls the dot product. Orthogonalizing changes the pair by \(O(b)\), and commuting with both forces the remaining quaternions to be \(O(b)\) from central signs. There are four twisted orbits, one per choice of the remaining two signs, with the ordered orthonormal pair unique up to simultaneous conjugation. It follows that every good field has ambient distance at most \(C p^2\sqrt b=B^{-1/4+o(1)}\) from the relevant flat set.

For the ordinary regular locus, a local parametrization uses a gauge transformation and the four angles, modulo its one-dimensional stabilizer. Equivalently one can use a smooth axis chart, the based tree frames and four angles. At a center or at a twisted tuple use just the gauge orbit, of stabilizer dimension three or zero respectively. These are embedded smooth pieces: the tree charts recover the based tuple, and on a regular axis chart a nonzero imaginary part fixes a signed axis. The simultaneous reversal of axis and angles is accounted for in orbit integration below.

We give a quantitative tube estimate to control the dimension-dependent errors. Use \(h=1\) on each individual central or twisted orbit. For two nearby points \(A,A'\) of the same piece with distance \(d_0\le c h/p\) (with \(h\) taken at \(A\)),
\[
        \|\operatorname{proj}_{N_A}\log_A A'\|
                     \le C p^4 h^{-2}d_0^2 .                            \tag{6}
\]
Here \(N_A\) is orthogonal to the piece. Apply a common gauge to put \(A\) in tree gauge. The additional transformation putting \(A'\) in tree gauge has every vertex within \(C p d_0\) of identity, by the path product estimate. The based tuples are within \(C p d_0\) by comparing the winding paths in the common gauge. The largest imaginary part fixes a regular axis with change \(O(p d_0/h)\), allowing a simultaneous rotation of this size and changes of the four angles of this size on local lifts. For a twisted orbit use the two orthogonal axes instead, giving a rotation of size \(O(p d_0)\); for a central orbit there is no change in tuple. Hence \(A'\) is obtained from \(A\) by varying vertex transformations and, when present, angles by \(O(p d_0/h)\) in maximum norm. In seam representatives each link reads only its two transformations and at most one angle. Taylor expansion of its logarithm has remainder \(O((p d_0/h)^2)\). The first derivative is tangent, and the square root of the number of links is \(O(p^2)\). This proves (6).

Consequently the second fundamental form has operator bound \(C p^4 h^{-2}\), by taking the limit along tangent paths and polarizing. The normal exponential on vectors of norm at most \(R\) in a region \(p^8 h^{-2}R=o(1)\) is injective within the piece (and the distinct twisted or central orbits separately are disjoint at these radii). Indeed if \(U=\operatorname{Exp}_A n\) and another point \(A'\) of the piece is at least as close, then \(d_0\le2|n|\). Expanding \(d(U,\cdot)^2/2\) on the short geodesic to \(A'\) gives difference at least \(d_0^2/4-|\langle n,\log_A A'\rangle|\). The Hessian bound here holds coordinatewise on small round balls. Use (6) to obtain strict positivity for \(A'\ne A\). Different sign tuples in the discrete orbit cases are separated by \(c/p\) by the winding-path test.

The Jacobian relative to induced volume on the piece times Euclidean normal volume is \(\exp(O(p^8 h^{-2}R))=1+o(1)\). In parallel frames the differential differs from the identity by operator norm \(O(p^4h^{-2}R+R^2)\): horizontal normal variations have initial velocity given by the shape operator times the normal, while vertical variations start with the prescribed normal velocity. The Jacobi equation along the unit-interval geodesic has curvature term bounded by \(R^2\) in operator norm on the product round metric. Integrating it twice proves the differential estimate. There are \(12V=O(p^4)\) singular values. This accounts for the full volume error rather than just one direction.

Take
\[
                      \tau=e^{-\sqrt{\log B}},\qquad R=B^{-1/6}.
\]
Every fixed power of \(p\) times \(\tau\) tends to zero, while \(\log(1/\tau)=o(\log B)\). By the good-field distance estimate, the twisted good set lies in the \(R\)-tubes of the four twisted orbits. For the ordinary good set take a nearest flat point. If regular with \(h\ge\tau\), the displacement is normal and of norm at most \(R\). Otherwise the field is within \(C p^2\tau\) of one of the isolated central **orbits**, using seam representatives. Their normal tubes include all these points. We may overlap the two types for an upper bound; only the central tubes are needed for the leading ordinary lower bound. The tube estimates apply in all of these regions.

## 4. Orbit volumes and the transverse Gaussian

For a flat point \(A\), adjoint transport is flat, including at a twisted crossing. Write \(d_{0,A},d_{1,A}\) for the covariant gradient and curl. With left logarithms of link variations at their initial vertices, the gauge derivative is the gradient up to sign and the derivative of the signed face is the curl, by the product rule. Trivialize on the universal cover. The boundary matrices in color are the commuting \(\operatorname{Ad} A_i\), so complex Fourier decomposition uses their three joint characters. For an ordinary regular tuple these are \(0,2\theta,-2\theta\) modulo \(2\pi\). For a central tuple all three are zero, and in the twisted case they are \(\Phi\). Complexification of the real operators counts precisely their real determinant, including both members of a conjugate pair.

Put \(\mathcal D_A=\det{}'(d_{0,A}^*d_{0,A})\), the product of scalar Laplacian determinants over those characters with all zeros removed. The orbit volume factor is
\[
                      v_G^V\,\sqrt{\mathcal D_A}/v_{\rm stab}.           \tag{7}
\]
Indeed the derivative on the group directions perpendicular to the stabilizer has this Jacobian and the action is isometric. Here \(v_{\rm stab}\) is the volume in the product group metric. For the central tuple it is \(v_G V^{3/2}\) (a diagonal SU(2) after parallel transport), for regular tuples \(2\pi\sqrt V\), and for the twist it is 2. Integrate (7) for the regular locus with the extra factor \(V\,d^4\theta/2\). To see this, distribute each torus holonomy uniformly as constant commuting links \(\exp(\mathbf n\theta_i/P_i)\). The angle directions are orthogonal to the gradients and to one another with lengths \(\sqrt V/P_i\), whose product is \(V\). The Weyl identification has order two off the central tuples. These formulas include the three-dimensional root rotations, with no free gauge Jacobian still to insert.

The flat transported metric \(H_A=c_d I+J_A^*J_A\) is diagonalized in the same characters even for winding row paths: after trivialization every adjoint simply transports to the endpoint on the cover. Put \(K_A=d_{1,A}^* H_A d_{1,A}\) and call the nonzero part of that operator the transverse part. Each nonzero color-frequency contributes rank three, and
\[
  \sqrt{\mathcal D_A}\,\det{}'(K_A)^{-1/2}
             =\mathcal D_A^{-1}\prod_{\rm color,grid}D_H(k)^{-1/2}.     \tag{8}
\]
This follows from the longitudinal eigenvalue in Section 2. The remaining normal space at a central orbit also contains the 12 harmonic one-form directions. At a regular point the four harmonic directions are exactly the four angle tangents, and at a twist there are none. Thus the transverse dimensions are \(9V-9,9V-3,9V\) in the central, regular and twisted cases respectively.

On the regular and twisted tubes, a normal \(n\) has \(\|d_{1,A}n\|\ge c h\|n\|/p\), by the frequency gap on the complement of zero. For regular charged colors use \(\operatorname{dist}(2\theta_i,2\pi\mathbb Z)\ge2|\sin\theta_i|\). On the good portion of the tube,
\[
          S_\sigma(\operatorname{Exp}_A n)
                  =(1+O(pR/h))\,\tfrac12\langle n,K_A n\rangle .        \tag{9}
\]
Indeed the face logarithms differ from their derivatives by at most \(C\|n\|_\infty\|n\|_2\) in Euclidean norm, by bounded valence. The direct chord and imaginary part have the usual Taylor errors. The operator difference of transported rows is \(O(\|n\|_\infty)\): expand each path by a telescoping sum and use the first length moment in the uniform row and column bounds. These estimates give (9) using ellipticity. The relative error times the full dimension tends to zero. Thus the Gaussian upper bound on the tube has relative factor \(1+o(1)\), even when integrated over the entire normal fiber for the upper estimate.

For twisted orbits this is an asymptotic equality. In the comparison Gaussian with either small relative change of precision, \(\mathbb E\|n\|^2\le C Vp^2/z\) and each linear curvature component has variance at most \(C/z\). The latter follows by the direct positive term, equivalently by restriction of the inverse metric to exact forms. With probability \(1-o(1)\), simultaneously \(\|n\|\le B^{-1/3}\) and every linear curvature norm is at most \(t/3\), by Markov's inequality and the Gaussian tail bound. Hence all faces are good, since the nonlinear error is \(O(B^{-2/3})\). Including Haar \(v_G^{-4V}\), (7), (8), the Gaussian \((2\pi/z)^{9V/2}\) and the four orbits gives exactly the second formula of (2).

For ordinary regular tubes \(h\ge\tau\), (5) gives \(\mathcal D_A^{-1}\le C e^{-3Vh_\Delta}p^{-2} h^{-4}\). Combining (7) and (8), their total contribution is at most
\[
      C\mathcal B e^{-3Vh_\Delta} z^{3/2}
                    \int_{h\ge\tau} h^{-4}\,d^4\theta
            \le C'\mathcal B e^{-3Vh_\Delta} z^{3/2}(1+\log(1/\tau)).
\]
Here \(\sqrt V p^{-2}\) is bounded and the only singularities of the angular integral are at the 16 isolated tuples. This upper estimate is \(o(1)\) relative to the ordinary leading term in (2). The exterior of the good set contributes at most \(e^{-c_1 W^2}\), negligible compared to either claimed main term by (4), (5) and the period assumption.

## 5. Central tubes and the marginal integral

Use a central seam representative, so all adjoints are trivial. Write the normal variable as
\[
                    n_{x,i}=b_i/\sqrt V + y_{x,i},\qquad
                    b\in(\mathbb R^3)^4 ,
\]
with \(y\) in the transverse space and with Euclidean measure \(db\,dy\). On a central tube of radius \(R_c=Cp^2\tau\), the following uniform form comparison holds on its good portion:
\[
 S_+(\operatorname{Exp}_A n)=(1+O(pR_c))\left[
        \tfrac12\langle y,K_A y\rangle+
               \frac{2}{V}\sum_{i<j}|b_i\times b_j|^2\right].           \tag{10}
\]
Here a Taylor bound merely by a cubic power of \(b\) would be inadequate along the commuting valley. For constant links \(e^{a_i}\), the logarithm of their group commutator is \([a_i,a_j]+O((|a_i|+|a_j|)|[a_i,a_j]|)\). To prove it, conjugate \(e^{a_j}\) to \(e^{a_j+D}\) with \(D=(e^{\operatorname{ad}a_i}-I)a_j=[a_i,a_j]+O(|a_i||[a_i,a_j]|)\). The map \(D\mapsto\log(e^{a_j+D}e^{-a_j})\) vanishes at zero and its derivative is \(I+O(|a_j|+|D|)\). This supplies the relative estimate. Adding \(y\) to the constant logarithms changes the log curvature by \(d_{1,A}y+O(R_c\|y\|_2)\) in Euclidean norm, by the same bounded-valence Taylor argument. We have \(\|y\|\le Cp\|d_{1,A}y\|\). The two leading parts of the curvature are orthogonal in \(H_A\), since the commutator is constant, \(H(0)=I\) and the curl has mean zero. Finally apply the transported-row and direct-term error estimates of Section 4. This gives (10). Again \(VpR_c=o(1)\).

For \(T\to\infty\), the needed Euclidean integral is
\[
 \mathcal J(T)=\int_{|x|\le T}
     \exp\!\left[-2\sum_{i<j}|x_i\times x_j|^2\right]d^{12}x
                         \sim \frac{\pi^6}{2}\log T .                   \tag{11}
\]
For the proof use first \(\max |x_i|\le T\), which sandwiches the Euclidean cutoff between radii differing by a factor two. Partition by the largest vector, say \(x_1=r e\), and put \(x_j=r u_j e+s_j/r\) for \(j=2,3,4\), \(s_j\in e^\perp\). The measure including the four choices becomes \(16\pi\,dr/r\,du\,d^6s\) after the direction integral. The sum of squares becomes
\[
 \sum |s_j|^2+\sum_{2\le j<k}|u_j s_k-u_k s_j|^2+
                              r^{-4}\sum_{2\le j<k}|s_j\times s_k|^2.
\]
The domain is \(u_j^2+r^{-4}|s_j|^2\le1\). For \(r\ge1\) use dominated convergence in \(u,s\) and logarithmic averaging in \(r\), with \(r<1\) contributing a finite constant by bounded volume. The Gaussian over the two transverse components has integral \((\pi/2)^3(1+|u|^2)^{-2}\), by the determinant of \((1+|u|^2)I-u u^t\). The remaining integral of \((1+|u|^2)^{-2}\) over \([-1,1]^3\) is \(\pi^2/4\): the chart \((1,u)/\sqrt{1+|u|^2}\) covers one of eight equal largest-coordinate patches of the round three-sphere. This proves (11).

For an upper bound in (10) integrate the transverse Gaussian over its whole space and the \(b\)-variables to radius \(R_c\). For the lower bound take radius \(R_c/2\) for \(b\) and \(\|y\|\le B^{-1/3}\), with each linear curl of \(y\) of norm at most \(t/4\). These transverse restrictions cost relative \(o(1)\) as in Section 4. Require also \(\max_{i<j}|[b_i,b_j]|/V\le t/4\). The pointwise version of the commutator expansion gives the good face condition: the additional \(y\) remainder per face is \(O(R_c B^{-1/3})\) by the coarse norm bound alone, so use the sharper Gaussian restriction
\[
                   \|y\|\le p^4 W^{1/4}/\sqrt B.
\]
It has probability \(1-o(1)\) by \(\mathbb E\|y\|^2\le C Vp^2/z\), and then the additional error is \(o(t)\). The commutator restriction discards at most an exponentially small fraction. Indeed on its failure the quartic exponent is at least \(c z Vt^2\), and comparison to half the exponent costs only a bounded factor by (11). Scaling \(b=(V/z)^{1/4} x\), either cutoff gives \(\log T=\tfrac14\log z+o(\log z)\). The small relative changes of precision in (10) have no effect on the leading asymptotic, by rescaling and \(VpR_c=o(1)\). The resulting harmonic integral is
\[
                        (1+o(1))\, V^3 z^{-3}\,\frac{\pi^6}{8}\log z .
\]
Combining the 16 orbits with (7) and (8) now leaves, besides the common Haar and determinant factors,
\[
        \frac{16}{v_G V^{3/2}}(2\pi/z)^{-9/2}
                    V^3 z^{-3}\,\frac{\pi^6}{8}\log z
          =\frac{\pi^4}{(2\pi)^{9/2}}V^{3/2} z^{3/2}\log z .
\]
This proves the first formula of (2) and completes the theorem.

## 6. Consequences for a common descent

Suppose four homogeneous bare integrals \(Z_{N,\sigma}(L^3 T)\), \(T=L,L/2\), with the indicated twists, have been represented with this terminal data, \(L=p M_N\) and \(P_4=T/M_N\). Assume a common removed scalar \(e^{v V}\) up to a multiplicative \(e^{o(1)}\), common flat rows and common \(z\). A difference \(o(1/V)\) in the log coupling is also harmless. This section spells out the implication; representation on the four shapes is a separate input.

Write \(F_H(z)=-3\log v_G+\tfrac92\log(2\pi/z)-3h_\Delta-\tfrac32 h_H\). Take a fixed \(p_0=8\), the analogous shape \(p_0^3\times(p_0 T/L)\), the same choice of twists there, and Wilson energy \(S^\sigma_{\rm W}\). For \(B\asymp\beta_*\) put
\[
        \mathcal E_N=M_N^{-4}\big[v+F_H(z)
                                    -(p_0/p)^4 F_I(\beta_*)\big].
\]
Here \(F_I\) uses the identity form metric, and the scalar convention is \(Z=e^{vV}I_\sigma\). Applying (3) twice gives, uniformly in \(N,\beta_*\) in the admitted range,
\[
 e^{-C}\int_{\max r(\sigma_f U_f)<\varepsilon}
                 e^{-\beta_* S^\sigma_{\rm W}}dU
 \ \le\ e^{-\mathcal E_N L^3 T} Z_{N,\sigma}(L^3 T)\
 \le\ e^C\int e^{-\beta_* S^\sigma_{\rm W}}dU .                         \tag{12}
\]
Indeed either fixed-grid integral obeys the theorem with \(H=I\), since any fixed \(\varepsilon>0\) includes the whole good domain for \(\beta_*\) large. The \(\log z,\log\log z\) terms cancel up to \(O(1)\) separately for each choice of twist. Thus the desired coarse sandwich can have \(\kappa_+=\kappa_-=1\). Only the volume ratio enters the scalar. A common exponential normalization from a different Wilson convention is absorbed there as well.

There are also sharp predictions of (2) when \(p\to\infty\). Put
\[
 A_*=\pi^4/(2\pi)^{9/2},\qquad
 E_{N,L}=2\log Z_{N,+}(L^3 L/2)-\log Z_{N,+}(L^4),\quad
 r_{N,L}=Z_{N,-}(L^4)/Z_{N,+}(L^4).
\]
Then
\[
 \begin{split}
 E_{N,L}&=\tfrac32\log z+\log\log z+\log(2^9 A_*)+
               6\sum_{\mathbf n\ne0}\log\coth(\pi|\mathbf n|/2)+o(1),\\
 z^{3/2}\log z\,r_{N,L}
    &\longrightarrow\frac{2}{64 A_*}
       \exp\left[6\sum_{\mathbf n\ne0}\log\tanh(\pi|\mathbf n|)
                +2\sum_{\mathbf n\in\mathbb Z^3+e_1/2}
                                      \log\tanh(\pi|\mathbf n|)\right] . \tag{13}
 \end{split}
\]
The unshifted sums run over \(\mathbb Z^3\) with zero omitted. For verification, at spatial frequency \(\mathbf n\) let \(e=2\operatorname{asinh}\sqrt{\sum_i\sin^2(\pi n_i/p)}\). The temporal product with period \(m\) and phase \(0,\pi\) is \(4\sinh^2(me/2),4\cosh^2(me/2)\) respectively by the roots of unity, with zero-omitted value \(m^2\) for the periodic zero spatial mode. Hence the half-extent combination of log determinants costs \(2\log p-4\log2\) at zero and \(2\log\tanh(pe/4)\) at each other spatial mode. This gives the coefficient \(2^9 A_*\) after including volumes. For a single antiperiodic axis, the difference \(\log\det'\Delta_0-\log\det\Delta_\phi\) is \(2\log p-\log4+2\sum_{\mathbf n\ne0}\log\tanh(pe/2)\). Either axis gives the same value on the cube. The difference for both axes equals this expression plus \(2\sum\log\tanh(pe/2)\) with a half-shift in the spatial first coordinate. Combining the three differences gives the second formula. On centered residues \(pe\ge c|\mathbf n|\), so exponential domination permits the limits. These constants are checks against the fixed-lattice Maxwell and flux calculations. The new point needed for (12) and (13) is uniformity over the growing terminal grid and transported metrics. Neither gives a large-volume disorder seed at this very small physical scale.

The companion script encloses the Maxwell sum in \([5.829789596621,5.829789596622]\) and the ratio limit in \([0.734079444239,0.734079444240]\), by rational bounds on each summand and its three-dimensional tail. The Maxwell sum here includes the factor six in (13). It also verifies the phase product at \(p=4\) using exact quadratic-field arithmetic and checks the zero-mode powers. The script is separate from the analytic estimates above.
