# The one-loop flux coefficient of the centered Wilson hierarchy

30 December 2026, w-9c5a. Proof for review. We compute the universal logarithm in a background-field definition of the one-loop coupling and identify the finite terms that have to telescope. All intermediate maps are the normalized, independent-connector, centered 81-shift maps on the homogeneous four-dimensional SU(2) Wilson lattice. There is no truncation to selected paths. This note proves an identity at each finite depth. Uniform control of the remaining finite terms is a separate issue.

## 1. Result and order of limits

Use imaginary quaternion generators $\mathbf i,\mathbf j,\mathbf k$ of length one. Take an Abelian constant flux in the 12-plane, with positive oriented square $\exp(\mathbf i f)$ and all other squares flat. Flux is in **quaternion radians**. At a periodic side pair $L_1,L_2$, require $f L_1 L_2\in2\pi\mathbb Z$. One gauge has $U_2(x)=\exp(\mathbf i f x_1)$ and $U_1(x)=\exp(-\mathbf i f L_1 x_2)$ on the seam $x_1=L_1-1$, with remaining links unit. Each straight dyadic double gives the same prescription on the doubled grid, at flux $4f$.

Write $B=\beta$, $K\ge1$, $m=2^K$, $V(F)$ for the field with terminal flux $F$. In the corresponding history, grid $j$ has flux $f_j=4^{j-K}F$. For the $j$ to $j+1$ transition take $\kappa_j/B\to\lambda_j\in(0,\infty)$ as $B\to\infty$. Let $I_K(V)$ be the density at the terminal field including the unnormalized Wilson weight. Define the one-loop flux term by
\[
 \begin{split}
     A_K(F)&=\lim_{\rm periods\to\infty}\lim_{B\to\infty}
         \left[-\frac{1}{N}\log\frac{I_K(V(F))}{I_K(V(0))}
                      -B m^4(1-\cos(F/m^2))\right],\\
     b_K^{(1)}&=A_K''(0).
 \end{split}
 \tag{1}
\]
$N$ is the number of terminal sites. Use compatible periods tending to infinity at rational $F/(2\pi)$ near zero. The determinant representation below gives a smooth local extension for the required derivatives. In particular one can take symmetric second difference quotients along those rational fluxes. The second derivative of the displayed tree term is $B$. This defines a background stiffness without the tree-level transient of a single observed noisy square. We take $A_0=0$.

**Identity.** For each finite depth, including arbitrary positive fixed limiting ratios at its steps,
\[
   b_{j+1}^{(1)}-b_j^{(1)}
       =-\frac{11}{3\pi^2}\log 2+\Gamma_j-\Gamma_{j+1},
     \qquad
   b_K^{(1)}
       =-\frac{11}{3\pi^2}\log m+\Gamma_0-\Gamma_K .
 \tag{2}
\]
Here $\Gamma_j$ is a finite number given by a subtracted integral of the first three flux Taylor coefficients (orders zero through two) of the **classical** Hessian at grid $j$. It is defined in (18). In $b_j^{(1)}$ use the prefix of the same sequence of ratios. The log is obtained from an ordinary finite-dimensional gauge determinant identity and an infrared calculation, with a common infrared prescription on the two sides. The group factors, sign and conversion to $B=4/g_0^2$ are fixed by the above conventions. In particular a bounded $\Gamma_K$ is needed to assert the large-depth asymptotic with bounded remainder. We do not infer a two-loop result from (2).

## 2. An exact stationary history and the normalizer

Let $M$ be the quaternion mean on a transition and $D=|M|-\langle Y,M\rangle$ for its output $Y$. The action before the Bessel amplitude is $B\mathcal E$, where
\[
         \mathcal E=S(U^0)+\sum_{j<K}(\kappa_j/B)\sum_e D_e,\qquad
                 S(U)=\tfrac12\sum_p |1-U_p|^2 .
\]
On a constant-flux input of flux $f$, every mean is $\rho_\mu(f)$ times the straight double, where
\[
 \begin{split}
        \rho_1=\rho_2&=\tfrac12+\tfrac12\cos(2f)
                                 \left(\tfrac12+\tfrac12\cos^2(f/2)\right),\\
        \rho_3=\rho_4&=1-\tfrac14\sin^2(f/2).
 \end{split}
 \tag{3}
\]
For a fixed shift, translate the two connectors to the same start. If both first-plane shift components are nonzero the order of the two steps is equally likely either way. The phase difference between these orders is $\pm f$. The average of one connector and the inverse of the independent other thus gives the factor $\cos^2(f/2)$ relative to parallel translated paths. Without both steps the factor is one. The remaining parallelogram contributes the phase of signed area twice the transverse shift in the plane, zero for directions 3 and 4. Averaging the shifts proves (3). All these calculations are local and also hold across flux seams.

For small $F$ the lengths are positive. The constant-flux history therefore has every $D=0$, and the bare field is stationary by cancellation of equal opposite plaquette derivatives around a link. It is stationary even if the terminal links are varied. At fixed $K$ and sufficiently small $|F|$ it is the unique absolute constrained minimum modulo the integrated gauge transformations. To apply Sections 2–3 of [the connected expansion](localized.md), use this history itself as reference. It is sampled from the constant curvature Abelian connection on the torus, has the exact straight products and all the bounds (4) of [the action estimate](residual.md) in local radial frames, and belongs to the prescribed gauge at $r=0$. The classical stationarity argument there gives global minimality and uniqueness at zero for all sufficiently large periods. Alternatively at each fixed period local nondegeneracy and compactness give such a neighborhood, but the uniform-in-period small neighborhood follows here from that comparison. The action at the minimum per terminal site is exactly $m^4(1-\cos(F/m^2))$.

Use tangent vectors multiplying links on the left. At each integration step take out the gauge freedoms at nonretained sites by fixing a coordinate-order tree in each even-rooted $2^4$ block, leaving 49 links. At the common stationary point the quadratic change due to the transition is
\[
              \tfrac12 \|Y-C_j(f) X\|_{R_j(f)}^2,\qquad
              R_j(f)=\lambda_j\,{\rm diag}_\mu(\rho_\mu(f))\otimes I_3 ,
 \tag{4}
\]
where $X,Y$ now denote input and output tangent arrays, $C_j$ is the full angular derivative of the normalized map and the indicated matrix is repeated at output sites. Indeed $D=|M|\,|Y_{\rm group}-\widehat M|^2/2$ and the deviation vanishes at the saddle. Use the limiting $\lambda_j$ in the Hessian, since the minimum value is independent of those ratios.

Let $H_0(f)$ be the bare Hessian of $S$. Recursively define $H_{j+1}(4f)$ and $P_j(f)$ by adding the form (4) to $\tfrac12 X^*H_j(f)X$ and eliminating $X$ in the tree slice, with $P_j$ the matrix of the input quadratic on that slice. In formulas with $\iota$ the free-link inclusion, $C=C_j(f)$ and $R=R_j(f)$,
\[
 \begin{split}
     P_j &=\iota^*(H_j+C^*R C)\iota,\\
     H_{j+1}(4f)&=R-R C\iota P_j^{-1}\iota^* C^*R .
 \end{split}
 \tag{5}
\]
At $f=0$ each $P_j$ is uniformly positive for bounded positive ratios, by the flat Gaussian shell argument in [the Gaussian calculation](gaussian.md). For finite depth mere positivity with a depth-dependent bound suffices here. The null directions from site changes with identity at the retained sites leave both terms unchanged. In fact with $d_f$ the covariant difference $\operatorname{Ad}_{U_\mu(x)}b(x+\hat\mu)-b(x)$, and $\mathcal R$ restriction to the even sites,
\[
            H_j(f)d_f=0,\qquad C_j(f)d_f=d_{4f}\mathcal R .
 \tag{6}
\]
For $H_0$ use gauge invariance at a stationary field, and for $C_j$ use covariance of the path average. They propagate by completing the square or by varying a coarse gauge and lifting it to the fine grid. This also proves independence of the output form from the internal tree choice.

The contribution of integration at this step to the one-loop term per output site, before subtracting its zero-flux value, is, up to a field-independent constant,
\[
                 E_j(f)=\tfrac12\tau_{\rm out}\log P_j(f)
                           -\tfrac12\tau_{\rm out}\log R_j(f).
 \tag{7}
\]
Here and below $\tau$ traces over all internal indices per indicated site, counting $P_j$ in blocks. To verify the second term, the amplitude of one normalized transition after extracting $e^{-\kappa_j D}$ is $g(\kappa_j\rho)$ with $g(t)=e^t/(2I_1(t)/t)$. Since $g(t)\sim\sqrt{\pi/2}\,t^{3/2}$, the negative log amplitude difference tends to $-\tfrac32\log\rho$. This is exactly the difference of $-\tfrac12\log\det R$ on the three colors of that link. Haar fixing of the integrated trees has unit group-volume factor and the tangent free-link density at the saddle is constant in left coordinates. Successive Schur complements give the product of the determinants in (7). A triangular change between a residual tree prescription and fixed background tree links has the same determinant, because both are slices of the integrated site gauge with unit tree minor. Equivalently one can choose the background tree links as fixed targets from the outset by Haar invariance.

Ordinary Laplace integration at fixed periods proves this formula. Outside a small neighborhood of the unique minimum the energy gap beats all polynomial amplitude factors as $B\to\infty$. Near it the ratios of amplitudes to their values at the saddle converge uniformly to the corresponding length ratios to the power $3/2$. The Haar chart and the Hessian are nonsingular there. The infinite-period trace limit will be justified next. With $f_j=4^{j-K}F$,
\[
       A_K(F)=\sum_{j=0}^{K-1}16^{K-1-j}\big(E_j(f_j)-E_j(0)\big),
       \qquad b_K^{(1)}=\frac1{16}\sum_{j<K}E_j''(0).
 \tag{8}
\]
For example omitting the second term of (7) would omit $27/64$ per step in the stiffness, since $\sum_\mu\log\rho_\mu(f)=-(9/4)f^2+O(f^4)$ by (3). This error is larger than the magnitude of the target log step.

## 3. Magnetic calculus and an infrared prescription

Complexify the tangent space and diagonalize the adjoint circle of $\exp(\mathbf i f)$. The charges are $q=0,2,-2$, one of each. Summing the three complex traces equals the original real trace. In the symmetric gauge the magnetic translations on the charge $q$ sector are
\[
    T_a X(x)= e^{i q f(x_1 a_2-x_2 a_1)/2} X(x+a),
        \qquad T_aT_b=e^{i q f(a_1 b_2-a_2 b_1)/2}T_{a+b}.
 \tag{9}
\]
Components are based at the link start. Write a covariant matrix kernel as $\sum_a A_a(f)T_a$, with symbol $\sum_a A_a(f)e^{i p\cdot a}$. Products use the rule (9), denoted by $\star$. Adjoint on symbols is the usual Hermitian adjoint at real momenta. The trace per site is the traced zero Fourier coefficient, or the integral of the symbol with probability measure $dp/(2\pi)^4$. On an antiperiodic cylinder of even circumference $L$ in direction 4 use the same integration in directions 1–3 and average over $p_4=2\pi(l+1/2)/L$ in direction 4. This prescription is for the auxiliary **quadratic operators** only. The probability law in (1) remains periodic.

The bare Hessian and the derivative of the path map have this covariance, with the latter viewed in $2^4$ blocks. Indeed take all fine components in each block back to its even root by fixed paths. A path between two such blocks is the translation (9) at coarse flux $4f$ times a phase from a loop of fixed area, independent of the origin. The same is true for the elementary rotations of left tangent vectors and all finite path derivatives. Real factors from (3) are smooth. Tree restrictions respect the block structure. The Schur operation (5) inductively gives a covariant matrix on the next grid at flux $4f$. In passing to blocks an exponentially decaying kernel is regrouped over 16 residues. The transport phase after removing (9) depends on the displacement and fixed residues, with at most polynomial growth of its derivatives in the displacement. Thus its fixed-order flux derivatives still decay exponentially.

Here are details of the regularity used throughout the calculation. At zero flux all real symbols of $P_j$ are uniformly positive at each fixed depth. An analytic periodic symbol with exponentially decreasing coefficients and this spectral gap has a zero-flux inverse with exponentially decreasing coefficients, by taking a smaller complex momentum strip. The same holds for the resolvents on any fixed contour around the positive spectrum staying off it. For small **real** flux, use this inverse as first approximation in the algebra (9) with norm $\sum_a e^{\eta |a|}\|A_a\|$. It is a submultiplicative norm since all phases have modulus one. The products of the zero-flux inverse with the varying operator differ from the identity by $O(|f|)$ in a smaller such norm, using $|e^{iu}-1|\le |u|$ and the polynomial displacement factors. The Neumann series therefore gives a two-sided inverse with bounded exponential norm. For derivatives one can differentiate the identity $A\star A^{-1}=1$ with a loss to a smaller exponential weight for each of the finitely many derivatives. Explicitly expand the phase of (9) by Taylor's formula with its next power bounded by a constant times $(|f||a||b|)^{r+1}$. Solve successively for the inverse coefficients with the zero-flux inverse and multiply the approximate identity by the actual bounded inverse to bound the remainder. The argument at a nearby real flux is the same with its existing inverse. This handles any fixed finite order. Positivity persists by the same resolvent argument for real spectral parameters up to half the lower gap, including the negative axis by the uniform operator bound and compactness of the remaining interval. The log follows by contour integration. The assertions also apply with a coarser period or an antiperiodic fourth direction by periodizing the kernels. No norm convergence of the magnetic phases as operators on unbounded base positions is being assumed.

In particular for compatible rational fluxes these kernels and inverses periodize to the finite systems in (5), with the prescribed magnetic boundary identifications. One may use the seam prescription at the start of Section 1 on the cover. Multiplication and inversion commute with this periodization by the translation rule, and the coarse prescription agrees by the straight doubles. Terms contributing to a diagonal beyond the zero displacement have lengths at least the shortest period. They vanish per site in the limit, by the exponential bounds. On the cylinder leave the fourth direction periodized, with the antiperiodic sign for every winding in that direction. This justifies (7)–(8) and shows that the antiperiodic $E_j(f,L)$ has second derivative tending to $E_j''(0)$ at zero as $L\to\infty$. The gap for these tree operators is uniform in $L$. For the next gauge-fixed operators the only gap required before differentiation is at **fixed** $L$.

## 4. An exact gauge determinant identity

On grid $j$ let
\[
 \begin{split}
        \mathcal L_j(f)&=H_j(f)+d_f d_f^*,\qquad
                     \Delta(f)=d_f^*d_f ,\\
        D_j(f,L)&=\tfrac12\tau_{L}\log\mathcal L_j(f)
                              -\tau_L\log\Delta(f).
 \end{split}
 \tag{10}
\]
$D_j$ denotes a determinant density here, distinct from the single-link defect $D$ in Section 2. At $f=0$ both operators are positive with a gap for fixed antiperiod $L$, since the fourth momentum never vanishes and the flat transverse precision is elliptic. On small enough flux neighborhoods depending on $j,L$ this persists. For example on the cylinder use the exponential inverse argument just given in the first three directions with the finite set of fourth momenta held fixed. For the two-grid comparison take $L$ divisible by two, and if needed by four, so the output antiperiod is $L/2$.

We have the exact identity
\[
             D_j(f,L)=\frac1{16}
                     \big(E_j(f,L)+D_{j+1}(4f,L/2)\big).
 \tag{11}
\]
To verify it work first at finite compatible transverse periods with the antiperiodic sign in direction 4. Let $\mathcal M$ be the joint matrix of the input form and (4), on the pair $(X,Y)$. Its gauge columns are
\[
                         U b=(d_f b,\,d_{4f}\mathcal R b).
\]
They are null by (6). For any gauge map $G$ to the site variables with $G U$ invertible,
\[
             \tfrac12\log\det(\mathcal M+G^*G)-\log|\det(GU)|
 \tag{12}
\]
is independent of $G$ in this positive regime. In a fixed orthogonal complement to the gauge columns, append the columns $U$ themselves to form a basis. The change-of-basis factor is fixed and completing the square in the gauge coordinates gives exactly $|\det(GU)|^2$ in the determinant. This proves the assertion, equivalently the finite Gaussian Faddeev–Popov identity.

Use first $G(X,Y)=d_f^* X$. Integrating $Y$ gives determinant $\det R$ and leaves $\mathcal L_j$ on $X$. The gauge factor is $\det\Delta(f)$. Next take as gauge the 15 tree entries per input block and $d_{4f}^*Y$. The site columns split into nonroots and retained sites. The tree derivative on the nonroots is triangular in tree order with unit-modulus diagonal transports. The other diagonal block is $\Delta(4f)$ on the retained system, so the gauge factor is exactly its determinant. In the link determinant the internal vertical columns make the tree entries unit variables without changing $Y$ or the form, again with change of variables of absolute determinant one. The remaining Schur complement gives precisely $\det P_j$ and $\det\mathcal L_{j+1}$. This proves (11), with the subtraction of $\log\det R$ in (7) and the sites ratio $1/16$.

Take the large transverse periods first at fixed rational flux, then use the small-real-flux extensions in Section 3 and density to differentiate (11). In particular the identity concerns the actual derivatives of smooth infinite-volume densities at fixed antiperiod, without differentiating quantized finite-torus fluxes. The antiperiod is preserved under restriction to even roots. A change to periodic tangent variables on only one side would introduce a zero mode and would invalidate this calculation.

## 5. The logarithm of the antiperiod

For the zero-flux symbols put $h_\mu=e^{i p_\mu}-1$, $s=\sum_\mu |h_\mu|^2$. In all fluxes the covariant difference has symbol $h$ in (9), and $\Delta$ has symbol $s$ since each same-axis product has no magnetic phase. Write
\[
       \mathcal L_j(f,p)=L_0(p)+ f L_1(p)+f^2 L_2(p)+O(f^3)
\]
in one charge sector. We use
\[
             L_0=s I+O(|p|^4),\qquad L_1(0)=-2 i q J ,
 \tag{13}
\]
where $J_{12}=1$, $J_{21}=-1$ and the other entries vanish. For the first statement, the flat Schur precision has curl weights (2) of [the Gaussian calculation](gaussian.md). In that formula give each noise term the reciprocal of its own $\lambda$ instead of a common $1/\gamma$. The diagonal representative of the covariance follows by the same exact linear elimination on conserved currents, as recalled below. At any finite depth its central singularity is the inverse Maxwell pole with coefficient one. The curl weights are even analytic functions with value one at zero. This gives the first statement by the curl identity $d_1^* d_1=s I-h h^*$. To see the covariance rule directly, the flat link map is a straight average plus an output gradient. On testing against a conserved current only the straight average contributes, and its adjoint maps the current to a conserved input. The flat variance adds independent link noise $\lambda^{-1}$ after this push. Repeating gives exactly the alias sums of that calculation. Equivalently this is the variational inverse of (5) modulo gradients.

For the second assertion expand the identity $\mathcal L_j\star h=h\star s$ from (6). At first order in flux the product is
\[
       B_1(A,B)=-\frac{iq}{2}
                    (\partial_1 A\,\partial_2 B-\partial_2 A\,\partial_1 B).
\]
By $h=i p+O(|p|^2)$,
$B_1(s I,h)-B_1(h,s)=-2 q Jp+O(|p|^2)$.
Thus $i L_1(0)p=2 q Jp$ for every real $p$. This fixes the spin term by gauge covariance, including its coefficient. A scalar Laplacian for all four components would fail (13).

### Resolvent calculation

We give the infrared estimate including a bound on the finite remainder for later comparisons. At real $p\ne0$ write $b_0=(L_0+t I)^{-1}$, $t\ge0$. Let $b_1,b_2$ denote the first and second coefficients in the magnetic resolvent, without factorials in the series. Put
\[
 \begin{split}
   B_2(A,B)&=-\tfrac{q^2}8
       (\partial_{11} A\,\partial_{22}B+
        \partial_{22} A\,\partial_{11} B-2\partial_{12} A\,\partial_{12} B),\\
   b_1&=-b_0\big(L_1 b_0+B_1(L_0,b_0)\big),\\
   b_2&=-b_0\big(L_2 b_0+L_1 b_1+B_1(L_0,b_1)
                          +B_1(L_1,b_0)+B_2(L_0,b_0)\big).
 \end{split}
 \tag{14}
\]
These follow by (9). Use the same formulas with scalar $s$ and $L_1=L_2=0$ for the ghost resolvent, writing $b_{2,\rm gh}$. The second derivative of (10) is the cylinder momentum average of
\[
          \mathcal D_j(p)=-2\sum_{q=0,2,-2}
               \int_0^\infty
                    \big(\tfrac12\operatorname{tr}b_2-b_{2,\rm gh}\big)\,dt .
 \tag{15}
\]
Indeed $\log L=\int_0^\infty((1+t)^{-1}I-(L+t)^{-1})\,dt$. Differentiation is justified on the gapped cylinder by Section 3 and the $O((1+t)^{-2})$ derivative bound at large $t$, also obtained by the convergent inverse series there.

For $|p|$ small use $r=(|p|^2+t)^{1/2}$ and first take $r\le1$. In (14) replace $L_0$ by $|p|^2 I$, $L_1$ by $\Sigma=-2 i q J$ and $L_2$ by zero. This gives
\[
      b_0^{\rm lead}=r^{-2} I,\quad b_1^{\rm lead}=-\Sigma r^{-4},
 \qquad
      b_2^{\rm lead}=(\Sigma^2-q^2 I)r^{-6}
                        + 2 q^2 (p_1^2+p_2^2)r^{-8} I .
\]
For example $B_2(|p|^2,r^{-2})=q^2 r^{-4}-2 q^2(p_1^2+p_2^2)r^{-6}$, and the first-order products of radial scalar symbols vanish. For the ghost use dimension one and $\Sigma=0$. The error in $b_2$ is at most $C_j r^{-5}$. Here are power-counting details. The flat ellipticity gives $\|\partial_p^a b_0\|\le C_j r^{-2-|a|}$ and the difference from its lead is $O_j(r^{-|a|})$ through two derivatives, using (13) and the inverse identity. $L_1-\Sigma$ costs $O_j(r)$ with derivative $O_j(1)$. The error in $b_1$ is $O_j(r^{-3})$ with derivative $O_j(r^{-4})$. Substitute these estimates in the last line of (14), using $L_2=O_j(1)$ and the vanishing leading $B_1$ terms. This proves the claimed error. Outside this small region all integrals are bounded by smoothness, ellipticity and the large-$t$ bound.

Since $\operatorname{tr}\Sigma^2=8q^2$, integration in $t$ gives
\[
 \mathcal D_j(p)=D_{\rm sing}(p)+O_j(|p|^{-3}),\qquad
 D_{\rm sing}(p)=2\sum_{q=0,2,-2}q^2
       \left(-\frac{3}{2|p|^4}
             -\frac{2(p_1^2+p_2^2)}{3|p|^6}\right).
 \tag{16}
\]
In particular the spherical average of $|p|^4 D_{\rm sing}$ is $-(11/3)\sum q^2=-88/3$. The scalar orbital term, the spin term, the determinant half and the ghost are all required for this value. The sphere area divided by $(2\pi)^4$ is $1/(8\pi^2)$. Thus the logarithm coefficient is $-11/(3\pi^2)$.

For later use the remainders in (16) have a quantitative comparison. On sets with common positive ellipticity $L_0\ge c s I$, common bounds through four momentum derivatives on $L_0$, two on $L_1$ and zero on $L_2$, and (13) with the same leading terms, the error constant is uniform. The difference $\mathcal D-\widetilde{\mathcal D}$ is bounded by $C |p|^{-3}$ times the sum of the differences in these derivative norms. To see this, use the difference of inverses for $b_0$ and repeat the preceding estimates by the product rule for differences. The common Taylor coefficients in (13) give the same positive powers of $r$ for the differences of the subleading terms. Away from zero the bound is immediate. This estimate needs no bound on derivatives of order three in the flux.

### Finite part and the step

Let $\langle\cdot\rangle_L$ denote the cylinder average, and take a smooth radial cutoff $\chi$ equal to one near zero and supported within $|p|<\pi$. The integrable remainder $\mathcal D_j-\chi D_{\rm sing}$ converges under cylinder averaging to its four-dimensional integral. Indeed its integral over the other three momenta near $p_4=0$ is bounded in absolute value by $C_j(1+|\log|p_4||)$, and the midpoint sums near zero of this bound are uniformly small as the width tends to zero. The singular part satisfies
\[
     \langle\chi D_{\rm sing}\rangle_L
              =-\frac{11}{3\pi^2}\log L+c_\chi+o(1) .
 \tag{17}
\]
Integrating first in three momenta gives $a/|p_4|$ plus a function continuous near zero, by homogeneity and the integrable tail at infinity in those three variables. The $a/|p_4|$ contribution on a small fixed interval has midpoint sum $(a/\pi)\log L$ plus a constant and $o(1)$ by summing reciprocal half-integers. Its coefficient equals the radial angular integral computed in (16), as seen by integrating the same homogeneous function on $|p_4|\ge\epsilon$ inside a fixed ball. The angular correction from $\log|\omega_4|$ on the unit sphere is integrable. This proves (17).

Define
\[
           \Gamma_j=c_\chi+
              \int_{[-\pi,\pi]^4}
                (\mathcal D_j-\chi D_{\rm sing})\frac{d^4p}{(2\pi)^4}.
 \tag{18}
\]
The definition is independent of the chosen cutoff. We have shown that $D_j''(0,L)=-(11/(3\pi^2))\log L+\Gamma_j+o(1)$, with differentiation in the flux argument. Differentiate (11) twice at zero. The factor $4^2$ in the second term cancels the factor 16, so
\[
            \tfrac1{16} E_j''(0)
              =\lim_{L\to\infty}\big(D_j''(0,L)
                               -D_{j+1}''(0,L/2)\big).
\]
Equations (8), (17) and (18) now give (2).

## 6. Checks and limitations

`flux_checks.py` constructs the periodic Abelian histories and checks (3) against the full kernel. It computes the tangent matrices by summing independent connector derivatives at every shift in the two charge types, and checks them against nonlinear perturbations on a doubled cover with antiperiodic tangent data. On the $4\times4\times2\times2$ input with one flux quantum, the charged expression (7) summed over the output is about $119.41884408$ at $\lambda=8$. The two gauge evaluations agree to the displayed precision. Omitting the ghost changes their difference even after subtracting the zero-flux test.

The last test isolates the universal part using lattice symbols $s I+f\Sigma$ and scalar ghost $s$. Integrating by parts in $p_1,p_2$ reduces the scalar orbital coefficient of $f^2$ for $\log s$ under the momentum integral to $q^2(\partial_{11}s)(\partial_{22}s)/(24 s^2)$. Indeed the two squared-first-derivative terms obtained by (14) integrate to the same second-derivative product with a factor $1/2$ each. A Laplace integral for $1/s^2$ then gives a one-dimensional quadrature. The dyadic difference at antiperiods 512 and 256 is about $-0.25751477$ compared with $-11\log(2)/(3\pi^2)$, about $-0.25751181$. Omitting the ghost gives about $-0.23410503$. This last test uses the reference symbols for the infrared term only. The finite terms of the true shell depend on the entire symbol.

Identity (2) is a perturbative coefficient statement in the order of limits (1). A separate estimate on (18) is needed even for the uniform one-loop conclusion. At the next order in $1/B$, nonlinear fluctuation diagrams, the precision schedule, and the finite terms in the normalizers must be included. This argument alone supplies none of the required control of that error at physical stride.
