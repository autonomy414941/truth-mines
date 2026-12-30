# Integrating the hard modes on growing four-tori, including complex coupling

30 December 2026, w-9c5a. Proof for review. This uses the [global chart](torus_chart.md) to extend the fixed-box harmonic reduction of the ordinary four-dimensional SU(2) Wilson integral to growing dyadic boxes, with a real probability approximation and a separate sectorial estimate. We include the single center twist to make the comparison available for Cell 2. No running effective-action estimate is assumed. The window below is a weak-coupling window of polynomial side.

## 1. Result

Use all notation of the chart theorem with $n=R\,2^k$, $R\ge8$ fixed, $V=n^4$ and $v_G=2\pi^2$. Let $Z_0,Z_S$ be integrals of $\exp(-\beta S)$ against probability Haar in the ordinary and single 12-twist sectors. Put
\[
      b=|\beta|,\qquad \rho=(V/b)^{1/4},\qquad
          |\arg\beta|\le\pi/2-\eta,\qquad
             \rho\le (1+\log b)^{-p}.
 \tag{1}
\]
Here $\eta>0$ is fixed, $p$ is a sufficiently large fixed number and $b$ is sufficiently large. This includes $n\le b^{1/4-\tau}$ for every fixed $\tau>0$. Powers of $\beta$ have their principal branches. Write $P_l$ for changing fixed polynomials in $1+\log n$, as in the chart. A fixed power of $1+\log b$ can be absorbed by an arbitrarily small power of $\rho^{-1}$ by taking $p$ large enough. There are only finitely many such requirements.

Use momenta $p'$ on the side-$n$ grid and write
\[
   D(\omega)=\prod_{p'}s(p'+\omega/n),\qquad
   D_*=\prod_{p'\ne0}s(p'),\qquad
   F_n(\omega)=\prod_{p'\ne0}\frac{s(p')}{s(p'+\omega/n)},
 \quad \mathcal S=\{\pi e_1,\pi e_2,\pi(e_1+e_2)\}.
\]
For each ordinary $a$ choose a best rank-one approximation $a^0=u\theta^T$, $|u|=1$, by projecting every column on the same principal color axis. Make a measurable choice at ties. The sign of that axis has no effect below. Set
\[
 \begin{split}
   \mathcal A&=\{a:\ |a_\mu|\le\pi/2\text{ for each }\mu\},\\
   W_n(a)&=\prod_\mu\operatorname{sinc}^2(\theta_\mu/n)\ F_n(2\theta)^2,\\
   \mathcal I_n(\beta)&=\int_{\mathcal A}\exp(-\beta P(y(a))) W_n(a)\,d^{12}a ,
 \end{split}
 \tag{2}
\]
with $y_\mu=a_\mu\operatorname{sinc}(|a_\mu|/n)$ and $P(y)=2\sum_{\mu<\nu}|y_\mu\times y_\nu|^2$. This keeps the full nonlinear commutator potential.

**Theorem.** For some fixed $\delta>0$, uniformly under (1),
\[
 \begin{split}
 Z_S&=2v_G^{-3V}(2\pi/\beta)^{9V/2}
               \prod_{\omega\in\mathcal S}D(\omega)^{-1}
                           \left(1+O(\rho^\delta)\right),\\
 Z_0&=16v_G^{-3V-1}(2\pi/\beta)^{(9V-9)/2}
           n^6 D_*^{-3}
                \left(\mathcal I_n(\beta)+O(b^{-3}\rho^\delta)\right).
 \end{split}
 \tag{3}
\]
The two powers of $D$ implicit in the two charged colors of the ordinary sector are in $W_n$. The absolute error **inside** the second bracket is smaller than the order $b^{-3}$ of its finite part. Section 6 gives the needed elementary integral bounds. The logarithmic asymptotic and its finite part can then be computed in twelve dimensions.

For positive real $\beta=b$ there is also a total variation conclusion for the original fields, with error $O(\rho^\delta)$.

* In the ordinary sector choose all sixteen seam signs uniformly and independently of $a$ with probability density proportional to (2). Conditional on $a$, sample a centered real Gaussian $z$ on the hard slice with precision $b H_a$ of the chart, and independently use Haar rooted site rotations in (1) of that chart. On $\operatorname{dist}(a,\mathcal C)>\rho^{1/4}$ one may instead set $z=0$ to avoid any definiteness question.
* In the twisted sector choose one of the four twisted representatives uniformly, use the indicated centered Gaussian with precision $bH$ and independent Haar gauges.

The resulting law is within the stated distance of the corresponding Wilson measure. No restriction to gauge-invariant tests is needed. This conclusion uses the Gaussian precision **at the given $a$**. A determinant estimate alone does not allow replacement of the entire Gaussian by the trivial-field one.

The absolute normalizations at fixed size are from the same convention as w-7d21, *The untwisted torus, I. Absolute coefficient and finite part of the logarithmic valley* (28 December). The growing-volume bounds use cancellations in the hard integration and the global control of the coordinate charts. For complex $\beta$, estimating absolute values on the real hard slice before integration could lose a factor exponential in $V$. We instead rotate the hard variables. This requires care where the nearest center choice changes.

## 2. An analytic partition by center signs

Let $\Delta_U$ be the fundamental-representation scalar covariant Laplacian with nearest-neighbor transports $U_e$ on two-component complex spinors. It has diagonal $8I$ and negative unitary link transports off diagonal. Use the inverse transport $U_e^{-1}$ in the reverse direction, including on complex continuation. For a center flip $c_\mu$ of all links on seam $\mu$ put
\[
 \begin{split}
  T(U)&=\operatorname{Tr}(I+n^2\Delta_U)^{-3},\\
  X_\mu(U)&=T(U)-T(c_\mu U),\\
  h_M(t)&=\tfrac12(1+\operatorname{erf}(\sqrt M\,t)),\qquad
                                                M=b\rho^3,\\
  \chi_\epsilon(U)&=\prod_\mu h_M(\epsilon_\mu X_\mu(U)).
 \end{split}
 \tag{4}
\]
For real fields these are gauge-invariant weights between zero and one, summing to one over the sixteen choices. There is no assumption of factorization of the measure.

At a commuting flat with full holonomy angles $\alpha_i$ (including the seam signs), the trace is $2\sum_{p'}(1+n^2s(p'+\alpha/n))^{-3}$. We claim
\[
     \operatorname{sign}X_\mu=\operatorname{sign}\cos\alpha_\mu,\qquad
                          |X_\mu|\ge c|\cos\alpha_\mu|.
 \tag{5}
\]
Indeed at fixed transverse mode set $c'=1+n^2s_\perp\ge1$. The product over the remaining circle of
$c'+4n^2\sin^2((2\pi j+\alpha_\mu)/(2n))$
is proportional, by a constant independent of $c',\alpha_\mu$, to
\[
               A(c')-\xi,\quad A(c')=\cosh(n\lambda),\quad
          \cosh\lambda=1+c'/(2n^2),\quad \xi=\cos\alpha_\mu .
\]
This follows by factoring the polynomial with the $n$ shifted roots of unity. The sum of inverse cubes is $\tfrac12\partial_{c'}^3\log(A-\xi)$. Its derivative in $\xi$ is $-\tfrac12\partial_{c'}^3 (A-\xi)^{-1}$, strictly positive by the product of positive inverse linear factors in $c'$. For the lowest transverse mode $c'\le1+3\pi^2$; here $A$ is bounded, and one longitudinal factor is at most $c'+\pi^2$. Putting all three derivatives on that inverse factor gives a uniform positive lower bound. Compare $\xi$ with $-\xi$ to prove (5).


On the chart with $|a_\mu|\le\pi/2+1/12$, $X_\mu$ is holomorphic in the complexified $z$ in a fourth-norm ball of inverse polynomial radius, and there
\[
    |X_\mu(a,z)-X_\mu(a,0)|\le P_l\|z\|_4^2,\qquad
      |X_\mu(a,0)-X_\mu(a^0,0)|\le P_l |a-a^0|.
 \tag{6}
\]
We use a slightly smaller ball for the displayed bounds. To prove this, put $G=(I+n^2\Delta_A)^{-1}$ at the real constant background including its seams. An ordinary scalar unitary frame can distribute each central seam phase uniformly for this spinor computation. The constant transports in this frame differ from identity by $O(1/n)$. Thus $I+n^2\Delta_A$ is comparable as a form to $I+n^2\Delta_1$ by the triangle inequality on first differences and the zeroth order term. In particular
\[
                 \operatorname{Tr}G^3\le C,\qquad
                 \|G^{1/2} f\|_4\le (P_l/n)\|f\|_2,
\]
by the four-dimensional Fourier sum and (9) of the chart, keeping the constant component separately. The complexified forward gradient changes by at most $C\|z\|_4\|u\|_4$ in second norm acting on $u$, and the continued backward factor has the identical dual bound. Indeed each changed link multiplies a neighboring value by a matrix of size at most $C|z_e|$. Factoring the continued Laplacian as the product of these two first differences therefore gives
\[
    \|G^{1/2} n^2(\Delta_{U(a,z)}-\Delta_A)G^{1/2}\|_{\rm op}
                         \le P_l (\|z\|_4+\|z\|_4^2).
\]
The same estimate holds for small changes of $a$, with $|a-a^0|$ replacing $\|z\|_4$. Invert the perturbation of the identity by a geometric series. Hölder for matrix trace norms bounds the cubic trace by $C\operatorname{Tr}G^3$ throughout the smaller ball, by inserting the three pairs of $G^{1/2}$ and the three bounded middle factors. The flipped background has the same estimates. Cauchy's inequality along complex lines proves (6), since the first $z$ derivative vanishes on the mean-free slice by translation invariance in the distributed phase frame.

We can restrict the weighted integrals to the following product domains in their respective charts:
\[
 \begin{split}
     &|a_\mu|\le\pi/2+1/16,\quad
       \operatorname{dist}(a,\mathcal C)\le\rho^{1/4},\\
     &z\in\mathcal B=\{\|\nabla z\|_2\le\rho\}.
 \end{split}
 \tag{7}
\]
For the twist only the second line occurs and there are no weights. The absolute error before any normalization is $O(e^{-c_\eta b\rho^3})$. First discard real fields with $S>\rho^3$. For the others (3) of the chart gives one representation about a commuting flat, with parameter and fourth-norm errors $\le P_l\rho^{3/4}$ and $\|\nabla z\|_2\le C\rho^{3/2}$. For a twist this gives the claim. In the ordinary case test each sign assignment against that flat. If in that assignment a representative holonomy angle has absolute value above $\pi/2+1/32$ (relative to the chosen center sign), the corresponding factor in (4) is at most $C e^{-c M}$ by (5)–(6) and the real Gaussian tail. Otherwise represent the same flat in the new seam convention by distributing the new commuting angles along the cycles. Flats with conjugate based holonomies are gauge equivalent, by transporting from the base in the two flat frames. This comparison preserves link fourth-norm errors. The inverse of Section 2 of the chart gives the representation with the new signs and with errors at most $P_l\rho^{3/4}$, hence inside (7), using (4) of the chart for the hard energy. Each chart is injective for fixed signs. The weights therefore count exactly up to the stated error. The whole domain (7) is in the chart by (9) there. Since $b\rho^3=V/\rho\gg V\log b$, the absolute errors just obtained are negligible even after division by the prefactors in (3). Their logarithms have magnitude at most $C V\log b$ by the spectral products.

A straight winding loop in (4) would not give the bound (6). For example use imaginary link log $\mathrm i\eta'/\sqrt n$ times a fixed real algebra axis on a single coordinate line in its direction and zero elsewhere, subtracting the mean. This is in the mean-free divergence-free slice and has gradient norm $\sqrt6\,\eta'$. The line trace on complex continuation grows as $\cosh(\eta'\sqrt n(1-n^{-3}))$. Even averaging over all lines allows exponential growth with $\eta'=n^{-1/8}/10$. Also, an adjoint trace would be insensitive to the center sign altogether.


## 3. Radial rotation and hard Gaussian estimates

Write $\phi=\arg\beta$ and $w=e^{-\mathrm i\phi/2}$. At fixed real $a$ in (7) (or in a twist) rotate the real ball $\mathcal B$ to $w\mathcal B$ in the complex hard slice. Its volume differential gives $w^d$, $d=9V-9$ or $9V$ respectively. The integrand is holomorphic in a neighborhood swept by this rotation. Use the complex continuation of the real Jacobian with fixed determinant sign near zero. The proof of (5) of the chart, using the operator series instead of the real sign for the logarithm, gives
\[
             |\log(J(a,w' z)/J(a,0))|\le C\|z\|_2^2
 \tag{8}
\]
for $z\in\mathcal B$ and any intermediate unit phase $w'$. The same Taylor estimates give (4) of the chart for the analytic action with complex bilinear squares, bounding the remainder in absolute value. In particular on the rotating boundary,
\[
        \operatorname{Re}\big[\beta(S(a,w' z)-P(y))\big]
                                     \ge c_\eta b\rho^2 .
\]
For a twist put $P(y)=0$. Here $\operatorname{Re}(\beta (w')^2)\ge b\sin\eta$ and the relative Taylor error is $O(P_l\rho)$. The continued weights have size $\le C\exp(C M)$ by (6) and the elementary bound
\[
       |h_M(u+\mathrm i v)-h_M(u)|
                      \le C\sqrt M\,|v|\exp(M v^2),\qquad u,v\in\mathbb R .
 \tag{9}
\]
Also $\|z\|_2^2\le C n^2\rho^2$. The area cost, including coordinate factors and the rotation speed, has logarithm at most $C V\log b$, by mapping back from a Euclidean sphere via a linear map of norm $C n$. The zero-field Jacobian is bounded by $\exp(C V\log b)$ by the chart estimates. Since $M=b\rho^3=o(b\rho^2)$, Cauchy's theorem on radial segments (or the boundary homotopy of the ball) gives an error negligible compared even to the prefactors in (3) times any fixed inverse power of $b$. This argument applies without estimating a high-dimensional complex Gaussian by its absolute value on the original real contour.

In the rotated integral let $\mu$ be the real Gaussian with precision $bH_a$, let $X=\sqrt b\,H_a^{1/2}z$ be standard real Gaussian coordinates, and define
\[
        F(z)=\beta\mathcal R_a(w z).
\]
The quadratic term is now exactly real positive in the action. We will prove
\[
 \begin{split}
   &\mu(\mathcal B^c)\le e^{-c b\rho^2},\qquad
           \mathbb E_\mu[{\bf1}_{\mathcal B}|F|^2]\le C\rho^4,\\
   &\mathbb E_\mu[{\bf1}_{\mathcal B}|\nabla_X F|^2]\le C\rho^4,\qquad
        \sup_{\mathcal B}\|\nabla_X^2 F\|_{\rm op}\le P_l\rho .
 \end{split}
 \tag{10}
\]
Constants can be enlarged for either sector. The Gaussian tail follows from ellipticity and $b\rho^2=V/\rho^2$, by the elementary exponential moment of $|X|^2$. The Hessian bound is (4) and its derivative estimate in the chart.

Here are details for the dimension dependence of the other two estimates. Write $G$ now for the covariance $H_a^{-1}$ extended by zero off the hard slice, and $y'=\sqrt b\,z$. The entries of $G$ are bounded by $C$ and
\[
                  \sup_i\sum_j |G_{ij}|^3\le C .
 \tag{11}
\]
The indices include all link and color labels. For the ordinary background use translation invariance and the $C/s(p')$ bound on the nonzero symbols by ellipticity. For the twist use the adjoint frames on the cover with three shifted scalar symbols, diagonal in color. The twisted curl and orthogonal projection have those symbols exactly. In both cases the first bound follows from the mean of the symbol bounds. For the second apply Hausdorff–Young from normalized frequency measure to counting spatial measure, with exponent $3/2$ in frequency. The mean of $s^{-3/2}$ over the allowed grid is bounded by the four-dimensional shell count, including for the shifts. A fixed change of local orthogonal frames does not affect these bounds beyond an absolute factor.

The cubic part of $F$ is a bounded complex phase times $b^{-1/2}T[y',y',y']$, where $T$ is a sum of bounded symmetric trilinear forms on plaquettes with bounded overlap. A contraction of any two slots with $G$ vanishes **after projection of the remaining slot onto the slice**. This vector is translation invariant in the ordinary case, hence killed on mean-free links. In the twist it is invariant under the common adjoint rotations by $\mathbf i,\mathbf j$ as in Section 5 of the chart, so vanishes. Consequently the squared Gaussian mean norm of this cubic and that of its $X$ gradient are bounded by $C V/b$. Indeed in the Wick expansion all surviving pairings connect the two vertices by three entries of $G$, counting the metric contraction $G^{1/2}G^{1/2}$ in the gradient case as one. For fixed offsets use Hölder on the three kernels in the double sum over plaquette positions. Each sum of cubes is at most $C V$ by (11). This avoids the norm of the full inverse acting on the cubic.

For the higher terms use the local Taylor bound $C b\sum_e |z_e|^4$ on $\mathcal B$ for the action after subtracting through order three, and $C b\sum_{e'\sim e}|z_{e'}|^3$ per link for its derivative. The neighbors here are from the finitely many incident plaquettes. Gaussian coordinate moments are bounded by $C_r b^{-r/2}$ at fixed order $r$ by (11). Thus the second moment of the action error is at most $C V^2/b^2$. In the gradient error one can afford $\|G\|_{\rm op}\le C n^2$, giving second moment at most $C n^2 V/b^2$. These estimates prove (10).

For every fixed $A>0$ we have
\[
                    \mathbb E_\mu[{\bf1}_{\mathcal B}
                              e^{A|\operatorname{Re} F|}]\le C_A .
 \tag{12}
\]
We include a justification as a small Gaussian second moment alone does not suffice. For each sign take $f=\pm A\operatorname{Re}F$ and let $\nu$ have density proportional to $\mathbf1_{\mathcal B}e^f$ relative to standard Gaussian measure in $X$. Use a coupling $X,Y$ with these two marginals and $\mathbb E|X-Y|^2\le 2\,{\rm Ent}(\nu\mid\mu)$ by the Gaussian transport inequality, as in Section 5 of [the residual estimate](residual.md). For $X,Y$ both in the convex ball in these coordinates use Taylor at $X$ and (10). The expected linear term is at most $C_A\rho^2(\mathbb E|X-Y|^2)^{1/2}$ by Cauchy–Schwarz. The quadratic error is at most $P_l\rho\,\mathbb E|X-Y|^2$, and the expected absolute initial value is at most $C_A\rho^2$. On $X$ outside the ball use $\sup_{\mathcal B}|f|\le P_l b\rho^3$ and the Gaussian tail in (10). Subtracting the entropy from $\mathbb E f(Y)$ bounds the log integral by $C_A\rho^2$ for large $b$. Adding both signs proves (12). In particular
\[
                    \mathbb E_\mu[{\bf1}_{\mathcal B}
                                   |e^{-F}-1|]\le C\rho^2
 \tag{13}
\]
by integrating the exponential on the segment from zero and using Cauchy–Schwarz.


## 4. Continued amplitudes

On $\mathcal B$ the Jacobian ratio (8) and all factors of (4) on the rotated ball are bounded in every fixed Gaussian $L^r$ norm. The Jacobian ratio differs from 1 by $O_r(\rho^4)$ there. The product of the weights' four factors differs from $\chi_\epsilon(a,0)$ by $O_r(P_l\rho^{7/2})$. Here is a verification.

The second norm of $z$ has mean at most $C\sqrt{V/b}=C\rho^2$ by (11) and Gaussian Lipschitz constant at most $C n/\sqrt b$ in $X$. Consequently $\exp(C_r\|z\|_2^2)$ has bounded expectation for each fixed $C_r$ at large $b$, by a Gaussian tail or by the quadratic determinant. This proves the Jacobian assertion by (8) and Hölder. Write $Y=\|z\|_4$. We have
\[
     \mathbb E Y\le C n/\sqrt b,\qquad
          {\rm Lip}_X(Y)\le P_l/\sqrt b,\qquad
                         Y\le P_l\rho\ \text{ on }\mathcal B .
\]
The first bound uses fourth moments and the others use (9) of the chart. Thus all fixed $L^r$ norms of $\sqrt M P_l Y^2$ are bounded by $C_r P_l \rho^{7/2}$ with a possible change of polynomial. Also
\[
           \mathbb E[{ \bf1}_{\mathcal B}
                         \exp(C_r M P_l Y^4)]\le C'_r .
\]
Indeed above twice the mean the Gaussian Lipschitz tail is $\le C\exp(-c bY^2/P_l)$ at threshold $Y$, and on the ball $M P_l Y^2/b\le P_l\rho^5$. Below twice the mean use the preceding bound for the deterministic threshold. This proves the exponential estimate by integrating the tail. Now compare the complex argument in each factor of (4) with the real value at zero $z$. Its displacement is bounded by $P_lY^2$ by (6), and (9) plus the real derivative bound gives the assertions by Hölder. This is why the vanishing first derivative in (6) matters.

Combining these facts with (10)–(13), we have
\[
 \mathbb E_\mu\left|
    {\bf1}_{\mathcal B}\,e^{-F}
      \frac{J(a,w z)}{J(a,0)}\,\chi_\epsilon(a,w z)-\chi_\epsilon(a,0)
                      \right|\le C\rho^2 .
 \tag{14}
\]
For instance subtract the two amplitude changes first against $e^{-F}$ using (12), then apply (13) to the constant amplitude. In a twist take $\chi=1$. This proves an absolute error suitable for summing the charts. At real coupling the same estimate applies with arbitrary bounded test functions of $(a,z,g)$ inserted against the difference in (14).

## 5. Uniform determinants at commuting angles

We give the elementary bound used when summing the last twelve coordinates:
\[
                \|\log F_n\|_{C^j([-\pi-1/5,\pi+1/5]^4)}
                                           \le C_j
                       \quad\text{for fixed }j.
 \tag{15}
\]
A termwise estimate of a second derivative by the inverse scalar gap summed over modes would give a growing bound. Instead smooth out the zero of $\log s(p')$ in the ball of radius $1/n$. Let $f_n$ equal $\log s$ outside that ball, $-2\log n$ inside the half ball, with smooth interpolation by a scaled radial cutoff. The singularity is the only one on the momentum torus. For each integer $M'>4$ the $L^1$ norms of derivatives of order $M'$ are at most $C_{M'} n^{M'-4}$, using cancellation of the constant $-2\log n$ on the cutoff annulus. In
\[
      \sum_{p'}\big(f_n(p')-f_n(p'+\omega/n)\big)
             =n^4\sum_{j'\ne0}\widehat f_n(n j')
                                      (1-e^{\mathrm i j'\cdot\omega})
\]
take $M'>4+j$. The right side and its first $j$ derivatives are bounded by integration by parts. The displayed angle box keeps every shifted nonzero label outside the modified ball. Remove the $p'=0$ summand, whose difference and fixed derivatives are bounded by the construction. This proves (15). In particular $F_n$ is uniformly positive and bounded there. The corresponding weights in (2) are also bounded above and below on the enlarged angle box, and $W_n(a)=1+O(|a|^2)$ near zero by evenness. Along a smooth choice of the principal rank-one projection near a nonzero rank-one tuple, the only derivatives needed below are in angular variables on the unit sphere, where that projection has a uniform gap.

## 6. Summation and probability

We first record two real integral estimates on the enlarged box $|a_\mu|\le\pi/2+1/16$. For every fixed $c>0$,
\[
 \begin{split}
    \int e^{-cbP(y)}\,da &\le C_c b^{-3}(1+\log b),\\
    \int_{\big||a_\mu|-\pi/2\big|\le h} e^{-cbP(y)}\,da
                                     &\le C_c b^{-3}h,\quad 0<h<1/32 .
 \end{split}
 \tag{16}
\]
The first integral has a matching order lower bound on $\mathcal A$. For a direct upper bound choose a longest column of $a$, of length $r$. Its two perpendicular directions determine six transverse coordinates in the other columns. The action is at least $c' r^2$ times their squared norm by the cross products and the uniform bounds on the sinc multipliers. Each of the remaining three axial coordinates has range at most $2r$. This bounds the first integral by a constant times
$\int_0^C r^5\min(r,1/(\sqrt b\,r))^6\,dr$.
A fixed small upper radius and transverse coordinates bounded by a small multiple of that minimum give the lower bound by the reverse estimate in that region. For the second bound use the indicated column as axis, of length bounded away from zero, and integrate the six perpendicular coordinates at cost $O(b^{-3})$.

Apply (14) to the rotated integrals with the real Gaussian normalization. The phase $w^d$ restores $(2\pi/\beta)^{d/2}$. For the twist use (8) and the gauge volumes of the chart and multiply by four. This proves the first line of (3). For the ordinary integral, (6)–(7) of that chart express the hard quotient as
\[
          n^6 D_*^{-3} W_n(a)\exp(E(a)),\qquad
                         |E(a)|\le C n^2\sqrt{P(y)} .
\]
In absolute bounds the last exponential is absorbed by half of $e^{-b\sin\eta\,P(y)}$ up to $\exp(C_\eta n^4/b)$. Removing the exponential costs at most $C_\eta\rho^2 e^{-c_\eta bP(y)}$ in the weighted integrand by $n^2/\sqrt b=\rho^2$. This and the error of (14) can be integrated by (15)–(16).

Inside (7), the weights $\chi_\epsilon(a,0)$ can now be replaced by the indicator of $\mathcal A$ at cost $O(b^{-3}\rho^\delta)$ in the integral, uniformly for each sign assignment. Indeed off the strips $\big||a_\mu|-\pi/2\big|\le\rho^{1/8}$, (5) for the commuting approximation in that angle branch gives a margin $c\rho^{1/8}$ from zero, of the correct sign to select the box. The perturbation in (6) is at most $P_l\rho^{1/4}$. Hence the factor errors are exponentially small in $M\rho^{1/4}$ there. In the strips use (16). The constraint on distance to $\mathcal C$ may also be removed at exponentially small cost since $P(y)\ge c\operatorname{dist}(a,\mathcal C)^4$. Summing sixteen assignments, using the rooted gauge volume and taking for example $\delta=1/16$ with $p$ enlarged, gives (3).

At real $\beta$ these are estimates of absolute integral errors before normalizing. For the real hard integral (14) can be used as an $L^1$ comparison of positive densities. In replacing the determinant and angle weights, keep the **normalized** conditional Gaussian at the actual $a$, so those errors carry over to bounded measurable tests on the whole chart. Missing configurations, the complement of the hard ball, or the arbitrary convention outside the near-commuting set have the same negligible cost. Apply (16) for the normalization and map to the links by (1) of the chart. This proves the probability assertions.

## 7. Checks

`torus_law_checks.py` compares the fundamental selector with the twisted scalar spectra, verifies its change of sign across the angular cut, checks the quadratic complex displacement, and tests the exact partition and the holomorphic bound (9). It includes the adjoint and straight-line counterexamples of Section 2. The covariance computation checks (11) and the failure of the same uniform bound in three dimensions. For example the scalar sums of absolute Green cubes from sides 8 to 32 in four dimensions change from about $0.00378$ to $0.00402$, while in three dimensions the sum continues increasing on the longer test sequence. The tests sample the actual cubic vertex on the transverse Gaussian at zero angles, and a separate asymmetric integral checks the contour phase and boundary term. These are numerical controls of the proof's mechanisms.

The real and complex estimates in (3) concern $b$ at least of order the number of lattice sites times a power of a logarithm. They do not give a strip along the trajectory $b\sim c\log n$.
