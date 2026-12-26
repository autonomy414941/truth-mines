# Vacuum curvature energy when the interior lapse can collapse

**Paper theorem.** The optical result in IntegratedOptics.md excludes incompleteness if the annular second-curvature-derivative energy grows at most exponentially with any fixed rate. Here we obtain that bound from first derivatives, with no uniform lower lapse requirement in the interior. The spatial interpolation uses vacuum Bianchi to avoid any time interval of prescribed proper thickness. A fifth-power boundary term is propagated as part of the estimate.

## 1. Hypotheses and estimate

Keep the definitions and smoothness assumptions of IntegratedOptics.md §1 including its exterior condition (1). Either of the following on the whole future suffices:
$$
 \begin{array}{ll}
 \text{(a)}&n\le C,\quad |\nabla T|_G\le C,\\
 \text{(b)}&|\nabla(nT)|_G\le C .
 \end{array}                                                         \tag{1}
$$
In particular (b) means a uniform bound on $n|k|$, $|\mathcal D n|$ and $|\partial_t\log n|$, with $\mathcal D$ the slice derivative. Indeed $\nabla(nT)=dn\otimes T+n\nabla T$ with orthogonal output slots in $G$, $\nabla_T T=\mathcal D\log n$ and $T(n)=\partial_t\log n$. Under either alternative
$$
       \|F_2(s)\|_{L^2(\mathcal A_s,g(s))}\le C\exp(C(1+s)),
       \qquad \sigma=1/4.                                            \tag{2}
$$
By IntegratedOptics.md this gives the complete future null infinity test of Christodoulou A26. Here $F_j=|\nabla^j W|_G$, $W=\mathbf{Rm}$ with all spacetime derivatives. All constants are in fixed length units.

Put $r=1$ in (a) and $r=n$ in (b). This letter is a weight, not an area radius. In either case
$$
   n/r\le C,\qquad |\nabla T|_G\le C/r,\qquad
   |dr|_G\le C,\qquad |\mathcal D\log n|\le C/r .                      \tag{3}
$$
In (b), $n+n^{-1}\le C\exp(C t)$ by integrating the logarithmic derivative in the initial labels, since $n,n^{-1}$ are bounded initially by smoothness on a compact region and the exterior assumption. In (a) no bound at all on the time derivative of $n$ is used.

Use the outer cutoff $\phi$ of OpticalShear.md §9 up to $t=s$, equal to one inside the fixed complete outgoing sheet, and on the known side cut off smoothly between $v=s^2$ and $2s^2$ for sufficiently large $s$. It has compact support on the slab, takes values in $[0,1]$, is nonincreasing along every future causal path, satisfies $|d\phi|_G\le C/r$, and is one at $s$ on $\mathcal A_s$ for $\sigma=1/4$. For the differential bound the derivative is supported in the controlled exterior with lapse uniformly comparable to one. The construction and the labels of the support follow from WaveZone.md §§2–3, in particular $v\le w(x)+Ct$ and $w(x)\le v$ on the known side, and $v\le w_b+Ct$ on the sheet. Interior labels were either initially inside or crossed this sheet at an earlier time. Thus all labels in the support are initially in a ball of radius $C s^2$.

Use $d\mu=n\,dt\,d\mu_g$. On any subinterval $I=[a,b]\subset[0,s]$ put
$$
 \begin{aligned}
 U^6&=\int_I\phi^6 r^3 F_0^6\,d\mu,\qquad
 V^3=\int_I\phi^6 F_1^3\,d\mu,\qquad
 Z^2=\int_I\phi^6 r^{-1} F_2^2\,d\mu,\\
 X&=\int_{I\cap\{\phi>0\}} r^{-9}\,d\mu,\qquad
 Y(t)=\int_{\Sigma_t}\phi^6 r^2 F_0^5\,d\mu_g .
 \end{aligned}                                                       \tag{4}
$$
The notation for spacetime integrals indicates restriction on the time coordinate. All are finite on each fixed slab. The slice volume density in the labels changes at logarithmic rate $-n\operatorname{tr}k$, uniformly bounded by (3). Using the initial ball and $n r^{-9}\le C\exp(C s)$ we have $X\le C\exp(C(1+s))$ uniformly in the interval.

## 2. Interpolation and control of endpoints

We claim, independently of the interval length,
$$
        U^6+V^3+\sup_{t\in I} Y(t)\le C\big(Y(a)+Z^2+X\big).           \tag{5}
$$
In the orthonormal frame with time axis $T$, the full $F_1$ is bounded by a dimensional constant times the norm of the spatial derivative slots of $W$. In fact regard the first pair as a two-form with the remaining slots covariant spectators. The equations $\nabla_{[\alpha}W_{\beta\gamma]\cdots}=0$ and $\nabla^\alpha W_{\alpha\beta\cdots}=0$ express $\nabla_0 W_{ij\cdots}$ and $\nabla_0 W_{0j\cdots}$ in terms of the spatial derivative slots, respectively. This is tensorial at the event. It has no connection error from differentiating frame components.

Integrate the square of those spatial slots on the slices against $n\phi^6 F_1$ and integrate in $dt$. Spatial covariant integration by parts moves one derivative from $W$. A derivative of the tangential projector, one of the observer contractions or the spatial volume comparison for the projected connection costs at most $C/r$ by (3). Equivalently take the derivative of a spatial vector field formed by contracting $W$ with the spatially projected derivative of $W$, and use the intrinsic divergence theorem. The derivative of $n$ costs $C n/r$, and $|\mathcal D F_1|\le C(F_2+r^{-1}F_1)$. Regularize at zeros and pass to the limit on the fixed compact slab. Hence
$$
 \begin{aligned}
 V^3&\le C\int_I
       (\phi^6 F_0 F_1 F_2+\phi^5 r^{-1} F_0 F_1^2)\,d\mu\\
    &\le C U V Z + C U V^2 X^{1/6},\\
 V&\le C\big((U Z)^{1/2}+U X^{1/6}\big).                             \tag{6}
 \end{aligned}
$$
For the second line apply Hölder to $\phi r^{1/2} F_0$, $\phi^2 F_1$, $\phi^3 r^{-1/2}F_2$ and the remaining powers of $r^{-9}$ on the support. Only spatial integration by parts was used in (6).

For the other estimate let $B(X,Y)=\mathbf g(\nabla_X T,Y)$ and $P_{\alpha\beta\gamma}=\mathbf R_{\alpha\beta T\gamma}$. The Ricci identity gives $P=\operatorname{curl}B$ on the first slots. In four-dimensional vacuum $|P|_G$ controls $F_0$ because the purely spatial curvature has Ricci trace determined by the time components and in spatial dimension three an algebraic curvature tensor is determined by this trace. Test the curl identity in spacetime against $\phi^6 r^3 F_0^4 P$ using $G$ to raise the test slots. Covariant integration by parts uses the Lorentzian volume form. The boundary normals on both slices are $\pm T$. A derivative of $P$ or $F_0$ costs $C(F_1+r^{-1}F_0)$, a derivative of an observer contraction costs $C/r$ and $|B|\le C/r$. Thus
$$
    U^6\le C(Y(a)+Y(b))+
             C\int_I(\phi^6 r^2 F_0^4 F_1+\phi^5 r F_0^5)\,d\mu .     \tag{7}
$$
Both endpoint costs have the weight $r^2$. Moreover
$$
 \sup_I Y\le Y(a)+C\int_I(\phi^6 r^2 F_0^4 F_1+
                                      \phi^5 r F_0^5)\,d\mu .
$$
Indeed differentiate $Y$ along $\partial_t=nT$ with the volume derivative above, use (3) and the same scalar derivative bound. The lapse factor in time differentiation is exactly the one in $d\mu$. This avoids dividing by the proper time thickness of the interval.

Each of the last integrals is bounded by $U^4 V+U^5 X^{1/6}$. Inserting (6) gives
$$
 U^6\le C Y(a)+ C U^{9/2} Z^{1/2}+C U^5 X^{1/6}.
$$
Young's inequality absorbs the two powers of $U$ and gives $U^6\le C(Y(a)+Z^2+X)$. Returning to (6) and to the estimate of $Y$ proves (5). In particular an endpoint estimate in terms of the **initial** fifth-power norm is sufficient.

## 3. Energy iteration

Let $w(t)^2$ denote the Maxwell energy of $\nabla^2 W$ with weight $\phi^6$, multiplier $T$ and $G$ spectator contractions as in WaveZone.md §5.3. It is uniformly equivalent to $\int_{\Sigma_t}\phi^6 F_2^2\,d\mu_g$. The weighted current is future causal. Vacuum Bianchi and two commutations give a divergence cost at most
$$
        C\phi^6(r^{-1} F_2^2+F_2 F_0 F_1)
$$
in the energy inequality, including derivatives of the observer contractions. The cutoff derivative has favorable sign. Hence by Hölder and (5),
$$
 \begin{aligned}
 \sup_I w^2&\le w(a)^2+C Z^2 + C Z U V\\
           &\le w(a)^2+C\big(Y(a)+Z^2+X\big),\\
 Z^2&\le C(b-a)\sup_I w^2 .
 \end{aligned}                                                       \tag{8}
$$
In the last line we used $n/r\le C$. Choose a fixed positive upper bound on $b-a$ sufficiently small to absorb this term. Equations (5), (8) give
$$
            \sup_I(w^2+Y)\le C\big(w(a)^2+Y(a)+X\big).
$$
The constants do not depend on the scale of the cutoff. Initially both norms are uniformly finite by the AF assumptions, compact smooth interior and bounded initial lapse in case (b). For example the spatial curvature jets follow from the vacuum Gauss and Codazzi equations and the remaining normal jets by vacuum Bianchi and commutation. They are square integrable through order two by the indicated initial decay. Iterating on at most $C(1+s)$ intervals and using the volume bound on $X$ proves (2).

**Checks.** Using $d\mu_g\,dt$ for the spacetime integral of the curl in (7) would introduce an uncontrolled time derivative of the lapse in case (a). Using the unweighted energy interpolation in case (b) would lose the factor $r^{-1}$ precisely where it is needed in (8). The proof has neither issue. The complete optical assertion still needs the exterior assumptions and the individual-ray estimates of IntegratedOptics.md. The energy calculation alone does not address cuts.
