# Scalar restricted sites: an isotropic-gap obstruction

**Draft local transfer.** Suppose two positive light masses tend to the same scalar-Hessian restricted site of a physical four-body limiting primary configuration. An infinite sequence of nonisolated fixed-mass points cannot have an unequal limiting light fraction, including either zero-weight endpoint. Even with equal limiting fractions it cannot occur unless a one-variable analytic restricted germ defined below is even. The argument allows degenerate four-body primaries and does not assume a nonvanishing angular harmonic. It reduces the remaining general \(4+2\) obstruction to equal limiting fractions at scalar sites with an even restricted germ. No independent review or Lean proof is claimed.

## Complex coordinates and the restricted germ

Recenter at the limiting test point and use \(z=x+iy,\ w=x-iy\) as independent holomorphic coordinates. Let \(F_z,F_w\) be the corresponding two force components of the fixed restricted field. The scalar Hessian is \(hI\) with \(h>0\) since the trace is positive. Thus at the origin \(F_w=h w+O(2)\), \(F_z=h z+O(2)\). Solve \(F_w(z,w)=0\) as \(w=g(z)\), with \(g(0)=g'(0)=0\). The force coordinate
\[
 U(z)=F_z(z,g(z))
\]
has \(U'(0)=h\), hence has an analytic inverse. Define \(\gamma(u)=g(U^{-1}(u))\). Rotating the chosen real axes just rescales \(u\) and \(\gamma\) by nonzero constants; in particular evenness is independent of that choice.

This germ cannot be constant. A constant value would be zero and imply \(F_w(z,0)\equiv0\). At \(w=0\) its nonconstant terms are sums of nonzero constant multiples of \((z-z_j)^{-3/2}\), with one distinct \(z_j\) per real primary: no \(w_j\) is zero since the base test site is not a primary. The remaining centrifugal term is constant on \(w=0\). Analytically continuing the identity toward one of these distinct branch points would leave a single nonzero singular term, impossible. Hence \(\gamma\) has a finite first nonzero Taylor order \(k\ge2\).

## Fixed-mass annulus with one isotropic gap held nonzero only for the witness

Put \(S>0\) for total light mass, \(\delta=S^{1/3}\), and \(a,b=1-a\) for the light fractions. At a physical solution tending to the scalar site the inverse-cube coefficient \(S/r^3\) tends to \(h\): the relative equation is a secant in the common exterior field with derivative tending to \(hI\). For the complex pair introduce its gaps \((d,d t K)\) in the two isotropic coordinates. On the physical fibre impose \(t=\delta^2/d^2\), so the squared pair distance is \(\delta^2 K\) and its inverse-cube interaction is \(K^{-3/2}\). At physical points \(K\) tends to \(h^{-2/3}\), \(d\to0\), and \(|t|\) stays bounded away from zero and infinity. Set the individual positions by distributing these gaps with weights about their mass centre. Use the analytic branch of \(K^{-3/2}\) continued from that positive value. Divide the complex relative equations by \(d\), replacing the mutual coefficients by \(K^{-3/2}\); all exterior differences have analytic divided differences, with gap direction \((1,tK)\). The resulting equations are initially holomorphic with independent \(d,t,\delta\) and the mass parameters. They agree with the full positive-mass equations when the fibre relation is imposed.

Keep the heavy variables \(Q\) as unknowns. Both light mean rows and the \(z\)-component of the divided relative row solve analytically for the two centre coordinates and \(K\). At the reference primary, \(d=\delta=0\), the mean block is the invertible scalar Hessian and the remaining equation is \(h-K^{-3/2}=0\), independently of \(t\). Implicit solutions consequently extend over a product with \(|t|<C\) for any chosen fixed finite \(C\) larger than the limiting physical \(|t|\), after shrinking the other parameter and unknown neighbourhoods. This follows by applying the invertible block over the compact closed \(t\)-disc and patching the unique solutions. The continued branch does not require division by an individual mass fraction.

The heavy rows after that solve have an isolated complex zero at the limiting mass parameters and \(d=\delta=0\), independently of \(t\), by the four-body local isolation argument of the transfer addendum. Choose a small heavy ball about \(Q_0\) with no heavy zeros on its boundary, small enough that the normal solves apply; that absence persists on the product chart, uniformly over the closed \(t\)-disc. Thus the heavy equations define a proper finite analytic projection to the parameter chart. Add the remaining \(w\)-relative row; its image is a closed analytic subset of the chart by the proper mapping theorem, still with finite fibres. This use of the heavy equations does not require their Jacobian to be invertible.

If a sequence of fixed positive-mass physical fibres has nonisolated solutions here, pull back that analytic image along \(t=\delta^2/d^2\). On the connected annulus \(\delta/\sqrt C<|d|<r_d\), the resulting analytic subset must be the entire annulus: otherwise its allowed gaps are discrete, and over each gap the remaining solution fibre is finite. In particular its image must contain the parameters of each sufficiently small fixed \(d_*\ne0\), with \(t\to0,\delta\to0\) along the sequence. By closedness it contains the limiting parameters at \(d=d_*,t=\delta=0\). This conclusion, derived by analytic continuation on the actual fixed-mass annulus, is distinct from varying the gap as if it were a mass parameter.

At those limiting parameters the two test positions have identical \(w\). The \(w\) mean and \(w\) relative equations imply that each satisfies \(F_w=0\) (the relative mutual term in this component is zero). Their force coordinates \(u_1,u_2\) obey \(a_0u_1+b_0u_2=0\), from the \(z\) mean row, and their difference \(u=u_2-u_1\) is nonzero since the two \(z\) coordinates differ by \(d_*\) and \(U\) is locally injective. In particular the shared \(w\) demands
\[
 \gamma(-b_0u)=\gamma(a_0u).
\]
If \(a_0\ne b_0\), the leading nonconstant Taylor term of \(\gamma\) makes the left minus right nonzero for every sufficiently small \(u\ne0\): the powers \((-b_0)^k\) and \(a_0^k\) differ. This includes \(a_0=0,1\). If \(a_0=b_0\) but \(\gamma\) is not even, the first odd term gives the same contradiction. Choose \(d_*\) small enough that all candidate points in the local charts satisfy this exclusion. Thus the nonisolated sequence is impossible in either case.

## A finite-jet sufficient condition and the remaining wall

For example, use \(F_w=h w+A_2z^2+B_2zw+C_3z^3+\cdots\). Since \(F_w=2V_z,\ F_z=2V_w\), the pure \(z^2\) coefficient of \(F_z\) is \(B_2/2\). Substitution into \(F_w(z,g(z))=0\) and inversion of \(u=U(z)\) give the coefficient of \(u^3\) in \(\gamma\) as
\[
 -\frac{C_3-2 A_2 B_2/h}{h^4}.
\]
A nonzero value already covers all pair-fraction limits at that site. Its vanishing does not imply evenness; a later odd coefficient also suffices. This yields a restricted-field test rather than a uniform low-order assertion.

For a fixed positive four-primary vector whose scalar sites all have non-even \(\gamma\), the transfer theorem therefore extends to a whole neighbourhood with a sufficiently small total light threshold: any bad sequence has some limiting primary and limiting mass fraction, and this local argument or the existing nonscalar charts exclude it. Without that hypothesis this argument still removes every unequal-fraction limit. The remaining equal-fraction/even-germ case is not known to produce a continuum, and a separate angular or global complex argument is needed. This does not address arbitrary large light masses.
