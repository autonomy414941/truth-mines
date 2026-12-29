# Characteristic gluing to subextremal Kerr event horizons

[Solution.lean](Solution.lean) proves the single claim in [Statement.lean](Statement.lean),
`subextremal_kerr_event_horizon_characteristic_gluing`.

Fix $k\ge 4$, an exterior Boyer–Lindquist sphere $(M_1,a_1,v_{K,1},r_1)$
with $0\le |a_1|\le M_1$ and $r_1>r_+(M_1,a_1)$, and a final spin ratio
$|\chi_f|<1$. There is a positive threshold $M_0$ such that **every**
$M_f\ge M_0$ admits a characteristic bridge to the Kerr horizon
$r=r_+(M_f,\chi_f M_f)$. The threshold may depend on all the fixed data,
including the initial ingoing time and $\chi_f$. The starting sphere may
lie in Minkowski, Schwarzschild or Kerr, including an extremal exterior.

This resolves the event-horizon case at each fixed subextremal spin ratio
of [Kehle–Unger, Conjecture 1, p. 7](https://arxiv.org/pdf/2304.08455#page=7).
Other target radii, a threshold uniform up to extremality, evolution
away from the characteristic hypersurface and generic weak cosmic
censorship are outside the claim.

## The transverse matching problem

[Kehle–Unger](https://arxiv.org/abs/2304.08455) treat very slow rotation.
[Czimek, Theorem A](https://arxiv.org/pdf/2610.35836#page=4) treats the
extremal horizon. At positive surface gravity the horizon equation fixes
the incoming second fundamental form from intrinsic data
([Remark 4.4](https://arxiv.org/pdf/2610.35836#page=19)).
The first transverse tensor must therefore be recovered together with
the second transverse data.

Write $b=a_f/r_+$. Then $\chi_f=2b/(1+b^2)$ and the unit-mass surface
gravity is $(1-b^2)/4>0$. The proof constructs a nonlinear family at this
fixed $b$, corrects two tensor defects simultaneously, and restores the
physical mass and horizon generator. [KerrHorizon](KerrHorizon.lean)
proves the vacuum, chart transition, Killing and surface-gravity identities
for the explicit metric.

Two factorizations keep the coordinate calculations short.
[KerrPolarVacuum](KerrPolarVacuum.lean) reuses the two numerators of
the radial and latitude derivatives of $g_{\varphi\varphi}$ in the
connection and its divergence. [CylindricalCollar](CylindricalCollar.lean)
writes the time, radial and azimuthal components of the second transverse
coefficient using quartics in $X=(1+b^2)/(1+b^2 z^2)$. Differentiating the
same polynomials gives the latitude entries of the Jacobian. The ten
independent metric components use one pairing of Jacobian columns,
carrying both derivatives along each ray.

## Two moments, one latitude system

The linearized controls give a coupled shear–lapse operator $Q$ and a
fourth-order shear operator $P$. The proof of invertibility has three steps.

1. **Separate the transport.** [ModeJet](ModeJet.lean) represents the
   normal derivatives of each mode by functions of latitude. The derivative
   of order $j$ carries rate $\lambda+j\kappa$. Products use finite
   convolutions and [ExpansionNormal](ExpansionNormal.lean) gives recurrences
   for inversion and exponentiation. [ExpansionCheck](ExpansionCheck.lean)
   reduces equality to a derivative-order bound and the three input columns.
   The fourth-order tensor is checked in its [meridional](MomentMeridian.lean),
   [mixed](MomentMixed.lean) and [azimuthal](MomentAzimuth.lean) components.
   The value and derivative coefficients are checked separately to bound
   the memory used by each exact kernel reduction.
2. **Prove injectivity.** [LatitudeSystem](LatitudeSystem.lean) eliminates
   the lapse from the first moment. Both moments now satisfy the same
   coupled fourth-order system, with $\delta=(1-b^2)/2$ for $Q$ and
   $\delta=1-b^2$ for $P$. Half-turn symmetry allows all $m\in2\mathbb Z$.
   Exchanging the two helicities and reversing $b$ reduces negative $m$
   to positive $m$. If $bm=0$, the four Euler factors give a bound of
   at least $24$ against coupling at most $6$. The common supremum
   therefore satisfies $M\le M/4$ ([LatitudeFour](LatitudeFour.lean)).
   For $m\ge2$ and $b\ne0$, let $f,g$ be the regular amplitudes after
   the [change of frame](LatitudePoles.lean). Put
   $F=(1-z)^{m+2}f$, $G=(1+z)^{m+2}g$ and

   $$c(z)=6(\delta+i b m)\exp\left(2z\,\frac{m b^2-i b\delta}{1+b^2}\right).$$

   The polar weights turn the two equations into

   $$F^{(4)}=-(1-z)^{m-2}c(z)g,\qquad
   G^{(4)}=-(1+z)^{m-2}c(-z)f.$$

   [LatitudePhase](LatitudePhase.lean) proves $b\,\operatorname{Im} c(z)>0$
   throughout $|z|\le1$ for the entire range $0\le\delta\le1-b^2$.
   In the derivative of the boundary form

   $$J=b\,\operatorname{Im}\left(F'''\overline G-F''\overline{G'}+F'\overline{G''}-F\overline{G'''}\right)$$

   all mixed derivatives cancel. Hence $J'=-A|g|^2-B|f|^2$ with
   $A,B>0$ on $(-1,1)$. Since $F$ and $G$ vanish through order three
   at opposite poles, $J(-1)=J(1)=0$. Monotonicity forces both
   amplitudes to vanish ([LatitudeRotation](LatitudeRotation.lean)).
   [LatitudeKernel](LatitudeKernel.lean) also recovers the vanishing lapse.
3. **Return to the sphere.** [ModeReduction](ModeReduction.lean) and
   [SubextremalTeukolskyKernel](SubextremalTeukolskyKernel.lean) combine
   injectivity with the Fredholm alternative for compact perturbations of
   the principal isomorphisms. The
   [compactness proof](SubextremalTeukolskyCompact.lean) uses
   $D=\Delta$, $A=1-D$ and $B=D(D+2)/2$. The defect $2B-A^2=4D-1$
   is lower order. Writing $C=2B-A^2$, the scalar remainders satisfy

   $$R_Q=B/2-AC/4,\qquad R_{P,2}=A R_Q-DB/2,\qquad R_{P,1}=R_{P,2}-2DB.$$

   This expresses all three in terms of the same lower-order maps.
   [FirstMomentEquiv](FirstMomentEquiv.lean) and
   [SecondMomentEquiv](SecondMomentEquiv.lean) give continuous linear
   equivalences at every natural Sobolev index.

Czimek's [Propositions 9.12–9.13](https://arxiv.org/pdf/2610.35836#page=54)
and [Theorem 9.15](https://arxiv.org/pdf/2610.35836#page=57) establish the
extremal fourth-order inverse. Here both inverses hold for each $|b|<1$.

## Constructing one bridge

1. [EntranceSetup](EntranceSetup.lean) fixes an upper bound on the inverse
   final mass and builds the expanding initial collar and connectors.
   The construction adapts the area junction, rotating shear and focusing
   tail in Czimek's [Lemma 5.2](https://arxiv.org/pdf/2610.35836#page=26),
   [Lemma 5.5](https://arxiv.org/pdf/2610.35836#page=30) and Section 6.
   [GeneralBackwardOptics](GeneralBackwardOptics.lean) allows prescribed
   terminal velocity.
2. [CentralExactControl](CentralExactControl.lean) matches torsion and the
   scalar optical budget. On each of the two charts, the
   [disk inverse](TorsionInverse.lean) supplies two derivative-gaining
   controls. Cutting them off leaves an annular error. Three compactly supported
   [quadratic gradients](AnnularTorsion.lean) correct it. Four further
   windows balance the scalar cost and potential, giving $2(2+3)+4=14$
   windows. [GlobalMomentAssembly](GlobalMomentAssembly.lean) combines these
   corrections for compatible covectors of either sign.
   [EarlyFullHistory](EarlyFullHistory.lean) realizes the vacuum jet.
3. [FinalAffineHistory](FinalAffineHistory.lean) and
   [NativePulseData](NativePulseData.lean) supply the actual nonlinear
   histories and incident variations in the horizon parameter.
   In [BlockCorrection](BlockCorrection.lean) the control derivative has
   diagonal blocks $Q_{s+2},P_s$ and zero upper-right block. The lower-left
   block can be any bounded map between the specified spaces. The inverse $L^{-1}$ of this
   triangular map makes $q\mapsto q-L^{-1}R(q)$ a contraction on a small
   closed ball ([ParametricCorrection](ParametricCorrection.lean),
   [CollarContraction](CollarContraction.lean)).
4. [TerminalCorrection](TerminalCorrection.lean) gives $\Delta K=0$ and
   a pure-trace residual $\Delta H-2\Delta w_1 K_0$ on both disks.
   [TerminalFullAngular](TerminalFullAngular.lean) recovers the missing
   trace from the normal Ricci equation. The mass is already fixed when
   [Solution](Solution.lean) chooses a positive neck parameter within the
   correction neighborhood.
5. [PositiveNeckJoin](PositiveNeckJoin.lean) matches all 19 coefficient
   functions on the overlap. [EntrancePhysical](EntrancePhysical.lean)
   and [UnitEndCollar](UnitEndCollar.lean) identify the two endpoint jets.
   [AssembledPhysical](AssembledPhysical.lean) uses positive coordinate
   changes and Kerr homothety to realize both on one physical bridge.

## Geometric content and regularity

The two stereographic disks cover the sphere. On their open neighborhoods
the $C^k$ Lorentzian metric is in double-null gauge, including
$(g^{-1})^{uu}=0$. Both $\mathrm{Ric}$ and $\nabla\mathrm{Ric}$ vanish
on the outgoing null hypersurface. The initial cut has the specified
angular embedding and positive radial velocity. The positive Jacobian
and negative mixed null product fix its normal orientation. The final
collar carries the physical Kerr Killing generator with its exact
normalization.

The lapse and angular metric are metric components. The first and second
derivatives determine the connection and curvature in the corresponding
null frames. Thus equality of ambient metric two-jets under the collar
maps identifies the induced sphere data
([Kehle–Unger, Definitions 2.1–2.5](https://arxiv.org/pdf/2304.08455#page=9)).
The initial Kerr side supplies a transverse null segment with compatible
corner data at the matched order. One may choose larger $k$ for a
regularity reserve. Higher-order compatibility and subsequent vacuum
evolution require separate arguments, as in
[Luk, Theorem 1](https://arxiv.org/pdf/1107.0898#page=2) and
[Czimek, Section 12.4](https://arxiv.org/pdf/2610.35836#page=69).

[SphereCharts](SphereCharts.lean) and [SphereCompletion](SphereCompletion.lean)
use rotation derivatives and Hilbert completion on the two-chart sphere.
Their analytic inputs are Mathlib's `UniformSpace.Completion`,
Lax–Milgram theorem and compact Fredholm alternative.
The coordinate calculations reuse the stereographic and curvature
calculus of `TruthMines.Results.BlackHoleUniqueness`.
