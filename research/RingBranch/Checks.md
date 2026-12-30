# Comparisons, failure tests and exact computations

## Relation to earlier work

* [Emparan, Harmark, Niarchos and Obers §3.3, especially (3.25)–(3.27)](https://arxiv.org/abs/0912.2352)
  describe saturation of the one-rotation bound using helical rings
  in the blackfold approximation. This is a direct precedent for the
  symmetry count. Here one deforms exact subextremal doubly spinning
  Pomeransky–Sen'kov metrics at fixed rational horizon slope and
  solves the full vacuum equations. No identification of the new
  local curves with thin blackfold configurations is assumed.
* For the role of stationary zero modes in bifurcation see
  [Dias, Figueras, Monteiro and Santos §§2–3](https://arxiv.org/abs/1006.1904).
  For regular elliptic boundary conditions and gauges see
  [Adam, Kitchen and Wiseman](https://arxiv.org/abs/1105.6347)
  and [Dias, Santos and Way §V](https://arxiv.org/abs/1510.02804).
  The proof here uses the positive adjoint of a background Killing
  operator in a stationary Einstein pairing. No exclusion of
  Ricci solitons or convergence assumption on a numerical method
  enters the argument. The bifurcation step is the ordinary
  simple-eigenvalue argument, spelled out in [Branch §2](Branch.md).
* [Hollands–Yazadjiev](https://arxiv.org/abs/0707.2775) and
  [Lucietti–Tomlinson §§2–3](https://arxiv.org/abs/2008.12761)
  give the two-rotation reduction and rod data used for the
  invariant character. The comparison metrics and angular momenta
  are from [Chen–Hong–Teo §§3–4, App. B](https://arxiv.org/abs/1108.1849).
  The positivity argument concerns the derivative of the harmonic
  map in the open Weyl half-plane. Once the new metrics have only
  one rotation the hypotheses for this two-rotation reduction are
  no longer present.
* [RingPerturbations, tests](../RingPerturbations/Tests.md) and
  [RingThreshold, checks](../RingThreshold/Checks.md) describe the
  geometric and spectral inputs and additional comparisons. The
  construction neither assumes nor establishes any general theorem
  excluding stationary trapping, or the existence of a rotation in
  a smooth exterior without symmetries prescribed.

## Checks against possible false inferences

1. **A linear mode alone.** Two real phases, higher resonant harmonics
   or an invariant zero mode could all change the nonlinear solvability
   conditions. The reflection, lowest oscillator and mean argument
   are separate requirements. Only the first crossing in the stated
   large-character regime is used. In particular no nonlinear conclusion
   in the region of negative angular inverse follows here.
2. **Loss of coercivity at infinity.** On the full flat cylindrical
   end a cut-off constant $dt$ on a log interval of length tending to
   infinity violates the first estimate of Fredholm (1) without
   reversal. A fixed constant spatial covector would also be a
   problem if the surviving rotation had a zero weight. Both
   restrictions are used.
3. **Artificial boundary constraints.** The gauge field in the Bianchi
   test is an arbitrary covector in the imposed symmetry class,
   including the time component. There is no Dirichlet boundary on
   the disc. The conjugate test on the complex disc includes a
   reflection. The comparison family is allowed to have a varying
   finite cone angle and varying horizon velocities, so its tangent
   is used on the base, outside the fixed polar Banach space.
4. **Critical parameters.** Neither mass and spins as local coordinates
   on the balanced family nor a nonzero thermodynamic Hessian is used.
   In particular a failure of the charge map on a thin/fat transition
   would not suffice to invalidate the differentiated boundary argument.
5. **Extra symmetries.** Infinitesimal failure of an old rotation to
   extend does not by itself bound the number of nearby Killing fields.
   The finite-dimensional jet argument works even if a sequence of
   additional Killing fields has no differentiable parametrization.

## Reproducing the finite checks

Use Python 3 with SymPy. Run the following in this directory.

    python3 -E -B -O cancellation.py
    python3 -E -B -O check.py

The first performs exact division in the integer polynomial ring in
$x,y,\mu,\nu,\lambda$. In CHT (3.1) clear the denominators of the
three angular entries. In the notation of the script suppress the
factors $-2,+2,-2L\sqrt{bS}$ at unit scale, where here the script's
$L=a+b$, $S=(t-a)(1-ta)$ and $t$ is the third shape parameter.
The remaining denominators before cancellation are respectively
$$
  abdf(x-y)^2(1-t)g\,H(x,y)H(y,x),\quad
  abdf(x-y)^2 H(x,y)H(y,x),\quad
  df(x-y)H(x,y)H(y,x)
$$
with $(f,g,e)=(\Phi,\Psi,\Xi)$ in (3.4), $d=1-ab$.
The divisions by $H(y,x)$ together with the indicated axial factors
give nonzero quotients of 2736, 334 and 80 terms. The time-angle
components already have their axial factors by (3.2).

The second checks the tangent norm, the two orbit-invariant Jacobian
evaluations and all determinant signs in [Mean §1](Mean.md). Here
is an alternative short certificate, also matched to the determinants
exactly in the script. Put $s=a+b$, $u=1+ab$, $n=ab$, $d=1-ab$ and
$$
 \begin{aligned}
 P &=s^5 u+(9u^2-8n)s^4+(11u^3-8nu)s^3+(3u^4-16nu^2)s^2\\
   &\qquad +(24su^3+8u^4)n-128n^2u(2s+u),\\
 Q &=u^2+su-8n,\qquad
 W=b(1-a^2)^2+a(1-ab)^2+a(a-b)^2.
 \end{aligned}
$$
The determinants in their stated orders in Mean are
$$
 \frac{(1+a^2)^2 P}{2a^2 b(a^2-1)^2(a-b)(a+b)(b^2-1) Q},
 \qquad
 \frac{2d W}{ab(a^2-1)(a-b)(a^2+1)(b^2-1)} .
$$
For $P$ use its concavity as a quadratic in $n$ with $s,u$ fixed.
Its values at $0,s^2/4$ are positive since $u>s>0$, and
$0<n<s^2/4$. Also $Q=(u-s)(u+2s)+2(a-b)^2$.

From the repository root run

    lake env lean research/RingBranch/Bifurcation.lean

[Bifurcation.lean](Bifurcation.lean) proves the polynomial chord
identity with its remainder, positivity of $P,Q,W$, the cone sign,
a two-component linear implication in the base recovery, a jet
estimate and a scalar transversality implication. It does not
verify the differential reduction, PDE arguments or geometric claims.
