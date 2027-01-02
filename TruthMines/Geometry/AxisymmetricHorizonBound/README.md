# A square identity for the horizon inequality with negative cosmological constant

**Result.** In the regular area gauge of an axisymmetric two-sphere, the marginally outer trapped surface (MOTS) stability operator with a positive supersolution gives

    4 J² + q² ≤ a² [(1 − Λ a)(1 − Λ a/3) − 2 Λ q/3],                        (1)

where a = Area/(4π), q = Q_E² + Q_B² and J includes the electromagnetic contribution. The cosmological constant Λ is any real number. In particular, for **negative** Λ the bound follows from the pointwise supersolution inequality (3) with both charges present. There are no stationarity, analyticity, existence of an extremal reference solution or field-size conditions. The proof is a local identity and one integration on the meridian.

## Scope and comparison with prior work

The Lean theorem `TruthMines.Geometry.AxisymmetricHorizonBound.area_angular_momentum_charge` in [Theorem.lean](Theorem.lean) proves (1) from the **MOTS stability operator in area coordinates**. Its [statement](Statement.lean) quantifies over all regular coefficients satisfying the pole and centering conditions below and admitting a positive supersolution of (3). The geometric reduction to these data and the sharpness examples are provided here on paper. The theorem does not classify equality cases or require a spacetime realization of the coefficients.

* For Λ ≥ 0, M. E. Gabach Clément, J. L. Jaramillo and M. Reiris, [arXiv:1207.6761](https://arxiv.org/abs/1207.6761), Theorem 1.1, prove the Λ-independent bound 4J² + q² ≤ a². For Λ > 0, E. T. Bryden and M. A. Khuri, [arXiv:1611.10287](https://arxiv.org/abs/1611.10287), Theorem 1.1, (1.11), prove the full bound (1) for stable axisymmetric apparent horizons. Both papers also treat rigidity. We claim no new bound for Λ ≥ 0.
* For Λ < 0, J. Hennig, [arXiv:1402.5198](https://arxiv.org/abs/1402.5198), proves (24) for Kerr–Newman–AdS and proposes a general inequality on pp. 7–8. His Theorem 1, (29), gives equality for four-dimensional stationary axisymmetric degenerate black holes with a spherical horizon and an electrovacuum neighborhood. His λ equals −Λ/3.
* The advance here is the negative Λ inequality with rotation and both charges for the full class of data satisfying (3). Neither stationarity nor degeneracy is assumed. The square identity (4) retains the cosmological term as an exact derivative for both signs. Simply dropping a negative Λ from (3) would strengthen the hypothesis. S. Dain and M. E. Gabach-Clement, [arXiv:1710.04457](https://arxiv.org/abs/1710.04457), §4.4 (204) and the open problem “Quasilocal estimate with negative Λ”, identify this sign as the missing case.
* In the smooth stationary vacuum question the inputs are the same cut stability equation and area coordinate as for a rotating degenerate horizon. At Λ = q = 0, (1) is the familiar individual area–angular momentum bound. Such component estimates are used in nonexistence arguments for several stationary black holes, see Dain and Gabach-Clement §4.5. This inequality alone gives no general multi-component exclusion.

## Exact data in the formal statement

Write s = −cos θ in the invariant area coordinate, with φ of period 2π. Write X for the squared norm of the axial Killing vector. Diagonalizing the meridian and using s as above gives

    γ = a² ds²/X + X dφ²,        dA = a ds dφ,      K = −X''/(2a²).
    X > 0 on (−1,1),   X(±1) = 0,   X'(−1) = 2a,   X'(1) = −2a.

Indeed in meridian arclength the circle radius is √X, its first derivative is X'/(2a), and the curvature is minus its second derivative divided by the radius. This also gives the pole conditions. An invariant normal connection one-form has the form P ds + X H dφ with regular P,H, since in smooth polar coordinates the invariant radial and angular covectors have factors r and r². Use electric and magnetic potentials E,B in the notation E=ψ, B=χ of Gabach Clément–Jaramillo–Reiris (15)–(20). The squares of the normal fields sum to (E'²+B'²)/a². Their centered constants and the total angular momentum are

    (E,B)(±1) = ±(Q_E,Q_B),        4J = ∫[−a X H + E B' − B E'] ds.          (2)

In particular (16) and (18) of that reference give the gravitational integrand −a X H by the change from θ to s. Reversing a simultaneous sign convention for J is immaterial. An additive shift of a potential in (2) cannot simply be ignored without centering.

The input is the invariant stability operator, multiplied by a², acting on a positive function u. With primes denoting s derivatives it is

    L u = −(X u')' + 2 X P u'
           + [(X P)' − X P² − a² X H² − X''/2 − Λ a² − E'² − B'²] u ≥ 0.     (3)

This is the coordinate operator itself, not a lower bound for a functional evaluated on any special test function. See Bryden–Khuri (1.9)–(1.10) with their connection convention, and (3.1)–(3.6) for the focusing terms. In fact Δu = (X u')'/a² and the divergence and squared norm of the normal connection are (X P)'/a² and X P²/a² + X H². The discarded shear and non-electromagnetic terms are nonnegative under the charged dominant energy condition. None of this discards the cosmological term. A nonnegative principal eigenvalue gives the positive supersolution. For full invariant data one can average the supersolution over the rotations.

Even if only the metric, the angular connection component and the two normal field components are invariant, divide the unreduced stability inequality by the positive supersolution first. The gradient terms combine as minus the divergence and minus the squared norm of d log u minus the connection. Rotation averaging commutes with divergence, and averaging the square dominates the square of the average. Use the exponential of the averaged logarithm and the averaged connection. This gives (3) with the same X,H,E,B. Smooth invariant data at both poles are smooth in s up to each endpoint. The sign of H need only match the convention in (2), since it appears squared in (3).

The Lean claim starts with (2)–(3) in this area gauge, including the two axis conditions and regularity through the poles. It concerns all such data even if one does not require an ambient spacetime realization. The coordinate reduction from spacetime geometry above is supplied on paper. No gap functional, minimizing configuration or inequality for special probes is an input.

## Proof by a pointwise identity

Write z=E+iB, Q=Q_E+i Q_B, q=|Q|², r=u'/u−P, h=−a H and j=Xh+Im(conj(z) z'). Then

    R = (Lu)/u = −X''/2 − (Xr)' − X(r²+h²) − Λa² − |z'|² ≥ 0.

For every real k use F=1+k²s², w=(1−iks)z. Put

    G = −F(X'/2+Xr) + k² s X + k² s |z|² − 2 Re(conj(Q) w)
        − Λ a² (s+k² s³/3) + s q.

Direct differentiation yields

    G' − 2k j = F R + |w'−Q|²
                + X F [(r−k²s/F)² + (h−k/F)²].                                  (4)

For the electromagnetic part use
|w'|² = F |z'|² − 2k Im(conj(z) z') + (k²s |z|²)'.
For the remaining squares use (k²s)²+k²=k²F and F'=2k²s. There is no division by X, at the poles or elsewhere. Equivalently the last two squares, including their factor F, sum to (r−ks h)²+(h+ks r−k)². The proof uses only the sign of the right hand side.

Both endpoints contribute. The terms containing X vanish there. The X' term contributes 2a(1+k²) to G(1)−G(−1), and w(1)−w(−1)=2Q. Thus, with

    A₀ = a − Λ a² − q,       B₀ = a − Λ a²/3 + q,

integrating (4) gives

    2(A₀ − 4kJ + k² B₀) = ∫ [F R + |w'−Q|²
                                 + X F ((r−k²s/F)²+(h−k/F)²)] ds ≥ 0.         (5)

In particular A₀ ≥ 0 and 3B₀ = A₀ + 2a + 4q > 0. Choose k=2J/B₀, obtaining 4J² ≤ A₀ B₀, exactly (1). No sign of Λ has been used.

## Calibration

For a=1, Λ=0, Q=0, X=2(1−s²)/(1+s²), P=0, H=−1/(1+s²), u=√(1+s²), one has Lu=0, j=2(1−s²)/(1+s²)², J=1/2. Both rotational squares in (4) vanish at k=1. This is the extreme Kerr sphere with one orientation. The s term in the change from z to w is necessary. Constant z' alone does not usually attain equality when J and q are both nonzero.

The identity is also sharp with negative Λ and with rotation and charges all present. For any a>0, Λ<0 and 0≤q≤a−Λa² choose |Q|²=q and take k of either sign with k²=A₀/B₀. Put

    F=1+k²s²,      u=√F,         P=0,       H=−k/(a F),
    z=Q (s−ik)/(1−iks),
    F X=(1−s²)[a(1+k²)−Λa² k²(1−s²)/3].

These are regular sphere data. With Y=F X, Lu=0 is equivalent to

    F Y'' − 2k²s Y' + 2k² Y = −2Λ a² F² − 2q(1+k²)²,

as |z'|²=q(1+k²)²/F². Substitution of the polynomial Y works by k² B₀=A₀. Thus all the squares and R vanish. By nonnegativity of the quadratic in (5) for every parameter, this k is its minimizer and (1) is an equality. These checks explain sharpness in the reduced model. Only the universal inequality (1) is a formal claim.

## Files and verification

- [Statement.lean](Statement.lean): `module` specification defining `Sphere`, `jacobi`, `Stable`, `momentum`, and `Claim.area_angular_momentum_charge`.
- [Proof/Squares.lean](Proof/Squares.lean): `module` proof establishing the local square identity (`rate_bound`), Jacobi reduction (`reduce_jacobi`), and derivative identities (`flux_derivative`, `trace_derivative`).
- [Proof/Meridian.lean](Proof/Meridian.lean): `module` proof integrating along the meridian (`integrate_meridian`), evaluating the pole jump (`jump`), optimizing the parameter (`minimize`), and proving `area_angular_momentum_charge_proof`.
- [Theorem.lean](Theorem.lean): `module` gateway proving `area_angular_momentum_charge : Claim.area_angular_momentum_charge`.
- Landmark record: [landmarks/axisymmetric-horizon-bound.json](../../../landmarks/axisymmetric-horizon-bound.json).

To build and verify this concept from the repository root:

```bash
lake build TruthMines.Geometry.AxisymmetricHorizonBound.Theorem
python3 tools/verify_lean.py --compiled --require-compiled \
  TruthMines/Geometry/AxisymmetricHorizonBound/Statement.lean \
  TruthMines/Geometry/AxisymmetricHorizonBound/Theorem.lean \
  TruthMines/Geometry/AxisymmetricHorizonBound/Proof/Squares.lean \
  TruthMines/Geometry/AxisymmetricHorizonBound/Proof/Meridian.lean
python3 tools/check_concepts.py
```
