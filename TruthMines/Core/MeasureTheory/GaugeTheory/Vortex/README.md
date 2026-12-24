# Strong-coupling center-vortex condensation

Import `TruthMines.Core.MeasureTheory.GaugeTheory.Vortex.Thermodynamic`.
The coupling is the one in the existing normalized four-dimensional
`SU(2)` Wilson action. We work directly with the product Haar integral on
positively oriented links and the canonical center-twisted partition. There
is no Ising surrogate or assumption about decay of that partition.

Let `A = L d · L 0` be the area normal to a coclosed stack and `S` the
product of the periods in the other two directions. If `Z⁻` is the
partition function with this stack twisted by the nontrivial center element,
the normalized odd electric sector is `F = (1 − Z⁻/Z)/2`. Write
`q = exp(2β) − 1` and `ρ = 576 q`. For every positive choice of the
periods and every `β ≥ 0`:

* [`electricFlux_strongCoupling_area`](ElectricArea.lean) proves
  `2F ≤ S · 24^(2(A−1)) · q^A`. The simplified bound `2F ≤ S ρ^A`
  applies to any translated winding-coordinate representative. For even
  separation period reflection positivity also gives `F ≥ 0`.
* [`wilsonRectangle_strongCoupling`](WilsonArea.lean) transfers this to a
  single normalized fundamental rectangle at any basepoint. If the winding
  and separation periods are `2H, 2M`, it applies to every `I ≤ H, J ≤ M`.
  At half-period dimensions the particularly simple bound is
  `|W(H,M)|⁴ ≤ 32 S ρ^A`.
* [`electricFlux_tendsto_zero` and `halfRectangle_eventually_area`](Thermodynamic.lean)
  give a genuine thermodynamic statement for arbitrary growing anisotropic
  normal areas with polynomially bounded transverse areas. In the explicit
  strip `0 ≤ β < log(577/576)/2`, the even-separation electric sector tends
  to zero. With both normal periods even, for each `ρ < η < 1`, eventually
  `|W(H,M)|⁴ ≤ η^A` and `η^A → 0`. These are macroscopic half-torus
  rectangles, not an assertion about an order of limits defining the exact
  static string tension.

## Argument

Shift the half-trace in each Wilson factor by one: the active plaquette
weight is `exp(β(1+t))−1 ∈ [0,q]`, for either sign of the trace. Ordinary
and twisted densities have the same positive overall normalization.
Deleting a prescribed set of active faces proves a cylinder bound `q^k`
without assigning independent plaquette holonomies. In each occupied
link-connected component that misses a translated stack, choose an actual
link coboundary moving the twist there. Distinct components have disjoint
link sets, so these choices glue; Haar invariance makes the two occupied
weights equal term by term. A component for which this is impossible meets
every translated stack. It has at least `A` faces and contains a root on
the canonical stack. Inserting successive two-edge excursions yields a
closed tour of length exactly `2(A−1)` through exactly `A` occupied
faces. Each face has at most 24 neighbors, also on thin tori. Summing the
cylinder estimates proves the flux bound.

## Scope and sources

G. Münster, [*High-temperature expansions for the free energy of vortices
and the string tension in lattice gauge theories*](https://doi.org/10.1016/0550-3213(81)90153-X),
Nucl. Phys. B **180** (1981), 23–60, proves the classical strong-coupling
vortex area behavior by cluster expansion and identifies its asymptotic
coefficient. We prove a one-sided quantitative envelope, not that
identification or the series. L. Eriksson,
[*Exact All-Coupling ’t Hooft Center-Vortex Free-Energy Bounds …*](https://airr.science/papers/ARR-2026-50TWRE67AJ9H78SM/),
Theorem 4.1(2), reports a stronger paper bound for the fundamental-adjoint
action; its Remark 6.1 describes the accompanying Lean arithmetic
certificates. Our bound is weaker numerically and restricted to the pure
Wilson action; its full Haar-integral proof is checked in Lean. No
mathematical novelty, weak-coupling result, precise string tension, or
continuum mass gap is claimed.

For the loop comparison see [the static-charge package](../StaticCharge/README.md)
(Tomboulis–Yaffe, Commun. Math. Phys. **100** (1985), Appendix I.C).
The separate [direct strong-coupling Wilson loop theorem](../../../../YangMills4DPlaquetteCorrelationLength/InfiniteTransfer/AreaLaw.md)
has a wider temperature range for the ordinary loop, but does not bound the
center-twisted partition function.
