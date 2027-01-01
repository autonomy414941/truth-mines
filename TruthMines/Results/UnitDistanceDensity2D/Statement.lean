module

public import TruthMines.Core.Geometry.EuclideanPeriodization
public import TruthMines.Core.Analysis.BesselKernels

/-!
# Statements for Planar Unit-Distance-Avoiding Density and Hadwiger–Nelson

Declares the planar Euclidean unit-distance-avoiding density vocabulary (`Space2`,
`centeredSquare`, `IsUnitDistanceAvoiding`, `squareDensityAt`, `upperSquareDensity`,
`unitDistanceDensitySet`, `unitDistanceSupremeDensity`, `besselJ`), the Ambrus–congruence +
Boolean-cut dual certificate vocabulary (`CongruenceTerm`, `PlanarBooleanCut`,
`PlanarBooleanCut.response`, `AmbrusBooleanCert`, `AmbrusBooleanCert.profile`), and the settled
reduction and certified bound claims for `m₁(ℝ²)`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity2D

/-- Two-dimensional Euclidean space `ℝ²` equipped with the `L²` norm. -/
abbrev Space2 : Type := TruthMines.Core.Geometry.EuclideanPeriodization.Space 2

/-- The closed centered square `[-L / 2, L / 2]²` of side length `L` in `ℝ²`. -/
abbrev centeredSquare (L : ℝ) : Set Space2 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.centeredCube 2 L

/-- A subset `A ⊆ ℝ²` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set Space2) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsUnitDistanceAvoiding A

/-- Normalized area fraction of `A` inside the centered square `[-L / 2, L / 2]²`. -/
noncomputable abbrev squareDensityAt (A : Set Space2) (L : ℝ) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt A L

/-- Centered-square upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]²) / L²`. -/
noncomputable abbrev upperSquareDensity (A : Set Space2) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity A

/-- The set of centered-square upper densities of all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ²`. -/
abbrev unitDistanceDensitySet : Set ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceDensitySet 2

/-- The supreme centered-square upper density `m₁(ℝ²)` over all Lebesgue-measurable
unit-distance-avoiding sets `A ⊆ ℝ²`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceSupremeDensity 2

/-- Integer-order Bessel function of the first kind `J_n(x)` defined by Bessel's integral. -/
noncomputable abbrev besselJ (n : ℕ) (x : ℝ) : ℝ :=
  TruthMines.Core.Analysis.BesselKernels.besselJ n x

/-- A congruence relation term `(I, J, weight)` on an `N`-point planar configuration. -/
structure CongruenceTerm (N : ℕ) where
  arity : ℕ
  idxI : Fin arity → Fin N
  idxJ : Fin arity → Fin N
  weight : ℝ

/-- An external integer-coefficient planar Boolean quadric cut `S_b (S_b - 1) ≥ 0`. -/
structure PlanarBooleanCut where
  arity : ℕ
  pts : Fin arity → Space2
  b : Fin arity → ℤ
  weight : ℝ
  weight_nonneg : 0 ≤ weight

/-- Radial Bessel `J₀` response `G_b(t) = ∑_i b_i(b_i - 1) + ∑_{i ≠ j} b_i b_j J₀(‖p_j - p_i‖ t)`
of a planar Boolean quadric cut. -/
noncomputable def PlanarBooleanCut.response (C : PlanarBooleanCut) (t : ℝ) : ℝ :=
  (∑ i : Fin C.arity, ((C.b i : ℝ) * ((C.b i : ℝ) - 1))) +
    ∑ i : Fin C.arity, ∑ j : Fin C.arity,
      if i = j then 0 else (C.b i : ℝ) * (C.b j : ℝ) * besselJ 0 (‖C.pts j - C.pts i‖ * t)

/-- **Ambrus–Congruence + Boolean-Cut Dual Certificate for `m₁(ℝ²)`**:
Bundles a finite `N`-point planar configuration `pts`, linear weights `lam`, pair weights `u`,
congruence correction terms `congs`, unit-distance Fourier multiplier `psi0`, external integer
Boolean quadric cuts `cuts`, and target density bound `bound`. -/
structure AmbrusBooleanCert where
  N : ℕ
  pts : Fin N → Space2
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  psi0 : ℝ
  lam : Fin N → ℝ
  u : Fin N → Fin N → ℝ
  congs : List (CongruenceTerm N)
  cuts : List PlanarBooleanCut
  congs_valid : ∀ c ∈ congs, ∀ a b : Fin c.arity,
    ‖pts (c.idxI a) - pts (c.idxI b)‖ ^ 2 = ‖pts (c.idxJ a) - pts (c.idxJ b)‖ ^ 2
  indep_nonneg : ∀ x : Fin N → Bool,
    (∀ i j : Fin N, x i = true → x j = true → ‖pts j - pts i‖ ^ 2 ≠ 1) →
    0 ≤ bound +
      (∑ i : Fin N, if x i then lam i else 0) +
      (∑ i : Fin N, ∑ j : Fin N, if x i && x j then u i j else 0) +
      (congs.map fun c =>
        c.weight *
          ((∏ a : Fin c.arity, if x (c.idxI a) then (1 : ℝ) else 0) -
           (∏ a : Fin c.arity, if x (c.idxJ a) then (1 : ℝ) else 0))).sum

/-- Radial Bessel `J₀` spectral dual profile `Φ(t)` of an `AmbrusBooleanCert`:
`Φ(t) = psi0 * J₀(t) - ∑_i lam_i - ∑_{i, j} u_{ij} J₀(‖p_j - p_i‖ t) - ∑_C w_C G_C(t)`. -/
noncomputable def AmbrusBooleanCert.profile (cert : AmbrusBooleanCert) (t : ℝ) : ℝ :=
  cert.psi0 * besselJ 0 t -
    (∑ i : Fin cert.N, cert.lam i) -
    (∑ i : Fin cert.N, ∑ j : Fin cert.N, cert.u i j * besselJ 0 (‖cert.pts j - cert.pts i‖ * t)) -
    (cert.cuts.map fun C => C.weight * C.response t).sum

/-- **Falconer's Measurable Hadwiger–Nelson Density-to-Coloring Lower Bound**:
Every finite cover of `ℝ²` by `k` Lebesgue-measurable unit-distance-avoiding sets satisfies
`1 ≤ (k : ℝ) * m₁(ℝ²)`. -/
def FalconerMeasurableChromaticDensityBound : Prop :=
  ∀ (k : ℕ) (C : Fin k → Set Space2),
    (∀ i : Fin k, MeasureTheory.NullMeasurableSet (C i) MeasureTheory.volume) →
    (∀ i : Fin k, IsUnitDistanceAvoiding (C i)) →
    (⋃ i : Fin k, C i) = Set.univ →
    (1 : ℝ) ≤ (k : ℝ) * unitDistanceSupremeDensity

/-- **Non-Weakening `O(2) ⋉ 𝕋²` Congruence + Boolean-Cut Spectral Dual Reduction for `m₁(ℝ²)`**:
Any finite planar point configuration, off-unit pair weights, congruent subset corrections, and
external integer Boolean quadric cuts whose independent-set polynomial is nonnegative and whose
Bessel `J₀` Fourier profile satisfies `1 ≤ Φ(t)` for all `t ≥ 0` bounds `m₁(ℝ²) ≤ B`. -/
def PlanarUnitDistanceAmbrusBooleanDualReduction : Prop :=
  ∀ (cert : AmbrusBooleanCert),
    (∀ t : ℝ, 0 ≤ t → 1 ≤ cert.profile t) →
    unitDistanceSupremeDensity ≤ cert.bound

/-- **Certified Planar Unit-Distance-Avoiding Density Bound `m₁(ℝ²) ≤ 3044 / 12500 = 0.24352`**:
The supreme centered-square upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ²` satisfies `m₁(ℝ²) ≤ 3044 / 12500 = 761 / 3125 = 0.24352`
(`< 267758145789 / 1099511627776 ≈ 0.243524615`), strictly improving Sergi Galán's October 2026
published certificate. -/
def UnitDistanceDensity2DBound3044Div12500 : Prop :=
  unitDistanceSupremeDensity ≤ 3044 / 12500

end TruthMines.UnitDistanceDensity2D

namespace TruthMines.Results.UnitDistanceDensity2D

/-- Claim asserting `FalconerMeasurableChromaticDensityBound`. -/
def Claim.falconerMeasurableChromaticDensityBound_proved : Prop :=
  TruthMines.UnitDistanceDensity2D.FalconerMeasurableChromaticDensityBound

/-- Claim asserting `PlanarUnitDistanceAmbrusBooleanDualReduction`. -/
def Claim.planarUnitDistanceAmbrusBooleanDualReduction_proved : Prop :=
  TruthMines.UnitDistanceDensity2D.PlanarUnitDistanceAmbrusBooleanDualReduction

/-- Claim asserting `UnitDistanceDensity2DBound3044Div12500`. -/
def Claim.unitDistanceDensity2DBound3044Div12500_proved : Prop :=
  TruthMines.UnitDistanceDensity2D.UnitDistanceDensity2DBound3044Div12500

end TruthMines.Results.UnitDistanceDensity2D
