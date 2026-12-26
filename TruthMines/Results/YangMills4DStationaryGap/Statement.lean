/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TruthMines.Core.MeasureTheory.GaugeTheory.InfiniteLattice
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNHaar

/-!
# Result Statement: Small-Curvature Action Gap and Dislocation Rigidity for 4D `SU(2)` Lattice Yang–Mills on `ℤ⁴`

Formalizes the infinite-volume 4D `SU(2)` Wilson lattice gauge action functional
`wilsonDefectActionZ4` on `ℤ⁴` (`SiteZ4 := Fin 4 → ℤ`), its manifold-intrinsic compactly
supported first-variation stationarity predicate `IsStationaryWilsonZ4`, and the quantitative
small-curvature vacuum rigidity and action-gap theorem (`Claim.smallCurvatureStationaryActionGapSU2`)
separating the pure-gauge vacuum both from Pugh–Teper's 1-loop asymptotic-freedom entropy
threshold `12 * π^2 / 11 ≈ 10.76684` and from the sharp discrete center-flip dislocation saddle at
action `12`.

## Background and Literature Context
- **K. G. Wilson**, *Confinement of quarks*, Phys. Rev. D **10**, 2445–2459 (1974).
- **M. Lüscher**, *Topology of lattice gauge fields*, Commun. Math. Phys. **85**, 39–48 (1982).
- **D. J. R. Pugh and M. Teper**, *Topological dislocations in the continuum limit of SU(2) lattice
  gauge theory*, Phys. Lett. B **224**, 159–165 (1989); **M. Göckeler et al.**, Phys. Lett. B
  **233**, 192–196 (1989); **M. García Pérez, A. González-Arroyo, and J. Snippe**, Nucl. Phys. B
  **413**, 535–552 (1994): compare the Wilson defect action `S_def(U) = ∑_p (1 - Re tr(U_p) / 2)`
  of localized 4D `SU(2)` lattice saddles and dislocations against the 1-loop asymptotic-freedom
  translational entropy threshold `(4 * 3 * π^2) / 11 = 12 * π^2 / 11 ≈ 10.76684` (`β ~ (11 / (3 π^2)) log(a⁻¹)`).
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory

/-- Positively oriented elementary plaquettes `(x, μ, ν)` on `ℤ⁴` with `0 ≤ μ < ν < 4`,
matching `TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D` in infinite volume. -/
abbrev PlaquetteZ4 : Type :=
  { p : SiteZ4 × Fin 4 × Fin 4 // p.2.1 < p.2.2 }

/-- Oriented plaquette holonomy
`U_p = U(x, μ) * U(x + e_μ, ν) * U(x + e_ν, μ)⁻¹ * U(x, ν)⁻¹` on `ℤ⁴`,
matching `TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy`. -/
def plaquetteHolonomyZ4 {G : Type*} [Group G] (U : LinkField G) (p : PlaquetteZ4) : G :=
  U (p.1.1, p.1.2.1) * U (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) *
    (U (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1))⁻¹ * (U (p.1.1, p.1.2.2))⁻¹

/-- Normalized elementary Wilson plaquette defect `1 - Re(tr U_p) / N ∈ [0, 2]` on `ℤ⁴`,
matching the summand of `TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction`. -/
noncomputable def plaquetteDefectZ4 {N : ℕ} (U : LinkField (SUN N)) (p : PlaquetteZ4) : ℝ :=
  1 - (plaquetteHolonomyZ4 U p).1.trace.re / (N : ℝ)

/-- Finite total Wilson defect action condition on `ℤ⁴`. -/
def HasFiniteWilsonActionZ4 {N : ℕ} (U : LinkField (SUN N)) : Prop :=
  Summable (plaquetteDefectZ4 U)

/-- Infinite-volume unscaled 4D Wilson defect action `S_def(U) = ∑'_{p ∈ P(ℤ⁴)} (1 - Re(tr U_p)/N)`. -/
noncomputable def wilsonDefectActionZ4 {N : ℕ} (U : LinkField (SUN N)) : ℝ :=
  ∑' p : PlaquetteZ4, plaquetteDefectZ4 U p

/-- Global pure-gauge equivalence to the trivial vacuum link configuration `1` on `ℤ⁴`
under `TruthMines.Core.MeasureTheory.GaugeTheory.gaugeTransformZ4`. -/
def IsPureGaugeZ4 {G : Type*} [Group G] (U : LinkField G) : Prop :=
  ∃ g : SiteZ4 → G, U = gaugeTransformZ4 g (fun _ => 1)

/-- Manifold-intrinsic first-variation stationarity for the 4D Wilson defect action on `ℤ⁴`:
`U` has summable plaquette defect and `t ↦ wilsonDefectActionZ4 (γ t)` has zero derivative at
`t = 0` along every finitely-supported `SUN N`-valued curve `γ` through `U` whose matrix entries
are differentiable at `t = 0`. -/
def IsStationaryWilsonZ4 {N : ℕ} (U : LinkField (SUN N)) : Prop :=
  HasFiniteWilsonActionZ4 U ∧
    ∀ γ : ℝ → LinkField (SUN N),
      γ 0 = U →
      (∃ S : Finset LinkZ4, ∀ (t : ℝ) (e : LinkZ4), e ∉ S → γ t e = U e) →
      (∀ (e : LinkZ4) (i j : Fin N), DifferentiableAt ℝ (fun t : ℝ => (γ t e).1 i j) 0) →
      HasDerivAt (fun t : ℝ => wilsonDefectActionZ4 (γ t)) 0 0

/-- **Small-Curvature Action Gap and Dislocation Rigidity for 4D `SU(2)` Lattice Yang–Mills on `ℤ⁴`**:
1. *(Non-vacuity and sharp discrete dislocation witness at `S_def = 12`)*: There exists a
   non-pure-gauge finite-action stationary `SU(2)` link configuration on `ℤ⁴` with exact Wilson
   defect action `12`.
2. *(Quantitative vacuum rigidity at the 1-loop asymptotic-freedom threshold `12 π² / 11`)*:
   Every finite-action stationary `SU(2)` link configuration `U` on `ℤ⁴` with plaquette defect
   `plaquetteDefectZ4 U p ≤ 1 / 320000` everywhere and `wilsonDefectActionZ4 U ≤ 12 * π^2 / 11`
   is globally pure gauge (`IsPureGaugeZ4 U`).
3. *(Quantitative vacuum rigidity at the discrete dislocation ceiling `12`)*:
   Every finite-action stationary `SU(2)` link configuration `U` on `ℤ⁴` with plaquette defect
   `plaquetteDefectZ4 U p ≤ 1 / 1280000` everywhere and `wilsonDefectActionZ4 U ≤ 12` is
   globally pure gauge (`IsPureGaugeZ4 U`).
4. *(Unconditional all-chirality small-curvature action floor `128 π² / 81 > 12 > 12 π² / 11`)*:
   For every `ε > 0`, there exists `δ > 0` such that every non-pure-gauge finite-action stationary
   `SU(2)` link configuration `U` on `ℤ⁴` with `plaquetteDefectZ4 U p ≤ δ` everywhere satisfies
   `128 * π^2 / 81 - ε ≤ wilsonDefectActionZ4 U`. -/
def Claim.smallCurvatureStationaryActionGapSU2 : Prop :=
  (∃ U : LinkField (SUN 2),
      IsStationaryWilsonZ4 U ∧ ¬ IsPureGaugeZ4 U ∧ wilsonDefectActionZ4 U = 12) ∧
  (∀ U : LinkField (SUN 2),
      IsStationaryWilsonZ4 U →
      (∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ 1 / 320000) →
      wilsonDefectActionZ4 U ≤ 12 * Real.pi ^ 2 / 11 →
      IsPureGaugeZ4 U) ∧
  (∀ U : LinkField (SUN 2),
      IsStationaryWilsonZ4 U →
      (∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ 1 / 1280000) →
      wilsonDefectActionZ4 U ≤ 12 →
      IsPureGaugeZ4 U) ∧
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ U : LinkField (SUN 2),
        IsStationaryWilsonZ4 U →
        ¬ IsPureGaugeZ4 U →
        (∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ) →
        128 * Real.pi ^ 2 / 81 - ε ≤ wilsonDefectActionZ4 U)

end TruthMines.Results.YangMills4DStationaryGap
