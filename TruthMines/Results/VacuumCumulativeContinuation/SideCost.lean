module

public import TruthMines.Results.VacuumCumulativeContinuation.Sources
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Boundary cost in terms of the zeroth flux or the cubic trace -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar
variable {M : Type*} [TopologicalSpace M] {dev : VacuumDevelopment4 M}
  {R Λ t : ℝ} {Φ : V → M} {g : Sym2Field4} {p : V}

def areaPower (t : ℝ) (f : Vec3 → ℝ) (k : ℕ) :=
  (skin t).total (fun om => restrictSide t f om ^ k)
def areaFourth (t : ℝ) (f : Vec3 → ℝ) := Real.sqrt (areaPower t f 4)

theorem trace_square (t : ℝ) (f : Vec3 → ℝ) :
    (skin t).ltwo (fun om => restrictSide t f om ^ 2) = areaFourth t f := by
  simp only [CompactIntegral.ltwo,areaFourth,areaPower,← pow_mul]

theorem trace_flux (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R) :
    let g := dev.pullbackMetric Φ
    (skin t).ltwo (fun om => Real.sqrt (zerothOut g t om)) = Real.sqrt (escaping g t) := by
  intro g
  apply congrArg Real.sqrt
  exact (skin t).congr fun om _ => Real.sq_sqrt (side_nonneg W ht om)

theorem negative_cont (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R) :
    let g := dev.pullbackMetric Φ
    ContinuousOn (fun om => -firstOut g t om) (skin t).carrier :=
  (side_cont W ht (fun _ hp => (window_region dev W).corrected_regular hp)).neg.continuousOn

theorem side_cost_sharp (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) :
    let g := dev.pullbackMetric Φ
    (-radiation g (corrected g) t) ≤
      1512 * Real.sqrt (6*Λ^5) * (Real.sqrt (escaping g t) * areaFourth t (curv g 0 t)) := by
  intro g
  have hc : Continuous (zerothOut g t) :=
    side_cont W ht (fun _ hp => (window_region dev W).base_regular hp)
  have hf : Continuous (restrictSide t (curv g 0 t)) := restrict_cont ht.2 (curv_cont W ht 0)
  have hm := CompactIntegral.Upper.product hc.sqrt.continuousOn (hf.pow 2).continuousOn
    (trace_flux W ht).le (trace_square t (curv g 0 t)).le
  have hu := hm.scale_by (by positivity : 0 ≤ 1512 * Real.sqrt (6*Λ^5))
  have hh := (hu.compare (negative_cont W ht) (fun om _ => sharp_side hΛ W ht om)).bound
  rw [(skin t).neg] at hh
  exact hh

theorem side_cost_rough (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) :
    let g := dev.pullbackMetric Φ
    (-radiation g (corrected g) t) ≤ 648 * Λ^5 * areaPower t (curv g 0 t) 3 := by
  intro g
  have hm : (skin t).Upper (fun om => restrictSide t (curv g 0 t) om ^ 3)
      (areaPower t (curv g 0 t) 3) :=
    ⟨((restrict_cont ht.2 (curv_cont W ht 0)).pow 3).continuousOn,le_rfl⟩
  have hl : 0 < Λ := by linarith
  have hh := ((hm.scale_by (by positivity : 0 ≤ 648 * Λ^5)).compare
    (negative_cont W ht) (fun om _ => rough_side hΛ W ht om)).bound
  rw [(skin t).neg] at hh
  exact hh

end TruthMines.Results.VacuumCumulativeContinuation
