module

public import TruthMines.Results.VacuumHarmonicContinuation.Statement
public import TruthMines.Results.VacuumCumulativeContinuation.Bridge
public import TruthMines.Results.VacuumCurvatureContinuation.KasnerWall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The nonflat Kasner example satisfies both causal speed bounds -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCurvatureContinuation.Kasner
namespace Model

variable {p : V} {v : Col}

theorem axis (hp : p ∈ outer 1) : mkSpacetimePt4 (p 0) 0 ∈ cone 1 := by
  refine ⟨hp.1,hp.2.1,?_⟩
  have he : space (mkSpacetimePt4 (p 0) 0) = 0 := by ext; rfl
  rw [he,norm_zero]
  exact neg_nonneg.mpr hp.2.1.le

theorem time_only (p : V) : gK (mkSpacetimePt4 (p 0) 0) = gK p := rfl

theorem spatial_data (hp : p ∈ outer 1) :
    (Atlas.spatial (gK p)).PosDef ∧ (32:ℝ)⁻¹ ≤ lapse (gK p) ∧ lapse (gK p) ≤ 32 ∧
    ∀ x : Space, let a := dotProduct (fun i => x i) ((Atlas.spatial (gK p)).mulVec fun i => x i)
                 (32:ℝ)⁻¹ * ‖x‖^2 ≤ a ∧ a ≤ 32*‖x‖^2 := by
  have hc := (fromCone kasnerWindow4).clock _ (axis hp)
  have hl := (fromCone kasnerWindow4).lengths _ (axis hp)
  rw [metric,time_only] at hc hl
  exact ⟨(diagonalTimeMetric4_adm_props positive p).2.1,hc.2.1,hc.2.2,hl⟩

theorem causal_split (p : V) (v : Col) :
    dotProduct v ((gK p).mulVec v) =
      -(scale 0 (p 0))^2 * (v 0)^2 +
      dotProduct (fun i => velocity v i)
      ((Atlas.spatial (gK p)).mulVec fun i => velocity v i) := by
  change _ = _ + dotProduct (fun i => v i.succ)
    ((admSpatialBlock4 gK p).mulVec fun i => v i.succ)
  rw [(diagonalTimeMetric4_adm_props positive p).1]
  unfold gK diagonalTimeMetric4
  simp only [Matrix.mulVec_diagonal,dotProduct,Fin.sum_univ_succ (n := 3),
    Fin.succ_ne_zero,↓reduceIte]
  congr 1
  ring

theorem clock_lower (hp : p ∈ outer 1) : 1/5 ≤ scale 0 (p 0) := by
  let s := (1/2:ℝ) + (1/30:ℝ)*p 0
  change 1/5 ≤ (1/10:ℝ)*Real.exp (3*s)
  have he := Real.add_one_le_exp (3*s)
  unfold s at *
  linarith only [he,hp.1]

theorem small_ball (hp : p ∈ outer 1) (ht : 0 ≤ v 0)
    (hs : ‖velocity v‖ ≤ (32:ℝ)⁻¹ * v 0) : causal (gK p) v := by
  refine ⟨ht,?_⟩
  rw [causal_split]
  have he := ((spatial_data hp).2.2.2 (velocity v)).2
  have hv := pow_le_pow_left₀ (norm_nonneg _) hs 2
  have hh := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (clock_lower hp) 2) (sq_nonneg (v 0))
  linarith only [he,hv,hh,sq_nonneg (v 0)]

theorem unit_ball (hp : p ∈ outer 1) (hc : causal (gK p) v) : ‖velocity v‖ ≤ v 0 := by
  rcases hc.1.eq_or_lt with ht|ht
  · have he := ((spatial_data hp).2.2.2 (velocity v)).1
    have hh := hc.2
    rw [causal_split,← ht] at hh
    rw [← ht]
    exact le_of_sq_le_sq (by linarith only [he,hh]) le_rfl
  let w : V := WithLp.toLp 2 v
  have hh : ‖velocity v‖ ≤ (1-(32:ℝ)⁻¹)*v 0 := speed _ (axis hp) w ht hc.2
  exact hh.trans (by linarith)

theorem margin : Margin gK 1 32 :=
  ⟨fun _ hp => (spatial_data hp).1,fun _ hp =>
    ⟨(spatial_data hp).2.1,(spatial_data hp).2.2.1⟩,fun _ hp => (spatial_data hp).2.2.2,
    fun _ hp _ => small_ball hp,fun _ hp _ => unit_ball hp⟩

end Model

end TruthMines.Results.VacuumHarmonicContinuation
