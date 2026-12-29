module

public import TruthMines.Results.VacuumCumulativeContinuation.MagneticBall
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The magnetic fourth-power inequality before any division by a curvature norm -/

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

theorem mag_error_at (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) {x : Vec3} (hx : x ∈ ballAt t) :
    let g := dev.pullbackMetric Φ
    let B := fieldB g t x
    let H := high g t
    (Λ^3)⁻¹ * (B^2)^2 ≤ spatialDiv (codazzi g t) x +
      Λ^3 * (342 * H * (B^2 * curv g 1 t x) + 1476 * H^2 * (B^2 * curv g 0 t x)) := by
  intro g B H
  let p := point t x
  have h := window_region dev W
  have hl : 0 < Λ := by linarith
  have hx0 := curv_nn g 0 t x
  have hx1 := curv_nn g 1 t x
  obtain ⟨hd,hd'⟩ := volume_bounds hΛ W (cone_pt ht hx)
  have hdef : 0 ≤ observerDeformationNorm4 g p := Real.sqrt_nonneg _
  have hh : observerDeformationNorm4 g p ≤ H := high_le_at W ht hx
  have he : |magError g p| ≤ 342 * H * B^2 * curv g 1 t x +
      1476 * H^2 * B^2 * curv g 0 t x := by
    refine (h.magError_le (slice_sub W ht hx)).trans ?_
    change 342 * observerDeformationNorm4 g p * B^2 * curv g 1 t x +
      1476 * observerDeformationNorm4 g p^2 * B^2 * curv g 0 t x ≤ _
    gcongr
  have hz : 0 ≤ density g p := Real.sqrt_nonneg _
  have hb := mul_le_mul_of_nonneg_right hd (sq_nonneg (B^2))
  have hm := (mul_le_mul_of_nonneg_left (neg_le_abs (magError g p)) hz).trans
    (mul_le_mul hd' he (abs_nonneg _) (by positivity))
  rw [codazzi_eq W ht hx]
  unfold B p g at *
  linarith only [hm,hb]

theorem magnetic_integral (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) {A X : ℝ}
    (ha : (body t).ltwo (curv (dev.pullbackMetric Φ) 0 t) ≤ A)
    (hx : (body t).ltwo (curv (dev.pullbackMetric Φ) 1 t) ≤ X) :
    let g := dev.pullbackMetric Φ
    let B := quarticB g t
    let H := high g t
    (Λ^3)⁻¹ * B^2 ≤
      288 * Λ^5 * H * (3 * (-t)⁻¹ * (3*A*B) + 9 * (B * gradientScale Λ H A X)) +
      Λ^3 * (342 * H * (B * X) + 1476 * H^2 * (B * A)) := by
  intro g B H
  have hl : 0 < Λ := by linarith
  have hh : 0 ≤ H := high_nn W ht
  have hc : ContinuousOn (fun x => fieldB g t x ^ 2) (ballAt t) := (fieldB_cont W ht).pow 2
  have h₁ := (CompactIntegral.Upper.product hc (curv_cont W ht 1)
    (le_refl B) hx).scale_by (by positivity : 0 ≤ 342 * H)
  have h₀ := (CompactIntegral.Upper.product hc (curv_cont W ht 0)
    (le_refl B) ha).scale_by (by positivity : 0 ≤ 1476 * H^2)
  have he := (h₁.add h₀).scale_by (by positivity : 0 ≤ Λ^3)
  have hb := (magnetic_gradient hΛ W ht).cubic_trace ht.2
    (ltwo_magnetic W ht ha) (gradient_ltwo W ht ha hx)
  have hv : (body t).Upper (spatialDiv (codazzi g t))
      (288 * Λ^5 * H * (3 * (-t)⁻¹ * (3*A*B) + 9 * (B * gradientScale Λ H A X))) :=
    ⟨(spatial_cont (section_open W t) (codazzi_reg W t)).mono (slice_sub W ht),
      (codazzi_integral W ht).trans_le ((codazziSide_le hΛ W ht).trans
        (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 288 * Λ^5 * H)))⟩
  have hu := ((hv.add he).compare
    (f := fun x => (Λ^3)⁻¹ * (fieldB g t x ^ 2)^2) ((hc.pow 2).const_mul _)
      (fun _ hx => mag_error_at hΛ W ht hx)).bound
  rw [(body t).mul,← (body t).ltwo_sq (fun x => fieldB g t x ^ 2)] at hu
  exact hu

end TruthMines.Results.VacuumCumulativeContinuation
