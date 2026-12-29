module

public import TruthMines.Results.VacuumCumulativeContinuation.EnergyComparison
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Space integrals of the two vacuum source terms -/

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

theorem pushes (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) {x : Vec3} (hx : x ∈ ballAt t) :
    let g := dev.pullbackMetric Φ
    ∀ a j, |pushAt g (point t x) a j| ≤ high g t :=
  fun a j => ((window_region dev W).push_le (slice_sub W ht hx) a j).trans
    (high_le_at W ht hx)

theorem low_production (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) :
    let g := dev.pullbackMetric Φ
    (body t).total (production g (baseFlux g) t) ≤
      432 * Λ^5 * high g t * energy g 0 t ^ 2 := by
  intro g
  have h := window_region dev W
  have hl : 0 < Λ := by linarith
  have hh : 0 ≤ high g t := high_nn W ht
  have hu := (CompactIntegral.Upper.square (curv_cont W ht 0) (unweighted hΛ W ht 0)).scale_by
    (by positivity : 0 ≤ 432 * Λ^3 * high g t)
  refine LE.le.trans ?_ (hu.bound.trans_eq (by unfold g;ring))
  refine (body t).mono (production_cont W ht (fun _ hp => h.base_regular hp)) hu.cont ?_
  intro x hx
  have hp := slice_sub W ht hx
  have hx₀ := h.cap_X hp
  have he := sum_abs4 fun a => hx₀.cost_le (pushes W ht hx a) a
  have hd := (volume_bounds hΛ W (cone_pt ht hx)).2
  unfold production
  rw [h.base_divergence hp]
  exact ((mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _)).trans
    (mul_le_mul hd he (abs_nonneg _) (by positivity))).trans_eq (by unfold curv g;ring)

theorem point_production (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) {x : Vec3} (hx : x ∈ ballAt t) :
    let g := dev.pullbackMetric Φ
    production g (corrected g) t x ≤
      Λ^3 * (324 * (curv g 1 t x * fieldB g t x ^ 2) +
        (2880 * high g t * curv g 1 t x ^ 2 + 3456 * high g t * curv g 0 t x ^ 3)) := by
  intro g
  have h := window_region dev W
  have hp := slice_sub W ht hx
  have hl : 0 < Λ := by linarith
  have hd := (volume_bounds hΛ W (cone_pt ht hx)).2
  have he := errors_le (h.cap_X hp) (h.cap_D hp) (pushes W ht hx)
  have hb := cap_magnitude (magneticPart g (point t x))
  have hm := bound_mul (le_of_eq (by norm_num : |(12:ℝ)| = 12))
    ((h.cap_D hp 0).left.cycle_le hb hb)
  unfold production
  rw [h.corrected_divergence hp]
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _)).trans ?_
  exact (mul_le_mul hd (bound_add hm he) (abs_nonneg _) (by positivity)).trans_eq
    (by unfold curv fieldB magneticSize g;ring)

theorem improved_production (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) {A X : ℝ}
    (ha : (body t).ltwo (curv (dev.pullbackMetric Φ) 0 t) ≤ A)
    (hx : (body t).ltwo (curv (dev.pullbackMetric Φ) 1 t) ≤ X) :
    let g := dev.pullbackMetric Φ
    (body t).total (production g (corrected g) t) ≤
      Λ^3 * (324 * (X * quarticB g t) +
        (2880 * high g t * X^2 + 3456 * high g t * (A * quartic g t))) := by
  intro g
  have h := window_region dev W
  have hl : 0 < Λ := by linarith
  have hh : 0 ≤ high g t := high_nn W ht
  have hc := curv_cont W ht 1
  have hb := (fieldB_cont W ht).pow 2
  have hm := (CompactIntegral.Upper.product hc hb hx le_rfl).scale_by
    (by norm_num : (0:ℝ) ≤ 324)
  have hk := (CompactIntegral.Upper.square hc hx).scale_by
    (by positivity : 0 ≤ 2880 * high g t)
  have hu := (cube_bound (curv_cont W ht 0) ha le_rfl).scale_by
    (by positivity : 0 ≤ 3456 * high g t)
  have hz := (hm.add (hk.add hu)).scale_by (by positivity : 0 ≤ Λ^3)
  exact (hz.compare (production_cont W ht (fun _ hp => h.corrected_regular hp))
    (fun _ hx => point_production hΛ W ht hx)).bound

end TruthMines.Results.VacuumCumulativeContinuation
