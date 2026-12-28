module

public import TruthMines.Results.VacuumCumulativeContinuation.Conormal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The compatible orientation yields a causal side conormal -/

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

abbrev times (R : ℝ) := Ico (-R) (0 : ℝ)
abbrev ballAt (t : ℝ) := Metric.closedBall (0 : Vec3) (-t)
abbrev point := mkSpacetimePt4

def face (t : ℝ) (om : Sphere) := point t ((-t) • (om : Vec3))

theorem cone_pt (ht : t ∈ times R) {x : Vec3} (hx : x ∈ ballAt t) :
    point t x ∈ shrinkingCone4 R := by
  have he : ‖x‖ ≤ -t := by simpa [ballAt,Metric.mem_closedBall] using hx
  exact ⟨ht.1,ht.2,by simpa [point] using he⟩

theorem face_norm (ht : t < 0) (om : Sphere) :
    ‖spatialPart4 (face t om)‖ = -t := by
  have hn : ‖(om : Vec3)‖ = 1 := by simp
  simp [face,point,norm_smul,hn,abs_of_neg ht]

theorem face_pt (ht : t ∈ times R) (om : Sphere) : face t om ∈ shrinkingCone4 R :=
  ⟨ht.1,ht.2,(face_norm ht.2 om).le⟩

theorem adm_pt (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (hp : p ∈ shrinkingCone4 R) :
    p ∈ windowAdmOpen4 W :=
  (windowAdmOpen4_props dev W).2.1 hp

theorem lapse_pos (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (hp : p ∈ shrinkingCone4 R) :
    0 < admLapse4 (dev.pullbackMetric Φ) p :=
  ((windowAdmOpen4_props dev W).2.2.2.2.2.2 p (adm_pt W hp)).1

theorem face_out (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R)
    (om : Sphere) (Y : Idx → ℝ)
    (hy : dotProduct Y (((dev.pullbackMetric Φ) (face t om)).mulVec Y) ≤ 0)
    (hf : dev.pullbackTimePairing Φ (face t om) Y < 0) : 0 ≤ lateral om Y := by
  have hp := face_pt ht om
  have hh := W.lateral_outflow (face t om) hp (face_norm ht.2 om) Y hy hf
  have he (i : J) : spatialPart4 (face t om) i / ‖spatialPart4 (face t om)‖ =
      (om : Vec3) i := by
    rw [face_norm ht.2,face,point,spatialPart4_mkSpacetimePt4]
    change (-t) * (om : Vec3) i / (-t) = _
    exact mul_div_cancel_left₀ _ (neg_ne_zero.mpr ht.2.ne)
  simp_rw [he] at hh
  exact hh

def faceTime (g : Sym2Field4) (t : ℝ) (om : Sphere) :=
  lateral om (adapted g (face t om) 0)

theorem face_time_nonneg (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R)
    (om : Sphere) : 0 ≤ faceTime (dev.pullbackMetric Φ) t om := by
  have hp := face_pt ht om
  refine face_out W ht om _ ?_ (W.t_future_increasing _ hp)
  have hu := ((windowAdmOpen4_props dev W).2.2.2.2.2.2 _ (adm_pt W hp)).2.1
  exact hu.trans_le (by norm_num)

theorem face_time_le (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) (om : Sphere) :
    faceTime (dev.pullbackMetric Φ) t om ≤ 3*Λ^2 := by
  obtain ⟨_,hx,_,hu⟩ := adm_unitObserverMetric4_coord_bounds dev hΛ W (face_pt ht om)
  have he := hx (admObserverVec4 (dev.pullbackMetric Φ) (face t om)) om
  rw [hu,mul_one] at he
  exact (le_abs_self _).trans he

theorem face_normal (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R)
    (om : Sphere) :
    let g := dev.pullbackMetric Φ
    let p := face t om
    ∃ n : Triple, norm3 n ≤ 1 ∧ ∀ i, lateral om (adapted g p i.succ) =
      faceTime g t om * n i := by
  intro g p
  have hp := face_pt ht om
  refine normalize_future (L := fun a => lateral om (adapted g p a)) ?_
  intro x hx hn
  rw [← lateral_chart]
  have hc : dotProduct (inChart g p x) ((g p).mulVec (inChart g p x)) ≤ 0 :=
    ((window_region dev W).inChart_norm (adm_pt W hp) x).trans_le hn
  refine face_out W ht om _ hc ?_
  apply (futureCausal_pullbackTimePairing_neg_iff_zero_pos dev W.compatible_chart
    W.chart.open_target Subset.rfl W.eq_symm_on_target (W.cone_subset_target hp)
    (W.spatial_posDef _ hp) (W.t_future_increasing _ hp) hc).mpr
  rw [inChart_time]
  exact mul_pos (inv_pos.mpr (lapse_pos W hp)) hx

end TruthMines.Results.VacuumCumulativeContinuation
