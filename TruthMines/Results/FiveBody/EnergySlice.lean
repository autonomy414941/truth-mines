module

public import TruthMines.Results.FiveBody.Slabs
public import TruthMines.Results.FiveBody.Slicing
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Energy windows in momentum space

After fixing a single component of momentum the area of every remaining
annulus is bounded by π times the width of the window in squared speed.
The estimate is independent of the lower endpoint, including negative values.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Metric Real

abbrev Plane := EuclideanSpace ℝ (Fin 2)

lemma squared_annulus (t : ℝ) {H : ℝ} (hH : 0 ≤ H) (s : Set Plane)
    (hs : ∀ p ∈ s, t ≤ ‖p‖^2 ∧ ‖p‖^2 ≤ t+H) :
    volume s ≤ ENNReal.ofReal (H * π) := by
  have sub : s ⊆ closedBall (0 : Plane) (√(t+H)) \ ball (0 : Plane) (√t) := by
    intro p hp
    obtain ⟨hl,hu⟩ := hs p hp
    simp only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt]
    exact ⟨le_sqrt_of_sq_le hu, (sqrt_le_left (norm_nonneg _)).mpr hl⟩
  apply (measure_mono sub).trans
  have hsub : ball (0 : Plane) (√t) ⊆ closedBall (0 : Plane) (√(t+H)) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (sqrt_le_sqrt (by linarith)))
  rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet
      (measure_ball_lt_top.ne), EuclideanSpace.volume_closedBall_fin_two,
      EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt', Real.sq_sqrt',
      ← ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_mul' (by positivity),
      ← ENNReal.ofReal_sub _ (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right (by grind) Real.pi_pos.le

def splitMomentum (p : Space) : ℝ × Plane := (p 0, WithLp.toLp 2 fun i : Fin 2 => p i.succ)

lemma splitMomentum_preserving : MeasurePreserving splitMomentum := by
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
    (PiLp.volume_preserving_ofLp _)
  have he : MeasurePreserving (Prod.map (@id ℝ) (@WithLp.toLp 2 (Fin 2 → ℝ))) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))
  have h := he.comp hp
  convert h using 1
  funext p
  apply Prod.ext
  · rfl
  · ext i
    change p i.succ = p (Fin.succAbove 0 i)
    rw [Fin.zero_succAbove]

lemma splitMomentum_sq (p : Space) :
    (splitMomentum p).1 ^ 2 + ‖(splitMomentum p).2‖ ^ 2 = ‖p‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [splitMomentum, Real.norm_eq_abs, Fin.sum_univ_three, add_assoc]

lemma energy_slab {e : Space} (he : ‖e‖ = 1) (t : ℝ) {H L : ℝ}
    (hH : 0 ≤ H) (hL : 0 ≤ L) (s : Set Space)
    (hs : ∀ p ∈ s, |⟪e,p⟫| ≤ L ∧ t ≤ ‖p‖^2 ∧ ‖p‖^2 ≤ t+H) :
    volume s ≤ ENNReal.ofReal (2*L*(H*π)) := by
  obtain ⟨b,hb,heb⟩ := perpendicular_unit (a := e) (norm_ne_zero_iff.mp (by rw [he]; norm_num))
  obtain ⟨B,h₀,_,_⟩ := ortho_frame he hb heb
  let f := splitMomentum ∘ B.repr
  let T := {z : ℝ × Plane | z.1 ∈ Icc (-L) L ∧ t ≤ z.1^2 + ‖z.2‖^2 ∧
                                            z.1^2 + ‖z.2‖^2 ≤ t+H}
  have sub : s ⊆ f ⁻¹' T := by
    intro p hp
    obtain ⟨hh,ht,hu⟩ := hs p hp
    have h1 : (f p).1 = ⟪e,p⟫ := by
      change B.repr p 0 = _
      rw [B.repr_apply_apply, h₀]
    have h2 : (f p).1^2 + ‖(f p).2‖^2 = ‖p‖^2 :=
      (splitMomentum_sq _).trans (by rw [LinearIsometryEquiv.norm_map])
    exact ⟨h1.symm ▸ (abs_le.mp hh : ⟪e,p⟫ ∈ Icc (-L) L), ht.trans_eq h2.symm,
      h2.trans_le hu⟩
  have hpres : MeasurePreserving f := splitMomentum_preserving.comp B.measurePreserving_repr
  have hc : Continuous (fun z : ℝ × Plane => z.1^2 + ‖z.2‖^2) := by fun_prop
  have hm : MeasurableSet T :=
    (measurableSet_Icc.preimage measurable_fst).inter
    ((measurableSet_le measurable_const hc.measurable).inter
    (measurableSet_le hc.measurable measurable_const))
  refine (measure_mono sub).trans ((hpres.measure_preimage_le _).trans ?_)
  refine slice_bound hm measurableSet_Icc (by positivity) (by positivity) ?_
    (fun _ _ h => h.1) ?_
  · rw [Real.volume_Icc, show L - -L = 2*L by ring]
  · intro r _
    apply squared_annulus (t-r^2) hH
    intro p hp
    obtain ⟨_,h1,h2⟩ := hp
    change t ≤ r^2 + ‖p‖^2 at h1
    change r^2 + ‖p‖^2 ≤ t+H at h2
    constructor <;> linarith

end TruthMines.FiveBody
