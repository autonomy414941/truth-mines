module

public import TruthMines.Results.FiveBody.Messenger

/-!
# Internal volume of an incoming triple

The total spin restriction implies both a tube condition for the third
particle and a projected binary spin condition. Only the energy window
depends on the binary position once the third particle is fixed.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open NormedSpace Real

abbrev Interior := PairPhase × PairPhase

/-- All four bounds refer to actual phase coordinates. The endpoint t of
the energy window can include external potentials. -/
def internalWindow (R M L H : ℝ) (t : Space → ℝ) (y p x z : Space) : Prop :=
  ‖x‖ ≤ R ∧ ‖x‖ * ‖z‖ ≤ M ∧ ‖spin x z + spin y p‖ ≤ L ∧
  t x ≤ ‖z‖^2 ∧ ‖z‖^2 ≤ t x + H

lemma internalWindow.third {R M L H : ℝ} {t : Space → ℝ} {y p x z : Space}
    (h : internalWindow R M L H t y p x z) : ‖spin y p‖ ≤ L + M := by
  calc
    ‖spin y p‖ = ‖(spin x z + spin y p) - spin x z‖ := by rw [add_sub_cancel_left]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h.2.2.1 ((norm_spin_le _ _).trans h.2.1))

lemma internalWindow.projection {R M L H : ℝ} {t : Space → ℝ} {y p x z : Space}
    (h : internalWindow R M L H t y p x z) (hy : y ≠ 0) :
    |⟪normalize y, spin x z⟫| ≤ L := by
  have ht := (inner_bound (norm_normalize_eq_one_iff.mpr hy) _).trans h.2.2.1
  have he : ⟪normalize y,spin y p⟫ = 0 := by
    simp [NormedSpace.normalize, real_inner_smul_left]
  rwa [inner_add_right, he, add_zero] at ht

lemma inner_fiber {R M L H : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hH : 0 ≤ H) {y p : Space} (hy : y ≠ 0)
    (s : Set PairPhase) (hs : MeasurableSet s) (t : Space → ℝ)
    (ht : ∀ x z, (x,z) ∈ s → internalWindow R M L H t y p x z) :
    volume s ≤ ENNReal.ofReal (64 * min M L * H * π * R^2) := by
  rcases le_total M L with h|h
  · rw [min_eq_left h]
    exact binary_volume hH hR hM s hs t fun x z hz =>
      ⟨(ht x z hz).1,(ht x z hz).2.1,(ht x z hz).2.2.2⟩
  · rw [min_eq_right h]
    exact binary_projected_volume (norm_normalize_eq_one_iff.mpr hy) hH hR hL s hs t
      fun x z hz => ⟨(ht x z hz).1,(ht x z hz).projection hy,(ht x z hz).2.2.2⟩

lemma triple_volume {R M L H D U : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hH : 0 ≤ H) (hD : 0 < D) (hU : 0 ≤ U) (s : Set Interior) (hs : MeasurableSet s)
    (t : Space → Space → Space → ℝ)
    (ht : ∀ y p x z, ((y,p),x,z) ∈ s → D/2 ≤ ‖y‖ ∧ ‖y‖ ≤ D ∧ ‖p‖ ≤ U ∧
      internalWindow R M L H (t y p) y p x z) :
    volume s ≤ ENNReal.ofReal (256*D*U*(L+M)^2 * (64 * min M L * H * π * R^2)) := by
  let u := {a : PairPhase | D/2 ≤ ‖a.1‖ ∧ ‖a.1‖ ≤ D ∧ ‖a.2‖ ≤ U ∧
    ‖spin a.1 a.2‖ ≤ L + M}
  have hm : MeasurableSet u := (measurableSet_le measurable_const
    continuous_fst.norm.measurable).inter ((measurableSet_le continuous_fst.norm.measurable
      measurable_const).inter ((measurableSet_le continuous_snd.norm.measurable
        measurable_const).inter (measurableSet_le continuous_spin.norm.measurable measurable_const)))
  refine slice_bound hs hm (by positivity) (by positivity)
    (volume_messenger hD hU (add_nonneg hL hM) _ hm (fun _ _ h => h)) ?_ ?_
  · rintro ⟨y,p⟩ ⟨x,z⟩ hz
    obtain ⟨h0,h1,h2,h3⟩ := ht y p x z hz
    exact ⟨h0,h1,h2,h3.third⟩
  · rintro ⟨y,p⟩ hp
    have hy := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hp.1)
    exact inner_fiber hR hM hL hH hy _ (hs.preimage (measurable_const.prodMk measurable_id))
      (t y p) (fun x z h => (ht y p x z h).2.2.2)

lemma aimed_triple_volume {R M L H D U J : ℝ} {e : Space} (he : ‖e‖ = 1)
    (a : Space) (hR : 0 < R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hH : 0 ≤ H) (hD : 0 ≤ D) (hU : 0 < U) (hJ : 0 ≤ J)
    (s : Set Interior) (hs : MeasurableSet s) (t : Space → Space → Space → ℝ)
    (ht : ∀ y p x z, ((y,p),x,z) ∈ s → y ≠ 0 ∧ ‖y‖ ≤ D ∧ U/2 ≤ ‖p‖ ∧ ‖p‖ ≤ U ∧
      ‖spin e p - a‖ ≤ J ∧ internalWindow R M L H (t y p) y p x z) :
    volume s ≤ ENNReal.ofReal (256*D*(L+M)^2*J^2/U * (64 * min M L * H * π * R^2)) := by
  let u := {b : PairPhase | b.1 ≠ 0 ∧ ‖b.1‖ ≤ D ∧ U/2 ≤ ‖b.2‖ ∧ ‖b.2‖ ≤ U ∧
    ‖spin e b.2 - a‖ ≤ J ∧ ‖spin b.1 b.2‖ ≤ L + M}
  have hj : Continuous (fun b : PairPhase => ‖spin e b.2 - a‖) :=
    (((continuous_spin_const e).comp continuous_snd).sub continuous_const).norm
  have hm : MeasurableSet u := ((measurableSet_eq_fun measurable_fst measurable_const).compl).inter
    ((measurableSet_le continuous_fst.norm.measurable measurable_const).inter
    ((measurableSet_le measurable_const continuous_snd.norm.measurable).inter
    ((measurableSet_le continuous_snd.norm.measurable measurable_const).inter
    ((measurableSet_le hj.measurable measurable_const).inter
    (measurableSet_le continuous_spin.norm.measurable measurable_const)))))
  refine slice_bound hs hm (by positivity) (by positivity)
    (volume_aimed he a hD hU (add_nonneg hL hM) hJ _ hm (fun _ _ h => h.2)) ?_ ?_
  · rintro ⟨y,p⟩ ⟨x,z⟩ hz
    obtain ⟨h0,h1,h2,h3,h4,h5⟩ := ht y p x z hz
    exact ⟨h0,h1,h2,h3,h4,h5.third⟩
  · rintro ⟨y,p⟩ hp
    exact inner_fiber hR hM hL hH hp.1 _ (hs.preimage (measurable_const.prodMk measurable_id))
      (t y p) (fun x z h => (ht y p x z h).2.2.2.2.2)

end TruthMines.FiveBody
