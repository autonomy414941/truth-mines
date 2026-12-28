module

public import TruthMines.Results.FiveBody.Slabs
public import TruthMines.Results.FiveBody.Slicing

/-!
# A projected-angular-momentum integral

Fix a unit axis and an arbitrary offset in the test on the component of spin
along this axis. We integrate down to arbitrarily small radii and arbitrarily
small distances from the axis.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open NormedSpace

lemma continuous_spin_const (e : Space) : Continuous (spin e) :=
  continuous_spin.comp (continuous_const.prodMk continuous_id)

private lemma axis_shell {e : Space} (he : ‖e‖ = 1) (d : ℝ) {V H B Q : ℝ}
    (hV : 0 ≤ V) (hH : 0 ≤ H) (hB : 0 ≤ B) (hQ : 0 < Q)
    (s : Set (Space × Space)) (hs : MeasurableSet s)
    (ht : ∀ x p, (x,p) ∈ s → Q/2 < ‖x‖ ∧ ‖x‖ ≤ Q ∧ ‖p‖ ≤ V ∧
       |⟪e,spin x p⟫ - d| ≤ H ∧ ‖spin x p‖ ≤ B) :
    volume s ≤ ENNReal.ofReal (256 * V * H * B * Q * 2) := by
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  apply measure_dyadic (fun a => ‖spin e a.1‖) hQ (by positivity)
  · rintro ⟨x,p⟩ h
    exact ⟨norm_nonneg _, (norm_spin_le e x).trans
      (by rw [he, one_mul]; exact (ht x p h).2.1)⟩
  · have hnull : volume {x : Space | ‖x‖ ≤ Q ∧ ‖spin e x‖ = 0} = 0 := by
      apply nonpos_iff_eq_zero.mp
      simpa using volume_spin_tube he0 0 hQ.le (le_refl 0)
        {x : Space | ‖x‖ ≤ Q ∧ ‖spin e x‖ = 0}
        (fun p hp => ⟨hp.1, by simpa using hp.2.le⟩)
    exact zero_product hnull (fun x p h => ⟨(ht x p h.1).2.1,h.2⟩)
  · intro r hr _
    let t := {x : Space | Q/2 < ‖x‖ ∧ ‖x‖ ≤ Q ∧
      r/2 < ‖spin e x‖ ∧ ‖spin e x‖ ≤ r}
    have hcont := (continuous_spin_const e).norm
    have hm : MeasurableSet t := by
      unfold t
      exact (measurableSet_lt measurable_const continuous_norm.measurable).inter
        ((measurableSet_le continuous_norm.measurable measurable_const).inter
        ((measurableSet_lt measurable_const hcont.measurable).inter
        (measurableSet_le hcont.measurable measurable_const)))
    have hvol : volume t ≤ ENNReal.ofReal (8*r*r*Q) := by
      simpa [he] using volume_spin_tube he0 0 hQ.le hr.le t
        (fun p hp => ⟨hp.2.1, by simpa using hp.2.2.2⟩)
    rw [show 256*V*H*B*r = 8*r*r*Q * (8*(H/(r/2))*(B/(Q/2))*V) by
      field_simp; ring]
    have hm' := hcont.comp (continuous_fst (Y := Space))
    refine slice_bound (hs.inter ((measurableSet_lt measurable_const hm'.measurable).inter
      (measurableSet_le hm'.measurable measurable_const))) hm (by positivity) (by positivity)
      hvol (fun x p h => ⟨(ht x p h.1).1,(ht x p h.1).2.1,h.2⟩) ?_
    intro x hx
    have hne := norm_pos_iff.mp (lt_trans (by positivity) hx.1)
    have hne' := norm_pos_iff.mp (lt_trans (by positivity) hx.2.2.1)
    refine (volume_spin_strip hne hne' d hV hH hB _
      (fun p h => (ht x p h.1).2.2)).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    · exact hx.2.2.1.le
    · exact hx.1.le

/-- Linear dependence on the width of the window, the allowed angular momentum,
the radial cutoff, and the momentum cutoff, even when the axis is almost radial. -/
theorem projected_spin_volume {e : Space} (he : ‖e‖ = 1) (d : ℝ) {V H B Q : ℝ}
    (hV : 0 ≤ V) (hH : 0 ≤ H) (hB : 0 ≤ B) (hQ : 0 < Q)
    (s : Set (Space × Space)) (hs : MeasurableSet s)
    (ht : ∀ x p, (x,p) ∈ s → ‖x‖ ≤ Q ∧ ‖p‖ ≤ V ∧
       |⟪e,spin x p⟫ - d| ≤ H ∧ ‖spin x p‖ ≤ B) :
    volume s ≤ ENNReal.ofReal (1024 * V * H * B * Q) := by
  rw [show 1024*V*H*B*Q = 512*V*H*B*Q*2 by ring]
  apply measure_dyadic (fun a => ‖a.1‖) hQ (by positivity)
  · rintro ⟨x,p⟩ h
    exact ⟨norm_nonneg _, (ht x p h).1⟩
  · exact zero_product (measure_singleton (0 : Space))
      (fun x p h => mem_singleton_iff.mpr (norm_eq_zero.mp h.2))
  · intro r hr _
    rw [show 512*V*H*B*r = 256*V*H*B*r*2 by ring]
    have hm := (continuous_fst (X := Space) (Y := Space)).norm
    exact axis_shell he d hV hH hB hr _
      (hs.inter ((measurableSet_lt measurable_const hm.measurable).inter
        (measurableSet_le hm.measurable measurable_const)))
      (fun x p h => ⟨h.2.1,h.2.2,(ht x p h.1).2⟩)

end TruthMines.FiveBody
