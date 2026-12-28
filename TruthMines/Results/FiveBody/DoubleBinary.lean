module

public import TruthMines.Results.FiveBody.DirectVolume

/-!
# Weighted volume with two tight binaries

The hard binary carries the energy shell. For the other binary the relative
speed can be arbitrarily large, so it is included in the volume integral.
The variables (y,p) now describe this second binary.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Real
set_option synthInstance.maxSize 512

lemma shell_speed {v C r d u : ℝ} (hc : 0 ≤ C) (hr : 0 < r)
    (hd : r/2 < d) (hdv : v^2 * d ≤ C) (hdu : u^2 * d ≤ C) :
    v + u ≤ √(8*C/r) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity), le_div_iff₀ hr]
  have h1 := mul_le_mul_of_nonneg_left hd.le (sq_nonneg v)
  have h2 := mul_le_mul_of_nonneg_left hd.le (sq_nonneg u)
  nlinarith only [h1,h2,hdv,hdu,mul_nonneg (sq_nonneg (v-u)) hr.le]

set_option maxHeartbeats 500000 in
/-- At separation at most C/v², the factor multiplying the direct
exterior-binary volume is at most 8192 C³/v³. -/
theorem double_binary_volume {V Q R H r M E v C : ℝ}
    (hV : 0 ≤ V) (hQ : 0 < Q) (hR : 0 < R) (hH : 0 ≤ H)
    (hr : 0 < r) (hM : 0 ≤ M) (hE : 0 ≤ E) (hv : 0 < v) (hc : 0 < C)
    {s : Set DirectPhase} (hs : MeasurableSet s)
    (t : Space → Space → Exterior → Space → ℝ)
    (ht : ∀ y p o x z, ((y,p),o,x,z) ∈ s → 0 < ‖y‖ ∧ v^2 * ‖y‖ ≤ C ∧ ‖p‖^2 * ‖y‖ ≤ C ∧
      directWindow V Q R H r M E (t y p) y p o x z) :
    (∫⁻ a in s, ENNReal.ofReal (1 + ‖a.1.2‖/v)) ≤
      ENNReal.ofReal (8192 * C^3 / v^3 * directFactor V Q R H r M E) := by
  let F := directFactor V Q R H r M E
  have hF : 0 ≤ F := by unfold F directFactor; positivity
  let g (a : DirectPhase) := ENNReal.ofReal (1 + ‖a.1.2‖/v)
  change (∫⁻ a in s, g a) ≤ ENNReal.ofReal (8192 * C^3 / v^3 * F)
  rw [← withDensity_apply _ hs, show 8192*C^3/v^3*F = (4096*C^2/v*F)*(C/v^2)*2 by
    field_simp; ring]
  apply measure_dyadic (fun a => ‖a.1.1‖) (by positivity) (by positivity)
  · rintro ⟨⟨y,p⟩,o,x,z⟩ h
    exact ⟨norm_nonneg _, (le_div_iff₀' (by positivity)).mpr (ht y p o x z h).2.1⟩
  · have hempty : {a ∈ s | ‖a.1.1‖ = 0} = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨⟨y,p⟩,o,x,z⟩ h
      exact (ht y p o x z h.1).1.ne' h.2
    rw [hempty, measure_empty]
  · intro d hd _
    let u := {a ∈ s | d/2 < ‖a.1.1‖ ∧ ‖a.1.1‖ ≤ d}
    have hm : MeasurableSet u := hs.inter ((measurableSet_lt measurable_const
      continuous_fst.fst.norm.measurable).inter (measurableSet_le
        continuous_fst.fst.norm.measurable measurable_const))
    let P := √(8*C/d)
    have hP : 0 ≤ P := by unfold P; positivity
    have bound : ∀ a ∈ u, v + ‖a.1.2‖ ≤ P := by
      rintro ⟨⟨y,p⟩,o,x,z⟩ h
      obtain ⟨_,h1,h2,_⟩ := ht y p o x z h.1
      exact shell_speed hc.le hd h.2.1 h1 h2
    have hu : volume u ≤ ENNReal.ofReal (64 * d^3 * P^3 * F) := by
      apply direct_volume hV hQ hR hH hr hM hE hd.le hP hm t
      intro y p o x z h
      exact ⟨h.2.2,(le_add_of_nonneg_left hv.le).trans (bound ((y,p),o,x,z) h),(ht y p o x z h.1).2.2.2⟩
    rw [withDensity_apply _ hm]
    refine le_trans (b := ∫⁻ _ in u, ENNReal.ofReal (P/v)) (setLIntegral_mono' hm ?_) ?_
    · intro a h
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← div_self hv.ne', ← add_div]
      exact div_le_div_of_nonneg_right (bound a h) hv.le
    · rw [setLIntegral_const]
      refine (mul_le_mul_right hu _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have he : P^2 = 8*C/d := Real.sq_sqrt (by positivity)
      rw [show P/v * (64 * d^3 * P^3 * F) = (64 * d^3 / v * F)*(P^2)^2 by ring, he]
      exact le_of_eq (by field_simp; ring)

end TruthMines.FiveBody
