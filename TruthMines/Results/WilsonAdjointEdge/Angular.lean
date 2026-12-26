module
public import TruthMines.Results.WilsonAdjointEdge.Concentration
import Mathlib.Tactic.Positivity

/-! Averaging the square of a real functional on the Euclidean unit ball. -/

open MeasureTheory InnerProductSpace Metric Set
open scoped ENNReal RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

def angular (e : X) : ℝ≥0∞ :=
  ∫⁻ h in closedBall (0 : X) 1, ENNReal.ofReal (⟪e,h⟫^2)

theorem angular_lt_top (e : X) : angular e < ⊤ := by
  have hc : Continuous (fun h : X => ⟪e,h⟫^2) := by fun_prop
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : X) 1)
    (μ := volume)).lintegral_lt_top

theorem angular_pos {e : X} (he : ‖e‖ = 1) : 0 < angular e := by
  unfold angular
  rw [lintegral_pos_iff_support (by fun_prop), Measure.restrict_apply' measurableSet_closedBall]
  let S := {h : X | 0 < ⟪e,h⟫} ∩ ball (0:X) 1
  have ho : IsOpen S := (isOpen_lt continuous_const
    (by fun_prop : Continuous fun h : X => ⟪e,h⟫)).inter isOpen_ball
  have hn : S.Nonempty := by
    refine ⟨(1/2:ℝ) • e, ?_, ?_⟩
    · change 0 < ⟪e,(1/2:ℝ) • e⟫
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he]
      norm_num
    · rw [mem_ball, dist_zero_right, norm_smul, he, Real.norm_eq_abs]
      norm_num
  refine (ho.measure_pos volume hn).trans_le (measure_mono ?_)
  rintro h ⟨hh,hb⟩
  change 0 < ⟪e,h⟫ at hh
  exact ⟨(ENNReal.ofReal_pos.mpr (pow_pos hh 2)).ne', ball_subset_closedBall hb⟩

theorem angular_functional {e : X} (he : ‖e‖ = 1) (A : X →L[ℝ] ℝ) :
    (∫⁻ h in closedBall (0 : X) 1, ENNReal.ofReal ((A h)^2)) =
      ENNReal.ofReal (‖A‖^2) * angular e := by
  let v := (toDual ℝ X).symm A
  have hv : ‖v‖ = ‖‖A‖ • e‖ := by
    simp [v, norm_smul, he]
  let R := (ℝ ∙ (v - ‖A‖ • e))ᗮ.reflection
  have hR : R v = ‖A‖ • e := Submodule.reflection_sub hv
  have hi (h : X) : A h = ‖A‖ * ⟪e, R h⟫ := by
    calc
      A h = ⟪v,h⟫ := (toDual_symm_apply (𝕜 := ℝ) (E := X) (y := A)).symm
      _ = ⟪R v,R h⟫ := (R.inner_map_map v h).symm
      _ = _ := by rw [hR, real_inner_smul_left]
  have hmp : MeasurePreserving R (volume.restrict (closedBall (0:X) 1))
      (volume.restrict (closedBall (0:X) 1)) := by
    have hm := R.measurePreserving.restrict_preimage (s := closedBall (0:X) 1)
      measurableSet_closedBall
    simpa [show R ⁻¹' closedBall 0 1 = closedBall 0 1 by ext; simp] using hm
  simp_rw [hi, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact congrArg (_ * ·) (hmp.lintegral_comp
    (by fun_prop : Measurable fun h : X => ENNReal.ofReal (⟪e,h⟫^2)))

end
end
end TruthMines.Results.WilsonAdjointEdge
