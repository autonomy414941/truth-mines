module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinIntervals

/-!
# Three sets of certified endpoint coefficients

The reference single-face bound uses the first moment at the left
endpoint. The right endpoint is a four-link test with twelve terms.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin

open SU2WilsonBessel

namespace Bounds

set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

theorem upper155 : score 1.55 0.61148 10 ≤ 0 := by
  have h := certified (b := 31/20) (c := 61148/100000) (k := 10)
    (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem upper220 : score 2.20 0.71642 10 ≤ 0 := by
  have h := certified (b := 11/5) (c := 71642/100000) (k := 10)
    (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem upper248 : score 2.48 0.74625 10 ≤ 0 := by
  have h := certified (b := 62/25) (c := 74625/100000) (k := 10)
    (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem lower108 :
    0.257765 ≤ normalizedRatio 1 1.08 ∧ normalizedRatio 1 1.08 ≤ 1/2 := by
  have h := normalizedRatio_mem_rationalBounds (x := 27/25) (by norm_num) 7 1
  have h₁ : (257765/1000000 : ℚ) ≤ (normalizedRationalBounds (27/25) 7 1).1 := by decide +kernel
  have h₂ : (normalizedRationalBounds (27/25) 7 1).2 ≤ (1/2 : ℚ) := by decide +kernel
  have he : ((257765/1000000 : ℚ) : ℝ) ≤ normalizedRatio 1 ((27/25 : ℚ) : ℝ) ∧
      normalizedRatio 1 ((27/25 : ℚ) : ℝ) ≤ ((1/2 : ℚ) : ℝ) :=
    ⟨le_trans (Rat.cast_le.mpr h₁) h.1,le_trans h.2 (Rat.cast_le.mpr h₂)⟩
  norm_num at he ⊢
  exact he

theorem lower155 :
    0.353731 ≤ normalizedRatio 1 1.55 ∧ normalizedRatio 1 1.55 ≤ 1/2 := by
  have h := normalizedRatio_mem_rationalBounds (x := 31/20) (by norm_num) 7 1
  have h₁ : (353731/1000000 : ℚ) ≤ (normalizedRationalBounds (31/20) 7 1).1 := by decide +kernel
  have h₂ : (normalizedRationalBounds (31/20) 7 1).2 ≤ (1/2 : ℚ) := by decide +kernel
  have he : ((353731/1000000 : ℚ) : ℝ) ≤ normalizedRatio 1 ((31/20 : ℚ) : ℝ) ∧
      normalizedRatio 1 ((31/20 : ℚ) : ℝ) ≤ ((1/2 : ℚ) : ℝ) :=
    ⟨le_trans (Rat.cast_le.mpr h₁) h.1,le_trans h.2 (Rat.cast_le.mpr h₂)⟩
  norm_num at he ⊢
  exact he

theorem lower220 :
    0.464479 ≤ normalizedRatio 1 2.20 ∧ normalizedRatio 1 2.20 ≤ 1/2 := by
  have h := normalizedRatio_mem_rationalBounds (x := 11/5) (by norm_num) 7 1
  have h₁ : (464479/1000000 : ℚ) ≤ (normalizedRationalBounds (11/5) 7 1).1 := by decide +kernel
  have h₂ : (normalizedRationalBounds (11/5) 7 1).2 ≤ (1/2 : ℚ) := by decide +kernel
  have he : ((464479/1000000 : ℚ) : ℝ) ≤ normalizedRatio 1 ((11/5 : ℚ) : ℝ) ∧
      normalizedRatio 1 ((11/5 : ℚ) : ℝ) ≤ ((1/2 : ℚ) : ℝ) :=
    ⟨le_trans (Rat.cast_le.mpr h₁) h.1,le_trans h.2 (Rat.cast_le.mpr h₂)⟩
  norm_num at he ⊢
  exact he

theorem upper244 : score 2.44 0.74240 10 ≤ 0 := by
  have h := certified (b := 61/25) (c := 74240/100000) (k := 10)
    (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem lower109 :
    0.259938 ≤ normalizedRatio 1 1.09 ∧ normalizedRatio 1 1.09 ≤ 1/2 := by
  have h := normalizedRatio_mem_rationalBounds (x := 109/100) (by norm_num) 7 1
  have h₁ : (259938/1000000 : ℚ) ≤ (normalizedRationalBounds (109/100) 7 1).1 := by decide +kernel
  have h₂ : (normalizedRationalBounds (109/100) 7 1).2 ≤ (1/2 : ℚ) := by decide +kernel
  have he : ((259938/1000000 : ℚ) : ℝ) ≤ normalizedRatio 1 ((109/100 : ℚ) : ℝ) ∧
      normalizedRatio 1 ((109/100 : ℚ) : ℝ) ≤ ((1/2 : ℚ) : ℝ) :=
    ⟨le_trans (Rat.cast_le.mpr h₁) h.1,le_trans h.2 (Rat.cast_le.mpr h₂)⟩
  norm_num at he ⊢
  exact he

theorem lower244 :
    0.499050 ≤ normalizedRatio 1 2.44 ∧ normalizedRatio 1 2.44 ≤ 1/2 := by
  have h := normalizedRatio_mem_rationalBounds (x := 61/25) (by norm_num) 7 1
  have h₁ : (499050/1000000 : ℚ) ≤ (normalizedRationalBounds (61/25) 7 1).1 := by decide +kernel
  have h₂ : (normalizedRationalBounds (61/25) 7 1).2 ≤ (1/2 : ℚ) := by decide +kernel
  have he : ((499050/1000000 : ℚ) : ℝ) ≤ normalizedRatio 1 ((61/25 : ℚ) : ℝ) ∧
      normalizedRatio 1 ((61/25 : ℚ) : ℝ) ≤ ((1/2 : ℚ) : ℝ) :=
    ⟨le_trans (Rat.cast_le.mpr h₁) h.1,le_trans h.2 (Rat.cast_le.mpr h₂)⟩
  norm_num at he ⊢
  exact he

end Bounds

end TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin
