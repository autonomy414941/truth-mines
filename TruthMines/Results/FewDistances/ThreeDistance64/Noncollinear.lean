module

public import TruthMines.Results.FewDistances.ThreeDistance64.MetricReduction

/-! # A strict ultrametric has no three distinct collinear marks -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Three distinct collinear marks have a unique longest side, incompatible
with the three ultrametric inequalities. -/
theorem not_collinear_of_ultrametric {a b x : E} (hab : b ≠ a) (hxa : x ≠ a) (hxb : x ≠ b)
    (hu₀ : ‖b-a‖ ≤ max ‖x-a‖ ‖x-b‖)
    (hu₁ : ‖x-a‖ ≤ max ‖x-b‖ ‖b-a‖)
    (hu₂ : ‖x-b‖ ≤ max ‖x-a‖ ‖b-a‖)
    (t : ℝ) : x ≠ a + t • (b-a) := by
  intro ht
  let d := ‖b-a‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hz : t ≠ 0 := fun h => hxa (by simpa [h] using ht)
  have ho : t ≠ 1 := fun h => hxb (by
    rw [ht, h, one_smul]
    abel)
  have h1 : x-a = t • (b-a) := by rw [ht]; abel
  have h2 : x-b = (t-1) • (b-a) := by rw [ht]; module
  have h1' : ‖x-a‖ = |t| * d := by rw [h1,norm_smul,Real.norm_eq_abs]
  have h2' : ‖x-b‖ = |t-1| * d := by rw [h2,norm_smul,Real.norm_eq_abs]
  change d ≤ max ‖x-a‖ ‖x-b‖ at hu₀
  change ‖x-a‖ ≤ max ‖x-b‖ d at hu₁
  change ‖x-b‖ ≤ max ‖x-a‖ d at hu₂
  rw [h1',h2'] at hu₀ hu₁ hu₂
  by_cases hneg : t < 0
  · rw [abs_of_neg hneg, abs_of_neg (show t-1 < 0 by linarith)] at hu₂
    apply (not_lt_of_ge hu₂)
    apply max_lt
    · nlinarith only [hd]
    · nlinarith only [mul_pos (neg_pos.mpr hneg) hd]
  · have htp : 0 < t := lt_of_le_of_ne (le_of_not_gt hneg) hz.symm
    by_cases teach : 1 < t
    · rw [abs_of_pos htp, abs_of_pos (sub_pos.mpr teach)] at hu₁
      apply (not_lt_of_ge hu₁)
      apply max_lt
      · nlinarith only [hd]
      · nlinarith only [mul_pos (sub_pos.mpr teach) hd]
    · have hlt : t < 1 := lt_of_le_of_ne (le_of_not_gt teach) ho
      rw [abs_of_pos htp, abs_of_neg (show t-1 < 0 by linarith)] at hu₀
      apply (not_lt_of_ge hu₀)
      apply max_lt
      · nlinarith only [mul_pos (sub_pos.mpr hlt) hd]
      · nlinarith only [mul_pos htp hd]

end TruthMines.FewDistances.ThreeDistance64
