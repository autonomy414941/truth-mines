module

public import TruthMines.Results.Quantization.Radial

/-!
# Reduction of every centered equidistant code to the radial optimization
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable [Nonempty ι]

omit [DecidableEq ι] [Nonempty ι] in
theorem Regular.scale {c : ι → E} (hc : Regular c) (a : ℝ) :
    Regular (fun i => a • c i) := by
  constructor
  · rw [← smul_sum, hc.center, smul_zero]
  · intro i j k l hij hkl
    rw [← smul_sub, ← smul_sub, norm_smul, norm_smul, hc.side i j k l hij hkl]

omit [DecidableEq ι] [Nonempty ι] in
theorem gram_center {c : ι → E} {d : ι → F} (h : ∀ i j, ⟪c i,c j⟫ = ⟪d i,d j⟫)
    (hd : ∑ i, d i = 0) : ∑ i, c i = 0 := by
  have he : ⟪∑ i, c i,∑ i, c i⟫ = ⟪∑ i, d i,∑ i, d i⟫ := by
    simp only [sum_inner, inner_sum, h]
  rw [hd, inner_zero_right] at he
  exact inner_self_eq_zero.mp he

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem gram_side {c : ι → E} {d : ι → F} (h : ∀ i j, ⟪c i,c j⟫ = ⟪d i,d j⟫)
    (i j : ι) : ‖c i-c j‖^2 = ‖d i-d j‖^2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, h]

omit [DecidableEq ι] [Nonempty ι] in
private theorem centered_squares {c : ι → E} (hc : ∑ i, c i = 0) (i : ι) :
    (∑ j, ‖c i-c j‖^2) = (Fintype.card ι:ℝ) * ‖c i‖^2 + ∑ j, ‖c j‖^2 := by
  simp only [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← mul_sum, ← inner_sum, hc, inner_zero_right, mul_zero, sub_zero]

omit [DecidableEq ι] in
theorem centered_gram {c : ι → E} {d : ι → F} (hc : ∑ i, c i = 0) (hd : ∑ i, d i = 0)
    (h : ∀ i j, ‖c i-c j‖^2 = ‖d i-d j‖^2) (i j : ι) : ⟪c i,c j⟫ = ⟪d i,d j⟫ := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he (k : ι) := (centered_squares hc k).symm.trans
    ((sum_congr rfl fun l _ => h k l).trans (centered_squares hd k))
  have hs := sum_congr (s₁ := Finset.univ) rfl fun k _ => he k
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hs
  have hu : ∑ k, ‖c k‖^2 = ∑ k, ‖d k‖^2 := mul_left_cancel₀ hn (by linarith)
  have he' (k : ι) : ‖c k‖^2 = ‖d k‖^2 := mul_left_cancel₀ hn (by linarith [he k])
  have H := h i j
  rw [norm_sub_sq_real, norm_sub_sq_real, he' i, he' j] at H
  linarith

variable [Nontrivial ι]

theorem Regular.template {c : ι → E} (hc : Regular c) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ i j, ⟪c i,c j⟫ = ⟪a • vertex i,a • vertex j⟫ := by
  obtain ⟨k, l, hkl⟩ := exists_pair_ne ι
  let a := √(‖c k-c l‖^2/2)
  refine ⟨a, sqrt_nonneg _, centered_gram hc.center (vertex_regular.scale a).center ?_⟩
  intro i j
  by_cases h : i = j
  · simp [h]
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, vertex_side h,
    hc.side i j k l h hkl, show a^2 = ‖c k-c l‖^2/2 from sq_sqrt (by positivity)]
  ring

theorem Regular.value_le [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {c : ι → E} (hc : Regular c) : value c ≤ optimum ι := by
  obtain ⟨a, ha, he⟩ := hc.template
  rw [gram_value (d := fun i => a • vertex i) he, radial ha]
  exact radial_le a

end TruthMines.Results.Quantization
