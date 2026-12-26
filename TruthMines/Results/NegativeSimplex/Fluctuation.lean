module

public import TruthMines.Results.NegativeSimplex.Replacement

/-!
# A uniform variance bound for the squared positive Gaussian maximum
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

open Quantization Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "G" => stdGaussian V
local notation "q" => (Fintype.card ι : ℝ)
local notation "e" => EuclideanSpace.basisFun ι ℝ

def peakSq (x : V) := posSq (top x)

omit [DecidableEq ι] in
theorem top_fourth_int : Integrable (fun x : V => top x ^ 4) G := fourth_int (top_lp (by norm_num))

omit [DecidableEq ι] in
theorem peakSq_lp : MemLp (peakSq (ι := ι)) 2 G := by
  have hh : MemLp (fun x : V => top x ^ 2) 2 G := by
    apply (memLp_two_iff_integrable_sq (top_cont.pow 2).aestronglyMeasurable).mpr
    simp only [Pi.pow_apply, ← pow_mul]
    exact top_fourth_int
  refine hh.mono' (by unfold peakSq posSq; exact ((top_cont.max continuous_const).pow 2).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ peakSq x from sq_nonneg _)]
  exact posSq_le _

omit [DecidableEq ι] in
private theorem mixed_int {f : V → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x => f x ^ 4) G) :
    Integrable (fun p : V × V => excess (f p.1) (top p.2)) ((G).prod G) := by
  apply (measurePreserving_fst.integrable_comp_of_integrable hi).mono'
  · have hm := top_cont (ι := ι) |>.measurable
    unfold excess posSq
    fun_prop
  · refine ae_of_all _ fun p => ?_
    rw [norm_eq_abs, abs_of_nonneg (excess_nonneg ..)]
    exact excess_le ..

private theorem excess_mean :
    (∫ p : V × V, excess (top p.1) (top p.2) ∂(G).prod G) ≤ 8 := by
  have hw (i : ι) : Integrable (fun p : V × V => excess (p.1 i) (top p.2)) ((G).prod G) :=
    mixed_int (ι := ι) (f := fun x => x i) (by fun_prop) (coord_fourth i)
  have he (p : V × V) : excess (top p.1) (top p.2) ≤ ∑ i, excess (p.1 i) (top p.2) := by
    obtain ⟨i,hi⟩ := top_eq p.1
    rw [hi]
    exact single_le_sum (f := fun i => excess (p.1 i) (top p.2))
      (fun _ _ => excess_nonneg ..) (mem_univ i)
  apply le_trans (integral_mono (mixed_int top_cont.measurable top_fourth_int)
    (integrable_finsetSum univ fun i _ => hw i) he)
  rw [integral_finsetSum _ (fun i _ => hw i)]
  have hh (i : ι) :
      (∫ p : V × V, excess (p.1 i) (top p.2) ∂(G).prod G) ≤ 8 * (1/q) := by
    rw [integral_prod_symm _ (hw i)]
    exact challenge i
  apply le_trans (sum_le_sum (s := univ) (fun i _ => hh i))
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact le_of_eq (by field_simp)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem square_int_of_lp {f : Ω → ℝ} (h : MemLp f 2 μ) :
    Integrable (fun x => f x ^ 2) μ := (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h

theorem shift_square {f : Ω → ℝ} (hf : MemLp f 2 μ) (a : ℝ) :
    (∫ x, (f x-a)^2 ∂μ) = (∫ x, f x ^ 2 ∂μ) - 2*a*(∫ x, f x ∂μ) + a^2 := by
  have h₁ := square_int_of_lp hf
  have h₂ := (hf.integrable (by norm_num)).const_mul (2*a)
  have he : Integrable (fun x => f x ^ 2 - 2*a*f x) μ := h₁.sub h₂
  simp_rw [show ∀ x : ℝ, (x-a)^2 = x^2-2*a*x+a^2 from fun x => by ring]
  rw [integral_add he (integrable_const _), integral_sub h₁ h₂, integral_const_mul]
  simp

private theorem diff_sq {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∫ p : Ω × Ω, (f p.1-f p.2)^2 ∂μ.prod μ) =
    2 * ∫ x, (f x - ∫ z, f z ∂μ)^2 ∂μ := by
  have hh : Integrable (fun p : Ω × Ω => (f p.1 - f p.2)^2) (μ.prod μ) :=
    square_int_of_lp ((hf.comp_measurePreserving measurePreserving_fst).sub
      (hf.comp_measurePreserving measurePreserving_snd))
  rw [integral_prod_symm _ hh]
  simp_rw [shift_square hf]
  have hi := hf.integrable (by norm_num)
  let a := ∫ z, f z ∂μ
  let b := ∫ z, f z ^ 2 ∂μ
  have ht : Integrable (fun x => b - 2 * f x * a) μ :=
    (integrable_const b).sub ((hi.const_mul 2).mul_const a)
  rw [integral_add ht (square_int_of_lp hf), integral_sub (integrable_const _)
    ((hi.const_mul 2).mul_const _), integral_mul_const, integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  unfold a b
  ring

theorem peakSq_fluctuation :
    (∫ x : V, (peakSq x - ∫ z, peakSq z ∂G)^2 ∂G) ≤ 8 := by
  have hi := mixed_int (ι := ι) top_cont.measurable top_fourth_int
  have hh := hi.swap
  have hw (x y : ℝ) : (posSq x - posSq y)^2 = excess x y + excess y x := by
    unfold excess
    rcases le_total (posSq x) (posSq y) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring
  have he := diff_sq (peakSq_lp (ι := ι))
  simp only [peakSq, hw] at he
  have h₂ : Integrable (fun p : V × V => excess (top p.2) (top p.1)) ((G).prod G) := hh
  rw [integral_add hi h₂, integral_prod_symm _ hi, integral_prod _ h₂] at he
  have h := excess_mean (ι := ι)
  rw [integral_prod_symm _ hi] at h
  unfold peakSq
  linarith
