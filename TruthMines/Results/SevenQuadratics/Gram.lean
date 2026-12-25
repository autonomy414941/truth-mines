module

public import TruthMines.Results.SevenQuadratics.Statement

/-! A finite Gram matrix estimate and elementary complex sum identities. -/

@[expose] public section

open Finset
open scoped Classical ComplexConjugate
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {α β : Type}

lemma real_cs (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (#s : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq s (fun _ ↦ 1) f

lemma complex_cs (s : Finset α) (f : α → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (#s : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  refine le_trans ?_ (real_cs s (fun i ↦ ‖f i‖))
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2

lemma expand_sq (s : Finset α) (f : α → ℂ) :
    ((‖∑ x ∈ s, f x‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ s, ∑ y ∈ s, f x * conj (f y) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul]
  simp only [mul_sum]

lemma ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]

lemma norm_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ = r := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]

/-- Rotate a complex number to its norm without increasing magnitudes. -/
def align (z : ℂ) : ℂ := conj z / ‖z‖

lemma norm_align (z : ℂ) : ‖align z‖ ≤ 1 := by
  rw [align,norm_div,Complex.norm_conj,norm_ofReal_of_nonneg (norm_nonneg _)]
  exact div_self_le_one _

lemma align_mul (z : ℂ) : align z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  have hh : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  rw [align, div_mul_eq_mul_div, mul_comm, ← ofReal_norm_sq, Complex.ofReal_pow,
    sq, mul_div_cancel_right₀ _ hh]

lemma align_sum (s : Finset α) (f : α → ℂ) :
    ‖∑ i ∈ s, align (f i) * f i‖ = ∑ i ∈ s, ‖f i‖ := by
  simp only [align_mul, ← Complex.ofReal_sum]
  exact norm_ofReal_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)

lemma gram_sum (s : Finset α) (t : Finset β) (g : α → β → ℂ) :
    ∑ x ∈ t, ‖∑ a ∈ s, g a x‖ ^ 2 ≤
      ∑ a ∈ s, ∑ b ∈ s, ‖∑ x ∈ t, g a x * conj (g b x)‖ := by
  have he : ((∑ x ∈ t, ‖∑ a ∈ s, g a x‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ s, ∑ b ∈ s, ∑ x ∈ t, g a x * conj (g b x) := by
    rw [Complex.ofReal_sum]
    simp_rw [expand_sq]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_comm
  have hp : 0 ≤ ∑ x ∈ t, ‖∑ a ∈ s, g a x‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← norm_ofReal_of_nonneg hp, he]
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ ↦ norm_sum_le _ _)

/-- Many vectors that correlate with the same bounded vector must have large
pairwise inner products on average. -/
lemma gram_bound (s : Finset α) (t : Finset β) (v : α → β → ℂ) (f : β → ℂ)
    (hf : ∀ x ∈ t, ‖f x‖ ≤ 1) :
    (∑ a ∈ s, ‖∑ x ∈ t, v a x * conj (f x)‖)^2 ≤
      (#t : ℝ) * ∑ a ∈ s, ∑ b ∈ s, ‖∑ x ∈ t, v a x * conj (v b x)‖ := by
  let c (a) := align (∑ x ∈ t, v a x * conj (f x))
  let w (a x) := c a * v a x
  have hh : ∑ a ∈ s, ‖∑ x ∈ t, v a x * conj (f x)‖ =
      ‖∑ x ∈ t, (∑ a ∈ s, w a x) * conj (f x)‖ := by
    rw [← align_sum s (fun a ↦ ∑ x ∈ t, v a x * conj (f x))]
    simp only [w,c,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  rw [hh]
  refine (complex_cs _ _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ x ∈ t, ‖∑ a ∈ s, w a x‖^2 := by
      refine sum_le_sum fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [norm_mul,Complex.norm_conj]
      exact mul_le_of_le_one_right (norm_nonneg _) (hf x hx)
    _ ≤ _ := gram_sum s t w
    _ ≤ _ := by
      refine sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ ?_
      have he : ∑ x ∈ t, w a x * conj (w b x) =
          c a * conj (c b) * ∑ x ∈ t, v a x * conj (v b x) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro x _
        simp only [w,map_mul]
        ring
      rw [he,norm_mul,norm_mul,Complex.norm_conj]
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((mul_le_of_le_one_left (norm_nonneg _) (norm_align _)).trans (norm_align _))

end TruthMines.Results.SevenQuadratics
