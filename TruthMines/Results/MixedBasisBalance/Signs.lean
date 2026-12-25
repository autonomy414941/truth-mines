module

public import TruthMines.Results.MixedBasisBalance.Witnesses
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Averaging over signs

Expand a cosine in the multilinear basis of sign monomials. This gives both
the error estimate for changing signs on groups and the exact average over
independent signs. We allow a constant phase for the localization argument.
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MixedBasisBalance
open Finset Real
open scoped BigOperators Classical

variable {I G : Type} [Fintype I] [Fintype G] [DecidableEq G] {n : ℕ}

private def coefficient (a : I → ℝ) (β : ℝ) (s : Finset I) : ℝ :=
  (Complex.exp (β * Complex.I) * ((∏ i ∈ s, (sin (a i) : ℂ) * Complex.I) *
     ∏ i ∈ univ \ s, (cos (a i) : ℂ))).re

private theorem coefficient_bound {a : I → ℝ} {u : ℝ} (ha : ∀ i, |a i| ≤ u)
    (β : ℝ) (s : Finset I) : |coefficient a β s| ≤ u ^ s.card := by
  refine (Complex.abs_re_le_norm _).trans ?_
  simp only [norm_mul, norm_prod, Complex.norm_exp_ofReal_mul_I,
    one_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (∏ _i ∈ s, u) * ∏ _i ∈ univ \ s, (1:ℝ) := by
      exact mul_le_mul
        (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ =>
          Real.abs_sin_le_abs.trans (ha i))
        (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => abs_cos_le_one _)
        (prod_nonneg fun _ _ => abs_nonneg _)
        (prod_nonneg fun i _ => (abs_nonneg _).trans (ha i))
    _ = _ := by simp

private theorem exp_sign (a w : ℝ) (hw : |w| = 1) :
    Complex.exp ((↑(w * a) : ℂ) * Complex.I) =
      (sin a : ℂ) * Complex.I * w + (cos a : ℂ) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  rcases (abs_eq zero_le_one).mp hw with rfl|rfl <;> simp [add_comm]

private theorem cos_expand (a w : I → ℝ) (hw : ∀ i, |w i| = 1) (β : ℝ) :
    cos (β + ∑ i, w i * a i) =
      ∑ s : Finset I, coefficient a β s * ∏ i ∈ s, w i := by
  rw [← Complex.exp_ofReal_mul_I_re, Complex.ofReal_add, add_mul, Complex.exp_add,
    Complex.ofReal_sum, sum_mul, Complex.exp_sum]
  simp_rw [fun i => exp_sign (a i) (w i) (hw i)]
  rw [prod_add, powerset_univ, mul_sum, Complex.re_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_mul_distrib, ← Complex.ofReal_prod, mul_right_comm _ (↑(∏ i ∈ s, w i) : ℂ),
    ← mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rfl

def bit (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem abs_bit (b : Bool) : |bit b| = 1 := by cases b <;> simp [bit]

private theorem bit_product (s : Finset G) (hs : s ≠ ∅) :
    (𝔼 σ : G → Bool, ∏ i ∈ s, bit (σ i)) = 0 := by
  have he := expect_pi_prod (fun i : G => fun b => if i ∈ s then bit b else 1)
  simp_rw [prod_ite_mem, univ_inter] at he
  rw [he]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hs
  apply prod_eq_zero (mem_univ i)
  simp [hi, expect_eq_sum_div_card, bit]

theorem cos_mean (a : G → ℝ) (β : ℝ) :
    (𝔼 σ : G → Bool, cos (β + ∑ i, bit (σ i) * a i)) = cos β * ∏ i, cos (a i) := by
  simp_rw [fun σ : G → Bool => cos_expand a (fun i => bit (σ i)) (fun _ => abs_bit _) β]
  rw [expect_sum_comm]
  simp_rw [← mul_expect]
  rw [sum_eq_single_of_mem ∅ (mem_univ _)]
  · simp only [prod_empty, Finset.expect_const (univ_nonempty), mul_one, coefficient,
      sdiff_empty, one_mul, ← Complex.ofReal_prod, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  · intro s _ hs
    rw [bit_product s hs, mul_zero]

private theorem signed_mean (v : I → Dual n) (a w : I → ℝ) (hw : ∀ i, |w i| = 1) :
    (𝔼 x, cos (∑ i, (w i * χ (v i) x) * a i)) =
      ∑ s ∈ reps v 0, coefficient a 0 s * ∏ i ∈ s, w i := by
  have he (x : Cube n) := cos_expand a (fun i => w i * χ (v i) x)
    (fun i => by simp [abs_mul, hw]) 0
  simp only [zero_add, prod_mul_distrib, char_prod, ← mul_assoc] at he
  simp_rw [he, expect_sum_comm, ← mul_expect, char_expect]
  simp [reps, sum_filter]

omit [Fintype G] [DecidableEq G] in
private theorem compare_signs (v : I → Dual n) (a : I → ℝ) {u : ℝ} (ha : ∀ i, |a i| ≤ u)
    (g : I → G) (σ : G → ℝ) (hσ : ∀ z, |σ z| = 1) :
    (𝔼 x, cos (∑ i, (σ (g i) * χ (v i) x) * a i)) -
      (𝔼 x, cos (∑ i, a i * χ (v i) x)) ≤ 2 * ∑ s ∈ changed v g σ, u ^ s.card := by
  have he := signed_mean v a (fun _ => 1) (by simp)
  simp only [one_mul, prod_const_one, mul_one, mul_comm (χ _ _)] at he
  rw [signed_mean v a (fun i => σ (g i)) (fun _ => hσ _), he,
    ← sum_sub_distrib, changed, sum_filter, mul_sum]
  apply sum_le_sum
  intro s _
  split_ifs with hs
  · rw [← mul_sub_one]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm 2]
    refine mul_le_mul (coefficient_bound ha 0 s) ?_ (abs_nonneg _) ((abs_nonneg _).trans
      (coefficient_bound ha 0 s))
    apply (abs_sub _ _).trans
    simp [abs_prod, hσ]
    norm_num
  · simp [not_ne_iff.mp hs]

theorem cos_nonneg_small {t : ℝ} (ht : |t| ≤ 1) : 0 ≤ cos t := by
  have hs := sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2
  linarith [Real.one_sub_sq_div_two_le_cos (x := t)]

private theorem group_average (g : I → G) (a : I → ℝ) {D : ℕ} {u : ℝ}
    (hd : ∀ z, (univ.filter fun i => g i = z).card ≤ D)
    (ha : ∀ i, |a i| ≤ u) (hu : 0 ≤ u) (hdu : D * u ≤ 1) :
    0 ≤ 𝔼 σ : G → Bool, cos (∑ i, bit (σ (g i)) * a i) := by
  let f (z : G) := ∑ i with g i = z, a i
  have he (σ : G → Bool) : ∑ i, bit (σ (g i)) * a i = 0 + ∑ z, bit (σ z) * f z := by
    rw [← sum_fiberwise univ g, zero_add]
    refine sum_congr rfl fun z _ => ?_
    unfold f
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  simp_rw [he, cos_mean, Real.cos_zero, one_mul]
  apply prod_nonneg
  intro z _
  apply cos_nonneg_small
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ u (fun i _ => ha i)).trans ?_
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hd z) hu).trans hdu

/-- If the weight of the relations affected by every group sign change is
small and the groups are small, the real characteristic function is almost
nonnegative. -/
theorem cos_lower_of_changes (v : I → Dual n) (g : I → G) (a : I → ℝ)
    {D : ℕ} {u ε : ℝ} (hd : ∀ z, (univ.filter fun i => g i = z).card ≤ D)
    (ha : ∀ i, |a i| ≤ u) (hu : 0 ≤ u) (hdu : D * u ≤ 1)
    (hc : ∀ σ : G → ℝ, (∀ z, |σ z| = 1) → ∑ s ∈ changed v g σ, u ^ s.card ≤ ε/2) :
    -ε ≤ 𝔼 x, cos (∑ i, a i * χ (v i) x) := by
  let f (σ : G → Bool) (x : Cube n) := cos (∑ i, (bit (σ (g i)) * χ (v i) x) * a i)
  have hlo : 0 ≤ 𝔼 σ, 𝔼 x, f σ x := by
    rw [expect_comm]
    apply expect_nonneg
    intro x _
    simp only [f, mul_assoc]
    exact group_average g (fun i => χ (v i) x * a i) hd (by simpa [abs_mul]) hu hdu
  have hhi : (𝔼 σ, 𝔼 x, f σ x) ≤ (𝔼 x, cos (∑ i, a i * χ (v i) x)) + ε := by
    refine le_trans (b := 𝔼 _σ : G → Bool, ((𝔼 x, cos (∑ i, a i * χ (v i) x)) + ε))
      (expect_le_expect ?_) (by simp)
    intro σ _
    have h := compare_signs v a ha g (fun z => bit (σ z)) (fun _ => abs_bit _)
    unfold f
    linarith [hc (fun z => bit (σ z)) (fun _ => abs_bit _)]
  linarith

end TruthMines.Results.MixedBasisBalance
