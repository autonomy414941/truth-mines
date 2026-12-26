module

public import TruthMines.Results.HybridDensity.Vertical
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Contour estimates with a variable gap from minus one -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open Finset Complex
open scoped ComplexConjugate

open TruthMines.Results.HybridDensity
open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open MeasureTheory

open scoped Nat

def decay (δ : ℝ) (k : ℕ) : ℝ := (k ! : ℝ) * (2 / δ) ^ k

theorem decay_pos {δ : ℝ} (hδ : 0 < δ) (k : ℕ) : 0 < decay δ k := by
  unfold decay
  positivity

theorem kernel_decay {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) {k l : ℕ} (hl : l ≤ k)
    {z : ℂ} (hz : δ - 1 ≤ z.re) :
    ‖rieszNumerator k z‖ ≤ decay δ k / (1 + |z.im|) ^ l := by
  have hh (j : ℕ) : (1 + |z.im|) / (2 / δ) ≤ ‖z + (j : ℂ) + 1‖ := by
    have h1 := Complex.re_le_norm (z + (j : ℂ) + 1)
    have h2 := Complex.abs_im_le_norm (z + (j : ℂ) + 1)
    simp only [add_re, natCast_re, one_re, add_im, natCast_im, add_zero, one_im] at h1 h2
    rw [div_div_eq_mul_div, div_le_iff₀ (by norm_num)]
    linarith [mul_le_of_le_one_right (abs_nonneg z.im) hδ', Nat.cast_nonneg (α := ℝ) j]
  have hprod : ((1 + |z.im|) / (2 / δ)) ^ k ≤ ∏ j ∈ range k, ‖z + (j : ℂ) + 1‖ :=
    (by simp only [prod_const, card_range] : ((1 + |z.im|) / (2 / δ)) ^ k =
      ∏ _j ∈ range k, ((1 + |z.im|) / (2 / δ))).trans_le
      (prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => hh j))
  refine le_trans ?_ (div_le_div_of_nonneg_left (decay_pos hδ k).le
    (by positivity) (pow_le_pow_right₀ (by simp) hl))
  rw [rieszNumerator, norm_div, Complex.norm_natCast, norm_prod, decay,
    ← div_div_eq_mul_div, ← div_pow]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hprod

theorem kernel_mul {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {k m : ℕ} (hk : m + 2 ≤ k) {z : ℂ} (hz : δ - 1 ≤ z.re)
    {f : ℂ} {B : ℝ} (hB : 0 ≤ B) (hf : ‖f‖ ≤ B * (1 + |z.im|) ^ m) :
    ‖f * rieszNumerator k z‖ ≤ B * decay δ k / (1 + |z.im|) ^ 2 := by
  rw [norm_mul]
  refine (mul_le_mul hf (kernel_decay hδ hδ' hk hz) (norm_nonneg _)
    (by positivity)).trans (le_of_eq ?_)
  rw [pow_add]
  have ht : 0 < 1 + |z.im| := by positivity
  field_simp

theorem smooth_zero_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    {k m : ℕ} (hk : m + 2 ≤ k) {s : ℂ} (hs : 1 / 2 ≤ s.re) (hs' : s.re ≤ 1)
    {F : ℂ → ℂ} (hf : Differentiable ℂ F) (hf0 : F s = 0)
    {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ z : ℂ, δ - s.re ≤ z.re → z.re ≤ 2 → ‖F (s + z)‖ ≤ B * (1 + |z.im|) ^ m)
    {Y : ℝ} (hY : 1 ≤ Y) :
    ‖verticalIntegral (smoothIntegrand F k s Y) 2‖ ≤
      intBound * (4 * (Y ^ (δ - s.re) * B * decay δ k)) := by
  let H := fun z : ℂ => (Y : ℂ) ^ z * F (s + z) * rieszNumerator k z
  have hY0 : 0 < Y := by linarith
  have hd : DifferentiableOn ℂ H {z : ℂ | δ - s.re ≤ z.re ∧ z.re ≤ 2} := by
    exact ((differentiable_id.const_cpow (.inl (ofReal_ne_zero.mpr hY0.ne'))).mul
      (hf.comp ((differentiable_const s).add differentiable_id))).differentiableOn.mul
        ((differentiableOn_rieszNumerator k).mono fun z hz => show -1 < z.re by linarith [hz.1])
  have hb (z : ℂ) (hz : δ - s.re ≤ z.re) (hz' : z.re ≤ 2) :
      ‖H z‖ ≤ Y ^ z.re * B * decay δ k / (1 + |z.im|) ^ 2 := by
    refine kernel_mul hδ (by linarith) hk (by linarith) (by positivity) ?_
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hY0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg z hz hz') (by positivity)
  have hD := decay_pos hδ k
  have hbound (z : ℂ) (hz : δ - s.re ≤ z.re) (hz' : z.re ≤ 2) :
      ‖H z‖ ≤ Y ^ (2:ℝ) * B * decay δ k / (1 + |z.im|) ^ 2 := by
    refine (hb z hz hz').trans ?_
    gcongr
  have he := (vertical_shift_single_pole (F := H) (by linarith)
    (by linarith) (by norm_num) (by positivity) hd hbound).2.2
  have heq : smoothIntegrand F k s Y = fun z => H z / z := by
    funext z
    rw [smoothIntegrand, rieszMellinKernel_eq, ← mul_div_assoc]
  have hzero : H 0 = 0 := by simp [H,hf0]
  rw [heq, he, hzero, add_zero]
  apply norm_vertical_le
  intro t
  let z := line (δ - s.re) t
  have hr : z.re = δ - s.re := line_re _ _
  have hn : 1 / 4 ≤ ‖z‖ := by linarith [(abs_le.mp (abs_re_le_norm z)).1]
  have hz : ‖H z‖ ≤ Y ^ (δ - s.re) * B * decay δ k / (1 + |t|) ^ 2 := by
    simpa [z] using hb z hr.ge (by linarith)
  change ‖H z / z‖ ≤ _
  rw [norm_div]
  refine (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hn).trans ?_
  apply (div_le_div_of_nonneg_right hz (by norm_num : (0:ℝ) ≤ 1/4)).trans
  exact le_of_eq (by ring)

end TruthMines.Results.CuspidalDensity
