module

public import TruthMines.Results.CuspidalDensity.Mask
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Size, convergence and reciprocal estimates -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open Finset Complex
open scoped ComplexConjugate

variable {q : Scale} {u v : ℕ → ℂ} {δ T X : ℝ} {s f : ℂ}

theorem Scale.one_le (q : Scale) (a : Mode) : 1 ≤ (q.size a : ℝ) := by
  exact_mod_cast (q.size_pos a : 1 ≤ _)

theorem pair_norm (q : Scale) (u v : ℕ → ℂ) (s : ℂ) (a : Mode) :
    ‖pairTerm q u v s a‖ =
      mass a * (‖monomial u a‖ * ‖monomial v a‖) * (q.size a : ℝ) ^ (-s.re) := by
  simp only [pairTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mass_pos _),
    RCLike.norm_conj, norm_natCast_cpow_of_pos (q.size_pos a), neg_re]

theorem pair_basic (q : Scale) (u v : ℕ → ℂ) (δ : ℝ) (a : Mode) :
    mass a * (‖monomial u a‖ * ‖monomial v a‖) * (q.size a : ℝ) ^ (-(1+δ)) ≤
    diagonalTerm q u δ a + diagonalTerm q v δ a := by
  have ha : ‖monomial u a‖ * ‖monomial v a‖ ≤
      ‖monomial u a‖ ^ 2 + ‖monomial v a‖ ^ 2 := by
    nlinarith [sq_nonneg (‖monomial u a‖ - ‖monomial v a‖)]
  have hb : (1:ℝ) ≤ 4 ^ degree a := one_le_pow₀ (by norm_num)
  have hd := mass_pos a
  rw [Real.rpow_neg (q.size_cast a).le, ← div_eq_mul_inv, diagonalTerm, diagonalTerm,
    ← add_div, ← mul_add]
  gcongr
  exact le_mul_of_one_le_left hd.le hb

theorem pair_majorant (q : Scale) (u v : ℕ → ℂ) {s : ℂ} {δ : ℝ} (hs : 1 + δ ≤ s.re)
    (a : Mode) : ‖pairTerm q u v s a‖ ≤ diagonalTerm q u δ a + diagonalTerm q v δ a := by
  rw [pair_norm]
  have := mass_pos a
  refine le_trans ?_ (pair_basic _ _ _ _ _)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (q.one_le _)
    (neg_le_neg hs)) (by positivity)

theorem Small.pair (hu : Small q u δ T) (hv : Small q v δ T)
    (hs : 1 + δ ≤ s.re) :
    (Summable fun a => ‖pairTerm q u v s a‖) ∧ (∑' a, ‖pairTerm q u v s a‖) ≤ 2 * T ^ δ := by
  have h := hu.1.add hv.1
  have h' := Summable.of_nonneg_of_le (fun a => norm_nonneg _) (pair_majorant q u v hs) h
  refine ⟨h', (h'.tsum_le_tsum (pair_majorant q u v hs) h).trans ?_⟩
  rw [hu.1.tsum_add hv.1]
  linarith [hu.2,hv.2]

theorem reciprocal_bound (hu : Small q u δ T) (hv : Small q v δ T)
    (hs : 1 + δ ≤ s.re) (hf : HasSum (pairTerm q u v s) f) : 1 ≤ 2 * T ^ δ * ‖f‖ := by
  obtain ⟨h1,h2⟩ := hu.pair hv hs
  let b := fun a => (sign a : ℂ) * pairTerm q u v s a
  have he (a : Mode) : ‖b a‖ = ‖pairTerm q u v s a‖ := by
    simp [b]
  have h3 : Summable fun a => ‖b a‖ := by simp_rw [he]; exact h1
  have h4 : HasSum (fun a => (mask sign a : ℂ) * pairTerm q u v s a) 1 := by
    have ha (a : Mode) (h : a ∉ ({0} : Finset Mode)) :
        (mask sign a : ℂ) * pairTerm q u v s a = 0 := by
      simp [mask_sign,show a ≠ 0 by simpa using h]
    simpa [mask_sign] using hasSum_sum_of_ne_finset_zero ha
  have h5 : (∑' a, b a) * f = 1 := (mask_hasSum (w := sign) hf h3.of_norm.hasSum h1 h3).unique h4
  have h6 : ‖∑' a, b a‖ ≤ 2 * T ^ δ := by
    apply (norm_tsum_le_tsum_norm h3).trans
    simp_rw [he]
    exact h2
  simpa [← norm_mul, h5] using mul_le_mul_of_nonneg_right h6 (norm_nonneg f)

/-- The partial reciprocal series. -/
def short (q : Scale) (u v : ℕ → ℂ) (X : ℝ) (s : ℂ) : ℂ :=
  ∑ a ∈ q.box X, (sign a : ℂ) * pairTerm q u v s a

theorem short_differentiable (q : Scale) (u v : ℕ → ℂ) (X : ℝ) :
    Differentiable ℂ (short q u v X) := by
  unfold short pairTerm
  apply Differentiable.fun_sum
  intro a _
  fun_prop (disch := exact Or.inl (q.ne a))

theorem short_norm (hu : Small q u δ T) (hv : Small q v δ T) (hX : 1 ≤ X)
    (hs : δ ≤ s.re) : ‖short q u v X s‖ ≤ 2 * X * T ^ δ := by
  have hX0 : 0 ≤ X := by linarith
  have ha (a : Mode) (h : a ∈ q.box X) :
      ‖(sign a : ℂ) * pairTerm q u v s a‖ ≤
      X * (diagonalTerm q u δ a + diagonalTerm q v δ a) := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sign, one_mul, pair_norm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pair_basic _ _ _ _ _) hX0)
    rw [mul_left_comm X]
    have := mass_pos a
    have hb : (q.size a : ℝ) ^ (-s.re) ≤ (q.size a : ℝ) ^ (1 + -(1+δ)) :=
      Real.rpow_le_rpow_of_exponent_le (q.one_le a) (by linarith)
    rw [Real.rpow_add (q.size_cast a), Real.rpow_one] at hb
    exact mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right ((q.mem_box _ _).1 h)
      (by positivity))) (by positivity)
  have hl (x : ℕ → ℂ) (hx : Small q x δ T) :
      ∑ a ∈ q.box X, diagonalTerm q x δ a ≤ T ^ δ := by
    refine (hx.1.sum_le_tsum _ (fun a _ => ?_)).trans hx.2
    have := mass_pos a
    unfold diagonalTerm
    positivity
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum ha).trans
  rw [← Finset.mul_sum, sum_add_distrib, mul_comm 2 X, mul_assoc X 2]
  exact mul_le_mul_of_nonneg_left (by linarith [hl u hu, hl v hv]) hX0

theorem short_product (hu : Small q u δ T) (hv : Small q v δ T)
    (hs : 1 + δ ≤ s.re) (hf : HasSum (pairTerm q u v s) f) (X : ℝ) :
    HasSum (fun a => (mask (cut q X) a : ℂ) * pairTerm q u v s a)
      (short q u v X s * f) := by
  have h (a : Mode) (ha : a ∉ q.box X) :
      (cut q X a : ℂ) * pairTerm q u v s a = 0 := by simp [cut,ha]
  have hg : HasSum (fun a => (cut q X a : ℂ) * pairTerm q u v s a) (short q u v X s) := by
    have he : short q u v X s = ∑ a ∈ q.box X, (cut q X a : ℂ) * pairTerm q u v s a := by
      apply sum_congr rfl
      intro a ha
      simp [cut,ha]
    rw [he]
    exact hasSum_sum_of_ne_finset_zero h
  exact mask_hasSum hf hg (hu.pair hv hs).1
    (hasSum_sum_of_ne_finset_zero (s := q.box X) (fun a ha => norm_eq_zero.mpr (h a ha))).summable

end TruthMines.Results.CuspidalDensity
