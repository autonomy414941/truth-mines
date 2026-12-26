module

public import TruthMines.Results.HybridDensity.Energy
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # The reciprocal series on the right and a finite mollifier -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity

open Complex Finset ArithmeticFunction DirichletCharacter
open scoped LSeries.notation

variable {d : ℕ} {F : Family d}

theorem twist_product (x : Twist) (a b : ArithmeticFunction ℂ) :
    twist x a ⍟ twist x b = twist x ⇑(a * b) := by
  have ht (f : ℕ → ℂ) : twist x f = (fun n : ℕ => x.χ n) * f := by
    funext n
    exact mul_comm _ _
  rw [ht, ht, ht, mul_convolution_distrib, ArithmeticFunction.coe_mul]

theorem twist_unit (x : Twist) : twist x (1 : ArithmeticFunction ℂ) = LSeries.delta := by
  funext n
  by_cases hn : n = 1
  · subst n
    simp [twist, LSeries.delta]
  · simp [twist, one_apply_ne hn, LSeries.delta, hn]

def weightTwo (a : ArithmeticFunction ℂ) : ℝ :=
  ∑' n : ℕ, ‖a n‖ / (n : ℝ) ^ 2

theorem weightTwo_nonneg (a : ArithmeticFunction ℂ) : 0 ≤ weightTwo a :=
  tsum_nonneg (fun n => by positivity)

theorem norm_twist_le (x : Twist) (a : ℕ → ℂ) (n : ℕ) : ‖twist x a n‖ ≤ ‖a n‖ := by
  rw [twist, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (x.χ.norm_le_one _)

theorem right_series {a : ArithmeticFunction ℂ} (ha : finiteMean (absolute a))
    (x : Twist) {s : ℂ} (hs : 2 ≤ s.re) :
    LSeriesSummable (twist x a) s ∧ ‖LSeries (twist x a) s‖ ≤ weightTwo a := by
  have hb (n : ℕ) : ‖LSeries.term (twist x a) s n‖ ≤ ‖a n‖ / (n : ℝ) ^ 2 := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [LSeries.norm_term_eq, ite_eq_right hn]
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    refine (div_le_div_of_nonneg_right (norm_twist_le _ _ _) (by positivity)).trans ?_
    rw [← Real.rpow_ofNat]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hn' hs)
  have ha' := summable_weight_two ha
  exact ⟨Summable.of_norm_bounded ha' hb, tsum_of_norm_bounded ha'.hasSum hb⟩

theorem Family.Admissible.right_upper (h : F.Admissible) {x : Twist}
    (hx : x ∈ F.twists) {s : ℂ} (hs : 2 ≤ s.re) : ‖F.L x s‖ ≤ weightTwo F.a := by
  rw [← (h.series x hx s (by linarith)).LSeries_eq]
  exact (right_series h.mean x hs).2

theorem Family.Admissible.right_lower (h : F.Admissible) {x : Twist}
    (hx : x ∈ F.twists) {s : ℂ} (hs : 2 ≤ s.re) :
    1 ≤ ‖F.L x s‖ * weightTwo F.b := by
  obtain ⟨hsb, hnb⟩ := right_series h.invMean x hs
  have hsa : LSeriesHasSum (twist x F.a) s (F.L x s) := h.series x hx s (by linarith)
  have he := (hsa.convolution hsb.LSeriesHasSum).LSeries_eq
  rw [twist_product, h.inverse, twist_unit, LSeries_delta, Pi.one_apply] at he
  have he' := congrArg norm he
  rw [norm_one, norm_mul] at he'
  exact he'.le.trans (mul_le_mul_of_nonneg_left hnb (norm_nonneg _))

def moll (b : ArithmeticFunction ℂ) (x : Twist) (X : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊X⌋₊, twist x b n * (n : ℂ) ^ (-s)

theorem differentiable_moll (b : ArithmeticFunction ℂ) (x : Twist) (X : ℝ) :
    Differentiable ℂ (moll b x X) := by
  unfold moll
  apply Differentiable.fun_sum
  intro n hn
  have h := (mem_Icc.mp hn).1
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact (differentiable_id.neg.const_cpow (.inl hn')).const_mul _

theorem series_moll (b : ArithmeticFunction ℂ) (x : Twist)
    {X : ℝ} (hX : 0 ≤ X) (s : ℂ) :
    LSeriesHasSum (twist x (trunc b X)) s (moll b x X s) := by
  change HasSum (LSeries.term (twist x (trunc b X)) s) _
  have he : moll b x X s = ∑ n ∈ Icc 1 ⌊X⌋₊, LSeries.term (twist x (trunc b X)) s n := by
    refine sum_congr rfl (fun n hn => ?_)
    obtain ⟨h1, hn'⟩ := mem_Icc.mp hn
    have hle := (Nat.le_floor_iff hX).mp hn'
    rw [LSeries.term_of_ne_zero (by omega : n ≠ 0), div_eq_mul_inv, cpow_neg]
    simp [twist, trunc, hle]
  rw [he]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have h : ¬(n : ℝ) ≤ X :=
    fun hle => hn (mem_Icc.mpr ⟨by omega, (Nat.le_floor_iff hX).mpr hle⟩)
  simp [LSeries.term_of_ne_zero hn0, twist, trunc, h]

theorem Family.Admissible.series_product (h : F.Admissible) {x : Twist}
    (hx : x ∈ F.twists) {X : ℝ} (hX : 0 ≤ X) (s : ℂ) (hs : 1 < s.re) :
    LSeriesHasSum (twist x ⇑(F.a * trunc F.b X)) s (F.L x s * moll F.b x X s) := by
  rw [← twist_product]
  exact (show LSeriesHasSum (twist x F.a) s _ from h.series _ hx s hs).convolution
    (series_moll _ _ hX _)

theorem norm_moll_le {b : ArithmeticFunction ℂ} (hb : finiteMean (absolute b)) (x : Twist)
    {X : ℝ} (hX : 0 ≤ X) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖moll b x X s‖ ≤ weightTwo b * X ^ 2 := by
  have h := (summable_weight_two hb).sum_le_tsum (Icc 1 ⌊X⌋₊) (fun _ _ => by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sq_nonneg X))
  rw [sum_mul]
  refine norm_sum_le_of_le _ fun n hn => ?_
  obtain ⟨h1, hn'⟩ := mem_Icc.mp hn
  have hle := (Nat.le_floor_iff hX).mp hn'
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast h1
  have hn0 : 0 < (n : ℝ) := by linarith
  rw [norm_mul, ← Complex.ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn0, neg_re]
  have hpow : (n : ℝ) ^ (-s.re) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr hs)
  refine (mul_le_of_le_one_right (norm_nonneg _) hpow).trans ((norm_twist_le _ _ _).trans ?_)
  calc
    _ = ‖b n‖ / (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := by gcongr

end TruthMines.Results.HybridDensity

