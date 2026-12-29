module

public import TruthMines.Results.EFunctions.NumberFields

/-! # Evaluation at algebraic arguments by rescaling the variable -/

public section
noncomputable section

namespace TruthMines.EFunctions

open Module Finset PowerSeries

variable {K : Type} [Field K] {f : PowerSeries K}

lemma poly_rescale (a : K) (p : Polynomial K) :
    rescale a (p : PowerSeries K) = ↑(p.comp (Polynomial.C a * Polynomial.X)) := by
  ext n
  rw [coeff_rescale,Polynomial.coeff_coe,Polynomial.coeff_coe,
    Polynomial.comp_C_mul_X_coeff,mul_comm]

lemma derivative_rescale (a : K) (f : PowerSeries K) (n : ℕ) :
    derivative^[n] (rescale a f) = C (a^n) * rescale a (derivative^[n] f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih,Function.iterate_succ_apply' _ _ f]
    ext i
    rw [coeff_derivative,coeff_C_mul,coeff_rescale,coeff_C_mul,coeff_rescale,coeff_derivative,
      pow_succ,pow_succ]
    ring

theorem DFinite.rescaled (h : DFinite f) (a : K) : DFinite (rescale a f) := by
  by_cases ha : a = 0
  · subst a
    refine ⟨1,1,fun _ => 0,one_ne_zero,?_⟩
    simp
  obtain ⟨n,p,q,hp,he⟩ := h
  let X' := Polynomial.C a * Polynomial.X
  refine ⟨n,p.comp X',fun i => Polynomial.C (a^(n-i.val)) * (q i).comp X',?_,?_⟩
  · intro h'
    have hz : rescale a (p : PowerSeries K) = rescale a 0 := by
      rw [poly_rescale,show p.comp (Polynomial.C a * Polynomial.X) = 0 from h',map_zero]
      simp
    exact hp (Polynomial.coe_eq_zero_iff.mp (rescale_injective ha hz))
  change (↑(p.comp (Polynomial.C a * Polynomial.X)) : PowerSeries K) *
      derivative^[n] (rescale a f) = _
  rw [derivative_rescale,← poly_rescale, mul_left_comm, ← map_mul]
  change C (a^n) * rescale a (p • derivative^[n] f) = _
  rw [he,map_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  change C (a^n) * rescale a ((↑(q i) : PowerSeries K) * derivative^[i.val] f) =
    (↑(Polynomial.C (a^(n-i.val)) * (q i).comp (Polynomial.C a * Polynomial.X)) :
      PowerSeries K) * derivative^[i.val] (rescale a f)
  rw [map_mul,poly_rescale,Polynomial.coe_mul,Polynomial.coe_C,derivative_rescale]
  have hpow : C (a^n) = C (a^(n-i.val)) * (C (a^i.val) : PowerSeries K) := by
    rw [← map_mul,← pow_add,Nat.sub_add_cancel i.isLt.le]
  rw [hpow]
  ring



lemma jets_rescale (a : K) (f : PowerSeries K) (n : ℕ) :
    jets n (rescale a f) = a^n * jets n f := by
  rw [jets,jets,coeff_rescale,mul_left_comm]

variable [NumberField K]

theorem EArithmetic.rescaled (h : EArithmetic f) (a : K) : EArithmetic (rescale a f) := by
  obtain ⟨d,hd,_,hd'⟩ := Core.NumberTheory.Arith.exists_nat_denom_single a
  obtain ⟨H,hH,ha,hb⟩ := h
  let A := (d : ℝ) + ∑ σ : K →ₐ[ℚ] ℂ, ‖σ a‖
  have hdA : (d : ℝ) ≤ A := le_add_of_nonneg_right (by positivity)
  have hA : 1 ≤ A := le_trans (by exact_mod_cast hd) hdA
  refine ⟨A*H,one_le_mul_of_one_le_of_one_le hA hH,fun n σ => ?_,fun n => ?_⟩
  · rw [jets_rescale,map_mul,map_pow,norm_mul,norm_pow,mul_pow]
    have hu : ‖σ a‖ ≤ A := le_trans
      (single_le_sum (f := fun τ : K →ₐ[ℚ] ℂ => ‖τ a‖) (fun _ _ => norm_nonneg _) (mem_univ σ))
      (le_add_of_nonneg_left (by positivity))
    exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hu n).trans
      (pow_le_pow_right₀ hA (by omega))) (ha n σ) (norm_nonneg _) (by positivity)
  · obtain ⟨e,he,he',hc⟩ := hb n
    refine ⟨d^n * e,by positivity,?_,fun i hi => ?_⟩
    · rw [Nat.cast_mul,Nat.cast_pow,mul_pow]
      exact mul_le_mul ((pow_le_pow_left₀ (by positivity) hdA n).trans
        (pow_le_pow_right₀ hA (by omega))) he' (by positivity) (by positivity)
    · rw [jets_rescale,Nat.cast_mul,Nat.cast_pow]
      have ht := ((isIntegral_natCast (R := ℤ) (B := K) d).pow (n-i)).mul
        ((hd'.pow i).mul (hc i hi))
      convert ht using 1
      rw [show (d : K)^n = (d : K)^(n-i) * (d : K)^i by
        rw [← pow_add,Nat.sub_add_cancel hi],mul_pow]
      ring

theorem IsStrict.rescaled (h : IsStrict f) (a : K) : IsStrict (rescale a f) :=
  ⟨h.1.rescaled a,h.2.rescaled a⟩

end TruthMines.EFunctions
