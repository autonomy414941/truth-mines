module

public import TruthMines.Results.CMLehmer.Quotients

/-!
# Choosing the progression length

With T = 4n/ρ, take the ceiling of 16 T (1 + log T).
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CMLehmer

open RelativeLehmer Core.NumberTheory.TotallyPadic Core.NumberTheory.Arith Polynomial Finset Real
open scoped Classical
open scoped ComplexConjugate

private lemma choose {T : ℝ} (hT : 1 ≤ T) :
    ∃ m : ℕ, 0 < m ∧ 16*T*(1+log T) ≤ m ∧ (m:ℝ) ≤ 17*T*(1+log T) ∧
      1+log (m+1:ℝ) ≤ 6*(1+log T) := by
  let m := ⌈16*T*(1+log T)⌉₊
  have ht := zero_lt_one.trans_le hT
  have hl := log_nonneg hT
  have h1 := one_le_mul_of_one_le_of_one_le hT (by linarith : 1 ≤ 1+log T)
  have he : (m:ℝ) ≤ 17*T*(1+log T) := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 16*T*(1+log T))
    unfold m
    linarith
  refine ⟨m,Nat.ceil_pos.mpr (by positivity),Nat.le_ceil _,he,?_⟩
  have hc : (m:ℝ)+1 ≤ 2^5 * T^2 := by
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos ht) ht.le
    nlinarith
  have hl' := log_le_log (by positivity) hc
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at hl'
  push_cast at hl'
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private lemma tune {T h : ℝ} (hT : 1 ≤ T) (hh : 0 ≤ h)
    (he : ∀ m : ℕ, 0 < m → (m:ℝ)-1 ≤ T * (1+log (m+1:ℝ)+12*m^2*h)) :
    1 / (400*T^2*(1+log T)) ≤ h := by
  obtain ⟨m,hm,hlo,hhi,hl⟩ := choose hT
  have ht := zero_lt_one.trans_le hT
  have hl0 := log_nonneg hT
  have h1 := one_le_mul_of_one_le_of_one_le hT (by linarith : 1 ≤ 1+log T)
  have hs : 9*T*(1+log T) ≤ 12*T*m^2*h := by
    linarith [he m hm,mul_le_mul_of_nonneg_left hl ht.le]
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hhi 2
  have hb := mul_le_mul_of_nonneg_right hsq (show 0 ≤ T*h by positivity)
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 9*T*(1+log T))
  linarith only [hs,hb,show 0 ≤ T^3*(1+log T)^2*h by positivity]

lemma progression_bound {x : A} (hx : x ≠ 0) (ho : 0 < offFraction x) :
    let T := 4 * (degreeOver cm x:ℝ) / offFraction x
    1 / (400*T^2*(1+log T)) ≤ height x := by
  have hn : (1:ℝ) ≤ degreeOver cm x := by exact_mod_cast degreeOver_pos cm x
  apply tune ((one_le_div ho).mpr (by linarith [off_le x])) (height_nonneg x)
  intro m hm
  rw [div_mul_eq_mul_div,le_div_iff₀ ho]
  exact quotient_estimate hx hm

end TruthMines.Results.CMLehmer
