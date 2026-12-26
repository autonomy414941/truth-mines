module

public import TruthMines.Results.TwistDisks.Restricted

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDisks

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # A saving in the partial sums of the nonconstant coefficients -/

open ArithmeticFunction

variable {F : Family 3} {δ B Q ε : ℝ} {m X : ℕ}

def coeff (F : Family 3) (Q : ℝ) (m n : ℕ) :=
  F.a n * off (family Q) (m*n)

private theorem expansion (F : Family 3) (Q : ℝ) (m X : ℕ) :
    (∑ n ∈ Icc 1 X, coeff F Q m n) =
      ∑ r ∈ Icc 1 ⌊Q⌋₊, (moebius r:ℂ) *
        (if m.Coprime r then ∑ n ∈ Icc 1 X, sift r F.a n * T (⌊Q⌋₊/r) (m*n) else 0) := by
  simp_rw [coeff,off_formula,mul_sum (s := Icc 1 ⌊Q⌋₊)]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  by_cases h : m.Coprime r
  · rw [ite_eq_left h,mul_sum]
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : r.Coprime n
    · rw [ite_eq_left (Nat.coprime_mul_iff_left.mpr ⟨h,hn.symm⟩),sift_apply,ite_eq_left hn,T]
      ring
    rw [ite_eq_right (show ¬(m*n).Coprime r from fun hh =>
      hn (Nat.coprime_mul_iff_left.mp hh).2.symm),sift_apply,ite_eq_right hn]
    ring
  rw [ite_eq_right h,mul_zero]
  refine sum_eq_zero fun n _ => ?_
  rw [ite_eq_right (show ¬(m*n).Coprime r from fun hh =>
    h (Nat.coprime_mul_iff_left.mp hh).1)]
  ring

private theorem mid (hf : F.Admissible) (h : Correlation F.a δ B)
    (hB : 0 < B) (hδ : δ < 1/4) (hm : 0 < m) (hQ : 1 ≤ Q)
    {C H : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H) (hh : Harmonic Q H)
    (hc : ∀ r : ℕ, 0 < r → (r:ℝ) ≤ Q →
      (∑ e ∈ (r^3).divisors, ‖F.b e‖ / (e:ℝ)^(1/2:ℝ)) ≤ C) :
    ‖∑ n ∈ Icc 1 X, coeff F Q m n‖ ≤
      H * (C * (H * (2 * Q * (B * (m:ℝ)^(1/2-δ) * (X:ℝ)^(1-δ))))) := by
  have h₀ := Nat.floor_le (show 0 ≤ Q by linarith)
  rw [expansion]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hh _ h₀) (by positivity))
  rw [sum_mul]
  refine norm_sum_le_of_le _ fun r hr => ?_
  obtain ⟨hr',hrQ⟩ := mem_Icc.mp hr
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (mu_norm _)).trans ?_
  split
  · have hn := (Nat.cast_le.mpr (Nat.div_le_self ⌊Q⌋₊ r)).trans h₀
    refine (restricted (X := X) hf h hB hδ hH hh hm hr' hn).trans ?_
    have hN : (↑(⌊Q⌋₊/r:ℕ):ℝ) ≤ Q/r := Nat.cast_div_le.trans
      (div_le_div_of_nonneg_right h₀ (by positivity))
    calc
      _ ≤ C * (H * (2 * (Q/r) * (B * (m:ℝ)^(1/2-δ) * (X:ℝ)^(1-δ)))) := by
        gcongr
        exact hc _ hr' ((Nat.cast_le.mpr hrQ).trans h₀)
      _ = _ := by ring
  rw [norm_zero]
  positivity

theorem discrepancy (hf : F.Admissible) (h : Correlation F.a δ B)
    (hB : 0 < B) (hδ : 0 < δ) (hδ' : δ < 1/4) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ Q : ℝ, 1 ≤ Q → ∀ m : ℕ, 0 < m → (m:ℝ) ≤ Q^ε →
      ∀ X : ℕ, ‖∑ n ∈ Icc 1 X, coeff F Q m n‖ ≤
        K * Q^(1+4*ε) * (X:ℝ)^(1-δ) := by
  obtain ⟨C,hC,hc⟩ := cost hf hε
  obtain ⟨H,hH,hh⟩ := harmonic hε
  refine ⟨2*H^2*C*B,by positivity,fun Q hQ m hm hM X => ?_⟩
  have hp : 0 < Q := by linarith
  have h' := mid (X := X) hf h hB hδ' hm hQ (by positivity) (by positivity)
    (hh Q hQ) (hc Q hQ)
  have hu : (m:ℝ)^(1/2-δ) ≤ Q^ε :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm : (1:ℝ) ≤ m)
      (show 1/2-δ ≤ 1 by linarith)).trans (by simpa using hM)
  refine h'.trans ?_
  rw [Real.rpow_add hp,Real.rpow_one,
    show (4:ℝ)*ε = ε*(4:ℕ) by norm_num;ring, Real.rpow_mul_natCast hp.le]
  calc
    _ ≤ H*Q^ε * (C*Q^ε * (H*Q^ε * (2*Q * (B * Q^ε * (X:ℝ)^(1-δ))))) := by gcongr
    _ = _ := by ring

end TruthMines.Results.TwistDisks
