module

public import TruthMines.Results.PositiveTwists.FarRight

/-! # Cancellation of the reference gamma denominator in vertical estimates -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex DirichletCharacter TruthMines.Core.NumberTheory.Analytic TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped ComplexConjugate

namespace Growth

open scoped Classical

variable {q : ℕ} {s z : ℂ} {ℓ : Nat.Primes}

open Native Infinity

variable {Q : Quadratic ℓ} {b : ℕ} {U a : ℝ} {move : Bool}
variable {V : Nat.Primes → Multiset ℂ} {Y : Idx ℓ → ℂ → ℂ}

variable (h : Model Q b U a move V Y) (i : Idx ℓ)

theorem power_up {W : ℝ} (hW : 0 ≤ W) (s : ℂ) :
    (1+|s.im|)^W ≤ (1+‖s‖)^⌈W⌉₊ := by
  rw [← Real.rpow_natCast (1+‖s‖)]
  exact (Real.rpow_le_rpow (by positivity)
    (add_le_add_right (abs_im_le_norm s) 1) hW).trans
      (Real.rpow_le_rpow_of_exponent_le (by simp) (Nat.le_ceil W))

include h

theorem vertical :
    ∃ K : ℝ, ∃ n : ℕ, ∀ s : ℂ, 1/2 ≤ s.re → 1 ≤ |s.im| →
      ‖result Q Y i s‖ ≤ K * (1+‖s‖)^n * ‖i.1.arch b U i.2 s‖ := by
  obtain ⟨C,W,hC,hW,hy⟩ := h.growth i
  refine ⟨charge i*C,4+⌈W⌉₊,?_⟩
  intro s hs ht
  have hp : 0 < s.re := by linarith
  have h₁ : s ≠ 1 := by rintro rfl; norm_num at ht
  have ht' : (s-1/2).im = s.im := by simp
  have he := hy (s-1/2) (by rw [sub_re, div_ofNat_re, one_re]; linarith) (by rwa [ht'])
  rw [ht'] at he
  have hz := he.trans (mul_le_mul_of_nonneg_left (power_up hW s) (by positivity))
  have hx := charge_pos i
  rw [result, value_eq Q i hp h₁, norm_mul, norm_mul, norm_mul]
  have hc := mul_le_mul_of_nonneg_right (clear_le i s) (norm_nonneg (sourceArch Q i s))
  have hf := mul_le_mul hc (source_size Q i hs ht) (norm_nonneg _) (by positivity)
  apply (mul_le_mul hf hz (norm_nonneg _) (by positivity)).trans
  rw [← ratio_exp Q i b U hp, norm_mul, pow_add]
  exact le_of_eq (by ring)

end Growth

end TruthMines.Results.PositiveTwists
