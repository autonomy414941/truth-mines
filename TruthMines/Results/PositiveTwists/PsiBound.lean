module

public import TruthMines.Results.PositiveTwists.ReferenceLog

/-! # One sharp real-part estimate for both parities and all moduli -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex DirichletCharacter TruthMines.Core.NumberTheory.Analytic TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped ComplexConjugate

namespace Infinity

open scoped Classical

variable {ℓ : Nat.Primes} {b : ℕ} {s z : ℂ} {U : ℝ}

def ordinate (t : ℝ) := Real.log (1 + |t|)

theorem ordinate_pos (t : ℝ) : 0 ≤ ordinate t := Real.log_nonneg (by simp)

structure PsiBound (P : ℝ) : Prop where
  pos : 0 < P
  approx : ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ), 1/4 ≤ s.re → s.re ≤ 3/4 →
    |(psi χ s).re - ordinate s.im / 2| ≤ P

theorem half_ordinate (t : ℝ) :
    |Real.log (1+|t/2|) - ordinate t| ≤ Real.log 2 := by
  have h := abs_nonneg t
  have hu := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2), ordinate]
  have hl := Real.log_le_log (by positivity : 0 < 1+|t|)
    (show 1+|t| ≤ 2*(1+|t|/2) by linarith)
  rw [Real.log_mul two_ne_zero (by positivity)] at hl
  have he := Real.log_le_log (by positivity : 0 < 1+|t|/2)
    (show 1+|t|/2 ≤ 1+|t| by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem psi_bound : ∃ P, PsiBound P := by
  obtain ⟨C,hC,h⟩ := digamma_vertical_strip (a := 1/8) (b := 1) (by norm_num) (by norm_num)
  have hl := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  refine ⟨(C + Real.log 2 + |Real.log Real.pi|)/2, by positivity, ?_⟩
  intro q χ s hu hv
  have ha := parity_bounds χ
  have he := (h (argument χ s) (by rw [arg_re]; linarith) (by rw [arg_re]; linarith)).1
  rw [arg_im] at he
  rw [psi, div_ofNat_re, sub_re, ofReal_re]
  have ht := abs_le.mp he
  have hh := abs_le.mp (half_ordinate s.im)
  have hp := abs_le.mp (le_refl |Real.log Real.pi|)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem pair_log {T : ℝ} (t : ℝ) (hU : 0 < U) (hT : U ≤ T) :
    Real.log U + ordinate t ≤ 2 * (ordinate (t+T) + ordinate (t-T)) := by
  have hm := mul_nonneg (abs_nonneg (t+T)) (abs_nonneg (t-T))
  have ha : U ≤ (1+|t+T|) * (1+|t-T|) := by
    linarith [le_abs_self (t+T), neg_le_abs (t-T)]
  have hb : 1+|t| ≤ (1+|t+T|) * (1+|t-T|) := by
    rcases le_total 0 t with ht|ht
    · rw [abs_of_nonneg ht]
      linarith [le_abs_self (t+T), le_abs_self (t-T)]
    rw [abs_of_nonpos ht]
    linarith [neg_le_abs (t+T), neg_le_abs (t-T)]
  unfold ordinate
  rw [← Real.log_mul (x := 1+|t+T|) (by positivity) (by positivity), two_mul]
  exact add_le_add (Real.log_le_log hU ha) (Real.log_le_log (by positivity) hb)

end Infinity

end TruthMines.Results.PositiveTwists
