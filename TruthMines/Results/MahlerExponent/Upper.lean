module

public import TruthMines.Results.MahlerExponent.Halving

/-!
# The square-root exponent for arbitrary bounded Mahler measure
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerExponent
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter TruthMines.Results.MahlerCount


open Real

variable {T : ℝ} {D : ℕ}

/-- An explicit finite-degree estimate for every real cap and arbitrary multiplicities. -/
theorem count_upper (hT : 1 ≤ T) (D : ℕ) :
    (upTo D T).Finite ∧
    ((upTo D T).ncard:ℝ) ≤ exp (760*T^3*√(allowance T D)) := by
  induction D using Nat.strong_induction_on with
  | h D ih =>
    obtain ⟨hf,hc⟩ := count_simple hT D
    have ht := zero_lt_one.trans_le hT
    by_cases h : D = 0
    · subst D
      rw [degree_zero_simple]
      refine ⟨hf,hc.trans (exp_le_exp.mpr ?_)⟩
      gcongr; norm_num
    have hd := Nat.pos_of_ne_zero h
    obtain ⟨hf',hc'⟩ := ih (D/2) (by omega)
    have hm := split_upTo D T
    have hh := hf.prod hf'
    have hi := hh.image (fun ab : Polynomial ℤ × Polynomial ℤ => ab.1 * ab.2^2)
    have hn := (Set.ncard_le_ncard hm hi).trans (Set.ncard_image_le hh)
    rw [Set.ncard_prod] at hn
    refine ⟨hi.subset hm,(Nat.cast_le.mpr hn).trans ?_⟩
    rw [Nat.cast_mul]
    refine (mul_le_mul hc hc' (by positivity) (by positivity)).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (halve_allowance hT hd)
      (by positivity : 0 ≤ T^3)]

/-- A constant times √((D+1)(1+log(D+2))) in the exponent, with explicit T dependence. -/
theorem fixed_cap_upper (hT : 1 ≤ T) (D : ℕ) :
    ((upTo D T).ncard:ℝ) ≤ exp
      (760*T^3 * √(2*(1+exp 2)*(1+4*log T)) * √((D+1:ℝ)*(1+log (D+2:ℝ)))) := by
  have ht := log_nonneg hT
  have hl := log_nonneg (by linarith : 1 ≤ (D+2:ℝ))
  have hs : allowance T D ≤ 2*(1+exp 2)*(1+4*log T) * ((D+1:ℝ)*(1+log (D+2:ℝ))) := by
    unfold allowance
    linarith only [mul_nonneg (mul_nonneg ht hl)
      (by positivity : 0 ≤ (1+exp 2)*(D+1:ℝ))]
  have hh := sqrt_le_sqrt hs
  rw [sqrt_mul (by positivity)] at hh
  have := zero_lt_one.trans_le hT
  rw [mul_assoc (760*T^3)]
  exact (count_upper hT D).2.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh (by positivity)))

end TruthMines.Results.MahlerExponent
