module

public import TruthMines.Results.CMLehmer.Length

/-!
# A quantitative relative height bound over the maximal CM field

Combine the direct reflection estimate with the estimate from
powers of quotients. The latter remains polynomial even at small
off-circle proportions.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CMLehmer

open RelativeLehmer Core.NumberTheory.TotallyPadic Core.NumberTheory.Arith Polynomial Finset Emb Real
open scoped Classical
open scoped ComplexConjugate

variable {x y : A}

private lemma optimize {D B h r : ℝ} (hd : 0 ≤ D) (hb : D + 1 ≤ B)
    (hh : 0 ≤ h) (hr : 0 < r)
    (hL : ∀ L : ℝ, L*r ≤ 2*D*h + 4*exp (L+log (D+1))*h + 1 + log (D+1)) :
    1 / (6*B*(exp 2*B)^(1/r)) ≤ h := by
  have hb1 : 1 ≤ B := by linarith
  have hb0 := zero_lt_one.trans_le hb1
  let L := (2+log B)/r
  have h0 : 0 ≤ L := div_nonneg (by linarith [log_nonneg hb1]) hr.le
  have h1 := hL L
  rw [show L*r = 2+log B from div_mul_cancel₀ _ hr.ne',exp_add,exp_log (by positivity)] at h1
  have h2 := log_le_log (by positivity) hb
  have H : 1 ≤ 2*D*h + 4*(exp L*(D+1))*h := by linarith
  have he : (exp 2*B)^(1/r) = exp L := by
    rw [rpow_def_of_pos (by positivity),log_mul (by positivity) hb0.ne',log_exp]
    congr 1
    unfold L
    ring
  rw [he, div_le_iff₀ (by positivity)]
  have he1 : D ≤ exp L * B :=
    le_trans (by linarith : D ≤ B) (le_mul_of_one_le_left hb0.le (one_le_exp h0))
  have he2 := mul_le_mul_of_nonneg_left hb (exp_pos L).le
  linarith [mul_le_mul_of_nonneg_right he1 hh,mul_le_mul_of_nonneg_right he2 hh]

/-- A relative Lehmer bound over the maximal CM field. Here n is the
relative degree and ρ the proportion of absolute conjugates off the
unit circle. The loss is at most logarithmic beyond (n/ρ)². The
first estimate gives a quadratic denominator when ρ = 1. -/
theorem totally_real_relative_lehmer_proof (hx : x ≠ 0) (ho : ∃ σ : A →+* ℂ, ‖σ x‖ ≠ 1) :
    let n : ℝ := degreeOver cm x
    let ρ := offFraction x
    let T := 4*n/ρ
    max (1 / (6*(4*n+1)*(exp 2*(4*n+1))^(1/ρ)))
      (1 / (400*T^2*(1+log T))) ≤ height x := by
  have h : (#(packet x):ℝ) ≤ 4 * (degreeOver cm x:ℝ) := by exact_mod_cast card_bound x
  exact max_le (optimize (by positivity) (add_le_add_left h 1) (height_nonneg x)
    (off_pos ho) (averaged hx)) (progression_bound hx (off_pos ho))

end TruthMines.Results.CMLehmer
