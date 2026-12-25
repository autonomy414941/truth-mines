module

public import TruthMines.Results.RandomTranslateCoverage.Counts
public import TruthMines.Results.RandomTranslateCoverage.Thinning
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From a private contribution to a discrepancy after thinning
-/

@[expose] public section

namespace TruthMines.Results.RandomTranslateCoverage

open Finset
open scoped Pointwise

variable {N : ℕ} [NeZero N]
variable (W : ZMod N → ℝ) (P B : Finset (ZMod N)) (b : ZMod N)

/-- The discrepancy polynomial for the shift b and k total rows.
The term at a translated row excludes b itself when counting competitors. -/
noncomputable def discrepancy (k : ℝ) (z : ℂ) : ℂ :=
  ((∑ a ∈ P, (W (a + b) : ℂ) * z ^ hits P (B.erase b) (a + b)) -
    P.card * ((∑ x, (W x : ℂ) * z ^ hits P B x) / N)) / k

omit [NeZero N] in
private lemma weight_zero (x : ZMod N) : (W x : ℂ) * 0 ^ hits P B x = residual W P B x := by
  by_cases h : x ∈ P + B
  · rw [residual, ite_eq_left h, zero_pow ((hits_pos_iff P B x).mpr h).ne']
    simp
  · have hh := Nat.eq_zero_of_not_pos (mt (hits_pos_iff P B x).mp h)
    simp [residual, h, hh]

lemma discrepancy_zero (k : ℝ) :
    discrepancy W P B b k 0 =
      ((↑((gain W P (B.erase b) b - P.card * loss W P B) / k) : ℂ)) := by
  simp only [discrepancy, gain, loss, weight_zero, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]

lemma discrepancy_differentiable (k : ℝ) :
    Differentiable ℂ (discrepancy W P B b k) := by
  unfold discrepancy
  fun_prop

private lemma norm_weight_sum {ι : Type} (s : Finset ι) (w : ι → ℝ) (d : ι → ℕ)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖∑ i ∈ s, (w i : ℂ) * z ^ d i‖ ≤ s.card := by
  refine (norm_sum_le _ _).trans ?_
  have h := sum_le_card_nsmul s (fun i => ‖(w i : ℂ) * z ^ d i‖) 1 (by
    intro i _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i).1, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (hw i).2).trans
      (pow_le_one₀ (norm_nonneg _) hz))
  simpa using h

lemma norm_discrepancy (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1)
    {k : ℝ} (hk : 0 < k) (hP : P.card ≤ k) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖discrepancy W P B b k z‖ ≤ 2 := by
  have hN := NeZero.pos N
  have h₁ := norm_weight_sum P (fun a => W (a + b))
    (fun a => hits P (B.erase b) (a + b)) (fun _ => hW _) hz
  have h₂ := norm_weight_sum univ W (hits P B) hW hz
  rw [card_univ, ZMod.card] at h₂
  rw [discrepancy, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, div_le_iff₀ hk]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have h₃ := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr h₂)
    (Nat.cast_nonneg (α := ℝ) P.card)
  linarith

/-- The witness in (3) for every candidate satisfying (2). -/
theorem PrivateSurplus.thinned_test {W : ZMod N → ℝ} {P B : Finset (ZMod N)}
    {t L k : ℝ} (surplus : PrivateSurplus W P B (k / L))
    (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1)
    (hk : 0 < k) (hP : P.card ≤ k) (hL : 1 ≤ L)
    (ht : 0 < t) (ht' : t ≤ 1 / 2) {b : ZMod N} (hb : b ∈ B) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ (1 / (2 * L)) ^ (1 / t) ≤
      ‖discrepancy W P B b k (1 - t + t * z)‖ := by
  refine thinning_signal (discrepancy_differentiable W P B b k) ht ht' hL
    (norm_discrepancy W P B b hW hk hP) ?_
  rw [discrepancy_zero, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  rw [le_div_iff₀ hk, div_mul_eq_mul_div, one_mul]
  linarith [surplus b hb]

end TruthMines.Results.RandomTranslateCoverage
