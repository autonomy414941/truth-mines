module

public import TruthMines.Results.TripleGap.Upper
public import TruthMines.Results.TripleGap.Lower
public import TruthMines.Results.TripleGap.Numbers

/-!
# Turning the weighted packing into a size estimate for triple codes
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TripleGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory.SubsetSum

variable {A : Type} [Fintype A] {a b : ℕ}

def factorCost (b : ℕ) := 2 * labels 2 + (32 * penalty b)^2

theorem cost_pos (b : ℕ) : 0 < factorCost b := by
  have := labels_nonneg 2
  have := penalty_pos b
  unfold factorCost
  positivity

theorem count_bound {f : A → Word (a+b)} (hc : Tests 3 f)
    (hm : exp (b*S) ≤ Fintype.card A) :
    (Fintype.card A : ℝ)^2 ≤ (8/3:ℝ)^(a+b) / L^b * factorCost b := by
  let m := (Fintype.card A : ℝ)
  let x (v : A) (i : Fin a) := f v (Fin.castAdd b i)
  let y (v : A) (i : Fin b) := f v (Fin.natAdd a i)
  have he : Shared 2 x y := Tests.shared (s := 2) hc
  have hmp : 0 < m := (exp_pos _).trans_le hm
  have hi : Q x y ≤ factorCost b * m^2 := by
    refine (upper_Q he).trans ?_
    have hl := labels_nonneg 2
    have hh := mul_le_mul_of_nonneg_left hm
      (show 0 ≤ 2 * labels 2 * m by positivity)
    change _ * m * exp _ + (32 * penalty b * m)^2 ≤ _
    change _ * m * exp _ ≤ _ * m * m at hh
    unfold factorCost
    linarith
  have hl := (lower_Q x y).trans (mul_le_mul_of_nonneg_left hi (by positivity))
  change gamma^b * m^4 ≤ _ at hl
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hmp)
  apply le_of_mul_le_mul_left _ (pow_pos L_pos b)
  rw [← mul_assoc (m^2) _ (factorCost b), ← mul_div_assoc, ← mul_assoc (L^b) _ (factorCost b),
    mul_div_cancel₀ _ (pow_pos L_pos b).ne', pow_add]
  change L^b * (m^2 * m^2) ≤ _
  rw [← L_gamma, mul_pow]
  exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ (8/3:ℝ)^b)).trans_eq (by ring))

theorem lengths (n : ℕ) :
    ∃ a b : ℕ, n = a+b ∧ b*S ≤ n*exponent ∧
      (8/3:ℝ)^n / L^b ≤ L * exp (n*exponent)^2 := by
  let b := ⌊(n:ℝ)*fraction⌋₊
  have hb : (b:ℝ) ≤ n*fraction := Nat.floor_le (by unfold fraction; positivity)
  have hn : b ≤ n := by
    exact_mod_cast hb.trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (by norm_num [fraction]))
  refine ⟨n-b,b,(Nat.sub_add_cancel hn).symm,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right hb S_pos.le,
      mul_le_mul_of_nonneg_left suffix_estimate (Nat.cast_nonneg (α := ℝ) n)]
  have he : (n:ℝ)*fraction < b+1 := Nat.lt_floor_add_one _
  have := L_pos
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_div (by positivity) (by positivity), log_pow, log_pow, log_mul (by positivity)
    (by positivity), log_pow, log_exp]
  push_cast
  linarith [mul_le_mul_of_nonneg_right he.le (show 0 ≤ log L by linarith [log_L.1]),
    mul_le_mul_of_nonneg_left head_estimate (Nat.cast_nonneg (α := ℝ) n)]

end TruthMines.Results.TripleGap
