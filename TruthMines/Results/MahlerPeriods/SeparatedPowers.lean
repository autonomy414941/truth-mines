module

public import TruthMines.Results.MahlerPeriods.DigitBlocks
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Separated powers avoid rational subspaces

Divide a rational relation by the larger power. For a growing separation
the leading coefficient would give a rational expression for x.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits

open Filter

def triple (b : ℕ) (x : ℝ) (i j : ℕ) : Fin 3 → ℤ :=
  ![(b : ℤ) ^ j, (b : ℤ) ^ i, pref b x j - pref b x i]

variable {b : ℕ} {x : ℝ}

private theorem leading (hx : Irrational x) {a c : ℚ} (h : (a : ℝ) + c * x = 0) :
    a = 0 ∧ c = 0 := by
  by_cases hc : c = 0
  · simp [hc] at h
    exact ⟨h, hc⟩
  apply False.elim
  apply hx.ne_rat (-a / c)
  push_cast
  apply (eq_div_iff (by exact_mod_cast hc)).mpr
  linarith

private theorem separation (hb : 1 < b) (hx : Irrational x)
    (a d c : ℚ) (hne : ¬(a = 0 ∧ d = 0 ∧ c = 0)) :
    ∀ᶠ n in atTop, ∀ i j : ℕ, i + n ≤ j →
      (a : ℝ) * b ^ j + d * b ^ i + c * (pref b x j - pref b x i : ℝ) ≠ 0 := by
  have h₀ : (1 : ℝ) < b := by exact_mod_cast hb
  by_cases h : (a : ℝ) + c * x = 0
  · obtain ⟨rfl, rfl⟩ := leading hx h
    have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 from fun e => hne ⟨rfl, e, rfl⟩)
    exact Eventually.of_forall fun _ i j _ => by simp [hd, (zero_lt_one.trans h₀).ne']
  have ht := (tendsto_pow_atTop_atTop_of_one_lt h₀).const_mul_atTop (abs_pos.mpr h)
  filter_upwards [ht.eventually (eventually_gt_atTop (|(d : ℝ) - c * x| + |(c : ℝ)|))]
    with n hn i j hij he
  have ha : |tail b x j - tail b x i| ≤ 1 := by
    have hi := tail_bounds b x i
    have hj := tail_bounds b x j
    rw [abs_le]
    constructor <;> linarith
  have heq : ((a : ℝ) + c * x) * b ^ j =
      -((d : ℝ) - c * x) * b ^ i + c * (tail b x j - tail b x i) := by
    rw [tail_eq, tail_eq]
    linarith
  have hbi : (1 : ℝ) ≤ (b : ℝ) ^ i := one_le_pow₀ h₀.le
  have hgt : (|(d : ℝ) - c * x| + |(c : ℝ)|) * b ^ i <
      |(a : ℝ) + c * x| * b ^ j := by
    apply (mul_lt_mul_of_pos_right hn (by positivity : 0 < (b : ℝ) ^ i)).trans_le
    rw [mul_assoc, ← pow_add, add_comm n]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₀.le hij) (abs_nonneg _)
  apply (not_le_of_gt hgt)
  have he' := congrArg abs heq
  rw [abs_mul, abs_of_pos (by positivity : 0 < (b : ℝ) ^ j)] at he'
  rw [he', add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < (b : ℝ) ^ i), abs_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ha.trans hbi) (abs_nonneg _))

theorem avoids_subspace (hb : 1 < b) (hx : Irrational x)
    (W : Submodule ℚ (Fin 3 → ℚ)) (hW : W ≠ ⊤) :
    ∀ᶠ n in atTop, ∀ i j : ℕ, i + n ≤ j →
      (fun k => (triple b x i j k : ℚ)) ∉ W := by
  obtain ⟨f, hf, hker⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hW)
  let e := Pi.basisFun ℚ (Fin 3)
  have he (v : Fin 3 → ℚ) :
      f (e 0) * v 0 + f (e 1) * v 1 + f (e 2) * v 2 = f v := by
    conv_rhs => rw [← e.sum_repr v, map_sum]
    simp only [Fin.sum_univ_three, map_smul, e, Pi.basisFun_repr, smul_eq_mul, mul_comm, add_assoc]
  have hn : ¬(f (e 0) = 0 ∧ f (e 1) = 0 ∧ f (e 2) = 0) := by
    rintro ⟨h₁, h₂, h₃⟩
    apply hf
    apply LinearMap.ext
    intro v
    rw [← he]
    simp [h₁, h₂, h₃]
  filter_upwards [separation hb hx _ _ _ hn] with n hh i j hij h
  have hz := LinearMap.mem_ker.mp (hker h)
  rw [← he] at hz
  simp only [triple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hz
  apply hh i j hij
  exact_mod_cast hz

end TruthMines.MahlerPeriods.Digits
