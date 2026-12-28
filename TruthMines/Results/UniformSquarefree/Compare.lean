module

public import TruthMines.Results.UniformSquarefree.Rate
public import TruthMines.Results.UniformSquarefree.Baseline

/-! # Comparing the local factors prime by prime -/

@[expose] public section

open Real Finset SquarefreeBoxes Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

def cut (d : ℕ) := 2*(d+1)
def cost (d k : ℕ) := (cut d : ℝ)^k + 2

lemma cost_ge (d k : ℕ) : 1 ≤ cost d k := by
  unfold cost
  linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (cut d)) k]

variable {f : ℤ[X]} {d k D : ℕ} {p : Nat.Primes}

lemma rate_half (hd : f.natDegree ≤ d) (ha : Admissible f k)
    (hp : cut d < p.val) : frequency f k p.val ≤ 1/2 := by
  have hh : 2 * ((d : ℝ)+1) < p.val := by exact_mod_cast hp
  have hp' := Nat.cast_pos (α := ℝ) |>.mpr p.property.pos
  exact (rate_upper ha).trans ((div_le_iff₀ hp').mpr
    (by linarith [Nat.cast_le (α := ℝ) |>.mpr hd]))

lemma charge (hd : f.natDegree ≤ d) (ha : Admissible f k) (p : Nat.Primes) :
    1 ≤ cost d k * (1 - frequency f k p.val) := by
  obtain ⟨_,hn⟩ := ha p
  have hh := factor_positive (p := p) hn
  by_cases hp : p.val ≤ cut d
  · exact (rate_lower ha (p := p)).trans (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hp) k).trans
        (le_add_of_nonneg_right (by norm_num))) hh.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show 2 ≤ cost d k from le_add_of_nonneg_left (by positivity)) hh.le)
  linarith [rate_half hd ha (lt_of_not_ge hp)]

lemma compare (hd : f.natDegree ≤ d) (hk : 2 ≤ k) (ha : Admissible f k)
    (ht : Thin f k D) (p : Nat.Primes) :
    1 - loss d p ≤
      (if p.val ∣ D * (cut d).factorial then cost d k else 1) * (1 - frequency f k p.val) := by
  split
  · exact (sub_le_self _ (loss_nonneg d p)).trans (charge hd ha p)
  rename_i h
  have hp : cut d < p.val := lt_of_not_ge fun hl =>
    h (dvd_mul_of_dvd_right (Nat.dvd_factorial p.property.pos hl) _)
  have hn : ¬ p.val ∣ D := fun he => h (dvd_mul_of_dvd_left he _)
  rw [one_mul,sub_le_sub_iff_left]
  refine le_min (rate_half hd ha hp) ?_
  have h₁ : (1 : ℝ) ≤ p.val := by exact_mod_cast p.property.one_le
  have hρ := ht p.val p.property hn
  have h₂ := zero_lt_one.trans_le h₁
  unfold TruthMines.Core.NumberTheory.PowerFree.frequency
  exact div_le_div₀ (by positivity) (hρ.trans (by linarith [Nat.cast_le (α := ℝ) |>.mpr hd]))
    (by positivity) (pow_le_pow_right₀ h₁ hk)

end UniformSquarefree
