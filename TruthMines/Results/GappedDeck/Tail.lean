module

public import TruthMines.Results.GappedDeck.Peak

/-!
# Bounding all later contributions by a telescoping sum
-/

@[expose] public section

namespace TruthMines.Results.GappedDeck

noncomputable section

open Finset Polynomial

variable {i j k l m n N a b t r : ℕ} {x y : ℕ → Bool} {d : ℕ → ℝ}

def budget (N a i : ℕ) := 2*(N:ℝ)^2 / (↑(i-(a+1):ℕ)+1)

lemma budget_same (N : ℕ) (hi : i ≤ a) : budget N a i = budget N a (i+1) := by
  simp [budget,show i-(a+1) = 0 by omega,show i+1-(a+1) = 0 by omega]

lemma budget_drop (N : ℕ) (hi : a < i) :
    ((N:ℝ)/((i:ℝ)-a))^2 ≤ budget N a i - budget N a (i+1) := by
  have ha : (a:ℝ)+1 ≤ i := by exact_mod_cast (show a+1 ≤ i from hi)
  have he : 0 < (i:ℝ)-a := by linarith
  rw [budget,budget,Nat.cast_sub (show a+1 ≤ i from hi),
    Nat.cast_sub (show a+1 ≤ i+1 by omega),Nat.cast_succ,Nat.cast_succ,
    show (i:ℝ)-(a+1)+1=i-a by ring,show (i:ℝ)+1-(a+1)+1=i-a+1 by ring]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (show 1 ≤ (i:ℝ)-a by linarith)
    (sq_nonneg (N:ℝ)),sq_nonneg (N:ℝ)]

lemma combined_tail (hn : 0 < l) (hw : ∀ i ≤ N, d i ≠ 0 → i-a ≤ l) (ha : a ≤ N) (m : ℕ) (hd : ∀ i, |d i| ≤ 1)
    (hz : ∀ i < a, d i = 0) :
    |∑ i ∈ (range (N+1)).erase a, d i * (peak l a m).eval (i:ℝ)| < 2*(l:ℝ)^2 := by
  have hm := mem_range.mpr (Nat.lt_succ_of_le ha)
  refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
  refine lt_of_le_of_lt (b := ∑ i ∈ (range (N+1)).erase a, (budget l a i - budget l a (i+1)))
    (sum_le_sum ?_) ?_
  · intro i hi
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    rcases hne.lt_or_gt with hh|hh
    · simp [hz i hh,budget_same l hh.le]
    by_cases hd' : d i = 0
    · simp only [hd',zero_mul,abs_zero]
      exact (sq_nonneg _).trans (budget_drop l hh)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hd i)).trans
      ((peak_tail m hh (hw i (Nat.le_of_lt_succ (mem_range.mp hi)) hd')).trans
        (budget_drop l hh))
  rw [sum_erase_eq_sub hm,sum_range_sub',budget_same l (le_refl a),sub_self,sub_zero]
  have hp : 0 < budget l a (N+1) := by unfold budget; positivity
  exact (sub_lt_self _ hp).trans_eq (by simp [budget])

lemma first_obstruction (hn : 0 < l) (hw : ∀ i ≤ N, d i ≠ 0 → i-a ≤ l) (hv : Vanish N d (2*m))
    (ha : a ≤ N) (he : |d a| = 1) (hd : ∀ i, |d i| ≤ 1)
    (hz : ∀ i < a, d i = 0) : (m+1)^4 < 2*l^2 := by
  have hh := combined_tail hn hw ha m hd hz
  have hp := hv _ (peak_degree l a m)
  unfold dot at hp
  rw [sum_erase_eq_sub (mem_range.mpr (Nat.lt_succ_of_le ha)),hp,zero_sub,abs_neg,
    abs_mul,he,one_mul,peak_value,abs_of_nonneg (by positivity)] at hh
  exact_mod_cast hh

end

end TruthMines.Results.GappedDeck
