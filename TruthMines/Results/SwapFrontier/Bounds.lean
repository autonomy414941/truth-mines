module

public import TruthMines.Results.SwapFrontier.Algorithm

/-!
# Rank bounds and the cost of one increase
-/

@[expose] public section

namespace TruthMines.Results.SwapFrontier

open Finset Function

variable {n m k : ℕ} {S : Type}

theorem limit_pos (n : ℕ) : 0 < limit n := by
  unfold limit
  exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one

theorem boost_le (n m : ℕ) (x : Local) (y : Token) : boost n m x y ≤ limit n :=
  min_le_left _ _

variable {hm : 0 < m} {x : Local} {y : Token}

theorem boost_gt (hm : 0 < m) (run : x.tok.rank < limit n)
    (fuel : 0 < x.fuel) (h : y.rank ≤ x.tok.rank) :
    x.tok.rank < boost n m x y := by
  have pos : (0 : ℚ) < m := by exact_mod_cast hm
  exact lt_min run (lt_add_of_pos_right _ (div_pos (by linarith) pos))

theorem boost_cost (hm : 0 < m) (n : ℕ) (x : Local) (y : Token) :
    (m : ℚ) * (boost n m x y - x.tok.rank) ≤ x.tok.rank - y.rank + x.fuel/2 := by
  have pos : (0 : ℚ) < m := by exact_mod_cast hm
  rw [mul_comm,← le_div_iff₀ pos,sub_le_iff_le_add,add_comm]
  exact min_le_right _ _

theorem boost_exact (hm : 0 < m) (lt : boost n m x y < limit n) :
    (m : ℚ) * (boost n m x y - x.tok.rank) = x.tok.rank - y.rank + x.fuel/2 := by
  have pos : (0 : ℚ) < m := by exact_mod_cast hm
  unfold boost at *
  rw [min_eq_right (by grind : x.tok.rank + (x.tok.rank - y.rank + x.fuel/2) / m ≤ limit n)]
  rw [add_sub_cancel_left,mul_div_cancel₀ _ pos.ne']

structure Regular (c : Config n m) : Prop where
  mem : ∀ a, 0 ≤ (c.mem a).rank ∧ (c.mem a).rank ≤ limit n
  pc : ∀ i, 0 ≤ (c.pc i).tok.rank ∧ (c.pc i).tok.rank ≤ limit n
  fuel : ∀ i, 0 < (c.pc i).fuel

variable {c : Config n m} {i : Fin n}

theorem Regular.step (h : Regular c) (hm : 0 < m) (i : Fin n) : Regular (c.step hm i) := by
  unfold Config.step
  split
  next run =>
    constructor
    · intro a
      simp only [Config.fire,update_apply]
      split
      · exact h.pc i
      exact h.mem a
    · intro j
      by_cases e : j = i
      · subst j
        rw [Config.self]
        unfold advance
        split
        · exact h.mem _
        next ge =>
          exact ⟨(h.pc i).1.trans (boost_gt hm run (h.fuel i) (le_of_not_gt ge)).le,
            boost_le ..⟩
      rw [Config.other _ _ e]
      exact h.pc j
    intro j
    by_cases e : j = i
    · subst j
      rw [Config.self]
      unfold advance
      split
      · exact h.fuel i
      exact half_pos (h.fuel i)
    rw [Config.other _ _ e]
    exact h.fuel j
  exact h

theorem regular (hm : 0 < m) (u : Fin n → ℕ) (w : List (Fin n)) :
    Regular (play hm u w) := by
  induction w using List.reverseRecOn with
  | nil =>
    exact ⟨fun _ => ⟨le_rfl,(limit_pos _).le⟩,
      fun _ => ⟨le_rfl,(limit_pos _).le⟩,fun _ => zero_lt_one⟩
  | append_singleton w i ih => rw [play_append]; exact ih.step hm i

/-- A sum changes by exactly the change at the updated address. -/
theorem sum_replace {α β : Type} [Fintype α] [DecidableEq α] (f : α → β)
    (g : β → ℚ) (a : α) (b : β) :
    (∑ j, g (update f a b j)) = (∑ j, g (f j)) + g b - g (f a) := by
  rw [← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ (fun j => g (f j)) (mem_univ a)]
  have he : (∑ j ∈ univ.erase a, g (update f a b j)) =
      ∑ j ∈ univ.erase a, g (f j) := by
    refine sum_congr rfl fun j hj => ?_
    rw [update_of_ne (mem_erase.mp hj).1]
  rw [he,update_self]
  ring

end TruthMines.Results.SwapFrontier
