module

public import TruthMines.Results.PowerTwists.Weights

/-!
# The admissible range for the tail estimate

Introduce one extra scale for the excess of the height over the
denominator. It is never a maximizer. In genus at least two the
optimum is strictly below the threshold for the local root sum.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open RationalTwists

variable {m r : ℕ}

private lemma slot_gap (hg : r+m+m.gcd r < m*r) (i : Fin m) :
    m * weight i + expense r i < m * expense r i := by
  have hp := place_pos i
  have hs : m ≤ m.gcd r * place i + (m - 1) * padding r i := by
    rcases Nat.eq_zero_or_pos (padding r i) with h|h
    · rw [h,mul_zero,add_zero,mul_comm]
      exact short_slot h
    have hu := Nat.mul_pos (Nat.gcd_pos_of_pos_left r i.pos) hp
    have hv := Nat.le_mul_of_pos_right (m-1) h
    omega
  have he := Nat.mul_lt_mul_of_pos_right hg hp
  have hz : (m-1)*padding r i + padding r i = m*padding r i := by
    rw [← Nat.succ_mul,show (m-1).succ = m by have := i.pos; omega]
  unfold weight expense
  linarith only [hs,hz,he]

lemma exponent_gap (hm : 0 < m) (hr : 0 < r) (hg : r+m+m.gcd r < m*r) :
    1 < (m:ℝ) * (1-exponent m r) := by
  obtain ⟨i,hi⟩ := (optimum hm hr).attained
  have h : (m:ℝ)*weight i + expense r i < (m:ℝ)*expense r i := by exact_mod_cast slot_gap hg i
  rw [mem_maxima.mp hi] at h
  apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α := ℝ) (expense r i))
  linarith only [h]

def cost (r : ℕ) : Option (Fin m) → ℕ
  | none => r
  | some i => expense r i

def gain : Option (Fin m) → ℕ
  | none => 1
  | some i => weight i

lemma more_optimum (hm : 0 < m) (hr : 0 < r) :
    Optimum (cost r : Option (Fin m) → ℕ) gain (exponent m r) := by
  have h := optimum hm hr
  obtain ⟨j,hj⟩ := h.attained
  refine ⟨h.positive,?_,?_,some j,by simpa only [mem_maxima,gain,cost] using hj⟩
  · rintro (_|i)
    · exact hr
    · exact h.cost _
  rintro (_|i)
  · simpa only [gain,cost,Nat.cast_one] using (slack hm hr).le
  exact h.bound i

lemma more_maxima (hm : 0 < m) (hr : 0 < r) :
    #(maxima (cost r : Option (Fin m) → ℕ) gain (exponent m r))-1 = logarithms m r := by
  unfold logarithms
  congr 1
  symm
  apply card_bij (fun i _ => some i)
  · intro i h; simpa only [mem_maxima,gain,cost] using h
  · exact fun _ _ _ _ h => Option.some.inj h
  rintro (_|i) hi
  · have hh := mem_maxima.mp hi
    simp only [gain,cost,Nat.cast_one] at hh
    exact ((slack hm hr).ne hh).elim
  exact ⟨i,by simpa only [mem_maxima,gain,cost] using hi,rfl⟩

end PowerTwists
