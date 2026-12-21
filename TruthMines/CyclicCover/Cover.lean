import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-! A partite hypergraph with a large gap between integral and fractional
cover costs, in the style of Aharoni, Holzman and Krivelevich. -/

namespace TruthMines.CyclicCover
open Finset
noncomputable section

variable {s n L : ℕ}

def weight (n : ℕ) (v : Fin L) : ℕ := 2*n - v.val

def Edge (s n L : ℕ) := {e : Fin s → Fin L // L ≤ ∑ i, weight n (e i)}

instance : Fintype (Edge s n L) := by unfold Edge; infer_instance

private theorem survivor (A : Finset (Fin L)) (h : #A < L) :
    ∃ v : Fin L, v ∉ A ∧ v.val ≤ #A := by
  by_contra! hh
  have hc : Iic (⟨#A,h⟩ : Fin L) ⊆ A := by
    intro v hv
    by_contra hn
    exact (hh v hn).not_ge (show v ≤ ⟨#A,h⟩ from mem_Iic.mp hv)
  have := card_le_card hc
  rw [Fin.card_Iic] at this
  exact Nat.not_succ_le_self _ this

theorem integral_cover (hL : L = s*n) (A : Fin s → Finset (Fin L))
    (h : ∀ e : Edge s n L, ∃ i, e.val i ∈ A i) :
    L ≤ ∑ i, #(A i) := by
  by_contra! hh
  have hi (i : Fin s) : #(A i) < L :=
    lt_of_le_of_lt (single_le_sum (f := fun i => #(A i)) (by simp) (mem_univ i)) hh
  choose v hv hv' using fun i => survivor (A i) (hi i)
  have he : L ≤ ∑ i, weight n (v i) := by
    have hc : ∑ _ : Fin s, 2*n ≤ ∑ i, (weight n (v i) + #(A i)) :=
      sum_le_sum (fun i _ => by unfold weight; have := hv' i; omega)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_add_distrib,
      show s * (2*n) = 2*L by rw [hL]; ring] at hc
    omega
  obtain ⟨i,hi'⟩ := h ⟨v,he⟩
  exact hv i hi'

theorem fractional_cost (h : 2*n ≤ L) :
    (∑ v : Fin L, weight n v) = n*(2*n+1) := by
  unfold weight
  rw [Fin.sum_univ_eq_sum_range (fun j => 2*n-j)]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sum_range_add, sum_eq_zero (s := range k)
    (fun j _ => Nat.sub_eq_zero_of_le (Nat.le_add_right _ _)), add_zero]
  have ht := sum_range_id_mul_two (2*n+1)
  rw [← sum_range_reflect, Nat.add_sub_cancel, sum_range_succ] at ht
  simp only [Nat.sub_self, add_zero] at ht
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by decide)
  rw [ht]
  ring

end
end TruthMines.CyclicCover
