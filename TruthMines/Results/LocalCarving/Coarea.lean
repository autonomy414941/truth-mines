module

public import TruthMines.Results.LocalCarving.Transport
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

noncomputable section

namespace TruthMines.Results.LocalCarving

open Finset
open scoped BigOperators Classical

variable {V L : Type} [Fintype V] [Fintype L]

private theorem below {n a : ℕ} (ha : a ≤ n) :
    (∑ j ∈ range n, if j < a then 1 else 0) = a := by
  have h : (range n).filter (fun j => j < a) = range a := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [← card_filter, h, card_range]

private theorem band {n a b : ℕ} (ha : a ≤ n) :
    (∑ j ∈ range n, if j < a ∧ ¬ j < b then 1 else 0) = a - b := by
  have ht := below ((min_le_left a b).trans ha)
  have hh : (∑ j ∈ range n, if j < min a b then 1 else 0) +
      (∑ j ∈ range n, if j < a ∧ ¬j < b then 1 else 0) = a := by
    rw [← sum_add_distrib]
    refine Eq.trans ?_ (below ha)
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> omega
  omega

def layer (U : Finset V) (f : V → V) (j : ℕ) : Finset V :=
  univ.filter fun x => j < mass U f x

theorem total (U : Finset V) (f : V → V) :
    (∑ j ∈ range #U, #(layer U f j)) = #U := by
  simp only [layer, card_filter (fun x => _ < mass U f x)]
  rw [sum_comm]
  refine Eq.trans ?_ (count_mass U f)
  exact sum_congr rfl fun x _ => below (card_filter_le _ _)

theorem coarea (s : L → V → V) (U : Finset V) (f : V → V) :
    (∑ j ∈ range #U, boundary s (layer U f j)) =
      ∑ i, ∑ x, (mass U f x - mass U f (s i x)) := by
  unfold boundary layer
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [filter_filter, mem_filter, mem_univ, true_and, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => band (card_filter_le _ _)

theorem resolution_bound : Claim.resolution := by
  intro L _ k
  let B := Fin (((Fintype.card L + 1)^(k+1))^2 + 1)
  obtain ⟨C,t,_,hC⟩ := records L B k
  refine ⟨C,t,?_⟩
  intro V _ s hi
  obtain ⟨χ,hχ⟩ := palette s (k+1) hi
  obtain ⟨τ,hτ⟩ := hC V s χ
  refine ⟨τ, ?_, ?_⟩
  · intro i v he
    have h : χ (s i v) = χ v := agree_le (Nat.zero_le k) (hτ _ _ he)
    exact hχ v _ _ (step s (at_start s k v) i) (at_start s (k+1) v) h
  intro U hu
  obtain ⟨f,hf⟩ := representatives hχ hτ U hu
  refine ⟨layer U f, total U f, ?_⟩
  rw [coarea, imbalance]
  exact sum_le_sum fun i _ => transport (s i) (hi i) τ U f
    (fun u v h₁ h₂ h₃ h₄ => hf i u v h₁ h₂ ⟨h₃,h₄⟩)

end TruthMines.Results.LocalCarving
