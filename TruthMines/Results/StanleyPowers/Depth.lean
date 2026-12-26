module

public import TruthMines.Results.StanleyPowers.Exact

/-!
# Keeping the depth bound at every power

At fixed new exponents a slice of the power is empty, the whole old
ring, or the original squarefree ideal. All three possibilities give
the required exactness for the old variables. Eliminate the layers
to obtain exactness for all variables.
-/

@[expose] public section

namespace TruthMines.Results.StanleyPowers

open Finset Core.Combinatorics StanleyIdeal MaximumDualVC.Parity

variable {W : Type} [DecidableEq W] [Fintype W] {D : Set (Finset W)}

private theorem flag_le {U : Type} [DecidableEq U] {s t : Finset U} (h : s ⊆ t) (i : U) :
    flag s i ≤ flag t i := by
  by_cases hi : i ∈ s
  · simp [flag, hi, h hi]
  simp [flag, hi]

private theorem supp_add (u : W → ℕ) (s : Finset W) :
    supp (u + flag s) = supp u ∪ s := by
  ext i
  by_cases hi : i ∈ s <;> simp [mem_supp, flag, hi]

private theorem rises (hd : Up D) (m : ℕ) (u : W → ℕ) (v : Bool → ℕ) :
    Rising (strand (ordinary (stairs D) m) u v) := by
  intro y z hy s t hs h
  simp only [strand, Set.mem_ofPred, power_iff hd, supp_add] at h ⊢
  have ha := flag_le hy false
  have hb := flag_le hy true
  rcases h with h | ⟨hl, hm⟩
  · left; omega
  exact .inr ⟨by omega, hd _ hm _ (union_subset_union Subset.rfl hs)⟩

private theorem fixed {r : ℕ} (hd : Up D) (h : KoszulBound D r)
    (hr : r ≤ Fintype.card W) (u : W → ℕ) (v : Bool → ℕ)
    (m : ℕ) (y : Finset Bool) {T : Finset W} (hu : supp u ⊆ T)
    {j : ℕ} (hj : j + Fintype.card W < T.card + r) :
    Vanishes (strand (ordinary (stairs D) m) u v y) T j := by
  let a := v false + flag y false
  let b := v true + flag y true
  have mem (s) : s ∈ strand (ordinary (stairs D) m) u v y ↔
      m ≤ a / 2 + b / 2 ∨ (2 * m ≤ a + b ∧ supp u ∪ s ∈ D) := by
    simp only [strand, Set.mem_ofPred, power_iff hd, supp_add, a, b]
  by_cases h₁ : m ≤ a / 2 + b / 2
  · rw [show strand (ordinary (stairs D) m) u v y = Set.univ by ext; simp [mem, h₁]]
    exact full_exact (by omega)
  by_cases h₂ : 2 * m ≤ a + b
  · rw [show strand (ordinary (stairs D) m) u v y = {s | supp u ∪ s ∈ D} by
      ext; simp [mem, h₁, h₂]]
    exact h T (supp u) hu j hj
  rw [show strand (ordinary (stairs D) m) u v y = ∅ by ext; simp [mem, h₁, h₂]]
  intro f hf _
  refine ⟨0, fun _ _ _ _ => rfl, fun s hs he => ?_⟩
  simp [delta, hf s hs he (Set.notMem_empty _)]

theorem powers_depth {r : ℕ} (hd : Up D) (h : KoszulBound D r)
    (hr : r ≤ Fintype.card W) (m : ℕ) : IdealDepth (ordinary (stairs D) m) r := by
  intro T E u v hu _ k hk
  apply from_layers (rises hd m u v)
  intro y _ j hj
  have he := card_le_univ E
  rw [Fintype.card_bool] at he
  exact fixed hd h hr u v m y hu (by omega)

end TruthMines.Results.StanleyPowers
