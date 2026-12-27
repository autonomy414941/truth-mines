module

public import TruthMines.Results.AngularFrobenius.Ultrametric

/-! # Loss at finite precision in an interpolation determinant -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AngularFrobenius

open Filter Topology
open scoped ComplexConjugate

open Finset

private theorem count_levels (s j : ℕ) :
    (∑ k ∈ range s, if k < j then 1 else 0) = min j s := by
  rw [← card_filter]
  have he : {k ∈ range s | k < j} = range (min j s) := by
    ext k
    simp [and_comm]
  rw [he, card_range]

/-- In a nonzero multilinear term the charges below s are distinct. -/
theorem charge_lower {d s : ℕ} (w : Fin d → ℕ)
    (hw : ∀ i, w i ≤ s) (hi : Set.InjOn w {i | w i < s}) :
    (∑ i : Fin d, min i.val s) ≤ ∑ i, w i := by
  have hlevel (k : ℕ) (hk : k ∈ range s) :
      #{i : Fin d | k < i.val} ≤ #{i : Fin d | k < w i} := by
    rw [mem_range] at hk
    have he := card_filter_add_card_filter_not (s := (univ : Finset (Fin d)))
      (fun i => k < i.val)
    have he' := card_filter_add_card_filter_not (s := (univ : Finset (Fin d)))
      (fun i => k < w i)
    have hle : #{i : Fin d | ¬ k < w i} ≤ #{i : Fin d | ¬ k < i.val} := by
      by_cases hkd : k < d
      · have h1 : #{i : Fin d | ¬ k < w i} ≤ #(range (k+1)) := by
          apply card_le_card_of_injOn w
          · intro i h
            rw [mem_coe, mem_filter] at h
            rw [mem_coe,mem_range]
            omega
          · apply hi.mono
            intro i h
            rw [mem_coe,mem_filter] at h
            exact lt_of_le_of_lt (le_of_not_gt h.2) hk
        have h2 : univ.filter (fun i : Fin d => ¬ k < i.val) = Finset.Iic (⟨k,hkd⟩ : Fin d) := by
          ext i
          simp [Fin.le_def]
        rw [h2, Fin.card_Iic]
        rw [card_range] at h1
        exact h1
      · have heq : univ.filter (fun i : Fin d => ¬ k < i.val) = univ := by
          apply filter_true_of_mem
          intro i _
          omega
        rw [heq]
        exact card_le_univ _
    omega
  have he : (∑ i, w i) = ∑ i, min (w i) s :=
    sum_congr rfl fun i _ => (min_eq_left (hw i)).symm
  rw [he]
  simp_rw [← count_levels]
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin d))) (t := range s)]
  exact sum_le_sum fun k hk => by simpa only [card_filter] using hlevel k hk

end TruthMines.Results.AngularFrobenius
