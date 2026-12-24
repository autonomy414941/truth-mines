module

public import TruthMines.OddRadon.OneForm

/-!
# Exactness on symmetric one-forms of the product-one torus

Remove a marked upper entry before evaluating on the edge directed
toward a second marked entry. Permutation invariance and additivity
give independence of both choices. No averaging denominator is needed.
-/

@[expose] public section

namespace TruthMines.OddRadon

noncomputable section

namespace Node.OneForm

open Finset

variable {I P : Type*} [DecidableEq I] [AddCommGroup P] [IsAddTorsionFree P]
  (f : OneForm I P)

theorem independent {s : Finset I} {i j k l : I}
    (hi : i ∈ s) (hj : j ∈ s) (hij : j ≠ i)
    (hk : k ∈ s) (hl : l ∈ s) (hkl : l ≠ k) :
    f.val (s.erase i) i j = f.val (s.erase k) k l := by
  have hs := stabilized (show i ∈ s ↔ k ∈ s from iff_of_true hi hk)
  have hp := f.perm (Equiv.swap i k) (s.erase i) i j
  rw [map_erase, hs, Equiv.toEmbedding_apply, Equiv.swap_apply_left] at hp
  have hj' : Equiv.swap i k j ∈ s.erase k := by
    have ha := mem_map_of_mem (Equiv.swap i k).toEmbedding (mem_erase.mpr ⟨hij,hj⟩)
    rw [map_erase, hs, Equiv.toEmbedding_apply, Equiv.swap_apply_left] at ha
    exact ha
  have hz := f.same (iff_of_true hj' (mem_erase.mpr ⟨hkl,hl⟩))
  have ha := f.chain (s.erase k) k (Equiv.swap i k j) l
  rw [hz, add_zero, hp] at ha
  exact ha

omit [IsAddTorsionFree P] in
def value (s : Finset I) : P := by
  classical
  exact if h : 1 < #s then
    let i := (card_pos.mp (by omega : 0 < #s)).choose
    f.val (s.erase i) i (exists_mem_ne h i).choose
  else 0

theorem value_eq {s : Finset I} {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hne : j ≠ i) :
    f.value s = f.val (s.erase i) i j := by
  have h := one_lt_card.mpr ⟨j,hj,i,hi,hne⟩
  unfold value
  rw [dite_eq_left h]
  exact f.independent (Exists.choose_spec (card_pos.mp (by omega : 0 < #s)))
    (Exists.choose_spec (exists_mem_ne h _)).1
    (Exists.choose_spec (exists_mem_ne h _)).2 hi hj hne

theorem symmetric_value : Symmetric f.value := by
  intro σ s
  by_cases h : 1 < #s
  · obtain ⟨j,hj,i,hi,hne⟩ := one_lt_card.mp h
    rw [f.value_eq hi hj hne, f.value_eq (mem_map_of_mem σ.toEmbedding hi)
      (mem_map_of_mem σ.toEmbedding hj) (σ.injective.ne hne), ← map_erase]
    exact f.perm σ (s.erase i) i j
  · simp [value,h]

theorem primitive {s : Finset I} {i j : I} (hi : i ∉ s) (hj : j ∈ s) :
    lower f.value i s = f.val s i j := by
  rw [lower, ite_eq_right hi, f.value_eq (mem_insert_self i s) (mem_insert_of_mem hj)
    (show j ≠ i by rintro rfl; contradiction), erase_insert hi]

theorem exact_one : ∃ v, Symmetric v ∧ ∀ s i j, diff v s i j = f.val s i j := by
  refine ⟨f.value, f.symmetric_value, ?_⟩
  intro s i j
  unfold diff
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · simp [lower, hi, hj, f.same (iff_of_true hi hj)]
    · rw [f.primitive hj hi, lower, ite_eq_left hi, zero_sub, ← f.skew]
  · by_cases hj : j ∈ s
    · rw [f.primitive hi hj, lower, ite_eq_left hj, sub_zero]
    · have hs := stabilized (show i ∈ s ↔ j ∈ s from iff_of_false hi hj)
      have h := f.symmetric_value (Equiv.swap i j) (insert i s)
      rw [Finset.map_insert, hs, Equiv.toEmbedding_apply, Equiv.swap_apply_left] at h
      simp [lower, hi, hj, h, f.same (iff_of_false hi hj)]

end Node.OneForm

end

end TruthMines.OddRadon
