import TruthMines.PairCoveringBounds.Incidence
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Lattice.Nat

/-!
# Ordinary covering numbers and the Schönheim recurrence
-/

namespace TruthMines.PairCoveringBounds

open Finset

variable {v k t b : ℕ}

/-- An indexed family of blocks of size `k` covers every `t`-set. -/
def IsCovering (B : Fin b → Finset (Fin v)) (k t : ℕ) : Prop :=
  (∀ j, (B j).card = k) ∧ ∀ T : Finset (Fin v), T.card = t → ∃ j, T ⊆ B j

/-- The least number of blocks in an ordinary covering design. -/
noncomputable def coveringNumber (v k t : ℕ) : ℕ :=
  sInf {b : ℕ | ∃ B : Fin b → Finset (Fin v), IsCovering B k t}

theorem coveringNumber_le {B : Fin b → Finset (Fin v)} (h : IsCovering B k t) :
    coveringNumber v k t ≤ b := Nat.sInf_le ⟨B, h⟩

theorem attained (ht : t ≤ k) (hk : k ≤ v) :
    ∃ B : Fin (coveringNumber v k t) → Finset (Fin v), IsCovering B k t := by
  let s := powersetCard k (univ : Finset (Fin v))
  let e := s.equivFin
  suffices hh : IsCovering (fun j => (e.symm j).val) k t from
    Nat.sInf_mem (s := {b : ℕ | ∃ B : Fin b → Finset (Fin v), IsCovering B k t})
      ⟨s.card, _, hh⟩
  refine ⟨fun j => (mem_powersetCard.mp (e.symm j).property).2, ?_⟩
  intro T hT
  obtain ⟨A, hA, hs⟩ := exists_superset_card_eq (hT.le.trans ht) (by simpa using hk)
  have hmem : A ∈ s := mem_powersetCard.mpr ⟨subset_univ _, hs⟩
  exact ⟨e ⟨A, hmem⟩, by simpa using hA⟩

theorem pair_iff {B : Fin b → Finset (Fin v)} :
    IsCovering B k 2 ↔ IsPairCover B k 1 := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h x y hxy
    obtain ⟨j, hj⟩ := h {x, y} (card_pair hxy)
    exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj (by simp), hj (by simp)⟩⟩
  · intro h T hT
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hT
    obtain ⟨j, hj⟩ := card_pos.mp (h x y hxy)
    obtain ⟨-, hx, hy⟩ := mem_filter.mp hj
    exact ⟨j, insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩⟩

private lemma link_bound {B : Fin b → Finset (Fin (v + 1))}
    (h : IsCovering B (k + 1) (t + 1)) (x : Fin (v + 1)) :
    coveringNumber v k t ≤ (univ.filter fun j => x ∈ B j).card := by
  let s := univ.filter fun j => x ∈ B j
  let e := s.equivFin
  let L : Fin s.card → Finset (Fin v) :=
    fun i => univ.filter fun y => x.succAbove y ∈ B (e.symm i).val
  apply coveringNumber_le (B := L)
  constructor
  · intro i
    let j := (e.symm i).val
    have hj : x ∈ B j := (mem_filter.mp (e.symm i).property).2
    have he : (L i).map x.succAboveEmb = (B j).erase x := by
      ext z
      rw [mem_map, mem_erase]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨x.succAbove_ne y, (mem_filter.mp hy).2⟩
      · rintro ⟨hne, hz⟩
        obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hne
        exact ⟨y, mem_filter.mpr ⟨mem_univ _, hz⟩, rfl⟩
    rw [← card_map (f := x.succAboveEmb), he, card_erase_of_mem hj, h.1]
    omega
  · intro T hT
    have hx : x ∉ T.map x.succAboveEmb := by
      intro hx
      obtain ⟨y, -, he⟩ := mem_map.mp hx
      exact x.succAbove_ne y he
    obtain ⟨j, hj⟩ := h.2 (insert x (T.map x.succAboveEmb))
      (by rw [card_insert_of_notMem hx, card_map, hT])
    have hjs : j ∈ s := mem_filter.mpr ⟨mem_univ _, hj (mem_insert_self _ _)⟩
    refine ⟨e ⟨j, hjs⟩, fun y hy => mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [Equiv.symm_apply_apply]
    exact hj (mem_insert_of_mem (mem_map.mpr ⟨y, hy, rfl⟩))

/-- Schönheim's bound with the ceiling taken at each step. -/
theorem schoenheim (ht : t ≤ k) (hk : k ≤ v) :
    ((v + 1) * coveringNumber v k t + k) / (k + 1) ≤ coveringNumber (v + 1) (k + 1) (t + 1) := by
  obtain ⟨B, h⟩ := attained (Nat.succ_le_succ ht) (Nat.succ_le_succ hk)
  have total := sum_le_sum (s := univ) (fun x _ => link_bound h x)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id,
    card_filter] at total
  rw [sum_comm] at total
  have col (j : Fin (coveringNumber (v+1) (k+1) (t+1))) :
      (∑ x, if x ∈ B j then 1 else 0) = k + 1 := by simp [h.1]
  simp only [col, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at total
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul (coveringNumber (v + 1) (k + 1) (t + 1))]
  exact Nat.add_lt_add_of_le_of_lt total (Nat.lt_succ_self k)

end TruthMines.PairCoveringBounds
