module

public import TruthMines.Results.CliqueProjection.Statement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

namespace TruthMines.Results.CliqueProjection

open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] {t p r : ℕ}

def loc (E : V → V → Finset (Record t p)) (i : Record t p) : V → V → Prop :=
  fun v w => i ∈ E v w

def slot (E : V → V → Finset (Record t p)) (i : Record t p) : Finset (V × V) :=
  univ.filter (fun e => i ∈ E e.1 e.2)

lemma nslot (E : V → V → Finset (Record t p)) (i : Record t p) :
    (slot E i).card = incidence (loc E i) := by
  simp only [slot, loc, incidence, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  by_cases h : i ∈ E v w <;> simp [h]

lemma total_inc {E : V → V → Finset (Record t p)} (hs : ∀ v w, (E v w).card ≤ r) :
    ∑ i, incidence (loc E i) ≤ r * Fintype.card V ^ 2 := by
  calc
    _ = ∑ i, ∑ e : V × V, if i ∈ E e.1 e.2 then 1 else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rw [← nslot, slot, card_filter]
    _ = ∑ e : V × V, (E e.1 e.2).card := by
      rw [sum_comm]
      simp
    _ ≤ ∑ _e : V × V, r := sum_le_sum (fun e _ => hs e.1 e.2)
    _ = _ := by simp [sq, mul_comm r]

/-- A second record in the same list that never shares a position with i. -/
def Apart (E : V → V → Finset (Record t p)) (i j : Record t p) : Prop :=
  i.1 = j.1 ∧ i ≠ j ∧ ∀ v w, i ∈ E v w → j ∉ E v w

lemma other_slot {E : V → V → Finset (Record t p)}
    (hs : ∀ v w, (E v w).card ≤ r) (i : Record t p)
    (hsmall : (r - 1) * incidence (loc E i) < p - 1) : ∃ j, Apart E i j := by
  let cov := (slot E i).biUnion (fun e => (E e.1 e.2).erase i)
  have hc : cov.card ≤ (r - 1) * incidence (loc E i) := by
    rw [← nslot, mul_comm]
    refine card_biUnion_le_card_mul _ _ _ fun e he => ?_
    rw [card_erase_of_mem (mem_filter.mp he).2]
    exact Nat.sub_le_sub_right (hs e.1 e.2) _
  have small : p - 1 ≤ cov.card → False := fun hh =>
    (not_lt_of_ge (hh.trans hc)) hsmall
  by_contra! hn
  apply small
  have hcard : ((univ : Finset (Fin p)).erase i.2).card = p - 1 := by simp
  rw [← hcard]
  apply card_le_card_of_injOn (fun j => (i.1, j))
  · intro j hj
    have ne : i ≠ (i.1, j) := fun h => (mem_erase.mp hj).1 (congrArg Prod.snd h).symm
    by_contra miss
    apply hn (i.1, j)
    refine ⟨rfl, ne, fun v w hv hw => miss ?_⟩
    exact mem_biUnion.mpr ⟨(v,w), mem_filter.mpr ⟨mem_univ _, hv⟩,
      mem_erase.mpr ⟨ne.symm, hw⟩⟩
  · exact fun _ _ _ _ e => congrArg Prod.snd e

lemma small_record {E : V → V → Finset (Record t p)}
    (ht : 0 < t) (hp : 2 ≤ p) (hs : ∀ v w, (E v w).card ≤ r) :
    ∃ i, t * p * incidence (loc E i) ≤ r * Fintype.card V ^ 2 := by
  have hn : (univ : Finset (Record t p)).Nonempty :=
    ⟨(⟨0, ht⟩, ⟨0, by omega⟩), mem_univ _⟩
  obtain ⟨i, _, hi⟩ := exists_min_image univ (fun i => incidence (loc E i)) hn
  refine ⟨i, le_trans ?_ (total_inc hs)⟩
  calc
    _ = ∑ _j : Record t p, incidence (loc E i) := by simp [Record]
    _ ≤ _ := sum_le_sum hi

end TruthMines.Results.CliqueProjection
