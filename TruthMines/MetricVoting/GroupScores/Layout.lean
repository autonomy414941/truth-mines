module

public import TruthMines.MetricVoting.GroupScores.Slot
public import TruthMines.MetricVoting.GroupScores.Intervals
import Mathlib.Tactic.Linarith

/-!
# Residual prefixes and the split at the leader

An ordered family has at most one top segment. Place a split at the end of
the corresponding residual interval, or at the very end if all top segments
are empty. No residual interval straddles the split.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores

open Finset
open scoped Classical

variable {ι : Type} {I : Finset ι} {key : ι → ℕ} {a : ι → Slot}

structure Layout (I : Finset ι) (key : ι → ℕ) (a : ι → Slot) : Prop where
  legal : ∀ i ∈ I, (a i).valid
  start : ∀ i ∈ I, (a i).p = offset (fun j => (a j).l) key I i
  total : mass (fun j => (a j).size) I ≤ 1

theorem offset_end {l : ι → ℝ} (hn : ∀ i ∈ I, 0 ≤ l i)
    (key : ι → ℕ) {i : ι} (hi : i ∈ I) : offset l key I i + l i ≤ mass l I := by
  have hsub : insert i (prior key I i) ⊆ I :=
    insert_subset hi (filter_subset _ _)
  have he := sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hn j hj)
  rw [sum_insert (by simp), add_comm] at he
  exact he

namespace Layout

theorem end_le (h : Layout I key a) {i : ι} (hi : i ∈ I) :
    (a i).e ≤ mass (fun j => (a j).l) I := by
  rw [Slot.e, h.start i hi]
  exact offset_end (fun j hj => (h.legal j hj).l0) key hi

theorem nonoverlap (h : Layout I key a) {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    (hij : key j < key i) : (a i).e ≤ (a j).p := by
  have hsub : insert i (prior key I i) ⊆ prior key I j := by
    refine insert_subset (mem_prior.mpr ⟨hi,hij⟩) ?_
    intro k hk
    exact mem_prior.mpr ⟨(mem_prior.mp hk).1, hij.trans (mem_prior.mp hk).2⟩
  have he := sum_le_sum_of_subset_of_nonneg hsub
    (fun k hk _ => (h.legal k (mem_prior.mp hk).1).l0)
  rw [sum_insert (by simp), add_comm] at he
  rw [Slot.e, h.start i hi, h.start j hj]
  exact he

/-- `X` is the last prefix rounded forwards. -/
theorem split (h : Layout I key a) (hk : Set.InjOn key I)
    (hl : ∀ i ∈ I, ∀ j ∈ I, (a i).z < 1 → (a j).z < 1 → i = j) :
    ∃ X, 0 ≤ X ∧ X ≤ mass (fun j => (a j).l) I ∧
      (∀ i ∈ I, (a i).e ≤ X ∨ X ≤ (a i).p) ∧
      (∀ i ∈ I, (a i).z < 1 → (a i).e = X) := by
  by_cases hh : ∃ i ∈ I, (a i).z < 1
  · obtain ⟨j,hj,hz⟩ := hh
    refine ⟨(a j).e, add_nonneg (h.legal j hj).p0 (h.legal j hj).l0, h.end_le hj,
      fun i hi => ?_, fun i hi hi' => congrArg (fun k => (a k).e) (hl i hi j hj hi' hz)⟩
    rcases lt_trichotomy (key i) (key j) with ht|he|ht
    · exact .inr (h.nonoverlap hj hi ht)
    · rw [hk hi hj he]
      exact .inl le_rfl
    · exact .inl ((h.nonoverlap hi hj ht).trans (le_add_of_nonneg_right (h.legal j hj).l0))
  · exact ⟨_, sum_nonneg (fun i hi => (h.legal i hi).l0), le_rfl,
       fun i hi => .inl (h.end_le hi), fun i hi hz => (hh ⟨i,hi,hz⟩).elim⟩

/-- Telescoping the new lengths on any initial part of the order. -/
theorem remap (h : Layout I key a) (hk : Set.InjOn key I)
    (F : ℝ → ℝ) (h0 : F 0 = 0) (l : ι → ℝ)
    (hl : ∀ i ∈ I, l i = F (a i).e - F (a i).p)
    (J : Finset ι) (hj : J ⊆ I)
    (hi : ∀ i ∈ J, ∀ j ∈ I, key i < key j → j ∈ J) :
    mass l J = F (mass (fun j => (a j).l) J) := by
  let r (i : ι) := (a i).l
  have he := inc_sum F 0 r key J (hk.mono hj)
  simp only [zero_add, inc, h0, sub_zero] at he
  refine Eq.trans (sum_congr rfl ?_) he
  intro i him
  have hp : prior key J i = prior key I i := by
    ext j
    rw [mem_prior, mem_prior]
    exact ⟨fun h => ⟨hj h.1,h.2⟩, fun h => ⟨hi i him j h.1 h.2,h.2⟩⟩
  rw [hl i (hj him), Slot.e, h.start i (hj him), offset, offset, hp]

theorem top_sum (h : Layout I key a)
    (hl : ∀ i ∈ I, ∀ j ∈ I, (a i).z < 1 → (a j).z < 1 → i = j)
    (F : ℝ → ℝ) (h0 : F 0 = 0) :
    (∑ i ∈ I, F (1-(a i).z)) = F (∑ i ∈ I, (1-(a i).z)) := by
  by_cases hh : ∃ i ∈ I, (a i).z < 1
  · obtain ⟨i,hi,hz⟩ := hh
    have hu (j : ι) (hj : j ∈ I) (hne : j ≠ i) : 1 - (a j).z = 0 :=
      sub_eq_zero.mpr (le_antisymm (not_lt.mp fun ht => hne (hl j hj i hi ht hz))
        (h.legal j hj).z1)
    rw [sum_eq_single_of_mem i hi (fun j hj hn => by rw [hu j hj hn,h0]),
      sum_eq_single_of_mem i hi hu]
  · have hu (i : ι) (hi : i ∈ I) : 1 - (a i).z = 0 :=
      sub_eq_zero.mpr (le_antisymm (not_lt.mp fun hz => hh ⟨i,hi,hz⟩) (h.legal i hi).z1)
    rw [sum_eq_zero (fun i hi => by rw [hu i hi,h0]), sum_eq_zero hu, h0]

end Layout
end TruthMines.MetricVoting.GroupScores
