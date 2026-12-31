module

public import TruthMines.Core.Distributed.ExecutionCells.Parity
public import Mathlib.Data.Finset.Max

/-!
# Splitting the diagonal between two input coordinates

Split a nonempty ordered set at a member v, including v on both sides.
The sum of these pairs of faces is the Alexander–Whitney diagonal in
characteristic two. Deleting a member other than v gives a split of a
smaller set. Deletions of v telescope, leaving only empty end faces.
-/

@[expose] public section

namespace TruthMines.Core.Distributed.ExecutionCells.Split

open Finset

variable {D : Type} [LinearOrder D]

def lo (U : Finset D) (v : D) : Finset D := U.filter (· ≤ v)

def hi (U : Finset D) (v : D) : Finset D := U.filter (v ≤ ·)

theorem left {U : Finset D} {v : D} (h : v ∈ U) : v ∈ lo U v :=
  mem_filter.mpr ⟨h, le_rfl⟩

theorem right {U : Finset D} {v : D} (h : v ∈ U) : v ∈ hi U v :=
  mem_filter.mpr ⟨h, le_rfl⟩

theorem lo_sub (U : Finset D) (v : D) : lo U v ⊆ U := filter_subset _ _

theorem hi_sub (U : Finset D) (v : D) : hi U v ⊆ U := filter_subset _ _

theorem size {U : Finset D} {v : D} (h : v ∈ U) :
    (lo U v).card + (hi U v).card = U.card + 1 := by
  have e : (hi U v).erase v = U.filter (fun x => ¬x ≤ v) := by
    ext x
    simp only [mem_erase, hi, mem_filter, not_le]
    constructor
    · exact fun ⟨h₁,h₂,h₃⟩ => ⟨h₂,lt_of_le_of_ne h₃ (Ne.symm h₁)⟩
    · exact fun ⟨h₁,h₂⟩ => ⟨h₂.ne',h₁,h₂.le⟩
  have a := card_erase_add_one (right h)
  rw [e] at a
  unfold lo
  have := card_filter_add_card_filter_not (s := U) (· ≤ v)
  omega

variable (f : Finset D → Finset D → ZMod 2)

private theorem cuts (U : Finset D) :
    (∑ v ∈ U, (f ((lo U v).erase v) (hi U v) + f (lo U v) ((hi U v).erase v))) =
      f ∅ U + f U ∅ := by
  induction U using induction_on_min generalizing f with
  | empty => exact (sum_empty).trans ((by decide : ∀ a : ZMod 2, a + a = 0) _).symm
  | insert p U hp ih =>
    have hn : p ∉ U := fun h => (hp p h).false
    have ep : lo (insert p U) p = {p} := by
      ext z
      by_cases e : z = p
      · simp [e, lo]
      · simp only [lo, mem_filter, mem_insert, mem_singleton, e, false_or]
        exact iff_of_false (fun h => (hp z h.1).not_ge h.2) id
    have eq : hi (insert p U) p = insert p U := by
      refine filter_true_of_mem fun z hz => ?_
      rcases mem_insert.mp hz with rfl | hz
      · exact le_rfl
      · exact (hp z hz).le
    rw [sum_insert hn, ep, eq, erase_insert hn, erase_singleton]
    have a := ih (fun L H => f (insert p L) H)
    have es : (∑ v ∈ U, (f ((lo (insert p U) v).erase v) (hi (insert p U) v) +
        f (lo (insert p U) v) ((hi (insert p U) v).erase v))) =
        f (insert p ∅) U + f (insert p U) ∅ := by
      refine Eq.trans ?_ a
      refine sum_congr rfl fun v hv => ?_
      have e := hp v hv
      simp only [lo, hi, filter_insert, e.le, e.not_ge, ite_true, ite_false,
        erase_insert_of_ne e.ne]
    rw [es, add_assoc, ← add_assoc (f {p} U)]
    rw [show insert p (∅ : Finset D) = {p} from rfl, (by decide : ∀ a : ZMod 2, a + a = 0),
      zero_add]

private theorem at_split (U : Finset D) (v : D) (hv : v ∈ U) :
    ((∑ x ∈ lo U v, f ((lo U v).erase x) (hi U v)) +
      (∑ x ∈ hi U v, f (lo U v) ((hi U v).erase x))) =
    (∑ x ∈ U.erase v, f (lo (U.erase x) v) (hi (U.erase x) v)) +
      (f ((lo U v).erase v) (hi U v) + f (lo U v) ((hi U v).erase v)) := by
  rw [← sum_erase_add _ _ (left hv), ← sum_erase_add _ _ (right hv), add_add_add_comm]
  congr 1
  simp only [lo, hi, ← filter_erase, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have h := (mem_erase.mp hx).1
  rcases h.lt_or_gt with e | e
  · have h' : x ∉ U.filter (v ≤ ·) := fun hu => e.not_ge (mem_filter.mp hu).2
    simp only [e.le, e.not_ge, ite_true, ite_false, add_zero, filter_erase, erase_eq_of_notMem h']
  · have h' : x ∉ U.filter (· ≤ v) := fun hu => e.not_ge (mem_filter.mp hu).2
    simp only [e.le, e.not_ge, ite_true, ite_false, zero_add, filter_erase, erase_eq_of_notMem h']

theorem boundary (U : Finset D) (hl : f ∅ U = 0) (hr : f U ∅ = 0) :
    (∑ v ∈ U, ((∑ x ∈ lo U v, f ((lo U v).erase x) (hi U v)) +
      (∑ x ∈ hi U v, f (lo U v) ((hi U v).erase x)))) =
      ∑ x ∈ U, ∑ v ∈ U.erase x, f (lo (U.erase x) v) (hi (U.erase x) v) := by
  rw [sum_congr rfl (at_split f U), sum_add_distrib, cuts, hl, hr, add_zero, add_zero]
  rw [sum_sigma' (σ := fun _ => D), sum_sigma' (σ := fun _ => D)]
  have flip {a b : D} (ha : a ∈ U) (hb : b ∈ U.erase a) : b ∈ U ∧ a ∈ U.erase b :=
    ⟨(mem_erase.mp hb).2, mem_erase.mpr ⟨(mem_erase.mp hb).1.symm, ha⟩⟩
  refine sum_nbij' (fun x => ⟨x.2, x.1⟩) (fun x => ⟨x.2, x.1⟩) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  all_goals
    rintro ⟨a,b⟩ h
    exact mem_sigma.mpr (flip (mem_sigma.mp h).1 (mem_sigma.mp h).2)

end TruthMines.Core.Distributed.ExecutionCells.Split
