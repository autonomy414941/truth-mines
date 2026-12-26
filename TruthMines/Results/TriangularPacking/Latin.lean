module

public import TruthMines.Results.TriangularPacking.Grid
public import Mathlib.Data.ZMod.Basic

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.TriangularPacking

/-!
## Marking triples by a Latin square

Use the midpoint relation in the cyclic group of order `2*t+1`.
Exactly one marked triple extends each ordered pair in each
projection, and the only marked triples within groups are diagonal.
-/

variable {t d : ℕ} {i j k a b c : Idx t}

theorem size_idx (t : ℕ) : Fintype.card (Idx t) = 2*t+1 := by
  simp [Idx, Nat.mul_comm]

def lab (t : ℕ) : Idx t ≃ ZMod (2*t+1) :=
  Fintype.equivOfCardEq ((size_idx t).trans (ZMod.card _).symm)

private theorem two_unit (t : ℕ) : IsUnit (2 : ZMod (2*t+1)) := by
  simpa using (ZMod.isUnit_iff_coprime 2 (2*t+1)).mpr
    (Nat.coprime_two_left.mpr ⟨t, rfl⟩)

def Mark (i j k : Idx t) := lab t i + lab t j = 2 * lab t k

theorem diagonal (i : Idx t) : Mark i i i := (two_mul _).symm

theorem latinX (j k : Idx t) : ∃! i, Mark i j k := by
  refine ⟨(lab t).symm (2 * lab t k - lab t j), ?_, ?_⟩
  · simp [Mark]
  · intro i hi
    apply (lab t).injective
    rw [Equiv.apply_symm_apply, eq_sub_iff_add_eq]
    exact hi

theorem latinY (i k : Idx t) : ∃! j, Mark i j k := by
  simpa only [Mark, add_comm (lab t i)] using latinX i k

theorem latinZ (i j : Idx t) : ∃! k, Mark i j k := by
  have bi : Function.Bijective (fun z : ZMod (2*t+1) => 2 * z) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => (two_unit t).mul_left_cancel h, rfl⟩
  obtain ⟨z, hz⟩ := bi.2 (lab t i + lab t j)
  refine ⟨(lab t).symm z, ?_, ?_⟩
  · simpa only [Mark, Equiv.apply_symm_apply] using hz.symm
  · intro k hk
    apply (lab t).injective
    rw [Equiv.apply_symm_apply]
    exact bi.1 (hk.symm.trans hz.symm)

theorem Mark.distinct (h : Mark i j k) (r : remote i j k) :
    i ≠ j ∧ j ≠ k ∧ k ≠ i := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    obtain rfl := (latinZ i i).unique h (diagonal i)
    exact r ⟨rfl, rfl⟩
  · rintro rfl
    obtain rfl := (latinX j j).unique h (diagonal j)
    exact r ⟨rfl, rfl⟩
  · rintro rfl
    obtain rfl := (latinY k k).unique h (diagonal k)
    exact r ⟨rfl, rfl⟩

private theorem same_group (h : grp i = grp j) (h' : grp j = grp k) :
    i = j ∨ j = k ∨ k = i := by
  cases i with
  | none => cases j <;> simp_all [grp]
  | some p =>
    obtain ⟨p, u⟩ := p
    cases j with
    | none => simp [grp] at h
    | some q =>
      obtain ⟨q, v⟩ := q
      cases k with
      | none => simp [grp] at h'
      | some r =>
        obtain ⟨r, w⟩ := r
        simp [grp] at h h'
        subst p r
        cases u <;> cases v <;> cases w <;> simp

theorem Mark.internal (h : Mark i j k) (r : ¬ remote i j k) :
    i = j ∧ j = k := by
  unfold remote at r
  obtain ⟨p, q⟩ := not_not.mp r
  rcases same_group p q with rfl|rfl|rfl
  · exact ⟨rfl, (latinZ i i).unique (diagonal i) h⟩
  · exact ⟨(latinX j j).unique h (diagonal j), rfl⟩
  · have e := (latinY k k).unique h (diagonal k)
    exact ⟨e.symm, e⟩

/-- Each external macro-cell can use ordinary points in it and,
if marked, the three opposite faces. -/
def Cell (i j k : Idx t) (x y z : Letter t d) : Prop :=
  Interior i j k x y z ∨
    Mark i j k ∧ (Wing j k x y z ∨ Wing k i y z x ∨ Wing i j z x y)

variable {x y z : Letter t d}

theorem Cell.unique (h : Cell i j k x y z) (h' : Cell a b c x y z) :
    i = a ∧ j = b ∧ k = c := by
  rcases h with p | ⟨m, p|p|p⟩ <;> rcases h' with q | ⟨n, q|q|q⟩
  · exact ⟨p.2.1.unique q.2.1, p.2.2.1.unique q.2.2.1, p.2.2.2.unique q.2.2.2⟩
  · exact (p.no_wing q).elim
  · exact (p.rot.no_wing q).elim
  · exact (p.rot.rot.no_wing q).elim
  · exact (q.no_wing p).elim
  · obtain ⟨rfl, rfl⟩ := p.unique q
    exact ⟨(latinX j k).unique m n, rfl, rfl⟩
  · exact (p.skew q).elim
  · exact (q.skew p).elim
  · exact (q.rot.no_wing p).elim
  · exact (q.skew p).elim
  · obtain ⟨rfl, rfl⟩ := p.unique q
    exact ⟨rfl, (latinY i k).unique m n, rfl⟩
  · exact (p.skew q).elim
  · exact (q.rot.rot.no_wing p).elim
  · exact (p.skew q).elim
  · exact (q.skew p).elim
  · obtain ⟨rfl, rfl⟩ := p.unique q
    exact ⟨rfl, rfl, (latinZ i j).unique m n⟩

theorem Local.no_cell {g : GroupId t} (h : Local g x y z) (q : Cell i j k x y z) :
    False := by
  rcases q with p|⟨_,p|p|p⟩
  · exact h.no_interior p
  · exact (h.2.2.2.2 j k).1 p
  · exact (h.2.2.2.2 k i).2.1 p
  · exact (h.2.2.2.2 i j).2.2 p

end TruthMines.Results.TriangularPacking
