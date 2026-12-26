module

public import TruthMines.Results.PrescribedBases.Coordinates

/-! # Eliminating the last position and all private variables -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases

variable {V S : Type} {q b k : ℕ}

lemma split_rows (s : ZMod q) (a : Addr q k) :
    (∃ j, a = reserved s j) ∨ ∃ u, a = regular s u := by
  rcases a with _ | ⟨j, _ | ⟨r,i⟩⟩
  · exact Or.inr ⟨none,rfl⟩
  · exact Or.inr ⟨some (j,s,none), by simp [regular, useRow]⟩
  · by_cases hr : r = s ∧ i = none
    · obtain ⟨rfl,rfl⟩ := hr
      exact Or.inl ⟨j,rfl⟩
    · exact Or.inr ⟨some (j,r,i), by simp [regular, useRow, hr]⟩

abbrev Batch (q k : ℕ) := Pos k → Input q k → ℤ

namespace Plan

variable [Fintype V] [NeZero q] (D : Plan V S q b k)

noncomputable def total (s : ZMod q) (e : Fin b × S) (X : Batch q k) (a : Addr q k) : ℤ :=
  ∑ i, D.act (D.edge s e i) (X i) a

lemma total_reserved {s : ZMod q} (hs : D.good s) (e : Fin b × S) (X : Batch q k) (j : Pos k) :
    D.total s e X (reserved s j) = if j = none then 0 else X j none := by
  unfold total
  simp_rw [D.at_edge hs e]
  by_cases hj : j = none <;> simp [hj]

lemma total_balance (s : ZMod q) (e : Fin b × S) (X : Batch q k) :
    ∑ a, D.total s e X a = ∑ i, X i none := by
  unfold total
  rw [sum_comm]
  simp_rw [balanced]

lemma private_zero {s : ZMod q} (hs : D.good s) (e : Fin b × S) {X : Batch q k}
    (ht : ∀ i, X i none = 0) (hx : ∀ a, D.total s e X a = 0) :
    ∀ j r i, X i (some (j,r)) = 0 := by
  intro j
  have hoff (r : ZMod q) (hr : r ≠ s) (i : Pos k) : X i (some (j,r)) = 0 := by
    apply congrFun (D.free_other hs e hr (fun i => X i (some (j,r))) ?_) i
    intro l
    simpa only [total, local_row, ht, mul_zero, ite_self, add_zero] using
      hx (some (j,some (r,l)))
  have hon : Free (atop D.w D.d) (D.edge s e) := by
    have hh := D.free ∅ (D.edge s e) ⟨none, notMem_empty _⟩
    have hm : mask ∅ D.w = D.w := by funext v; simp [mask]
    rwa [hm] at hh
  intro r i
  by_cases hr : r = s
  · subst r
    apply congrFun (hon (fun i => X i (some (j,s))) ?_) i
    rintro (_ | l)
    · have he (i : Pos k) :
          D.act (D.edge s e i) (X i) (some (j,none)) = D.w (D.edge s e i) * X i (some (j,s)) := by
        rw [global_row, sum_eq_single s]
        · intro r _ hr
          rw [hoff r hr, mul_zero]
        · simp
      simpa only [total, he, atop, Option.elim_none] using hx (some (j,none))
    · simpa only [total, local_row, ht, mul_zero, ite_self, add_zero, atop, Option.elim_some] using
        hx (some (j,some (s,some l)))
  · exact hoff r hr i

lemma kernel {s : ZMod q} (hs : D.good s) (e : Fin b × S) {X : Batch q k}
    (ht : ∀ i, X (some i) none = 0) (hx : ∀ a, D.total s e X (regular s a) = 0) :
    X = 0 := by
  have hy (a) : D.total s e X a = 0 := by
    rcases split_rows s a with ⟨j, rfl⟩ | ⟨u, rfl⟩
    · rw [D.total_reserved hs]
      cases j <;> simp [ht]
    · exact hx u
  have hh (i : Pos k) : X i none = 0 := by
    cases i
    · simpa only [hy, sum_const_zero, Fintype.sum_option, ht, add_zero] using
        (D.total_balance s e X).symm
    · apply ht
  ext i (_ | ⟨j,r⟩)
  · exact hh i
  · exact D.private_zero hs e hh hy j r i

end Plan

end TruthMines.Results.PrescribedBases
