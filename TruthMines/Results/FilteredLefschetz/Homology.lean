module

public import TruthMines.Results.FilteredLefschetz.Statement
import TruthMines.Results.FilteredLefschetz.Powers

/-! Passage to homology with a degree-preserving differential. -/

public section

namespace TruthMines.Results.FilteredLefschetz

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]


namespace Next

variable {P Q : Page A} {r : ℕ} {d : A →+ A} {j : ℤ} {x : A}

theorem samePower (h : Next P Q r d) (n : ℕ) (x : A) : Q.up n x = P.up n x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Q.up_succ, P.up_succ, ih, h.op]

theorem oldBoundaries (h : Next P Q r d) (hx : x ∈ P.bd j) : x ∈ Q.bd j := by
  apply (h.boundaries j x).mpr
  refine ⟨0, (P.row _).zero_mem, ?_⟩
  rwa [map_zero, sub_zero]

theorem bounded (h : Next P Q r d) (hb : P.Bounded) : Q.Bounded := by
  obtain ⟨b, hb⟩ := hb
  refine ⟨b, ?_⟩
  intro j hj x hx
  exact h.oldBoundaries (hb j hj ((h.cycles j x).mp hx).1)

variable (h : Next P Q 0 d)

include h

theorem dRow (hx : x ∈ P.row j) : d x ∈ P.row j :=
  P.rowAt (h.diff.rows hx) (by omega)

theorem dBd (hx : x ∈ P.bd j) : d x ∈ P.bd j :=
  P.bdAt (h.diff.bounds hx) (by omega)

theorem cycle_iff : x ∈ Q.row j ↔ x ∈ P.row j ∧ d x ∈ P.bd j := by
  simpa only [Nat.cast_zero, sub_zero] using h.cycles j x

theorem boundary_iff :
    x ∈ Q.bd j ↔ ∃ y ∈ P.row j, x - d y ∈ P.bd j := by
  simpa only [Nat.cast_zero, add_zero] using h.boundaries j x

theorem compare (n : ℕ) (hx : x ∈ P.row (-n : ℤ)) :
    d (P.up n x) - P.up n (d x) ∈ P.bd n :=
  P.bdAt (h.diff.powers n hx) (by omega)

theorem cancel (hp : P.Hard) (n : ℕ) (hx : x ∈ Q.row (-n : ℤ))
    (hu : Q.up n x ∈ Q.bd n) : x ∈ Q.bd (-n : ℤ) := by
  rw [h.samePower] at hu
  obtain ⟨y, hy, hb⟩ := h.boundary_iff.mp hu
  obtain ⟨z, hz, he⟩ := hp.onto n hy
  refine h.boundary_iff.mpr ⟨z, hz, ?_⟩
  apply hp.cancel n ((P.row _).sub_mem (h.cycle_iff.mp hx).1 (h.dRow hz))
  have h₁ := h.dBd he
  rw [map_sub] at h₁
  have ha := (P.bd n).add_mem ((P.bd n).add_mem hb h₁) (h.compare n hz)
  rwa [sub_add_sub_cancel, sub_add_sub_cancel, ← map_sub] at ha

theorem onto (hp : P.Hard) (n : ℕ) (hx : x ∈ Q.row n) :
    ∃ y ∈ Q.row (-n : ℤ), x - Q.up n y ∈ Q.bd n := by
  obtain ⟨hx, hdx⟩ := h.cycle_iff.mp hx
  obtain ⟨y, hy, he⟩ := hp.onto n hx
  refine ⟨y, h.cycle_iff.mpr ⟨hy, ?_⟩, ?_⟩
  · apply hp.cancel n (h.dRow hy)
    have hh := h.dBd he
    rw [map_sub] at hh
    exact P.takeOut (P.takeOut hdx hh) (h.compare n hy)
  · rw [h.samePower]
    exact h.oldBoundaries he

theorem homology (hp : P.Hard) : Q.Hard :=
  ⟨fun n _ hx hu => h.cancel hp n hx hu, fun n _ hx => h.onto hp n hx⟩

end Next

end TruthMines.Results.FilteredLefschetz
