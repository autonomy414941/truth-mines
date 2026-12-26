module

public import TruthMines.Results.AmpleObstruction.Inside
public import TruthMines.Results.AmpleObstruction.Line

/-!
# Restricting the inverse table to one line

Varying a single mask preserves the cube property and forces
the distinguishing coordinate to lie in the varying factor.
-/

@[expose] public section

namespace TruthMines.Results.AmpleObstruction

open Finset

open Function

variable {I X : Type} {A D : Family X}

theorem Table.on_line [DecidableEq I] {f : Row (I × X) → Row (I × X)}
    (h : Table (fan I A D) f) (hsub : D ⊆ A) (w : I → Alphabet D) (i : I) :
    Table A (fun s => rowAt (f (lineMask w i s)) i) := by
  constructor
  · intro s hs y hy
    let x := f (lineMask w i s)
    let z := rows (update (rowAt x) i y)
    have hz : z ∈ fan I A D := by
      apply h.cube _ (line_sh hsub w i hs)
      rintro ⟨j, k⟩ hjk
      by_cases hj : j = i
      · subst j
        have hk : s k = false := by simpa [lineMask, rows] using hjk
        simpa [z, x, rowAt, rows] using hy k hk
      · simp [z, rows, rowAt, x, hj]
    simpa [z] using hz.1 i
  · intro s t hs ht hn
    have hne : lineMask w i s ≠ lineMask w i t := by
      intro he
      apply hn
      simpa [lineMask] using congrArg (fun z => rowAt z i) he
    obtain ⟨⟨j, k⟩, hjk, hdiff⟩ := h.separate _ _ (line_sh hsub w i hs)
      (line_sh hsub w i ht) hne
    have hj : j = i := by
      by_contra he
      simp [lineMask, rows, he] at hjk
    subst j
    exact ⟨k, by simpa [lineMask, rows] using hjk, hdiff⟩

theorem fan_transfer [Fintype X] (hsub : D ⊆ A) (hne : D.Nonempty)
    {f : Row (Option (Alphabet D) × X) → Row (Option (Alphabet D) × X)}
    (h : Table (fan (Option (Alphabet D)) A D) f) : ∃ p, Relative A D p := by
  classical
  obtain ⟨d, hd⟩ := hne
  let : Nonempty (Alphabet D) := ⟨⟨fun _ => false, fun _ =>
    ⟨d, hd, fun _ he => (Bool.false_ne_true he).elim⟩⟩⟩
  have hc : Fintype.card (Alphabet D) < Fintype.card (Option (Alphabet D)) := by simp
  obtain ⟨i, w, hw⟩ := find_line hc hsub h
  exact ⟨_, (h.on_line hsub w i).relative hsub hw⟩

end TruthMines.Results.AmpleObstruction
