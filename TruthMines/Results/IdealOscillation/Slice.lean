module

public import TruthMines.Results.IdealOscillation.Model

/-!
# Small spaces on a marker slice

With all other coordinates fixed, intersect the spaces of a
decomposition with a single marker block. If the slice is exactly
the marker ideal, one of the original spaces has few free variables
on this block and covers a squarefree marker.
-/

@[expose] public section

namespace TruthMines.Results.IdealOscillation

open Finset Core.Combinatorics

variable {W : Type}

def site (t : Bool) (x : W → ℕ) (s : Scalars) : Exp W :=
  if t then point 0 x s else point x 0 s

def active (t : Bool) (f : Finset (Vars W)) :=
  if t then f.toLeft.toRight else f.toLeft.toLeft

private def project (t : Bool) (p : Space (Vars W)) : Space W :=
  ⟨if t then right (left p.base) else left (left p.base), active t p.free⟩

private theorem project_iff {t : Bool} {s : Scalars} {p : Space (Vars W)}
    (hh : ∃ y, p.contains (site t y s)) (x : W → ℕ) :
    (project t p).contains x ↔ p.contains (site t x s) := by
  obtain ⟨y, hy⟩ := hh
  cases t
  · constructor
    · rintro h ((i | i) | i)
      · simpa [project, site, point, left, active] using h i
      · exact hy (.inl (.inr i))
      exact hy (.inr i)
    intro h i
    simpa [project, site, point, left, active] using h (.inl (.inl i))
  constructor
  · rintro h ((i | i) | i)
    · exact hy (.inl (.inl i))
    · simpa [project, site, point, left, right, active] using h i
    exact hy (.inr i)
  intro h i
  simpa [project, site, point, left, right, active] using h (.inl (.inr i))

variable [Fintype W] [DecidableEq W]

theorem small_slice (J : Marker W) {L : Set (Exp W)} {P}
    (hp : Decomposes L P) {t : Bool} {s : Scalars}
    (h : ∀ x, site t x s ∈ L ↔ x ∈ family J.D) :
    ∃ p ∈ P, (active t p.free).card ≤ J.depth ∧
      ∃ U, p.contains (site t (flag U) s) := by
  obtain ⟨Q, hq, hf⟩ := hp.comap (fun x => site t x s) (project t) h
    (fun _ _ hh => project_iff hh)
  obtain ⟨q, hmem, hl, U, hU⟩ := J.short Q hq
  obtain ⟨p, hm, hh, rfl⟩ := hf q hmem
  exact ⟨p, hm, hl, U, (project_iff hh _).mp hU⟩

end TruthMines.Results.IdealOscillation
