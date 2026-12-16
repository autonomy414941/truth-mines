module

public import TruthMines.IdealOscillation.Model

/-!
# Small spaces on a marker slice

With all other coordinates fixed, intersect the spaces of a
decomposition with a single marker block. If the slice is exactly
the marker ideal, one of the original spaces has few free variables
on this block and covers a squarefree marker.
-/

@[expose] public section

namespace TruthMines.IdealOscillation

open Finset StanleyDeficit AnalyticSpread

variable {W : Type}

def site (t : Bool) (x : W → ℕ) (s : Scalars) : Exp W :=
  if t then point 0 x s else point x 0 s

def active (t : Bool) (f : Finset (Vars W)) :=
  if t then f.toLeft.toRight else f.toLeft.toLeft

private def project (t : Bool) (p : Space (Vars W)) : Space W :=
  ⟨if t then right (left p.base) else left (left p.base),active t p.free⟩

private theorem project_iff {t : Bool} {s : Scalars} {p : Space (Vars W)}
    (hh : ∃ y, p.contains (site t y s)) (x : W → ℕ) :
    (project t p).contains x ↔ p.contains (site t x s) := by
  obtain ⟨y,hy⟩ := hh
  cases t
  · constructor
    · rintro h ((i | i) | i)
      · simpa [project,site,point,left,active] using h i
      · exact hy (.inl (.inr i))
      exact hy (.inr i)
    intro h i
    simpa [project,site,point,left,active] using h (.inl (.inl i))
  constructor
  · rintro h ((i | i) | i)
    · exact hy (.inl (.inl i))
    · simpa [project,site,point,left,right,active] using h i
    exact hy (.inr i)
  intro h i
  simpa [project,site,point,left,right,active] using h (.inl (.inr i))

variable [Fintype W] [DecidableEq W]

theorem small_slice (J : Marker W) {L : Set (Exp W)} {P}
    (hp : Decomposes L P) {t : Bool} {s : Scalars}
    (h : ∀ x, site t x s ∈ L ↔ x ∈ family J.D) :
    ∃ p ∈ P, (active t p.free).card ≤ J.depth ∧
      ∃ U, p.contains (site t (StanleyIdeal.flag U) s) := by
  classical
  let hit (p : Space (Vars W)) := ∃ x, p.contains (site t x s)
  let Q := (P.filter hit).image (project t)
  have mem (q) : q ∈ Q ↔ ∃ p ∈ P, hit p ∧ project t p = q := by
    simp only [Q, mem_image, mem_filter, and_assoc]
  have hq : Decomposes (family J.D) Q := by
    constructor
    · intro q hq x hx
      obtain ⟨p,hm,hh,rfl⟩ := (mem q).mp hq
      exact (h x).mp (hp.1 _ hm _ ((project_iff hh x).mp hx))
    intro x hx
    obtain ⟨p,⟨hm,he⟩,hu⟩ := hp.2 _ ((h x).mpr hx)
    have hh : hit p := ⟨x,he⟩
    refine ⟨_,⟨(mem _).mpr ⟨p,hm,hh,rfl⟩,(project_iff hh x).mpr he⟩,?_⟩
    rintro q ⟨hq,hq'⟩
    obtain ⟨z,hz,hz',rfl⟩ := (mem q).mp hq
    exact congrArg (project t) (hu z ⟨hz,(project_iff hz' x).mp hq'⟩)
  obtain ⟨q,hmem,hl,U,hU⟩ := J.short Q hq
  obtain ⟨p,hm,hh,rfl⟩ := (mem q).mp hmem
  exact ⟨p,hm,hl,U,(project_iff hh _).mp hU⟩

end TruthMines.IdealOscillation
