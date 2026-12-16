module

public import TruthMines.IdealOscillation.Boundary
public import TruthMines.IdealOscillation.Odd

/-!
# Each pair spends a space freeing both anchors

Otherwise each of the two spaces must free both scalar variables
and the entire opposite marker. They would intersect, but the
coordinatewise minimum is missing from the power.
-/

@[expose] public section

namespace TruthMines.IdealOscillation

open Slot StanleyPowers StanleyDeficit AnalyticSpread Finset

variable {W : Type} {k : ℕ}

private theorem to_opposite (i : Fin k) (t : Bool) (x y : W → ℕ)
    {f : Finset (Vars W)} (hf : ∀ w, w ∈ other t f) (ha : a ∈ f.toRight) (hb : b ∈ f.toRight)
    (j : Vars W) (h : sample i t x j < sample i (!t) y j) : j ∈ f := by
  rcases j with (j | j) | j
  · cases t
    · simp [sample,site,point] at h
    simpa [other] using hf j
  · cases t
    · simpa [other] using hf j
    simp [sample,site,point] at h
  cases j
  · cases t <;> simp [sample,site,point,edge,coord] at h
  · cases t <;> simp [sample,site,point,edge,coord] at h
  · exact mem_toRight.mp ha
  exact mem_toRight.mp hb

variable [Fintype W] [DecidableEq W] {J : Marker W} {P : Finset (Space (Vars W))}

private theorem reach_other {i : Fin k} {t : Bool} (c : Pick J P i t)
    (hd : ∀ p ∈ P, threshold J ≤ p.free.card) (hn : ¬both c.space.free)
    (y : W → ℕ) (j : Vars W)
    (h : sample i t (StanleyIdeal.flag c.mark) j < sample i (!t) y j) :
    j ∈ c.space.free := by
  obtain ⟨he,ha,hb⟩ := all_other (hd c.space c.mem) c.small hn
  exact to_opposite i t _ y (fun w => he.symm ▸ mem_univ w) ha hb j h

theorem pair_cost (hp : Decomposes (ordinary (ideal J) k) P)
    (hd : ∀ p ∈ P, threshold J ≤ p.free.card) (i : Fin k) (f : ∀ t, Pick J P i t) :
    ∃ t, both (f t).space.free := by
  by_contra! h
  have hh := crossing hp (f false).mem (f true).mem (f false).hit (f true).hit
    (reach_other (f false) hd (h false) (StanleyIdeal.flag (f true).mark))
    (reach_other (f true) hd (h true) (StanleyIdeal.flag (f false).mark))
  have hl := ((power_iff J _ _).mp hh).1.2.1
  simp [sample,site,point,right,edge,coord] at hl
  have := i.isLt
  omega

end TruthMines.IdealOscillation
