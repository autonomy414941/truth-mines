module

public import TruthMines.Results.PlaneDiscriminants.Statement
import TruthMines.Results.PlaneDiscriminants.Ratios
import TruthMines.Results.PlaneDiscriminants.Counting
import TruthMines.Results.PlaneDiscriminants.Separation

/-! Discriminant parameters over finite fields of odd order. -/

public section

namespace TruthMines.Results.PlaneDiscriminants

open Finset

theorem ratio : Claim.ratio := by
  intro K _ n hn x y x' y' h h' he
  exact h.unique hn h' he

theorem size : Claim.size := by
  intro K _ _ _ n hn
  exact half hn

theorem cover : Claim.cover := by
  intro K _ _ n hn ho a
  exact two_values hn ho a

theorem determinants : Claim.determinants := by
  intro K _ _ n hn ho b c
  constructor
  · intro hi
    by_contra h
    obtain ⟨x, y, hb, hc⟩ := distinguish hn ho h
    exact hi x y hb hc
  · rintro rfl _ _ h
    exact h

end TruthMines.Results.PlaneDiscriminants
