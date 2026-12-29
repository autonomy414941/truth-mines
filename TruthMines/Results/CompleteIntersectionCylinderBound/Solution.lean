module

public import TruthMines.Results.CompleteIntersectionCylinderBound.Statement
import TruthMines.Results.CompleteIntersectionCylinderBound.Comparison
import Mathlib.Tactic.Linarith

namespace TruthMines.Results.CompleteIntersectionCylinderBound

public theorem cylinderBound : Claim.cylinderBound := by
  intro c d l hc _ hb hr
  refine ⟨(comparison hc hb hr).1, ?_⟩
  have hz : (c:ℤ) * l.length + c + 1 < ((c+d).choose c : ℤ) := by
    exact_mod_cast hr
  unfold planeDimension
  linarith

public theorem equalityCases : Claim.equalityCases := by
  intro c d l hc _ hb hr
  constructor
  · intro h
    rcases (comparison hc hb hr).2 h with u | ⟨rfl,rfl,hl⟩
    · exact Or.inl u
    · exact Or.inr ⟨rfl,rfl,hl,(quartic_equality hb hl).mp h⟩
  · rintro (u | ⟨rfl,rfl,hl,hk⟩)
    · exact dimension_linear c d u
    · exact (quartic_equality hb hl).mpr hk

end TruthMines.Results.CompleteIntersectionCylinderBound
