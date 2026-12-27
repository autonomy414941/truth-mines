module

public import TruthMines.Results.SymplecticTorus.Statement
import TruthMines.Results.SymplecticTorus.Example
import TruthMines.Results.SymplecticTorus.NoSector

namespace TruthMines.Results.SymplecticTorus

public theorem lowDegrees : Claim.lowDegrees := by
  refine ⟨?_, SumZero.attained⟩
  intro V G _ _ _ _ _ Λ _ _ A hn
  have ht := Action.detected hn
  refine ⟨?_, fun hs => (Action.no_sector hs).2, ?_⟩
  · by_cases hh : ∃ g x, A.sector g x
    · obtain ⟨g,x,hx⟩ := hh
      exact (Action.exact_dimensions ht hx).1
    · push Not at hh
      exact (Action.no_sector hh).1
  intro g x hx
  have hg : A.Mirror g := ⟨x, hx⟩
  obtain ⟨hi,hc,ha⟩ := Action.rigidity ht hg
  obtain ⟨_,h₂,hr⟩ := Action.exact_dimensions ht hx
  obtain ⟨hf,h₃,hu,hs⟩ := Action.third_dim ht hx
  exact ⟨⟨hi, fun y hy => hc _ _ hy hx, fun h y hy => ha h ⟨y,hy⟩⟩, Action.transport ht hg,
    h₂,hf,h₃,hu,hs,hr⟩

end TruthMines.Results.SymplecticTorus
