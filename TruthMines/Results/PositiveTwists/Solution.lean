module

public import TruthMines.Results.PositiveTwists.Statement
public import TruthMines.Results.PositiveTwists.Order

/-! # The simultaneous obstruction with an exact off-line zero pair -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory
open scoped ComplexConjugate

open Native

/-- A common orthogonal Euler system with all three families of functional
equations and the simple diagonal pole allows either off-line divisor. -/
theorem positiveTwists : Claim.positiveTwists := by
  unfold Claim.positiveTwists
  filter_upwards [Infinity.eventually_large] with b hb
  intro ℓ hℓ
  obtain ⟨Q⟩ := quadratic_exists hℓ
  filter_upwards [Infinity.interpolate hb.1 hb.2 Q (signs Q b)] with U hU
  intro a ha hu Z hZ move
  obtain ⟨V,Y,hv,h⟩ := hU a ha hu Z hZ move
  refine ⟨V, fun t w => result Q Y (t,w), hv, ?_⟩
  intro t w
  let i : Idx ℓ := (t,w)
  refine ⟨?_, result_diff h i, functional i h, Growth.order h i hb.1,
    fun _ hs => off_zeros h i hs, fun _ hs => off_simple h i hs⟩
  intro s hs
  obtain ⟨hc,he⟩ := initial i h hs
  exact ⟨hc.powers, hc.total, he⟩

end TruthMines.Results.PositiveTwists
