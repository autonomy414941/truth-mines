module

public import TruthMines.Results.KillingHorizonAccumulation.Statement
import TruthMines.Results.KillingHorizonAccumulation.Compact

/-! Quantitative obstruction to accumulating Killing prehorizons. -/
noncomputable section
open Set Bundle
open scoped Manifold
namespace TruthMines.Results.KillingHorizonAccumulation

/-- In dimension four with positive cosmological constant, failure of
local single-sheetedness limits the full affine interval in every unit
orthogonal spacelike direction. A compact stationary cut excludes it. -/
public theorem accumulation : Claim.accumulation := by
  intro E M _ _ _ _ _ _ _ _ G D hs ht T S Λ dim met pos ein hT hk nt sat p hp
  by_cases reg : Single E S p
  · exact Or.inl reg
  have badp : p ∈ bad E S := ⟨hp,reg⟩
  refine Or.inr ⟨?_,?_⟩
  · intro v tv vv
    have phase : Phase G.toPseudoRiemannianMetric T S (TotalSpace.mk' E p v) := ⟨badp,tv,vv⟩
    exact span_bound met ht hT hk nt dim ein sat pos phase
  · intro τ Φ split inv K cm sub
    exact no_compact split met ht hT hk nt dim ein sat inv pos badp cm sub

end TruthMines.Results.KillingHorizonAccumulation
