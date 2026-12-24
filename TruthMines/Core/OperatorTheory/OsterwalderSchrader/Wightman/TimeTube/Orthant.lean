module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube.TemporalMomentum
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube.LinearHalfspaces

/-!
# Joint support in the time-momentum orthant

A compact test disjoint from the positive orthant has a uniform
strictly negative coordinate at every support point. Finite smooth
cutoff splitting and actual Schwartz compact cutoff density yield
vanishing on the whole complement, not only coordinatewise tests.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Complex
open scoped Topology ContDiff SchwartzMap BigOperators

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.CompactCutoff

def positiveTimeOrthant (k : ℕ) : Set (TemporalMomentum k) :=
  {p | ∀ i, 0≤p i}

/-- Genuine distributional vanishing on the entire complement of
the joint closed time-momentum orthant, using the common finite
linear-halfspace localization. -/
theorem orthant_vanishing {k : ℕ} (D : 𝓢'(TemporalMomentum k,ℂ))
    (hcompact : ∀ i (g : 𝓢(TemporalMomentum k,ℂ)), HasCompactSupport (g:TemporalMomentum k→ℂ) →
      ∀ δ>0, (∀ p∈tsupport (g:TemporalMomentum k→ℂ), p i≤-δ) → D g=0) :
    Distribution.IsVanishingOn D (positiveTimeOrthant k)ᶜ := by
  intro g hs
  refine continuous_zero_on_of_compact D D.continuous (positiveTimeOrthant k)ᶜ ?_ g hs
  intro f hf hfs
  refine compact_linear_halfspaces_vanishing (fun i : Fin k=>EuclideanSpace.proj i) D hcompact f hf ?_
  intro p hp
  have h : ¬∀ i : Fin k,0≤p i := hfs hp
  push Not at h
  exact h

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
