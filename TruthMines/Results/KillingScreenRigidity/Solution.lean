module

public import TruthMines.Results.KillingScreenRigidity.Statement
public import TruthMines.Results.KillingScreenRigidity.PolarConclusion

open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.KillingScreenRigidity

/-- A circle inequality on a single geodesic screen disk detects a local
Killing prehorizon in a smooth vacuum chart. -/
public theorem screen_disk_rigidity : Claim.screen_disk_rigidity := by
  intro g T U d hg ht hn hz hs hc
  have h : Centered g T U d := ⟨⟨hg,ht⟩,hn,hz,hs⟩
  have hT : ContinuousAt T (d 0) := (contDiffAt_pi.mpr (h.field h.mem)).continuousAt
  have hd := hs.1.self_of_nhds.continuousAt
  have he : ∀ᶠ a in 𝓝 (0:Plane), T (d a) ≠ 0 :=
    (hT.comp hd).eventually_ne hn
  refine he.and (polar_near ?_ ?_)
  · refine ⟨hz, ?_⟩
    have hp := (h.center 0).normal (h.initial 0).1
    simpa [arg] using hp
  filter_upwards [h.polar_result hc, h.near.filter_mono nhdsWithin_le_nhds] with r hr hn θ hθ
  exact ⟨(hr θ hθ).2, (hn θ).normal (hr θ hθ).1⟩

end TruthMines.Results.KillingScreenRigidity
