module
public import WCCResearch.StrictEntry
public import WCCResearch.ShapeCuts

/-!
# Compact parametrization of the actual cut labels

Only values on the rim are constrained in the original specification.
There one recovers the continuous normalized dual of the defining
differential without any regularity of the supplied extension.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open Set Bundle Filter Topology
open scoped Topology Manifold ContDiff BoundedContinuousFunction
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.WeakCosmicCensorship

namespace Weighted

open TruthMines.Core.Geometry.Lorentzian.MGHD
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TopologicalSpace

namespace Rays

variable {a : Data}

abbrev Rim (B : Cut a) := ↥(frontier B.region)

theorem rim_compact (B : Cut a) : CompactSpace (Rim B) :=
  isCompact_iff_compactSpace.mp
    (B.compact.of_isClosed_subset isClosed_frontier frontier_subset_closure)

theorem rim_inhabited (B : Cut a) : Nonempty (Rim B) :=
  B.edge.to_subtype

def sample (B : Cut a) : ℕ → Rim B :=
  letI := rim_inhabited B
  denseSeq (Rim B)

theorem sample_dense (B : Cut a) : DenseRange (sample B) := by
  let := rim_inhabited B
  exact denseRange_denseSeq (Rim B)

theorem normal_continuous (B : Cut a) :
    Continuous (fun x : Rim B => B.normal x) := by
  open Domains in
    let f (x : Rim B) := fderiv ℝ B.defining (x : Space)
    let g (x : Rim B) := firstField a.datum (x : Space)
    have hg : Continuous g := (first_smooth a.datum).continuous.comp continuous_subtype_val
    have hf : Continuous f :=
      (B.smooth.continuous_fderiv (by simp)).comp continuous_subtype_val
    have he : (fun x : Rim B => B.normal x) = fun x : Rim B => unit a x (f x) := by
      ext1 x
      obtain ⟨hu,c,hc,H⟩ := B.outward x x.property
      exact (unit_unique a x _ _ hu hc H).symm
    rw [he]
    apply continuous_iff_continuousAt.mpr
    intro x
    have hi : (g x).IsInvertible := a.datum.metric.form_isInvertible x
    have hinv : ContinuousAt (fun y => (g y).inverse) x :=
      (hi.contDiffAt_map_inverse (n := ∞)).continuousAt.comp hg.continuousAt
    have hd : ContinuousAt (fun y : Rim B => dual a y (f y)) x :=
      hinv.clm_apply hf.continuousAt
    have hs : ContinuousAt (fun y : Rim B => size a y (f y)) x :=
      ((hg.continuousAt.clm_apply hd).clm_apply hd).sqrt
    have hx := (congrArg (fun U : Set Space => (x : Space) ∈ U) B.boundary).mp x.property
    have hp : 0 < size a x (f x) :=
      Real.sqrt_pos.mpr (a.datum.positive x _ (dual_ne a x (old_regular B hx)))
    exact (hs.inv₀ hp.ne').smul hd

abbrev outwardLabel (B : Cut a) (x : Rim B) : Label := (x,B.normal x)

abbrev inwardLabel (B : Cut a) (x : Rim B) : Label := (x,-B.normal x)

theorem outward_continuous (B : Cut a) : Continuous (outwardLabel B) :=
  continuous_subtype_val.prodMk (normal_continuous B)

theorem inward_continuous (B : Cut a) : Continuous (inwardLabel B) :=
  continuous_subtype_val.prodMk (normal_continuous B).neg

end Rays


end Weighted
end TruthMines.Results.WeakCosmicCensorship
