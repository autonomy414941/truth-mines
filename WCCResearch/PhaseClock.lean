module
public import WCCResearch.RayExhaustion

/-!
# Continuous exhaustion of the actual affine domains over the marking

The two independent inputs to a phase are the marked initial position and
the spatial part of the velocity. The construction works on their full product.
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

variable {a : Data} (D : Development a)

local notation "I₃" => 𝓘(ℝ,Space)
local notation "I₄" => 𝓘(ℝ,Model)

abbrev Label := Space × Space

/-- Joint continuity of the normal plus the pushed spatial velocity. -/
theorem phase_continuous :
    Continuous (fun z : Label => phase D z.1 z.2) := by
  let e := D.marking.map
  let s (z : Label) := D.marking.normal z.1
  let v (z : Label) := mfderiv I₃ I₄ e z.1 z.2
  let A (z : Label) : TangentBundle I₄ D.M := TotalSpace.mk' Model (e z.1) (s z)
  let B (z : Label) : TangentBundle I₄ D.M := TotalSpace.mk' Model (e z.1) (v z)
  let lift (z : Label) : TangentBundle I₃ Space := TotalSpace.mk' Space z.1 z.2
  have hl : Continuous lift := (tangentBundleModelSpaceHomeomorph I₃).symm.continuous.comp
    (continuous_fst.prodMk continuous_snd)
  have ha : Continuous A := D.marking.smoothNormal.continuous.comp continuous_fst
  have hb : Continuous B :=
    (D.marking.embedded.contMDiff.continuous_tangentMap (by simp)).comp hl
  apply continuous_iff_continuousAt.mpr
  intro z
  have ha' := ha.continuousAt (x := z)
  have hb' := hb.continuousAt (x := z)
  rw [FiberBundle.continuousAt_totalSpace] at ha' hb' ⊢
  refine ⟨ha'.1, ?_⟩
  let tr := trivializationAt Model (TangentSpace I₄ : D.M → Type) (e z.1)
  have hn : ∀ᶠ w : Label in 𝓝 z, e w.1 ∈ tr.baseSet :=
    ha'.1.preimage_mem_nhds
      (tr.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt ..))
  apply (ha'.2.add hb'.2).congr
  filter_upwards [hn] with w hw
  exact ((tr.linear ℝ hw).1 (s w) (v w)).symm

def phaseDomain : Set (ℝ × Label) :=
  {p | p.1 ∈ geodesicTimeDomain (Transfer.conn D) (Transfer.reg D)
      (phase D p.2.1 p.2.2)}

attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

theorem phaseDomain_open : IsOpen (phaseDomain D) :=
  (maximalGeodesicFlow (Transfer.conn D) (Transfer.reg D)).open_domain.preimage
    (continuous_fst.prodMk ((phase_continuous D).comp continuous_snd))

theorem phase_exhaustion : Nonempty (Exhaustion (phaseDomain D)) :=
  has_exhaustion (phaseDomain_open D)
    (fun z => geodesicTimeDomain_zero (Transfer.conn D) (Transfer.reg D) (phase D z.1 z.2))
    (fun z => geodesicTimeDomain_interval (Transfer.conn D) (Transfer.reg D) (phase D z.1 z.2))

def phaseClock : Exhaustion (phaseDomain D) :=
  Classical.choice (phase_exhaustion D)

variable {D}

theorem time_valid (c : Exhaustion (phaseDomain D)) (n : ℕ) (z : Label)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (c.time n z)) :
    t ∈ geodesicTimeDomain (Transfer.conn D) (Transfer.reg D) (phase D z.1 z.2) :=
  (geodesicTimeDomain_interval _ _ _).out (geodesicTimeDomain_zero _ _ _)
    (c.valid n z) ht

end Rays


end Weighted
end TruthMines.Results.WeakCosmicCensorship
