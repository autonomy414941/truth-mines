module
public import WCCResearch.AffineTrials
public import TruthMines.Core.Geometry.Lorentzian.MGHD.CausalCompactness

/-!
# Transfer of actual affine tests under a marked open embedding

The smaller development need not be maximal. Its time intervals, even when
strictly smaller, suffice for transferring successes. We use the causal
reflection theorem for the open embedding to identify the genuine frontiers.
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

namespace Transfer

variable {a : Data} {D E : Development a} {ι : D.M → E.M}

theorem future (h : IsCauchyFixingEmbedding D E ι) (S : Set Space) :
    ι ⁻¹' E.orient.causalFuture (E.marking.map '' S) =
    D.orient.causalFuture (D.marking.map '' S) := by
  ext p
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,hz⟩
    refine ⟨_,⟨x,hx,rfl⟩,(h.causal_iff _ _).mpr ?_⟩
    rwa [h.fixes_marking]
  · rintro ⟨_,⟨x,hx,rfl⟩,hz⟩
    refine ⟨_,⟨x,hx,rfl⟩,?_⟩
    rw [← h.fixes_marking]
    exact (h.causal_iff _ _).mp hz

theorem above (h : IsCauchyFixingEmbedding D E ι) :
    ι ⁻¹' E.orient.chronologicalFuture (range E.marking.map) =
    D.orient.chronologicalFuture (range D.marking.map) := by
  ext p
  constructor
  · rintro ⟨_,⟨x,rfl⟩,hz⟩
    refine ⟨_,⟨x,rfl⟩,(h.chronological_iff _ _).mpr ?_⟩
    rwa [h.fixes_marking]
  · rintro ⟨_,⟨x,rfl⟩,hz⟩
    refine ⟨_,⟨x,rfl⟩,?_⟩
    rw [← h.fixes_marking]
    exact (h.chronological_iff _ _).mp hz

theorem lateral_eq (h : IsCauchyFixingEmbedding D E ι) (S : Set Space) :
    ι ⁻¹' lateral E S = lateral D S := by
  unfold lateral
  rw [preimage_inter, above h,
    h.openEmbedding.isOpenMap.preimage_frontier_eq_frontier_preimage
      h.openEmbedding.continuous, future h]

local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₄" => 𝓘(ℝ, Model)

def push (ι : D.M → E.M) (u : TangentBundle I₄ D.M) : TangentBundle I₄ E.M :=
  TotalSpace.mk' Model (ι u.1) (mfderiv I₄ I₄ ι u.1 u.2)

theorem derivative (h : IsCauchyFixingEmbedding D E ι) (x : D.M) :
    MDifferentiableAt I₄ I₄ ι x :=
  (h.isometry.1.contMDiffAt (by simp)).mdifferentiableAt (by simp)

theorem push_phase (h : IsCauchyFixingEmbedding D E ι) (x v : Space) :
    push ι (phase D x v) = phase E x v := by
  apply TotalSpace.ext (h.fixes_marking x)
  refine heq_of_eq ?_
  have hm : ι ∘ D.marking.map = E.marking.map := funext h.fixes_marking
  have ht : (mfderiv I₄ I₄ ι (D.marking.map x)
      (mfderiv I₃ I₄ D.marking.map x v) : Model) =
      mfderiv I₃ I₄ E.marking.map x v := by
    rw [← mfderiv_comp_apply x (derivative h _)
      (D.marking.embedded.contMDiff.contMDiffAt.mdifferentiableAt (by simp)),hm]
  change (mfderiv I₄ I₄ ι (D.marking.map x) (D.marking.normal x +
    mfderiv I₃ I₄ D.marking.map x v) : Model) = E.marking.normal x +
    mfderiv I₃ I₄ E.marking.map x v
  rw [map_add]
  exact congrArg₂ (· + · : Model → Model → Model) (h.fixes_normal x) ht

theorem push_lift (h : IsCauchyFixingEmbedding D E ι) {γ : ℝ → D.M}
    (hg : MDifferentiableAt 𝓘(ℝ,ℝ) I₄ γ 0) :
    tangentLift (E := Model) (ι ∘ γ) 0 = push ι (tangentLift (E := Model) γ 0) := by
  apply TotalSpace.ext
  · rfl
  exact heq_of_eq (mfderiv_comp_apply (0 : ℝ) (derivative h _) hg (1 : ℝ))

abbrev conn (D : Development a) := D.vacuum.choose
abbrev reg (D : Development a) := D.vacuum.choose_spec.2.choose_spec.choose

theorem phase_trajectory (h : IsCauchyFixingEmbedding D E ι) (x v : Space) :
    let J := geodesicTimeDomain (conn D) (reg D) (phase D x v)
    J ⊆ geodesicTimeDomain (conn E) (reg E) (phase E x v) ∧
    EqOn (maximalGeodesic (conn E) (reg E) (phase E x v))
      (ι ∘ maximalGeodesic (conn D) (reg D) (phase D x v)) J := by
  intro J
  let γ := maximalGeodesic (conn D) (reg D) (phase D x v)
  have op : IsOpen J := geodesicTimeDomain_open _ _ _
  have hz : 0 ∈ J := geodesicTimeDomain_zero _ _ _
  have geo : IsGeodesicOn (conn D) γ J :=
    (maximalGeodesic_spec (conn D) (reg D) (phase D x v)).1
  apply maximalGeodesic_maximal _ _ _ op (geodesicTimeDomain_interval _ _ _) hz
  · exact localIsometry_preserves_geodesic h.isometry (conn D) (conn E)
      D.vacuum.choose_spec.1 D.vacuum.choose_spec.2.choose
      E.vacuum.choose_spec.1 E.vacuum.choose_spec.2.choose op (fun _ _ => mem_univ _) geo
  · have hd := (geo.1.contMDiffAt (op.mem_nhds hz)).mdifferentiableAt (by simp)
    rw [push_lift h hd]
    exact (congrArg (push ι) (maximalGeodesic_initial (conn D) (reg D) (phase D x v))).trans
      (push_phase h x v)

theorem on_lateral (h : IsCauchyFixingEmbedding D E ι) {S : Set Space}
    {x v : Space} {t : ℝ} (ht : onFront D (lateral D S) x v t) :
    onFront E (lateral E S) x v t := by
  have hp := phase_trajectory h x v
  refine ⟨hp.1 ht.1,?_⟩
  rw [hp.2 ht.1]
  exact (show maximalGeodesic (conn D) (reg D) (phase D x v) t ∈ ι ⁻¹' lateral E S by
    rw [lateral_eq h]
    exact ht.2)

theorem reference (h : IsCauchyFixingEmbedding D E ι) {R : Cut a}
    (hr : completeReference D R) : completeReference E R :=
  fun x hx t ht => on_lateral h (hr x hx t ht)

theorem length (h : IsCauchyFixingEmbedding D E ι) {R B : Cut a} {A : ℝ}
    (hr : reachesLength D R B A) : reachesLength E R B A := by
  refine ⟨hr.1,?_⟩
  intro x hx
  obtain ⟨s,hs,hcross,hpost⟩ := hr.2 x hx
  exact ⟨s,hs,on_lateral h hcross,fun t ht => on_lateral h (hpost t ht)⟩

theorem trial_of_embedding (h : IsCauchyFixingEmbedding D E ι) {R : Cut a} {n : ℕ}
    (hr : trial D R n) : trial E R n := by
  obtain ⟨hR,B,hB⟩ := hr
  exact ⟨fun x hx t ht => on_lateral h (hR x hx t ht),B,length h hB⟩

theorem complete_of_embedding (h : IsCauchyFixingEmbedding D E ι)
    (hr : completeFutureNullInfinity D) : completeFutureNullInfinity E := by
  obtain ⟨R,ht⟩ := (complete_iff_trials D).mp hr
  exact (complete_iff_trials E).mpr ⟨R,fun n => trial_of_embedding h (ht n)⟩

end Transfer

end Weighted
end TruthMines.Results.WeakCosmicCensorship
