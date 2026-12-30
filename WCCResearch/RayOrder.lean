module
public import WCCResearch.PhaseClock

public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.CausalCharacter
public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.Boundary

/-!
# Order along the marked null geodesics

Causality and the null initial condition are proved for the chosen connection.
A ray from the closure of a marked set always stays in the closure of its
causal future, even when the initial point is outside the set.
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

def unitLabel (a : Data) (x v : Space) : Prop := firstField a.datum x v v = 1

abbrev affine (x v : Space) (t : ℝ) : D.M :=
  maximalGeodesic (Transfer.conn D) (Transfer.reg D) (phase D x v) t

abbrev valid (x v : Space) : Set ℝ :=
  geodesicTimeDomain (Transfer.conn D) (Transfer.reg D) (phase D x v)

theorem valid_zero (x v : Space) : 0 ∈ valid D x v :=
  geodesicTimeDomain_zero _ _ _

theorem valid_between {x v : Space} {s t : ℝ} (ht : t ∈ valid D x v)
    (hs : s ∈ Icc 0 t) : s ∈ valid D x v :=
  (geodesicTimeDomain_interval _ _ _).out (valid_zero D x v) ht hs

theorem affine_zero (x v : Space) : affine D x v 0 = D.marking.map x :=
  congrArg (fun w : TangentBundle I₄ D.M => w.1)
    (maximalGeodesic_initial (Transfer.conn D) (Transfer.reg D) (phase D x v))

variable {x v : Space}

theorem phase_future (hu : unitLabel a x v) :
    D.metric.FutureCausalAt (D.orient.field (D.marking.map x)) (phase D x v).2 ∧
    (phase D x v).2 ≠ 0 := by
  let n := D.marking.normal x
  let w := mfderiv I₃ I₄ D.marking.map x v
  let G := D.metric.form (D.marking.map x)
  have hnn : G n n = -1 := D.marking.unit x
  have hnw : G n w = 0 := D.marking.orth x v
  have hwn : G w n = 0 := (D.metric.symmetric _ w n).trans hnw
  have hww : G w w = 1 := (D.first_form x v v).trans hu
  have hpair : G n (n+w) = -1 := by rw [map_add, hnn, hnw, add_zero]
  have hneg : G n n < 0 := hnn.trans_lt (by norm_num)
  have hn : D.metric.FutureCausalAt n (n+w) := by
    refine ⟨?_, hpair.trans_le (by norm_num)⟩
    change G (n+w) (n+w) ≤ 0
    simp only [map_add, add_apply, hnn, hnw, hwn, hww]
    norm_num
  have hT : D.metric.FutureCausalAt n (D.orient.field (D.marking.map x)) :=
    ⟨(D.orient.timelike _).le, (D.metric.symmetric _ _ _).trans_le (D.future_normal x).le⟩
  refine ⟨⟨hn.1, D.metric.future_pair_nonpos hneg hT hn⟩, ?_⟩
  change n+w ≠ 0
  intro he
  rw [he, map_zero] at hpair
  norm_num at hpair

theorem affine_order (hu : unitLabel a x v) {s t : ℝ}
    (hs : s ∈ valid D x v) (ht : t ∈ valid D x v) (hst : s ≤ t) :
    D.orient.Causal (affine D x v s) (affine D x v t) :=
  geodesic_causal_between (Transfer.conn D) (Transfer.reg D) D.orient
    D.vacuum.choose_spec.1 (phase D x v) (phase_future D hu).1
    (phase_future D hu).2 hs ht hst

theorem affine_from (hu : unitLabel a x v) {t : ℝ}
    (ht : t ∈ valid D x v) (h : 0 ≤ t) :
    D.orient.Causal (D.marking.map x) (affine D x v t) := by
  simpa only [affine_zero] using affine_order D hu (valid_zero D x v) ht h

/-- The rim need not belong to the initial set. -/
theorem causal_closure {S : Set Space} (hx : x ∈ closure S)
    {q : D.M} (hc : D.orient.Causal (D.marking.map x) q) :
    q ∈ closure (D.orient.causalFuture (D.marking.map '' S)) := by
  have sub : {p | D.orient.Chronological q p} ⊆
      D.orient.causalFuture (D.marking.map '' S) := by
    intro p hp
    have hm : D.marking.map x ∈ D.orient.chronologicalPast {p} :=
      ⟨p,rfl,hc.trans_chronological hp⟩
    have ho := (D.orient.isOpen_chronologicalPast {p}).preimage
      D.marking.embedded.contMDiff.continuous
    obtain ⟨z, ⟨w, hw, hz⟩, hzs⟩ := mem_closure_iff_nhds.mp hx _ (ho.mem_nhds hm)
    change w = p at hw
    subst w
    exact ⟨_,mem_image_of_mem _ hzs,hz.causal⟩
  exact closure_mono sub (D.orient.self_mem_closure_chronological q).1

theorem front_shadow {S : Set Space} (hx : x ∈ closure S)
    {q : D.M} (hc : D.orient.Causal (D.marking.map x) q)
    (hq : q ∈ D.orient.chronologicalFuture (range D.marking.map)) :
    q ∈ lateral D S ↔ q ∉ D.orient.chronologicalFuture (D.marking.map '' S) := by
  rw [D.orient.chronologicalFuture_eq_interior_causalFuture]
  exact ⟨fun h => h.2.2, fun h => ⟨hq,causal_closure D hx hc,h⟩⟩

end Rays


end Weighted
end TruthMines.Results.WeakCosmicCensorship
