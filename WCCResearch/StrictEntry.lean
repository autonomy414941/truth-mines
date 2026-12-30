module
public import WCCResearch.TerminalTangent

/-!
# Strict entry into the future of an inner cut

A positive contact by a ray from outside a compact marked set
is followed immediately by chronological entry, even at a cut.
The proof uses native Avez–Seifert maximization and excludes a
corner by uniqueness backwards from a tangent.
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
local notation "I₄" => 𝓘(ℝ, Model)
variable {x v : Space} {S : Set Space} {s t : ℝ}

theorem source_of_closure (hk : IsCompact (closure S)) {q : D.M}
    (hq : q ∈ closure (zone D S)) :
    ∃ y ∈ closure S, D.orient.Causal (D.marking.map y) q := by
  by_contra! h
  let A := D.marking.map '' closure S
  let P := {z : D.M × D.M | D.orient.Causal z.1 z.2}
  have hA : IsCompact A := hk.image D.marking.embedded.contMDiff.continuous
  have hP : IsClosed P := globallyHyperbolic_isClosed_causal D.stronglyCausal D.compactDiamonds
  have hdis : A ×ˢ {q} ⊆ Pᶜ := by
    rintro ⟨p,r⟩ ⟨⟨y,hy,rfl⟩,hr⟩ hc
    change r = q at hr
    subst r
    exact h y hy hc
  obtain ⟨U,V,_,ho,hu,hv,hi⟩ := generalized_tube_lemma hA isCompact_singleton
    hP.isOpen_compl hdis
  obtain ⟨z,hz,p,⟨y,hy,rfl⟩,he⟩ :=
    mem_closure_iff_nhds.mp hq _ (ho.mem_nhds (hv rfl))
  exact hi (show (D.marking.map y,z) ∈ U ×ˢ V from
    ⟨hu (mem_image_of_mem _ (subset_closure hy)),hz⟩) he

theorem affine_piece (hu : unitLabel a x v)
    (hs : s ∈ valid D x v) (ht : t ∈ valid D x v) (hst : s < t) :
    ∃ c : SmoothCurvePiece I₄ (affine D x v s) (affine D x v t),
      c.IsFutureCausal D.orient ∧ c.IsAffineGeodesic (Transfer.conn D) ∧
      c.curve = affine D x v ∧ c.start = s ∧ c.finish = t := by
  have ho : IsOpen (valid D x v) := geodesicTimeDomain_open _ _ _
  have hconn : (valid D x v).OrdConnected := geodesicTimeDomain_interval _ _ _
  have sub := hconn.out hs ht
  have hgeo := (maximalGeodesic_spec (Transfer.conn D) (Transfer.reg D)
    (phase D x v)).1
  let c : SmoothCurvePiece I₄ (affine D x v s) (affine D x v t) :=
    ⟨s,t,hst,affine D x v,rfl,rfl,fun _ hr => hgeo.1.contMDiffAt
      (ho.mem_nhds (sub hr))⟩
  refine ⟨c,fun _ hr => geodesic_future_causal (Transfer.conn D) (Transfer.reg D)
    D.orient D.vacuum.choose_spec.1 (phase D x v) (phase_future D hu).1
    (phase_future D hu).2 (sub hr),?_,rfl,rfl,rfl⟩
  obtain ⟨r,hr,H⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hs)
  obtain ⟨z,hz,G⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ht)
  have hr' : s-r/2 ∈ valid D x v := by
    apply H
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hz' : t+z/2 ∈ valid D x v := by
    apply G
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hinc : Ioo (s-r/2) (t+z/2) ⊆ valid D x v :=
    Ioo_subset_Icc_self.trans (hconn.out hr' hz')
  exact ⟨s-r/2,t+z/2,sub_lt_self _ (half_pos hr),lt_add_of_pos_right _ (half_pos hz),hgeo.1.mono hinc,fun d hd b hb => hgeo.2 d hd b (hinc hb)⟩

theorem strict_entry (hk : IsCompact (closure S)) (hx : x ∉ closure S)
    (hu : unitLabel a x v) (hs : s ∈ valid D x v) (ht : t ∈ valid D x v)
    (hp : 0 < s) (hst : s < t) (hz : affine D x v s ∈ closure (zone D S)) :
    affine D x v t ∈ earlier D S := by
  obtain ⟨y,hy,hyq⟩ := source_of_closure D hk hz
  have htim : D.orient.Chronological (D.marking.map y) (affine D x v t) := by
    by_contra hn
    have met := D.vacuum.choose_spec.1
    have tor := D.vacuum.choose_spec.2.choose
    obtain ⟨P,hP,hmax⟩ := global_chain_maximum D.stronglyCausal (Transfer.reg D) met tor
      hyq (D.compactDiamonds _ _)
    rcases maximal_affine_chain_single (Transfer.reg D) met tor P hP hmax with
      ⟨he,_⟩ | ⟨c,hc,gc,_⟩
    · obtain ⟨w,hw,hwq⟩ := above_slice D hu hs hp
      exact D.achronal w hw _ (he ▸ mem_range_self y) hwq
    obtain ⟨d,hd,gd,df,_,dl⟩ := affine_piece D hu (valid_zero D x v) hs hp
    obtain ⟨e,he,_,ef,er,_⟩ := affine_piece D hu hs ht hst
    have hbound : ∀ Q : D.orient.CausalChainWithin univ (D.marking.map y) (affine D x v t),
        Q.length ≤ c.properTime D.metric + e.properTime D.metric := by
      intro Q
      refine le_trans ?_ (add_nonneg c.properTime_nonneg e.properTime_nonneg)
      apply le_of_not_gt
      intro hQ
      exact hn ((globallyHyperbolic_positive_distance_iff D.stronglyCausal D.compactDiamonds).mp
        ((ENNReal.ofReal_pos.mpr hQ).trans_le (length_le_timeSeparation Q)))
    obtain ⟨u,hu',hv⟩ := maximizing_junction_tangents (Transfer.reg D) met tor c e hc he hbound
    have h0 : affine D x v 0 ∈ range D.marking.map := by rw [affine_zero]; exact mem_range_self _
    have heq : D.marking.map y = affine D x v 0 := by
      apply same_foot D (mem_range_self y) h0 c d hc hd gc gd u hu'
      exact (congrArg₂ (fun (f : ℝ → D.M) (r : ℝ) =>
        (curveVelocity (I := I₄) f r : Model)) (df.trans ef.symm)
        (dl.trans er.symm)).trans hv
    rw [affine_zero] at heq
    exact hx (D.marking.embedded.isEmbedding.injective heq ▸ hy)
  have hm : D.marking.map y ∈ D.orient.chronologicalPast {affine D x v t} := ⟨_,rfl,htim⟩
  have ho := (D.orient.isOpen_chronologicalPast {affine D x v t}).preimage
    D.marking.embedded.contMDiff.continuous
  obtain ⟨z, ⟨w, hw, hz⟩, hzs⟩ := mem_closure_iff_nhds.mp hy _ (ho.mem_nhds hm)
  change w = affine D x v t at hw
  subst w
  exact ⟨_,mem_image_of_mem _ hzs,hz⟩

end Rays


end Weighted
end TruthMines.Results.WeakCosmicCensorship
