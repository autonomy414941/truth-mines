module

public import Scratch15.DiskExponential

/-! A compatible family of meromorphic functions in normal form agrees on
all overlaps when all are defined on disks with the same central germ. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Set Metric
open scoped Classical

namespace Projection.Monodromy

variable {Q L M : ℂ → ℂ} {c z : ℂ} {D : Set ℂ}

theorem punctured_agreement (hl : MeromorphicOn L D) (hm : MeromorphicOn M D)
    (hd : IsPreconnected D) (hc : c ∈ D) (hz : z ∈ D)
    (he : L =ᶠ[𝓝[≠] c] M) : L =ᶠ[𝓝[≠] z] M := by
  have h : meromorphicOrderAt (L - M) c = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [he] with w hw
    exact sub_eq_zero.mpr hw
  have hz' := (hl.sub hm).meromorphicOrderAt_eq_top_of_isPreconnected hd hc hz h
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hz'] with w hw
  exact sub_eq_zero.mp hw

theorem agreement (hl : MeromorphicNFOn L D) (hm : MeromorphicNFOn M D)
    (hd : IsPreconnected D) (hc : c ∈ D) (hz : z ∈ D)
    (he : L =ᶠ[𝓝 c] M) : L =ᶠ[𝓝 z] M :=
  ((hl hz).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hm hz)).mp
    (punctured_agreement hl.meromorphicOn hm.meromorphicOn hd hc hz
      (he.filter_mono nhdsWithin_le_nhds))

theorem disk_overlap {r t : ℝ}
    (hl : MeromorphicNFOn L (ball c r)) (hm : MeromorphicNFOn M (ball c t))
    (hz : z ∈ ball c r) (hz' : z ∈ ball c t) (he : L =ᶠ[𝓝 c] M) : L z = M z := by
  have h : z ∈ ball c (min r t) := lt_min (mem_ball.mp hz) (mem_ball.mp hz')
  have hp := dist_nonneg.trans_lt (mem_ball.mp h)
  have hl' : MeromorphicNFOn L (ball c (min r t)) :=
    fun _ hx => hl (ball_subset_ball (min_le_left _ _) hx)
  have hm' : MeromorphicNFOn M (ball c (min r t)) :=
    fun _ hx => hm (ball_subset_ball (min_le_right _ _) hx)
  exact (agreement hl' hm' (convex_ball _ _).isPreconnected (mem_ball_self hp) h he).eq_of_nhds

theorem IntegralParts.integrate (hq : IntegralParts Q) (hl : AnalyticAt ℂ L c)
    (hl' : L c ≠ 0) (he : logDeriv L =ᶠ[𝓝 c] Q) :
    ∃ F, MeromorphicNFOn F univ ∧ L =ᶠ[𝓝 c] F := by
  choose f hf hg using fun r : {x : ℝ // 0 < x} => hq.disk hl hl' he r.property
  let R (w : ℂ) : {x : ℝ // 0 < x} :=
    ⟨dist w c + 1, add_pos_of_nonneg_of_pos dist_nonneg one_pos⟩
  have hR (w : ℂ) : w ∈ ball c (R w).val :=
    mem_ball.mpr (lt_add_one _)
  let F (w : ℂ) := f (R w) w
  have h (w : ℂ) : f (R w) =ᶠ[𝓝 w] F := by
    filter_upwards [isOpen_ball.mem_nhds (hR w)] with u hu
    change f (R w) u = f (R u) u
    exact disk_overlap (hf (R w)) (hf (R u)) hu (hR u) ((hg _).symm.trans (hg _))
  refine ⟨F, ?_, (hg _).trans (h c)⟩
  intro w _
  exact (meromorphicNFAt_congr (h w)).mp (hf (R w) (hR w))

theorem IntegralParts.integrateOn (hq : IntegralParts Q)
    (hl : AnalyticOnNhd ℂ L D) (hd : IsPreconnected D) (hc : c ∈ D)
    (hl' : L c ≠ 0) (he : logDeriv L =ᶠ[𝓝 c] Q) :
    ∃ F, Meromorphic F ∧ ∀ z ∈ D, L =ᶠ[𝓝 z] F := by
  obtain ⟨F,hF,hL⟩ := hq.integrate (hl c hc) hl' he
  exact ⟨F, meromorphicOn_univ.mp hF.meromorphicOn, fun _ hz =>
    agreement hl.meromorphicNFOn (fun _ _ => hF (mem_univ _)) hd hc hz hL⟩

end Projection.Monodromy
