module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.CompactDisk

/-!
# Exact count on the full inserted disk
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

variable {u : ℝ} {I F : ℂ × ℂ → ℂ × ℂ}

def FullPair (u : ℝ) (I : ℂ × ℂ → ℂ × ℂ) (b : ℂ) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧
    PeriodLift u I b (I (x,b)).1 ∧ PeriodLift u I b (I (y,b)).1 ∧
    ∀ z ∈ closedBall (0:ℂ) 1, Meets (mirrorSlope u) (I (z,b)) ↔ z = x ∨ z = y

theorem hits_in_disk (h : Parameter I F) (a : ℂ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ r ∈ ball (0:ℂ) δ, ∀ b : ℂ, second F (arc a r) = b →
      ∃ x ∈ U, I (x,b) = arc a r := by
  have ht : Tendsto (arc a) (𝓝 0) (𝓝 0) := by simpa using (arc_deriv a 0).continuousAt.tendsto
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (ht.eventually (covers h))
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hd r hr b hb
  obtain ⟨hx,hx'⟩ := he (ball_subset_ball hd.2.le hr)
  refine ⟨_,hx,?_⟩
  rw [← hb,second]
  exact hx'

theorem full_pair (h : Parameter I F) (hc : CentralDisk (mirrorSlope u) I)
    (hp : BranchPair u I F) :
    ∀ᶠ b in 𝓝[≠] 0, FullPair u I b := by
  unfold BranchPair at hp
  let a := mirrorSlope u
  have ht₀ : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,ha,hb⟩ := (ht₀.and ((hits_in_disk h a).and hp)).exists
  have hv : ∀ᶠ p in 𝓝 (0:ℂ × ℂ), F (I p) = p ∧ (I p).1 ∈ ball (0:ℂ) δ := by
    have ht : ContinuousAt (fun p => (I p).1) 0 := h.map.continuousAt.fst
    exact h.left.and (ht.eventually (isOpen_ball.mem_nhds
      (by change (I 0).1 ∈ _; rw [h.origin];exact mem_ball_self hδ)))
  filter_upwards [hb,(all_hit_near hc hv).filter_mono nhdsWithin_le_nhds] with b hb' hs
  obtain ⟨⟨r,hr,s,hss,hne,_,_,he⟩,hl⟩ := hb'
  obtain ⟨er,es⟩ := And.intro ((he r hr).mpr (.inl rfl)) ((he s hss).mpr (.inr rfl))
  obtain ⟨x,hx,hxr⟩ := ha r hr b er
  obtain ⟨y,hy,hys⟩ := ha s hss b es
  have hm {z w : ℂ} (hz : I (z,b) = arc a w) : Meets a (I (z,b)) := by
    rw [hz]; rfl
  have hleft {z : ℂ} (hz : z ∈ U) (he : Meets a (I (z,b))) :=
    (hs ⟨z,ball_subset_closedBall hz⟩ he).1
  refine ⟨x,hx,y,hy,?_,?_,?_,?_⟩
  · intro e
    subst y
    exact hne (congrArg Prod.fst (hxr.symm.trans hys))
  · rw [hxr];exact hl r hr er
  · rw [hys];exact hl s hss es
  · intro z hz
    constructor
    · intro e
      obtain ⟨hz',hiz⟩ := hs ⟨z,hz⟩ e
      have hz₀ : I (z,b) = arc a (I (z,b)).1 := Prod.ext rfl e
      have h₀ : (second F ∘ arc a) (I (z,b)).1 = b := by
        rw [Function.comp_apply,← hz₀];exact congrArg Prod.snd hz'
      have hi {w : ℂ} (hw : w ∈ U) (hw' : I (w,b) = arc a (I (z,b)).1) : z = w := by
        have ht := hleft hw (hm hw')
        rw [← hz₀] at hw'
        rw [hw'] at ht
        exact congrArg Prod.fst (hz'.symm.trans ht)
      rcases (he _ hiz).mp h₀ with h₁|h₂
      · exact .inl (hi hx (by rw [h₁];exact hxr))
      · exact .inr (hi hy (by rw [h₂];exact hys))
    · rintro (rfl|rfl)
      · exact hm hxr
      · exact hm hys

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
