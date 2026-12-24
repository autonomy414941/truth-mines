module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Interior

/-!
# Simple ramification as a function of the disk variable

The local lift supplies a right inverse for the discriminant on
the quotient chart. This also rules out multiple zeros in the base
coordinate, independent of the parametrization of the mirror.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

variable {u : ℝ} {I F : ℂ × ℂ → ℂ × ℂ} {b z : ℂ}

def discrim (u : ℝ) (I : ℂ × ℂ → ℂ × ℂ) (b z : ℂ) := branchValue u (I (z,b))

theorem discrim_zero : discrim u I b z = 0 ↔ Meets (mirrorSlope u) (I (z,b)) :=
  sub_eq_zero

theorem discrim_analytic (hi : Interior u I b) (hz : z ∈ U) :
    AnalyticAt ℂ (discrim u I b) z := by
  have ht := (hi.1 z hz).comp (f:=fun t => (t,b)) (x:=z)
    (analyticAt_id.prod analyticAt_const)
  exact (analyticAt_snd.comp ht).sub (analyticAt_const.mul ((analyticAt_fst.comp ht).pow 2))

theorem lift_simple (hi : Interior u I b)
    (he : ∀ w : D, Meets (mirrorSlope u) (I (w.val,b)) → F (I (w.val,b)) = (w.val,b))
    (hz : z ∈ U) (hm : Meets (mirrorSlope u) (I (z,b)))
    (hl : PeriodLift u I b (I (z,b)).1) :
    deriv (discrim u I b) z ≠ 0 := by
  obtain ⟨g,s,_,hs,hg,_,h⟩ := hl
  have h₀ := h.self_of_nhds
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,hg] at h₀
  have hx : I (s 0,b) = I (z,b) := by
    rw [h₀.2.1]
    have ha : branchValue u (I (z,b)) = 0 := discrim_zero.mpr hm
    exact ((sheet_iff u (I (z,b)) 0).mpr (by simp [ha])).symm
  have hs₀ : s 0 = z := by
    have h₁ := he ⟨s 0,ball_subset_closedBall h₀.1⟩
      (show Meets (mirrorSlope u) (I (s 0,b)) by rw [hx];exact hm)
    change F (I (s 0,b)) = (s 0,b) at h₁
    rw [hx] at h₁
    exact congrArg Prod.fst (h₁.symm.trans (he ⟨z,ball_subset_closedBall hz⟩ hm))
  have ht : Tendsto Complex.sqrt (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuousAt_sqrt (z:=0) (Or.inl (by simp))).tendsto
  have hd : discrim u I b ∘ s =ᶠ[𝓝 0] id := by
    filter_upwards [ht.eventually h] with t ht'
    have he' := ht'.2.1
    rw [square_sqrt] at he'
    simp only [Function.comp_apply,discrim,he',branchValue,sheet,folded,square_sqrt,
      add_sub_cancel_right,id_eq]
  have ha : AnalyticAt ℂ (discrim u I b) (s 0) := hs₀.symm ▸ discrim_analytic hi hz
  have hd' := ha.differentiableAt.hasDerivAt.comp 0 hs.differentiableAt.hasDerivAt
  have hk := hd'.congr_of_eventuallyEq hd.symm
  have h₃ := hk.unique (hasDerivAt_id (0:ℂ))
  rw [hs₀] at h₃
  intro e
  simp [e] at h₃

def SimplePair (u : ℝ) (I : ℂ × ℂ → ℂ × ℂ) (b : ℂ) : Prop :=
  FullPair u I b ∧ ∀ z ∈ closedBall (0:ℂ) 1, discrim u I b z = 0 →
    z ∈ U ∧ deriv (discrim u I b) z ≠ 0

theorem simple_pair (h : Parameter I F) (hc : CentralDisk (mirrorSlope u) I)
    (hp : BranchPair u I F) (hi : ∀ᶠ b in 𝓝 0, Interior u I b) :
    ∀ᶠ b in 𝓝[≠] 0, SimplePair u I b := by
  filter_upwards [full_pair h hc hp,(all_hit_near hc h.left).filter_mono nhdsWithin_le_nhds,
    hi.filter_mono nhdsWithin_le_nhds] with b hb he hs
  refine ⟨hb,?_⟩
  obtain ⟨x,hx,y,hy,_,lx,ly,ha⟩ := hb
  intro z hz hm
  rw [discrim_zero] at hm
  rcases (ha z hz).mp hm with rfl|rfl
  · exact ⟨hx,lift_simple hs he hx hm lx⟩
  · exact ⟨hy,lift_simple hs he hy hm ly⟩

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
