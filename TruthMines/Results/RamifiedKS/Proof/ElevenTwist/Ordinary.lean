module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.SimpleSheet

/-!
# The two sheets away from the new branch points

The square roots are actual holomorphic functions of both variables.
Their values remain in the positive domain. The evaluation covers
a period neighborhood even after restricting the two variables.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

open TruthMines.MixedRamification Matrix Entries
open scoped Matrix

variable {u : ℝ} {I F : ℂ × ℂ → ℂ × ℂ} {b z : ℂ}

def Ordinary (u : ℝ) (I : ℂ × ℂ → ℂ × ℂ) (w : ℂ × ℂ) : Prop :=
  ∃ s : ℂ × ℂ → ℂ, AnalyticAt ℂ s w ∧
    (∀ i, AnalyticAt ℂ (fun p => period u ((I p).1,s p) i) w) ∧
    ∀ᶠ p in 𝓝 w, s p ≠ 0 ∧ I p = sheet u (I p).1 (s p) ∧
      GoodPeriod u ((I p).1,s p) ∧ GoodPeriod u ((I p).1,-s p) ∧
      scalar ℂ axis4 *ᵥ period u ((I p).1,s p) = period u ((I p).1,-s p)

theorem ordinary (hu : u^2 = u+1) (hi : ∀ᶠ t in 𝓝 b, Interior u I t)
    (hz : z ∈ U) (hn : discrim u I b z ≠ 0) : Ordinary u I (z,b) := by
  have h := hi.self_of_nhds.1 z hz
  have ha : AnalyticAt ℂ (branchValue u ∘ I) (z,b) :=
    (analyticAt_snd.comp h).sub (analyticAt_const.mul ((analyticAt_fst.comp h).pow 2))
  change (branchValue u ∘ I) (z,b) ≠ 0 at hn
  obtain ⟨g,hg,he⟩ := sqrt_germ hn
  let s := g ∘ branchValue u ∘ I
  have hs : AnalyticAt ℂ s (z,b) := hg.comp ha
  refine ⟨s,hs,fun i => (analytic_coord u _ i).comp ((analyticAt_fst.comp h).prod hs),?_⟩
  have hU : ∀ᶠ p in 𝓝 (z,b), p.1 ∈ U :=
    continuous_fst.continuousAt.eventually (isOpen_ball.mem_nhds hz)
  filter_upwards [hU,continuous_snd.continuousAt.eventually hi,
    ha.continuousAt.eventually he,ha.continuousAt.eventually_ne hn] with p hp hv hk hn'
  have hh := hv.2 p.1 (ball_subset_closedBall hp)
  have hj : s p ^ 2 = branchValue u (I p) := hk
  have ht : s p ≠ 0 := fun h₀ => hn' (by change branchValue u (I p) = 0;rw [← hj,h₀];norm_num)
  exact ⟨ht,(sheet_iff _ _ _).mpr hj,hh _ hj,hh _ ((neg_sq _).trans hj),coord_flip hu _ _⟩

theorem fills (hu : u^2 = u+1) (hp : 1 < u) (h : Parameter I F)
    {P : ℂ × ℂ → Prop} (hs : ∀ᶠ p in 𝓝 0, P p) :
    ∀ᶠ w : ℂ × ℂ in 𝓝 0, GoodPeriod u w ∧
      ∃ p, P p ∧ I p = sheet u w.1 w.2 := by
  have ht : Tendsto (fun w : ℂ × ℂ => sheet u w.1 w.2) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun w : ℂ × ℂ => sheet u w.1 w.2) := by unfold sheet folded;fun_prop
    simpa [sheet,folded] using! hc.continuousAt.tendsto (x:=0)
  have hf : Tendsto F (𝓝 0) (𝓝 0) := by
    simpa only [parameter_zero h] using h.inv.continuousAt.tendsto
  filter_upwards [good_period hu hp,ht.eventually (hf.eventually hs),ht.eventually h.right]
    with w h₁ h₂ h₃ using ⟨h₁,_,h₂,h₃⟩

def Outside (u : ℝ) (w : ℂ × ℂ) : Prop :=
  w.2 ≠ c (u:ℂ) * w.1 ∧ w.2 ≠ -(c (u:ℂ) * w.1)

theorem central_sheet (h : Parameter I F) (h₀ : ∀ z, (I (z,0)).2 = 0) :
    ∀ᶠ w : ℂ × ℂ in 𝓝 0, (F (sheet u w.1 w.2)).2 ≠ 0 ↔ Outside u w := by
  have ht : Tendsto (fun w : ℂ × ℂ => sheet u w.1 w.2) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun w : ℂ × ℂ => sheet u w.1 w.2) := by unfold sheet folded;fun_prop
    simpa [sheet,folded] using! hc.continuousAt.tendsto (x:=0)
  have h₁ : ∀ᶠ w : ℂ × ℂ in 𝓝 0, second F (w.1,0) = 0 :=
    (continuous_fst.continuousAt (x:=(0:ℂ × ℂ))).eventually h.vanishes
  filter_upwards [h₁,ht.eventually h.right] with w hw hf
  unfold Outside
  rw [← not_or,← sq_eq_sq_iff_eq_or_eq_neg,mul_pow]
  apply not_congr
  have hb : ∀ r v : ℂ, (sheet u r v).2 = v^2 - c (u:ℂ)^2*r^2 := by
    intro r v
    simp [sheet,folded,mirrorSlope,sub_eq_add_neg]
  constructor
  · intro he
    let t := F (sheet u w.1 w.2)
    have ht' : t = (t.1,0) := Prod.ext rfl he
    have hj : (I t).2 = 0 := by rw [ht'];exact h₀ _
    change I t = sheet u w.1 w.2 at hf
    rw [hf,hb] at hj
    exact sub_eq_zero.mp hj
  · intro he
    have hs : sheet u w.1 w.2 = (w.1,0) := Prod.ext rfl (by rw [hb,he,sub_self])
    rw [hs]
    exact hw

theorem away_from_edge (h : CentralDisk (mirrorSlope u) I) :
    ∀ᶠ b in 𝓝 0, ∀ z ∈ closedBall (0:ℂ) 1, discrim u I b z = 0 →
      z ∈ ball (0:ℂ) (1/4) := by
  have he : ∀ᶠ w : ℂ × ℂ in 𝓝 0, w.1 ∈ ball (0:ℂ) (1/4) :=
    continuous_fst.continuousAt.eventually (ball_mem_nhds _ (by norm_num))
  filter_upwards [all_hit_near h he] with b hb z hz hz' using
    hb ⟨z,hz⟩ (discrim_zero.mp hz')

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
