module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Weld

/-!
# Matching the moving inner and exterior charts

The three finite old marks and the point at infinity are in the
outer disk away from the overlap. The two simple new marks are in
the inner disk away from the overlap. The two signs on the annulus
are realized in the same period chart.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

namespace Cover

variable {u : ℝ} {a b d ρ : ℂ} {H G f : ℂ → ℂ} {X Y : ℂ → A}
  {I F : ℂ × ℂ → ℂ × ℂ}

structure Surgery (u : ℝ) (a b d ρ : ℂ) (H G f : ℂ → ℂ)
    (X Y : ℂ → A) (I F : ℂ × ℂ → ℂ × ℂ) : Prop where
  first : AnalyticAt ℂ X 0
  second : AnalyticAt ℂ Y 0
  first_init : X 0 = 0
  second_init : Y 0 = 0
  marks : ∀ e ∈ ({a,b,d} : Set ℂ), Mark (reciprocal ρ X) e (initial ρ e)
  outer : ∀ᶠ s in 𝓝 0, Exterior ρ X Y s
  inner : ∀ᶠ s in 𝓝 0, Interior u I s
  agrees : ∀ᶠ s in 𝓝 0, Weld u a b d ρ H G f X Y I s
  regular : ∀ᶠ s in 𝓝 0, ∀ z ∈ U, discrim u I s z ≠ 0 → Ordinary u I (z,s)
  simple : ∀ᶠ s in 𝓝[≠] 0, SimplePair u I s
  separated : ∀ᶠ s in 𝓝 0, ∀ z ∈ closedBall (0:ℂ) 1, discrim u I s z = 0 →
    z ∈ ball (0:ℂ) (1/4)
  parameter : Parameter I F
  central : ∀ z, (I (z,0)).2 = 0

theorem surgery (hu : u^2 = u+1) (hp : 1 < u) (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : d ≠ 0) (hH : RootAtZero a b d H) (hG : RootAtInfinity a b d G) (hf : Develop f) :
    ∀ᶠ ρ in 𝓝[≠] (0:ℂ), ∃ X Y I F, Surgery u a b d ρ H G f X Y I F := by
  have e := developed_chart (alpha_ne hp) (beta_ne hp) hH hG hf
  dsimp only at e
  obtain ⟨j,m,ε,n,_,h⟩ := moving_periods hu hp e
  have hs := (small_initial a).and ((small_initial b).and (small_initial d))
  have hi := interior (ε:=ε) hu hp e n
  filter_upwards [self_mem_nhdsWithin,h,hs.filter_mono nhdsWithin_le_nhds,
    on_splice (sound_germ hH hG hf),hi.filter_mono nhdsWithin_le_nhds,
    central_disk (ε:=ε) e n (slope_ne hu hp)] with ρ hρ hw h₃ ht hi' hc
  obtain ⟨X,Y,P,Q,F,he,hg,hF,hm⟩ := hw
  have h₁ := exterior hρ he.hX he.hY he.initX
  have h₂ := hi' he
  have hv := weld hu hp hg (ht he.hX he.hY he.initX he.initY) (hc he) h₁
  refine ⟨X,Y,_,F,he.hX,he.hY,he.initX,he.initY,?_,h₁,h₂,hv,?_,
    simple_pair hF (hc he) hm h₂,away_from_edge (hc he),hF,?_⟩
  · intro t he'
    simp only [mem_insert_iff,mem_singleton_iff] at he'
    rcases he' with rfl|rfl|rfl
    · exact marked hρ ha h₃.1 he.hX he.initX
    · exact marked hρ hb h₃.2.1 he.hX he.initX
    · exact marked hρ hd h₃.2.2 he.hX he.initX
  · filter_upwards [eventually_eventually_nhds.mpr h₂]
      with s h' z hz hn using ordinary hu h' hz hn
  · intro z
    simp [inner,unadjust,evaluation,evaluate,he.initQ,extend]

theorem covered (hu : u^2 = u+1) (hp : 1 < u) (h : Surgery u a b d ρ H G f X Y I F)
    {S : ℂ → Prop} (hs : ∀ᶠ s in 𝓝[≠] 0, S s) :
    ∀ᶠ w : ℂ × ℂ in 𝓝 0, Outside u w → GoodPeriod u w ∧
      ∃ z ∈ U, ∃ s ≠ (0:ℂ), S s ∧ SimplePair u I s ∧ Weld u a b d ρ H G f X Y I s ∧
        I (z,s) = sheet u w.1 w.2 := by
  have ht : Tendsto (fun w : ℂ × ℂ => sheet u w.1 w.2) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun w : ℂ × ℂ => sheet u w.1 w.2) := by unfold sheet folded;fun_prop
    simpa [sheet,folded] using! hc.continuousAt.tendsto (x:=0)
  have hf : Tendsto F (𝓝 0) (𝓝 0) := by
    simpa only [parameter_zero h.parameter] using h.parameter.inv.continuousAt.tendsto
  have he : ∀ᶠ s in 𝓝 0, s ≠ 0 → S s ∧ SimplePair u I s :=
    eventually_nhdsWithin_iff.mp (hs.and h.simple)
  have he' : ∀ᶠ w : ℂ × ℂ in 𝓝 0, (F (sheet u w.1 w.2)).2 ≠ 0 →
      S (F (sheet u w.1 w.2)).2 ∧ SimplePair u I (F (sheet u w.1 w.2)).2 :=
    (hf.comp ht).snd_nhds.eventually he
  filter_upwards [good_period hu hp,central_sheet h.parameter h.central,
    ht.eventually (covers h.parameter),he',(hf.comp ht).snd_nhds.eventually h.agrees]
    with w hw h₀ hv hk hh hout
  have hn := h₀.mpr hout
  exact ⟨hw,_,hv.1,_,hn,(hk hn).1,(hk hn).2,hh,hv.2⟩

end Cover

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
