module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Connect

/-!
# A simultaneous analytic smoothing at the fourth mirror

An incoming ordinary developed chart is arbitrary. On a single
sphere the matching holds on the entire annulus and the new pair
of branch points has the prescribed local lift for both lattices.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

open TruthMines.MixedRamification Matrix Entries
open scoped Matrix

namespace Seam

variable {u : ℝ} {I F : ℂ × ℂ → ℂ × ℂ}

theorem parameter_zero (h : Parameter I F) : F 0 = 0 := by
  simpa only [h.origin] using h.left.self_of_nhds

theorem covers (h : Parameter I F) :
    ∀ᶠ p in 𝓝 0, (F p).1 ∈ U ∧ I (F p) = p := by
  have hc : ContinuousAt (fun p => (F p).1) 0 := h.inv.continuousAt.fst
  exact (hc.eventually (isOpen_ball.mem_nhds
    (by change (F 0).1 ∈ U; rw [parameter_zero h]; exact mem_ball_self one_pos))).and h.right

def sheet (u : ℝ) (r v : ℂ) := folded (mirrorSlope u) (r,v^2)

def PeriodLift (u : ℝ) (I : ℂ × ℂ → ℂ × ℂ) (b x : ℂ) : Prop :=
  ∃ g s : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ AnalyticAt ℂ s 0 ∧ g 0 = x ∧
    (∀ j, AnalyticAt ℂ (fun v : ℂ => period u (g (v^2),v) j) 0) ∧
    ∀ᶠ v : ℂ in 𝓝 0, s (v^2) ∈ U ∧ I (s (v^2), b) = sheet u (g (v^2)) v ∧
      GoodPeriod u (g (v^2),v) ∧
      scalar ℂ axis4 *ᵥ period u (g (v^2),v) = period u (g ((-v)^2),-v)

theorem composed_lift (h : Parameter I F) :
    ∀ᶠ x : ℂ in 𝓝 0, ∀ b, LiftAt u (second F) b x → PeriodLift u I b x := by
  let a := mirrorSlope u
  have ht : Tendsto (arc a) (𝓝 0) (𝓝 0) := by simpa using (arc_deriv a 0).continuousAt.tendsto
  filter_upwards [ht.eventually h.inv.eventually_analyticAt,
    ht.eventually (eventually_eventually_nhds.mpr (covers h))] with x hF hI b hb
  obtain ⟨g,hg,hx,_,hk,hl⟩ := hb
  let j := fun t : ℂ => folded a (g t,t)
  have hj₀ : j 0 = arc a x := by simp [j,folded,hx,arc]
  have hj : AnalyticAt ℂ j 0 :=
    hg.prod (analyticAt_id.add (analyticAt_const.mul (hg.pow 2)))
  have hf : AnalyticAt ℂ F (j 0) := by rw [hj₀];exact hF
  refine ⟨g,fun z => (F (j z)).1,hg,analyticAt_fst.comp (hf.comp hj),hx,hk,?_⟩
  have hs : Tendsto (fun t : ℂ => j (t^2)) (𝓝 0) (𝓝 (arc a x)) := by
    have he : AnalyticAt ℂ (fun t : ℂ => j (t^2)) 0 :=
      AnalyticAt.comp (g:=j) (f:=fun t : ℂ => t^2) (by simpa) (by fun_prop)
    simpa [hj₀] using he.continuousAt.tendsto
  filter_upwards [hs.eventually hI,hl] with v hv h'
  have h₂ : (F (j (v^2))).2 = b := h'.1
  refine ⟨hv.1,?_,h'.2⟩
  change I ((F (j (v^2))).1,b) = j (v^2)
  rw [← h₂]
  exact hv.2

def BranchPair (u : ℝ) (I F : ℂ × ℂ → ℂ × ℂ) : Prop :=
  let f := second F ∘ arc (mirrorSlope u)
  ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ b : ℂ in 𝓝[≠] 0,
    TwoBranches f δ b ∧ ∀ x ∈ ball (0:ℂ) δ, f x = b → PeriodLift u I b x

theorem branch_pair (hu : u^2 = u+1) (hp : 1 < u) (h : Parameter I F) :
    BranchPair u I F := by
  have hb := folded_family hu hp (second_analytic h) h.vanishes h.derivative
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp (composed_lift (u:=u) h)
  filter_upwards [hb,Ioo_mem_nhdsGT hε] with δ hδ ht
  filter_upwards [hδ] with b hb'
  exact ⟨hb'.1,fun x hx he => hs (ball_subset_ball ht.2.le hx) b (hb'.2 _ hx he)⟩

theorem moving_periods (hu : u^2 = u+1) (hp : 1 < u)
    {R D : ℂ × ℂ → ℂ} (e : OldChart R D) :
    let a := c (u:ℂ)
    ∃ j m ε, Normalizer a R D j m ∧ 0 < ε ∧
      ∀ᶠ r : ℂ in 𝓝[≠] 0, ∃ X Y P Q F,
        let I := inner R m (evaluation P Q)
        Charts (localAxis R j) (localNormal a R D j m) r ε X Y P Q ∧
        Agrees a r R D X Y I ∧ Parameter I F ∧ BranchPair u I F := by
  have ha : c (u:ℂ) ≠ 0 := by
    have hh := (tilt_pos hu hp).1.ne'
    unfold c at *
    exact_mod_cast hh
  obtain ⟨j,m,ε,n,hε,h⟩ := sewn ha e
  refine ⟨j,m,ε,n,hε,?_⟩
  filter_upwards [h] with r hr
  obtain ⟨X,Y,P,Q,F,he,hg,hF⟩ := hr
  exact ⟨X,Y,P,Q,F,he,hg,hF,branch_pair hu hp hF⟩

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
