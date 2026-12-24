module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Outer

/-!
# Interior chart and positivity above the whole disk

Both possible signs of a lift are controlled uniformly by shrinking
the scale before the deformation parameter.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

variable {R V : ℂ × ℂ → ℂ} {a : ℂ} {j m : ℂ → ℂ} {ε : ℝ} {u : ℝ}

theorem uniform_evaluation {S : ℂ × ℂ → Prop} (hs : ∀ᶠ w in 𝓝 0, S w) :
    ∀ᶠ r : ℂ in 𝓝 0, ∀ {P Q : ℂ → A},
      AnalyticAt ℂ P 0 → AnalyticAt ℂ Q 0 → P 0 = r • Z → Q 0 = 0 →
      ∀ᶠ b in 𝓝 0, ∀ z : D, S (evaluation P Q (z.val,b)) := by
  have ht : Tendsto (fun z : ℂ => (z,(0:ℂ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [on_disk (ht.eventually (eventually_eventually_nhds.mpr hs))]
    with r hr P Q hp hq p₀ q₀
  apply on_closed
  intro z
  have hc : ContinuousAt (fun w : ℂ × D => evaluation P Q (w.2.val,w.1)) (0,z) :=
    (eval_cont hp z).prodMk_nhds (eval_cont hq z)
  apply hc.eventually
  change ∀ᶠ w in 𝓝 ((P 0).val (clip z.val),(Q 0).val (clip z.val)), S w
  rw [p₀,q₀,clip_coe]
  exact hr z

def branchValue (u : ℝ) (z : ℂ × ℂ) : ℂ := z.2 - mirrorSlope u*z.1^2

def PositiveSheets (u : ℝ) (z : ℂ × ℂ) : Prop :=
  ∀ v : ℂ, v^2 = branchValue u z → GoodPeriod u (z.1,v)

theorem good_sheets (hu : u^2 = u+1) (hp : 1 < u) :
    ∀ᶠ z in 𝓝 0, PositiveSheets u z := by
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (good_period hu hp)
  have hc : Continuous (branchValue u) := by unfold branchValue;fun_prop
  have hb : Tendsto (branchValue u) (𝓝 0) (𝓝 0) := by
    simpa [branchValue] using! (hc.continuousAt (x:=0)).tendsto
  filter_upwards [ball_mem_nhds (0:ℂ × ℂ) hδ,
    hb.eventually (ball_mem_nhds _ (pow_pos hδ 2))] with z hz he v hv
  apply h
  rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff] at hz ⊢
  change branchValue u z ∈ ball 0 (δ^2) at he
  rw [mem_ball_zero_iff,← hv,norm_pow] at he
  exact ⟨hz.1,by nlinarith⟩

def Interior (u : ℝ) (I : ℂ × ℂ → ℂ × ℂ) (b : ℂ) : Prop :=
  (∀ z ∈ U, AnalyticAt ℂ I (z,b)) ∧
  ∀ z ∈ closedBall (0:ℂ) 1, PositiveSheets u (I (z,b))

theorem interior (hu : u^2 = u+1) (hp : 1 < u)
    (e : OldChart R V) (n : Normalizer a R V j m) :
    ∀ᶠ r : ℂ in 𝓝 0, ∀ {X Y P Q : ℂ → A},
      Charts (localAxis R j) (localNormal a R V j m) r ε X Y P Q →
      ∀ᶠ b in 𝓝 0, Interior u (inner R m (evaluation P Q)) b := by
  have ha := unadjust_analytic e n
  have ht : Tendsto (unadjust R m) (𝓝 0) (𝓝 0) := by
    simpa only [unadjust_zero e] using ha.continuousAt.tendsto
  filter_upwards [uniform_evaluation
    (ha.eventually_analyticAt.and (ht.eventually (good_sheets hu hp)))]
    with r hr X Y P Q h
  filter_upwards [h.hP.eventually_analyticAt,h.hQ.eventually_analyticAt,
    hr h.hP h.hQ h.initP h.initQ] with b hb hc hd
  refine ⟨fun z hz => ?_,fun z hz => (hd ⟨z,hz⟩).2⟩
  exact (hd ⟨z,ball_subset_closedBall hz⟩).1.comp (f:=evaluation P Q)
    (x:=(z,b)) ((evaluate_joint hb hz).prod (evaluate_joint hc hz))

theorem sheet_iff (u : ℝ) (z : ℂ × ℂ) (v : ℂ) :
    z = sheet u z.1 v ↔ v^2 = branchValue u z := by
  simp only [sheet,folded,branchValue,Prod.ext_iff,true_and,eq_sub_iff_add_eq]
  exact eq_comm

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
