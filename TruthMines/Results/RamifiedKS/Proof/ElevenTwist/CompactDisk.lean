module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.PeriodMovement

/-!
# Control on the entire inner disk

No further mirror intersections can appear between the local
inverse chart and the boundary of the disk.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

theorem eval_cont {P : ℂ → A} (hp : AnalyticAt ℂ P 0) (z : D) :
    ContinuousAt (fun v : ℂ × D => evaluate P (v.2.val,v.1)) (0,z) := by
  have he : ContinuousAt (fun v : ℂ × D => (P v.1).val) (0,z) :=
    continuous_subtype_val.continuousAt.comp (hp.continuousAt.comp
      (f:=fun v : ℂ × D => v.1) (x:=(0,z)) continuous_fst.continuousAt)
  simp only [evaluate,extend,clip_coe]
  exact he.eval continuous_snd.continuousAt

theorem on_disk {P : ℂ → Prop} (hp : ∀ᶠ t in 𝓝 0, P t) :
    ∀ᶠ r : ℂ in 𝓝 0, ∀ z : D, P (r*z.val) := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hp
  filter_upwards [ball_mem_nhds (0:ℂ) hε] with r hr z
  apply he
  rw [mem_ball_zero_iff] at hr ⊢
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp z.property)).trans_lt hr

def Meets (a : ℂ) (w : ℂ × ℂ) : Prop := w.2 = a*w.1^2

structure CentralDisk (a : ℂ) (I : ℂ × ℂ → ℂ × ℂ) : Prop where
  cont : ∀ z : D, ContinuousAt (fun p : ℂ × D => I (p.2.val,p.1)) (0,z)
  unique : ∀ z : D, Meets a (I (z.val,0)) → z.val = 0

variable {a r : ℂ} {R V : ℂ × ℂ → ℂ} {j m : ℂ → ℂ} {ε : ℝ}
  {I F : ℂ × ℂ → ℂ × ℂ}

theorem central_disk (e : OldChart R V) (n : Normalizer a R V j m) {s : ℂ} (hs : s ≠ 0) :
    ∀ᶠ r : ℂ in 𝓝[≠] 0, ∀ {X Y P Q : ℂ → A},
      Charts (localAxis R j) (localNormal a R V j m) r ε X Y P Q →
      CentralDisk s (inner R m (evaluation P Q)) := by
  have ht : Tendsto (fun z : ℂ => (z,(0:ℂ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hu := on_disk (ht.eventually (unadjust_analytic e n).eventually_analyticAt)
  filter_upwards [self_mem_nhdsWithin,hu.filter_mono nhdsWithin_le_nhds,
    (on_disk n.left).filter_mono nhdsWithin_le_nhds] with r hr ha hb X Y P Q h
  have hv (z : D) : evaluation P Q (z.val,0) = (r*z.val,0) := by
    change ((P 0).val (clip z.val),(Q 0).val (clip z.val)) = _
    rw [h.initP,h.initQ,clip_coe]
    rfl
  constructor
  · intro z
    have he := (eval_cont h.hP z).prodMk_nhds (eval_cont h.hQ z)
    have hd : AnalyticAt ℂ (unadjust R m) (evaluation P Q (z.val,0)) := by rw [hv];exact ha z
    exact hd.continuousAt.comp (f:=fun p : ℂ × D => evaluation P Q (p.2.val,p.1))
      (x:=(0,z)) he
  · intro z hz
    simp only [Meets,inner,Function.comp_apply,hv,unadjust,zero_mul] at hz
    have h₀ := (mul_eq_zero.mp hz.symm).resolve_left hs
    have hx : central R (r*z.val) = 0 := sq_eq_zero_iff.mp h₀
    have hh := hb z
    rw [hx,n.j₀] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left hr

theorem all_hit_near {s : ℂ} (hc : CentralDisk s I)
    {P : ℂ × ℂ → Prop} (hp : ∀ᶠ z in 𝓝 0, P z) :
    ∀ᶠ b in 𝓝 0, ∀ z : D, Meets s (I (z.val,b)) → P (z.val,b) := by
  suffices h : ∀ᶠ b in 𝓝 0, ∀ z ∈ (Set.univ : Set D),
      Meets s (I (z.val,b)) → P (z.val,b) from h.mono fun _ hb z => hb z trivial
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro z _
  by_cases hz : z.val = 0
  · have ht : ContinuousAt (fun q : ℂ × D => (q.2.val,q.1)) (0,z) := by fun_prop
    have ha : ∀ᶠ w in 𝓝 (z.val,(0:ℂ)), P w := by rw [hz];exact hp
    exact (ht.eventually ha).mono fun _ h _ => h
  · let g := fun p : ℂ × D => I (p.2.val,p.1)
    have he : (g (0,z)).2 - s*(g (0,z)).1^2 ≠ 0 :=
      sub_ne_zero.mpr fun h => hz (hc.unique z h)
    have hg : ContinuousAt g (0,z) := hc.cont z
    have ht : ContinuousAt (fun p => (g p).2 - s*(g p).1^2) (0,z) := by fun_prop
    exact (ht.eventually_ne he).mono fun p h e => (h (sub_eq_zero.mpr e)).elim

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
