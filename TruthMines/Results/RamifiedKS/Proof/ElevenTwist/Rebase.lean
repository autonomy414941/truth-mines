module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Mark

/-!
# Joint coordinates near the old orbifold points

Use the value of the original exterior coordinate as the first
parameter throughout the deformation. We will pull this change of
coordinates back by each of the two cyclic covers.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

variable {x a ρ : ℂ} {X Y : ℂ → A} {f J : ℂ × ℂ → ℂ}

structure Rebase (f J : ℂ × ℂ → ℂ) (x : ℂ) : Prop where
  analytic : AnalyticAt ℂ J 0
  origin : J 0 = x
  source : x ∈ U
  right : ∀ᶠ p : ℂ × ℂ in 𝓝 0, J p ∈ U ∧ f (J p,p.2) = p.1
  left : ∀ᶠ p : ℂ × ℂ in 𝓝 (x,(0:ℂ)), J (f p,p.2) = p.1

theorem rebase (hx : x ∈ U) (hf : AnalyticAt ℂ f (x,0)) (h : f (x,0) = 0)
    (hd : deriv (fun z => f (z,0)) x ≠ 0) :
    ∃ J, Rebase f J x := by
  let m := fun p : ℂ × ℂ => (f p,p.2)
  have hm : AnalyticAt ℂ m (x,0) := hf.prod analyticAt_snd
  have he : fderiv ℂ f (x,0) (1,0) ≠ 0 := by
    have hh := (hasDerivAt_id' x).prodMk (hasDerivAt_const x (0:ℂ))
    exact ((hf.differentiableAt.hasFDerivAt.comp_hasDerivAt x hh).deriv ▸ hd)
  have hi : ∀ z, fderiv ℂ m (x,0) z = 0 → z = 0 := by
    rintro ⟨r,v⟩ h
    unfold m at h
    rw [(hf.differentiableAt.hasFDerivAt.prodMk hasFDerivAt_snd).fderiv] at h
    change (fderiv ℂ f (x,0) (r,v),v) = 0 at h
    have hv : v = 0 := congrArg Prod.snd h
    subst v
    have hr : fderiv ℂ f (x,0) (r,0) = 0 := congrArg Prod.fst h
    have hx : ((r,0) : ℂ × ℂ) = r • ((1,0):ℂ × ℂ) := by simp
    rw [hx,map_smul,smul_eq_zero] at hr
    rw [hr.resolve_right he]
    rfl
  obtain ⟨g,hg,hl,hr⟩ := plane_inverse hm hi
  have hm₀ : m (x,0) = 0 := Prod.ext h rfl
  have hg₀ : g (m (x,0)) = (x,0) := hl.self_of_nhds
  rw [hm₀] at hg hr hg₀
  have ha : AnalyticAt ℂ (fun p => (g p).1) 0 := analyticAt_fst.comp hg
  have hj : (g 0).1 = x := congrArg Prod.fst hg₀
  refine ⟨_,ha,hj,hx,?_,hl.mono fun _ hp => congrArg Prod.fst hp⟩
  filter_upwards [hr,ha.continuousAt.eventually (isOpen_ball.mem_nhds
    (by rw [hj];exact hx : (g 0).1 ∈ U))] with p hp hU
  have h₂ : (g p).2 = p.2 := by exact (congrArg Prod.snd hp : (m (g p)).2 = p.2)
  refine ⟨hU,?_⟩
  rw [← h₂,Prod.mk.eta]
  exact congrArg Prod.fst hp

def finiteBase (ρ : ℂ) (X : ℂ → A) (a : ℂ) (p : ℂ × ℂ) :=
  (reciprocal ρ X p)⁻¹ - a

theorem finite_rebase (ha : a ≠ 0) (he : Exterior ρ X Y 0)
    (hm : Mark (reciprocal ρ X) a x) : ∃ J, Rebase (finiteBase ρ X a) J x := by
  obtain ⟨g,_,hg,hg'⟩ := hm
  obtain ⟨h₁,_,h₂,h₃,_⟩ := hg'.self_of_nhds
  rw [hg] at h₁ h₂ h₃
  have hx : x ∈ U := ball_subset_ball (by norm_num) h₁
  have ht := (he.2.1 x hx).1
  have hn : reciprocal ρ X (x,0) ≠ 0 := h₂.symm ▸ inv_ne_zero ha
  refine rebase hx ((ht.inv hn).sub analyticAt_const) (by simp [finiteBase,h₂]) ?_
  have hv : AnalyticAt ℂ (fun z => reciprocal ρ X (z,0)) x :=
    ht.comp (f:=fun z => (z,0)) (analyticAt_id.prod analyticAt_const)
  have hd := (hv.differentiableAt.hasDerivAt.inv hn).sub_const a
  change deriv (fun z => (fun t => reciprocal ρ X (t,0))⁻¹ z - a) x ≠ 0
  rw [hd.deriv]
  exact div_ne_zero (neg_ne_zero.mpr h₃) (pow_ne_zero _ hn)

theorem infinity_rebase (hr : ρ ≠ 0) (he : Exterior ρ X Y 0) :
    ∃ J, Rebase (reciprocal ρ X) J 0 := by
  have hz : (0:ℂ) ∈ U := mem_ball_self one_pos
  apply rebase hz (he.2.1 0 hz).1 ((he.1 0 (ball_subset_closedBall hz)).2.mpr rfl)
  rw [he.2.2.deriv]
  exact div_ne_zero (by norm_num) hr

def chartOffset (J : ℂ × ℂ → ℂ) (Y : ℂ → A) (p : ℂ × ℂ) :=
  disturbance Y (J p,p.2)

theorem chartOffset_analytic (hj : Rebase f J x) (hy : AnalyticAt ℂ Y 0) :
    AnalyticAt ℂ (chartOffset J Y) 0 :=
  (disturbance_analytic hy hj.source).comp_of_eq
    (hj.analytic.prod analyticAt_snd) (Prod.ext hj.origin rfl)

theorem chartOffset_center (hy : Y 0 = 0) (J : ℂ × ℂ → ℂ) (z : ℂ) :
    chartOffset J Y (z,0) = 0 := by simp [chartOffset,disturbance,evaluate,hy,extend]

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
