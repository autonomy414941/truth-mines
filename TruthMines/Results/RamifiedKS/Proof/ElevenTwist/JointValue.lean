module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.ConstantDivision

/-!
# Joint analyticity of disk evaluation near its center

Solve f = g − z Sg where S removes the constant coefficient and
shifts down by one. Evaluation at z is then the constant of g.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

def shift : A →L[ℂ] A :=
  (ContinuousLinearMap.snd ℂ ℂ A).comp separate.toContinuousLinearMap

def constant : A →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ A).comp separate.toContinuousLinearMap

def retract (p : ℂ × A) : ℂ × A := (p.1,p.2-p.1 • shift p.2)

theorem retract_analytic (x : A) : AnalyticAt ℂ retract (0,x) := by
  have ht : AnalyticAt ℂ (fun w : ℂ × A => w.1) (0,x) := analyticAt_fst
  have hs : AnalyticAt ℂ (fun w : ℂ × A => w.2) (0,x) := analyticAt_snd
  exact ht.prod (hs.sub (ht.smul ((shift.analyticAt _).comp hs)))

theorem retract_deriv (x : A) (a : ℂ) (f : A) :
    fderiv ℂ retract (0,x) (a,f) = (a,f - a • shift x) := by
  have h₁ : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℂ ℂ A) (0,x) := hasFDerivAt_fst
  have h₂ : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℂ ℂ A) (0,x) := hasFDerivAt_snd
  have he := h₁.prodMk (h₂.sub (h₁.smul (shift.hasFDerivAt.comp _ h₂)))
  erw [he.fderiv]
  simp

theorem retract_bijective (x : A) :
    Function.Bijective (fderiv ℂ retract (0,x)) := by
  constructor
  · rintro ⟨a,f⟩ ⟨b,g⟩ h
    rw [retract_deriv,retract_deriv,Prod.mk.injEq] at h
    obtain ⟨rfl,h⟩ := h
    exact Prod.ext rfl (by exact sub_left_inj.mp h)
  · rintro ⟨a,f⟩
    exact ⟨(a,f+a • shift x),by rw [retract_deriv,add_sub_cancel_right]⟩

def atPoint (p : ℂ × A) : ℂ := extend p.2 p.1

theorem analytic_evaluation (x : A) : AnalyticAt ℂ atPoint (0,x) := by
  obtain ⟨j,hj,_,hr⟩ := inverse_germ (retract_analytic x) (retract_bijective x)
  have hr₀ : retract (0,x) = (0,x) := by simp [retract]
  rw [hr₀] at hj hr
  have hz : ∀ᶠ p : ℂ × A in 𝓝 (0,x), p.1 ∈ closedBall (0:ℂ) 1 :=
    (continuous_fst.continuousAt).eventually (closedBall_mem_nhds _ one_pos)
  have ha := (constant.analyticAt _).comp (analyticAt_snd.comp hj)
  apply ha.congr
  filter_upwards [hr,hz] with p hp hmem
  have hv := congrArg Prod.fst hp
  have hw := congrArg Prod.snd hp
  change (j p).1 = p.1 at hv
  change (j p).2 - (j p).1 • shift (j p).2 = p.2 at hw
  change constant (j p).2 = p.2.val (clip p.1)
  rw [← hw,hv]
  change (separate (j p).2).1 = (j p).2.val (clip p.1) -
    p.1 * (separate (j p).2).2.val (clip p.1)
  rw [separate_value (j p).2,clip_val hmem,add_sub_cancel_right]

def evaluate (f : ℂ → A) (p : ℂ × ℂ) : ℂ := extend (f p.2) p.1

theorem eval_analytic {f : ℂ → A} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (evaluate f) 0 := by
  have he : AnalyticAt ℂ (fun z : ℂ × ℂ => (z.1,f z.2)) 0 :=
    analyticAt_fst.prod (AnalyticAt.comp (g:=f) (f:=fun p : ℂ × ℂ => p.2) (x:=0) hf analyticAt_snd)
  exact (analytic_evaluation (f 0)).comp (f:=fun z : ℂ × ℂ => (z.1,f z.2)) (x:=0) he

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
