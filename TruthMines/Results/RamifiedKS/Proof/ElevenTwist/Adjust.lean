module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.OldChart

/-!
# Analytic modification in arbitrary unfolded coordinates

The new coordinates are related to the specified mirror quotient
by invertible reparametrization and multiplication by a unit.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

def localAxis (R : ℂ × ℂ → ℂ) (j : ℂ → ℂ) (p : ℂ × ℂ) := j (R p)

def localNormal (a : ℂ) (R D : ℂ × ℂ → ℂ) (j m : ℂ → ℂ) (p : ℂ × ℂ) :=
  D p * ((2*a*R p + D p) / m (localAxis R j p))

variable {a : ℂ} {R D : ℂ × ℂ → ℂ} {j m : ℂ → ℂ}

attribute [local fun_prop] analyticAt_fst analyticAt_snd

theorem normalized_transition (e : OldChart R D) (n : Normalizer a R D j m) :
    Normalized (localAxis R j) (localNormal a R D j m) := by
  have hc : R 0 = 0 := e.center
  have hj : AnalyticAt ℂ j (R 0) := hc.symm ▸ n.hj
  have hh : AnalyticAt ℂ (localAxis R j) 0 := hj.comp e.first
  have h₀ : localAxis R j 0 = 0 := by rw [localAxis,hc,n.j₀]
  have hm : AnalyticAt ℂ m (localAxis R j 0) := by rw [h₀]; exact n.hm
  let f := fun p => (2*a*R p + D p) / m (localAxis R j p)
  have hf : AnalyticAt ℂ f 0 :=
    ((analyticAt_const.mul e.first).add e.last).div (hm.comp hh) (by simp [h₀,n.unit])
  refine ⟨hh,e.last.mul hf,?_⟩
  have ht : Tendsto (fun z : ℂ => (z,(0:ℂ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually e.last.eventually_analyticAt,ht.eventually hf.eventually_analyticAt,
    n.left,n.factor,e.base,n.hm.continuousAt.eventually_ne n.unit] with t hd hg hl he hb hu
  change D (t,0) = 0 at hb
  change localAxis R j (t,0) = t at hl
  refine ⟨hl,by rw [localNormal,hb,zero_mul],?_⟩
  have hk := hd.differentiableAt.hasFDerivAt.mul hg.differentiableAt.hasFDerivAt
  erw [hk.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,
    hb,zero_mul,zero_add]
  change (2*a*central R t+D (t,0))/m (localAxis R j (t,0)) * vertical D t = t
  rw [hl,hb,add_zero,div_mul_eq_mul_div,← he,mul_div_cancel_right₀ _ hu]

def adjust (j m : ℂ → ℂ) (p : ℂ × ℂ) := (j p.1,p.2/m (j p.1))
def unadjust (R : ℂ × ℂ → ℂ) (m : ℂ → ℂ) (p : ℂ × ℂ) := (central R p.1,p.2*m p.1)

theorem adjust_zero (n : Normalizer a R D j m) : adjust j m 0 = 0 := by
  simp [adjust,n.j₀]

theorem unadjust_zero (e : OldChart R D) (m : ℂ → ℂ) : unadjust R m 0 = 0 := by
  simp [unadjust,e.center]

theorem adjust_analytic (n : Normalizer a R D j m) : AnalyticAt ℂ (adjust j m) 0 := by
  have hj : AnalyticAt ℂ (fun p : ℂ × ℂ => j p.1) 0 :=
    n.hj.comp (f:=fun p : ℂ × ℂ => p.1) (x:=0) analyticAt_fst
  have hm := n.hm
  have hm' : AnalyticAt ℂ m (j (0:ℂ)) := by rw [n.j₀]; exact hm
  exact hj.prod (analyticAt_snd.div (hm'.comp (f:=fun p : ℂ × ℂ => j p.1) (x:=0) hj)
    (by simpa only [Prod.fst_zero,n.j₀] using n.unit))

theorem unadjust_analytic (e : OldChart R D) (n : Normalizer a R D j m) :
    AnalyticAt ℂ (unadjust R m) 0 :=
  ((central_analytic e.first).comp (f:=fun p : ℂ × ℂ => p.1) (x:=0) analyticAt_fst).prod
    (analyticAt_snd.mul (n.hm.comp (f:=fun p : ℂ × ℂ => p.1) (x:=0) analyticAt_fst))

theorem adjust_inv (n : Normalizer a R D j m) :
    (∀ᶠ p in 𝓝 0, adjust j m (unadjust R m p) = p) ∧
    (∀ᶠ p in 𝓝 0, unadjust R m (adjust j m p) = p) := by
  have ht : Tendsto Prod.fst (𝓝 ((0:ℂ),(0:ℂ))) (𝓝 0) := continuous_fst.continuousAt.tendsto
  have hm := n.hm.continuousAt.eventually_ne n.unit
  have hj : Tendsto j (𝓝 0) (𝓝 0) := by simpa only [n.j₀] using n.hj.continuousAt.tendsto
  constructor
  · filter_upwards [ht.eventually n.left,ht.eventually hm] with p hp hn
    simp [adjust,unadjust,hp,mul_div_cancel_right₀ _ hn]
  · filter_upwards [ht.eventually n.right,ht.eventually (hj.eventually hm)] with p hp hn
    simp [unadjust,adjust,hp,div_mul_cancel₀ _ hn]

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
