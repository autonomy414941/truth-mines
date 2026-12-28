module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.AxisFactorization
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.LocalRadialBoundary
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! # Smooth division of the genuine reflected angular fields

The two exact reflections imply periodicity and force the
derivative of an even field to vanish at every zero of the signed
sine. Smooth division uses the actual first-order integral factor
and the simple zero of sine, with the derivative ratio at the zero.
It is not a chosen singular quotient or a prescribed extension. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
local notation "Plane" => (ℝ × ℝ)

theorem two_reflections_periodic {f:ℝ→ℝ}
    (left:∀x,f (-x)=f x)(right:∀x,f (2*Real.pi-x)=f x):
    Function.Periodic f (2*Real.pi):=by
  intro x
  calc f (x+2*Real.pi)=f (2*Real.pi-(-x)):=by congr 1;ring
       _=f (-x):=right (-x)
       _=f x:=left x

theorem reflected_fold {f:ℝ→ℝ}
    (left:∀x,f (-x)=f x)(right:∀x,f (2*Real.pi-x)=f x)(x:ℝ):
    ∃z∈Icc (0:ℝ) Real.pi,f z=f x := by
  let n:ℤ:=⌊x/(2*Real.pi)⌋
  let t:=x-n*(2*Real.pi)
  have p:0<2*Real.pi:=by positivity
  have lo:0≤t:=by
    have H:=mul_le_mul_of_nonneg_right (Int.floor_le (x/(2*Real.pi))) p.le
    dsimp [t,n] at *
    rw [div_mul_cancel₀ _ p.ne'] at H
    linarith only [H]
  have hi:t<2*Real.pi:=by
    have H:=mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x/(2*Real.pi))) p
    dsimp [t,n] at *
    rw [div_mul_cancel₀ _ p.ne'] at H
    linarith only [H]
  have E:f t=f x:=(two_reflections_periodic left right).sub_int_mul_eq n
  by_cases h:t≤Real.pi
  · exact ⟨t,⟨lo,h⟩,E⟩
  · refine ⟨2*Real.pi-t,⟨by linarith only [hi],by linarith only [not_le.mp h]⟩,?_⟩
    rw [right,E]

theorem reflected_sine_derivative_vanish {f:Plane→ℝ}
    (hf:ContDiff ℝ ∞ f)
    (left:∀x y,f (-x,y)=f (x,y))(right:∀x y,f (2*Real.pi-x,y)=f (x,y))
    {p:Plane}(zero:Real.sin p.1=0):orbitD 0 f p=0 := by
  obtain ⟨n,hn⟩:=Real.sin_eq_zero_iff.mp zero
  have P:Function.Periodic (fun x=>f (x,p.2)) (2*Real.pi):=
    two_reflections_periodic (fun x=>left x p.2) (fun x=>right x p.2)
  have E:(fun x:ℝ=>f (x,p.2))=ᶠ[𝓝 p.1] fun x=>f (2*p.1-x,p.2):=by
    filter_upwards [] with x
    have H: f ((-x)+n*(2*Real.pi),p.2)=f (-x,p.2):=(P.int_mul n) (-x)
    rw [←left x p.2,←H]
    congr 2
    rw [←hn]
    ring
  exact reflected_normal_derivative_zero (hf.differentiable (by simp) p) E

def smoothSinQuotientX (f:Plane→ℝ)(p:Plane):ℝ :=
  if Real.sin p.1=0 then orbitD 0 f p/Real.cos p.1 else f p/Real.sin p.1

theorem smooth_sin_quotient_x {f:Plane→ℝ}(hf:ContDiff ℝ ∞ f)
    (vanish:∀p:Plane,Real.sin p.1=0→f p=0):
    ContDiff ℝ ∞ (smoothSinQuotientX f) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp:Real.sin p.1=0
  · let L:=fun z:Plane=>(p.1+z.2,z.1)
    let I:=fun z:Plane=>(z.2,z.1-p.1)
    let g:=fun z:Plane=>f (L z)
    let s:=fun z:Plane=>Real.sin (p.1+z.2)
    have Ls:ContDiff ℝ ∞ L:=(contDiff_const.add contDiff_snd).prodMk contDiff_fst
    have Is:ContDiff ℝ ∞ I:=contDiff_snd.prodMk (contDiff_fst.sub contDiff_const)
    have gs:ContDiff ℝ ∞ g:=hf.comp Ls
    have ss:ContDiff ℝ ∞ s:=Real.contDiff_sin.comp (contDiff_const.add contDiff_snd)
    obtain ⟨G,Gs,Ge,G0⟩:=smooth_transverse_division gs (fun x=>by simp [g,L,vanish (p.1,x) hp])
    obtain ⟨H,Hs,He,H0⟩:=smooth_transverse_division ss (fun x=>by simp [s,hp])
    have d1(y:ℝ):orbitD 1 g (y,0)=orbitD 0 f (p.1,y):=by
      have D:HasDerivAt (fun x:ℝ=>g (y,x)) (orbitD 1 g (y,0)) 0:=
        (gs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
          (HasDerivAt.prodMk (hasDerivAt_const (0:ℝ) y) (hasDerivAt_id (0:ℝ)))
      have e: (fun x:ℝ=>g (y,x))=(fun x=>f (p.1+x,y)):=rfl
      rw [e] at D
      have A:HasDerivAt (fun x:ℝ=>f (p.1+x,y)) (orbitD 0 f (p.1,y)) 0:=
        (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq 0
          (((hasDerivAt_id 0).const_add p.1).prodMk (hasDerivAt_const 0 y)) (by simp)
      exact D.unique A
    have d2(y:ℝ):orbitD 1 s (y,0)=Real.cos p.1:=by
      have D:HasDerivAt (fun x:ℝ=>s (y,x)) (orbitD 1 s (y,0)) 0:=
        (ss.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
          (HasDerivAt.prodMk (hasDerivAt_const (0:ℝ) y) (hasDerivAt_id (0:ℝ)))
      have A:HasDerivAt (fun x:ℝ=>s (y,x)) (Real.cos p.1) 0:=by
        simpa only [s,Prod.snd_add,id_eq,add_zero,mul_one] using (((hasDerivAt_id (0:ℝ)).const_add p.1).sin)
      exact D.unique A
    have Gp(z:Plane):f z=(z.1-p.1)*G (I z):=by
      have h:=Ge (I z)
      simpa [g,L,I] using h
    have Hp(z:Plane):Real.sin z.1=(z.1-p.1)*H (I z):=by
      have h:=He (I z)
      simpa [s,I] using h
    have cosnz:Real.cos p.1≠0:=by
      rcases Real.sin_eq_zero_iff_cos_eq.mp hp with h|h <;> simp [h]
    have HI0:H (I p)≠0:=by simpa [I,H0,d2] using cosnz
    have hreg:ContDiffAt ℝ ∞ (fun z=>G (I z)/H (I z)) p:=
      (Gs.comp Is).contDiffAt.div (Hs.comp Is).contDiffAt HI0
    have E:smoothSinQuotientX f=ᶠ[𝓝 p] fun z=>G (I z)/H (I z):=by
      filter_upwards [(Hs.comp Is).continuous.continuousAt.eventually_ne HI0] with z hz
      by_cases hzsin:Real.sin z.1=0
      · have x:z.1=p.1:=by
          have h:=Hp z
          rw [hzsin] at h
          exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right hz)
        rw [show z=(p.1,z.2) from Prod.ext x rfl]
        simp [smoothSinQuotientX,hp,I,G0,H0,d1,d2]
      · have x:z.1-p.1≠0:=by
          intro h
          have q:=Hp z
          rw [h,zero_mul] at q
          exact hzsin q
        rw [smoothSinQuotientX,ite_eq_right hzsin,Gp z,Hp z]
        exact mul_div_mul_left _ _ x
    exact hreg.congr_of_eventuallyEq E
  · have c:ContDiffAt ℝ ∞ (fun z:Plane=>f z/Real.sin z.1) p:=
      hf.contDiffAt.div (Real.contDiff_sin.comp contDiff_fst).contDiffAt hp
    have E:smoothSinQuotientX f=ᶠ[𝓝 p] fun z=>f z/Real.sin z.1:=by
      filter_upwards [(Real.continuous_sin.comp continuous_fst).continuousAt.eventually_ne hp] with z hz
      change Real.sin z.1≠0 at hz
      rw [smoothSinQuotientX,ite_eq_right hz]
    exact c.congr_of_eventuallyEq E

end TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
