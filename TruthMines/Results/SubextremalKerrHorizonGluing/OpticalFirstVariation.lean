module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ConformalOpticalSeed

/-!
# The vanishing first variation of the backward optical radius

When the reference conformal metric is stationary, the shear potential
in the backward Raychaudhuri equation is quadratic. The first optical
variation therefore solves a homogeneous terminal-value problem with
zero terminal data and vanishes identically. This is the crucial link
between the exact nonlinear optical constraints and the linearized
incident fields in the endpoint correction.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics

open TruthMines.BlackHoleUniqueness
open Pulse

variable {z : Vec4} {Ω l m n : Family}

private lemma shearCoefficient_first_zero
    (hl : ContDiffAt ℝ 2 (Function.uncurry l) (0,z))
    (hm : ContDiffAt ℝ 2 (Function.uncurry m) (0,z))
    (hn : ContDiffAt ℝ 2 (Function.uncurry n) (0,z))
    (hd : 0<l 0 z*n 0 z-(m 0 z)^2)
    (hld : pderiv4 1 (l 0) z=0)
    (hmd : pderiv4 1 (m 0) z=0)
    (hnd : pderiv4 1 (n 0) z=0) :
    HasDerivAt (fun x=>shearCoefficient (l x) (m x) (n x) z) 0 0 := by
  have hL := variation_spec (hl.differentiableAt (by decide))
  have hM := variation_spec (hm.differentiableAt (by decide))
  have hN := variation_spec (hn.differentiableAt (by decide))
  have hL' := variation_spec ((pd_smooth (n:=1) 1 hl).differentiableAt (by decide))
  have hM' := variation_spec ((pd_smooth (n:=1) 1 hm).differentiableAt (by decide))
  have hN' := variation_spec ((pd_smooth (n:=1) 1 hn).differentiableAt (by decide))
  have hD := (hL.mul hN).sub (hM.pow 2)
  have h22 := ((hN.mul hL').sub (hM.mul hM')).div hD hd.ne'
  have h23 := ((hN.mul hM').sub (hM.mul hN')).div hD hd.ne'
  have h32 := ((hM.neg.mul hL').add (hL.mul hM')).div hD hd.ne'
  have h33 := ((hM.neg.mul hM').add (hL.mul hN')).div hD hd.ne'
  have ht := (((h22.pow 2).add ((h23.const_mul 2).mul h32)).add (h33.pow 2)).const_mul (1/8)
  simpa [shearCoefficient,sphereMetricVShearSq4,pd,hld,hmd,hnd] using ht

private lemma shearCoefficient_stationary
    (hld : pderiv4 1 (l 0) z=0)
    (hmd : pderiv4 1 (m 0) z=0)
    (hnd : pderiv4 1 (n 0) z=0) :
    shearCoefficient (l 0) (m 0) (n 0) z=0 := by
  simp [shearCoefficient,sphereMetricVShearSq4,hld,hmd,hnd]

private lemma speedCoefficient_deriv (hΩ : ContDiffAt ℝ 2 (Function.uncurry Ω) (0,z))
    (hp : 0<Ω 0 z) :
    HasDerivAt (fun x=>speedCoefficient (Ω x) z)
      (((2*variation (pd 1 Ω) z)*Ω 0 z-2*pderiv4 1 (Ω 0) z*variation Ω z)/(Ω 0 z)^2) 0 := by
  have h₀ := variation_spec (hΩ.differentiableAt (by decide))
  have h₁ := variation_spec ((pd_smooth (n:=1) 1 hΩ).differentiableAt (by decide))
  simpa [speedCoefficient,pd] using (h₁.const_mul 2).fun_div h₀ hp.ne'

variable {a b t : ℝ} {r : ℕ} {Y : ℝ→Vec4→Fin 2→ℝ}

def radiusFamily (Y : ℝ→Vec4→Fin 2→ℝ) (i : Fin 2) : Family := fun x z=>Y x z i

def radiusVariation (Y : ℝ→Vec4→Fin 2→ℝ) (z : Vec4) (i : Fin 2) :=
  variation (radiusFamily Y i) z

/-- Linear response of the actual backwards optical solution.
The hypotheses are joint differentiability of the true nonlinear
family, the stationary reference and prescribed terminal optical data.
No hypothesis is placed on the derivative of the solution. -/
theorem radiusVariation_zero
    (ht : t∈Ioo a b)
    (h : ∀ᶠ x in 𝓝 (0:ℝ),RadiusSolution a b t r
      (Ω x) (l x) (m x) (n x) (fun _=>1) (Y x))
    (hΩ : ∀ z∈cylH4 a b,ContDiffAt ℝ 2 (Function.uncurry Ω) (0,z))
    (hl : ∀ z∈cylH4 a b,ContDiffAt ℝ 2 (Function.uncurry l) (0,z))
    (hm : ∀ z∈cylH4 a b,ContDiffAt ℝ 2 (Function.uncurry m) (0,z))
    (hn : ∀ z∈cylH4 a b,ContDiffAt ℝ 2 (Function.uncurry n) (0,z))
    (hY : ∀ z∈cylH4 a b,∀ i,ContDiffAt ℝ 2 (Function.uncurry (radiusFamily Y i)) (0,z))
    (hΩp : ∀ z∈cylH4 a b,0<Ω 0 z)
    (hdet : ∀ z∈cylH4 a b,0<l 0 z*n 0 z-(m 0 z)^2)
    (hld : ∀ z∈cylH4 a b,pderiv4 1 (l 0) z=0)
    (hmd : ∀ z∈cylH4 a b,pderiv4 1 (m 0) z=0)
    (hnd : ∀ z∈cylH4 a b,pderiv4 1 (n 0) z=0)
    (hY0 : ∀ z∈cylH4 a b,Y 0 z 1=0)
    (hA : ContinuousOn (radiusMatrix (Ω 0) (l 0) (m 0) (n 0)) (cylH4 a b))
    (z : Vec4) (hz : z∈cylH4 a b) :
    radiusVariation Y z=0 := by
  let V := radiusVariation Y
  have hVc : ContDiffOn ℝ 1 V (cylH4 a b) := by
    apply contDiffOn_vecFinField
    intro i w hw
    exact (variation_smooth (n:=1) (hY w hw i)).contDiffWithinAt
  have hvDer (w : Vec4) (hw : w∈cylH4 a b) (i : Fin 2) :
      HasDerivAt (fun x=>Y x w i) (V w i) 0 :=
    variation_spec ((hY w hw i).differentiableAt (by decide))
  have hVproj (w : Vec4) (hw : w∈cylH4 a b) : V (projH4 w)=V w := by
    funext i
    exact ((hvDer (projH4 w) (projH4_mem_cylH4.mpr hw) i).congr_of_eventuallyEq
      (h.mono fun x hx=>(congrFun (hx.projected w) i).symm)).unique (hvDer w hw i)
  have hVterm (w : Vec4) (hw : w∈cylH4 a b) (hw0 : w 0=0) (hwt : w 1=t) : V w=0 := by
    funext i
    have he : (fun x=>Y x w i)=ᶠ[𝓝 (0:ℝ)] fun _=>initialRadius (fun _=>1) (mkVec4 0 t (w 2) (w 3)) i :=
      h.mono fun x hx=>congrFun (hx.terminal w hw hwt) i
    exact ((hvDer w hw i).congr_of_eventuallyEq he.symm).unique (hasDerivAt_const 0 _)
  have hVfirst (w : Vec4) (hw : w∈cylH4 a b) :
      pderiv4 1 (fun w=>V w 0) w=V w 1 := by
    change pderiv4 1 (variation (radiusFamily Y 0)) w = V w 1
    rw [← variation_pd 1 (hY w hw 0)]
    have hd := variation_spec ((pd_smooth (n:=1) 1 (hY w hw 0)).differentiableAt (by decide))
    exact (hd.congr_of_eventuallyEq (h.mono fun x hx=>(hx.first w hw).symm)).unique (hvDer w hw 1)
  have hVsecond (w : Vec4) (hw : w∈cylH4 a b) (hw0 : w 0=0) :
      pderiv4 1 (fun w=>V w 1) w=speedCoefficient (Ω 0) w*V w 1 := by
    change pderiv4 1 (variation (radiusFamily Y 1)) w = _
    rw [← variation_pd 1 (hY w hw 1)]
    have hd := variation_spec ((pd_smooth (n:=1) 1 (hY w hw 1)).differentiableAt (by decide))
    have hA' := speedCoefficient_deriv (hΩ w hw) (hΩp w hw)
    have hB' := shearCoefficient_first_zero (hl w hw) (hm w hw) (hn w hw)
      (hdet w hw) (hld w hw) (hmd w hw) (hnd w hw)
    have he := (hA'.fun_mul (hvDer w hw 1)).fun_sub (hB'.fun_mul (hvDer w hw 0))
    have he' : HasDerivAt (fun x=>speedCoefficient (Ω x) w*Y x w 1-
        shearCoefficient (l x) (m x) (n x) w*Y x w 0)
        (speedCoefficient (Ω 0) w*V w 1) 0 := by
      simpa only [hY0 w hw, mul_zero, zero_mul, add_zero, zero_add,
        shearCoefficient_stationary (hld w hw) (hmd w hw) (hnd w hw),sub_zero] using he
    exact (hd.congr_of_eventuallyEq (h.mono fun x hx=>(hx.second w hw hw0).symm)).unique he'
  apply unique_linear_v_ode_on_ray_open (v₀:=t) (W:=cylH4 a b)
    (A:=radiusMatrix (Ω 0) (l 0) (m 0) (n 0)) (F:=0) (y₁:=V)
    (y₂:=0) (isOpen_cylH4 a b) hA hVc contDiffOn_const
    hVproj (fun _ _=>rfl) hVterm
  · intro w hw hw0 i
    fin_cases i
    · change pderiv4 1 (fun u=>V u 0) w = radiusMatrix (Ω 0) (l 0) (m 0) (n 0) w (V w) 0 + 0
      rw [hVfirst w hw,radiusMatrix_fst]
      simp
    · change pderiv4 1 (fun u=>V u 1) w = radiusMatrix (Ω 0) (l 0) (m 0) (n 0) w (V w) 1 + 0
      rw [hVsecond w hw hw0,radiusMatrix_snd,
        shearCoefficient_stationary (hld w hw) (hmd w hw) (hnd w hw)]
      simp
  · intro w hw hw0 i
    simp [pderiv4_const]
  · exact hz
  · intro u hu
    exact rayToZ4_mem_cylH4 ht hu hz

end TruthMines.SubextremalKerrHorizonGluing.Optics
