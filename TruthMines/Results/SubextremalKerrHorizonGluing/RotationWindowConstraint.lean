module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RotationConstraintBlocks
public import TruthMines.Results.SubextremalKerrHorizonGluing.WindowImpulseIntegral

/-!
# Exact angular constraint of an exponential-area rotation window

Separate the weighted angular divergence of the matrix-valued memory
from the scalar lapse and strain terms of the true null equation.
The exponential expansion cancels all background trace contributions.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation

open TruthMines.BlackHoleUniqueness

def rotatingWindow (Ω ρ χ : Vec4→ℝ) :=
  scaledShape Ω windowArea ρ χ

def velocity (ρ χ : Vec4→ℝ) (i j : Fin 2) (z : Vec4) :=
  logarithmicVelocity (ρ z) (χ z) (pderiv4 1 ρ z) (pderiv4 1 χ z) i j

lemma windowArea_smooth : ContDiff ℝ smoothOrder windowArea := by
  have h : ContDiff ℝ smoothOrder density := ((coordCLM4 1).contDiff).exp
  exact h.mul contDiff_roundWeight4

variable {Ω ρ χ : Vec4→ℝ} (hr : ContDiff ℝ smoothOrder ρ)
    (hc : ContDiff ℝ smoothOrder χ)

include hr hc

lemma velocity_smooth (i j : Fin 2) : ContDiff ℝ 1 (velocity ρ χ i j) := by
  have hρ : ContDiff ℝ 2 ρ := hr.of_le (by simp [smoothOrder])
  have hχ : ContDiff ℝ 2 χ := hc.of_le (by simp [smoothOrder])
  have h₁ : ContDiff ℝ 1 (pderiv4 1 ρ) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    exact contDiffAt_pderiv4 (n:=1) 1 hρ.contDiffAt (by decide)
  have h₂ : ContDiff ℝ 1 (pderiv4 1 χ) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    exact contDiffAt_pderiv4 (n:=1) 1 hχ.contDiffAt (by decide)
  have hρ₁ : ContDiff ℝ 1 ρ := hρ.of_le (by decide)
  have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by decide)
  unfold velocity
  fin_cases i <;> fin_cases j <;>
    simp [logarithmicVelocity,shapeVelocity,shape] <;> fun_prop

lemma window_trace_time (z : Vec4) :
    (rotatingWindow Ω ρ χ).tr 1 z=1 := by
  unfold rotatingWindow
  rw [scaledShape_trace (windowArea_smooth.contDiffAt.of_le (by simp [smoothOrder]))
    (hr.contDiffAt.of_le (by simp [smoothOrder])) (hc.contDiffAt.of_le (by simp [smoothOrder]))
    (windowArea_pos z).ne', (windowArea_time z).eq,mul_one,
    div_self (windowArea_pos z).ne']

lemma window_trace_angle (z : Vec4) (i : Fin 4) (hi : i ≠ 1) :
    (rotatingWindow Ω ρ χ).tr i z=volumeD i z := by
  unfold rotatingWindow
  rw [scaledShape_trace (windowArea_smooth.contDiffAt.of_le (by simp [smoothOrder]))
    (hr.contDiffAt.of_le (by simp [smoothOrder])) (hc.contDiffAt.of_le (by simp [smoothOrder]))
    (windowArea_pos z).ne',(windowArea_angle (z:=z) hi).eq,
    mul_div_cancel_left₀ _ (windowArea_pos z).ne']

lemma window_columns (z : Vec4) :
    let A := rotatingWindow Ω ρ χ
    A.xx 1 z=(1+velocity ρ χ 0 0 z)/2 ∧
    A.xy 1 z=velocity ρ χ 0 1 z/2 ∧
    A.yx 1 z=velocity ρ χ 1 0 z/2 ∧
    A.yy 1 z=(1+velocity ρ χ 1 1 z)/2 := by
  have h := scaledShape_blocks (Ω:=Ω) (D:=windowArea)
    (windowArea_smooth.contDiffAt.of_le (by simp [smoothOrder]))
    (hr.contDiffAt.of_le (by simp [smoothOrder])) (hc.contDiffAt.of_le (by simp [smoothOrder]))
    (windowArea_pos z).ne' 1
  rw [(windowArea_time z).eq,mul_one] at h
  have he : windowArea z/(2*windowArea z)=(1/2:ℝ) := by field_simp [(windowArea_pos z).ne']
  rw [he] at h
  have h₀ := congrFun (congrFun h 0) 0
  have h₁ := congrFun (congrFun h 0) 1
  have h₂ := congrFun (congrFun h 1) 0
  have h₃ := congrFun (congrFun h 1) 1
  simp [blockMatrix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at h₀ h₁ h₂ h₃
  dsimp only [rotatingWindow,velocity]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma window_contraction (z : Vec4) (i : Fin 4) (hi : i ≠ 1) :
    (rotatingWindow Ω ρ χ).contract i z=
      (volumeD i z+pderiv4 i ρ z*pderiv4 1 ρ z+
        (Real.sinh (ρ z))^2*pderiv4 i χ z*pderiv4 1 χ z)/2 := by
  unfold rotatingWindow
  rw [scaledShape_contract (windowArea_smooth.contDiffAt.of_le (by simp [smoothOrder]))
    (hr.contDiffAt.of_le (by simp [smoothOrder])) (hc.contDiffAt.of_le (by simp [smoothOrder]))
    (windowArea_pos z).ne',(windowArea_angle (z:=z) hi).eq,(windowArea_time z).eq,mul_one,
    mul_div_cancel_left₀ _ (windowArea_pos z).ne',div_self (windowArea_pos z).ne']
  ring

def angularWork (ρ χ : Vec4→ℝ) (i : Fin 4) (z : Vec4) :=
  pderiv4 i ρ z*pderiv4 1 ρ z+(Real.sinh (ρ z))^2*pderiv4 i χ z*pderiv4 1 χ z

def weightedDiv (ρ χ : Vec4→ℝ) (j : Fin 2) (z : Vec4) :=
  pderiv4 2 (velocity ρ χ 0 j) z+pderiv4 3 (velocity ρ χ 1 j) z+
    volumeD 2 z*velocity ρ χ 0 j z+volumeD 3 z*velocity ρ χ 1 j z

theorem window_gradient_x (z : Vec4) :
    let A := rotatingWindow Ω ρ χ
    A.gradient density 2 (A.xx 1) (A.yx 1) z=
      density z*(2*pderiv4 2 (A.logD 1) z+(angularWork ρ χ 2 z-weightedDiv ρ χ 0 z)/2) := by
  let A := rotatingWindow Ω ρ χ
  have hxx : A.xx 1=fun p=>(1+velocity ρ χ 0 0 p)/2 :=
    funext fun p=>(window_columns (Ω:=Ω) hr hc p).1
  have hyx : A.yx 1=fun p=>velocity ρ χ 1 0 p/2 :=
    funext fun p=>(window_columns (Ω:=Ω) hr hc p).2.2.1
  have ht : A.tr 1=fun _=>1 := funext (window_trace_time (Ω:=Ω) hr hc)
  have h₂ := PD.of_diff 2 ((velocity_smooth hr hc 0 0).differentiable one_ne_zero z)
  have h₃ := PD.of_diff 3 ((velocity_smooth hr hc 1 0).differentiable one_ne_zero z)
  change A.gradient density 2 (A.xx 1) (A.yx 1) z=_
  unfold Base.gradient Base.div weightedDiv angularWork
  rw [hxx,hyx,ht,pderiv4_const,(Polarization.half ((PD.const 1).add h₂)).eq,
    (Polarization.half h₃).eq,window_trace_angle hr hc z 2 (by decide),
    window_trace_angle hr hc z 3 (by decide),window_contraction hr hc z 2 (by decide)]
  ring

theorem window_gradient_y (z : Vec4) :
    let A := rotatingWindow Ω ρ χ
    A.gradient density 3 (A.xy 1) (A.yy 1) z=
      density z*(2*pderiv4 3 (A.logD 1) z+(angularWork ρ χ 3 z-weightedDiv ρ χ 1 z)/2) := by
  let A := rotatingWindow Ω ρ χ
  have hxy : A.xy 1=fun p=>velocity ρ χ 0 1 p/2 :=
    funext fun p=>(window_columns (Ω:=Ω) hr hc p).2.1
  have hyy : A.yy 1=fun p=>(1+velocity ρ χ 1 1 p)/2 :=
    funext fun p=>(window_columns (Ω:=Ω) hr hc p).2.2.2
  have ht : A.tr 1=fun _=>1 := funext (window_trace_time (Ω:=Ω) hr hc)
  have h₂ := PD.of_diff 2 ((velocity_smooth hr hc 0 1).differentiable one_ne_zero z)
  have h₃ := PD.of_diff 3 ((velocity_smooth hr hc 1 1).differentiable one_ne_zero z)
  change A.gradient density 3 (A.xy 1) (A.yy 1) z=_
  unfold Base.gradient Base.div weightedDiv angularWork
  rw [hxy,hyy,ht,pderiv4_const,(Polarization.half h₂).eq,
    (Polarization.half ((PD.const 1).add h₃)).eq,window_trace_angle hr hc z 2 (by decide),
    window_trace_angle hr hc z 3 (by decide),window_contraction hr hc z 3 (by decide)]
  ring

end TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation
