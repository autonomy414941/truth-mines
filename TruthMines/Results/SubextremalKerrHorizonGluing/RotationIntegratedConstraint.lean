module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RotationRaychaudhuri
public import TruthMines.Results.SubextremalKerrHorizonGluing.ScalarWorkPrimitive

/-!
# Integrated nonlinear rotation constraint

The lapse work and angular strain contribute exact scalar gradients.
The remaining angular forcing is the weighted divergence of the true
time memory of the matrix-valued null second fundamental form.
-/
@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation

open TruthMines.BlackHoleUniqueness

lemma spatialPartial_smooth {f : Vec4→ℝ} (hf : ContDiff ℝ smoothOrder f) (i : Fin 4) :
    ContDiff ℝ smoothOrder (pderiv4 i f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact contDiffAt_pderiv4 i hf.contDiffAt (by simp [smoothOrder])

lemma rotationEnergy_smooth {ρ χ : Vec4→ℝ}
    (hr : ContDiff ℝ smoothOrder ρ) (hc : ContDiff ℝ smoothOrder χ) :
    ContDiff ℝ smoothOrder (rotationEnergy ρ χ) :=
  ((spatialPartial_smooth hr 1).pow 2).add
    ((hr.sinh.pow 2).mul ((spatialPartial_smooth hc 1).pow 2))

lemma rotatingExpense_smooth {ρ χ : Vec4→ℝ}
    (hr : ContDiff ℝ smoothOrder ρ) (hc : ContDiff ℝ smoothOrder χ) :
    ContDiff ℝ smoothOrder (rotatingExpense ρ χ) :=
  (contDiff_const.add (rotationEnergy_smooth hr hc)).div_const 4

lemma angularWork_smooth {ρ χ : Vec4→ℝ}
    (hr : ContDiff ℝ smoothOrder ρ) (hc : ContDiff ℝ smoothOrder χ) (i : Fin 4) :
    ContDiff ℝ smoothOrder (angularWork ρ χ i) :=
  ((spatialPartial_smooth hr i).mul (spatialPartial_smooth hr 1)).add
    (((hr.sinh.pow 2).mul (spatialPartial_smooth hc i)).mul (spatialPartial_smooth hc 1))

lemma weightedDiv_continuous {ρ χ : Vec4→ℝ}
    (hr : ContDiff ℝ smoothOrder ρ) (hc : ContDiff ℝ smoothOrder χ) (j : Fin 2) :
    Continuous (weightedDiv ρ χ j) := by
  have h₀ := velocity_smooth hr hc 0 j
  have h₁ := velocity_smooth hr hc 1 j
  have h₂ : Continuous (pderiv4 2 (velocity ρ χ 0 j)) :=
    continuous_iff_continuousAt.mpr fun z=>
      (contDiffAt_pderiv4 (n:=0) 2 h₀.contDiffAt (by decide)).continuousAt
  have h₃ : Continuous (pderiv4 3 (velocity ρ χ 1 j)) :=
    continuous_iff_continuousAt.mpr fun z=>
      (contDiffAt_pderiv4 (n:=0) 3 h₁.contDiffAt (by decide)).continuousAt
  have hv (i : Fin 4) : Continuous (volumeD i) := by
    have he := spatialPartial_smooth (contDiff_roundWeight4 (n:=smoothOrder)) i
    exact he.continuous.div (contDiff_roundWeight4 (n:=1)).continuous roundWeight4_ne_zero
  exact ((h₂.add h₃).add ((hv 2).mul h₀.continuous)).add ((hv 3).mul h₁.continuous)

lemma memory_scale (a b c : ℝ) (f : Vec4→ℝ) (p : Pt2) :
    memory a b (fun z=>c*f z) p=c*memory a b f p := by
  unfold memory
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  ring

lemma memory_sub {a b : ℝ} {f g : Vec4→ℝ} (hf : Continuous f) (hg : Continuous g) (p : Pt2) :
    memory a b (fun z=>f z-g z) p=memory a b f p-memory a b g p := by
  unfold memory
  simp_rw [mul_sub]
  exact intervalIntegral.integral_sub ((memory_slice_continuous hf p).intervalIntegrable _ _)
    ((memory_slice_continuous hg p).intervalIntegrable _ _)

def torsionMoment (A : Base) (a b : ℝ) (i : Fin 4) (u v : Vec4→ℝ) (p : Pt2) :=
  ∫ t in a..b,A.gradient density i u v (cutPoint p t)

variable {Ω ρ χ : Vec4→ℝ} (hr : ContDiff ℝ smoothOrder ρ) (hc : ContDiff ℝ smoothOrder χ)
include hr hc

theorem integrated_gradient_x {a b : ℝ} (p : Pt2)
    (hΩ : (rotatingWindow Ω ρ χ).logD 1=rotatingExpense ρ χ) :
    let A := rotatingWindow Ω ρ χ
    torsionMoment A a b 2 (A.xx 1) (A.yx 1) p=
      2*pderivX (memory a b (rotatingExpense ρ χ)) p+
      (memory a b (angularWork ρ χ 2) p-memory a b (weightedDiv ρ χ 0) p)/2 := by
  intro A
  have h (t : ℝ) : A.gradient density 2 (A.xx 1) (A.yx 1) (cutPoint p t)=
      Real.exp t*(2*pderiv4 2 (rotatingExpense ρ χ) (cutPoint p t)+
      (angularWork ρ χ 2 (cutPoint p t)-weightedDiv ρ χ 0 (cutPoint p t))/2) := by
    have he := window_gradient_x (Ω:=Ω) hr hc (cutPoint p t)
    simpa only [A,hΩ,density,cutPoint,mkVec4_one] using he
  have hE := rotatingExpense_smooth hr hc
  have h₁ : Continuous (fun z=>2*pderiv4 2 (rotatingExpense ρ χ) z) :=
    continuous_const.mul (spatialPartial_smooth hE 2).continuous
  have h₂ := (angularWork_smooth hr hc 2).continuous
  have h₃ := weightedDiv_continuous hr hc 0
  unfold torsionMoment
  simp_rw [h]
  change memory a b (fun z=>2*pderiv4 2 (rotatingExpense ρ χ) z+
      (angularWork ρ χ 2 z-weightedDiv ρ χ 0 z)/2) p=_
  have he : (fun z=>2*pderiv4 2 (rotatingExpense ρ χ) z+
      (angularWork ρ χ 2 z-weightedDiv ρ χ 0 z)/2)=
      fun z=>2*pderiv4 2 (rotatingExpense ρ χ) z+
        (1/2:ℝ)*(angularWork ρ χ 2 z-weightedDiv ρ χ 0 z) := by
    funext; ring
  have h₄ : Continuous (fun z=>(1/2:ℝ)*(angularWork ρ χ 2 z-weightedDiv ρ χ 0 z)) :=
    continuous_const.mul (h₂.sub h₃)
  rw [he,memory_add h₁ h₄,memory_scale,memory_scale,
    memory_sub h₂ h₃,← memory_pderivX (hE.of_le (by simp [smoothOrder]))]
  ring

theorem integrated_gradient_y {a b : ℝ} (p : Pt2)
    (hΩ : (rotatingWindow Ω ρ χ).logD 1=rotatingExpense ρ χ) :
    let A := rotatingWindow Ω ρ χ
    torsionMoment A a b 3 (A.xy 1) (A.yy 1) p=
      2*pderivY (memory a b (rotatingExpense ρ χ)) p+
      (memory a b (angularWork ρ χ 3) p-memory a b (weightedDiv ρ χ 1) p)/2 := by
  intro A
  have h (t : ℝ) : A.gradient density 3 (A.xy 1) (A.yy 1) (cutPoint p t)=
      Real.exp t*(2*pderiv4 3 (rotatingExpense ρ χ) (cutPoint p t)+
      (angularWork ρ χ 3 (cutPoint p t)-weightedDiv ρ χ 1 (cutPoint p t))/2) := by
    have he := window_gradient_y (Ω:=Ω) hr hc (cutPoint p t)
    simpa only [A,hΩ,density,cutPoint,mkVec4_one] using he
  have hE := rotatingExpense_smooth hr hc
  have h₁ : Continuous (fun z=>2*pderiv4 3 (rotatingExpense ρ χ) z) :=
    continuous_const.mul (spatialPartial_smooth hE 3).continuous
  have h₂ := (angularWork_smooth hr hc 3).continuous
  have h₃ := weightedDiv_continuous hr hc 1
  unfold torsionMoment
  simp_rw [h]
  change memory a b (fun z=>2*pderiv4 3 (rotatingExpense ρ χ) z+
      (angularWork ρ χ 3 z-weightedDiv ρ χ 1 z)/2) p=_
  have he : (fun z=>2*pderiv4 3 (rotatingExpense ρ χ) z+
      (angularWork ρ χ 3 z-weightedDiv ρ χ 1 z)/2)=
      fun z=>2*pderiv4 3 (rotatingExpense ρ χ) z+
        (1/2:ℝ)*(angularWork ρ χ 3 z-weightedDiv ρ χ 1 z) := by
    funext; ring
  have h₄ : Continuous (fun z=>(1/2:ℝ)*(angularWork ρ χ 3 z-weightedDiv ρ χ 1 z)) :=
    continuous_const.mul (h₂.sub h₃)
  rw [he,memory_add h₁ h₄,memory_scale,memory_scale,
    memory_sub h₂ h₃,← memory_pderivY (hE.of_le (by simp [smoothOrder]))]
  ring

end TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation
