/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAreaTargetBochner
public import TruthMines.Results.KerrDeSitterUniqueness.EF2CriticalFrameAlgebra
import Mathlib.Tactic

/-! # Actual orthonormal tensors in the weighted target identity

The two domain directions are scaled by the conformal orthonormal
frame, and the two target directions by the hyperbolic orthonormal
frame. The angular drift entry is retained separately. All finite
norms, determinant and trace are those of these actual tensors.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner

namespace TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget

/-- Length conversion of the two normalized conformal coordinate
derivatives to orthonormal derivatives. -/
def ef2OrbitUnit (μ : ℝ) (k : OrbitPlane → ℝ) (p : OrbitPlane) (i : Fin 2) : ℝ :=
  Real.exp (-k p) * if i=0 then μ⁻¹ else 1

def ef2ActualDiff (μ : ℝ) (F : Fields) (p : OrbitPlane) : EF2Mat :=
  fun a i => if a=0 then 2*ef2OrbitUnit μ F.k p i*d (logRadius F) p i
    else ef2OrbitUnit μ F.k p i*rotationComponent F p i

/-- The two symmetric covariant Hessian components in the genuine
hyperbolic orthonormal target frame. -/
def ef2ActualHessian (μ : ℝ) (F : Fields) (p : OrbitPlane) : EF2Tensor :=
  fun a i j => ef2OrbitUnit μ F.k p i*ef2OrbitUnit μ F.k p j*
    (if a=0 then 2*orbitHess (conformalBase μ F.k) (logRadius F) i j p+
        rotationComponent F p i*rotationComponent F p j
     else (orbitHess (conformalBase μ F.k) F.twist i j p-
        2*(d (logRadius F) p i*d F.twist p j+d (logRadius F) p j*d F.twist p i))/(F.axial p)^2)

def ef2ActualDrift (μ : ℝ) (F : Fields) (p : OrbitPlane) : EF2Vec :=
  fun a => if a=0 then 2*scale F.k p*conformalDot μ (logDensity F) (logRadius F) p
    else scale F.k p*conformalDot μ (logDensity F) F.twist p/(F.axial p)^2

def ef2ActualEnergy (μ : ℝ) (F : Fields) (p : OrbitPlane) : ℝ := 2*energy μ F p

theorem ef2OrbitUnit_pos {μ : ℝ} (hμ : 0<μ) (k : OrbitPlane→ℝ) (p : OrbitPlane) (i : Fin 2) :
    0<ef2OrbitUnit μ k p i := by
  unfold ef2OrbitUnit
  split <;> positivity

theorem ef2Scale_eq (k : OrbitPlane→ℝ) (p : OrbitPlane) :
    scale k p=(Real.exp (-k p))^2 := by
  unfold scale
  rw [pow_two,←Real.exp_add]
  congr 1
  ring

theorem ef2ActualDiff_norm (μ : ℝ) (F : Fields) {p : OrbitPlane}
    (hV : DifferentiableAt ℝ F.axial p) (hv : 0<F.axial p) :
    ef2MatrixNormSq (ef2ActualDiff μ F p)=ef2ActualEnergy μ F p := by
  rw [ef2ActualEnergy,energy_eq_components μ F hV hv]
  unfold ef2MatrixNormSq ef2ActualDiff ef2OrbitUnit gradSq spinSq rotationSq rotationComponent
  simp only [Fin.sum_univ_two,Fin.isValue,ite_true,Fin.reduceEq,ite_false]
  simp only [dot_forms,Bochner.dot,d,ef2Scale_eq]
  field_simp [hv.ne']

theorem ef2ActualHessian_symmetric {μ : ℝ} (hm : μ≠0) {F : Fields} {p : OrbitPlane}
    (hk : DifferentiableAt ℝ F.k p) (hw : ContDiffAt ℝ 2 (logRadius F) p)
    (hY : ContDiffAt ℝ 2 F.twist p) :
    ∀ a i j,ef2ActualHessian μ F p a i j=ef2ActualHessian μ F p a j i := by
  have H {f : OrbitPlane→ℝ} (hf : ContDiffAt ℝ 2 f p) (i j : Fin 2) :
      orbitHess (conformalBase μ F.k) f i j p=orbitHess (conformalBase μ F.k) f j i p := by
    rw [conformal_orbitHess hm hk,conformal_orbitHess hm hk,orbitD_comm_of_C2 hf i j]
    fin_cases i <;> fin_cases j <;> norm_num [flatBaseEntry] <;> ring
  intro a i j
  unfold ef2ActualHessian
  rw [H hw i j,H hY i j]
  split <;> ring

theorem ef2ActualHessian_norm (μ : ℝ) (F : Fields) (p : OrbitPlane) (hm : μ≠0) (hv : F.axial p≠0) :
    ef2HessianTensorNormSq (ef2ActualHessian μ F p) (ef2ActualDrift μ F p)=
      4*firstTargetSq μ F p+secondTargetSymSq μ F p := by
  unfold ef2HessianTensorNormSq ef2ActualHessian ef2ActualDrift ef2OrbitUnit
    firstTargetSq secondTargetSymSq sqnorm Bochner.dot
  simp only [Fin.sum_univ_two,Fin.isValue,ite_true,Fin.reduceEq,ite_false,ef2Scale_eq,
    rotationComponent,d]
  field_simp [hm,hv]
  ring

theorem ef2ActualDiff_det (μ : ℝ) (F : Fields) (p : OrbitPlane) (hv : F.axial p≠0) :
    (ef2ActualDiff μ F p).det^2=
      4*(gradSq μ F.k (logRadius F) p*spinSq μ F p-(spinPair μ F (logRadius F) p)^2) := by
  rw [targetGram_eq_square μ F p hv,Matrix.det_fin_two]
  simp [ef2ActualDiff,ef2OrbitUnit,rotationComponent,ef2Scale_eq,d]
  ring

private theorem ef2OrbitTrace {μ : ℝ} (hm : μ≠0) {k f : OrbitPlane→ℝ} {p : OrbitPlane}
    (hk : DifferentiableAt ℝ k p) :
    μ⁻¹^2*orbitHess (conformalBase μ k) f 0 0 p+orbitHess (conformalBase μ k) f 1 1 p=
      conformalLaplacian μ f p := by
  rw [conformal_orbitHess hm hk,conformal_orbitHess hm hk]
  simp only [flatBaseEntry,Fin.isValue,ite_true,Fin.reduceEq,ite_false,dot_forms,Bochner.dot,d]
  change _=μ⁻¹^2*orbitD 0 (orbitD 0 f) p+orbitD 1 (orbitD 1 f) p
  field_simp [hm]
  ring

theorem ef2ActualTrace_zero {μ : ℝ} (hm : μ≠0) {F : Fields} {p : OrbitPlane}
    (hk : DifferentiableAt ℝ F.k p) (hv : F.axial p≠0) :
    (∑ i,ef2ActualHessian μ F p 0 i i)+ef2ActualDrift μ F p 0=
      2*Bochner.lap μ F.k (logDensity F) (logRadius F) p+spinSq μ F p := by
  simp only [ef2ActualHessian,ef2ActualDrift,ef2OrbitUnit,Fin.sum_univ_two,
    Fin.isValue,ite_true,Fin.reduceEq,ite_false]
  unfold Bochner.lap spinSq rotationSq rotationComponent
  rw [←ef2OrbitTrace hm hk]
  simp only [dot_forms,Bochner.dot,d,ef2Scale_eq]
  field_simp [hv]
  ring

theorem ef2ActualTrace_one {μ : ℝ} (hm : μ≠0) {F : Fields} {p : OrbitPlane}
    (hk : DifferentiableAt ℝ F.k p) (hv : F.axial p≠0) :
    (∑ i,ef2ActualHessian μ F p 1 i i)+ef2ActualDrift μ F p 1=
      (Bochner.lap μ F.k (logDensity F) F.twist p-4*pairing μ F (logRadius F) F.twist p)/(F.axial p)^2 := by
  simp only [ef2ActualHessian,ef2ActualDrift,ef2OrbitUnit,Fin.sum_univ_two,
    Fin.isValue,ite_true,Fin.reduceEq,ite_false]
  unfold Bochner.lap pairing
  rw [←ef2OrbitTrace hm hk]
  simp only [dot_forms,Bochner.dot,d,ef2Scale_eq]
  field_simp [hv]
  ring

def ef2ActualTensionDirection : EF2Vec := fun a=>if a=0 then 1 else 0

theorem ef2ActualTensionDirection_unit : ∑ a,(ef2ActualTensionDirection a)^2=1 := by
  simp [ef2ActualTensionDirection]

theorem ef2ActualTrace_native (S : Space) (T : GlobalTwist S) {p : OrbitPlane} (hp : p∈Exterior) :
    ∀ a,(∑ i,ef2ActualHessian S.μ (nativeAreaFields S T) p a i i)+
      ef2ActualDrift S.μ (nativeAreaFields S T) p a=
        -(2*S.Λ/(S.V p)^2)*ef2ActualTensionDirection a := by
  let F:=nativeAreaFields S T
  have hv:=V_pos S hp
  have hk:DifferentiableAt ℝ F.k p:=
    S.a_smooth.differentiable (by simp) p |>.add ((V_smooth S).differentiable (by simp) p |>.log hv.ne')
  intro a
  fin_cases a
  · change (∑ i,ef2ActualHessian S.μ F p 0 i i)+ef2ActualDrift S.μ F p 0=-(2*S.Λ/(S.V p)^2)*1
    rw [ef2ActualTrace_zero S.μ_pos.ne' hk hv.ne',
      log_lap (isOpen_Ioo.prod isOpen_Ioo) (nativeAreaFields_solves S T) hp]
    change 2*(-S.Λ/(S.V p)^2-spinSq S.μ F p/2)+spinSq S.μ F p=_
    ring
  · change (∑ i,ef2ActualHessian S.μ F p 1 i i)+ef2ActualDrift S.μ F p 1=-(2*S.Λ/(S.V p)^2)*0
    rw [ef2ActualTrace_one S.μ_pos.ne' hk hv.ne',
      twist_lap (isOpen_Ioo.prod isOpen_Ioo) (nativeAreaFields_solves S T) hp]
    simp [F]

end TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget
end
