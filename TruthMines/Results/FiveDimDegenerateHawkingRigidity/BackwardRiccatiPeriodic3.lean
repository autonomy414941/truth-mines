/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BackwardRiccatiAssembly3

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Interval NNReal ContDiff Topology Asymptotics

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace BackwardRiccati

/-- Torus translation invariance of derivatives also holds when the
total derivative is defined to be zero at nondifferentiability points. -/
theorem pderiv_shift_invariant {f : Vec3→ℝ} {τ : Vec3}
    (hf : ∀ z, f (z+τ)=f z) (i : Fin 3) (z : Vec3) :
    pderiv3 i f (z+τ)=pderiv3 i f z := by
  change fderiv ℝ f (z+τ) (basisVec3 i)=fderiv ℝ f z (basisVec3 i)
  by_cases h : DifferentiableAt ℝ f (z+τ)
  · have htr : HasFDerivAt (fun w : Vec3 => w+τ) (ContinuousLinearMap.id ℝ Vec3) z :=
      (hasFDerivAt_id z).add_const τ
    have hc := h.hasFDerivAt.comp z htr
    rw [show (f ∘ fun w => w+τ)=f from funext hf] at hc
    exact congrArg (fun L : Vec3→L[ℝ]ℝ => L (basisVec3 i)) (by simpa using hc.fderiv.symm)
  · have hn : ¬ DifferentiableAt ℝ f z := by
      intro hd
      have htr : HasFDerivAt (fun w : Vec3 => w-τ) (ContinuousLinearMap.id ℝ Vec3) (z+τ) :=
        (hasFDerivAt_id (z+τ)).sub_const τ
      have hd' : DifferentiableAt ℝ f ((z+τ)-τ) := by simpa using hd
      have hc := hd'.hasFDerivAt.comp (z+τ) htr
      have heq : (f ∘ fun w => w-τ)=f := funext fun w => by
        have he := hf (w-τ)
        rw [sub_add_cancel] at he
        exact he.symm
      rw [heq] at hc
      exact h hc.differentiableAt
    rw [fderiv_zero_of_not_differentiableAt h,fderiv_zero_of_not_differentiableAt hn]

theorem applyP0_shift_invariant (M : DegenerateHorizonModelOpData) {f : Vec3→ℝ} {τ : Vec3}
    (hτ : τ 0=0) (hf : ∀ z, f (z+τ)=f z) (z : Vec3) :
    M.applyP0 f (z+τ)=M.applyP0 f z := by
  have hrad : (z+τ) 0=z 0 := by change z 0+τ 0=z 0; rw [hτ,add_zero]
  unfold DegenerateHorizonModelOpData.applyP0
  simp only [hrad,pderiv_shift_invariant hf]
  simp_rw [pderiv_shift_invariant (fun w => pderiv_shift_invariant hf _ w)]

theorem carre_shift_invariant (M : DegenerateHorizonModelOpData) {f g : Vec3→ℝ} {τ : Vec3}
    (hτ : τ 0=0) (hf : ∀ z, f (z+τ)=f z) (hg : ∀ z, g (z+τ)=g z) (z : Vec3) :
    M.carreDuChamp f g (z+τ)=M.carreDuChamp f g z := by
  have hrad : (z+τ) 0=z 0 := by change z 0+τ 0=z 0; rw [hτ,add_zero]
  unfold DegenerateHorizonModelOpData.carreDuChamp
  simp only [hrad,pderiv_shift_invariant hf,pderiv_shift_invariant hg]

def torusShift (i : Fin 2) : Vec3 := (2*Real.pi) • basisVec3 i.succ

theorem torusShift_radial (i : Fin 2) : torusShift i 0=0 := by
  fin_cases i <;> simp [torusShift,basisVec3,EuclideanSpace.single]

theorem periodic_as_shift (f : Vec3→ℝ) (hf : IsPeriodicT2_3 f) (i : Fin 2) (z : Vec3) :
    f (z+torusShift i)=f z := by
  have hmk : mkVec3 (z 0) (z 1) (z 2)=z := by ext j; fin_cases j <;> rfl
  fin_cases i
  · have h : z+torusShift 0=mkVec3 (z 0) (z 1+2*Real.pi) (z 2) := by
      ext j; fin_cases j <;> simp [torusShift,mkVec3,basisVec3,EuclideanSpace.single]
    change f (z+torusShift 0)=f z
    rw [h,(hf (z 0) (z 1) (z 2)).1,hmk]
  · have h : z+torusShift 1=mkVec3 (z 0) (z 1) (z 2+2*Real.pi) := by
      ext j; fin_cases j <;> simp [torusShift,mkVec3,basisVec3,EuclideanSpace.single]
    change f (z+torusShift 1)=f z
    rw [h,(hf (z 0) (z 1) (z 2)).2,hmk]

theorem shift_as_periodic (f : Vec3→ℝ) (hf : ∀ (i : Fin 2) z, f (z+torusShift i)=f z) :
    IsPeriodicT2_3 f := by
  intro r a b
  have h₁ : mkVec3 r a b+torusShift 0=mkVec3 r (a+2*Real.pi) b := by
    ext j; fin_cases j <;> simp [torusShift,mkVec3,basisVec3,EuclideanSpace.single]
  have h₂ : mkVec3 r a b+torusShift 1=mkVec3 r a (b+2*Real.pi) := by
    ext j; fin_cases j <;> simp [torusShift,mkVec3,basisVec3,EuclideanSpace.single]
  exact ⟨h₁ ▸ hf 0 (mkVec3 r a b),h₂ ▸ hf 1 (mkVec3 r a b)⟩

namespace NativeModeChain
variable {M : DegenerateHorizonModelOpData}

theorem patch_periodic (C : NativeModeChain M) (right : Bool) (n : ℕ) :
    IsPeriodicT2_3 (C.patchU right n) ∧ IsPeriodicT2_3 (C.patchW right n) := by
  let A := C.majorAmplitude right n
  let F := C.patchProfile right n
  let H := C.patchH right n
  have hA (i : Fin 2) (z : Vec3) : A (z+torusShift i)=A z := by
    have hr : (z+torusShift i) 0=z 0 := by
      change z 0+torusShift i 0=z 0
      rw [torusShift_radial,add_zero]
    simp [A,majorAmplitude,hr]
  have hmajor := periodic_as_shift _ ((C.aligned (majorIndex right n)).unitWave_periodic)
  have hminor := periodic_as_shift _ (nativeWave_periodic (C.m (minorIndex right n))
    (fun r => (C.aligned (minorIndex right n)).f (-Real.log r)/
      (‖(C.aligned (majorIndex right n)).f (-Real.log r)‖:ℂ)))
  have hF (i : Fin 2) (z : Vec3) : F (z+torusShift i)=F z := by
    have hr : (z+torusShift i) 0=z 0 := by
      change z 0+torusShift i 0=z 0
      rw [torusShift_radial,add_zero]
    have hR : C.patchRamp right n (z+torusShift i)=C.patchRamp right n z := by
      cases right <;> simp [patchRamp,hr]
    exact congrArg₂ (·+·) (hmajor i z) (congrArg₂ (·*·) hR (hminor i z))
  have hAF (i : Fin 2) (z : Vec3) : A (z+torusShift i)*F (z+torusShift i)=A z*F z := by
    rw [hA,hF]
  have hE := fun i z => applyP0_shift_invariant M (f := fun w => A w*F w)
    (torusShift_radial i) (hAF i) z
  have hP := fun i z => carre_shift_invariant M (torusShift_radial i) (hF i) (hF i) z
  have hH (i : Fin 2) (z : Vec3) : H (z+torusShift i)=H z := by
    change nodalH M A F (z+torusShift i)=nodalH M A F z
    unfold nodalH
    rw [hF,hE,hA,hP]
  constructor
  · apply shift_as_periodic
    intro i z
    change A (z+torusShift i)*F (z+torusShift i)*(1+H (z+torusShift i)*F (z+torusShift i))=_
    change _=A z*F z*(1+H z*F z)
    rw [hA,hF,hH]
  · apply shift_as_periodic
    intro i z
    have hAH (w : Vec3) : A (w+torusShift i)*H (w+torusShift i)=A w*H w := by rw [hA,hH]
    have hPH := applyP0_shift_invariant M (f := fun w => A w*H w) (torusShift_radial i) hAH z
    have hCH := carre_shift_invariant M (f := fun w => A w*H w) (torusShift_radial i) hAH (hF i) z
    have hPF := applyP0_shift_invariant M (torusShift_radial i) (hF i) z
    change nodalW M A F (z+torusShift i)=nodalW M A F z
    let W := fun w => -(outerQuot (F w)*M.applyP0 (fun y => A y*F y) w+
      2*A w*H w*M.applyP0 F w+F w*M.applyP0 (fun y => A y*H y) w+
      4*M.carreDuChamp (fun y => A y*H y) F w)/(A w*(1+H w*F w))
    change W (z+torusShift i)=W z
    dsimp only [W]
    rw [hF,hE,hA,hH,hPF,hPH,hCH]

theorem assembled_periodic (C : NativeModeChain M) :
    IsPeriodicT2_3 C.assembledU ∧ IsPeriodicT2_3 C.assembledW := by
  constructor <;> apply shift_as_periodic <;> intro i z
  · have hr : (z+torusShift i) 0=z 0 := by
      change z 0+torusShift i 0=z 0
      rw [torusShift_radial,add_zero]
    unfold assembledU
    rw [hr]
    split <;> try rfl
    cases h : C.selectPatch (-Real.log (z 0)) with
    | none => exact periodic_as_shift _ C.switchSum_periodic i z
    | some p => exact periodic_as_shift _ (C.patch_periodic p.1 p.2).1 i z
  · have hr : (z+torusShift i) 0=z 0 := by
      change z 0+torusShift i 0=z 0
      rw [torusShift_radial,add_zero]
    unfold assembledW
    rw [hr]
    split <;> try rfl
    cases h : C.selectPatch (-Real.log (z 0)) with
    | none => rfl
    | some p => exact periodic_as_shift _ (C.patch_periodic p.1 p.2).2 i z

end NativeModeChain

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
