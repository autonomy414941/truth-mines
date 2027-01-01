/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEvenHolderAlgebra
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderReflectedFunctions
public import TruthMines.Results.KerrDeSitterUniqueness.RegularCornerForcingCutoff
import Mathlib.Tactic

/-! # Fixed corner cutoff data in the actual reflected Hölder spaces

The cutoff size is chosen once at the smooth background. The
guard makes the determinant denominator a genuine unit of the
bounded regular representation. All fixed data are the already
proved literal reflected smooth cutoff, guard and source profiles. -/

@[expose] public noncomputable section
open Set Filter
open scoped NNReal ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.SmoothAxisDivision
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}
local notation "H" => EvenPeriodic2 m α

/-- A reflected signed-periodic smooth function is embedded literally
in the actual fixed-order Hölder space. -/
def evenSignedHolder (ha:α≤1){f:OrbitPlane→ℝ}(hf:SignedPeriodic f 1 1):H:=
  reflectedHolder m ha hf.smooth (RegularTrialFields.even_reflected hf)

@[simp] theorem evenSignedHolder_apply (ha:α≤1){f:OrbitPlane→ℝ}
    (hf:SignedPeriodic f 1 1)(p:OrbitPlane):
    evenSignedHolder (m:=m) ha hf p=f p:=rfl

/-- A unit of the genuine regular representation cannot have any
zero evaluation. -/
theorem evenInverseDomain_eval_ne_zero (ha:α≤1){u:H}
    (hu:u∈evenInverseDomain (m:=m) ha)(p:OrbitPlane):u p≠0:=by
  change IsUnit (evenRepresentation (m:=m) ha u) at hu
  have M:=Ring.mul_inverse_cancel (evenRepresentation (m:=m) ha u) hu
  have E:=congrArg (fun A:H→L[ℝ]H=>A (evenConst (m:=m) (α:=α) 1) p) M
  change evenRepresentation (m:=m) ha u (Ring.inverse (evenRepresentation (m:=m) ha u)
    (evenConst (m:=m) (α:=α) 1)) p=evenConst (m:=m) (α:=α) 1 p at E
  rw [evenRepresentation_apply,evenConst_apply] at E
  exact left_ne_zero_of_mul_eq_one E

structure HolderCornerFixedData (F₀:RegularTrialFields)(μ₀:ℝ)(i:Fin 4) where
  ε:ℝ
  ε_pos:0<ε
  ε_le:ε≤1
  det_nonzero:∀p∈closedOrbitRect2,RegularTrialFields.cornerCosDistance i p<2*ε→F₀.correctionDet μ₀ p≠0

theorem holderCornerFixedData_exists (F₀:RegularTrialFields){μ₀:ℝ}
    (hμ:μ₀≠0)(i:Fin 4):Nonempty (HolderCornerFixedData F₀ μ₀ i):=by
  obtain ⟨ε,e0,e1,eD⟩:=F₀.exists_cornerSize hμ i
  exact ⟨⟨ε,e0,e1,eD⟩⟩

namespace HolderCornerFixedData
variable {F₀:RegularTrialFields}{μ₀:ℝ}{i:Fin 4}(D:HolderCornerFixedData F₀ μ₀ i)

def cutoff (ha:α≤1):H:=
  evenSignedHolder (m:=m) ha (RegularTrialFields.cornerCutoff_signed i D.ε D.ε_pos.ne')

def guard (ha:α≤1):H:=
  evenSignedHolder (m:=m) ha (RegularTrialFields.cornerGuard_signed i D.ε D.ε_pos.ne')

@[simp] theorem cutoff_apply (ha:α≤1)(p:OrbitPlane):
    D.cutoff (m:=m) ha p=RegularTrialFields.cornerCutoff i D.ε p:=rfl

@[simp] theorem guard_apply (ha:α≤1)(p:OrbitPlane):
    D.guard (m:=m) ha p=RegularTrialFields.cornerGuard i D.ε p:=rfl

theorem cutoff_values (ha:α≤1)(j:Fin 4):
    D.cutoff (m:=m) ha (cornerPoint j)=(if i=j then 1 else 0):=
  RegularTrialFields.cornerCutoff_values i j D.ε_pos D.ε_le

private theorem exp_background_signed:SignedPeriodic (fun p=>Real.exp (F₀.r p)) 1 1:=by
  apply SignedPeriodic.of_reflected (Real.contDiff_exp.comp F₀.r_smooth)
  intro x y
  obtain ⟨A,B,C,E⟩:=F₀.r_reflected x y
  exact ⟨congrArg Real.exp A,congrArg Real.exp B,congrArg Real.exp C,congrArg Real.exp E⟩

/-- The fixed numerator of the x source, with the variable exponential
removed. This uses the exact already constructed smooth source. -/
def rhsXCore (ha:α≤1):H:=
  evenSignedHolder (m:=m) (f:=fun p=>F₀.actualCorrectionRHSx i D.ε p*Real.exp (F₀.r p)) ha
    (by simpa only [one_mul] using ((F₀.correctionRHSSigned (i:=i) D.ε_pos.ne' 1).1.mul
      (exp_background_signed (F₀:=F₀))))

/-- The fixed numerator of the y source, with both the variable
exponential and the inverse aspect ratio removed. -/
def rhsYCore (ha:α≤1):H:=
  evenSignedHolder (m:=m) (f:=fun p=>F₀.actualCorrectionRHSy 1 i D.ε p*Real.exp (F₀.r p)) ha
    (by simpa only [one_mul] using ((F₀.correctionRHSSigned (i:=i) D.ε_pos.ne' 1).2.mul
      (exp_background_signed (F₀:=F₀))))

@[simp] theorem rhsXCore_apply (ha:α≤1)(p:OrbitPlane):
    D.rhsXCore (m:=m) ha p=
    F₀.actualCorrectionRHSx i D.ε p*Real.exp (F₀.r p):=rfl

@[simp] theorem rhsYCore_apply (ha:α≤1)(p:OrbitPlane):
    D.rhsYCore (m:=m) ha p=
    F₀.actualCorrectionRHSy 1 i D.ε p*Real.exp (F₀.r p):=rfl

theorem rhsXCore_literal (ha:α≤1)(p:OrbitPlane):
    D.rhsXCore (m:=m) ha p=
      -(deriv Real.smoothTransition (RegularTrialFields.cornerCutoffArgument i D.ε p))*
      (6/D.ε*(Real.cos p.2-Real.cos (cornerPoint i).2))/2:=by
  rw [rhsXCore_apply]
  unfold RegularTrialFields.actualCorrectionRHSx
  field_simp [Real.exp_ne_zero _]

theorem rhsYCore_literal (ha:α≤1)(p:OrbitPlane):
    D.rhsYCore (m:=m) ha p=
      deriv Real.smoothTransition (RegularTrialFields.cornerCutoffArgument i D.ε p)*
      (6/D.ε*(Real.cos p.1-Real.cos (cornerPoint i).1))/2:=by
  rw [rhsYCore_apply]
  unfold RegularTrialFields.actualCorrectionRHSy
  norm_num
  field_simp [Real.exp_ne_zero _]

def baseDenominator (ha:α≤1):H:=
  evenSignedHolder (m:=m) ha (F₀.correctedDenominator_signed μ₀ i D.ε D.ε_pos.ne')

@[simp] theorem baseDenominator_apply (ha:α≤1)(p:OrbitPlane):
    D.baseDenominator (m:=m) ha p=F₀.correctedDenominator μ₀ i D.ε p:=rfl

def baseInverse (ha:α≤1):H:=
  evenSignedHolder (m:=m) (f:=fun p=>1/F₀.correctedDenominator μ₀ i D.ε p) ha
    (by simpa only [one_mul,div_one] using ((SignedPeriodic.const (1:ℝ)).div
      (F₀.correctedDenominator_signed μ₀ i D.ε D.ε_pos.ne')
      (fun p=>(F₀.correctedDenominator_pos D.ε_pos D.det_nonzero p).ne')))

@[simp] theorem baseInverse_apply (ha:α≤1)(p:OrbitPlane):
    D.baseInverse (m:=m) ha p=1/F₀.correctedDenominator μ₀ i D.ε p:=rfl

theorem baseDenominator_unit (ha:α≤1):
    D.baseDenominator (m:=m) ha∈evenInverseDomain (m:=m) ha:=by
  apply evenInverseDomain_of_actual_inverse ha _ (D.baseInverse (m:=m) ha)
  intro p
  rw [baseDenominator_apply,baseInverse_apply]
  field_simp [(F₀.correctedDenominator_pos D.ε_pos D.det_nonzero p).ne']

end HolderCornerFixedData
end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
