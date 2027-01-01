/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderMixedOrderCompatibility
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # The literal mixed derivative along field and modulus directions

The actual mixed map is smooth jointly in the two coefficient tuples
and the reciprocal modulus. Its derivative separates into the known
affine high-order triangular expression and the derivative of the
fixed-high lower-order and modulus curve.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 900000

open scoped NNReal Topology ContDiff Matrix
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m : ℕ} {α : ℝ≥0}
local notation "X" => EvenPeriodic2 (m+2) α
local notation "Y" => EvenPeriodic2 m α
local notation "Z" => EvenPeriodic2 (m+1) α
local notation "A" => Fin 4→X
local notation "B" => Fin 4→Z
local notation "R" => Fin 4→Y
local notation "Q" => ((A×B)×ℝ)

theorem holderMixedRegularResidual_joint_smooth (hα : 0<α) (ha : α≤1) (Λ J : ℝ) :
    ContDiff ℝ ∞ (fun z : Q => holderMixedRegularResidual hα ha Λ J z.2 z.1) := by
  let P := ℝ×((X×Z)×(X×Z))
  have HR (i j : ℕ) (ν : ℝ) :
      ContDiff ℝ ∞ (fun z : ℝ×(X×Z) => regularRow hα ha i j ν z.1 z.2.1) :=
    (regularRow_smooth hα ha i j ν).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have HS : ContDiff ℝ ∞ (fun z : P => (z.1,(z.2.1.2,z.2.2.2))) :=
    contDiff_fst.prodMk (((contDiff_snd.comp contDiff_fst).comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).comp contDiff_snd))
  have HG : ContDiff ℝ ∞ (fun z : P => lowerGradientProduct ha z.1 z.2.1.2 z.2.2.2) :=
    (lowerGradientProduct_smooth ha).comp HS
  have HN : ContDiff ℝ ∞ (fun z : P => lowerSpinDensity ha J z.1 z.2.1.2 z.2.2.2) :=
    (lowerSpinDensity_smooth ha J).comp HS
  have hp : ContDiff ℝ ∞ (fun z : A×B => fun i : Fin 4 => (z.1 i,z.2 i)) := by
    apply contDiff_pi.mpr
    intro i
    exact ((contDiff_apply ℝ _ i).comp contDiff_fst).prodMk
      ((contDiff_apply ℝ _ i).comp contDiff_snd)
  exact (HolderMapCalculus.regularRows_smooth
    (fun i j ν k (u : X×Z) => regularRow hα ha i j ν k u.1)
    (fun k (u v : X×Z) => lowerGradientProduct ha k u.2 v.2)
    (fun k (u v : X×Z) => lowerSpinDensity ha J k u.2 v.2)
    ((cotDerivativeXCLM (m:=m) hα ha).comp (ContinuousLinearMap.fst ℝ X Z))
    ((cotDerivativeYCLM (m:=m) hα ha).comp (ContinuousLinearMap.fst ℝ X Z))
    ((sinDivisionYCLM (m:=m) hα ha).comp (ContinuousLinearMap.fst ℝ X Z))
    ((lowerToScalar (m:=m) ha).comp (ContinuousLinearMap.snd ℝ X Z))
    (evenMul (m:=m) ha) (evenExp (m:=m) ha) (evenConst (m:=m) (α:=α)) (cosY ha) Λ J
    HR HG HN (evenMul_smooth (m:=m) ha) (evenExp_smooth (m:=m) ha)
    (evenConst_smooth (m:=m) (α:=α))).comp ((hp.comp contDiff_fst).prodMk contDiff_snd)

/-- The already verified high difference is affine along the actual
field direction, with the lower tuple and reciprocal modulus fixed. -/
private theorem mixed_high_affine (hα : 0<α) (ha : α≤1) (Λ J k : ℝ)
    (u d : A) (v : B) (t : ℝ) :
    holderMixedRegularResidual hα ha Λ J k (u+t•d,v) =
      holderMixedRegularResidual hα ha Λ J k (u,v)+
        t•(holderMixedRegularResidual hα ha Λ J k (d,v)-
          holderMixedRegularResidual hα ha Λ J k (0,v)) := by
  let G := holderMixedRegularResidual (m:=m) hα ha Λ J k
  let Tx := cotDerivativeXCLM (m:=m) hα ha
  let Ty := cotDerivativeYCLM (m:=m) hα ha
  let Dy := sinDivisionYCLM (m:=m) hα ha
  let M := evenRepresentation ha (holderPrincipalCoefficient ha J v)
  let P : A→R := fun w => ![weightedAngularOperator hα ha 2 2 k 0 (w 0),
    weightedAngularOperator hα ha 1 1 k 0 (w 1)+Ty (w 0),
    weightedAngularOperator hα ha 0 0 k 0 (w 2)-Ty (w 0)+(Ty (w 1)-k^2•Tx (w 1)),
    weightedAngularOperator hα ha 1 5 k 4 (w 3)+M (Dy (w 0))-(4:ℝ)•M (Dy (w 1))]
  have H (w : A) : G (w,v)-G (0,v)=P w :=
    holderMixedRegularResidual_high_delta hα ha Λ J k w v
  have HP : P (u+t•d)=P u+t•P d := by
    funext i
    fin_cases i <;>
      simp [P,Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_add,smul_sub] <;> module
  change G (u+t•d,v)=G (u,v)+t•(G (d,v)-G (0,v))
  calc
    G (u+t•d,v) = P (u+t•d)+G (0,v) := by rw [← H]; abel
    _ = G (u,v)+t•(G (d,v)-G (0,v)) := by rw [HP,← H,← H]; abel

private theorem affine_rate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u v : V) : HasDerivAt (fun t : ℝ => u+t•v) v 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add u

/-- The actual derivative of a mixed row curve with its high input
fixed, taking variation only in the lower fields and reciprocal
modulus. -/
def mixedLowRate (hα : 0<α) (ha : α≤1) (Λ J k : ℝ)
    (u : A) (v dv : B) (dk : ℝ) : R :=
  fderiv ℝ (fun z : Q => holderMixedRegularResidual hα ha Λ J z.2 z.1)
    ((u,v),k) ((0,dv),dk)

theorem mixedLowRate_hasDerivAt (hα : 0<α) (ha : α≤1) (Λ J k : ℝ)
    (u : A) (v dv : B) (dk : ℝ) :
    HasDerivAt (fun t : ℝ => holderMixedRegularResidual hα ha Λ J (k+t*dk) (u,v+t•dv))
      (mixedLowRate hα ha Λ J k u v dv dk) 0 := by
  let G : Q→R := fun z => holderMixedRegularResidual hα ha Λ J z.2 z.1
  let q : Q := ((u,v),k)
  let w : Q := ((0,dv),dk)
  have hG : DifferentiableAt ℝ G q :=
    (holderMixedRegularResidual_joint_smooth hα ha Λ J).differentiableAt (by simp)
  have h := hG.hasFDerivAt
  have H : HasFDerivAt G (fderiv ℝ G q) ((fun t : ℝ => q+t•w) 0) := by
    simpa only [zero_smul,add_zero] using h
  have H' := H.comp_hasDerivAt 0 (affine_rate q w)
  change HasDerivAt (fun t : ℝ => G (q+t•w)) (fderiv ℝ G q w) 0 at H'
  have eq : (fun t : ℝ => G (q+t•w)) =
      (fun t : ℝ => holderMixedRegularResidual hα ha Λ J (k+t*dk) (u,v+t•dv)) := by
    funext t
    simp [q,w,G,smul_eq_mul]
  rw [eq] at H'
  exact H'

/-- Exact high/low derivative split of the native regular residual along
an arbitrary simultaneous field and reciprocal modulus direction. -/
theorem holderRegularResidual_rate_split (hα : 0<α) (ha : α≤1) (Λ J k : ℝ)
    (u d : A) (dk : ℝ) (g : R)
    (hg : HasDerivAt (fun t : ℝ => holderRegularResidual hα ha Λ J (u+t•d,k+t*dk)) g 0) :
    let v := lowerFields ha u
    let dv := lowerFields ha d
    g = (holderMixedRegularResidual hα ha Λ J k (d,v)-
          holderMixedRegularResidual hα ha Λ J k (0,v))+
      mixedLowRate hα ha Λ J k u v dv dk := by
  let v := lowerFields ha u
  let dv := lowerFields ha d
  let G : Q→R := fun z => holderMixedRegularResidual hα ha Λ J z.2 z.1
  let q : Q := ((u,v),k)
  let high : Q := ((d,0),0)
  let low : Q := ((0,dv),dk)
  let D := fderiv ℝ G q
  have hG : DifferentiableAt ℝ G q :=
    (holderMixedRegularResidual_joint_smooth hα ha Λ J).differentiableAt (by simp)
  have rate (w : Q) : HasDerivAt (fun t : ℝ => G (q+t•w)) (D w) 0 := by
    have H : HasFDerivAt G D ((fun t : ℝ => q+t•w) 0) := by
      simpa only [zero_smul,add_zero] using hG.hasFDerivAt
    exact H.comp_hasDerivAt 0 (affine_rate q w)
  let P := holderMixedRegularResidual hα ha Λ J k (d,v)-
    holderMixedRegularResidual hα ha Λ J k (0,v)
  have eqHigh : (fun t : ℝ => G (q+t•high)) =
      fun t : ℝ => holderMixedRegularResidual hα ha Λ J k (u,v)+t•P := by
    funext t
    change holderMixedRegularResidual hα ha Λ J (k+t*0) (u+t•d,v+t•0)=_
    simp only [mul_zero,add_zero,smul_zero,P]
    exact mixed_high_affine hα ha Λ J k u d v t
  have hHigh := rate high
  rw [eqHigh] at hHigh
  have hdHigh := hHigh.unique (affine_rate (holderMixedRegularResidual hα ha Λ J k (u,v)) P)
  have eqAll : (fun t : ℝ => G (q+t•(high+low))) =
      fun t : ℝ => holderRegularResidual hα ha Λ J (u+t•d,k+t*dk) := by
    funext t
    change holderMixedRegularResidual hα ha Λ J (k+t*(0+dk))
      (u+t•(d+0),v+t•(0+dv))=_
    simp only [zero_add,add_zero,holderRegularResidual_eq_mixed,v,dv,map_add,map_smul]
  have hAll := rate (high+low)
  rw [eqAll] at hAll
  have hh := hg.unique hAll
  change g = P + D low
  rw [hh,map_add,hdHigh]

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
end
