/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderTangentPath
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderTangentDerivative
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderBorderDerivative
import Mathlib.Tactic

/-! # Kernel of the native bordered derivative on smooth tangents

The genuine derivative of the full augmented map gives the actual
moving raw residual and scalar boundary rates. The fixed columns
are the same background columns as those in the nonlinear map.
The existing infinitesimal uniqueness theorem then kills the
smooth tangent, inverse modulus rate and all three corner rates.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 700000
open Set Filter
open scoped NNReal ContDiff Topology BigOperators Matrix
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}
local notation "X" => EvenPeriodic2 (m+2) α
local notation "Y" => EvenPeriodic2 m α
local notation "Z" => ((Fin 4→X)×ℝ)
local notation "D" => ((Fin 4→X)×(ℝ×(Fin 3→ℝ)))
local notation "O" => ((Fin 4→Y)×(Fin 4→ℝ))

variable (hα:0<α)(ha:α≤1)(S:Space)(T:GlobalTwist S)
  (C:(j:Fin 3)→HolderCornerFixedData (nativeRegularFields S T) S.μ j.succ)

private theorem nativeHolder_augmented_rates (v:D)(bRate:Fin 4→ℝ)
    (hker:(fderiv ℝ (fun z:D=>holderAugmentedMap C hα ha S.Λ T.J
      (nativeHolderFields (n:=m+2) ha S T 0) (z,S.horizonAreaLeft))
      (nativeHolderFields (n:=m+2) ha S T,(S.μ⁻¹,0))) v=(0,bRate)):
    let u₀:=nativeHolderFields (n:=m+2) ha S T
    let z₀:Z:=(u₀,S.μ⁻¹)
    let e₀:Y:=∑ j,v.2.2 j•holderCornerCorrectionE (m:=m) (C j) ha z₀
    let g₀:Y:=∑ j,v.2.2 j•holderCornerCorrectionG (m:=m) (C j) ha z₀
    (∀i:Fin 4,HasDerivAt (fun t:ℝ=>holderRegularResidual hα ha S.Λ T.J
      (u₀+t•v.1,S.μ⁻¹+t*v.2.1) i) (![0,e₀,g₀-e₀,0] i) 0)∧
    (∀i:Fin 4,HasDerivAt (fun t:ℝ=>holderBoundaryRows ha (u₀ 0)
      (u₀+t•v.1,S.horizonAreaLeft) i) (bRate i) 0):=by
  let u₀:=nativeHolderFields (n:=m+2) ha S T
  let z₀:Z:=(u₀,S.μ⁻¹)
  let w₀:D×ℝ:=((u₀,(S.μ⁻¹,0)),S.horizonAreaLeft)
  have hR(p:OrbitPlane):u₀ 0 p=(nativeRegularFields S T).r p:=
    (nativeHolderFields_values (n:=m+2) ha S T p).1
  have hA(p:OrbitPlane):u₀ 1 p=(nativeRegularFields S T).a p:=
    (nativeHolderFields_values (n:=m+2) ha S T p).2.1
  have hu:∀j,z₀∈holderCornerDomain (m:=m) (C j) ha:=
    fun j=>holderCornerDomain_background (m:=m) (C j) ha hR hA rfl
  have hS:ContDiffAt ℝ ∞ (holderAugmentedMap (m:=m) C hα ha S.Λ T.J (u₀ 0)) w₀:=
    holderAugmentedMap_smoothAt (m:=m) C hα ha S.Λ T.J (u₀ 0) (fun j=>hu j)
  have hP:ContDiff ℝ ∞ (fun z:D=>(z,S.horizonAreaLeft)):=contDiff_id.prodMk contDiff_const
  have hM:DifferentiableAt ℝ (fun z:D=>holderAugmentedMap C hα ha S.Λ T.J
      (u₀ 0) (z,S.horizonAreaLeft)) (u₀,(S.μ⁻¹,0)):=
    (hS.comp (u₀,(S.μ⁻¹,0)) hP.contDiffAt).differentiableAt (by simp)
  exact HolderMapCalculus.augmentedRows_border_rates
    (holderRegularResidual (m:=m) hα ha S.Λ T.J)
    (holderBoundaryRows (m:=m+2) ha (u₀ 0))
    (fun j=>holderCornerCorrectionE (m:=m) (C j) ha)
    (fun j=>holderCornerCorrectionG (m:=m) (C j) ha)
    u₀ S.μ⁻¹ S.horizonAreaLeft v bRate hM hker
    (fun j=>(holderCornerCorrection_smoothAt (m:=m) (C j) ha (hu j)).1.differentiableAt (by simp))
    (fun j=>(holderCornerCorrection_smoothAt (m:=m) (C j) ha (hu j)).2.differentiableAt (by simp))

/-- The actual field-half derivative suffices to obtain all four
regular residual rates, independently of the scalar border rates.
The same nonlinear corner columns are evaluated at the native base. -/
theorem nativeHolder_fieldBorder_rates (v:D)
    (hfield:((fderiv ℝ (holderUnknownMap (m:=m) C hα ha S.Λ T.J
      (nativeHolderFields (n:=m+2) ha S T 0) S.horizonAreaLeft)
      (nativeHolderFields (n:=m+2) ha S T,(S.μ⁻¹,0))) v).1=0):
    let u₀:=nativeHolderFields (n:=m+2) ha S T
    let z₀:Z:=(u₀,S.μ⁻¹)
    let e₀:Y:=∑j,v.2.2 j•holderCornerCorrectionE (m:=m) (C j) ha z₀
    let g₀:Y:=∑j,v.2.2 j•holderCornerCorrectionG (m:=m) (C j) ha z₀
    ∀i:Fin 4,HasDerivAt (fun t:ℝ=>holderRegularResidual hα ha S.Λ T.J
      (u₀+t•v.1,S.μ⁻¹+t*v.2.1) i) (![0,e₀,g₀-e₀,0] i) 0:=by
  let u₀:=nativeHolderFields (n:=m+2) ha S T
  let L:D→L[ℝ]O:=fderiv ℝ (holderUnknownMap (m:=m) C hα ha S.Λ T.J
      (u₀ 0) S.horizonAreaLeft) (u₀,(S.μ⁻¹,0))
  have hL:L v=(0,(L v).2):=Prod.ext hfield rfl
  exact (nativeHolder_augmented_rates (m:=m) hα ha S T C v (L v).2 hL).1

/-- The same kernel rates evaluated on the smooth raw family and its
true geometric scalar boundary functions. -/
private theorem nativeHolder_smoothPath_rates (v:D)(aRate:ℝ)
    (vs:∀i,ContDiff ℝ ∞ (v.1 i:OrbitPlane→ℝ))
    (hker:(fderiv ℝ (fun z:D=>holderAugmentedMap C hα ha S.Λ T.J
      (nativeHolderFields (n:=m+2) ha S T 0) (z,S.horizonAreaLeft))
      (nativeHolderFields (n:=m+2) ha S T,(S.μ⁻¹,0))) v=(0,![0,0,0,aRate])):
    let F:=nativeAffineFamily S T v.1 vs v.2.1
    let hrefl:=nativeAffineFamily_reflected S T v.1 vs v.2.1
    let K:=fixedColumnsOfHolderCornerData S T C
    (∀p∈Exterior,∀i:Fin 4,HasDerivAt
      (fun t=>(F.rawTrial hrefl t).regularTrialRow (S.μ/F.scale t) S.Λ T.J i p)
      (![0,cornerPotential K.E v.2.2 p,
        cornerPotential K.G v.2.2 p-cornerPotential K.E v.2.2 p,0] i) 0)∧
    (∀y,y=0∨y=Real.pi→HasDerivAt (F.rawAxisDefect (Real.pi/2) y) 0 0)∧
    HasDerivAt (F.rawArea 0) aRate 0∧
    HasDerivAt (F.rawNormalization (nativeRegularFields S T).r) 0 0:=by
  let F:=nativeAffineFamily S T v.1 vs v.2.1
  let hrefl:=nativeAffineFamily_reflected S T v.1 vs v.2.1
  let K:=fixedColumnsOfHolderCornerData S T C
  let u₀:=nativeHolderFields (n:=m+2) ha S T
  let z₀:Z:=(u₀,S.μ⁻¹)
  let e₀:Y:=∑j,v.2.2 j•holderCornerCorrectionE (m:=m) (C j) ha z₀
  let g₀:Y:=∑j,v.2.2 j•holderCornerCorrectionG (m:=m) (C j) ha z₀
  obtain ⟨hR,hB⟩:=nativeHolder_augmented_rates (m:=m) hα ha S T C v ![0,0,0,aRate] hker
  have eVal(p:OrbitPlane):e₀ p=cornerPotential K.E v.2.2 p:=by
    have H(j:Fin 3):holderCornerCorrectionE (m:=m) (C j) ha z₀ p=K.E j p:=
      (fixedColumnsOfHolderCornerData_eval (m:=m) ha S T C j p).1
    simp only [e₀,cornerPotential,Fin.sum_univ_three,EvenPeriodic2.add_apply,EvenPeriodic2.smul_apply,H]
  have gVal(p:OrbitPlane):g₀ p=cornerPotential K.G v.2.2 p:=by
    have H(j:Fin 3):holderCornerCorrectionG (m:=m) (C j) ha z₀ p=K.G j p:=
      (fixedColumnsOfHolderCornerData_eval (m:=m) ha S T C j p).2
    simp only [g₀,cornerPotential,Fin.sum_univ_three,EvenPeriodic2.add_apply,EvenPeriodic2.smul_apply,H]
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp i
    have H:HasDerivAt (fun t:ℝ=>holderRegularResidual (m:=m) hα ha S.Λ T.J
        (u₀+t•v.1,S.μ⁻¹+t*v.2.1) i p) ((![0,e₀,g₀-e₀,0] i:Y) p) 0:=by
      have H:HasDerivAt (fun t:ℝ=>holderRegularResidual (m:=m) hα ha S.Λ T.J
        (u₀+t•v.1,S.μ⁻¹+t*v.2.1) i) (![0,e₀,g₀-e₀,0] i) 0:=hR i
      exact (evenEval (m:=m) (α:=α) p).hasFDerivAt.comp_hasDerivAt 0 H
    have eq:(fun t:ℝ=>holderRegularResidual (m:=m) hα ha S.Λ T.J
        (u₀+t•v.1,S.μ⁻¹+t*v.2.1) i p)=
        fun t=>(F.rawTrial hrefl t).regularTrialRow (S.μ/F.scale t) S.Λ T.J i p:=
      funext fun t=>nativeHolderPath_regular_eval (m:=m) ha S T v.1 vs v.2.1 hα t hp i
    rw [eq] at H
    have zEval:(0:Y) p=0:=rfl
    fin_cases i <;> simpa [eVal p,gVal p,zEval,EvenPeriodic2.sub_apply] using H
  · intro y hy
    rcases hy with rfl|rfl
    · have E:(fun t:ℝ=>holderBoundaryRows ha (u₀ 0) (u₀+t•v.1,S.horizonAreaLeft) 0)=
        F.rawAxisDefect (Real.pi/2) 0:=
          funext fun t=>(nativeHolderPath_boundary_eval (m:=m) ha S T v.1 vs v.2.1 t).1
      have H:=hB 0
      rw [E] at H
      exact H
    · have E:(fun t:ℝ=>holderBoundaryRows ha (u₀ 0) (u₀+t•v.1,S.horizonAreaLeft) 1)=
        F.rawAxisDefect (Real.pi/2) Real.pi:=
          funext fun t=>(nativeHolderPath_boundary_eval (m:=m) ha S T v.1 vs v.2.1 t).2.1
      have H:=hB 1
      rw [E] at H
      exact H
  · have E:(fun t:ℝ=>holderBoundaryRows ha (u₀ 0) (u₀+t•v.1,S.horizonAreaLeft) 3)=
        fun t=>F.rawArea 0 t-S.horizonAreaLeft:=
          funext fun t=>(nativeHolderPath_boundary_eval (m:=m) ha S T v.1 vs v.2.1 t).2.2.2
    have H:=hB 3
    rw [E] at H
    change HasDerivAt (fun t=>F.rawArea 0 t-S.horizonAreaLeft) aRate 0 at H
    simpa only [sub_add_cancel] using H.add_const S.horizonAreaLeft
  · have E:(fun t:ℝ=>holderBoundaryRows ha (u₀ 0) (u₀+t•v.1,S.horizonAreaLeft) 2)=
        F.rawNormalization (nativeRegularFields S T).r:=
          funext fun t=>(nativeHolderPath_boundary_eval (m:=m) ha S T v.1 vs v.2.1 t).2.2.1
    have H:=hB 2
    rw [E] at H
    exact H

/-- The actual raw residual and scalar rates for a pure area border
direction; all regular rows except their fixed corner terms are zero. -/
theorem nativeHolder_smoothRawBorder_rates (v:D)(aRate:ℝ)
    (vs:∀i,ContDiff ℝ ∞ (v.1 i:OrbitPlane→ℝ))
    (hker:(fderiv ℝ (fun z:D=>holderAugmentedMap C hα ha S.Λ T.J
      (nativeHolderFields (n:=m+2) ha S T 0) (z,S.horizonAreaLeft))
      (nativeHolderFields (n:=m+2) ha S T,(S.μ⁻¹,0))) v=(0,![0,0,0,aRate])):
    let F:=nativeAffineFamily S T v.1 vs v.2.1
    let K:=fixedColumnsOfHolderCornerData S T C
    (∀p∈Exterior,
      HasDerivAt (fun t=>F.rawResidual S.μ S.Λ T.J 0 (t,p)) 0 0∧
      HasDerivAt (fun t=>F.rawResidual S.μ S.Λ T.J 2 (t,p)) 0 0∧
      HasDerivAt (fun t=>F.rawResidual S.μ S.Λ T.J 1 (t,p))
        (((F.rawTarget S.Λ T.J).slice 0).ρ p*cornerPotential K.E v.2.2 p) 0∧
      HasDerivAt (fun t=>F.rawResidual S.μ S.Λ T.J 3 (t,p))
        (cornerPotential K.G v.2.2 p) 0)∧
    (∀y,y=0∨y=Real.pi→HasDerivAt (F.rawAxisDefect (Real.pi/2) y) 0 0)∧
    HasDerivAt (F.rawArea 0) aRate 0∧
    HasDerivAt (F.rawNormalization (nativeRegularFields S T).r) 0 0:=by
  let F:=nativeAffineFamily S T v.1 vs v.2.1
  let hrefl:=nativeAffineFamily_reflected S T v.1 vs v.2.1
  let K:=fixedColumnsOfHolderCornerData S T C
  have hn0:F.AtNative S T 0:=nativeAffineFamily_atNative S T v.1 vs v.2.1
  obtain ⟨rr,hAxis,hArea,hNorm⟩:=nativeHolder_smoothPath_rates (m:=m) hα ha S T C v aRate vs hker
  -- The raw target residuals have their exact multiplicative row factors.
  have rawRates(p:OrbitPlane)(hp:p∈Exterior):
      HasDerivAt (fun t=>F.rawResidual S.μ S.Λ T.J 0 (t,p)) 0 0∧
      HasDerivAt (fun t=>F.rawResidual S.μ S.Λ T.J 2 (t,p)) 0 0∧
      HasDerivAt (fun t=>F.rawResidual S.μ S.Λ T.J 1 (t,p))
        (((F.rawTarget S.Λ T.J).slice 0).ρ p*cornerPotential K.E v.2.2 p) 0∧
      HasDerivAt (fun t=>F.rawResidual S.μ S.Λ T.J 3 (t,p))
        (cornerPotential K.G v.2.2 p) 0:=by
    let row:Fin 4→ℝ→ℝ:=fun i t=>(F.rawTrial hrefl t).regularTrialRow (S.μ/F.scale t) S.Λ T.J i p
    let ρ:ℝ→ℝ:=fun t=>((F.rawTarget S.Λ T.J).slice t).ρ p
    let w:ℝ→ℝ:=fun t=>(1/2:ℝ)*ρ t*Real.exp (-2*F.a (t,p))*(Real.sin p.2)^2
    have base(i:Fin 4):row i 0=0:=by
      dsimp only [row]
      rw [F.rawTrial_eq_native S T hn0 hrefl,hn0.scale_one,div_one]
      exact nativeRegularTrialRows_zero S T hp i
    have hs:ContDiff ℝ ∞ ρ:=(F.rawRho_smooth S.Λ T.J).comp (contDiff_id.prodMk contDiff_const)
    have ha':ContDiff ℝ ∞ (fun t:ℝ=>F.a (t,p)):=
      F.a_smooth.comp (contDiff_id.prodMk contDiff_const)
    have hw:ContDiff ℝ ∞ w:=
      ((contDiff_const.mul hs).mul (Real.contDiff_exp.comp (contDiff_const.mul ha'))).mul contDiff_const
    have dr:DifferentiableAt ℝ ρ 0:=hs.differentiable (by simp) 0
    have dw:DifferentiableAt ℝ w 0:=hw.differentiable (by simp) 0
    have h0:HasDerivAt (row 0) 0 0:=rr p hp 0
    have h1:HasDerivAt (row 1) (cornerPotential K.E v.2.2 p) 0:=rr p hp 1
    have h2:HasDerivAt (row 2) (cornerPotential K.G v.2.2 p-cornerPotential K.E v.2.2 p) 0:=rr p hp 2
    have h3:HasDerivAt (row 3) 0 0:=rr p hp 3
    have rows(t:ℝ):
        F.rawResidual S.μ S.Λ T.J 0 (t,p)=ρ t*row 0 t∧
        F.rawResidual S.μ S.Λ T.J 1 (t,p)=ρ t*row 1 t∧
        F.rawResidual S.μ S.Λ T.J 3 (t,p)=row 2 t+row 1 t∧
        F.rawResidual S.μ S.Λ T.J 2 (t,p)=w t*row 3 t:=by
      obtain ⟨r,a,b,c⟩:=(F.rawTrial hrefl t).trialTarget_rawResidual (S.μ/F.scale t) S.Λ T.J hp
      exact ⟨(F.rawResidual_trial_eq hrefl S.μ S.Λ T.J t hp 0).trans r,
        (F.rawResidual_trial_eq hrefl S.μ S.Λ T.J t hp 1).trans a,
        (F.rawResidual_trial_eq hrefl S.μ S.Λ T.J t hp 3).trans b,
        (F.rawResidual_trial_eq hrefl S.μ S.Λ T.J t hp 2).trans c⟩
    refine ⟨?_,?_,?_,?_⟩
    · rw [show (fun t=>F.rawResidual S.μ S.Λ T.J 0 (t,p))=fun t=>ρ t*row 0 t
        from funext fun t=>(rows t).1]
      have H:=dr.hasDerivAt.mul h0
      change HasDerivAt (fun t=>ρ t*row 0 t) _ 0 at H
      simpa only [base 0,zero_mul,mul_zero,add_zero] using H
    · rw [show (fun t=>F.rawResidual S.μ S.Λ T.J 2 (t,p))=fun t=>w t*row 3 t
        from funext fun t=>(rows t).2.2.2]
      have H:=dw.hasDerivAt.mul h3
      change HasDerivAt (fun t=>w t*row 3 t) _ 0 at H
      simpa only [base 3,zero_mul,mul_zero,add_zero] using H
    · rw [show (fun t=>F.rawResidual S.μ S.Λ T.J 1 (t,p))=fun t=>ρ t*row 1 t
        from funext fun t=>(rows t).2.1]
      have H:=dr.hasDerivAt.mul h1
      change HasDerivAt (fun t=>ρ t*row 1 t) _ 0 at H
      simpa only [base 1,mul_zero,zero_add,ρ] using H
    · rw [show (fun t=>F.rawResidual S.μ S.Λ T.J 3 (t,p))=fun t=>row 2 t+row 1 t
        from funext fun t=>(rows t).2.2.1]
      have H:=h2.add h1
      change HasDerivAt (fun t=>row 2 t+row 1 t) _ 0 at H
      simpa only [sub_add_cancel] using H
  exact ⟨rawRates,hAxis,hArea,hNorm⟩

/-- The fixed-column kernel theorem applies to the actual derivative
of the nonlinear augmented map on all its smooth tangent vectors. -/
theorem nativeHolderAugmentedMap_smoothTangent_kernel_all
    (hidx:HorizonIndexAtMostOne S)(hJ:T.J≠0)(v:D)
    (vs:∀i,ContDiff ℝ ∞ (v.1 i:OrbitPlane→ℝ))
    (hker:(fderiv ℝ (fun z:D=>holderAugmentedMap C hα ha S.Λ T.J
      (nativeHolderFields (n:=m+2) ha S T 0) (z,S.horizonAreaLeft))
      (nativeHolderFields (n:=m+2) ha S T,(S.μ⁻¹,0))) v=0):v=0:=by
  let F:=nativeAffineFamily S T v.1 vs v.2.1
  let hrefl:=nativeAffineFamily_reflected S T v.1 vs v.2.1
  let K:=fixedColumnsOfHolderCornerData S T C
  have hn0:F.AtNative S T 0:=nativeAffineFamily_atNative S T v.1 vs v.2.1
  have hb0:(fderiv ℝ (fun z:D=>holderAugmentedMap C hα ha S.Λ T.J
      (nativeHolderFields (n:=m+2) ha S T 0) (z,S.horizonAreaLeft))
      (nativeHolderFields (n:=m+2) ha S T,(S.μ⁻¹,0))) v=(0,![0,0,0,0]):=by
    have E:(![0,0,0,0]:Fin 4→ℝ)=0:=by
      funext i
      fin_cases i <;> rfl
    rw [E]
    exact hker
  obtain ⟨rawRates,hAxis,hArea,hNorm⟩:=nativeHolder_smoothRawBorder_rates (m:=m) hα ha S T C v 0 vs hb0
  have hx:Real.pi/2∈Icc (0:ℝ) Real.pi:=⟨by positivity,by linarith [Real.pi_pos]⟩
  obtain ⟨hb,hscale,hfields⟩:=F.fixedCorner_kernel_rates_all S T K hn0 hrefl hidx hJ v.2.2
    (fun p hp=>(rawRates p hp).1) (fun p hp=>(rawRates p hp).2.1)
    (fun p hp=>(rawRates p hp).2.2.1) (fun p hp=>(rawRates p hp).2.2.2)
    hx hAxis hArea hNorm
  have rates:=nativeAffineFamily_rates S T v.1 vs v.2.1
  have hs:S.μ*v.2.1=0:=rates.1.symm.trans hscale
  have dk:v.2.1=0:=(mul_eq_zero.mp hs).resolve_left S.μ_pos.ne'
  have uv:v.1=0:=by
    funext i
    apply zero_of_exterior
    intro p hp
    have hc:p∈closedOrbitRect2:=⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
    obtain ⟨r,a,b,w⟩:=hfields p hc
    obtain ⟨dr,da,db,dw⟩:=rates.2 p
    fin_cases i
    · exact dr.symm.trans r
    · exact da.symm.trans a
    · exact db.symm.trans b
    · exact dw.symm.trans w
  exact Prod.ext uv (Prod.ext dk (funext hb))

theorem nativeHolderAugmentedMap_smoothTangent_kernel (hn:¬IsModel S)
    (hidx:HorizonIndexAtMostOne S)(hJ:T.J≠0)(v:D)
    (vs:∀i,ContDiff ℝ ∞ (v.1 i:OrbitPlane→ℝ))
    (hker:(fderiv ℝ (fun z:D=>holderAugmentedMap C hα ha S.Λ T.J
      (nativeHolderFields (n:=m+2) ha S T 0) (z,S.horizonAreaLeft))
      (nativeHolderFields (n:=m+2) ha S T,(S.μ⁻¹,0))) v=0):v=0:=by
  by_cases hm:IsModel S
  · exact (hn hm).elim
  · exact nativeHolderAugmentedMap_smoothTangent_kernel_all hα ha S T C hidx hJ v vs hker

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
