/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderSmoothTangentKernel
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderBranchTangent
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderAreaDerivative
import Mathlib.Tactic

/-! # First law of the actual area-parameter tangent

A pure unit area border on the smooth tangent gives the genuine
linearized fixed-spin equations by eliminating the corner sources.
The first law then computes the opposite horizon's area derivative.
This computation applies to the actual implicitly parametrized
curve when its field tangent has the stated smoothness. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 700000
open Set Filter Complex
open scoped NNReal ContDiff Topology BigOperators Matrix Interval
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}
local notation "X" => EvenPeriodic2 (m+2) α
local notation "Y" => EvenPeriodic2 m α
local notation "D" => ((Fin 4→X)×(ℝ×(Fin 3→ℝ)))

variable (hα:0<α)(ha:α≤1)(S:Space)(T:GlobalTwist S)
  (C:(j:Fin 3)→HolderCornerFixedData (nativeRegularFields S T) S.μ j.succ)

/-- Unit change of the left area, with the actual fixed-spin map and
its smooth affine tangent, forces the opposite area slope. -/
theorem nativeHolderAugmentedMap_firstLawTangent (v:D)
    (vs:∀i,ContDiff ℝ ∞ (v.1 i:OrbitPlane→ℝ))
    (hborder:(fderiv ℝ (fun z:D=>holderAugmentedMap C hα ha S.Λ T.J
      (nativeHolderFields (n:=m+2) ha S T 0) (z,S.horizonAreaLeft))
      (nativeHolderFields (n:=m+2) ha S T,(S.μ⁻¹,0))) v=areaBorderDirection (m:=m) (α:=α)):
    v.2.2=0∧
    HasDerivAt (fun t:ℝ=>holderHorizonArea ha Real.pi
      (nativeHolderFields (n:=m+2) ha S T 1+t•v.1 1)
      (nativeHolderFields (n:=m+2) ha S T 2+t•v.1 2))
      (-surfaceGravityProfile S (0,0)/surfaceGravityProfile S (Real.pi,0)) 0:=by
  let F:=nativeAffineFamily S T v.1 vs v.2.1
  let hrefl:=nativeAffineFamily_reflected S T v.1 vs v.2.1
  let K:=fixedColumnsOfHolderCornerData S T C
  have hn0:F.AtNative S T 0:=nativeAffineFamily_atNative S T v.1 vs v.2.1
  obtain ⟨rawRates,hAxis,hArea,_⟩:=nativeHolder_smoothRawBorder_rates (m:=m) hα ha S T C v 1 vs hborder
  have ff:∀(i:Fin 3)(p:OrbitPlane),p∈Exterior→
      (F.rawTrial hrefl 0).constraintForcing S.μ (K.E i) (K.G i) p=
      dbarConformal S.μ (fun q=>I*(K.f i q:ℂ)) p:=by
    rw [F.rawTrial_eq_native S T hn0 hrefl]
    exact K.forcing
  obtain ⟨hb,hraw,hC⟩:=F.linearizedCornerAugmentation_of_forcing hrefl S.μ_pos
    S.Λ T.J 0 hn0.scale_one (F.rawTarget_atNative_base S T hn0)
    K.f K.E K.G K.f_smooth K.values ff v.2.2
    (fun p hp=>(rawRates p hp).1) (fun p hp=>(rawRates p hp).2.1)
    (fun p hp=>(rawRates p hp).2.2.1) (fun p hp=>(rawRates p hp).2.2.2)
  have hc:∀x∈Ioo (0:ℝ) Real.pi,∀y,y=0∨y=Real.pi→
      HasDerivAt (fun s=>((F.rawTrial hrefl s).regularConstraint (S.μ/F.scale s) T.J (x,y)).im) 0 0:=by
    intro x hx y hy
    have hy':y∈Icc (0:ℝ) Real.pi:=by rcases hy with rfl|rfl <;> simp [Real.pi_pos.le]
    have H:=hC (x,y) ⟨Ioo_subset_Icc_self hx,hy'⟩
    have d:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 H
    change HasDerivAt (fun s=>((F.rawTrial hrefl s).regularConstraint (S.μ/F.scale s) T.J (x,y)).im)
      (Complex.imCLM 0) 0 at d
    rw [map_zero] at d
    exact d
  have E:∀p∈Exterior,EquationsAt S.μ ((F.regularVariation 0).fields (actualTargetBackground S T)) p:=
    fun p hp=>F.atNative_covariantEquations S T hn0 hp
      (F.physicalResidualRateZero_of_raw S.μ S.Λ T.J hp hn0.scale_one (F.rawTarget_atNative_base S T hn0) (hraw p hp))
  have hx:Real.pi/2∈Icc (0:ℝ) Real.pi:=⟨by positivity,by linarith [Real.pi_pos]⟩
  have AX:=F.nativeAxis_rate_from_scalar_rows S T hn0 hrefl hx hc hAxis
  have law:=nativeFixedSpin_firstLaw S T (F.regularVariation 0) E AX
  have aL:horizonAreaDifferential S (F.regularVariation 0) 0=1:=
    (F.nativeArea_rate S T hn0 hrefl (Or.inl rfl)).unique hArea
  have aR:horizonAreaDifferential S (F.regularVariation 0) Real.pi=
      -surfaceGravityProfile S (0,0)/surfaceGravityProfile S (Real.pi,0):=by
    rw [aL,mul_one] at law
    apply (eq_div_iff (surfaceGravityProfile_pos S (Real.pi,0)).ne').2
    linarith only [law]
  have hAR:=F.nativeArea_rate S T hn0 hrefl (Or.inr rfl)
  rw [aR] at hAR
  have eq:(fun t=>holderHorizonArea ha Real.pi
      (nativeHolderFields (n:=m+2) ha S T 1+t•v.1 1)
      (nativeHolderFields (n:=m+2) ha S T 2+t•v.1 2))=F.rawArea Real.pi:=by
    funext t
    rw [holderHorizonArea_apply]
    unfold JointRegularFamily.rawArea
    congr 2
  rw [←eq] at hAR
  exact ⟨funext hb,hAR⟩

/-- The same derivative on the actual area-parametrized zero curve.
Its tangent smoothness is explicit, pending the separate genuine
finite-regularity bootstrap. -/
theorem nativeHolderBranch_firstLaw (ψ:ℝ→D)
    (hψ:ContDiffAt ℝ ∞ ψ S.horizonAreaLeft)
    (he:ψ S.horizonAreaLeft=(nativeHolderFields (n:=m+2) ha S T,(S.μ⁻¹,0)))
    (hzero:∀ᶠ a in 𝓝 S.horizonAreaLeft, holderAugmentedMap C hα ha S.Λ T.J
      (nativeHolderFields (n:=m+2) ha S T 0) (ψ a,a)=0)
    (vs:∀i,ContDiff ℝ ∞ ((deriv ψ S.horizonAreaLeft).1 i:OrbitPlane→ℝ)):
    (deriv ψ S.horizonAreaLeft).2.2=0∧
    HasDerivAt (fun t=>holderHorizonArea ha Real.pi ((ψ t).1 1) ((ψ t).1 2))
      (-surfaceGravityProfile S (0,0)/surfaceGravityProfile S (Real.pi,0)) S.horizonAreaLeft:=by
  let u₀:=nativeHolderFields (n:=m+2) ha S T
  let z₀:D:=(u₀,(S.μ⁻¹,0))
  let a₀:=S.horizonAreaLeft
  let v:D:=deriv ψ a₀
  have hR(p:OrbitPlane):u₀ 0 p=(nativeRegularFields S T).r p:=
    (nativeHolderFields_values (n:=m+2) ha S T p).1
  have hA(p:OrbitPlane):u₀ 1 p=(nativeRegularFields S T).a p:=
    (nativeHolderFields_values (n:=m+2) ha S T p).2.1
  have hu:∀j,(z₀.1,z₀.2.1)∈holderCornerDomain (m:=m) (C j) ha:=
    fun j=>holderCornerDomain_background (m:=m) (C j) ha hR hA rfl
  have hB:=holderUnknownMap_branch_tangent (m:=m) C hα ha S.Λ T.J (u₀ 0)
    z₀ a₀ ψ hψ he hu hzero
  obtain ⟨hb,hLaw⟩:=nativeHolderAugmentedMap_firstLawTangent (m:=m) hα ha S T C v vs hB
  have dψ:HasDerivAt ψ v a₀:=(hψ.differentiableAt (by simp)).hasDerivAt
  have da(i:Fin 4):HasDerivAt (fun t=>(ψ t).1 i) (v.1 i) a₀:=by
    let L:D→L[ℝ]X:=(ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin 4→X) (ℝ×(Fin 3→ℝ)))
    exact L.hasFDerivAt.comp_hasDerivAt a₀ dψ
  have hl (i:Fin 4):HasDerivAt (fun t:ℝ=>u₀ i+t•v.1 i) (v.1 i) 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (v.1 i)).const_add (u₀ i)
  have dActual:=holderHorizonArea_hasDerivAt (n:=m+2) ha Real.pi
    (fun t=>(ψ t).1 1) (fun t=>(ψ t).1 2) (v.1 1) (v.1 2) (da 1) (da 2)
  have dAffine:=holderHorizonArea_hasDerivAt (n:=m+2) ha Real.pi
    (fun t:ℝ=>u₀ 1+t•v.1 1) (fun t:ℝ=>u₀ 2+t•v.1 2) (v.1 1) (v.1 2) (hl 1) (hl 2)
  have dh:2*Real.pi*∫y in (0:ℝ)..Real.pi,
      Real.sin y*Real.exp (u₀ 1 (Real.pi,y)+u₀ 2 (Real.pi,y))*(v.1 1 (Real.pi,y)+v.1 2 (Real.pi,y))=
        -surfaceGravityProfile S (0,0)/surfaceGravityProfile S (Real.pi,0):=by
    simpa only [zero_smul,add_zero] using dAffine.unique hLaw
  change HasDerivAt (fun t=>holderHorizonArea ha Real.pi ((ψ t).1 1) ((ψ t).1 2)) _ a₀ at dActual
  rw [show ψ a₀=z₀ from he] at dActual
  change HasDerivAt (fun t=>holderHorizonArea ha Real.pi ((ψ t).1 1) ((ψ t).1 2))
    (2*Real.pi*∫y in (0:ℝ)..Real.pi,
      Real.sin y*Real.exp (u₀ 1 (Real.pi,y)+u₀ 2 (Real.pi,y))*(v.1 1 (Real.pi,y)+v.1 2 (Real.pi,y))) a₀ at dActual
  rw [dh] at dActual
  exact ⟨hb,dActual⟩

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
