/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalRegularJetBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedCylinderLapseJets
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedSpatialSubstaticLimit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedCylinderAreaLower
import all TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedCylinderLapseJets
import Mathlib.Tactic

/-! Actual pointed smooth extraction for the original fixed-spin
class: all four derivative caps and positive floors are discharged.
The literal scalar/substatic equations and genuine area lower bound
are retained in the certified translated limit. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem principal_translated_regular_jet_bound (S:Space)(T:GlobalTwist S)
    (c:ℝ)(i:Fin 4)(hi:i≠0)(m:ℕ){C:ℝ}
    (H:∀p∈closedOrbitRect2,∀k≤m,
      let x:=microscopicEuclidean (S.μ*p.1,p.2)
      ‖iteratedFDeriv ℝ k (physicalTargetScalar S S.a) x‖≤C∧
      ‖iteratedFDeriv ℝ k (physicalTargetScalar S (nativeRegularFields S T).W) x‖≤C∧
      ‖iteratedFDeriv ℝ k (physicalTargetScalar S S.v₀) x‖≤C)
    (k:ℕ)(hk:k≤m)(z:E₂)(hx:z 0+c∈Icc 0 (S.μ*Real.pi))(hy:z 1∈Icc 0 Real.pi):
    ‖iteratedFDeriv ℝ k (translatedCylinderProfile S T c i) z‖≤C:=by
  let p:=translatedCylinderPoint S c z
  have hp:p∈closedOrbitRect2:=by
    rw [show p=((z 0+c)/S.μ,z 1) from translatedCylinderPoint_eq S c z]
    exact ⟨⟨div_nonneg hx.1 S.μ_pos.le,(div_le_iff₀ S.μ_pos).2 (by simpa only [mul_comm] using hx.2)⟩,hy⟩
  have Hx:z+microscopicEuclidean (c,0)=microscopicEuclidean (S.μ*p.1,p.2):=
    (physicalTargetPoint_eq_iff S _ _).mp rfl
  have h:=H p hp k hk
  fin_cases i
  · exact False.elim (hi rfl)
  · change ‖iteratedFDeriv ℝ k (fun w=>physicalTargetScalar S S.v₀ (w+microscopicEuclidean (c,0))) z‖≤C
    rw [iteratedFDeriv_comp_add_right,Hx]
    exact h.2.2
  · change ‖iteratedFDeriv ℝ k (fun w=>physicalTargetScalar S S.a (w+microscopicEuclidean (c,0))) z‖≤C
    rw [iteratedFDeriv_comp_add_right,Hx]
    exact h.1
  · change ‖iteratedFDeriv ℝ k (fun w=>physicalTargetScalar S (nativeRegularFields S T).W (w+microscopicEuclidean (c,0))) z‖≤C
    rw [iteratedFDeriv_comp_add_right,Hx]
    exact h.2.1

theorem fixedSpin_translatedCylinder_derivative_caps {Λ J A δ η:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hη:0<η)(hηπ:η≤Real.pi)
    (S:ℕ→Space)(T:(n:ℕ)→GlobalTwist (S n))(c:ℕ→ℝ)
    (hS:∀n,(S n).Λ=Λ)(hT:∀n,(T n).J=J)
    (hAl:∀n,(S n).horizonAreaLeft≤A)(hAr:∀n,(S n).horizonAreaRight≤A)
    (hleft:Tendsto c atTop atTop)
    (hright:Tendsto (fun n=>(S n).μ*Real.pi-c n) atTop atTop):
    ∀(i:Fin 4)(m:ℕ)(K:Set E₂),IsCompact K→K⊆nativeCornerStrip (-η) (Real.pi+η)→
      ∃M≥0,∀ᶠ n in atTop,∀k≤m,∀z∈K,
        ‖iteratedFDeriv ℝ k (translatedCylinderProfile (S n) (T n) (c n) i) z‖≤M:=by
  intro i m K hK hKU
  by_cases hi:i=0
  · subst i
    exact translatedCylinder_lapse_profile_derivative_cap hΛ hJ hδ hδπ hη hηπ S T c
      hS hT hAl hAr hleft hright m K hK hKU
  obtain ⟨B,hB,HB⟩:=translatedCompact_horizontal_bound hK
  obtain ⟨C,hC,HC⟩:=fixedSpin_physical_regular_all_jets (A:=A) hΛ hJ hδ hδπ m
  refine ⟨C,hC,?_⟩
  filter_upwards [hleft.eventually (eventually_ge_atTop B),hright.eventually (eventually_ge_atTop B)] with n hn hn'
  have Hp(k:ℕ)(hk:k≤m)(z:E₂)(hx:z 0∈Icc (-B) B)(hy:z 1∈Icc 0 Real.pi):
      ‖iteratedFDeriv ℝ k (translatedCylinderProfile (S n) (T n) (c n) i) z‖≤C:=
    principal_translated_regular_jet_bound (S n) (T n) (c n) i hi m
      (HC (S n) (T n) (hS n) (hT n) (hAl n) (hAr n)) k hk z
      ⟨by linarith only [hx.1,hn],by linarith only [hx.2,hn']⟩ hy
  intro k hk z hz
  have hZ:=HB z hz
  have hY:=hKU hz
  have hR:=translatedCylinderProfile_jet_reflect (S n) (T n) (c n) i k z
  by_cases h:z 1<0
  · rw [←hR.1]
    exact Hp k hk (microscopicEuclidean (z 0,-z 1)) hZ
      ⟨by change 0≤ -z 1;linarith,by change -z 1≤Real.pi;linarith [hY.1]⟩
  by_cases h':Real.pi<z 1
  · rw [←hR.2]
    exact Hp k hk (microscopicEuclidean (z 0,2*Real.pi-z 1)) hZ
      ⟨by change 0≤2*Real.pi-z 1;linarith [hY.2],by change 2*Real.pi-z 1≤Real.pi;linarith⟩
  exact Hp k hk z hZ ⟨le_of_not_gt h,le_of_not_gt h'⟩

/-- Actual certificate for one pointed limit of the original sequence.
All statements refer to the same v and subsequence, never to an
independently chosen limiting profile. -/
structure ActualTranslatedCylinderLimitData (η Λ J a0:ℝ)
    (S:ℕ→Space)(T:(n:ℕ)→GlobalTwist (S n))(c:ℕ→ℝ)(ψ:ℕ→ℕ)(v:Fin 4→E₂→ℝ):Prop where
  smooth:∀i,ContDiffOn ℝ ∞ (v i) (nativeCornerStrip (-η) (Real.pi+η))
  convergence:∀i (K:Set E₂),IsCompact K→K⊆nativeCornerStrip (-η) (Real.pi+η)→
        TendstoUniformlyOn (fun n=>translatedCylinderProfile (S (ψ n)) (T (ψ n)) (c (ψ n)) i)
          (v i) atTop K∧
        ∀k:ℕ,TendstoUniformlyOn
          (fun n=>iteratedFDeriv ℝ k (translatedCylinderProfile (S (ψ n)) (T (ψ n)) (c (ψ n)) i))
          (iteratedFDeriv ℝ k (v i)) atTop K
  center_normalized:v 0 (microscopicEuclidean (0,Real.pi/2))=1
  positive_floors:∀K:Set E₂,IsCompact K→K⊆translatedCylinderPrincipal→
        ∃m>0,∀z∈K,m≤v 0 z∧m≤v 1 z
  reflected:∀i x y,microscopicEuclidean (x,y)∈nativeCornerStrip (-η) (Real.pi+η)→
        (microscopicEuclidean (x,-y)∈nativeCornerStrip (-η) (Real.pi+η)→
          v i (microscopicEuclidean (x,-y))=v i (microscopicEuclidean (x,y)))∧
        (microscopicEuclidean (x,2*Real.pi-y)∈nativeCornerStrip (-η) (Real.pi+η)→
          v i (microscopicEuclidean (x,2*Real.pi-y))=v i (microscopicEuclidean (x,y)))
  strut_free:∀x:ℝ,v 1 (microscopicEuclidean (x,0))=Real.exp (v 2 (microscopicEuclidean (x,0)))∧
        v 1 (microscopicEuclidean (x,Real.pi))=Real.exp (v 2 (microscopicEuclidean (x,Real.pi)))
  twist_smooth:ContDiffOn ℝ ∞ (translatedCylinderTwist J v) (nativeCornerStrip (-η) (Real.pi+η))
  twist_convergence:∀z∈nativeCornerStrip (-η) (Real.pi+η),
        Tendsto (fun n=>(T (ψ n)).Y (translatedCylinderPoint (S (ψ n)) (c (ψ n)) z))
          atTop (𝓝 (translatedCylinderTwist J v z))
  twist_axes:∀x:ℝ,translatedCylinderTwist J v (microscopicEuclidean (x,0))= -4*J ∧
        translatedCylinderTwist J v (microscopicEuclidean (x,Real.pi))=4*J
  scalar_equations:∀z∈nativeCornerStrip 0 Real.pi,0<translatedCylinderRho v z∧
      translatedScalarSystemAt Λ (translatedCylinderRho v) (translatedCylinderP v) (translatedCylinderQ v)
        (translatedCylinderTwist J v) z
  substatic_equations:∀z∈nativeCornerStrip 0 Real.pi,
      physicalSubstaticSystemAt (v 2) (v 0) (translatedCylinderAxial v) (translatedCylinderTwist J v) z
  area_lower:a0/(2*Real.pi)≤finiteAreaDistance 1 (translatedCylinderComparisonFields J v) infiniteAreaStrip (0,0) (0,Real.pi)

theorem fixedSpin_exists_translatedCylinder_full_limit {Λ J a0 A δ η:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0)
    (S:ℕ→Space)(T:(n:ℕ)→GlobalTwist (S n))(c:ℕ→ℝ)
    (hc:∀n,c n∈Ioo 0 ((S n).μ*Real.pi))
    (hleft:Tendsto c atTop atTop)
    (hright:Tendsto (fun n=>(S n).μ*Real.pi-c n) atTop atTop)
    (hS:∀n,(S n).Λ=Λ)(hT:∀n,(T n).J=J)
    (hArea:∀n,a0≤(S n).horizonAreaLeft∧a0≤(S n).horizonAreaRight)
    (hAl:∀n,(S n).horizonAreaLeft≤A)(hAr:∀n,(S n).horizonAreaRight≤A):
    ∃ψ:ℕ→ℕ,StrictMono ψ∧∃v:Fin 4→E₂→ℝ,ActualTranslatedCylinderLimitData η Λ J a0 S T c ψ v:=by
  have hcap:=fixedSpin_translatedCylinder_derivative_caps hΛ hJ hδ hδπ hη hηπ S T c
    hS hT hAl hAr hleft hright
  have hfloor:=translatedCylinder_profile_positive_floors hΛ hJ hδ hδπ S T c hS hT hAl hAr hleft hright
  obtain ⟨ψ,hψ,v,hv,hconv,hnorm,hf,hreflect,haxis,hYs,hYc,hYa⟩:=
    exists_translatedCylinder_smooth_limit hη S T c hc hleft hright hT hcap hfloor
  have hPU:translatedCylinderPrincipal⊆nativeCornerStrip (-η) (Real.pi+η):=by
    intro z hz
    change 0≤z 1∧z 1≤Real.pi at hz
    exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
  refine ⟨ψ,hψ,v,⟨hv,hconv,hnorm,hf,hreflect,haxis,hYs,hYc,hYa,?_,?_,?_⟩⟩
  · exact translatedCylinder_limit_scalar_equations hη S T c hc hleft hright hS hT ψ hψ v hv hconv hf
  · exact translatedCylinder_limit_substatic_equations hη S T c hc hleft hright hT ψ hψ v hv hconv hf
  · exact translatedCylinder_infiniteAreaDistance_lower (J:=J) hη ha0 S T c hleft hright hArea ψ hψ v hv
      (fun i K hK hk=>(hconv i K hK (hk.trans hPU)).1) hf

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
