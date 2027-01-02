/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedSpatialSubstatic
import all TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedCylinderSmoothLimit
import Mathlib.Tactic

/-! Pointwise continuity of the literal physical substatic
coefficients at principal points of the actual translated
smooth limit. Every denominator has the true positive lapse
or axial radius there. No geometric extension is asserted. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace PhysicalScalarJetsAt

variable {σn un vn yn:ℕ→E₂→ℝ}{σ u v Y:E₂→ℝ}{z:E₂}

private theorem substaticGamma_limit (hσ:PhysicalScalarJetsAt σn σ z)(k i j:Fin 2):
    Tendsto (fun n=>physicalSubstaticGamma (σn n) z k i j) atTop
      (𝓝 (physicalSubstaticGamma σ z k i j)):=by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [physicalSubstaticGamma,conformalSymbols] <;>
    first | exact hσ.first 0 | exact hσ.first 1

theorem substaticHess_limit (hσ:PhysicalScalarJetsAt σn σ z)(hu:PhysicalScalarJetsAt un u z)(i j:Fin 2):
    Tendsto (fun n=>physicalSubstaticHess (σn n) (un n) z i j) atTop
      (𝓝 (physicalSubstaticHess σ u z i j)):=by
  simp only [physicalSubstaticHess,Fin.sum_univ_two]
  exact (hu.second i j).sub (((substaticGamma_limit hσ 0 i j).mul (hu.first 0)).add
    ((substaticGamma_limit hσ 1 i j).mul (hu.first 1)))

private theorem substaticExp_limit (hσ:PhysicalScalarJetsAt σn σ z):
    Tendsto (fun n=>Real.exp (2*σn n z)) atTop (𝓝 (Real.exp (2*σ z))):=
  Real.continuous_exp.continuousAt.tendsto.comp (hσ.value.const_mul 2)

private theorem substaticTrace_limit (hσ:PhysicalScalarJetsAt σn σ z)(hu:PhysicalScalarJetsAt un u z):
    Tendsto (fun n=>physicalSubstaticTrace (σn n) (un n) z) atTop
      (𝓝 (physicalSubstaticTrace σ u z)):=by
  unfold physicalSubstaticTrace
  exact hu.lap_limit.div (substaticExp_limit hσ) (Real.exp_ne_zero _)

private theorem substaticDot_limit (hσ:PhysicalScalarJetsAt σn σ z)(hu:PhysicalScalarJetsAt un u z)
    (hv:PhysicalScalarJetsAt vn v z):
    Tendsto (fun n=>physicalSubstaticDot (σn n) (un n) (vn n) z) atTop
      (𝓝 (physicalSubstaticDot σ u v z)):=by
  unfold physicalSubstaticDot
  exact (hu.dot_limit hv).div (substaticExp_limit hσ) (Real.exp_ne_zero _)

private theorem substaticMetric_limit (hσ:PhysicalScalarJetsAt σn σ z)(i j:Fin 2):
    Tendsto (fun n=>physicalSubstaticMetric (σn n) z i j) atTop
      (𝓝 (physicalSubstaticMetric σ z i j)):=by
  by_cases h:i=j
  · simpa only [physicalSubstaticMetric,h,ite_true] using substaticExp_limit hσ
  · simp only [physicalSubstaticMetric,h,ite_false]
    exact tendsto_const_nhds

private theorem substaticRicci_limit (hσ:PhysicalScalarJetsAt σn σ z)(i j:Fin 2):
    Tendsto (fun n=>physicalSubstaticRicci (σn n) z i j) atTop
      (𝓝 (physicalSubstaticRicci σ z i j)):=by
  by_cases h:i=j
  · simpa only [physicalSubstaticRicci,h,ite_true] using hσ.lap_limit.neg
  · simp only [physicalSubstaticRicci,h,ite_false]
    exact tendsto_const_nhds

private theorem substaticLapseRatio_limit (hσ:PhysicalScalarJetsAt σn σ z)
    (hu:PhysicalScalarJetsAt un u z)(hv:PhysicalScalarJetsAt vn v z)(hU:u z≠0)(hV:v z≠0):
    Tendsto (fun n=>physicalSubstaticLapseRatio (σn n) (un n) (vn n) z) atTop
      (𝓝 (physicalSubstaticLapseRatio σ u v z)):=by
  unfold physicalSubstaticLapseRatio
  exact ((substaticTrace_limit hσ hu).div hu.value hU).add
    ((substaticDot_limit hσ hu hv).div (hu.value.mul hv.value) (mul_ne_zero hU hV))

theorem substaticBase_limit (hσ:PhysicalScalarJetsAt σn σ z)
    (hu:PhysicalScalarJetsAt un u z)(hv:PhysicalScalarJetsAt vn v z)(hU:u z≠0)(hV:v z≠0)(i j:Fin 2):
    Tendsto (fun n=>physicalSubstaticBase (σn n) (un n) (vn n) z i j) atTop
      (𝓝 (physicalSubstaticBase σ u v z i j)):=by
  unfold physicalSubstaticBase
  exact (((substaticRicci_limit hσ i j).sub ((substaticHess_limit hσ hv i j).div hv.value hV)).sub
    ((substaticHess_limit hσ hu i j).div hu.value hU)).add
      ((substaticLapseRatio_limit hσ hu hv hU hV).mul (substaticMetric_limit hσ i j))

theorem substaticAngular_limit (hσ:PhysicalScalarJetsAt σn σ z)
    (hu:PhysicalScalarJetsAt un u z)(hv:PhysicalScalarJetsAt vn v z)(hU:u z≠0)(hV:v z≠0):
    Tendsto (fun n=>physicalSubstaticAngular (σn n) (un n) (vn n) z) atTop
      (𝓝 (physicalSubstaticAngular σ u v z)):=by
  unfold physicalSubstaticAngular
  have H:=(((substaticTrace_limit hσ hv).div hv.value hV).neg.sub
    ((substaticDot_limit hσ hu hv).div (hu.value.mul hv.value) (mul_ne_zero hU hV))).add
    (substaticLapseRatio_limit hσ hu hv hU hV)
  simpa only [neg_div,Pi.div_apply] using H

theorem substaticTwistB_limit (hv:PhysicalScalarJetsAt vn v z)(hY:PhysicalScalarJetsAt yn Y z)
    (hV:v z≠0)(i:Fin 2):
    Tendsto (fun n=>physicalSubstaticTwistB (vn n) (yn n) z i) atTop
      (𝓝 (physicalSubstaticTwistB v Y z i)):=by
  unfold physicalSubstaticTwistB
  exact (hY.first i).div ((hv.value.pow 2).const_mul 2) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hV))

theorem substaticTwistSq_limit (hσ:PhysicalScalarJetsAt σn σ z)
    (hv:PhysicalScalarJetsAt vn v z)(hY:PhysicalScalarJetsAt yn Y z)(hV:v z≠0):
    Tendsto (fun n=>physicalSubstaticTwistSq (σn n) (vn n) (yn n) z) atTop
      (𝓝 (physicalSubstaticTwistSq σ v Y z)):=by
  simp only [physicalSubstaticTwistSq,Fin.sum_univ_two]
  exact (((substaticTwistB_limit hv hY hV 0).pow 2).add ((substaticTwistB_limit hv hY hV 1).pow 2)).div
    (substaticExp_limit hσ) (Real.exp_ne_zero _)

end PhysicalScalarJetsAt

/-- Closure of the actual base and normalized angular component
identities under the literal positive local two-jet limit. -/
theorem physicalSubstaticSystemAt_of_jetLimit
    {σn un vn yn:ℕ→E₂→ℝ}{σ u v Y:E₂→ℝ}{z:E₂}
    (hσ:PhysicalScalarJetsAt σn σ z)(hu:PhysicalScalarJetsAt un u z)
    (hv:PhysicalScalarJetsAt vn v z)(hY:PhysicalScalarJetsAt yn Y z)
    (hU:0<u z)(hV:0<v z)
    (hEq:∀ᶠ n in atTop,physicalSubstaticSystemAt (σn n) (un n) (vn n) (yn n) z):
    physicalSubstaticSystemAt σ u v Y z:=by
  constructor
  · intro i j
    have R:=((hv.substaticTwistB_limit hY hV.ne' i).const_mul 2).mul (hv.substaticTwistB_limit hY hV.ne' j)
    exact tendsto_nhds_unique (hσ.substaticBase_limit hu hv hU.ne' hV.ne' i j)
      (R.congr' (hEq.mono fun _ h=>(h.1 i j).symm))
  · have R:=(hσ.substaticTwistSq_limit hv hY hV.ne').const_mul 4
    exact tendsto_nhds_unique (hσ.substaticAngular_limit hu hv hU.ne' hV.ne')
      (R.congr' (hEq.mono fun _ h=>h.2.symm))

theorem translatedCylinderSubstatic_fields_actual (S:Space)(T:GlobalTwist S)(c:ℝ):
    (translatedCylinderProfile S T c 2)=translatedSpatialPull S c 1 S.a∧
    (translatedCylinderProfile S T c 0)=translatedSpatialPull S c (translatedCylinderLapseScale S c) S.U∧
    translatedCylinderAxial (translatedCylinderProfile S T c)=translatedSpatialPull S c 1 S.V∧
    translatedCylinderTwist T.J (translatedCylinderProfile S T c)=translatedSpatialPull S c 1 T.Y:=by
  refine ⟨?_,?_,?_,?_⟩
  · funext z
    change S.a (translatedCylinderPoint S c z)=1*S.a (translatedCylinderPoint S c z)
    ring
  · funext z
    change S.U (translatedCylinderPoint S c z)/
      S.U (translatedCylinderPoint S c (microscopicEuclidean (0,Real.pi/2)))=
      (S.U (translatedCylinderPoint S c (microscopicEuclidean (0,Real.pi/2))))⁻¹*
        S.U (translatedCylinderPoint S c z)
    ring
  · funext z
    rw [translatedCylinderAxial_actual]
    change S.V (translatedCylinderPoint S c z)=1*S.V (translatedCylinderPoint S c z)
    ring
  · funext z
    rw [←translatedCylinderTwist_actual]
    change T.Y (translatedCylinderPoint S c z)=1*T.Y (translatedCylinderPoint S c z)
    ring

/-- Actual local substatic identities on the translated profiles
from the same original physical geometry. -/
theorem translatedCylinder_substatic_system (S:Space)(T:GlobalTwist S){c:ℝ}
    (hc:c∈Ioo 0 (S.μ*Real.pi))(z:E₂)(hz:translatedCylinderPoint S c z∈Exterior):
    physicalSubstaticSystemAt (translatedCylinderProfile S T c 2) (translatedCylinderProfile S T c 0)
      (translatedCylinderAxial (translatedCylinderProfile S T c))
      (translatedCylinderTwist T.J (translatedCylinderProfile S T c)) z:=by
  obtain ⟨hσ,hU,hV,hY⟩:=translatedCylinderSubstatic_fields_actual S T c
  rw [hσ,hU,hV,hY]
  exact translatedSpatialSubstatic_system S T c _ (translatedCylinderLapseScale_pos S hc).ne' z hz

/-- The actual substatic base and normalized angular coefficients
of a pointed smooth translated limit obey their exact identities
throughout the principal open strip. All input compactness and
positive floors are precisely those in the prior extraction. -/
theorem translatedCylinder_limit_substatic_equations {η J:ℝ}(hη:0<η)
    (S:ℕ→Space)(T:(n:ℕ)→GlobalTwist (S n))(c:ℕ→ℝ)
    (hc:∀n,c n∈Ioo 0 ((S n).μ*Real.pi))
    (hleft:Tendsto c atTop atTop)
    (hright:Tendsto (fun n=>(S n).μ*Real.pi-c n) atTop atTop)
    (hJ:∀n,(T n).J=J)
    (ψ:ℕ→ℕ)(hψ:StrictMono ψ)(v:Fin 4→E₂→ℝ)
    (hv:∀i,ContDiffOn ℝ ∞ (v i) (nativeCornerStrip (-η) (Real.pi+η)))
    (hconv:∀i (K:Set E₂),IsCompact K→K⊆nativeCornerStrip (-η) (Real.pi+η)→
        TendstoUniformlyOn (fun n=>translatedCylinderProfile (S (ψ n)) (T (ψ n)) (c (ψ n)) i)
          (v i) atTop K∧
        ∀k:ℕ,TendstoUniformlyOn
          (fun n=>iteratedFDeriv ℝ k (translatedCylinderProfile (S (ψ n)) (T (ψ n)) (c (ψ n)) i))
          (iteratedFDeriv ℝ k (v i)) atTop K)
    (hfloor:∀K:Set E₂,IsCompact K→K⊆translatedCylinderPrincipal→
        ∃m>0,∀z∈K,m≤v 0 z∧m≤v 1 z):
    ∀z∈nativeCornerStrip 0 Real.pi,
      physicalSubstaticSystemAt (v 2) (v 0) (translatedCylinderAxial v) (translatedCylinderTwist J v) z:=by
  intro z hz
  have hz':z∈nativeCornerStrip (-η) (Real.pi+η):=⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hzP:z∈translatedCylinderPrincipal:=⟨hz.1.le,hz.2.le⟩
  obtain ⟨m,hm,hmz⟩:=hfloor {z} isCompact_singleton (singleton_subset_iff.mpr hzP)
  have hu0:0<v 0 z:=hm.trans_le (hmz z (mem_singleton z)).1
  have hv0:0<v 1 z:=hm.trans_le (hmz z (mem_singleton z)).2
  have hax:0<translatedCylinderAxial v z:=mul_pos hv0 (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)
  let a(n:ℕ):Fin 4→E₂→ℝ:=translatedCylinderProfile (S (ψ n)) (T (ψ n)) (c (ψ n))
  have G(i:Fin 4):PhysicalScalarJetsAt (fun n=>a n i) (v i) z:=by
    have H:=hconv i {z} isCompact_singleton (singleton_subset_iff.mpr hz')
    exact PhysicalScalarJetsAt.of_iterated (fun n=>(translatedCylinderProfile_smooth _ _ _ i).contDiffAt)
      ((hv i).contDiffAt ((nativeCornerStrip_open _ _).mem_nhds hz'))
      (H.1.tendsto_at (mem_singleton z)) (fun k=>(H.2 k).tendsto_at (mem_singleton z))
  have hy:ContDiff ℝ ∞ (fun z:E₂=>z 1):=(EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff
  have HV:PhysicalScalarJetsAt (fun n=>translatedCylinderAxial (a n)) (translatedCylinderAxial v) z:=
    (G 1).mul (PhysicalScalarJetsAt.fixed hy.sin.contDiffAt)
  have Htw1:ContDiff ℝ ∞ (fun z:E₂=>referenceTwist J (euclideanPlane z)):=
    (referenceTwist_smooth J).comp euclideanPlane.contDiff
  have Htw2:ContDiff ℝ ∞ (fun z:E₂=>Real.sin (z 1)^4):=hy.sin.pow 4
  have HY:PhysicalScalarJetsAt (fun n=>translatedCylinderTwist J (a n)) (translatedCylinderTwist J v) z:=
    (PhysicalScalarJetsAt.fixed Htw1.contDiffAt).add ((PhysicalScalarJetsAt.fixed Htw2.contDiffAt).mul (G 3))
  apply physicalSubstaticSystemAt_of_jetLimit (G 2) (G 0) HV HY hu0 hax
  have hL:∀ᶠ n in atTop,-z 0<c (ψ n):=(hleft.comp hψ.tendsto_atTop).eventually (eventually_gt_atTop _)
  have hR:∀ᶠ n in atTop,z 0<(S (ψ n)).μ*Real.pi-c (ψ n):=
    (hright.comp hψ.tendsto_atTop).eventually (eventually_gt_atTop _)
  filter_upwards [hL,hR] with n hnL hnR
  have hE:translatedCylinderPoint (S (ψ n)) (c (ψ n)) z∈Exterior:=by
    rw [translatedCylinderPoint_eq]
    exact ⟨⟨div_pos (by linarith) (S (ψ n)).μ_pos,
      (div_lt_iff₀ (S (ψ n)).μ_pos).mpr (by linarith)⟩,⟨hz.1,hz.2⟩⟩
  have H:=translatedCylinder_substatic_system (S (ψ n)) (T (ψ n)) (hc (ψ n)) z hE
  rw [hJ] at H
  exact H

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
