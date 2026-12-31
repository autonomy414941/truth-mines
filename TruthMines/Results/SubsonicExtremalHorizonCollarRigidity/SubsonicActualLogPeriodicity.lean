/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicActualLogHelical
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPeriodicPointwise

/-!
# Actual periodicity and zero mean after the signed log change

The affine-from-log map changes an ordinary generator translation
into the signed generator translation. Both signs preserve the
true period and the actual prepared frame. The logarithmic
scalar curvature derivative has zero period mean because it is,
up to the exact sign, the ordinary derivative of the genuinely
periodic logarithmic curvature component.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology Interval

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

lemma chartAffineFromLog_time_add (Γ:E4→ℝ) (sgn:ℝ) (z:E) (v:ℝ):
    c.chartAffineFromLog Γ sgn (z+v • e 0)=c.chartAffineFromLog Γ sgn z+(sgn*v) • e 0 :=by
  have hG:c.chartCalibration Γ (z+v • e 0)=c.chartCalibration Γ z:=
    c.chartCalibration_add_time Γ v z
  have hr:(z+v • e 0) 1=z 1:=by simp [e]
  funext i
  refine Fin.cases ?_ (fun a=>?_) i
  · simp only [chartAffineFromLog_time,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    simp [e];ring
  · refine Fin.cases ?_ (fun b=>?_) a
    · rw [show (0:I4).succ=(1:I) by decide]
      simp only [chartAffineFromLog_radial,hG,hr,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      simp [e]
    · have h0:b.succ.succ≠(0:I):=by fin_cases b <;> decide
      have h1:b.succ.succ≠(1:I):=by fin_cases b <;> decide
      rw [c.chartAffineFromLog_angular _ _ _ h0 h1]
      simp [chartAffineFromLog_angular c Γ sgn z h0 h1,e,h0]

end NormalChart4

namespace PreparedRadialFrame
variable {S:HorizonShell4} {c:NormalChart4 S} {g:MetricField} (P:PreparedRadialFrame c g)

lemma logDomain_time {Ω:ℝ} (hP:P.Periodic Ω) (Γ:E4→ℝ) (z:E) (v:ℝ):
    z∈P.logDomain Γ↔z+v • e 0∈P.logDomain Γ :=by
  change radialScale 0 z∈P.U ∧ c.chartCalibration Γ z*Real.exp (-z 1)<P.R↔
    radialScale 0 (z+v • e 0)∈P.U ∧
      c.chartCalibration Γ (z+v • e 0)*Real.exp (-(z+v • e 0) 1)<P.R
  rw [radialScale_zero_time_add,←hP.1 (radialScale 0 z) v,
    c.chartCalibration_add_time]
  simp [e]

def logSpatialDomain (Γ:E4→ℝ):Set E4:={y|embed4 0 y∈P.logDomain Γ}

lemma logSpatialDomain_open {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ):
    IsOpen (P.logSpatialDomain Γ):=(P.log_open hg).preimage
      (contDiff_embed4.continuous.comp (continuous_const.prodMk continuous_id))

lemma logDomain_eq_preimage {Ω:ℝ} (hP:P.Periodic Ω) (Γ:E4→ℝ):
    P.logDomain Γ=proj4 ⁻¹' P.logSpatialDomain Γ :=by
  ext z
  have he:embed4 0 (proj4 z)+z 0 • e 0=z:=by
    funext i
    refine Fin.cases ?_ (fun a=>?_) i
    · simp [e]
    · simp [proj4,e,Fin.succ_ne_zero]
  change z∈P.logDomain Γ↔embed4 0 (proj4 z)∈P.logDomain Γ
  have hh:=P.logDomain_time hP Γ (embed4 0 (proj4 z)) (z 0)
  rw [he] at hh
  exact hh.symm

lemma variation_periodic_signed {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (hP:P.Periodic Ω)
    {z:E} (hz:z∈P.V) {sgn:ℝ} (hs:sgn=1∨sgn= -1):
    P.variation Γ (z+(sgn*HorizonShell4.period Ω) • e 0)=P.variation Γ z :=by
  rcases hs with rfl|rfl
  · simpa only [one_mul,periodShift] using P.variation_periodic hg hΩ hP hz
  · have hp:z+(-HorizonShell4.period Ω) • e 0∈P.V:=(P.V_time hP z _).mp hz
    have h:=P.variation_periodic hg hΩ hP hp
    rw [periodShift,show z+(-HorizonShell4.period Ω) • e 0+
      HorizonShell4.period Ω • e 0=z by rw [neg_smul];abel] at h
    simpa only [neg_one_mul] using h.symm

lemma logVariation_periodic {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (hP:P.Periodic Ω)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {z:E} (hz:z∈P.logDomain Γ) (i:SubsonicVariationIndex):
    P.logVariation Γ sgn i (z+HorizonShell4.period Ω • e 0)=P.logVariation Γ sgn i z :=by
  unfold logVariation
  rw [c.chartAffineFromLog_time_add,P.variation_periodic_signed hg hΩ hP (P.log_maps hg hP hs hz) hs]

theorem logCurvature_zero_mean {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (hP:P.Periodic Ω)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {y:E4} (hy:y∈P.logSpatialDomain Γ)
    (a:I) (b:Fin 3→I):
    ∫ v in 0..HorizonShell4.period Ω,
      P.logVariation Γ sgn (.curv a b) (embed4 v y)=0 :=by
  let z₀:=embed4 0 y
  let T:=fun z=>P.curv Γ (c.chartAffineFromLog Γ sgn z)
  have hz₀:z₀∈P.logDomain Γ:=hy
  have htime(v:ℝ):HorizonShell4.vTranslationFlow v z₀=embed4 v y:=by
    simp [z₀,HorizonShell4.vTranslationFlow]
  have hz(v:ℝ):HorizonShell4.vTranslationFlow v z₀∈P.logDomain Γ:=by
    rw [HorizonShell4.vTranslationFlow_eq_add]
    exact (P.logDomain_time hP Γ z₀ v).mp hz₀
  have hf:ContDiffOn ℝ ∞ (fun z=>P.curv Γ z a b) P.V:=
    ((allGeneratorFlat_iff P.W_open).mp (P.curv_flat hg hΩ a b)).1.mono inter_subset_left
  have hT:∀ v:ℝ,ContDiffAt ℝ 1 (fun z=>T z a b) (HorizonShell4.vTranslationFlow v z₀):=
    fun v=>((hf.comp (P.logMap_smooth hg sgn) (P.log_maps hg hP hs)).contDiffAt
      ((P.log_open hg).mem_nhds (hz v))).of_le (by norm_num)
  have hper:T (HorizonShell4.vTranslationFlow (HorizonShell4.period Ω) z₀) a b=T z₀ a b:=by
    let w:=c.chartAffineFromLog Γ sgn z₀
    have hw:w∈P.V:=P.log_maps hg hP hs hz₀
    unfold T
    rw [HorizonShell4.vTranslationFlow_eq_add,c.chartAffineFromLog_time_add]
    change P.curv Γ (w+(sgn*HorizonShell4.period Ω) • e 0) a b=P.curv Γ w a b
    rcases hs with rfl|rfl
    · simpa only [one_mul,periodShift] using congrFun (congrFun (P.curv_periodic hg hΩ hP hw) a) b
    · have hv:w+(-HorizonShell4.period Ω) • e 0∈P.V:=(P.V_time hP w _).mp hw
      have h:=P.curv_periodic hg hΩ hP hv
      rw [periodShift,show w+(-HorizonShell4.period Ω) • e 0+
        HorizonShell4.period Ω • e 0=w by rw [neg_smul];abel] at h
      simpa only [neg_one_mul] using (congrFun (congrFun h a) b).symm
  have hzero:=ordinaryGeneratorDerivative_zero_mean z₀ a b hT hper
  have he(v:ℝ):P.logVariation Γ sgn (.curv a b) (embed4 v y)=
      sgn*ordinaryGeneratorDerivative T (HorizonShell4.vTranslationFlow v z₀) a b :=by
    rw [←htime v]
    exact (P.log_generator_direction hg hP hs hf (hz v)).symm
  simp_rw [he,intervalIntegral.integral_const_mul,hzero,mul_zero]

end PreparedRadialFrame
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
