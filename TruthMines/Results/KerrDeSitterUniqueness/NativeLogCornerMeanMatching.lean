/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedRegular
public import TruthMines.Results.KerrDeSitterUniqueness.NativeStripMeanClosure
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerIndividualWindows
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisSuperharmonic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-! # Common logarithmic reference means for the actual corner fields

On a compact positive-area reference set in the physical exterior,
the two true potential oscillations and the bounded twist correction
match the three field means. The actual cosmological-potential mass
then bounds the exponential of the common logarithmic density mean.
All uniform mass and oscillation inputs remain explicit.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped ContDiff ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.NativeStrip (referenceMean)

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem referenceMean_abs_sub {D : Set OrbitPlane} (hD : IsCompact D)
    (hV : 0 < volume.real D) {f : OrbitPlane → ℝ} (hf : IntegrableOn f D)
    (m : ℝ) :
    |referenceMean D f-m| ≤ (∫ z in D, |f z-m|)/volume.real D := by
  have hc : IntegrableOn (fun _ : OrbitPlane => m) D :=
    continuous_const.continuousOn.integrableOn_compact hD
  have he : (∫ z in D, f z-m) = volume.real D*(referenceMean D f-m) := by
    rw [integral_sub hf hc, setIntegral_const, smul_eq_mul]
    unfold referenceMean
    field_simp [hV.ne']
  have H := norm_integral_le_integral_norm (μ:=volume.restrict D) (fun z => f z-m)
  simp only [Real.norm_eq_abs,he,abs_mul,abs_of_nonneg hV.le] at H
  exact (le_div_iff₀ hV).2 (by simpa only [mul_comm] using H)

private theorem referenceMean_exp_jensen {D : Set OrbitPlane} (hD : IsCompact D)
    (hV : 0 < volume.real D) (f : OrbitPlane → ℝ)
    (hf : IntegrableOn f D) (he : IntegrableOn (fun z => Real.exp (2*f z)) D) :
    Real.exp (2*referenceMean D f) ≤ (∫ z in D, Real.exp (2*f z))/volume.real D := by
  let nu := (volume : Measure OrbitPlane).restrict D
  let _ : IsFiniteMeasure nu := isFiniteMeasure_restrict.mpr hD.measure_ne_top
  have hvol : nu.real univ=volume.real D := by
    rw [show nu=volume.restrict D by rfl,measureReal_restrict_apply_univ]
  have hnu : nu ≠ 0 := by
    intro hz
    have H : nu.real univ=0 := by simp [hz]
    linarith only [hvol,hV,H]
  let _ : NeZero nu := ⟨hnu⟩
  have hj := convexOn_exp.map_average_le (μ:=nu) (f:=fun z => 2*f z)
    Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => mem_univ _) (hf.const_mul 2) he
  rw [average_eq,average_eq,integral_const_mul,smul_eq_mul,smul_eq_mul,hvol] at hj
  change Real.exp ((volume.real D)⁻¹*(2*∫ z in D, f z)) ≤
    (volume.real D)⁻¹*(∫ z in D, Real.exp (2*f z)) at hj
  simpa [referenceMean,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hj

/-- The genuine common reference mean matching and the upper scale bound
for the actual logarithmic corner fields, with only the stated local
potential moments, twist bound and positive-area lower bound. -/
theorem logCorner_reference_mean_matching {Λ B C E v0:ℝ}
    (hΛ:0<Λ) (_hB:0≤B) (hC:0≤C) (hE:0≤E) (hv0:0<v0) :
    ∃ K≥0, ∀ (S:Space) (T:GlobalTwist S), S.Λ=Λ →
      ∀ (left north:Bool) (r0:ℝ), 0<r0 →
      ∀ D:Set OrbitPlane, IsCompact D → v0≤volume.real D →
      (∀ z∈D, logCornerMap S.μ left north r0 z∈Exterior ∧
        |logCornerB S T left north r0 z|≤B) →
      let m := referenceMean D (fun z => Real.log (logCornerR S T left north r0 z))
      (∫ z in D, |logCornerW S T left north r0 (axisSquareEta B) z-m|)≤C →
      (∫ z in D, |logCornerw S T left north r0 z-m|)≤C →
      (∫ z in D, logCornerQ S left north r0 z)≤E →
      |referenceMean D (logCornerSigma S left north r0)-m/2|≤K ∧
      |referenceMean D (logCornerA S left north r0)-m/2|≤K ∧
      |referenceMean D (logCornerP S T left north r0)-m/2|≤K ∧
      Real.exp m≤K := by
  let d := C/v0
  let F0 := retainedCorrectionBound B
  let k := 3*d+2*F0
  let U := Real.exp (2*k)*(E/(2*Λ*v0))
  have hd : 0≤d := div_nonneg hC hv0.le
  have hF0 : 0≤F0 := retainedCorrectionBound_nonneg B
  have hk : 0≤k := by dsimp [k]; positivity
  have hU : 0≤U := by dsimp [U]; positivity
  refine ⟨k+U,add_nonneg hk hU,?_⟩
  intro S T hΛS left north r0 hr D hD hvol hphys
  let V := volume.real D
  let σ := logCornerSigma S left north r0
  let A := logCornerA S left north r0
  let P := logCornerP S T left north r0
  let W := logCornerW S T left north r0 (axisSquareEta B)
  let w := logCornerw S T left north r0
  let L := fun z => Real.log (logCornerR S T left north r0 z)
  let F := logCornerAxisCorrection S T left north r0 B
  let m := referenceMean D L
  let M := referenceMean D
  change (∫ z in D, |W z-m|)≤C → (∫ z in D, |w z-m|)≤C →
    (∫ z in D, logCornerQ S left north r0 z)≤E →
    |M σ-m/2|≤k+U ∧ |M A-m/2|≤k+U ∧ |M P-m/2|≤k+U ∧ Real.exp m≤k+U
  intro hW hw hmass
  have hV : 0<V := hv0.trans_le hvol
  have hs : Continuous σ := (logCornerSigma_smooth_reflected S left north hr).continuous
  have iS : IntegrableOn σ D := hs.continuousOn.integrableOn_compact hD
  have iW : IntegrableOn W D := by
    refine ContinuousOn.integrableOn_compact hD ?_
    intro z hz
    exact (logCornerW_smoothAt_interior S T left north hr _ (hphys z hz).1).continuousAt.continuousWithinAt
  have iw : IntegrableOn w D := by
    refine ContinuousOn.integrableOn_compact hD ?_
    intro z hz
    exact (logCornerw_smoothAt_interior S T left north hr (hphys z hz).1).continuousAt.continuousWithinAt
  have iL : IntegrableOn L D := by
    refine ContinuousOn.integrableOn_compact hD ?_
    intro z hz
    exact ((logCornerR_smooth S T left north r0).continuous.continuousAt.log
      (logCornerR_pos S T left north r0 (hphys z hz).1).ne').continuousWithinAt
  have iF : IntegrableOn F D := by
    refine ContinuousOn.integrableOn_compact hD ?_
    intro z hz
    have hb := (native_b_data S T north (hphys z hz).1).comp z
      (logCornerMap_smooth S.μ left north r0).contDiffAt
    have hsq : ContDiffAt ℝ ∞ (fun z => (logCornerB S T left north r0 z)^2) z := hb.pow 2
    have hF : ContDiffAt ℝ ∞ F z :=
      ((contDiffAt_const.add hsq).log (by positivity)).add (contDiffAt_const.mul hsq)
    exact hF.continuousAt.continuousWithinAt
  have hFabs : (∫ z in D, |F z|)≤V*F0 := by
    have H := setIntegral_mono_on iF.abs
      (continuous_const.continuousOn.integrableOn_compact hD :
        IntegrableOn (fun _ : OrbitPlane => F0) D) hD.measurableSet
      (fun z hz => logCornerAxisCorrection_bound S T left north (hphys z hz).2)
    rw [setIntegral_const,smul_eq_mul] at H
    exact H
  have hMF : |M F|≤F0 := by
    have H := referenceMean_abs_sub hD hV iF 0
    simp only [sub_zero] at H
    exact H.trans ((div_le_iff₀ hV).2 (by simpa only [mul_comm] using hFabs))
  have hMW : |M W-m|≤d :=
    (referenceMean_abs_sub hD hV iW m).trans
      ((div_le_div_of_nonneg_right hW hV.le).trans
        (div_le_div_of_nonneg_left hC hv0 hvol))
  have hMw : |M w-m|≤d :=
    (referenceMean_abs_sub hD hV iw m).trans
      ((div_le_div_of_nonneg_right hw hV.le).trans
        (div_le_div_of_nonneg_left hC hv0 hvol))
  have hpoint (z : OrbitPlane) (hz : z∈D) : W z+w z=2*σ z+L z-F z := by
    have h1 := logCornerW_eq S T left north r0 (axisSquareEta B) z
    have h2 := logCornerw_eq S T left north r0 z
    have h3 := logCorner_density_log_eq S T left north r0 (hphys z hz).1
    change W z=σ z+A z-Real.log (1+(logCornerB S T left north r0 z)^2)-
      axisSquareEta B*(logCornerB S T left north r0 z)^2 at h1
    change w z=σ z+P z at h2
    change L z=A z+P z at h3
    unfold F logCornerAxisCorrection
    linarith only [h1,h2,h3]
  have hI := setIntegral_congr_fun (μ:=volume) hD.measurableSet hpoint
  have iSL : IntegrableOn (fun z => 2*σ z+L z) D := (iS.const_mul 2).add iL
  rw [integral_add iW iw, integral_sub iSL iF,
    integral_add (iS.const_mul 2) iL, integral_const_mul] at hI
  have hmean : M W+M w=2*M σ+m-M F := by
    change (∫ z in D, W z)/V+(∫ z in D, w z)/V =
      2*((∫ z in D, σ z)/V)+(∫ z in D, L z)/V-(∫ z in D, F z)/V
    calc
      _ = ((∫ z in D, W z)+(∫ z in D, w z))/V := by ring
      _ = (2*(∫ z in D, σ z)+(∫ z in D, L z)-(∫ z in D, F z))/V :=
        congrArg (fun x : ℝ => x/V) hI
      _ = _ := by ring
  have hApoint : A=fun z => W z-σ z+F z :=
    logCornerA_eq_reflected S T left north r0 B
  have hPpoint : P=fun z => w z-σ z :=
    logCornerP_eq_reflected S T left north r0
  have hMA : M A=M W-M σ+M F := by
    dsimp [M,referenceMean]
    have iWS : IntegrableOn (fun z => W z-σ z) D := iW.sub iS
    rw [hApoint,integral_add iWS iF,integral_sub iW iS]
    ring
  have hMP : M P=M w-M σ := by
    dsimp [M,referenceMean]
    rw [hPpoint,integral_sub iw iS]
    ring
  have hWs := abs_le.mp hMW
  have hws := abs_le.mp hMw
  have hFs := abs_le.mp hMF
  have hSbound : |M σ-m/2|≤2*d+F0 := by
    apply abs_le.mpr
    constructor <;> linarith only [hmean,hWs.1,hWs.2,hws.1,hws.2,hFs.1,hFs.2,hd,hF0]
  have hSs := abs_le.mp hSbound
  have hSb : |M σ-m/2|≤k := hSbound.trans (by dsimp [k]; linarith)
  have hAb : |M A-m/2|≤k := by
    apply abs_le.mpr
    dsimp only [k]
    constructor <;> linarith only [hMA,hWs.1,hWs.2,hSs.1,hSs.2,hFs.1,hFs.2]
  have hPb : |M P-m/2|≤k := by
    apply abs_le.mpr
    dsimp only [k]
    constructor <;> linarith only [hMP,hws.1,hws.2,hSs.1,hSs.2,hF0]
  have iExp : IntegrableOn (fun z => Real.exp (2*σ z)) D :=
    (Real.continuous_exp.comp (continuous_const.mul hs)).continuousOn.integrableOn_compact hD
  have hJ := referenceMean_exp_jensen hD hV σ iS iExp
  have hmass' : 2*Λ*(∫ z in D, Real.exp (2*σ z))≤E := by
    unfold logCornerQ at hmass
    rw [hΛS,integral_const_mul] at hmass
    exact hmass
  have hExpInt : (∫ z in D, Real.exp (2*σ z))≤E/(2*Λ) := by
    apply (le_div_iff₀ (by positivity : 0<2*Λ)).2
    simpa only [mul_comm] using hmass'
  have hExp : Real.exp (2*M σ)≤E/(2*Λ*v0) := by
    calc
      _≤(∫ z in D, Real.exp (2*σ z))/V := hJ
      _≤(E/(2*Λ))/V := div_le_div_of_nonneg_right hExpInt hV.le
      _≤(E/(2*Λ))/v0 :=
        div_le_div_of_nonneg_left (by positivity) hv0 hvol
      _=_ := by ring
  have hscale : Real.exp m≤U := by
    have hm : m≤2*k+2*M σ := by linarith only [(abs_le.mp hSb).1]
    calc
      _≤Real.exp (2*k+2*M σ) := Real.exp_le_exp.mpr hm
      _=Real.exp (2*k)*Real.exp (2*M σ) := Real.exp_add _ _
      _≤U := mul_le_mul_of_nonneg_left hExp (Real.exp_pos _).le
  exact ⟨hSb.trans (by linarith),hAb.trans (by linarith),
    hPb.trans (by linarith),hscale.trans (by linarith)⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
