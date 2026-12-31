/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicFlatTailMomentsActual
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCoordinates

/-!
# Actual signed-log chart and cylindrical tail moments
For the established affine-from-log coordinate map, the calibration
is evaluated at the genuine radius-zero slice. Compactness gives its
uniform bound, both signs have nonzero affine radius, and the actual
map is measurable in product coordinates.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Finset MeasureTheory
open scoped ContDiff Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

variable {S:HorizonShell4} (c:NormalChart4 S)

/-- The actual signed logarithmic parametrization satisfies all of
the radius and measurability requirements used by the tail estimate. -/
theorem chartAffineFromLog_product_tail_data {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k₀:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k₀ δ)
    {U:Set E} {R:ℝ} (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {α:Type*} [MeasurableSpace α] {K₀:Set E} (hK₀:IsCompact K₀)
    (hK₀V:K₀⊆radialCylinder U R) (b:α→E) (hb:Measurable b) (hbK:∀ a,b a∈K₀) (hb0:∀ a,b a 1=0)
    {sgn:ℝ} (hs:|sgn|=1) :
    let φ:ℝ×α→E:=fun p=>c.chartAffineFromLog Γ sgn (b p.2+p.1 • e 1)
    Measurable φ ∧
      ∃ M:ℝ,0≤M ∧ (∀ t:ℝ,∀ a,|(φ (t,a)) 1|≤M*Real.exp (-t)) ∧
        (∀ t:ℝ,∀ a,(φ (t,a)) 1≠0) := by
  classical
  let γ:=c.chartCalibration Γ
  let Z:ℝ×α→E:=fun p=>b p.2+p.1 • e 1
  let φ:ℝ×α→E:=fun p=>c.chartAffineFromLog Γ sgn (Z p)
  have hZ:Measurable Z:=(hb.comp measurable_snd).add (measurable_fst.smul measurable_const)
  have hγs:ContinuousOn γ K₀:=(c.chartCalibration_smooth hg.smooth_Γ hsub).continuousOn.mono hK₀V
  have hγb:Measurable (fun a=>γ (b a)):=by
    have hm:Measurable (K₀.piecewise γ (fun _=>0)) :=
      hγs.measurable_piecewise continuous_const.continuousOn hK₀.isClosed.measurableSet
    convert hm.comp hb using 1
    funext a
    exact (Set.piecewise_eq_of_mem K₀ γ (fun _=>0) (hbK a)).symm
  have hγZ:Measurable (fun p:ℝ×α=>γ (Z p)):=by
    convert hγb.comp measurable_snd using 1
    funext p
    exact c.chartCalibration_add_radial Γ p.1 (b p.2)
  have hZ0:Measurable (fun p=>Z p 0):=(measurable_pi_apply (0:I)).comp hZ
  have hZ1:Measurable (fun p=>Z p 1):=(measurable_pi_apply (1:I)).comp hZ
  have hγZ':Measurable (fun p=>c.chartCalibration Γ (Z p)):=hγZ
  have ht:Measurable (fun p=>(sgn-1)*Z p 0):=measurable_const.mul hZ0
  have hexp:Measurable (fun p=>Real.exp (-Z p 1)):=Real.continuous_exp.measurable.comp hZ1.neg
  have hr:Measurable (fun p=>sgn*c.chartCalibration Γ (Z p)*Real.exp (-Z p 1)-Z p 1):=
    ((measurable_const.mul hγZ').mul hexp).sub hZ1
  have hφ:Measurable φ:=by
    change Measurable (fun p=>Z p+((sgn-1)*Z p 0) • e 0+
      (sgn*c.chartCalibration Γ (Z p)*Real.exp (-Z p 1)-Z p 1) • e 1)
    exact (hZ.add (ht.smul measurable_const)).add (hr.smul measurable_const)
  obtain ⟨B,hB⟩:=hK₀.exists_bound_of_continuousOn hγs
  refine ⟨hφ,max 0 B,le_max_left ..,?_,?_⟩
  · intro t a
    change |c.chartAffineFromLog Γ sgn (Z (t,a)) 1|≤_
    rw [chartAffineFromLog_radial,abs_mul,abs_mul,hs,one_mul,abs_of_pos (Real.exp_pos _)]
    have he:c.chartCalibration Γ (Z (t,a))=c.chartCalibration Γ (b a):=c.chartCalibration_add_radial Γ t (b a)
    rw [show Z (t,a) 1=(b a) 1+t by simp [Z,Pi.add_apply,Pi.smul_apply,e],he]
    rw [hb0 a,zero_add]
    have hbB:|γ (b a)|≤B:=by simpa only [Real.norm_eq_abs] using hB (b a) (hbK a)
    exact mul_le_mul_of_nonneg_right (hbB.trans (le_max_right _ _)) (Real.exp_pos _).le
  · intro t a
    change c.chartAffineFromLog Γ sgn (Z (t,a)) 1≠0
    rw [chartAffineFromLog_radial]
    exact mul_ne_zero (mul_ne_zero (fun h=>by simp [h] at hs)
      (by rw [show c.chartCalibration Γ (Z (t,a))=c.chartCalibration Γ (b a) from c.chartCalibration_add_radial Γ t (b a)]
          exact (c.chartCalibration_pos hg hsub (hK₀V (hbK a))).ne')) (Real.exp_ne_zero _)

/-- The radius weight in the true signed log chart is exactly
exp(t), not a comparable surrogate. -/
lemma chartAffineFromLog_radius_ratio (Γ:E4→ℝ) {sgn:ℝ} (hs:|sgn|=1) {z:E}
    (hγ:0<c.chartCalibration Γ z) :
    c.chartCalibration Γ (c.chartAffineFromLog Γ sgn z) /
      |c.chartAffineFromLog Γ sgn z 1|=Real.exp (z 1) := by
  rw [c.chartAffineFromLog_gamma,c.chartAffineFromLog_radial,abs_mul,abs_mul,hs,one_mul,
    abs_of_pos hγ,abs_of_pos (Real.exp_pos _),Real.exp_neg]
  field_simp [hγ.ne',Real.exp_ne_zero]

/-- On the actual signed logarithmic chart, a flat extension
provides all polynomial moments of the original field (not merely
the extension) on any compact measured transverse strip. -/
theorem chartAffineFromLog_flat_moments {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k₀:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k₀ δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {f u:E→ℝ} (hf:AllRadialFlat (radialCylinder U R) f)
    (he:∀ z∈radialCylinder U R,z 1≠0→f z=u z)
    {α:Type*} [MeasurableSpace α] (ν:Measure α) [IsFiniteMeasure ν]
    {t₀:ℝ} (ht₀:0≤t₀) {K₀:Set E} (hK₀:IsCompact K₀)
    (hK₀V:K₀⊆radialCylinder U R) (b:α→E) (hb:Measurable b)
    (hbK:∀ a,b a∈K₀) (hb0:∀ a,b a 1=0)
    {sgn:ℝ} (hs:|sgn|=1) {K:Set E} (hK:IsCompact K) (hKV:K⊆radialCylinder U R)
    (hφ:∀ t≥t₀,∀ a,c.chartAffineFromLog Γ sgn (b a+t • e 1)∈K) (n:ℕ) :
    let φ:ℝ×α→E:=fun p=>c.chartAffineFromLog Γ sgn (b p.2+p.1 • e 1)
    (∫⁻ p,ENNReal.ofReal ((1+Real.exp p.1)^n)*ENNReal.ofReal ((u (φ p))^2)
      ∂((volume.restrict (Ici t₀)).prod ν)) < (⊤:ℝ≥0∞) := by
  obtain ⟨hm,M,_,hr,hrn⟩:=c.chartAffineFromLog_product_tail_data hg hsub hK₀ hK₀V b hb hbK hb0 hs
  exact hf.logCylinder_actual_square_moments ν ht₀ hU he hK hKV _ hm hφ
    (fun t _ a=>hr t a) (fun t _ a=>hrn t a) n

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
