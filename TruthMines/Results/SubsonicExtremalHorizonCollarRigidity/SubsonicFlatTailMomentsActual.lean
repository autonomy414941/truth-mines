/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicFlatTailMoments

/-!
# Logarithmic moments of an actual punctured-collar field
A measurable parametrization of a compact transverse strip is
clamped only outside the measured tail. The actual field and the
smooth flat extension agree almost everywhere on that tail.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Finset MeasureTheory
open scoped ContDiff Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

/-- Actual punctured-collar square moments without requiring the
original singular formula to be globally measurable across the horizon.
The proof uses only the smooth extension on the measured compact strip. -/
theorem AllRadialFlat.logCylinder_actual_square_moments {α:Type*} [MeasurableSpace α]
    (ν:Measure α) [IsFiniteMeasure ν] {t₀:ℝ} (ht₀:0≤t₀)
    {U:Set E} {R:ℝ} (hU:IsOpen U) {f u:E→ℝ}
    (hf:AllRadialFlat (radialCylinder U R) f)
    (he:∀ z∈radialCylinder U R,z 1≠0→f z=u z)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆radialCylinder U R)
    (φ:ℝ×α→E) (hφMeas:Measurable φ)
    (hφ:∀ t≥t₀,∀ a,φ (t,a)∈K) {M:ℝ}
    (hr:∀ t≥t₀,∀ a,|(φ (t,a)) 1|≤M*Real.exp (-t))
    (hrn:∀ t≥t₀,∀ a,(φ (t,a)) 1≠0) (n:ℕ) :
    (∫⁻ p, ENNReal.ofReal ((1+Real.exp p.1)^n) *
      ENNReal.ofReal ((u (φ p))^2) ∂((volume.restrict (Ici t₀)).prod ν)) < (⊤:ℝ≥0∞) := by
  classical
  let φ':ℝ×α→E:=fun p=>φ (max t₀ p.1,p.2)
  have hφ' : Measurable φ':=hφMeas.comp ((measurable_const.max measurable_fst).prodMk measurable_snd)
  have hφ'K:∀ p,φ' p∈K:=fun p=>hφ _ (le_max_left _ _) _
  have hφeq:∀ t≥t₀,∀ a,φ' (t,a)=φ (t,a):=fun t ht a=>by simp [φ',max_eq_right ht]
  have hm:Measurable (K.piecewise f (fun _=>0)) :=
    (((hf.smooth (radialCylinder_open hU R)).continuousOn).mono hKW).measurable_piecewise
      continuous_const.continuousOn hK.isClosed.measurableSet
  have hmeas:Measurable (fun p=>f (φ' p)):=by
    convert hm.comp hφ' using 1
    funext p
    exact (Set.piecewise_eq_of_mem K f (fun _=>0) (hφ'K p)).symm
  have hmoment:=hf.logCylinder_square_moments ν ht₀ hU hK hKW φ'
    (fun t _ a=>hφ'K (t,a)) (fun t ht a=>by simpa only [hφeq t ht a] using hr t ht a)
    hmeas n
  let μ:Measure ℝ:=volume.restrict (Ici t₀)
  have hae:∀ᵐ p:ℝ×α ∂μ.prod ν,p.1∈Ici t₀:=by
    apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ici)).mpr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ici] with t ht
    exact ae_of_all ν (fun _=>ht)
  have hEq:(fun p:ℝ×α=>ENNReal.ofReal ((1+Real.exp p.1)^n)*ENNReal.ofReal ((f (φ' p))^2))=ᵐ[μ.prod ν]
      (fun p:ℝ×α=>ENNReal.ofReal ((1+Real.exp p.1)^n)*ENNReal.ofReal ((u (φ p))^2)):=by
    filter_upwards [hae] with p hp
    rcases p with ⟨t,a⟩
    rw [hφeq t hp a,he _ (hKW (hφ t hp a)) (hrn t hp a)]
  rw [←lintegral_congr_ae hEq]
  exact hmoment

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
