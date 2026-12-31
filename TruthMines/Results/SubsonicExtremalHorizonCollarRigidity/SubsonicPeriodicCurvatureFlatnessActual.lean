/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPeriodicCurvatureFlatnessScaled
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicAffineCoefficientJets
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicFlatTailMomentsSigned

/-!
# Actual periodic curvature and all its scaled first derivatives
The genuine periodic radial solution, its metric-preserving frame,
and the native full connection jets give smooth flat extensions of
the differentiated periodic curvature and its true scaled gradient.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Core.Geometry.Lorentzian
namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

/-- The periodized solution of the real radial ODE has a nonsingular
column matrix and vanishing generator jets on its open cylinder. -/
theorem periodicActualFrame_flat_data {Ω:ℝ} {g:MetricField}
    (hg:GaussianNullVacuumData4 S Ω g) (hΩ:Ω≠0)
    {ε:ℝ} (hε:0<ε) {W:Set E} (hW:IsOpen W)
    {A:Set E4} (hA:IsOpen A) {F:ℝ→E→FrameColumns}
    (hcover:∀ z:E,proj4 z∈A→z 0∈Ioo (-HorizonShell4.period Ω) (2*HorizonShell4.period Ω)→z∈W)
    (hF:ContDiffOn ℝ ∞ (fun p:ℝ×E=>F p.1 p.2) (Ioo (-ε) ε×ˢ W))
    (hinit:∀ z∈W,F 0 z=e)
    (hdom:∀ r∈Ioo (-ε) ε,∀ z∈W,z+r • e 1∈c.spacetimeDomain)
    (hode:∀ r∈Ioo (-ε) ε,∀ z∈W,∀ i a:I,
      HasDerivAt (fun t=>F t z i a) (c.radialParallelRhs g z (r,F r z i) a) r)
    (hΓ:∀ a i b:I,AllGeneratorFlat (radialCylinder (proj4 ⁻¹' A) ε) (fun z=>c.Γc g z a i b)) :
    let V:=radialCylinder (proj4 ⁻¹' A) ε
    let G:=periodicRadialFrame (HorizonShell4.period_pos hΩ) F
    let B:E→Matrix I I ℝ:=fun z=>affineFrameMatrix G (z 1) (radialScale 0 z)
    V⊆c.spacetimeDomain ∧
      (∀ a i,AllGeneratorFlat V (fun z=>B z a i)) ∧
      (∀ z∈V,(B z).det≠0) := by
  classical
  let V:=radialCylinder (proj4 ⁻¹' A) ε
  let U:=proj4 ⁻¹' A
  let G:=periodicRadialFrame (HorizonShell4.period_pos hΩ) F
  have hU:IsOpen U:=hA.preimage continuous_proj4
  obtain ⟨hGs,hG0,hGO⟩:=c.periodicRadialFrame_spec hg hΩ hε hW hA hcover hF hinit hdom hode
  have hGdom:∀ r∈Ioo (-ε) ε,∀ z∈U,z+r • e 1∈c.spacetimeDomain:=
    fun r hr z hz=>(hGO r hr z hz).1
  have hGode:∀ r∈Ioo (-ε) ε,∀ z∈U,∀ i a:I,
      HasDerivAt (fun t=>G t z i a) (c.radialParallelRhs g z (r,G r z i) a) r:=
    fun r hr z hz=>(hGO r hr z hz).2
  refine ⟨?_,?_,?_⟩
  · intro z hz
    have hh:=hGdom (z 1) (abs_lt.mp hz.2) (radialScale 0 z) hz.1
    rwa [radialScale_zero_reconstruct] at hh
  · intro a i
    exact c.liftedPeriodicFrame_allGeneratorFlat hU hGs hG0 hGode
      (fun a b=>hΓ a 1 b) i a
  · intro z hz
    exact c.liftedRadialFrame_det hg hε hG0 hGdom hGode hz

/-- Actual U=∂v R of the specified periodic boosted frame and all
five true scaled first derivatives admit all-order flat extensions,
uniform over each compact subcylinder. -/
theorem periodicFrameCurvature_flat_extensions_of_connection {Ω δ:ℝ} {g:MetricField}
    {Γ:E4→ℝ} {k₀:E4→E4} (hg:SubsonicExtremalCollarVacuum S Ω g Γ k₀ δ) (hΩ:Ω≠0)
    {ε:ℝ} (hε:0<ε) {W:Set E} (hW:IsOpen W) {A:Set E4} (hA:IsOpen A)
    {F:ℝ→E→FrameColumns}
    (hcover:∀ z:E,proj4 z∈A→z 0∈Ioo (-HorizonShell4.period Ω) (2*HorizonShell4.period Ω)→z∈W)
    (hF:ContDiffOn ℝ ∞ (fun p:ℝ×E=>F p.1 p.2) (Ioo (-ε) ε×ˢ W))
    (hinit:∀ z∈W,F 0 z=e)
    (hdom:∀ r∈Ioo (-ε) ε,∀ z∈W,z+r • e 1∈c.spacetimeDomain)
    (hode:∀ r∈Ioo (-ε) ε,∀ z∈W,∀ i a:I,
      HasDerivAt (fun t=>F t z i a) (c.radialParallelRhs g z (r,F r z i) a) r)
    (hΓ:∀ a i b:I,AllGeneratorFlat (radialCylinder (proj4 ⁻¹' A) ε) (fun z=>c.Γc g z a i b))
    (k:I) (j:Fin 3→I) :
    let V:=radialCylinder (proj4 ⁻¹' A) ε
    let u:E→ℝ:=fun z=>ordinaryGeneratorDerivative
      (fun y=>c.affineFrameRiemann g (c.periodicBoostedFrame (HorizonShell4.period_pos hΩ) Γ F y) y) z k j
    (∃ v:E→ℝ,AllRadialFlat V v ∧ ∀ z∈V,z 1≠0→v z=u z) ∧
      (∀ i:I,∃ v:E→ℝ,AllRadialFlat V v ∧
        ∀ z∈V,z 1≠0→v z=fderiv ℝ u z (c.chartScaledFrame Γ z i)) := by
  let V:=radialCylinder (proj4 ⁻¹' A) ε
  let G:=periodicRadialFrame (HorizonShell4.period_pos hΩ) F
  let B:E→Matrix I I ℝ:=fun z=>affineFrameMatrix G (z 1) (radialScale 0 z)
  have hU:IsOpen (proj4 ⁻¹' A):=hA.preimage continuous_proj4
  have hV:IsOpen V:=radialCylinder_open hU ε
  obtain ⟨hsub,hB,hdB⟩:=c.periodicActualFrame_flat_data hg.toGaussianNullVacuumData4 hΩ
    hε hW hA hcover hF hinit hdom hode hΓ
  have hT:∀ k j,AllGeneratorFlat V (fun z=>c.affineFrameRiemann g (B z) z k j):=
    c.affineFrameRiemann_generatorFlat hV hΓ hB hdB
  have hframe:(fun y=>B y*c.calibratedBoost Γ y)=
      c.periodicBoostedFrame (HorizonShell4.period_pos hΩ) Γ F:=by
    funext z
    simp [B,G,periodicBoostedFrame,radiusZeroParameter_eq_radialScale]
  obtain ⟨hv,he⟩:=c.regularGeneratorCurvature_spec hg hU hsub hT k j
  have hcurv:(fun y=>c.affineFrameRiemann g (B y*c.calibratedBoost Γ y) y)=
      (fun y=>c.affineFrameRiemann g (c.periodicBoostedFrame (HorizonShell4.period_pos hΩ) Γ F y) y):=
    funext fun y=>congrArg (fun M=>c.affineFrameRiemann g M y) (congrFun hframe y)
  rw [hcurv] at he
  exact ⟨⟨_,hv,he⟩,fun i=>c.flat_chartScaledFrame_derivative_congr hg hU hsub hv he i⟩

/-- The genuine vacuum chart supplies every connection jet; no
additional all-order flatness hypothesis is retained. -/
theorem periodicFrameCurvature_flat_extensions {Ω δ:ℝ} {g:MetricField}
    {Γ:E4→ℝ} {k₀:E4→E4} (hg:SubsonicExtremalCollarVacuum S Ω g Γ k₀ δ) (hΩ:Ω≠0)
    {ε:ℝ} (hε:0<ε) {W:Set E} (hW:IsOpen W) {A:Set E4} (hA:IsOpen A)
    {F:ℝ→E→FrameColumns}
    (hcover:∀ z:E,proj4 z∈A→z 0∈Ioo (-HorizonShell4.period Ω) (2*HorizonShell4.period Ω)→z∈W)
    (hF:ContDiffOn ℝ ∞ (fun p:ℝ×E=>F p.1 p.2) (Ioo (-ε) ε×ˢ W))
    (hinit:∀ z∈W,F 0 z=e)
    (hdom:∀ r∈Ioo (-ε) ε,∀ z∈W,z+r • e 1∈c.spacetimeDomain)
    (hode:∀ r∈Ioo (-ε) ε,∀ z∈W,∀ i a:I,
      HasDerivAt (fun t=>F t z i a) (c.radialParallelRhs g z (r,F r z i) a) r)
    (k:I) (j:Fin 3→I) :
    let V:=radialCylinder (proj4 ⁻¹' A) ε
    let u:E→ℝ:=fun z=>ordinaryGeneratorDerivative
      (fun y=>c.affineFrameRiemann g (c.periodicBoostedFrame (HorizonShell4.period_pos hΩ) Γ F y) y) z k j
    (∃ v:E→ℝ,AllRadialFlat V v ∧ ∀ z∈V,z 1≠0→v z=u z) ∧
      (∀ i:I,∃ v:E→ℝ,AllRadialFlat V v ∧
        ∀ z∈V,z 1≠0→v z=fderiv ℝ u z (c.chartScaledFrame Γ z i)) := by
  let V:=radialCylinder (proj4 ⁻¹' A) ε
  have hV:IsOpen V:=radialCylinder_open (hA.preimage continuous_proj4) ε
  obtain ⟨_,_,hGO⟩:=c.periodicRadialFrame_spec hg.toGaussianNullVacuumData4 hΩ hε
    hW hA hcover hF hinit hdom hode
  have hsub:V⊆c.spacetimeDomain:=by
    intro z hz
    have hh:=(hGO (z 1) (abs_lt.mp hz.2) (radialScale 0 z) hz.1).1
    rwa [radialScale_zero_reconstruct] at hh
  exact c.periodicFrameCurvature_flat_extensions_of_connection hg hΩ hε hW hA
    hcover hF hinit hdom hode
    (fun a i b=>(c.chartConnection_allGeneratorFlat hg.toGaussianNullVacuumData4 hΩ a i b).mono
      c.spacetimeDomain_open hV hsub) k j

/-- All polynomial cylindrical moments of the actual differentiated
periodic curvature and its five scaled first derivatives, on a compact
transverse strip with the signed logarithmic radius bound. -/
theorem periodicFrameCurvature_log_moments {Ω δ:ℝ} {g:MetricField}
    {Γ:E4→ℝ} {k₀:E4→E4} (hg:SubsonicExtremalCollarVacuum S Ω g Γ k₀ δ) (hΩ:Ω≠0)
    {ε:ℝ} (hε:0<ε) {W:Set E} (hW:IsOpen W) {A:Set E4} (hA:IsOpen A)
    {F:ℝ→E→FrameColumns}
    (hcover:∀ z:E,proj4 z∈A→z 0∈Ioo (-HorizonShell4.period Ω) (2*HorizonShell4.period Ω)→z∈W)
    (hF:ContDiffOn ℝ ∞ (fun p:ℝ×E=>F p.1 p.2) (Ioo (-ε) ε×ˢ W))
    (hinit:∀ z∈W,F 0 z=e)
    (hdom:∀ r∈Ioo (-ε) ε,∀ z∈W,z+r • e 1∈c.spacetimeDomain)
    (hode:∀ r∈Ioo (-ε) ε,∀ z∈W,∀ i a:I,
      HasDerivAt (fun t=>F t z i a) (c.radialParallelRhs g z (r,F r z i) a) r)
    {α:Type*} [MeasurableSpace α] (ν:Measure α) [IsFiniteMeasure ν]
    {t₀:ℝ} (ht₀:0≤t₀) {K:Set E} (hK:IsCompact K)
    (hKV:K⊆radialCylinder (proj4 ⁻¹' A) ε) (φ:ℝ×α→E) (hφMeas:Measurable φ)
    (hφ:∀ t≥t₀,∀ a,φ (t,a)∈K) {M:ℝ}
    (hr:∀ t≥t₀,∀ a,|(φ (t,a)) 1|≤M*Real.exp (-t))
    (hrn:∀ t≥t₀,∀ a,(φ (t,a)) 1≠0) (n:ℕ) (k:I) (j:Fin 3→I) :
    let u:E→ℝ:=fun z=>ordinaryGeneratorDerivative
      (fun y=>c.affineFrameRiemann g (c.periodicBoostedFrame (HorizonShell4.period_pos hΩ) Γ F y) y) z k j
    ((∫⁻ p, ENNReal.ofReal ((1+Real.exp p.1)^n)*ENNReal.ofReal ((u (φ p))^2)
      ∂((volume.restrict (Ici t₀)).prod ν)) < (⊤:ℝ≥0∞)) ∧
    ∀ i:I, (∫⁻ p,ENNReal.ofReal ((1+Real.exp p.1)^n)*
      ENNReal.ofReal ((fderiv ℝ u (φ p) (c.chartScaledFrame Γ (φ p) i))^2)
      ∂((volume.restrict (Ici t₀)).prod ν)) < (⊤:ℝ≥0∞) := by
  obtain ⟨⟨v,hv,hve⟩,hder⟩:=c.periodicFrameCurvature_flat_extensions hg hΩ hε hW hA
    hcover hF hinit hdom hode k j
  refine ⟨hv.logCylinder_actual_square_moments ν ht₀ (hA.preimage continuous_proj4)
    hve hK hKV φ hφMeas hφ hr hrn n,?_⟩
  intro i
  obtain ⟨w,hw,hwe⟩:=hder i
  exact hw.logCylinder_actual_square_moments ν ht₀ (hA.preimage continuous_proj4)
    hwe hK hKV φ hφMeas hφ hr hrn n

/-- The polynomial energies of the genuine curvature derivative on
both signed logarithmic charts, for every compact transverse strip.
All calibration, radius and measurability conditions in the abstract
tail estimate are now supplied by the actual chart. -/
theorem periodicFrameCurvature_signedLog_moments {Ω δ:ℝ} {g:MetricField}
    {Γ:E4→ℝ} {k₀:E4→E4} (hg:SubsonicExtremalCollarVacuum S Ω g Γ k₀ δ) (hΩ:Ω≠0)
    {ε:ℝ} (hε:0<ε) {W:Set E} (hW:IsOpen W) {A:Set E4} (hA:IsOpen A)
    {F:ℝ→E→FrameColumns}
    (hcover:∀ z:E,proj4 z∈A→z 0∈Ioo (-HorizonShell4.period Ω) (2*HorizonShell4.period Ω)→z∈W)
    (hF:ContDiffOn ℝ ∞ (fun p:ℝ×E=>F p.1 p.2) (Ioo (-ε) ε×ˢ W))
    (hinit:∀ z∈W,F 0 z=e)
    (hdom:∀ r∈Ioo (-ε) ε,∀ z∈W,z+r • e 1∈c.spacetimeDomain)
    (hode:∀ r∈Ioo (-ε) ε,∀ z∈W,∀ i a:I,
      HasDerivAt (fun t=>F t z i a) (c.radialParallelRhs g z (r,F r z i) a) r)
    {α:Type*} [MeasurableSpace α] (ν:Measure α) [IsFiniteMeasure ν]
    {t₀:ℝ} (ht₀:0≤t₀) {K₀:Set E} (hK₀:IsCompact K₀)
    (hK₀V:K₀⊆radialCylinder (proj4 ⁻¹' A) ε) (b:α→E) (hb:Measurable b)
    (hbK:∀ a,b a∈K₀) (hb0:∀ a,b a 1=0)
    {sgn:ℝ} (hs:|sgn|=1) {K:Set E} (hK:IsCompact K)
    (hKV:K⊆radialCylinder (proj4 ⁻¹' A) ε)
    (hφ:∀ t≥t₀,∀ a,c.chartAffineFromLog Γ sgn (b a+t • e 1)∈K)
    (n:ℕ) (k:I) (j:Fin 3→I) :
    let φ:ℝ×α→E:=fun p=>c.chartAffineFromLog Γ sgn (b p.2+p.1 • e 1)
    let u:E→ℝ:=fun z=>ordinaryGeneratorDerivative
      (fun y=>c.affineFrameRiemann g (c.periodicBoostedFrame (HorizonShell4.period_pos hΩ) Γ F y) y) z k j
    ((∫⁻ p, ENNReal.ofReal ((1+Real.exp p.1)^n)*ENNReal.ofReal ((u (φ p))^2)
      ∂((volume.restrict (Ici t₀)).prod ν)) < (⊤:ℝ≥0∞)) ∧
    ∀ i:I, (∫⁻ p,ENNReal.ofReal ((1+Real.exp p.1)^n)*
      ENNReal.ofReal ((fderiv ℝ u (φ p) (c.chartScaledFrame Γ (φ p) i))^2)
      ∂((volume.restrict (Ici t₀)).prod ν)) < (⊤:ℝ≥0∞) := by
  obtain ⟨_,_,hGO⟩:=c.periodicRadialFrame_spec hg.toGaussianNullVacuumData4 hΩ hε
    hW hA hcover hF hinit hdom hode
  have hsub:radialCylinder (proj4 ⁻¹' A) ε⊆c.spacetimeDomain:=by
    intro z hz
    have hh:=(hGO (z 1) (abs_lt.mp hz.2) (radialScale 0 z) hz.1).1
    rwa [radialScale_zero_reconstruct] at hh
  obtain ⟨hm,M,_,hr,hrn⟩:=c.chartAffineFromLog_product_tail_data hg hsub hK₀ hK₀V b hb hbK hb0 hs
  exact c.periodicFrameCurvature_log_moments hg hΩ hε hW hA hcover hF hinit hdom hode
    ν ht₀ hK hKV _ hm hφ (fun t _ a=>hr t a) (fun t _ a=>hrn t a) n k j

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
