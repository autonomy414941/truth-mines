/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBundleTemporalFlux5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePhysicalDensityBounds5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

def nativePackedScalarWave5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Sym2Field5) (f : Vec5→E) (x : Vec5) : E :=
  ∑ i : Fin 5,∑ j : Fin 5,(g x)⁻¹ i j •
    (nativeTensorPartial5 (nativeTensorPartial5 f j) i x-
      ∑ k : Fin 5,christoffel5 g x k i j • nativeTensorPartial5 f k x)

lemma nativeTensorPartial_comp5 {n : ℕ} {U : Set Vec5} (hu : IsOpen U)
    {f : Vec5→NativeTensorFibre5 n} (hf : ContDiffOn ℝ ∞ f U)
    {x : Vec5} (hx : x∈U) (j : Fin 5) (p : NativeTensorIndex5 n) :
    nativeTensorPartial5 f j x p=pderiv5 j (fun z=>f z p) x :=
  nativeTensorFibre_fderiv_apply5 ((hf.contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)) _ _

lemma nativeTensorPartial2_comp5 {n : ℕ} {U : Set Vec5} (hu : IsOpen U)
    {f : Vec5→NativeTensorFibre5 n} (hf : ContDiffOn ℝ ∞ f U)
    {x : Vec5} (hx : x∈U) (i j : Fin 5) (p : NativeTensorIndex5 n) :
    nativeTensorPartial5 (nativeTensorPartial5 f j) i x p=pderiv5 i (pderiv5 j (fun z=>f z p)) x := by
  rw [nativeTensorPartial_comp5 hu (nativeTensorPartial_smooth5 hu hf j) hx i p]
  apply pderiv5_congr_nhds
  filter_upwards [hu.mem_nhds hx] with z hz
  exact nativeTensorPartial_comp5 hu hf hz j p

lemma nativePackedScalarWave_apply5 {n : ℕ} {U : Set Vec5} (hu : IsOpen U)
    (g : Sym2Field5) {f : Vec5→NativeTensorFibre5 n} (hf : ContDiffOn ℝ ∞ f U)
    {x : Vec5} (hx : x∈U) (p : NativeTensorIndex5 n) :
    nativePackedScalarWave5 g f x p=nativeScalarWave5 g (fun z=>f z p) x := by
  unfold nativePackedScalarWave5 nativeScalarWave5
  simp only [nativeFibre_sum_apply5,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,nativeTensorPartial2_comp5 hu hf hx,
    nativeTensorPartial_comp5 hu hf hx]

lemma nativePackedScalarWave_divergence5 {n : ℕ}
    {U : Set Vec5} (hu : IsOpen U) {g : Sym2Field5} {f : Vec5→NativeTensorFibre5 n}
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun z=>g z i j) U)
    (hs : ∀ z∈U,(g z).IsSymm) (hd : ∀ z∈U,(g z).det≠0)
    (hf : ContDiffOn ℝ ∞ f U) {x : Vec5} (hx : x∈U) :
    nativeMetricDensity5 g x • nativePackedScalarWave5 g f x=
      ∑ i : Fin 5,nativeTensorPartial5 (nativePackedScalarFlux5 g f i) i x := by
  ext p
  have hfp : ContDiffOn ℝ ∞ (fun z=>f z p) U := (EuclideanSpace.proj (𝕜:=ℝ) p).contDiff.comp_contDiffOn hf
  simp only [PiLp.smul_apply,smul_eq_mul,nativePackedScalarWave_apply5 hu g hf hx,nativeFibre_sum_apply5]
  rw [nativeScalarWave_divergence5 hu hg hfp hs hd hx]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [nativeTensorPartial_comp5 hu (nativePackedScalarFlux_smooth5 hu hg hd hf i) hx i p]
  apply pderiv5_congr_nhds
  filter_upwards [hu.mem_nhds hx] with z hz
  exact (nativePackedScalarFlux_apply5 g ((hf.contDiffAt (hu.mem_nhds hz)).differentiableAt (by simp)) i p).symm

/-- The exact density for the normalized wave operator. It is the
reference logarithmic measure times the explicit radial factor and
strictly positive smooth discrepancy established earlier. -/
def nativePhysicalWaveDensity4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (X : Vec4) : ℝ :=
  |calR4 S g X| * nativePhysicalDensityCorrection4 S g X * nativeLogDensity4 S X

lemma nativePhysicalWaveDensity_identity4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} (a b : ℝ) {X : Vec4}
    (hx : X∈nativeSignedShell4 S) :
    nativePhysicalWaveDensity4 S g X=
      nativeMetricDensity5 (stationaryChartMetric5 a b g) (embed4_5 0 X)/collingFactor4 S g X := by
  unfold nativePhysicalWaveDensity4
  rw [nativePhysicalDensityCorrection_identity4 a b hx]
  ring

lemma nativePhysicalWaveDensity_smooth4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) :
    ContDiffOn ℝ ∞ (nativePhysicalWaveDensity4 S g) (nativeSignedShell4 S) := by
  have hρ : ContDiffOn ℝ ∞ (calR4 S g) (nativeSignedShell4 S) :=
    (contDiffOn_calR4 D).mono fun _ hz=>hz.1
  unfold nativePhysicalWaveDensity4
  exact ((hρ.abs (fun z hz=>div_ne_zero hz.2 (collingFactor4_pos S g z).ne')).mul
    ((nativePhysicalDensityCorrection_smooth4 D).mono fun _ hz=>hz.1)).mul (nativeLogDensity_smooth4 S)

lemma nativeReferenceBase_smooth4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (i : Fin 5) :
    ContDiffOn ℝ ∞ (nativeReferenceBase4 S g Ω₁ Ω₂ i) (nativeSignedShell4 S) := by
  have he : nativeReferenceBase4 S g Ω₁ Ω₂ i=fun z=>
      nativeReferenceSpatialDirection4 S g (proj4 (basisVec5 i)) z-
        ((basisVec5 i) 0/calR4 S g z) • stationaryTorusGen4 Ω₁ Ω₂ z := by
    funext z
    unfold nativeReferenceBase4
    rw [nativeReferenceDerivativeCLM_apply5,proj4_embed4_5]
  rw [he]
  exact ((nativeReferenceSpatialDirection_smooth4 D _).mono fun _ hz=>hz.1).sub
    ((contDiffOn_const.div ((contDiffOn_calR4 D).mono fun _ hz=>hz.1)
      (fun z hz=>div_ne_zero hz.2 (collingFactor4_pos S g z).ne')).smul
      (stationaryTorusGen4_smooth5 Ω₁ Ω₂).contDiffOn)

lemma nativeReferenceSpin_smooth4 {n : ℕ}
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (i : Fin 5) :
    ContDiffOn ℝ ∞ (nativeReferenceSpin4 (n:=n) S g Ω₁ Ω₂ i) (nativeSignedShell4 S) := by
  unfold nativeReferenceSpin4
  simp_rw [nativeReferenceDerivativeMatrix_time_entry5]
  exact (contDiffOn_const.div ((contDiffOn_calR4 D).mono fun _ hz=>hz.1)
      (fun z hz=>div_ne_zero hz.2 (collingFactor4_pos S g z).ne')).smul contDiffOn_const

lemma nativeBundleDirectional_smooth4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Vec4} (hu : IsOpen U) {X : Vec4→Vec4} {A : Vec4→E→L[ℝ]E} {f : Vec4→E}
    (hX : ContDiffOn ℝ ∞ X U) (hA : ContDiffOn ℝ ∞ A U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (nativeBundleDirectional4 X A f) U :=
  (((hf.fderiv_of_isOpen hu (by simp)).clm_apply hX).add (hA.clm_apply hf))

/-- Scalar-density divergence expressed using actual ambient vector
fields and arbitrary fibre-valued flux. The time spin term is
handled separately by the true stationary time differentiation. -/
lemma nativeSpatialFlux_product4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Vec4→ℝ} {X : Vec4→Vec4} {F : Vec4→E} {x : Vec4}
    (hμ : DifferentiableAt ℝ μ x) (hX : DifferentiableAt ℝ X x) (hF : DifferentiableAt ℝ F x) :
    (∑ j : Fin 4,fderiv ℝ (fun z=>(μ z*X z j) • F z) x (basisVec4 j))=
      μ x • fderiv ℝ F x (X x)+nativeDivergence4 (fun z=>μ z • X z) x • F x := by
  have h (j : Fin 4) : DifferentiableAt ℝ (fun z=>X z j) x := (proj4CLM j).differentiableAt.comp x hX
  have he (j : Fin 4) : (fun z=>μ z*X z j)=(fun z=>(μ z • X z) j) := rfl
  have hd (j : Fin 4) : fderiv ℝ (fun z=>(μ z*X z j) • F z) x (basisVec4 j)=
      (μ x*X x j) • fderiv ℝ F x (basisVec4 j)+
        fderiv ℝ (fun z=>μ z*X z j) x (basisVec4 j) • F x := by
    have hc : DifferentiableAt ℝ (fun z=>μ z*X z j) x :=
      (hμ.hasFDerivAt.fun_mul (h j).hasFDerivAt).differentiableAt
    rw [fderiv_fun_smul hc hF]
    simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply]
  simp only [hd,Finset.sum_add_distrib]
  have hXsum : fderiv ℝ F x (X x)=∑ j : Fin 4,X x j • fderiv ℝ F x (basisVec4 j) := by
    conv_lhs=>rw [vec4_eq_sum_basis (X x),map_sum]
    simp [map_smul]
  rw [hXsum,Finset.smul_sum]
  simp_rw [smul_smul,←Finset.sum_smul,he]
  unfold nativeDivergence4
  rfl

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

