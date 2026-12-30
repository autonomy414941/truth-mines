/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceBundleDirectional5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeStationaryDivergence5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

def nativeTensorPartial5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Vec5→E) (j : Fin 5) (x : Vec5) : E :=
  fderiv ℝ f x (basisVec5 j)

lemma nativeTensorPartial_smooth5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Vec5} (hu : IsOpen U) {f : Vec5→E} (hf : ContDiffOn ℝ ∞ f U) (j : Fin 5) :
    ContDiffOn ℝ ∞ (nativeTensorPartial5 f j) U :=
  (hf.fderiv_of_isOpen hu (by simp)).clm_apply contDiffOn_const

lemma nativeTensorPartial_comm5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Vec5→E} {x : Vec5} (hf : ContDiffAt ℝ ∞ f x) (i j : Fin 5) :
    nativeTensorPartial5 (nativeTensorPartial5 f j) i x=nativeTensorPartial5 (nativeTensorPartial5 f i) j x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by simp : 1+1≤(∞:ℕ∞ω))).differentiableAt (by simp)
  unfold nativeTensorPartial5
  rw [fderiv_clm_apply hd (differentiableAt_const (basisVec5 j)),
    fderiv_clm_apply hd (differentiableAt_const (basisVec5 i))]
  have hj : fderiv ℝ (fun _ : Vec5=>basisVec5 j) x=0 := (hasFDerivAt_const (basisVec5 j) x).fderiv
  have hi : fderiv ℝ (fun _ : Vec5=>basisVec5 i) x=0 := (hasFDerivAt_const (basisVec5 i) x).fderiv
  rw [hj,hi]
  simpa only [ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply] using
    (hf.isSymmSndFDerivAt (by simp)).eq (basisVec5 i) (basisVec5 j)

lemma nativeTensorPartial_clm5 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : E→L[ℝ]F)
    {f : Vec5→E} {x : Vec5} (hf : DifferentiableAt ℝ f x) (j : Fin 5) :
    nativeTensorPartial5 (fun z=>K (f z)) j x=K (nativeTensorPartial5 f j x) := by
  change fderiv ℝ (K ∘ f) x (basisVec5 j)=_
  rw [fderiv_comp x K.differentiableAt hf,ContinuousLinearMap.comp_apply,ContinuousLinearMap.fderiv]
  rfl

lemma nativeTensorPartial_time_commutes5 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set Vec5} (hu : IsOpen U) {f : Vec5→E} (hf : ContDiffOn ℝ ∞ f U)
    (K : E→L[ℝ]E) (h0 : ∀ z∈U,nativeTensorPartial5 f 0 z=K (f z))
    {x : Vec5} (hx : x∈U) (j : Fin 5) :
    nativeTensorPartial5 (nativeTensorPartial5 f j) 0 x=K (nativeTensorPartial5 f j x) := by
  have h := hf.contDiffAt (hu.mem_nhds hx)
  have he : nativeTensorPartial5 f 0=ᶠ[𝓝 x] fun z=>K (f z) := by
    filter_upwards [hu.mem_nhds hx] with z hz using h0 z hz
  rw [nativeTensorPartial_comm5 h 0 j]
  unfold nativeTensorPartial5 at *
  rw [he.fderiv_eq]
  exact nativeTensorPartial_clm5 K (h.differentiableAt (by simp)) j

/-- Vector-valued scalar flux for the entire positive tensor fibre.
This is the literal derivative of each component, with no
connection correction hidden in its definition. -/
def nativePackedScalarFlux5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Sym2Field5) (f : Vec5→E) (i : Fin 5) (x : Vec5) : E :=
  ∑ j : Fin 5,(nativeMetricDensity5 g x*(g x)⁻¹ i j) • nativeTensorPartial5 f j x

lemma nativeFibre_sum_apply5 {ι : Type*} {n : ℕ} (s : Finset ι)
    (f : ι→NativeTensorFibre5 n) (p : NativeTensorIndex5 n) :
    (∑ i∈s,f i) p=∑ i∈s,f i p := by
  let P:=EuclideanSpace.proj (𝕜:=ℝ) p
  change P (∑ i∈s,f i)=∑ i∈s,P (f i)
  exact map_sum P f s

lemma nativePackedScalarFlux_apply5 {n : ℕ} (g : Sym2Field5)
    {f : Vec5→NativeTensorFibre5 n} {x : Vec5} (hf : DifferentiableAt ℝ f x)
    (i : Fin 5) (p : NativeTensorIndex5 n) :
    nativePackedScalarFlux5 g f i x p=nativeScalarFlux5 g (fun z=>f z p) x i := by
  unfold nativePackedScalarFlux5 nativeTensorPartial5 nativeScalarFlux5 pderiv5 Coordinate.partialAlong
  change (∑ j : Fin 5,(nativeMetricDensity5 g x*(g x)⁻¹ i j) • fderiv ℝ f x (basisVec5 j)) p=_
  simp only [nativeFibre_sum_apply5,PiLp.smul_apply,smul_eq_mul,nativeTensorFibre_fderiv_apply5 hf,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _=>by ring

lemma nativePackedScalarFlux_smooth5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Vec5} (hu : IsOpen U) {g : Sym2Field5} {f : Vec5→E}
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun z=>g z i j) U)
    (hd : ∀ z∈U,(g z).det≠0) (hf : ContDiffOn ℝ ∞ f U) (i : Fin 5) :
    ContDiffOn ℝ ∞ (nativePackedScalarFlux5 g f i) U :=
  ContDiffOn.sum fun j _=>((nativeMetricDensity_smooth5 hg hd).mul (Coordinate.smooth_inv hg hd i j)).smul
    (nativeTensorPartial_smooth5 hu hf j)

/-- Time flux derivative in the true stationary chart: it is a
constant skew action on the whole flux, not zero. Mixed derivative
symmetry and stationary metric coefficients give the equality. -/
theorem nativePackedScalarFlux_timeDerivative5 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {f : Vec5→E} (hf : ContDiffOn ℝ ∞ f (nativeNonzeroCalibratedDomain5 S g))
    (K : E→L[ℝ]E) (h0 : ∀ z∈nativeNonzeroCalibratedDomain5 S g,nativeTensorPartial5 f 0 z=K (f z))
    {x : Vec5} (hx : x∈nativeNonzeroCalibratedDomain5 S g) (i : Fin 5) :
    nativeTensorPartial5 (nativePackedScalarFlux5 (stationaryChartMetric5 Ω₁ Ω₂ g) f i) 0 x=
      K (nativePackedScalarFlux5 (stationaryChartMetric5 Ω₁ Ω₂ g) f i x) := by
  let G:=stationaryChartMetric5 Ω₁ Ω₂ g
  let U:=nativeNonzeroCalibratedDomain5 S g
  let C:=fun j : Fin 5=>fun z=>nativeMetricDensity5 G z*(G z)⁻¹ i j
  have hG := stationaryChartMetric5_vacuum D.vacuum Ω₁ Ω₂
  have hgd : ∀ z∈S.collarDomain5,(G z).det≠0 := fun z hz=>(hG.lorentzian z hz).det_neg.ne
  have hs (j : Fin 5) : ContDiffOn ℝ ∞ (C j) S.collarDomain5 :=
    (nativeMetricDensity_smooth5 hG.smooth hgd).mul (Coordinate.smooth_inv hG.smooth hgd i j)
  have hC0 (j : Fin 5) : pderiv5 0 (C j) x=0 := by
    apply pderiv5_stationary_zero5 (hs j) _ hx.1
    intro t z hz
    unfold C nativeMetricDensity5 G
    rw [stationaryChartMetric5_time_translation D.vacuum D.killing_T t hz]
  have hu:=nativeNonzeroCalibratedDomain_open5 D
  have hC (j : Fin 5) := ((hs j).contDiffAt (S.isOpen_collarDomain5.mem_nhds hx.1)).differentiableAt (by simp)
  have hd (j : Fin 5) := (((nativeTensorPartial_smooth5 hu hf j).contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp))
  unfold nativeTensorPartial5 nativePackedScalarFlux5
  change fderiv ℝ (fun z=>∑ j : Fin 5,C j z • nativeTensorPartial5 f j z) x (basisVec5 0)=_
  rw [fderiv_fun_sum (A:=fun j z=>C j z • nativeTensorPartial5 f j z)
    (fun j _=>(hC j).smul (hd j)),_root_.sum_apply,map_sum]
  have he (j : Fin 5) : fderiv ℝ (fun z=>C j z • nativeTensorPartial5 f j z) x (basisVec5 0)=
      C j x • K (nativeTensorPartial5 f j x) := by
    rw [fderiv_fun_smul (hC j) (hd j)]
    simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply]
    change C j x • nativeTensorPartial5 (nativeTensorPartial5 f j) 0 x+
      pderiv5 0 (C j) x • nativeTensorPartial5 f j x=_
    rw [nativeTensorPartial_time_commutes5 hu hf K h0 hx,hC0,zero_smul,add_zero]
  simp_rw [he,map_smul]
  rfl

lemma nativeStationaryBoostedTensor_packedTime5 {n : ℕ}
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {T : Vec5→Fin 5→(Fin n→Fin 5)→ℝ}
    (hT : ∀ k i,ContDiffOn ℝ ∞ (fun z=>T z k i) S.collarDomain5)
    (hTi : ∀ s : ℝ,∀ x∈S.collarDomain5,T (x+s • basisVec5 0)=T x)
    {x : Vec5} (hx : x∈nativeNonzeroCalibratedDomain5 S g) :
    let t:=fun z=>packNativeTensor5 (frameTensor (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ z) (T z))
    nativeTensorPartial5 t 0 x=nativeTensorSlotCLM5 (nativeRotationGenerator5 Ω₁ Ω₂) (t x) := by
  intro t
  have ht : ContDiffOn ℝ ∞ t (nativeNonzeroCalibratedDomain5 S g) :=
    nativePackedTensor_smooth5 (frameTensor_smooth5 (nativeStationaryBoost_smooth5 D)
      (fun z hz=>nativeStationaryBoost_det_ne5 D hz) (fun k i=>(hT k i).mono fun _ hz=>hz.1))
  have ht' := ((ht.contDiffAt ((nativeNonzeroCalibratedDomain_open5 D).mem_nhds hx)).differentiableAt (by simp))
  ext p
  unfold nativeTensorPartial5
  rw [nativeTensorFibre_fderiv_apply5 ht',nativeTensorSlotCLM_apply5]
  exact nativeStationaryBoostedTensor_timeDerivative5 D hT hTi hx p.1 p.2

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

