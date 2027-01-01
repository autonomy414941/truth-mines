/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeStationaryReferenceWave5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceDensityChange5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

/-- Exact time-zero logarithmic wave reduction with the actual,
uniformly bounded physical density discrepancy. This is the
divergence operator used by the bundle Rellich estimate. -/
theorem nativeStationaryReferenceLogWave_eq5 {n : ℕ}
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    (hC : collingPosConst5 S g≠0)
    {T : Vec5→Fin 5→(Fin n→Fin 5)→ℝ}
    (hT : ∀ k i,ContDiffOn ℝ ∞ (fun z=>T z k i) S.collarDomain5)
    (hTi : ∀ s : ℝ,∀ x∈S.collarDomain5,T (x+s • basisVec5 0)=T x)
    {X : Vec4} (hx : X∈nativeSignedShell4 S) :
    let G:=stationaryChartMetric5 Ω₁ Ω₂ g
    let t:=fun z=>packNativeTensor5 (frameTensor (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ z) (T z))
    let u:=fun z=>t (embed4_5 0 z)
    let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)
    let F:=nativeReferenceSliceFlux5 S g Ω₁ Ω₂ H u
    (collingFactor4 S g X/collingPosConst5 S g) • nativePackedScalarWave5 G t (embed4_5 0 X)=
      nativeBundleDivergence4 (nativeLogDensity4 S)
        (nativeReferenceBase4 S g Ω₁ Ω₂) (nativeReferenceSpin4 S g Ω₁ Ω₂) F X+
      ∑ i : Fin 5,nativeDensityLogCorrection4 S g Ω₁ Ω₂ i X • F i X := by
  intro G t u H F
  have h := nativeStationaryReferenceWave_eq5 D hAs hBs hA hB hC hT hTi hx
  change _=nativeBundleDivergence4 (nativePhysicalWaveDensity4 S g)
    (nativeReferenceBase4 S g Ω₁ Ω₂) (nativeReferenceSpin4 S g Ω₁ Ω₂) F X at h
  rw [h]
  have hu := (nativeSignedShell_open4 S).mem_nhds hx
  have hr : calR4 S g X≠0:=div_ne_zero hx.2 (collingFactor4_pos S g X).ne'
  have hρ:=((contDiffOn_calR4 D).contDiffAt (S.isOpen_shell.mem_nhds hx.1)).differentiableAt (by simp)
  have hκ:=((nativePhysicalDensityCorrection_smooth4 D).contDiffAt (S.isOpen_shell.mem_nhds hx.1)).differentiableAt (by simp)
  have hp : DifferentiableAt ℝ (nativePhysicalWeight4 S g) X := (hρ.abs hr).mul hκ
  have hp0 : nativePhysicalWeight4 S g X≠0 :=
    mul_ne_zero (abs_ne_zero.mpr hr) (nativePhysicalDensityCorrection_pos4 D hx.1).ne'
  exact nativeBundleDivergence_density_change4 _ F
    (((nativeLogDensity_smooth4 S).contDiffAt hu).differentiableAt (by simp)) hp
    (fun i=>((nativeReferenceBase_smooth4 D i).contDiffAt hu).differentiableAt (by simp))
    (nativeLogDensity_pos4 S hx).ne' hp0

lemma nativeStationaryFrame_referenceDirectional5 {n : ℕ}
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {T : Vec5→Fin 5→(Fin n→Fin 5)→ℝ}
    (hT : ∀ k i,ContDiffOn ℝ ∞ (fun z=>T z k i) S.collarDomain5)
    (hTi : ∀ s : ℝ,∀ x∈S.collarDomain5,T (x+s • basisVec5 0)=T x)
    {X : Vec4} (hx : X∈nativeSignedShell4 S) (a k : Fin 5) (i : Fin n→Fin 5) :
    let t:=fun z=>frameTensor (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ z) (T z)
    let u:=fun z=>packNativeTensor5 (t (embed4_5 0 z))
    frameDirectional5 (nativeStationaryBoostFrame5 S g Ω₁ Ω₂) (fun z=>t z k i) (embed4_5 0 X) a=
      ∑ j : Fin 5,nativeReferenceChangeMatrix5 S (embed4_5 0 X) j a*
        nativeBundleDirectional4 (nativeReferenceBase4 S g Ω₁ Ω₂ j)
          (nativeReferenceSpin4 S g Ω₁ Ω₂ j) u X (k,i) := by
  intro t u
  let x:=embed4_5 0 X
  let Q:=nativeReferenceDerivativeMatrix5 S g Ω₁ Ω₂ X
  let A:=nativeReferenceChangeMatrix5 S x
  have he := nativeReferenceDerivativeMatrix_factor5 D (embedSection_maps S hx.1) (embed4_5_zero 0 X)
  rw [proj4_embed4_5] at he
  change Q*A=nativeStationaryBoostFrame5 S g Ω₁ Ω₂ x at he
  unfold frameDirectional5
  rw [←he]
  have hd (j : Fin 5) :
      nativeBundleDirectional4 (nativeReferenceBase4 S g Ω₁ Ω₂ j) (nativeReferenceSpin4 S g Ω₁ Ω₂ j)
        u X (k,i)=∑ l : Fin 5,Q l j*pderiv5 l (fun z=>t z k i) x :=
    nativeReferenceBundleDirectional_eq5 D hT hTi hx j k i
  simp only [Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [hd,Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _=>by ring

/-- Exact frame-contracted wave including the true connection errors
on every tensor slot. There is no covariant derivative of the input
beyond first order in this error. -/
theorem nativeMovingTensorWave_scalar_error5 {n : ℕ}
    {U : Set Vec5} (hu : IsOpen U) {g B : Sym2Field5}
    {T : Vec5→Fin 5→(Fin n→Fin 5)→ℝ}
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun z=>g z i j) U) (hdg : ∀ z∈U,(g z).det≠0)
    (hB : ∀ i j,ContDiffOn ℝ ∞ (fun z=>B z i j) U) (hdB : ∀ z∈U,(B z).det≠0)
    (hC : ∀ a i j,ContDiffOn ℝ ∞ (fun z=>movingFrameConnection5 g B z a i j) U)
    (hT : ∀ k i,ContDiffOn ℝ ∞ (fun z=>T z k i) U)
    {x : Vec5} (hx : x∈U) (k : Fin 5) (i : Fin n→Fin 5) :
    let t:=fun z=>frameTensor (B z) (T z)
    frameTensor (B x) (nativeTensorWave5 g T x) k i=
      nativeScalarWave5 g (fun z=>t z k i) x+
      ∑ a : Fin 5,∑ b : Fin 5,(nativeFrameMetric5 g B x)⁻¹ a b*frameTensorWaveError5 g B t x a b k i := by
  intro t
  have ht := frameTensor_smooth5 hB hdB hT
  rw [←nativeMovingTensorWave_eq5 hu hg hdg hB hdB hT hx k i]
  simp_rw [movingFrameSecondDerivative_error5 hu g hB hC ht hx,mul_add,Finset.sum_add_distrib]
  rw [nativeMovingScalarWave_eq5 hu g hB hdB (ht k i) hx (hdg x hx)]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
