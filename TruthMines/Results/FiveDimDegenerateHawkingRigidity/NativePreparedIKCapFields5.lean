/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePreparedIKWaveBounds5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeLimitCutoff5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBundleOrbitCutoff5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBundleOrbitEnergyBridge5

@[expose] public noncomputable section

open Filter Finset Function Set
open scoped ContDiff BigOperators Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing IKFive TruthMines.Core.Geometry.Lorentzian.CoordinateTensor IKTransportExpr5

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

/-- The physical weight, extended by its literal zero cutoff. -/
def nativePreparedCapWeight4 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (δ η τ t₀ a : ℝ) (N : ℕ) (X : Vec4) : ℝ :=
  nativeCappedAmplitude4 S g δ η τ t₀ X * nativeLimitCutoff4 S g a N X

def nativePreparedCapW4 (P : NativePreparedIK5 S g Ω₁ Ω₂)
    (δ η τ t₀ a : ℝ) (N : ℕ) (X : Vec4) : NativeTensorFibre5 3 :=
  nativePreparedCapWeight4 S g δ η τ t₀ a N X • nativePreparedWFrame4 P X

def nativePreparedCapB4 (P : NativePreparedIK5 S g Ω₁ Ω₂)
    (δ η τ t₀ a : ℝ) (N : ℕ) (X : Vec4) : NativeTensorFibre5 1 :=
  nativePreparedCapWeight4 S g δ η τ t₀ a N X • nativePreparedYFrame4 P .B X

def nativePreparedCapTensor5 (P : NativePreparedIK5 S g Ω₁ Ω₂)
    (δ η τ t₀ a : ℝ) (N : ℕ) : Tensor13Field5 :=
  nativeOrbitWeighted13_5 S g Ω₁ Ω₂
    (nativePreparedCapWeight4 S g δ η τ t₀ a N ∘ proj4)
    (ikModifiedCurvature5 (stationaryChartMetric5 Ω₁ Ω₂ g) (torusLinGen5 Ω₁ Ω₂) P.aux)

def nativePreparedCapDeform5 (P : NativePreparedIK5 S g Ω₁ Ω₂)
    (δ η τ t₀ a : ℝ) (N : ℕ) : Vec5→Fin 5→Fin 5→ℝ :=
  nativeOrbitWeighted11_5 S g Ω₁ Ω₂
    (nativePreparedCapWeight4 S g δ η τ t₀ a N ∘ proj4)
    (ikDeformB5 (stationaryChartMetric5 Ω₁ Ω₂ g) (torusLinGen5 Ω₁ Ω₂) P.aux)

lemma nativePreparedCapWeight_zero5
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (δ η τ t₀ a : ℝ) (N : ℕ)
    (hsmall : ∀ X∈S.U_shell, |calR4 S g X|≤Real.exp (a+1) → X∈compactNativeShell S)
    {X : Vec4} (hX : X∉nativeLimitBand5 S g (-(N:ℝ)) (a+1)) :
    nativePreparedCapWeight4 S g δ η τ t₀ a N X=0 := by
  unfold nativePreparedCapWeight4
  rw [image_eq_zero_of_notMem_tsupport (fun hx=>hX (nativeLimitCutoff4_support5 D a N hsmall hx)),mul_zero]

lemma nativePreparedCapWeight_rotation5 (δ η τ t₀ a : ℝ) (N : ℕ) (b c : ℝ)
    {z : Vec5} (hz : z∈S.collarDomain5) :
    (nativePreparedCapWeight4 S g δ η τ t₀ a N ∘ proj4) (rotT2_5 b c z)=
      (nativePreparedCapWeight4 S g δ η τ t₀ a N ∘ proj4) z := by
  have hr : calR4 S g (rotT2_4 b c (proj4 z))=calR4 S g (proj4 z) := by
    unfold calR4
    rw [S.rot_invariant_r b c _ hz,collingFactor4_rotation5 S g b c hz]
  simp only [Function.comp_apply,rotT2_5,proj4_embed4_5,nativePreparedCapWeight4,
    nativeCappedAmplitude4,nativeCalibratedLog4,hr,nativeLimitCutoff4_rotation5 S g a N b c hz]

lemma nativePreparedCapBand_rotation5 (a : ℝ) (N : ℕ)
    (hsmall : ∀ X∈S.U_shell, |calR4 S g X|≤Real.exp (a+1) → X∈compactNativeShell S)
    (b c : ℝ) (X : Vec4) (hx : X∈nativeLimitBand5 S g (-(N:ℝ)) (a+1)) :
    rotT2_4 b c X∈nativeLimitBand5 S g (-(N:ℝ)) (a+1) := by
  have hs := nativeLimitBand_signed5 S g (-(N:ℝ)) (a+1) hx
  have hr : calR4 S g (rotT2_4 b c X)=calR4 S g X := by
    unfold calR4
    rw [S.rot_invariant_r b c _ hs.1,collingFactor4_rotation5 S g b c hs.1]
  exact ⟨hsmall _ (S.rot_invariant_shell b c hs.1) (by rw [hr]; exact hx.2.2),
    by rw [Set.mem_preimage,hr]; exact hx.2⟩

lemma nativePreparedCapWeight_regular5
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (δ η τ t₀ a : ℝ) (N : ℕ)
    (hsmall : ∀ X∈S.U_shell, |calR4 S g X|≤Real.exp (a+1) → X∈compactNativeShell S) :
    let w := nativePreparedCapWeight4 S g δ η τ t₀ a N ∘ proj4
    ContDiffOn ℝ 2 w (nativeNonzeroCalibratedDomain5 S g) ∧
      ∀ z∈S.collarDomain5, calR5 S g z=0 → w =ᶠ[𝓝 z] (fun _=>0) := by
  intro w
  refine ⟨?_,?_⟩
  · have hmaps : MapsTo proj4 (nativeNonzeroCalibratedDomain5 S g) (nativeSignedShell4 S) := by
      intro z hz
      refine ⟨hz.1,fun hr=>hz.2 ?_⟩
      unfold calR5 calR4
      rw [hr,zero_div]
    exact ((nativeCappedAmplitude_contDiff_two4 D δ η τ t₀).mul
      (((nativeLimitCutoff4_smooth_compact5 D a N hsmall).1.of_le (by simp)).contDiffOn)).comp
      (contDiff_proj4.of_le (by simp)).contDiffOn hmaps
  · intro z hz hρ
    let K := nativeLimitBand5 S g (-(N:ℝ)) (a+1)
    have hzK : proj4 z∉K := by
      intro h
      have he := nativeLimitBand_signed5 S g (-(N:ℝ)) (a+1) h
      exact (div_ne_zero he.2 (collingFactor4_pos S g (proj4 z)).ne') hρ
    have hn : ∀ᶠ y in 𝓝 z,proj4 y∉K :=
      contDiff_proj4.continuous.continuousAt
        ((nativeLimitBand_compact5 D (-(N:ℝ)) (a+1)).isClosed.isOpen_compl.mem_nhds hzK)
    filter_upwards [hn] with y hy
    exact nativePreparedCapWeight_zero5 D δ η τ t₀ a N hsmall hy

lemma nativePreparedCapW_pack5 (P : NativePreparedIK5 S g Ω₁ Ω₂)
    (δ η τ t₀ a : ℝ) (N : ℕ) (X : Vec4) :
    packNativeTensor5 (ikTensorField13_5 (nativePreparedCapTensor5 P δ η τ t₀ a N) (embed4_5 0 X))=
      nativePreparedCapW4 P δ η τ t₀ a N X := by
  ext p
  rcases p with ⟨k,i⟩
  have hi : ![i 0,i 1,i 2]=i := by ext j; fin_cases j <;> rfl
  simp only [packNativeTensor_apply5,ikTensorField13_5,nativePreparedCapTensor5,nativeOrbitWeighted13_5,
    nativeFrame13At5,Function.comp_apply,proj4_embed4_5,nativePreparedCapW4,PiLp.smul_apply,smul_eq_mul,
    nativePreparedWFrame4,nativePreparedW5,hi]

lemma nativePreparedCapB_pack5 (P : NativePreparedIK5 S g Ω₁ Ω₂)
    (δ η τ t₀ a : ℝ) (N : ℕ) (X : Vec4) :
    packNativeTensor5 (fun k (i : Fin 1→Fin 5)=>nativePreparedCapDeform5 P δ η τ t₀ a N (embed4_5 0 X) k (i 0))=
      nativePreparedCapB4 P δ η τ t₀ a N X := by
  ext p
  rcases p with ⟨k,i⟩
  have hi : ![i 0]=i := by ext j; fin_cases j; rfl
  simp only [packNativeTensor_apply5,nativePreparedCapDeform5,nativeOrbitWeighted11_5,Function.comp_apply,
    proj4_embed4_5,nativePreparedCapB4,PiLp.smul_apply,smul_eq_mul,nativePreparedYFrame4,hi]
  congr 2
  funext j l
  simp [nativePreparedYCoordinate5,scaleIKTransportData5,ikTransportFieldWeight5,IKTransportEquation5.tag,
    nativeIKTransportData5]

lemma nativePreparedCapTensor_zero5
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂)
    (δ η τ t₀ a : ℝ) (N : ℕ)
    (hsmall : ∀ X∈S.U_shell, |calR4 S g X|≤Real.exp (a+1) → X∈compactNativeShell S)
    {z : Vec5} (hz : proj4 z∉nativeLimitBand5 S g (-(N:ℝ)) (a+1))
    (i j k l : Fin 5) :
    nativePreparedCapTensor5 P δ η τ t₀ a N z i j k l=0 := by
  simp [nativePreparedCapTensor5,nativeOrbitWeighted13_5,
    nativePreparedCapWeight_zero5 D δ η τ t₀ a N hsmall hz]

lemma nativePreparedCapTensor_smooth5
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂)
    (δ η τ t₀ a : ℝ) (N : ℕ)
    (hsmall : ∀ X∈S.U_shell, |calR4 S g X|≤Real.exp (a+1) → X∈compactNativeShell S)
    (i j k l : Fin 5) :
    ContDiffOn ℝ 2 (fun z=>nativePreparedCapTensor5 P δ η τ t₀ a N z i j k l) S.collarDomain5 := by
  obtain ⟨hw,hcut⟩ := nativePreparedCapWeight_regular5 D δ η τ t₀ a N hsmall
  exact nativeOrbitWeighted13_smoothOn5 D hw hcut (fun i j k l=>P.tensors_flat.2.2.2 i j k l |>.1) i j k l

/-- A strict exterior point of the compact band has zero tensor and zero
all axial Lie derivatives, as it has a whole neighborhood of zero weight. -/
lemma nativePreparedCapTensor_lie_zero5
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂)
    (δ η τ t₀ a : ℝ) (N : ℕ)
    (hsmall : ∀ X∈S.U_shell, |calR4 S g X|≤Real.exp (a+1) → X∈compactNativeShell S)
    {z : Vec5} (hz : proj4 z∉nativeLimitBand5 S g (-(N:ℝ)) (a+1))
    (b c : ℝ) (i j k l : Fin 5) :
    lieDeriv13_5 (torusLinGen5 b c) (nativePreparedCapTensor5 P δ η τ t₀ a N) z i j k l=0 := by
  let T := nativePreparedCapTensor5 P δ η τ t₀ a N
  have hzero := nativePreparedCapTensor_zero5 D P δ η τ t₀ a N hsmall hz
  have hn : ∀ᶠ y in 𝓝 z,proj4 y∉nativeLimitBand5 S g (-(N:ℝ)) (a+1) :=
    contDiff_proj4.continuous.continuousAt
      ((nativeLimitBand_compact5 D (-(N:ℝ)) (a+1)).isClosed.isOpen_compl.mem_nhds hz)
  have hp (s : Fin 5) : pderiv5 s (fun y=>T y i j k l) z=0 := by
    have he : (fun y=>T y i j k l)=ᶠ[𝓝 z](fun _=>0) := by
      filter_upwards [hn] with y hy
      exact nativePreparedCapTensor_zero5 D P δ η τ t₀ a N hsmall hy i j k l
    unfold pderiv5 Coordinate.partialAlong
    rw [he.fderiv_eq]
    simp
  dsimp [T] at hp
  unfold lieDeriv13_5
  simp only [hzero,hp,mul_zero,zero_mul,Finset.sum_const_zero,sub_zero,add_zero]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
