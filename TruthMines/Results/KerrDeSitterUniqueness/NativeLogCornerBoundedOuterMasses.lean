/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerOuterAxisNormalizationMass
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerNormalizedWindows
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicQPeriodizationGeometry
import Mathlib.Tactic

/-! # Actual bounded corner masses crossing logarithmic time zero

The negative-time seam is bounded by the genuine narrow physical axis
window. The positive-time piece is bounded by its own actual corner
windows. The same original normalization controls their union; no
global family bound is used. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped ContDiff Topology ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The established Euclidean packing preserves the restriction to the
actual rectangle, including its almost-everywhere nonnegativity. -/
private theorem unpack_mass (f : E₂→ℝ) (g : OrbitPlane→ℝ) (A : Set OrbitPlane)
    (he : ∀p,f (microscopicEuclidean p)=g p)
    (hi : IntegrableOn f (euclideanPlane ⁻¹' A) volume)
    (hn : 0≤ᵐ[volume.restrict (euclideanPlane ⁻¹' A)] f) :
    IntegrableOn g A volume ∧ (0≤ᵐ[volume.restrict A] g) ∧
      (∫z in euclideanPlane ⁻¹' A,f z)=(∫p in A,g p) := by
  let D := euclideanPlane ⁻¹' A
  let e := microscopicMeasureEquiv
  have hpre : microscopicEuclidean ⁻¹' D=A := by
    ext p
    change euclideanPlane (microscopicEuclidean p)∈A ↔ p∈A
    rw [microscopicEuclidean_plane]
  have hf : (fun p=>f (microscopicEuclidean p))=g := funext he
  have i := (microscopicEuclidean_integrableOn f D).mp hi
  rw [hpre,hf] at i
  have hmap : Measure.map e (volume.restrict A)=volume.restrict D := by
    calc
      _=Measure.map e (volume.restrict (e ⁻¹' D)) := by
        change Measure.map e (volume.restrict A)=Measure.map e (volume.restrict (microscopicEuclidean ⁻¹' D))
        rw [hpre]
      _=volume.restrict D := by
        rw [←e.measurableEmbedding.restrict_map,microscopicMeasureEquiv_preserving.map_eq]
  have nn : ∀ᵐ p ∂(volume.restrict A),0≤f (e p) := by
    apply (e.measurableEmbedding.ae_map_iff (p:=fun z=>0≤f z)).mp
    rw [hmap]
    exact hn
  have ng : 0≤ᵐ[volume.restrict A] g :=
    nn.mono fun p hp=>by
      change 0≤f (microscopicEuclidean p) at hp
      rwa [he] at hp
  refine ⟨i,ng,?_⟩
  rw [microscopicEuclidean_integral f D,hpre,hf]

private theorem mass_union {U V : Set OrbitPlane} {f : OrbitPlane→ℝ}
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    (iU : IntegrableOn f U volume) (iV : IntegrableOn f V volume)
    (nU : 0≤ᵐ[volume.restrict U] f) (nV : 0≤ᵐ[volume.restrict V] f) :
    IntegrableOn f (U∪V) volume ∧ (0≤ᵐ[volume.restrict (U∪V)] f) ∧
      (∫z in U∪V,f z)≤(∫z in U,f z)+(∫z in V,f z) := by
  refine ⟨iU.union iV,?_,?_⟩
  · change ∀ᵐ z ∂(volume.restrict (U∪V)),0≤f z
    rw [ae_restrict_union_iff]
    exact ⟨nU,nV⟩
  · have hE : U∪V=U∪(V\U) := by ext z;simp only [Set.mem_union,Set.mem_sdiff];tauto
    have hD : Disjoint U (V\U) := disjoint_left.mpr fun _ hz h=>h.2 hz
    rw [hE,setIntegral_union hD (hV.diff hU) iU (iV.mono_set sdiff_subset)]
    exact add_le_add le_rfl (setIntegral_mono_set iV nV sdiff_subset.eventuallySubset)

/-- Bounds on the actual bounded axis corner sector containing negative
and nonnegative logarithmic time, with its original individual
polar normalization. The angular endpoints are included. -/
theorem nativeLogCorner_bounded_outer_axis_masses (S : Space) (T : GlobalTwist S)
    (left north : Bool) {r0 δ B d : ℝ} (hr : 0<r0) (hrx : r0≤S.μ*Real.pi/2)
    (hry : r0≤Real.pi/2) (hrδ : r0≤δ) (hδ : 0<δ) (hδπ : δ<Real.pi)
    (hB : 0≤B) (hd : 0<d) (hdr : d≤r0/4)
    (htwist : ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)
    {L : ℝ} (hL : 0≤L) :
    let I := Icc (-Real.log (5/4)) L ×ˢ Icc 0 (Real.pi/6)
    let D := euclideanPlane ⁻¹' (Icc (-Real.log (5/4)) 0 ×ˢ Icc 0 (Real.pi/6))
    let M := nativePolarNormalization S T r0 δ B d
    let F := fun z=>Real.sqrt (conformalDot 1 (logCornerSigma S left north r0) (logCornerSigma S left north r0) z)
    let H := fun z=>-conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) z
    IntegrableOn F I volume ∧ IntegrableOn H I volume ∧
      (0≤ᵐ[volume.restrict I] F) ∧ (0≤ᵐ[volume.restrict I] H) ∧
      (∫z in I,F z)/M≤(2/r0)*((⌈r0⌉₊:ℝ)+1)+(5/2)*(volume:Measure E₂).real D+((⌈L⌉₊:ℝ)+1) ∧
      (∫z in I,H z)/M≤((⌈r0⌉₊:ℝ)+1)+((⌈L⌉₊:ℝ)+1) := by
  let I := Icc (-Real.log (5/4)) L ×ˢ Icc 0 (Real.pi/6)
  let U := Icc (-Real.log (5/4)) 0 ×ˢ Icc 0 (Real.pi/6)
  let V := Icc 0 L ×ˢ Icc 0 (Real.pi/6)
  let D := euclideanPlane ⁻¹' U
  let M := nativePolarNormalization S T r0 δ B d
  let F := fun z=>Real.sqrt (conformalDot 1 (logCornerSigma S left north r0) (logCornerSigma S left north r0) z)
  let H := fun z=>-conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) z
  let Gc := logCornerAxisGradient S left north r0
  let Hc := logCornerAxisSquareDensity S T left north r0 B
  let K : ℝ := (⌈r0⌉₊:ℝ)+1
  let J : ℝ := (⌈L⌉₊:ℝ)+1
  have hU : MeasurableSet U := measurableSet_Icc.prod measurableSet_Icc
  have hV : MeasurableSet V := measurableSet_Icc.prod measurableSet_Icc
  have hD : MeasurableSet D := hU.preimage euclideanPlane.continuous.measurable
  have hM : 0<M := (by norm_num : (0:ℝ)<1).trans_le (nativePolarNormalization_pos S T r0 δ B d)
  obtain ⟨ig,ih,ng,nh,bh,bg⟩ := nativeLogCorner_outerAxis_normalization_mass S T left north
    hr hrx hry hrδ hδ hδπ hB hd hdr htwist hD (Subset.rfl)
  have hg (p : OrbitPlane) : Gc (microscopicEuclidean p)=F p := by
    change logCornerAxisGradient S left north r0 (microscopicEuclidean p)=F p
    rw [logCornerAxisGradient_native S left north hr,microscopicEuclidean_plane]
  have hh (p : OrbitPlane) : Hc (microscopicEuclidean p)=H p := by
    change -conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B))
      (euclideanPlane (microscopicEuclidean p))=_
    rw [microscopicEuclidean_plane]
  obtain ⟨iFU,nFU,eFU⟩ := unpack_mass Gc F U hg ig ng
  obtain ⟨iHU,nHU,eHU⟩ := unpack_mass Hc H U hh ih nh
  have bFU : (∫z in U,F z)/M≤(2/r0)*K+(5/2)*(volume:Measure E₂).real D := by
    rwa [←eFU]
  have bHU : (∫z in U,H z)/M≤K := by rwa [←eHU]
  obtain ⟨⟨iF,nF,bF⟩,⟨iH,nH,bH⟩,_⟩ := nativeLogCorner_normalized_window_bounds
    S T left north hr hrx hry hrδ hδ hδπ hB hd htwist (a:=0) (b:=L) le_rfl hL
  have hFsub : V⊆Icc 0 L ×ˢ Icc 0 (Real.pi/2) := by
    intro z hz
    exact ⟨hz.1,hz.2.1,by linarith [hz.2.2,Real.pi_pos]⟩
  have hHsub : V⊆Icc 0 L ×ˢ Icc 0 (Real.pi/3) := by
    intro z hz
    exact ⟨hz.1,hz.2.1,by linarith [hz.2.2,Real.pi_pos]⟩
  have iFV : IntegrableOn F V volume := iF.mono_set hFsub
  have iHV : IntegrableOn H V volume := iH.mono_set hHsub
  have nFV : 0≤ᵐ[volume.restrict V] F := ae_restrict_of_ae_restrict_of_subset hFsub nF
  have nHV : 0≤ᵐ[volume.restrict V] H := ae_restrict_of_ae_restrict_of_subset hHsub nH
  have bFV : (∫z in V,F z)/M≤J := by
    refine (div_le_div_of_nonneg_right (setIntegral_mono_set iF nF hFsub.eventuallySubset) hM.le).trans ?_
    simpa only [sub_zero] using bF
  have bHV : (∫z in V,H z)/M≤J := by
    refine (div_le_div_of_nonneg_right (setIntegral_mono_set iH nH hHsub.eventuallySubset) hM.le).trans ?_
    simpa only [sub_zero] using bH
  have hzero : -Real.log (5/4)≤0 := neg_nonpos.mpr (Real.log_nonneg (by norm_num))
  have he : I=U∪V := by
    change Icc (-Real.log (5/4)) L ×ˢ Icc 0 (Real.pi/6)=
      (Icc (-Real.log (5/4)) 0 ×ˢ Icc 0 (Real.pi/6))∪(Icc 0 L ×ˢ Icc 0 (Real.pi/6))
    rw [←Set.union_prod,Icc_union_Icc_eq_Icc hzero hL]
  obtain ⟨iFI,nFI,bFI⟩ := mass_union hU hV iFU iFV nFU nFV
  obtain ⟨iHI,nHI,bHI⟩ := mass_union hU hV iHU iHV nHU nHV
  change IntegrableOn F I volume ∧ IntegrableOn H I volume ∧
      (0≤ᵐ[volume.restrict I] F) ∧ (0≤ᵐ[volume.restrict I] H) ∧
      (∫z in I,F z)/M≤(2/r0)*K+(5/2)*(volume:Measure E₂).real D+J ∧
      (∫z in I,H z)/M≤K+J
  rw [he]
  refine ⟨iFI,iHI,nFI,nHI,?_,?_⟩
  · exact (div_le_div_of_nonneg_right bFI hM.le).trans (by rw [add_div];exact add_le_add bFU bFV)
  · exact (div_le_div_of_nonneg_right bHI hM.le).trans (by rw [add_div];exact add_le_add bHU bHV)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
