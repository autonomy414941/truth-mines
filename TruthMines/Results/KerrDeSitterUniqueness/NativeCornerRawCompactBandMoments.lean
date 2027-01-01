/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerRawDiskMoments
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerDiskCoverIntegral
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingBandMoments
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingBandMoments
import Mathlib.Tactic

/-! # Actual raw moments on fixed compact translated corner subsets

The normalization ceiling is an explicit premise. A fixed finite
disk subcover of the genuine reflected strip bounds the raw gradient
and source on the compact subset; sufficiently large reference time
ensures that every disk's enclosing window lies at nonnegative
logarithmic time. The actual retained thick-band coordinate change
preserves the resulting ordinary integrals. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped ContDiff Topology Laplacian BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- A fixed compact subset of either actual reflected strip has raw
source, potential-gradient and reference-gradient moment bounds
uniform over all admissible translated backgrounds with the specified
normalization ceiling. -/
theorem nativeCorner_raw_compact_moments
    {r0 δ B d Mmax : ℝ} (hr : 0<r0) (hry : r0≤Real.pi/2) (hrδ : r0≤δ)
    (hδ : 0<δ) (hδπ : δ<Real.pi) (hB : 0≤B) (hd : 0<d) (hMmax : 0≤Mmax)
    {upper : Bool} {K : Set E₂} (hK : IsCompact K)
    (hKD : K⊆if upper then nativeCornerStrip (Real.pi/12) (11*Real.pi/12)
      else nativeCornerStrip (-(5*Real.pi/12)) (5*Real.pi/12)) :
    ∃tmin≥1,∃N≥0,∀ (S : Space) (T : GlobalTwist S) (left north : Bool) (t : ℝ)
      (_ht : tmin≤t) (_hrx : r0≤S.μ*Real.pi/2)
      (_hb : ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)
      (_hM : nativePolarNormalization S T r0 δ B d≤Mmax),
      let q := cornerNormalizedPull 1 t (cornerRetainedOrbitW S T left north upper r0 B)
      let s := cornerNormalizedPull 1 t (logCornerSigma S left north r0)
      (IntegrableOn (fun z=>|Δ q z|) K volume ∧ (∫z in K,|Δ q z|)≤N) ∧
      (IntegrableOn (fun z=>‖planarGradient q z‖) K volume ∧ (∫z in K,‖planarGradient q z‖)≤N) ∧
      (IntegrableOn (fun z=>‖planarGradient q z‖^(3/2:ℝ)) K volume ∧
        (∫z in K,‖planarGradient q z‖^(3/2:ℝ))≤N) ∧
      (IntegrableOn (fun z=>‖planarGradient s z‖^(3/2:ℝ)) K volume ∧
        (∫z in K,‖planarGradient s z‖^(3/2:ℝ))≤N) := by
  classical
  let lo := if upper then Real.pi/12 else -(5*Real.pi/12)
  let hi := if upper then 11*Real.pi/12 else 5*Real.pi/12
  let Cdef := if upper then 1 else axisDefectConstant B
  have hlu : lo<hi := by cases upper <;> dsimp [lo,hi] <;> linarith [Real.pi_pos]
  have hKD' : K⊆nativeCornerStrip lo hi := by cases upper <;> exact hKD
  have hCdef : 0≤Cdef := by cases upper <;> simp [Cdef,axisDefectConstant_nonneg]
  obtain ⟨D⟩ := exists_nativeCornerStripDiskCover hlu
  obtain ⟨J,hcov⟩ := D.finite_subcover hK hKD'
  obtain ⟨C,hC,hWide⟩ := nativeLogCorner_wide_reflected_window_bounds hB
  let tmin := 1+∑j∈J,max 0 (4*D.radius j-D.center j 0)
  have htmin : 1≤tmin := le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _=>le_max_left _ _))
  have diskTime (j : ℕ) (hj : j∈J) {t : ℝ} (ht : tmin≤t) :
      1≤t+D.center j 0-4*D.radius j := by
    have h := Finset.single_le_sum (f:=fun j=>max 0 (4*D.radius j-D.center j 0))
      (fun i _=>le_max_left _ _) hj
    have hh := (le_max_right 0 (4*D.radius j-D.center j 0)).trans h
    dsimp [tmin] at ht
    linarith
  have per (j : ℕ) : ∃ N≥0,∀(S:Space)(T:GlobalTwist S)(left north:Bool)(t:ℝ),
      (1≤t+D.center j 0-4*D.radius j) → (r0≤S.μ*Real.pi/2) →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)→
      (nativePolarNormalization S T r0 δ B d≤Mmax) →
      let q:=cornerNormalizedPull 1 t (cornerRetainedOrbitW S T left north upper r0 B)
      let s:=cornerNormalizedPull 1 t (logCornerSigma S left north r0)
      let U:=ball (D.center j) (D.radius j)
      (IntegrableOn (fun z=>|Δ q z|) U volume ∧ (∫z in U,|Δ q z|)≤N) ∧
      (IntegrableOn (fun z=>‖planarGradient q z‖) U volume ∧ (∫z in U,‖planarGradient q z‖)≤N) ∧
      (IntegrableOn (fun z=>‖planarGradient q z‖^(3/2:ℝ)) U volume ∧
        (∫z in U,‖planarGradient q z‖^(3/2:ℝ))≤N) ∧
      (IntegrableOn (fun z=>‖planarGradient s z‖^(3/2:ℝ)) U volume ∧
        (∫z in U,‖planarGradient s z‖^(3/2:ℝ))≤N) := by
    let R:=D.radius j
    let Kj : ℝ:=2*(C*((⌈8*R⌉₊:ℝ)+1))
    let P := Kj*Mmax
    let G := P+Real.sqrt (Cdef*P)*Real.sqrt (Real.pi*(3*R)^2)
    have hR : 0<R := D.positive j
    have hKj : 0≤Kj := by dsimp [Kj];positivity
    obtain ⟨Nm,hNm,hMom⟩ := reflectedCorner_raw_local_disk_bounds hMmax hKj hCdef hR
    let N := max Nm (max P G)
    refine ⟨N,hNm.trans (le_max_left _ _),?_⟩
    intro S T left north t ht hrx hb hM
    let a:=t+D.center j 0-4*R
    let b:=t+D.center j 0+4*R
    let U:=Icc a b×ˢ Icc lo hi
    let F := cornerRetainedOrbitW S T left north upper r0 B
    let σ := logCornerSigma S left north r0
    let q := cornerNormalizedPull 1 t F
    let s := cornerNormalizedPull 1 t σ
    let V := ball (D.center j) (3*R)
    let E := ball (D.center j) R
    have hab : a≤b := by dsimp [a,b];linarith
    have hlen : b-a=8*R := by dsimp [a,b];ring
    have hp0 := hWide S T left north hr hrx hry hrδ hδ hδπ hd hb a b ht hab
    rw [hlen] at hp0
    have hp : ReflectedCornerPatchBounds (nativePolarNormalization S T r0 δ B d) Kj Cdef U F σ := by
      cases upper
      · exact hp0.1
      · exact hp0.2
    have hsub : closedBall (D.center j) (4*R)⊆cornerShiftEquiv t ⁻¹' U :=
      cornerShift_closedBall_rectangle t (D.center j) (D.lowerMargin j).le (D.upperMargin j).le
    obtain ⟨_,_,⟨iLap,bLap⟩,_,_,⟨iGrad,bGrad⟩,⟨iQ,bQ⟩,⟨iS,bS⟩⟩ :=
      hMom hM (D.center j) F σ U hp hsub
    have hEV : E⊆V := ball_subset_ball (by linarith)
    have bGradient : (∫z in V,‖planarGradient q z‖)≤G := by
      change _≤P+Real.sqrt (Cdef*P)*Real.sqrt (Real.pi*(3*R)^2)
      rw [←plane_ball_real_volume (D.center j) (show 0≤3*R by positivity)]
      exact bGrad
    have hPN : P≤N := (le_max_left P G).trans (le_max_right _ _)
    have hGN : G≤N := (le_max_right P G).trans (le_max_right _ _)
    have hMN : Nm≤N := le_max_left _ _
    exact ⟨⟨iLap.mono_set hEV,((setIntegral_mono_set iLap (Eventually.of_forall fun _=>abs_nonneg _)
      hEV.eventuallySubset).trans bLap).trans hPN⟩,
      ⟨iGrad.mono_set hEV,((setIntegral_mono_set iGrad (Eventually.of_forall fun _=>norm_nonneg _)
        hEV.eventuallySubset).trans bGradient).trans hGN⟩,
      ⟨iQ,bQ.trans hMN⟩,⟨iS,bS.trans hMN⟩⟩
  choose N hN H using per
  let bound:=∑j∈J,N j
  refine ⟨tmin,htmin,bound,Finset.sum_nonneg (fun j _=>hN j),?_⟩
  intro S T left north t ht hrx hb hM
  let q := cornerNormalizedPull 1 t (cornerRetainedOrbitW S T left north upper r0 B)
  let s := cornerNormalizedPull 1 t (logCornerSigma S left north r0)
  have hlocal (j : ℕ) (hj : j∈J) := H j S T left north t (diskTime j hj ht) hrx hb hM
  obtain ⟨iL,bL⟩ := D.integral_le_sum_of_cover J hcov (f:=fun z=>|Δ q z|)
    (fun _=>abs_nonneg _) (fun j hj=>(hlocal j hj).1.1)
  obtain ⟨iG,bG⟩ := D.integral_le_sum_of_cover J hcov (f:=fun z=>‖planarGradient q z‖)
    (fun _=>norm_nonneg _) (fun j hj=>(hlocal j hj).2.1.1)
  obtain ⟨iQ,bQ⟩ := D.integral_le_sum_of_cover J hcov (f:=fun z=>‖planarGradient q z‖^(3/2:ℝ))
    (fun _=>Real.rpow_nonneg (norm_nonneg _) _) (fun j hj=>(hlocal j hj).2.2.1.1)
  obtain ⟨iS,bS⟩ := D.integral_le_sum_of_cover J hcov (f:=fun z=>‖planarGradient s z‖^(3/2:ℝ))
    (fun _=>Real.rpow_nonneg (norm_nonneg _) _) (fun j hj=>(hlocal j hj).2.2.2.1)
  exact ⟨⟨iL,bL.trans (Finset.sum_le_sum fun j hj=>(hlocal j hj).1.2)⟩,
    ⟨iG,bG.trans (Finset.sum_le_sum fun j hj=>(hlocal j hj).2.1.2)⟩,
    ⟨iQ,bQ.trans (Finset.sum_le_sum fun j hj=>(hlocal j hj).2.2.1.2)⟩,
    ⟨iS,bS.trans (Finset.sum_le_sum fun j hj=>(hlocal j hj).2.2.2.2)⟩⟩

/-- The actual retained thick-band source and gradient moments, now
bounded on the raw scale, by the exact isometric band transfer. -/
theorem nativeCorner_raw_band_moments
    {r0 δ B d Mmax a b h : ℝ} (hr : 0<r0) (hry : r0≤Real.pi/2) (hrδ : r0≤δ)
    (hδ : 0<δ) (hδπ : δ<Real.pi) (hB : 0≤B) (hd : 0<d) (hMmax : 0≤Mmax)
    (upper : Bool) (hh : h<Real.pi/16) :
    ∃tmin≥1,∃N≥0,∀(S:Space)(T:GlobalTwist S)(left north:Bool)(t:ℝ)
      (_ht:tmin≤t)(_hrx:r0≤S.μ*Real.pi/2)
      (_hb:∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)
      (_hM:nativePolarNormalization S T r0 δ B d≤Mmax),
      let K:=edgeThickBand a b h
      let f:=cornerRetainedBandSource S T left north upper r0 B a b h t
      let g:=cornerRetainedBandGradient S T left north upper r0 B a b h t
      (IntegrableOn f K volume ∧ (∫z in K,f z)≤N) ∧
      (IntegrableOn g K volume ∧ (∫z in K,g z)≤N) ∧
      (IntegrableOn (fun z=>g z^(3/2:ℝ)) K volume ∧ (∫z in K,g z^(3/2:ℝ))≤N) := by
  let K:=edgeThickBand a b h
  let e:=cornerBandCylinderEquiv upper
  let L:=e '' K
  obtain ⟨tmin,htmin,N,hN,H⟩ := nativeCorner_raw_compact_moments hr hry hrδ
    hδ hδπ hB hd hMmax (cornerBandCylinderEquiv_image_compact upper a b h)
    (cornerBandCylinderEquiv_image_subset upper hh)
  refine ⟨max tmin (4*h-a),htmin.trans (le_max_left _ _),N,hN,?_⟩
  intro S T left north t ht hrx hb hM
  let F:=cornerRetainedOrbitW S T left north upper r0 B
  let q:=cornerNormalizedPull 1 t F
  let f:=cornerRetainedBandSource S T left north upper r0 B a b h t
  let g:=cornerRetainedBandGradient S T left north upper r0 B a b h t
  let fs:=fun z=>|Δ q z|
  let gs:=fun z=>‖planarGradient q z‖
  let ps:=fun z=>(gs z)^(3/2:ℝ)
  obtain ⟨⟨iF,bF⟩,⟨iG,bG⟩,⟨iQ,bQ⟩,_⟩:=H S T left north t ((le_max_left _ _).trans ht) hrx hb hM
  have hpre : e ⁻¹' L=K := e.injective.preimage_image K
  have hK : MeasurableSet K := measurableSet_edgeThickBand a b h
  have transfer (v:E₂→ℝ)(hv:IntegrableOn v L volume):
      IntegrableOn (v∘e) K volume ∧ (∫z in K,v (e z))=∫z in L,v z := by
    rw [←hpre]
    exact ⟨((cornerBandCylinderEquiv_preserving upper).integrableOn_comp_preimage
      e.measurableEmbedding).mpr hv,(cornerBandCylinderEquiv_preserving upper).setIntegral_preimage_emb
      e.measurableEmbedding v L⟩
  have hstart : 0≤t+a-4*h := by linarith [(le_max_right tmin (4*h-a)).trans ht]
  have hrx' : r0<S.μ*Real.pi := by nlinarith [mul_pos S.μ_pos Real.pi_pos]
  have hry' : r0<Real.pi := by linarith [Real.pi_pos]
  have eqs (z:E₂) (hz:z∈K) : f z=fs (e z)∧g z=gs (e z) := by
    have E := cornerBand_normalized_raw_moments upper (M:=1) (by norm_num)
      F z (band_actual_smooth S T left north upper (t:=t) (a:=a) (b:=b) (h:=h)
        hr hrx' hry' hh hstart hz)
    unfold f g cornerRetainedBandSource cornerRetainedBandGradient
    rw [indicator_of_mem hz,indicator_of_mem hz]
    exact ⟨by simpa only [cornerRetainedH,cornerRetainedW,abs_neg,one_mul] using E.1,
      by simpa only [cornerRetainedW,one_mul] using E.2⟩
  have ep (z:E₂) (hz:z∈K) : g z^(3/2:ℝ)=ps (e z) := by rw [(eqs z hz).2]
  obtain ⟨fI,fi⟩ := transfer fs iF
  obtain ⟨gI,gi⟩ := transfer gs iG
  obtain ⟨pI,pi⟩ := transfer ps iQ
  exact ⟨⟨fI.congr_fun (fun z hz=>(eqs z hz).1.symm) hK,
    ((setIntegral_congr_fun hK fun z hz=>(eqs z hz).1).trans fi).trans_le bF⟩,
    ⟨gI.congr_fun (fun z hz=>(eqs z hz).2.symm) hK,
    ((setIntegral_congr_fun hK fun z hz=>(eqs z hz).2).trans gi).trans_le bG⟩,
    ⟨pI.congr_fun (fun z hz=>(ep z hz).symm) hK,
    ((setIntegral_congr_fun hK ep).trans pi).trans_le bQ⟩⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
