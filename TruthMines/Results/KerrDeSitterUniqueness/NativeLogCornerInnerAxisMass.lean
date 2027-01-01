/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerAxisTransport
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerNormalizedWindows
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisNormalizedWindows
import Mathlib.Tactic

/-! # The reverse inner corner/open-axis seam mass

The physical rectangle includes its regular axis. Its actual inverse
logarithmic-polar image lies in a fixed bounded positive-time corner
window. The square-potential density is transported with its exact
Jacobian; the conformal-gradient norm has the stated radius factor.
Only the actual individual polar-window normalization is used. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter
open scoped ContDiff Topology ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def logCornerInnerAxisPatch (S : Space) (left north : Bool) (r0 : ℝ) : Set E₂ :=
  (fun p : OrbitPlane => microscopicEuclidean
    (S.μ*logCornerSide left+logCornerSign left*p.1,
      logCornerSide north+logCornerSign north*p.2)) ''
    (Icc (r0/8) (r0/2) ×ˢ Icc 0 (r0/16))

def logCornerInnerAxisRect : Set E₂ :=
  euclideanPlane ⁻¹' (Icc 0 (Real.log 8) ×ˢ Icc 0 (Real.pi/6))

def logCornerInnerAxisDomain (S : Space) (left north : Bool) (r0 : ℝ) : Set E₂ :=
  (logCornerPhysicalMap S left north r0 ⁻¹' logCornerInnerAxisPatch S left north r0) ∩
    logCornerInnerAxisRect

theorem logCornerInnerAxisPatch_compact (S : Space) (left north : Bool) (r0 : ℝ) :
    IsCompact (logCornerInnerAxisPatch S left north r0) := by
  exact (isCompact_Icc.prod isCompact_Icc).image
    (microscopicEuclidean_smooth.continuous.comp
      ((continuous_const.add (continuous_const.mul continuous_fst)).prodMk
        (continuous_const.add (continuous_const.mul continuous_snd))))

theorem logCornerInnerAxisRect_compact : IsCompact logCornerInnerAxisRect := by
  have he : logCornerInnerAxisRect =
      microscopicEuclidean '' (Icc 0 (Real.log 8) ×ˢ Icc 0 (Real.pi/6)) := by
    ext z
    constructor
    · intro hz
      exact ⟨euclideanPlane z,hz,microscopicEuclidean_leftInv z⟩
    · rintro ⟨p,hp,rfl⟩
      change euclideanPlane (microscopicEuclidean p)∈Icc 0 (Real.log 8) ×ˢ Icc 0 (Real.pi/6)
      rwa [microscopicEuclidean_plane]
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).image microscopicEuclidean_smooth.continuous

theorem logCornerInnerAxisDomain_measurable (S : Space) (left north : Bool) (r0 : ℝ) :
    MeasurableSet (logCornerInnerAxisDomain S left north r0) :=
  ((logCornerInnerAxisPatch_compact S left north r0).measurableSet.preimage
    (logCornerPhysicalMap_smooth S left north r0).continuous.measurable).inter
      logCornerInnerAxisRect_compact.measurableSet

theorem logCornerInnerAxisDomain_sector (S : Space) (left north : Bool) (r0 : ℝ) :
    logCornerInnerAxisDomain S left north r0 ⊆ logCornerAxisSector :=
  fun _ hz => hz.2.2

/-- Exact surjectivity onto the physical inner seam rectangle, using the
actual inverse-polar point including the axis endpoint. -/
theorem logCornerInnerAxisDomain_image (S : Space) (left north : Bool) {r0 : ℝ}
    (hr : 0<r0) :
    logCornerPhysicalMap S left north r0 '' logCornerInnerAxisDomain S left north r0 =
      logCornerInnerAxisPatch S left north r0 := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact hz.1
  · rintro ⟨p,hp,rfl⟩
    let q := logCornerInversePoint r0 p.1 p.2
    let z := microscopicEuclidean q
    obtain ⟨ht,hθ,hm⟩ := logCorner_axis_outer_inverse (μ:=S.μ) hr hp.1 hp.2 left north
    have he : logCornerPhysicalMap S left north r0 z =
        microscopicEuclidean (S.μ*logCornerSide left+logCornerSign left*p.1,
          logCornerSide north+logCornerSign north*p.2) := by
      apply (physicalTargetPoint_measurableEmbedding S).injective
      rw [logCornerPhysicalMap_target]
      change logCornerMap S.μ left north r0 (euclideanPlane (microscopicEuclidean q))=_
      rw [microscopicEuclidean_plane,hm,physicalTargetPoint,microscopicEuclidean_plane]
      change (logCornerSide left+logCornerSign left*p.1/S.μ,
        logCornerSide north+logCornerSign north*p.2)=
        ((S.μ*logCornerSide left+logCornerSign left*p.1)/S.μ,
          logCornerSide north+logCornerSign north*p.2)
      congr 1
      field_simp [S.μ_pos.ne']
    refine ⟨z,⟨?_,?_⟩,he⟩
    · change logCornerPhysicalMap S left north r0 z∈logCornerInnerAxisPatch S left north r0
      rw [he]
      exact ⟨p,hp,rfl⟩
    · change euclideanPlane (microscopicEuclidean q) ∈ Icc 0 (Real.log 8) ×ˢ Icc 0 (Real.pi/6)
      rw [microscopicEuclidean_plane]
      exact ⟨ht,hθ⟩

theorem logCornerInnerAxisPatch_window (S : Space) (left north : Bool) {r0 δ : ℝ}
    (hr : 0<r0) (hrδ : r0≤δ) (hrx : r0≤S.μ*Real.pi/2) :
    logCornerInnerAxisPatch S left north r0 ⊆
      physicalTargetPoint S ⁻¹' nativeOpenAxisWindow S north δ (r0/8) (S.μ*Real.pi-r0/8) := by
  rw [←nativeOpenAxisPhysicalRect_preimage]
  rintro x ⟨p,hp,rfl⟩
  change euclideanPlane (microscopicEuclidean
    (S.μ*logCornerSide left+logCornerSign left*p.1,
      logCornerSide north+logCornerSign north*p.2))∈nativeOpenAxisPhysicalRect north δ _ _
  rw [microscopicEuclidean_plane]
  obtain ⟨⟨hX0,hX1⟩,⟨hY0,hY1⟩⟩ := hp
  have hm := mul_pos S.μ_pos Real.pi_pos
  cases left <;> cases north <;>
    simp only [nativeOpenAxisPhysicalRect,logCornerSide,logCornerSign,relativeAxisCollarLower,
      relativeAxisCollarUpper,Bool.false_eq_true,ite_false,ite_true,Set.mem_prod,Set.mem_Icc,
      mul_zero,zero_add,neg_one_mul] <;>
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

private theorem packed_mass {A : Set OrbitPlane} (f : OrbitPlane→ℝ)
    (hi : IntegrableOn f A volume) (hn : 0≤ᵐ[volume.restrict A] f) :
    IntegrableOn (f∘euclideanPlane) (euclideanPlane ⁻¹' A) volume ∧
    (0≤ᵐ[volume.restrict (euclideanPlane ⁻¹' A)] (f∘euclideanPlane)) ∧
    (∫ z in euclideanPlane ⁻¹' A,f (euclideanPlane z))=(∫ z in A,f z) := by
  have he : MeasurableEmbedding euclideanPlane := by
    rw [←funext physicalPlaneMeasurableEquiv_apply]
    exact physicalPlaneMeasurableEquiv.measurableEmbedding
  have hm : Measure.map euclideanPlane ((volume : Measure E₂).restrict (euclideanPlane ⁻¹' A)) =
      volume.restrict A := by
    rw [←he.restrict_map,euclideanPlane_measurePreserving.map_eq]
  refine ⟨?_,?_,?_⟩
  · exact he.integrable_map_iff.mp (by rw [hm];exact hi)
  · change ∀ᵐ z ∂(volume.restrict (euclideanPlane ⁻¹' A)),0≤f (euclideanPlane z)
    apply (he.ae_map_iff (p:=fun z=>0≤f z)).mp
    rw [hm]
    exact hn
  · rw [←he.setIntegral_map f A,euclideanPlane_measurePreserving.map_eq]

/-- The true reverse seam bound for the actual individual polar normalization.
The physical square-density integral equals its exact corner pullback;
both integrals are nonnegative and the physical gradient has the factor r0.
No uniform estimates over a family are assumed or concluded. -/
theorem nativeLogCorner_innerAxis_normalization_mass (S : Space) (T : GlobalTwist S)
    (left north : Bool) {r0 δ B d : ℝ} (hr : 0<r0) (hrx : r0≤S.μ*Real.pi/2)
    (hry : r0≤Real.pi/2) (hrδ : r0≤δ) (hδ : 0<δ) (hδπ : δ<Real.pi)
    (hB : 0≤B) (hd : 0<d)
    (hb : ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) :
    let P := logCornerInnerAxisPatch S left north r0
    let D := logCornerInnerAxisDomain S left north r0
    let M := nativePolarNormalization S T r0 δ B d
    let K : ℝ := (⌈Real.log 8⌉₊:ℝ)+1
    let Gp := nativeOpenAxisGradient S ∘ physicalTargetPoint S
    let Hp := nativeOpenAxisSquareDensity S T north B ∘ physicalTargetPoint S
    let Gc := logCornerAxisGradient S left north r0
    let Hc := logCornerAxisSquareDensity S T left north r0 B
    IntegrableOn Gp P volume ∧ IntegrableOn Hp P volume ∧
      IntegrableOn Gc D volume ∧ IntegrableOn Hc D volume ∧
      (0≤ᵐ[volume.restrict P] Gp) ∧ (0≤ᵐ[volume.restrict P] Hp) ∧
      (∫ x in P,Hp x)=(∫ z in D,Hc z) ∧
      (∫ x in P,Hp x)/M≤K ∧
      (∫ x in P,Gp x)/M≤r0*(K+(volume : Measure E₂).real logCornerInnerAxisRect) := by
  let P := logCornerInnerAxisPatch S left north r0
  let D := logCornerInnerAxisDomain S left north r0
  let m := logCornerPhysicalMap S left north r0
  let M := nativePolarNormalization S T r0 δ B d
  let K : ℝ := (⌈Real.log 8⌉₊:ℝ)+1
  let Gp := nativeOpenAxisGradient S∘physicalTargetPoint S
  let Hp := nativeOpenAxisSquareDensity S T north B∘physicalTargetPoint S
  let Gc := logCornerAxisGradient S left north r0
  let Hc := logCornerAxisSquareDensity S T left north r0 B
  let r := fun z:E₂=>logCornerRadius r0 (euclideanPlane z)
  let a := r0/8
  let b := S.μ*Real.pi-r0/8
  have ha : 0<a := by dsimp [a];positivity
  have hb' : b<S.μ*Real.pi := by dsimp [b];linarith
  have hD : MeasurableSet D := logCornerInnerAxisDomain_measurable S left north r0
  have hsub : D⊆logCornerInnerAxisRect := inter_subset_right
  have hsector : D⊆logCornerAxisSector := logCornerInnerAxisDomain_sector S left north r0
  have him : m '' D=P := logCornerInnerAxisDomain_image S left north hr
  have hWin := logCornerInnerAxisPatch_window S left north hr hrδ hrx
  obtain ⟨ig,ih,ng,nh⟩ := nativeOpenAxisPhysical_integrable_nonneg S T north ha hb' hδ hδπ hB (hb north)
  have iGp : IntegrableOn Gp P volume := ig.mono_set hWin
  have iHp : IntegrableOn Hp P volume := ih.mono_set hWin
  have nGp : 0≤ᵐ[volume.restrict P] Gp := ae_mono (Measure.restrict_mono hWin le_rfl) ng
  have nHp : 0≤ᵐ[volume.restrict P] Hp := ae_mono (Measure.restrict_mono hWin le_rfl) nh
  have ilog : 0≤Real.log 8 := Real.log_nonneg (by norm_num)
  obtain ⟨⟨iF,nF,bF⟩,⟨iH,nH,bH⟩,_⟩ := nativeLogCorner_normalized_window_bounds
    S T left north hr hrx hry hrδ hδ hδπ hB hd hb (a:=0) (b:=Real.log 8) le_rfl ilog
  let Qg : Set OrbitPlane := Icc 0 (Real.log 8) ×ˢ Icc 0 (Real.pi/2)
  let Qh : Set OrbitPlane := Icc 0 (Real.log 8) ×ˢ Icc 0 (Real.pi/3)
  let F := fun z=>Real.sqrt (conformalDot 1 (logCornerSigma S left north r0) (logCornerSigma S left north r0) z)
  let H := fun z=>-conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) z
  have hQg : D⊆euclideanPlane ⁻¹' Qg := by
    intro z hz
    exact ⟨hz.2.1,hz.2.2.1,by linarith [hz.2.2.2,Real.pi_pos]⟩
  have hQh : D⊆euclideanPlane ⁻¹' Qh := by
    intro z hz
    exact ⟨hz.2.1,hz.2.2.1,by linarith [hz.2.2.2,Real.pi_pos]⟩
  have hF : Gc=F∘euclideanPlane := funext (logCornerAxisGradient_native S left north hr)
  have hH : Hc=H∘euclideanPlane := rfl
  obtain ⟨ifp,nfp,efp⟩ := packed_mass F iF nF
  obtain ⟨ihp,nhp,ehp⟩ := packed_mass H iH nH
  have iGc : IntegrableOn Gc D volume := by rw [hF]; exact ifp.mono_set hQg
  have iHc : IntegrableOn Hc D volume := by rw [hH]; exact ihp.mono_set hQh
  have hMp : 0<M := (by norm_num : (0:ℝ)<1).trans_le (nativePolarNormalization_pos S T r0 δ B d)
  have hM : 1≤M := nativePolarNormalization_pos S T r0 δ B d
  have gbound : (∫ z in D,Gc z)/M≤K := by
    rw [hF]
    refine (div_le_div_of_nonneg_right (setIntegral_mono_set ifp nfp (Filter.Eventually.of_forall hQg)) hMp.le).trans ?_
    change (∫ z in euclideanPlane ⁻¹' Qg,F (euclideanPlane z))/M≤K
    rw [efp]
    simpa only [sub_zero] using bF
  have hbound : (∫ z in D,Hc z)/M≤K := by
    rw [hH]
    refine (div_le_div_of_nonneg_right (setIntegral_mono_set ihp nhp (Filter.Eventually.of_forall hQh)) hMp.le).trans ?_
    change (∫ z in euclideanPlane ⁻¹' Qh,H (euclideanPlane z))/M≤K
    rw [ehp]
    simpa only [sub_zero] using bH
  have hpoint (z : E₂) (hz : z∈D) : Hc z=(r z)^2*Hp (m z) := by
    apply logCornerAxisSquareDensity_eq S T left north hr ha hb' hδ hδπ
    have Hm := hWin hz.1
    change physicalTargetPoint S (m z) ∈ nativeOpenAxisWindow S north δ a b at Hm
    rwa [logCornerPhysicalMap_target] at Hm
  have hHeq : (∫ x in P,Hp x)=(∫ z in D,Hc z) := by
    rw [←him]
    exact (logCornerPhysicalMap_integral S left north hr hD hsector Hp).trans
      (setIntegral_congr_fun hD fun z hz=>(hpoint z hz).symm)
  have iGr : IntegrableOn (fun z=>(r z)^2*Gp (m z)) D volume := by
    apply (logCornerPhysicalMap_integrableOn_iff S left north hr hD hsector Gp).mp
    rwa [him]
  have hGeq : (∫ x in P,Gp x)=(∫ z in D,(r z)^2*Gp (m z)) := by
    rw [←him]
    exact logCornerPhysicalMap_integral S left north hr hD hsector Gp
  let _ : IsFiniteMeasure (volume.restrict D : Measure E₂) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hsub).trans_lt logCornerInnerAxisRect_compact.measure_lt_top).ne
  have hconst : (∫ _z in D,r0)=r0*(volume : Measure E₂).real D := by
    rw [setIntegral_const,smul_eq_mul,mul_comm]
  have hGineq : (∫ x in P,Gp x)≤r0*((∫ z in D,Gc z)+(volume : Measure E₂).real D) := by
    rw [hGeq,mul_add,←integral_const_mul,←hconst,←integral_add (iGc.const_mul _) (integrable_const r0)]
    apply setIntegral_mono_on iGr ((iGc.const_mul _).add (integrable_const r0)) hD
    intro z hz
    change (r z)^2*Gp (m z)≤r0*Gc z+r0
    have hrp : 0≤r z := (logCornerRadius_pos hr _).le
    have hrr : r z≤r0 := by
      change r0*Real.exp (-(euclideanPlane z).1)≤r0
      exact mul_le_of_le_one_right hr.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz.2.1.1))
    have hc : 0≤Gc z := norm_nonneg _
    have H : r z*Gp (m z)≤Gc z+1 := (logCornerAxisGradient_compare S left north hr z).2
    calc
      _=r z*(r z*Gp (m z)) := by ring
      _≤r z*(Gc z+1) := mul_le_mul_of_nonneg_left H hrp
      _≤r0*(Gc z+1) := mul_le_mul_of_nonneg_right hrr (by positivity)
      _=_ := by ring
  have vD : (volume : Measure E₂).real D≤(volume : Measure E₂).real logCornerInnerAxisRect :=
    measureReal_mono hsub logCornerInnerAxisRect_compact.measure_lt_top.ne
  have vDM : (volume : Measure E₂).real D/M≤(volume : Measure E₂).real logCornerInnerAxisRect :=
    (div_le_self (measureReal_nonneg) hM).trans vD
  refine ⟨iGp,iHp,iGc,iHc,nGp,nHp,hHeq,?_,?_⟩
  · rwa [hHeq]
  · refine (div_le_div_of_nonneg_right hGineq hMp.le).trans ?_
    rw [mul_div_assoc,add_div]
    exact mul_le_mul_of_nonneg_left (add_le_add gbound vDM) hr.le

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
