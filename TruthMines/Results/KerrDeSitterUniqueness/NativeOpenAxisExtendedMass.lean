/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerInnerAxisMass
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisNormalizedWindows
import Mathlib.Tactic

/-! # Extended physical open-axis normalized mass

The narrow physical collar may approach the fixed inner horizon
distance r0/8 even when the original polar normalization controls
axis windows only at distance d. The two actual reverse corner
seams cover the missing end pieces, and a clipped central interval
uses the original axis mass bound. -/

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

private theorem inner_patch_mem (S : Space) (left north : Bool) {r0 : ℝ} {z : E₂}
    (hx : (if left then z 0 else S.μ*Real.pi-z 0)∈Icc (r0/8) (r0/2))
    (hy : z 1∈Icc (relativeAxisCollarLower north (r0/16)) (relativeAxisCollarUpper north (r0/16))) :
    z∈logCornerInnerAxisPatch S left north r0 := by
  let X := if left then z 0 else S.μ*Real.pi-z 0
  let Y := if north then z 1 else Real.pi-z 1
  have hY : Y∈Icc 0 (r0/16) := by
    cases north <;> simp only [Y,relativeAxisCollarLower,relativeAxisCollarUpper,
      Bool.false_eq_true,ite_false,ite_true,Set.mem_Icc] at hy ⊢ <;>
      exact ⟨by linarith [hy.1,hy.2],by linarith [hy.1,hy.2]⟩
  refine ⟨(X,Y),⟨hx,hY⟩,?_⟩
  calc
    _=microscopicEuclidean (euclideanPlane z) := by
      apply congrArg microscopicEuclidean
      change (S.μ*logCornerSide left+logCornerSign left*X,
        logCornerSide north+logCornerSign north*Y)=(z 0,z 1)
      cases left <;> cases north <;>
        simp [X,Y,logCornerSide,logCornerSign] <;> ring
    _=z := microscopicEuclidean_leftInv z

/-- The central interval is clipped at the original positive margin.
The missing pieces of the narrow axis collar lie in the two genuine
inner seam patches. This inclusion is valid even for an empty central
interval. -/
theorem nativeOpenAxis_extended_cover (S : Space) (north : Bool) {r0 δ d a b : ℝ}
    (hr : 0<r0) (hrδ : r0≤δ) (hd : d≤r0/4)
    (ha : r0/8≤a) (hb : b≤S.μ*Real.pi-r0/8) :
    physicalTargetPoint S ⁻¹' nativeOpenAxisWindow S north (r0/16) a b ⊆
      logCornerInnerAxisPatch S true north r0 ∪
      (logCornerInnerAxisPatch S false north r0 ∪
        physicalTargetPoint S ⁻¹' nativeOpenAxisWindow S north δ (max a d) (min b (S.μ*Real.pi-d))) := by
  rw [←nativeOpenAxisPhysicalRect_preimage]
  intro z hz
  change z 0∈Icc a b ∧
    z 1∈Icc (relativeAxisCollarLower north (r0/16)) (relativeAxisCollarUpper north (r0/16)) at hz
  by_cases hl : z 0<d
  · apply Or.inl
    apply inner_patch_mem S true north _ hz.2
    change z 0∈Icc (r0/8) (r0/2)
    exact ⟨ha.trans hz.1.1,by linarith [hl,hd]⟩
  · by_cases hh : S.μ*Real.pi-d<z 0
    · apply Or.inr
      apply Or.inl
      apply inner_patch_mem S false north _ hz.2
      change S.μ*Real.pi-z 0∈Icc (r0/8) (r0/2)
      exact ⟨by linarith [hz.1.2,hb],by linarith [hh,hd]⟩
    · apply Or.inr
      apply Or.inr
      rw [←nativeOpenAxisPhysicalRect_preimage]
      change z 0∈Icc (max a d) (min b (S.μ*Real.pi-d)) ∧
        z 1∈Icc (relativeAxisCollarLower north δ) (relativeAxisCollarUpper north δ)
      refine ⟨⟨max_le hz.1.1 (le_of_not_gt hl),le_min hz.1.2 (le_of_not_gt hh)⟩,?_⟩
      have hy := hz.2
      cases north <;> simp only [relativeAxisCollarLower,relativeAxisCollarUpper,
        Bool.false_eq_true,ite_false,ite_true,Set.mem_Icc] at hy ⊢ <;>
        exact ⟨by linarith [hy.1,hy.2,hrδ],by linarith [hy.1,hy.2,hrδ]⟩

private theorem physical_mass_union {U V : Set E₂} {f : E₂→ℝ}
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

private theorem physical_mass_three {P U V W : Set E₂} {f : E₂→ℝ} {M A C : ℝ}
    (hM : 0<M) (hU : MeasurableSet U) (hV : MeasurableSet V) (hW : MeasurableSet W)
    (hcover : P⊆U∪(V∪W))
    (iU : IntegrableOn f U volume) (iV : IntegrableOn f V volume) (iW : IntegrableOn f W volume)
    (nU : 0≤ᵐ[volume.restrict U] f) (nV : 0≤ᵐ[volume.restrict V] f) (nW : 0≤ᵐ[volume.restrict W] f)
    (bU : (∫z in U,f z)/M≤A) (bV : (∫z in V,f z)/M≤A) (bW : (∫z in W,f z)/M≤C) :
    IntegrableOn f P volume ∧ (0≤ᵐ[volume.restrict P] f) ∧
      (∫z in P,f z)/M≤2*A+C := by
  obtain ⟨ivw,nvw,bvw⟩ := physical_mass_union hV hW iV iW nV nW
  obtain ⟨iu,nun,bun⟩ := physical_mass_union hU (hV.union hW) iU ivw nU nvw
  refine ⟨iu.mono_set hcover,ae_restrict_of_ae_restrict_of_subset hcover nun,?_⟩
  have hb := setIntegral_mono_set iu nun hcover.eventuallySubset
  calc
    _≤(∫z in U∪(V∪W),f z)/M := div_le_div_of_nonneg_right hb hM.le
    _≤((∫z in U,f z)+(∫z in V∪W,f z))/M := div_le_div_of_nonneg_right bun hM.le
    _≤((∫z in U,f z)+((∫z in V,f z)+(∫z in W,f z)))/M :=
      div_le_div_of_nonneg_right (add_le_add_right bvw _) hM.le
    _≤2*A+C := by
      rw [add_div,add_div]
      linarith only [bU,bV,bW]

/-- The common, fixed-radius normalized mass bound for a physical
window extending down to distance r0/8 from either horizon. The
normalization is still the original one using the margin d. -/
theorem nativeOpenAxis_extended_normalization_mass (S : Space) (T : GlobalTwist S)
    (north : Bool) {r0 δ B d : ℝ} (hr : 0<r0) (hrx : r0≤S.μ*Real.pi/2)
    (hry : r0≤Real.pi/2) (hrδ : r0≤δ) (hδ : 0<δ) (hδπ : δ<Real.pi)
    (hB : 0≤B) (hd : 0<d) (_hLower : r0/8≤d) (hUpper : d≤r0/4)
    (hb : ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)
    {a b L : ℝ} (ha : r0/8≤a) (_hab : a≤b) (hbnd : b≤S.μ*Real.pi-r0/8) (hL : b-a≤L) :
    let P := physicalTargetPoint S ⁻¹' nativeOpenAxisWindow S north (r0/16) a b
    let Gp := nativeOpenAxisGradient S∘physicalTargetPoint S
    let Hp := nativeOpenAxisSquareDensity S T north B∘physicalTargetPoint S
    let M := nativePolarNormalization S T r0 δ B d
    let C : ℝ := (⌈Real.log 8⌉₊:ℝ)+1
    let K : ℝ := 2*max C (r0*(C+(volume:Measure E₂).real logCornerInnerAxisRect))+((⌈L⌉₊:ℝ)+1)
    0≤K ∧ IntegrableOn Gp P volume ∧ IntegrableOn Hp P volume ∧
      (0≤ᵐ[volume.restrict P] Gp) ∧ (0≤ᵐ[volume.restrict P] Hp) ∧
      (∫z in P,Gp z)/M≤K ∧ (∫z in P,Hp z)/M≤K := by
  let P := physicalTargetPoint S ⁻¹' nativeOpenAxisWindow S north (r0/16) a b
  let Gp := nativeOpenAxisGradient S∘physicalTargetPoint S
  let Hp := nativeOpenAxisSquareDensity S T north B∘physicalTargetPoint S
  let M := nativePolarNormalization S T r0 δ B d
  let C : ℝ := (⌈Real.log 8⌉₊:ℝ)+1
  let A := max C (r0*(C+(volume:Measure E₂).real logCornerInnerAxisRect))
  let J : ℝ := (⌈L⌉₊:ℝ)+1
  let U := logCornerInnerAxisPatch S true north r0
  let V := logCornerInnerAxisPatch S false north r0
  let c := max a d
  let e := min b (S.μ*Real.pi-d)
  let W := physicalTargetPoint S ⁻¹' nativeOpenAxisWindow S north δ c e
  have hM : 0<M := (by norm_num : (0:ℝ)<1).trans_le (nativePolarNormalization_pos S T r0 δ B d)
  have hC : 0≤C := by dsimp [C];positivity
  have hA : 0≤A := hC.trans (le_max_left _ _)
  have hJ : 0≤J := by dsimp [J];positivity
  have hU : MeasurableSet U := (logCornerInnerAxisPatch_compact S true north r0).measurableSet
  have hV : MeasurableSet V := (logCornerInnerAxisPatch_compact S false north r0).measurableSet
  have hW : MeasurableSet W :=
    (measurableSet_Icc.prod measurableSet_Icc).preimage (physicalTargetPoint_smooth S).continuous.measurable
  have hcover : P⊆U∪(V∪W) := nativeOpenAxis_extended_cover S north hr hrδ hUpper ha hbnd
  obtain ⟨iGU,iHU,_,_,nGU,nHU,_,bHU,bGU⟩ :=
    nativeLogCorner_innerAxis_normalization_mass S T true north hr hrx hry hrδ hδ hδπ hB hd hb
  obtain ⟨iGV,iHV,_,_,nGV,nHV,_,bHV,bGV⟩ :=
    nativeLogCorner_innerAxis_normalization_mass S T false north hr hrx hry hrδ hδ hδπ hB hd hb
  have bGU' : (∫z in U,Gp z)/M≤A := bGU.trans (le_max_right _ _)
  have bGV' : (∫z in V,Gp z)/M≤A := bGV.trans (le_max_right _ _)
  have bHU' : (∫z in U,Hp z)/M≤A := bHU.trans (le_max_left _ _)
  have bHV' : (∫z in V,Hp z)/M≤A := bHV.trans (le_max_left _ _)
  have hw : IntegrableOn Gp W volume ∧ IntegrableOn Hp W volume ∧
      (0≤ᵐ[volume.restrict W] Gp) ∧ (0≤ᵐ[volume.restrict W] Hp) ∧
      (∫z in W,Gp z)/M≤J ∧ (∫z in W,Hp z)/M≤J := by
    by_cases hc : c≤e
    · obtain ⟨_,ig,ih,ng,nh,_,_,_,bg,bh⟩ := nativeOpenAxis_normalization_window_bound
        S T north hr hrx hry hrδ hδ hδπ hB hd hb (le_max_right a d) hc (min_le_right b _)
      have hlen : e-c≤L := by linarith [le_max_left a d,min_le_left b (S.μ*Real.pi-d)]
      have hceil : (⌈e-c⌉₊:ℝ)+1≤J := by
        have hceil0 : (⌈e-c⌉₊:ℝ)≤(⌈L⌉₊:ℝ) := by exact_mod_cast Nat.ceil_mono hlen
        dsimp [J]
        linarith
      exact ⟨ig,ih,ng,nh,bg.trans hceil,bh.trans hceil⟩
    · have he : W=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        have h : physicalTargetPoint S z∈nativeOpenAxisWindow S north δ c e := hz
        have hce : c/S.μ≤e/S.μ := h.1.1.trans h.1.2
        exact hc ((div_le_div_iff_of_pos_right S.μ_pos).mp hce)
      rw [he]
      refine ⟨by simp,by simp,?_,?_,by simpa using hJ,by simpa using hJ⟩
      · change ∀ᵐ z ∂(volume.restrict (∅:Set E₂)),0≤Gp z
        simp
      · change ∀ᵐ z ∂(volume.restrict (∅:Set E₂)),0≤Hp z
        simp
  obtain ⟨iGW,iHW,nGW,nHW,bGW,bHW⟩ := hw
  obtain ⟨ig,ng,bg⟩ := physical_mass_three hM hU hV hW hcover iGU iGV iGW nGU nGV nGW bGU' bGV' bGW
  obtain ⟨ih,nh,bh⟩ := physical_mass_three hM hU hV hW hcover iHU iHV iHW nHU nHV nHW bHU' bHV' bHW
  exact ⟨by positivity,ig,ih,ng,nh,bg,bh⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
