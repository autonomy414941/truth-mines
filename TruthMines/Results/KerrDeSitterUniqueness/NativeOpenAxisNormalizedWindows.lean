/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePolarWindowNormalization
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteWindowCover
import Mathlib.Tactic

/-! # Open-axis windows normalized by the actual polar supremum

The individual normalization is defined by the genuine unit windows.
On an arbitrary bounded physical axis interval inside the prescribed
horizon margins, the actual energy is at most the number of unit
pieces times that normalization. All coordinates and measures are
the native physical ones; no family-wide bound is concluded.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.WindowEnergy

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The true physical rectangle represented by a normalized axis strip. -/
def nativeOpenAxisPhysicalRect (north : Bool) (δ a b : ℝ) : Set OrbitPlane :=
  Icc a b ×ˢ Icc (relativeAxisCollarLower north δ) (relativeAxisCollarUpper north δ)

/-- Dividing the first actual physical coordinate by the positive
modulus gives precisely the prescribed normalized strip. -/
theorem nativeOpenAxisPhysicalRect_preimage (S : Space) (north : Bool) (δ a b : ℝ) :
    euclideanPlane ⁻¹' nativeOpenAxisPhysicalRect north δ a b =
      physicalTargetPoint S ⁻¹' nativeOpenAxisWindow S north δ a b := by
  ext z
  change (a≤z 0 ∧ z 0≤b) ∧
    z 1∈Icc (relativeAxisCollarLower north δ) (relativeAxisCollarUpper north δ) ↔
      (a/S.μ≤z 0/S.μ ∧ z 0/S.μ≤b/S.μ) ∧
      z 1∈Icc (relativeAxisCollarLower north δ) (relativeAxisCollarUpper north δ)
  rw [div_le_div_iff_of_pos_right S.μ_pos,div_le_div_iff_of_pos_right S.μ_pos]

private theorem axis_euclideanPlane_measurableEmbedding : MeasurableEmbedding euclideanPlane := by
  have he : (physicalPlaneMeasurableEquiv : E₂→OrbitPlane)=euclideanPlane :=
    funext physicalPlaneMeasurableEquiv_apply
  rw [← he]
  exact physicalPlaneMeasurableEquiv.measurableEmbedding

/-- In the true physical coordinates, the rectangular integral is an
ordinary product Lebesgue integral (no extra Jacobian is inserted). -/
theorem nativeOpenAxisPhysicalRect_integral (S : Space) (north : Bool) (δ a b : ℝ)
    (f : OrbitPlane→ℝ) :
    (∫ z in physicalTargetPoint S ⁻¹' nativeOpenAxisWindow S north δ a b,
      f (physicalTargetPoint S z))=
      ∫ z in nativeOpenAxisPhysicalRect north δ a b,f (horizonOrbit S false z) := by
  rw [← nativeOpenAxisPhysicalRect_preimage]
  change (∫ z in euclideanPlane ⁻¹' nativeOpenAxisPhysicalRect north δ a b,
    f (horizonOrbit S false (euclideanPlane z)))=_
  rw [← axis_euclideanPlane_measurableEmbedding.setIntegral_map
    (fun z=>f (horizonOrbit S false z)) (nativeOpenAxisPhysicalRect north δ a b),
    euclideanPlane_measurePreserving.map_eq]

private theorem nativeOpenAxisPhysicalRect_integrable (S : Space) (north : Bool)
    (δ a b : ℝ) {f : OrbitPlane→ℝ}
    (hf : IntegrableOn (fun z=>f (physicalTargetPoint S z))
      (physicalTargetPoint S ⁻¹' nativeOpenAxisWindow S north δ a b) volume) :
    IntegrableOn (fun z=>f (horizonOrbit S false z))
      (nativeOpenAxisPhysicalRect north δ a b) volume := by
  have he := nativeOpenAxisPhysicalRect_preimage S north δ a b
  rw [← he] at hf
  unfold IntegrableOn at hf ⊢
  rw [← euclideanPlane_measurePreserving.map_eq,axis_euclideanPlane_measurableEmbedding.restrict_map]
  exact axis_euclideanPlane_measurableEmbedding.integrable_map_iff.mpr hf

private theorem physicalTargetPoint_ae_of_normalized (S : Space) {K : Set OrbitPlane}
    {q : OrbitPlane→Prop} (h : ∀ᵐ z ∂(volume.restrict K),q z) :
    ∀ᵐ z ∂(volume.restrict (physicalTargetPoint S ⁻¹' K)),q (physicalTargetPoint S z) := by
  apply (physicalTargetPoint_measurableEmbedding S).ae_map_iff.mp
  rw [← (physicalTargetPoint_measurableEmbedding S).restrict_map,physicalTargetPoint_map_volume,
    Measure.restrict_smul]
  exact Measure.ae_smul_measure h _

/-- For arbitrary length, both physical pullbacks are integrable; their
nonnegativity follows from the genuine conformal norm and coercive
square completion. No normalized integral bound is used in this step. -/
theorem nativeOpenAxisPhysical_integrable_nonneg (S : Space) (T : GlobalTwist S)
    (north : Bool) {a b δ B : ℝ} (ha : 0<a) (hb : b<S.μ*Real.pi)
    (hδ : 0<δ) (hδπ : δ<Real.pi) (hB : 0≤B)
    (htwist : ∀ z∈relativeAxisCollar north δ,|nativeAxisNormalizedTwist S T north z|≤B) :
    let K := nativeOpenAxisWindow S north δ a b
    let P := physicalTargetPoint S ⁻¹' K
    let G := nativeOpenAxisGradient S
    let H := nativeOpenAxisSquareDensity S T north B
    IntegrableOn (fun z=>G (physicalTargetPoint S z)) P volume ∧
    IntegrableOn (fun z=>H (physicalTargetPoint S z)) P volume ∧
    (∀ᵐ z ∂(volume.restrict P),0≤G (physicalTargetPoint S z)) ∧
    (∀ᵐ z ∂(volume.restrict P),0≤H (physicalTargetPoint S z)) := by
  let K := nativeOpenAxisWindow S north δ a b
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hIG : IntegrableOn (nativeOpenAxisGradient S) K volume :=
    (nativeOpenAxisGradient_continuous S).continuousOn.integrableOn_compact hK
  have hIH : IntegrableOn (nativeOpenAxisSquareDensity S T north B) K volume :=
    (nativeOpenAxisSquareDensity_continuousOn S T north ha hb hδ hδπ).integrableOn_compact hK
  refine ⟨physicalTargetPoint_integrableOn S hIG,physicalTargetPoint_integrableOn S hIH,?_,?_⟩
  · exact Eventually.of_forall fun _=>Real.sqrt_nonneg _
  · exact physicalTargetPoint_ae_of_normalized S
      (nativeOpenAxisSquareDensity_ae_nonneg S T north ha hb hδ hδπ hB htwist)

/-- The exact open-axis normalization bound for any physical distance
between the given two horizon margins. The same actual positive M
controls every unit subinterval by its supremum definition. Applying
the finite partition to the sum of the two genuine densities proves
both separate normalized estimates. -/
theorem nativeOpenAxis_normalization_window_bound (S : Space) (T : GlobalTwist S)
    (north : Bool) {r0 δ B d : ℝ}
    (hr : 0<r0) (hrx : r0≤S.μ*Real.pi/2) (hry : r0≤Real.pi/2)
    (hrδ : r0≤δ) (hδ : 0<δ) (hδπ : δ<Real.pi) (hB : 0≤B) (hd : 0<d)
    (htwist : ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)
    {a b : ℝ} (ha : d≤a) (hab : a≤b) (hb : b≤S.μ*Real.pi-d) :
    let M := nativePolarNormalization S T r0 δ B d
    let K := nativeOpenAxisWindow S north δ a b
    let P := physicalTargetPoint S ⁻¹' K
    let G := nativeOpenAxisGradient S
    let H := nativeOpenAxisSquareDensity S T north B
    let C := (⌈b-a⌉₊:ℝ)+1
    0<M ∧
    IntegrableOn (fun z=>G (physicalTargetPoint S z)) P volume ∧
    IntegrableOn (fun z=>H (physicalTargetPoint S z)) P volume ∧
    (∀ᵐ z ∂(volume.restrict P),0≤G (physicalTargetPoint S z)) ∧
    (∀ᵐ z ∂(volume.restrict P),0≤H (physicalTargetPoint S z)) ∧
    (∫ z in P,G (physicalTargetPoint S z))+(∫ z in P,H (physicalTargetPoint S z))≤C*M ∧
    (∫ z in P,G (physicalTargetPoint S z))≤C*M ∧
    (∫ z in P,H (physicalTargetPoint S z))≤C*M ∧
    (∫ z in P,G (physicalTargetPoint S z))/M≤C ∧
    (∫ z in P,H (physicalTargetPoint S z))/M≤C := by
  let M := nativePolarNormalization S T r0 δ B d
  let K := nativeOpenAxisWindow S north δ a b
  let P := physicalTargetPoint S ⁻¹' K
  let G := nativeOpenAxisGradient S
  let H := nativeOpenAxisSquareDensity S T north B
  let C := (⌈b-a⌉₊:ℝ)+1
  let F (z : OrbitPlane) := G z+H z
  let A := Icc (relativeAxisCollarLower north δ) (relativeAxisCollarUpper north δ)
  let FP (z : OrbitPlane) := F (horizonOrbit S false z)
  have hM : 0<M := (by norm_num : (0:ℝ)<1).trans_le (nativePolarNormalization_pos S T r0 δ B d)
  have hbd := nativePolarWindowValues_bddAbove S T hr hrx hry hrδ hδ hδπ hB hd htwist
  obtain ⟨hIG,hIH,hNG,hNH⟩ := nativeOpenAxisPhysical_integrable_nonneg S T north
    (hd.trans_le ha) (hb.trans_lt (sub_lt_self _ hd)) hδ hδπ hB (htwist north)
  have hIF : IntegrableOn (fun z=>F (physicalTargetPoint S z)) P volume := hIG.add hIH
  have hprod : IntegrableOn FP (Icc a b ×ˢ A) volume :=
    nativeOpenAxisPhysicalRect_integrable S north δ a b hIF
  have hunit (c e : ℝ) (hac : a≤c) (hce : c≤e) (heb : e≤b) (hw : e-c≤1) :
      (∫ z in Icc c e ×ˢ A,FP z)≤M := by
    have hv : (NativePolarWindow.axis north c e).Valid S d :=
      ⟨ha.trans hac,hce,heb.trans hb,hw⟩
    have hs := nativePolarWindowEnergy_le_normalization S T hbd hv
    let K' := nativeOpenAxisWindow S north δ c e
    let P' := physicalTargetPoint S ⁻¹' K'
    change (∫ z in P',G (physicalTargetPoint S z))+
      (∫ z in P',H (physicalTargetPoint S z))≤M at hs
    have hsub : P'⊆P := by
      intro z hz
      have hz' : physicalTargetPoint S z∈K' := hz
      exact ⟨⟨(div_le_div_of_nonneg_right hac S.μ_pos.le).trans hz'.1.1,
        hz'.1.2.trans (div_le_div_of_nonneg_right heb S.μ_pos.le)⟩,hz'.2⟩
    have hi : (∫ z in P',F (physicalTargetPoint S z)) =
        (∫ z in P',G (physicalTargetPoint S z))+
        (∫ z in P',H (physicalTargetPoint S z)) :=
      integral_add (hIG.mono_set hsub) (hIH.mono_set hsub)
    have h := hs
    rw [← hi,nativeOpenAxisPhysicalRect_integral S north δ c e F] at h
    exact h
  have hC := rectangle_integral_le_finite_window_cover A FP
    (L:=b-a) measurableSet_Icc hab le_rfl hM.le hprod hunit
  have hsum : (∫ z in P,G (physicalTargetPoint S z))+
      (∫ z in P,H (physicalTargetPoint S z))≤C*M := by
    have hi : (∫ z in P,F (physicalTargetPoint S z)) =
        (∫ z in P,G (physicalTargetPoint S z))+
        (∫ z in P,H (physicalTargetPoint S z)) := integral_add hIG hIH
    rw [← hi,nativeOpenAxisPhysicalRect_integral S north δ a b F]
    exact hC
  have hGle : (∫ z in P,G (physicalTargetPoint S z))≤C*M := by
    linarith only [hsum,integral_nonneg_of_ae hNH]
  have hHle : (∫ z in P,H (physicalTargetPoint S z))≤C*M := by
    linarith only [hsum,integral_nonneg_of_ae hNG]
  exact ⟨hM,hIG,hIH,hNG,hNH,hsum,hGle,hHle,(div_le_iff₀ hM).mpr hGle,(div_le_iff₀ hM).mpr hHle⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
