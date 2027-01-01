/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.SU2ChordIncidence
public import TruthMines.Results.YangMills4DMassGap.SU2TiltedMoment
public import Mathlib.Probability.Independence.Integration

/-!
# Actual plaquette first moment on the independently tilted chord slice

Different free boundary occurrences use distinct true link variables.
The entrywise finite product calculation includes both inverse factors.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Finset ProbabilityTheory
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
open TruthMines.Core.Probability.VonMisesFisher
open TruthMines.Results.YangMills4DMassGap.AxialSweep

namespace TruthMines.Results.YangMills4DMassGap.BesselEnergy

variable (L : Fin 4 → ℕ) [∀ i,NeZero (L i)]
local notation "T" => maximalAxialCombTree L
local notation "ChordCfg" => (ChordLinkSub T → SUN 2)
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

def chordTilt (s : ℝ) : Measure ChordCfg := Measure.pi fun _ => linkTilt s
instance (s : ℝ) : IsProbabilityMeasure (chordTilt L s) := by unfold chordTilt; infer_instance

def slotMatrix (p : Plaquette4D L) (k : Fin 4) (U : ChordCfg) : M :=
  if k=0 ∨ k=1 then (pinnedConfig L U (plaquetteEdge p k)).val
  else ((pinnedConfig L U (plaquetteEdge p k))⁻¹).val

def slotMean (s : ℝ) (p : Plaquette4D L) (k : Fin 4) : M :=
  if k ∈ activeSlots L p then (resultant 4 s : ℂ) • (1 : M) else 1

private theorem continuous_slotMatrix (p : Plaquette4D L) (k : Fin 4) :
    Continuous (slotMatrix L p k) := by
  unfold slotMatrix
  split
  · exact continuous_subtype_val.comp ((continuous_apply _).comp (continuous_pinnedConfig L))
  · exact continuous_subtype_val.comp (((continuous_apply _).comp (continuous_pinnedConfig L)).inv)

private theorem sumProduct_mean_active (hL : ∀ i,2≤L i) {s : ℝ} (hs : 0<s)
    (p : Plaquette4D L) (a b : Fin 4 → Fin 2) :
    (∫ U, ∏ k : activeSlots L p, slotMatrix L p k.val U (a k.val) (b k.val) ∂chordTilt L s) =
      ∏ k : activeSlots L p, slotMean L s p k.val (a k.val) (b k.val) := by
  let I := activeSlots L p
  let e : I → ChordLinkSub T := slotChord L p
  let f (k : I) (u : SUN 2) : ℂ :=
    if k.val=0 ∨ k.val=1 then u.val (a k.val) (b k.val) else (u⁻¹).val (a k.val) (b k.val)
  have hf (k : I) : Continuous (f k) := by
    unfold f
    split
    · exact continuous_entry _ _
    · exact (continuous_entry _ _).comp continuous_inv
  have hslot (k : I) (U : ChordCfg) :
      slotMatrix L p k.val U (a k.val) (b k.val) = f k (U (e k)) := by
    have hk : plaquetteEdge p k.val ∉ T := (mem_filter.mp k.property).2
    by_cases h : k.val=0 ∨ k.val=1 <;> simp [slotMatrix,pinnedConfig,hk,f,e,slotChord,h]
  have hind : iIndepFun (fun i : ChordLinkSub T => fun U : ChordCfg => U i) (chordTilt L s) :=
    iIndepFun_pi (μ := fun _ : ChordLinkSub T => linkTilt s)
      (X := fun _ => id) (fun _ => aemeasurable_id)
  have hi : iIndepFun (fun k : I => fun U : ChordCfg => U (e k)) (chordTilt L s) :=
    hind.precomp (slotChord_injective L hL p)
  have hmeas (k : I) : AEMeasurable (fun U : ChordCfg => U (e k)) (chordTilt L s) :=
    (measurable_pi_apply _).aemeasurable
  have hmap (k : I) : (chordTilt L s).map (fun U : ChordCfg => U (e k)) = linkTilt s :=
    (measurePreserving_eval (μ := fun _ : ChordLinkSub T => linkTilt s) (e k)).map_eq
  have hfac := hi.integral_fun_prod_comp hmeas (fun k => by rw [hmap]; exact (hf k).aestronglyMeasurable)
  simp_rw [hslot]
  rw [hfac]
  apply Fintype.prod_congr
  intro k
  rw [← integral_map (hmeas k) (by rw [hmap]; exact (hf k).aestronglyMeasurable),hmap]
  unfold f slotMean
  rw [ite_eq_left k.property]
  split
  · simpa [Matrix.smul_apply,smul_eq_mul] using integral_entry_linkTilt hs (a k.val) (b k.val)
  · simpa [Matrix.smul_apply,smul_eq_mul] using integral_inverse_entry_linkTilt hs (a k.val) (b k.val)

theorem integral_slot_product (hL : ∀ i,2≤L i) {s : ℝ} (hs : 0<s)
    (p : Plaquette4D L) (a b : Fin 4 → Fin 2) :
    (∫ U,∏ k, slotMatrix L p k U (a k) (b k) ∂chordTilt L s) =
      ∏ k,slotMean L s p k (a k) (b k) := by
  classical
  let I := activeSlots L p
  let c := ∏ k ∈ univ \ I, (1 : M) (a k) (b k)
  have hslot : ∀ k ∉ I, ∀ U : ChordCfg, slotMatrix L p k U = 1 := by
    intro k hk U
    have he : plaquetteEdge p k ∈ T := by
      by_contra h
      exact hk (mem_filter.mpr ⟨mem_univ _,h⟩)
    simp [slotMatrix,pinnedConfig,he]
  have hprod (U : ChordCfg) : (∏ k,slotMatrix L p k U (a k) (b k)) =
      (∏ k : I,slotMatrix L p k.val U (a k.val) (b k.val))*c := by
    rw [prod_coe_sort (s := I) (f := fun k => slotMatrix L p k U (a k) (b k))]
    unfold c
    have heq : ∏ k ∈ univ \ I,slotMatrix L p k U (a k) (b k) =
       ∏ k ∈ univ \ I,(1 : M) (a k) (b k) := prod_congr rfl fun k hk => by
         rw [hslot k (mem_sdiff.mp hk).2 U]
    rw [← heq, ← prod_union (sdiff_disjoint.symm),union_sdiff_of_subset (subset_univ _)]
  have hmean : (∏ k,slotMean L s p k (a k) (b k)) =
      (∏ k : I,slotMean L s p k.val (a k.val) (b k.val))*c := by
    rw [prod_coe_sort (s := I) (f := fun k => slotMean L s p k (a k) (b k))]
    unfold c
    have heq : ∏ k ∈ univ \ I,slotMean L s p k (a k) (b k) =
       ∏ k ∈ univ \ I,(1 : M) (a k) (b k) := prod_congr rfl fun k hk => by
         simp [slotMean,(mem_sdiff.mp hk).2,I]
    rw [← heq,← prod_union (sdiff_disjoint.symm),union_sdiff_of_subset (subset_univ _)]
  simp_rw [hprod]
  rw [integral_mul_const,sumProduct_mean_active L hL hs,hmean]

private theorem trace_word (A : Fin 4 → M) :
    (A 0*A 1*A 2*A 3).trace =
      ∑ i : Fin 2,∑ l : Fin 2,∑ k : Fin 2,∑ j : Fin 2,
        ∏ q : Fin 4,(A q) ((![i,j,k,l] : Fin 4 → Fin 2) q) ((![j,k,l,i] : Fin 4 → Fin 2) q) := by
  simp [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fin.prod_univ_four]
  ring

theorem integral_plaquette_trace (hL : ∀ i,2≤L i) {s : ℝ} (hs : 0<s) (p : Plaquette4D L) :
    (∫ U,(plaquetteHolonomyG (pinnedConfig L U) p).val.trace ∂chordTilt L s) =
      2*(resultant 4 s:ℂ)^(activeSlots L p).card := by
  have he (U : ChordCfg) :
      (plaquetteHolonomyG (pinnedConfig L U) p).val.trace =
        (slotMatrix L p 0 U*slotMatrix L p 1 U*slotMatrix L p 2 U*slotMatrix L p 3 U).trace := by
    simp [plaquetteHolonomyG,plaquetteEdge,slotMatrix]
  have hInt (i l k j : Fin 2) : Integrable (fun U : ChordCfg =>
      ∏ q : Fin 4,slotMatrix L p q U ((![i,j,k,l] : Fin 4 → Fin 2) q)
        ((![j,k,l,i] : Fin 4 → Fin 2) q)) (chordTilt L s) :=
    (continuous_finsetProd _ (fun q _ => (continuous_slotMatrix L p q).matrix_elem _ _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he' (U : ChordCfg) := (he U).trans (trace_word (fun q => slotMatrix L p q U))
  simp_rw [he']
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => hInt i l k j]
  simp_rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun j _ => hInt _ l k j,
    integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => hInt _ _ k j,
    integral_finsetSum _ fun j _ => hInt _ _ _ j, integral_slot_product L hL hs]
  rw [← trace_word (slotMean L s p)]
  let r (q : Fin 4) : ℂ := if q ∈ activeSlots L p then (resultant 4 s:ℂ) else 1
  have hm (q : Fin 4) : slotMean L s p q = r q • (1 : M) := by
    by_cases h : q ∈ activeSlots L p <;> simp [slotMean,r,h]
  simp_rw [hm]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,Matrix.trace_smul,Matrix.trace_one]
  have hr : r 0*r 1*r 2*r 3=(resultant 4 s:ℂ)^(activeSlots L p).card := by
    rw [← Fin.prod_univ_four,show (∏ q,r q)=∏ q,(if q ∈ activeSlots L p then (resultant 4 s:ℂ) else 1) from rfl,
      prod_ite_mem_eq,prod_const]
  simpa [smul_eq_mul,mul_assoc,mul_comm,mul_left_comm] using congrArg (fun z : ℂ => z*2) hr

theorem integral_plaquette_halfTrace (hL : ∀ i,2≤L i) {s : ℝ} (hs : 0<s) (p : Plaquette4D L) :
    (∫ U,halfTrace (plaquetteHolonomyG (pinnedConfig L U) p) ∂chordTilt L s) =
      (resultant 4 s)^(activeSlots L p).card := by
  have hc : Continuous (fun U : ChordCfg => (plaquetteHolonomyG (pinnedConfig L U) p).val.trace) := by
    unfold Matrix.trace
    apply continuous_finsetSum
    intro i hi
    exact (continuous_subtype_val.comp ((continuous_plaquetteHolonomy L p).comp
      (continuous_pinnedConfig L))).matrix_elem _ _
  have hInt := hc.integrable_of_hasCompactSupport (μ := chordTilt L s) (HasCompactSupport.of_compactSpace _)
  unfold halfTrace
  rw [integral_div]
  have he : (∫ U : ChordCfg,(plaquetteHolonomyG (pinnedConfig L U) p).val.trace.re ∂chordTilt L s) =
      (∫ U : ChordCfg,(plaquetteHolonomyG (pinnedConfig L U) p).val.trace ∂chordTilt L s).re := integral_re hInt
  rw [he,integral_plaquette_trace L hL hs]
  simp
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

end TruthMines.Results.YangMills4DMassGap.BesselEnergy
