/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.Statement
public import TruthMines.Results.YangMills4DMassGap.PeriodicAxialSweep
public import TruthMines.Results.YangMills4DMassGap.TriangularHaarCoordinates
public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactHomogeneousHaar
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Exact Haar integration of the periodic axial sweep

The chosen plaquette substitutions use the actual frozen Wilson plaquette
holonomies. Their product-Haar-preserving homeomorphism also works on the
tree-fixed chord slice; the remaining four winding coordinates stay fixed.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Finset
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic.Homogeneous
open TruthMines.Results.YangMills4DMassGap.TriangularHaar

namespace TruthMines.Results.YangMills4DMassGap.AxialSweep

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
variable (L : Fin 4 → ℕ) [∀ i, NeZero (L i)]

/-- The product of the plaquette factors before the chosen occurrence. -/
def plaquettePrefix (p : Plaquette4D L) (s : Fin 4) (U : Link4D L → G) : G :=
  if s = 0 then 1
  else if s = 1 then U (plaquetteEdge p 0)
  else if s = 2 then U (plaquetteEdge p 0) * U (plaquetteEdge p 1)
  else U (plaquetteEdge p 0) * U (plaquetteEdge p 1) * (U (plaquetteEdge p 2))⁻¹

/-- The product of the plaquette factors after the chosen occurrence. -/
def plaquetteSuffix (p : Plaquette4D L) (s : Fin 4) (U : Link4D L → G) : G :=
  if s = 0 then U (plaquetteEdge p 1) * (U (plaquetteEdge p 2))⁻¹ * (U (plaquetteEdge p 3))⁻¹
  else if s = 1 then (U (plaquetteEdge p 2))⁻¹ * (U (plaquetteEdge p 3))⁻¹
  else if s = 2 then (U (plaquetteEdge p 3))⁻¹
  else 1

def positiveSlot (s : Fin 4) : Bool := decide (s = 0 ∨ s = 1)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] [∀ i,NeZero (L i)] in
theorem affine_plaquette (p : Plaquette4D L) (s : Fin 4) (U : Link4D L → G) :
    affine (plaquettePrefix L p s U) (plaquetteSuffix L p s U) (positiveSlot s) (U (plaquetteEdge p s)) =
      plaquetteHolonomyG U p := by
  fin_cases s <;> simp [plaquettePrefix, plaquetteSuffix, positiveSlot, affine, plaquetteEdge, plaquetteHolonomyG,
    mul_assoc]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] [∀ i,NeZero (L i)] in
private theorem prefix_congr (p : Plaquette4D L) (s : Fin 4) (U V : Link4D L → G)
    (h : ∀ t : Fin 4, t ≠ s → U (plaquetteEdge p t) = V (plaquetteEdge p t)) :
    plaquettePrefix L p s U = plaquettePrefix L p s V := by
  fin_cases s
  · simp [plaquettePrefix]
  · simp [plaquettePrefix,h 0 (by decide)]
  · simp [plaquettePrefix,h 0 (by decide),h 1 (by decide)]
  · simp [plaquettePrefix,h 0 (by decide),h 1 (by decide),h 2 (by decide)]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] [∀ i,NeZero (L i)] in
private theorem suffix_congr (p : Plaquette4D L) (s : Fin 4) (U V : Link4D L → G)
    (h : ∀ t : Fin 4, t ≠ s → U (plaquetteEdge p t) = V (plaquetteEdge p t)) :
    plaquetteSuffix L p s U = plaquetteSuffix L p s V := by
  fin_cases s
  · simp [plaquetteSuffix,h 1 (by decide),h 2 (by decide),h 3 (by decide)]
  · simp [plaquetteSuffix,h 2 (by decide),h 3 (by decide)]
  · simp [plaquetteSuffix,h 3 (by decide)]
  · simp [plaquetteSuffix]

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [∀ i,NeZero (L i)] in
private theorem continuous_prefix (p : Plaquette4D L) (s : Fin 4) :
    Continuous (plaquettePrefix L p s : (Link4D L → G) → G) := by
  change Continuous (fun U : Link4D L → G => plaquettePrefix L p s U)
  fin_cases s <;> simp [plaquettePrefix] <;> fun_prop

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [∀ i,NeZero (L i)] in
private theorem continuous_suffix (p : Plaquette4D L) (s : Fin 4) :
    Continuous (plaquetteSuffix L p s : (Link4D L → G) → G) := by
  change Continuous (fun U : Link4D L → G => plaquetteSuffix L p s U)
  fin_cases s <;> simp [plaquetteSuffix] <;> fun_prop

variable (hL : ∀ i, 2 ≤ L i)

def sweepPrefix (e : Link4D L) (U : Link4D L → G) : G :=
  if h : e ∈ sweptLinks L then
    plaquettePrefix L (sweepPlaquette L hL ⟨e,h⟩) (sweepSlot L hL ⟨e,h⟩) U
  else 1

def sweepSuffix (e : Link4D L) (U : Link4D L → G) : G :=
  if h : e ∈ sweptLinks L then
    plaquetteSuffix L (sweepPlaquette L hL ⟨e,h⟩) (sweepSlot L hL ⟨e,h⟩) U
  else 1

def sweepSign (e : Link4D L) : Bool :=
  if h : e ∈ sweptLinks L then positiveSlot (sweepSlot L hL ⟨e,h⟩) else true

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] in
private theorem sweepPrefix_depends :
    DependsBelow (sweptLinks L) (priority L) (sweepPrefix L hL : Link4D L → (Link4D L → G) → G) := by
  intro e he U V h
  simp only [sweepPrefix,dite_eq_left he]
  apply prefix_congr
  exact fun t ht => h _ (sweepSlot_lower L hL ⟨e,he⟩ t ht)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] in
private theorem sweepSuffix_depends :
    DependsBelow (sweptLinks L) (priority L) (sweepSuffix L hL : Link4D L → (Link4D L → G) → G) := by
  intro e he U V h
  simp only [sweepSuffix,dite_eq_left he]
  apply suffix_congr
  exact fun t ht => h _ (sweepSlot_lower L hL ⟨e,he⟩ t ht)

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
private theorem continuous_sweepPrefix (e : Link4D L) :
    Continuous (sweepPrefix L hL e : (Link4D L → G) → G) := by
  by_cases h : e ∈ sweptLinks L
  · change Continuous (fun U : Link4D L → G => sweepPrefix L hL e U)
    simpa [sweepPrefix,h] using continuous_prefix (G := G) L
      (sweepPlaquette L hL ⟨e,h⟩) (sweepSlot L hL ⟨e,h⟩)
  · change Continuous (fun U : Link4D L → G => sweepPrefix L hL e U)
    simpa [sweepPrefix,h] using (continuous_const : Continuous (fun _ : Link4D L → G => (1:G)))

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
private theorem continuous_sweepSuffix (e : Link4D L) :
    Continuous (sweepSuffix L hL e : (Link4D L → G) → G) := by
  by_cases h : e ∈ sweptLinks L
  · change Continuous (fun U : Link4D L → G => sweepSuffix L hL e U)
    simpa [sweepSuffix,h] using continuous_suffix (G := G) L
      (sweepPlaquette L hL ⟨e,h⟩) (sweepSlot L hL ⟨e,h⟩)
  · change Continuous (fun U : Link4D L → G => sweepSuffix L hL e U)
    simpa [sweepSuffix,h] using (continuous_const : Continuous (fun _ : Link4D L → G => (1:G)))

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] in
private theorem sweep_affine (e : sweptLinks L) (U : Link4D L → G) :
    affine (sweepPrefix L hL e.val U) (sweepSuffix L hL e.val U)
      (sweepSign L hL e.val) (U e.val) = plaquetteHolonomyG U (sweepPlaquette L hL e) := by
  simp only [sweepPrefix,sweepSuffix,sweepSign,dite_eq_left e.property]
  simpa only [sweepSlot_eq L hL e] using
    affine_plaquette L (sweepPlaquette L hL e) (sweepSlot L hL e) U

/-- Simultaneously replace all 3|Λ|−3 swept links by their actual plaquette
holonomies. This is a true homeomorphism preserving the frozen full link
Haar probability. Every other coordinate is unchanged. -/
theorem exists_plaquetteHomeomorph :
    ∃ H : (Link4D L → G) ≃ₜ (Link4D L → G),
      (∀ U (e : sweptLinks L), H U e.val = plaquetteHolonomyG U (sweepPlaquette L hL e)) ∧
      (∀ U e, e ∉ sweptLinks L → H U e = U e) ∧
      MeasurePreserving H (configHaarG G L) (configHaarG G L) := by
  let : Measure.IsMulLeftInvariant (groupHaar G) := by unfold groupHaar; infer_instance
  let : Measure.IsMulRightInvariant (groupHaar G) := compactProbability_isMulRightInvariant _
  let : Measure.IsInvInvariant (groupHaar G) := compactHaarInvInvariant _
  obtain ⟨H,hH,hmp⟩ := exists_triangularHomeomorph (groupHaar G) (sweptLinks L) (priority L)
    (sweepPrefix L hL) (sweepSuffix L hL) (sweepSign L hL)
    (sweepPrefix_depends L hL) (sweepSuffix_depends L hL)
    (continuous_sweepPrefix L hL) (continuous_sweepSuffix L hL)
  refine ⟨H, ?_, ?_, hmp⟩
  · intro U e
    rw [hH]
    simpa only [triangularChange,ite_eq_left e.property] using sweep_affine L hL e U
  · intro U e he
    rw [hH]
    simp [triangularChange,he]

/-- Generic frozen-model chord slice, pinning the actual maximal tree to
the identity. -/
def pinnedConfig (U : ChordLinkSub (maximalAxialCombTree L) → G) : Link4D L → G :=
  fun e => if h : e ∈ maximalAxialCombTree L then 1 else U ⟨e,h⟩

private def sweptChords : Finset (ChordLinkSub (maximalAxialCombTree L)) :=
  univ.filter fun e => e.val ∈ sweptLinks L

/-- The analogous Haar homeomorphism on the tree gauge-fixed slice. -/
theorem exists_chordPlaquetteHomeomorph :
    ∃ H : (ChordLinkSub (maximalAxialCombTree L) → G) ≃ₜ
        (ChordLinkSub (maximalAxialCombTree L) → G),
      (∀ U e (he : e.val ∈ sweptLinks L),
        H U e = plaquetteHolonomyG (pinnedConfig L U) (sweepPlaquette L hL ⟨e.val,he⟩)) ∧
      (∀ U e, e.val ∉ sweptLinks L → H U e = U e) ∧
      MeasurePreserving H
        (Measure.pi fun _ : ChordLinkSub (maximalAxialCombTree L) => groupHaar G)
        (Measure.pi fun _ : ChordLinkSub (maximalAxialCombTree L) => groupHaar G) := by
  let T := ChordLinkSub (maximalAxialCombTree L)
  let S := sweptChords L
  let A (e : T) (U : T → G) := sweepPrefix L hL e.val (pinnedConfig L U)
  let B (e : T) (U : T → G) := sweepSuffix L hL e.val (pinnedConfig L U)
  let rank (e : T) := priority L e.val
  have hpin : Continuous (pinnedConfig L : (T → G) → Link4D L → G) := by
    apply continuous_pi
    intro e
    by_cases h : e ∈ maximalAxialCombTree L
    · simpa [pinnedConfig,h] using (continuous_const : Continuous (fun _ : T → G => (1:G)))
    · simpa [pinnedConfig,h] using (continuous_apply (⟨e,h⟩ : T) :
        Continuous (fun U : T → G => U ⟨e,h⟩))
  have hrestrict (e : T) (U V : T → G)
      (h : ∀ f, (f ∉ S ∨ rank f < rank e) → U f = V f) :
      ∀ j, (j ∉ sweptLinks L ∨ priority L j < priority L e.val) →
        pinnedConfig L U j = pinnedConfig L V j := by
    intro j hj
    by_cases ht : j ∈ maximalAxialCombTree L
    · simp [pinnedConfig,ht]
    · simp only [pinnedConfig,dite_eq_right ht]
      exact h ⟨j,ht⟩ (hj.imp_left fun h' h'' => h' (mem_filter.mp h'').2)
  have hA : DependsBelow S rank A := by
    intro e he U V h
    exact sweepPrefix_depends L hL e.val (mem_filter.mp he).2 _ _ (hrestrict e U V h)
  have hB : DependsBelow S rank B := by
    intro e he U V h
    exact sweepSuffix_depends L hL e.val (mem_filter.mp he).2 _ _ (hrestrict e U V h)
  let : Measure.IsMulLeftInvariant (groupHaar G) := by unfold groupHaar; infer_instance
  let : Measure.IsMulRightInvariant (groupHaar G) := compactProbability_isMulRightInvariant _
  let : Measure.IsInvInvariant (groupHaar G) := compactHaarInvInvariant _
  obtain ⟨H,hH,hmp⟩ := exists_triangularHomeomorph (groupHaar G) S rank A B
    (fun e => sweepSign L hL e.val) hA hB
    (fun e => (continuous_sweepPrefix L hL e.val).comp hpin)
    (fun e => (continuous_sweepSuffix L hL e.val).comp hpin)
  refine ⟨H,?_,?_,hmp⟩
  · intro U e he
    have heS : e ∈ S := mem_filter.mpr ⟨mem_univ _,he⟩
    rw [hH]
    simp only [triangularChange,ite_eq_left heS,A,B]
    have hn : e.val ∉ maximalAxialCombTree L := e.property
    simpa [pinnedConfig,hn] using sweep_affine L hL ⟨e.val,he⟩ (pinnedConfig L U)
  · intro U e he
    have heS : e ∉ S := fun h => he (mem_filter.mp h).2
    rw [hH]
    simp [triangularChange,heS]

end TruthMines.Results.YangMills4DMassGap.AxialSweep
