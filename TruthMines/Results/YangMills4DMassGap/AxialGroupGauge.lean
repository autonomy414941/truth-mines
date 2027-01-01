/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.PeriodicAxialHaar
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Wilson product-Haar tree gauge for the frozen compact-group model

The ranked forest and incoming-link uniqueness are those already formalized
in Core. The following argument solves the rank recursion in an arbitrary
group and performs the fibrewise Haar reduction for the actual Wilson law.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Finset
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

namespace TruthMines.Results.YangMills4DMassGap.AxialSweep

variable {G : Type} [Group G]
variable (L : Fin 4 → ℕ) [∀ i, NeZero (L i)]

private theorem exists_forestGauge {T : Finset (Link4D L)} {rank : Site4D L → ℕ}
    (hT : IsRankedForest T rank) (u : ForestLinkSub T → G) :
    ∃ g : Site4D L → G, ∀ e : ForestLinkSub T,
      g (shiftSite e.val.1 e.val.2) = g e.val.1 * u e := by
  classical
  let wf : WellFounded (fun x y : Site4D L => rank x < rank y) := (measure rank).wf
  let step (y : Site4D L) (rec : ∀ x, rank x < rank y → G) :=
    if h : (incomingForestLinks T y).Nonempty then
      let e := h.choose
      rec e.val.1 (by
        have hmem := h.choose_spec
        have hy : shiftSite e.val.1 e.val.2 = y := (mem_filter.mp hmem).2
        rw [← hy]
        exact hT.rank_lt _ e.property) * u e
    else 1
  let g := wf.fix step
  refine ⟨g,?_⟩
  intro e
  let y := shiftSite e.val.1 e.val.2
  have he : e ∈ incomingForestLinks T y := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hne : (incomingForestLinks T y).Nonempty := ⟨e,he⟩
  have hc := incomingForestLinks_subsingleton hT y _ hne.choose_spec e he
  change wf.fix step y = wf.fix step e.val.1 * u e
  rw [WellFounded.fix_eq]
  simp only [step,dite_eq_left hne]
  exact congrArg (fun e : ForestLinkSub T => wf.fix step e.val.1 * u e) hc

/-- The ordinary site gauge action on links in the actual periodic geometry. -/
def gaugeActionG (g : Site4D L → G) (U : Link4D L → G) : Link4D L → G :=
  edgeAction Prod.fst (fun e => shiftSite e.1 e.2) g U

omit [∀ i, NeZero (L i)] in
theorem plaquetteHolonomyG_gaugeAction (g : Site4D L → G) (U : Link4D L → G)
    (p : Plaquette4D L) :
    plaquetteHolonomyG (gaugeActionG L g U) p =
      g p.val.1 * plaquetteHolonomyG U p * (g p.val.1)⁻¹ := by
  simp only [gaugeActionG, edgeAction, plaquetteHolonomyG]
  rw [shiftSite_comm p.val.1 p.val.2.2 p.val.2.1]
  group

theorem wilsonActionG_gaugeAction {D : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin D) ℂ)
    (β : ℝ) (g : Site4D L → G) (U : Link4D L → G) :
    wilsonActionG ρ β (gaugeActionG L g U) = wilsonActionG ρ β U := by
  unfold wilsonActionG
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [plaquetteHolonomyG_gaugeAction L, map_mul, map_mul, map_inv]
  have ht :
      (((ρ (g p.val.1)) * ρ (plaquetteHolonomyG U p)) * (ρ (g p.val.1))⁻¹).val.trace =
        (ρ (plaquetteHolonomyG U p)).val.trace := by
    change ((ρ (g p.val.1)).val * (ρ (plaquetteHolonomyG U p)).val *
      ((ρ (g p.val.1))⁻¹).val).trace = _
    rw [Matrix.trace_mul_cycle]
    change (((ρ (g p.val.1))⁻¹ * ρ (g p.val.1)).val *
      (ρ (plaquetteHolonomyG U p)).val).trace = _
    rw [inv_mul_cancel]
    simp
  rw [ht]

section Haar

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

/-- The normalized product Haar law on the complement of the axial tree. -/
def freeHaar : Measure (ChordLinkSub (maximalAxialCombTree L) → G) :=
  Measure.pi fun _ => groupHaar G

/-- Fibrewise maximal-tree gauge fixing for a general compact gauge group,
with no change to the actual full product Haar law. -/
theorem integral_eq_freeHaar (F : (Link4D L → G) → ℝ)
    (hF : Integrable F (configHaarG G L))
    (hinv : ∀ g U, F (gaugeActionG L g U) = F U) :
    (∫ U,F U ∂configHaarG G L) =
      ∫ U,F (pinnedConfig L U) ∂freeHaar (G := G) L := by
  classical
  let T := maximalAxialCombTree L
  let μT : Measure (ForestLinkSub T → G) := Measure.pi fun _ => groupHaar G
  let μC := freeHaar (G := G) L
  let : IsProbabilityMeasure μT := by dsimp [μT]; infer_instance
  let : IsProbabilityMeasure μC := by dsimp [μC,freeHaar]; infer_instance
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D L => G) (InForest T)
  have hsplit : MeasurePreserving split (configHaarG G L) (μT.prod μC) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D L => groupHaar G) (InForest T)
  have hInt : Integrable (fun q => F (split.symm q)) (μT.prod μC) :=
    hsplit.symm.integrable_comp_of_integrable hF
  rw [← hsplit.symm.integral_comp' F, integral_prod _ hInt]
  let : Measure.IsMulLeftInvariant (groupHaar G) := by unfold groupHaar; infer_instance
  let : Measure.IsMulRightInvariant (groupHaar G) := compactProbability_isMulRightInvariant _
  let : Measure.IsMulLeftInvariant μC := by dsimp [μC, freeHaar]; infer_instance
  let : Measure.IsMulRightInvariant μC := by dsimp [μC, freeHaar]; infer_instance
  have hfiber (u : ForestLinkSub T → G) :
      (∫ v : ChordLinkSub T → G,F (split.symm (u,v)) ∂μC) =
        ∫ v,F (pinnedConfig L v) ∂μC := by
    obtain ⟨g,hg⟩ := exists_forestGauge L (isRankedForest_maximalAxialCombTree L) u
    let left (e : ChordLinkSub T) := g e.val.1
    let right (e : ChordLinkSub T) := (g (shiftSite e.val.1 e.val.2))⁻¹
    let C := (MeasurableEquiv.mulLeft left).trans (MeasurableEquiv.mulRight right)
    have hC : MeasurePreserving C μC μC :=
      (measurePreserving_mul_right μC right).comp (measurePreserving_mul_left μC left)
    have heq (v : ChordLinkSub T → G) :
        gaugeActionG L g (split.symm (u,v)) = pinnedConfig L (C v) := by
      funext e
      by_cases he : e ∈ T
      · have hself : InForest T e := he
        have hsplit' := MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_pos
          (fun _ : Link4D L => G) (InForest T) (u,v) hself
        change g e.1 * split.symm (u,v) e * (g (shiftSite e.1 e.2))⁻¹ =
          pinnedConfig L (C v) e
        rw [hsplit',hg ⟨e,he⟩]
        have htree : e ∈ maximalAxialCombTree L := he
        simp [pinnedConfig,htree]
      · have hself : ¬InForest T e := he
        have hsplit' := MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_neg
          (fun _ : Link4D L => G) (InForest T) (u,v) hself
        change g e.1 * split.symm (u,v) e * (g (shiftSite e.1 e.2))⁻¹ =
          pinnedConfig L (C v) e
        rw [hsplit']
        have htree : e ∉ maximalAxialCombTree L := he
        simp only [pinnedConfig,dite_eq_right htree]
        rfl
    calc
      _ = ∫ v,F (pinnedConfig L (C v)) ∂μC := by
        apply integral_congr_ae
        exact ae_of_all _ fun v => (hinv _ _).symm.trans (congrArg F (heq v))
      _ = _ := hC.integral_comp' (fun v : ChordLinkSub T → G => F (pinnedConfig L v))
  simp_rw [hfiber]
  rw [integral_const]
  have hμ : μT.real Set.univ = 1 := by simp [μT,Measure.real]
  rw [hμ,one_smul]

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
/-- Continuity of the actual frozen positive Wilson integrand. -/
theorem continuous_wilsonWeightG {D : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin D) ℂ) (hρ : Continuous ρ) (β : ℝ) :
    Continuous (fun U : Link4D L → G => Real.exp (-wilsonActionG ρ β U)) := by
  have hc : Continuous (fun M : Matrix.unitaryGroup (Fin D) ℂ => M.val.trace.re) := by
    rw [show (fun M : Matrix.unitaryGroup (Fin D) ℂ => M.val.trace.re) =
      fun M => ∑ i : Fin D, (M.val i i).re from funext fun _ => map_sum Complex.reAddGroupHom _ _]
    exact continuous_finsetSum _ fun i _ =>
      Complex.continuous_re.comp (continuous_subtype_val.matrix_elem i i)
  unfold wilsonActionG plaquetteHolonomyG
  exact Real.continuous_exp.comp (continuous_const.mul
    (continuous_finsetSum _ fun p _ =>
      continuous_const.sub ((hc.comp (hρ.comp (by fun_prop))).div_const _))).neg

/-- Exact gauge-fixed integral for the frozen Wilson partition function. -/
theorem partitionFunctionG_eq_freeHaar {D : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin D) ℂ) (hρ : Continuous ρ) (β : ℝ) :
    partitionFunctionG ρ L β =
      ∫ U,Real.exp (-wilsonActionG ρ β (pinnedConfig L U)) ∂freeHaar (G := G) L := by
  unfold partitionFunctionG
  apply integral_eq_freeHaar L
  · exact (continuous_wilsonWeightG L ρ hρ β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · intro g U
    rw [wilsonActionG_gaugeAction L]

end Haar

end TruthMines.Results.YangMills4DMassGap.AxialSweep
