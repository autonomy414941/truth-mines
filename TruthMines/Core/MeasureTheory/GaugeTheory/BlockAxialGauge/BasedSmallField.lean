/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.LogMean.Topology
public import TruthMines.Core.MeasureTheory.GaugeTheory.GaugeTransform
public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing
import Mathlib.Tactic.Group

/-!
# Based gauges and the small-field restriction of the finite Wilson measure

Root sites of an existing ranked forest are fixed. The independent site gauges act
on the native small-curvature torus, and preserve the restriction of the original
Wilson probability measure, without any assumption that the restricted set has positive mass.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge

open Set _root_.MeasureTheory Function
open scoped ENNReal
open LogMean

private theorem forestGauge_at_root {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (T : Finset (Link4D L)) (rank : Site4D L → ℕ) (u : ForestLinkSub T → SUN N)
    (x : Site4D L) (hx : ¬ (incomingForestLinks T x).Nonempty) :
    forestGauge T rank u x = 1 := by
  simp [forestGauge, forestMaxDepth, forestGaugeAux, hx]

theorem continuous_forestGauge_at {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (T : Finset (Link4D L)) (rank : Site4D L → ℕ) (x : Site4D L) :
    Continuous (fun u : ForestLinkSub T → SUN N => forestGauge T rank u x) := by
  have h (k : ℕ) : ∀ y : Site4D L,
      Continuous (fun u : ForestLinkSub T → SUN N => forestGaugeAux T u k y) := by
    induction k with
    | zero => intro y; exact continuous_const
    | succ k ih =>
      intro y
      by_cases hy : (incomingForestLinks T y).Nonempty
      · simp only [forestGaugeAux, hy,↓reduceDIte]
        exact (ih hy.choose.1.1).mul (continuous_apply hy.choose)
      · simp only [forestGaugeAux, hy,↓reduceDIte]
        exact continuous_const
  exact h (forestMaxDepth rank) x

/-- The already existing ranked-forest path products are equivariant
under based gauge changes, including when there is more than one root. -/
theorem forestGauge_gaugeTransform_based {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {T : Finset (Link4D L)} {rank : Site4D L → ℕ} (hT : IsRankedForest T rank)
    (g : Site4D L → SUN N) (hg : ∀ y, ¬ (incomingForestLinks T y).Nonempty → g y = 1)
    (U : GaugeConfig N L) (x : Site4D L) :
    forestGauge T rank (fun e => gaugeTransform g U e.1) x =
      forestGauge T rank (fun e => U e.1) x * (g x)⁻¹ := by
  suffices h : ∀ n : ℕ, ∀ x : Site4D L, rank x = n →
      forestGauge T rank (fun e => gaugeTransform g U e.1) x =
        forestGauge T rank (fun e => U e.1) x * (g x)⁻¹ by
    exact h _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hy
    by_cases hin : (incomingForestLinks T y).Nonempty
    · obtain ⟨e, he⟩ := hin
      have hey : shiftSite e.1.1 e.1.2 = y := (Finset.mem_filter.mp he).2
      have hlt : rank e.1.1 < n := by
        have h := hT.rank_lt e.1 e.2
        rwa [hey, hy] at h
      have ht := forestGauge_target_eq hT (fun e => gaugeTransform g U e.1) e
      have hu := forestGauge_target_eq hT (fun e => U e.1) e
      rw [hey] at ht hu
      rw [ht, hu, ih _ hlt _ rfl]
      simp only [gaugeTransform, hey]
      group
    · rw [forestGauge_at_root T rank _ y hin, forestGauge_at_root T rank _ y hin, hg y hin, inv_one, mul_one]

/-- The independent based gauge factors are precisely the non-root sites. -/
abbrev BasedSite {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (T : Finset (Link4D L)) :=
  {x : Site4D L // (incomingForestLinks T x).Nonempty}

/-- The ordinary site gauge, with the independent factors extended by 1 at roots. -/
noncomputable def extendBased {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {T : Finset (Link4D L)} (g : BasedSite T → SUN N) (x : Site4D L) : SUN N :=
  if hx : (incomingForestLinks T x).Nonempty then g ⟨x, hx⟩ else 1

theorem extendBased_root {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {T : Finset (Link4D L)} (g : BasedSite T → SUN N) (x : Site4D L)
    (hx : ¬ (incomingForestLinks T x).Nonempty) : extendBased g x = 1 := by
  simp [extendBased, hx]

theorem extendBased_apply {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {T : Finset (Link4D L)} (g : BasedSite T → SUN N) (x : BasedSite T) :
    extendBased g x.1 = g x := by
  simp [extendBased, x.2]

theorem extendBased_mul {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {T : Finset (Link4D L)} (g h : BasedSite T → SUN N) :
    extendBased (g*h) = extendBased g * extendBased h := by
  funext x
  by_cases hx : (incomingForestLinks T x).Nonempty <;> simp [extendBased, hx]

theorem continuous_extendBased {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (T : Finset (Link4D L)) : Continuous (extendBased (N := N) (T := T)) := by
  refine continuous_pi fun x => ?_
  by_cases hx : (incomingForestLinks T x).Nonempty
  · simpa [extendBased, hx] using (continuous_apply (⟨x, hx⟩ : BasedSite T) :
      Continuous (fun g : BasedSite T → SUN N => g ⟨x, hx⟩))
  · simpa [extendBased, hx] using (continuous_const : Continuous (fun _ : BasedSite T → SUN N => (1 : SUN N)))

/-- The ranked-forest coordinate, with only the genuinely independent
based gauge factors retained. -/
noncomputable def basedForestCoordinate {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (T : Finset (Link4D L)) (rank : Site4D L → ℕ) (U : GaugeConfig N L) :
    BasedSite T → SUN N := fun x => forestGauge T rank (fun e => U e.1) x.1

/-- Extending the independent orientation recovers the original forest gauge at
every site, not just at a non-root site. -/
theorem extendBased_basedForestCoordinate {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    (T : Finset (Link4D L)) (rank : Site4D L → ℕ) (U : GaugeConfig N L) :
    extendBased (basedForestCoordinate T rank U) = forestGauge T rank (fun e => U e.1) := by
  funext x
  by_cases hx : (incomingForestLinks T x).Nonempty
  · exact extendBased_apply (basedForestCoordinate T rank U) ⟨x, hx⟩
  · rw [extendBased_root _ x hx, forestGauge_at_root T rank _ x hx]

theorem basedForestCoordinate_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {T : Finset (Link4D L)} {rank : Site4D L → ℕ} (hT : IsRankedForest T rank)
    (g : BasedSite T → SUN N) (U : GaugeConfig N L) :
    basedForestCoordinate T rank (gaugeTransform (extendBased g) U) =
      basedForestCoordinate T rank U * g⁻¹ := by
  funext x
  simpa only [basedForestCoordinate, extendBased_apply, Pi.mul_apply, Pi.inv_apply] using
    forestGauge_gaugeTransform_based hT (extendBased g) (extendBased_root g) U x.1

theorem continuous_basedForestCoordinate {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (T : Finset (Link4D L)) (rank : Site4D L → ℕ) :
    Continuous (basedForestCoordinate (N := N) T rank) := by
  refine continuous_pi fun x => ?_
  exact (continuous_forestGauge_at T rank x.1).comp (continuous_pi fun e => continuous_apply e.1)

variable {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

def smallFieldSet (N : ℕ) (L : Fin 4 → ℕ) (ε : ℝ) : Set (GaugeConfig N L) :=
  {U | ∀ p : Plaquette4D L, sunLogWithin ε 1 (plaquetteHolonomy U p)}

abbrev SmallField (N : ℕ) (L : Fin 4 → ℕ) (ε : ℝ) := ↥(smallFieldSet N L ε)

abbrev BasedGauge (N : ℕ) (T : Finset (Link4D L)) := BasedSite T → SUN N

omit [∀ i : Fin 4, NeZero (L i)] in
theorem smallFieldSet_gaugeTransform_iff {ε : ℝ} (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    gaugeTransform g U ∈ smallFieldSet N L ε ↔ U ∈ smallFieldSet N L ε := by
  constructor
  · intro h p
    have hp := h p
    rw [plaquetteHolonomy_gaugeTransform] at hp
    simpa [← mul_assoc] using sunLogWithin_mul_mul (g p.1.1)⁻¹ (g p.1.1) hp
  · intro h p
    exact sunLogWithin_plaquette_gaugeTransform g U p (h p)

noncomputable def basedAction {T : Finset (Link4D L)} {ε : ℝ}
    (g : BasedGauge N T) (U : SmallField N L ε) : SmallField N L ε :=
  ⟨gaugeTransform (extendBased g) U.1, (smallFieldSet_gaugeTransform_iff (extendBased g) U.1).2 U.2⟩

noncomputable instance instBasedMulActionSmallField (T : Finset (Link4D L)) (ε : ℝ) :
    MulAction (BasedGauge N T) (SmallField N L ε) where
  smul := basedAction
  one_smul := by
    intro U
    apply Subtype.ext
    change gaugeTransform (extendBased (1 : BasedGauge N T)) U.1 = U.1
    have h : extendBased (1 : BasedGauge N T) = 1 := by
      funext x
      by_cases hx : (incomingForestLinks T x).Nonempty <;> simp [extendBased, hx]
    rw [h]
    funext e
    simp [gaugeTransform]
  mul_smul := by
    intro g h U
    apply Subtype.ext
    change gaugeTransform (extendBased (g*h)) U.1 =
      gaugeTransform (extendBased g) (gaugeTransform (extendBased h) U.1)
    rw [extendBased_mul, gaugeTransform_mul]

theorem continuous_basedAction (T : Finset (Link4D L)) (ε : ℝ) :
    Continuous (fun p : BasedGauge N T × SmallField N L ε => basedAction p.1 p.2) := by
  have he : Continuous (fun p : BasedGauge N T × SmallField N L ε => extendBased p.1) :=
    (continuous_extendBased (N := N) T).comp continuous_fst
  have hu : Continuous (fun p : BasedGauge N T × SmallField N L ε => p.2.1) :=
    (continuous_subtype_val : Continuous (fun U : SmallField N L ε => U.1)).comp continuous_snd
  let A : ((Site4D L → SUN N) × GaugeConfig N L) → GaugeConfig N L :=
    fun p => gaugeTransform p.1 p.2
  let f : BasedGauge N T × SmallField N L ε → (Site4D L → SUN N) × GaugeConfig N L :=
    fun p => (extendBased p.1, p.2.1)
  have hA : Continuous A := continuous_gaugeTransform_joint (N := N) (L := L)
  have hf : Continuous f := he.prodMk hu
  have hcomp : Continuous (A ∘ f) := hA.comp hf
  change Continuous (fun p : BasedGauge N T × SmallField N L ε =>
    (⟨(A ∘ f) p, (smallFieldSet_gaugeTransform_iff (extendBased p.1) p.2.1).2 p.2.2⟩ :
      SmallField N L ε))
  exact hcomp.subtype_mk _

noncomputable def smallFieldMeasure (N : ℕ) (L : Fin 4 → ℕ) [∀ i, NeZero (L i)]
    (ε β : ℝ) : Measure (SmallField N L ε) :=
  (wilsonMeasure N L β).comap Subtype.val

theorem isFiniteMeasure_smallFieldMeasure {ε β : ℝ} (hε : ε < 1) :
    IsFiniteMeasure (smallFieldMeasure N L ε β) := by
  have hs : MeasurableSet (smallFieldSet N L ε) := (isClosed_wilson_smallCurvature hε).measurableSet
  let μ := wilsonMeasure N L β
  let μS := smallFieldMeasure N L ε β
  let ι (u : SmallField N L ε) : GaugeConfig N L := u.1
  have hmap : μS.map ι = μ.restrict (smallFieldSet N L ε) := map_comap_subtype_coe hs μ
  refine ⟨?_⟩
  change μS Set.univ < ∞
  calc
    μS Set.univ = μS (ι ⁻¹' Set.univ) := by simp
    _ = μS.map ι Set.univ := (Measure.map_apply measurable_subtype_coe MeasurableSet.univ).symm
    _ = (μ.restrict (smallFieldSet N L ε)) Set.univ := congrArg (fun ν : Measure (GaugeConfig N L) => ν Set.univ) hmap
    _ < ∞ := measure_lt_top _ _

theorem measurePreserving_basedSmallFieldAction
    {T : Finset (Link4D L)} {ε β : ℝ} (hε : ε < 1) (g : BasedGauge N T) :
    MeasurePreserving (fun U : SmallField N L ε => g • U)
      (smallFieldMeasure N L ε β) (smallFieldMeasure N L ε β) := by
  let S := smallFieldSet N L ε
  let μ := wilsonMeasure N L β
  let μS := smallFieldMeasure N L ε β
  let A := gaugeTransform (extendBased g)
  let σ (U : SmallField N L ε) := g • U
  let ι (U : SmallField N L ε) : GaugeConfig N L := U.1
  have hs : MeasurableSet S := (isClosed_wilson_smallCurvature hε).measurableSet
  have hι : MeasurableEmbedding ι := MeasurableEmbedding.subtype_coe hs
  have hσ : Measurable σ :=
    ((continuous_basedAction T ε).comp
      ((continuous_const : Continuous (fun _ : SmallField N L ε => g)).prodMk continuous_id)).measurable
  have hA : MeasurePreserving A μ μ := measurePreserving_gaugeTransform_wilsonMeasure β (extendBased g)
  have hAS : A ⁻¹' S = S := Set.ext fun U => smallFieldSet_gaugeTransform_iff (extendBased g) U
  have hASpres : MeasurePreserving A (μ.restrict S) (μ.restrict S) := by
    simpa only [hAS] using hA.restrict_preimage hs
  have hιmap : μS.map ι = μ.restrict S := map_comap_subtype_coe hs μ
  have hcomm : ι ∘ σ = A ∘ ι := rfl
  refine ⟨hσ, MeasurableEmbedding.map_injective hι ?_⟩
  rw [Measure.map_map hι.measurable hσ, hcomm,← Measure.map_map hASpres.measurable hι.measurable,
    hιmap, hASpres.map_eq]

/-- Ordinary product Haar on the independent, non-root site gauges. -/
noncomputable def basedGaugeHaar (N : ℕ) (T : Finset (Link4D L)) :
    Measure (BasedGauge N T) :=
  Measure.pi (fun _ : BasedSite T => sunHaar N)

instance instProbabilityBasedGaugeHaar (N : ℕ) (T : Finset (Link4D L)) :
    IsProbabilityMeasure (basedGaugeHaar N T) := by
  unfold basedGaugeHaar
  infer_instance

instance instMulLeftInvariantBasedGaugeHaar (N : ℕ) (T : Finset (Link4D L)) :
    Measure.IsMulLeftInvariant (basedGaugeHaar N T) := by
  unfold basedGaugeHaar
  infer_instance

instance instInvInvariantBasedGaugeHaar (N : ℕ) (T : Finset (Link4D L)) :
    Measure.IsInvInvariant (basedGaugeHaar N T) := by
  unfold basedGaugeHaar
  infer_instance

theorem basedForestCoordinate_smallField_action {T : Finset (Link4D L)}
    {rank : Site4D L → ℕ} (hT : IsRankedForest T rank) {ε : ℝ}
    (g : BasedGauge N T) (U : SmallField N L ε) :
    basedForestCoordinate T rank (g • U).1 = basedForestCoordinate T rank U.1 * g⁻¹ :=
  basedForestCoordinate_gaugeTransform hT g U.1

/-- The forest normal form is literally the pre-existing forest gauge transform. -/
theorem forestNormalForm_val {T : Finset (Link4D L)} (rank : Site4D L → ℕ)
    {ε : ℝ} (U : SmallField N L ε) :
    ((basedForestCoordinate T rank (Subtype.val U)) • U).1 =
      gaugeTransform (forestGauge T rank (fun e => U.1 e.1)) U.1 := by
  change gaugeTransform (extendBased (basedForestCoordinate T rank (Subtype.val U))) U.1 = _
  rw [extendBased_basedForestCoordinate]

/-- The identity level set of the forest coordinate is precisely the
usual gauge with every forest link pinned to the identity. -/
theorem basedForestCoordinate_eq_one_iff {T : Finset (Link4D L)} {rank : Site4D L → ℕ}
    (hT : IsRankedForest T rank) (U : GaugeConfig N L) :
    basedForestCoordinate T rank U = 1 ↔ ∀ e : ForestLinkSub T, U e.1 = 1 := by
  constructor
  · intro h e
    have hfull : forestGauge T rank (fun b => U b.1) = 1 := by
      rw [← extendBased_basedForestCoordinate T rank U, h]
      funext x
      by_cases hx : (incomingForestLinks T x).Nonempty <;> simp [extendBased, hx]
    have hstep := forestGauge_target_eq hT (fun b => U b.1) e
    rw [hfull] at hstep
    simpa only [Pi.one_apply, one_mul] using hstep.symm
  · intro h
    have haux (n : ℕ) (x : Site4D L) : forestGaugeAux T (fun e => U e.1) n x = 1 := by
      induction n generalizing x with
      | zero => rfl
      | succ n ih =>
        by_cases hx : (incomingForestLinks T x).Nonempty
        · simp only [forestGaugeAux, hx, ↓reduceDIte]
          rw [ih, h, mul_one]
        · simp only [forestGaugeAux, hx, ↓reduceDIte]
    funext x
    exact haux (forestMaxDepth rank) x.1

end TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge
