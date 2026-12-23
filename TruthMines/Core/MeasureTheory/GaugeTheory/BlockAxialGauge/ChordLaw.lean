/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge.BasedSmallField

/-!
# Exact Boltzmann density on the forest chord space

The identity slice has explicit normalized Wilson density relative to chord
Haar, restricted to the corresponding curvature event. This is the concrete
reference law for the nonlinear averaged axial slice; it is not an assertion
that the averaged slice itself has a product-Haar reference measure.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge

open _root_.MeasureTheory Set Function LogMean
open scoped ENNReal

variable {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

/-- Chord values of the ordinary, already implemented ranked-forest gauge fixing. -/
noncomputable def forestChordCoordinate (T : Finset (Link4D L)) (rank : Site4D L → ℕ)
    (U : GaugeConfig N L) : ChordLinkSub T → SUN N :=
  fun e => gaugeTransform (forestGauge T rank (fun b => U b.1)) U e.1

theorem forestChordEmbed_forestChordCoordinate {T : Finset (Link4D L)} {rank : Site4D L → ℕ}
    (hT : IsRankedForest T rank) (U : GaugeConfig N L) :
    forestChordEmbed T (forestChordCoordinate T rank U) =
      gaugeTransform (forestGauge T rank (fun b => U b.1)) U := by
  let a : ForestLinkSub T → SUN N := fun b => U b.1
  let c : ChordLinkSub T → SUN N := fun e => U e.1
  have hu : assembleForestChordCfg T a c = U := by
    funext e
    by_cases he : e ∈ T
    · exact assembleForestChordCfg_mem T a c he
    · exact assembleForestChordCfg_notMem T a c he
  have hh := gaugeTransform_forestGauge_eq hT a c
  rw [hu] at hh
  exact hh.symm

theorem forestChordCoordinate_forestChordEmbed (T : Finset (Link4D L)) (rank : Site4D L → ℕ)
    (v : ChordLinkSub T → SUN N) : forestChordCoordinate T rank (forestChordEmbed T v) = v := by
  have hu (b : ForestLinkSub T) : forestChordEmbed T v b.1 = 1 :=
    forestChordEmbed_mem T v b.2
  have hf (k : ℕ) (x : Site4D L) :
      forestGaugeAux T (fun b => forestChordEmbed T v b.1) k x = 1 := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      by_cases hx : (incomingForestLinks T x).Nonempty
      · simp only [forestGaugeAux, hx, ↓reduceDIte]
        rw [ih, hu, mul_one]
      · simp only [forestGaugeAux, hx, ↓reduceDIte]
  funext e
  simp only [forestChordCoordinate, gaugeTransform, forestGauge, hf, one_mul, inv_one, mul_one]
  exact forestChordEmbed_notMem T v e.2

theorem continuous_forestChordCoordinate (T : Finset (Link4D L)) (rank : Site4D L → ℕ) :
    Continuous (forestChordCoordinate (N := N) T rank) := by
  apply continuous_pi
  intro e
  have ha (x : Site4D L) : Continuous (fun U : GaugeConfig N L =>
      forestGauge T rank (fun b => U b.1) x) :=
    (continuous_forestGauge_at T rank x).comp (continuous_pi fun b => continuous_apply b.1)
  exact ((ha e.1.1).mul (continuous_apply e.1)).mul (ha (shiftSite e.1.1 e.1.2)).inv

theorem measurePreserving_forestChordCoordinate {T : Finset (Link4D L)} {rank : Site4D L → ℕ}
    (hT : IsRankedForest T rank) :
    MeasurePreserving (forestChordCoordinate (N := N) T rank) (configHaar N L) (chordHaar N T) := by
  let c := forestChordCoordinate (N := N) T rank
  have hc : Measurable c := (continuous_forestChordCoordinate T rank).measurable
  refine ⟨hc, Measure.ext fun A hA => ?_⟩
  let F : GaugeConfig N L → ℝ := (c ⁻¹' A).indicator 1
  have hF : Integrable F (configHaar N L) := (integrable_const _).indicator (hc hA)
  have H := integral_configHaar_eq_chordHaar_of_forestInvariant (G := F) hT hF (by
    intro uT uC
    let U := assembleForestChordCfg T uT uC
    have hU : (fun b : ForestLinkSub T => U b.1) = uT := funext fun b =>
      assembleForestChordCfg_mem T uT uC b.2
    have hh := forestChordEmbed_forestChordCoordinate hT U
    rw [hU] at hh
    change F (gaugeTransform (forestGauge T rank uT) U) = F U
    rw [← hh]
    have hcf : c (forestChordEmbed T (forestChordCoordinate T rank U)) = c U :=
      forestChordCoordinate_forestChordEmbed T rank (c U)
    have hpre : forestChordEmbed T (forestChordCoordinate T rank U) ∈ c ⁻¹' A ↔ U ∈ c ⁻¹' A := by
      change c (forestChordEmbed T (forestChordCoordinate T rank U)) ∈ A ↔ c U ∈ A
      rw [hcf]
    by_cases hu : U ∈ c ⁻¹' A
    · simp only [F, indicator_of_mem hu, indicator_of_mem (hpre.mpr hu), Pi.one_apply]
    · simp only [F, indicator_of_notMem hu, indicator_of_notMem (fun h => hu (hpre.mp h))])
  have hcomp : (fun v : ChordLinkSub T → SUN N => F (forestChordEmbed T v)) =
      A.indicator (1 : (ChordLinkSub T → SUN N) → ℝ) := by
    funext v
    have hpre : forestChordEmbed T v ∈ c ⁻¹' A ↔ v ∈ A := by
      change forestChordCoordinate T rank (forestChordEmbed T v) ∈ A ↔ v ∈ A
      rw [forestChordCoordinate_forestChordEmbed]
    by_cases hv : v ∈ A
    · simp only [F, indicator_of_mem hv, indicator_of_mem (hpre.mpr hv), Pi.one_apply]
    · simp only [F, indicator_of_notMem hv, indicator_of_notMem (fun h => hv (hpre.mp h))]
  change (∫ U, F U ∂configHaar N L) = (∫ v, F (forestChordEmbed T v) ∂chordHaar N T) at H
  rw [hcomp, integral_indicator_one hA] at H
  have hleft : (∫ U, F U ∂configHaar N L) = (configHaar N L).real (c ⁻¹' A) :=
    integral_indicator_one (hc hA)
  rw [hleft] at H
  rw [Measure.map_apply hc hA]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp H

/-- The full Boltzmann density expressed in the original chord variables;
the normalization is the native Wilson partition function, unchanged. -/
noncomputable def forestChordWilsonLaw (N : ℕ) (T : Finset (Link4D L)) (β : ℝ) :
    Measure (ChordLinkSub T → SUN N) :=
  (chordHaar N T).withDensity (wilsonDensityENN N L β ∘ forestChordEmbed T)

theorem measurePreserving_forestChordCoordinate_wilson {T : Finset (Link4D L)}
    {rank : Site4D L → ℕ} (hT : IsRankedForest T rank) (β : ℝ) :
    MeasurePreserving (forestChordCoordinate (N := N) T rank)
      (wilsonMeasure N L β) (forestChordWilsonLaw N T β) := by
  let D := wilsonDensityENN N L β
  let d : (ChordLinkSub T → SUN N) → ℝ≥0∞ := D ∘ forestChordEmbed T
  let f := forestChordCoordinate (N := N) T rank
  have hf : MeasurePreserving f (configHaar N L) (chordHaar N T) :=
    measurePreserving_forestChordCoordinate hT
  have hdM : Measurable D :=
    ENNReal.measurable_ofReal.comp ((continuous_boltzmannWeight β).div_const _).measurable
  have hd : Measurable d := hdM.comp (continuous_forestChordEmbed T).measurable
  have hD (U : GaugeConfig N L) : d (f U) = D U := by
    change D (forestChordEmbed T (forestChordCoordinate T rank U)) = D U
    rw [forestChordEmbed_forestChordCoordinate hT]
    simp only [D, wilsonDensityENN, boltzmannWeight, wilsonAction_gaugeTransform]
  have hcomp : d ∘ f = D := funext hD
  change MeasurePreserving f ((configHaar N L).withDensity D) ((chordHaar N T).withDensity d)
  rw [← hcomp]
  exact measurePreserving_withDensity_pullback hf hd

/-- Exact law on the pinned forest slice as a pushforward of the explicit
small-curvature restriction of the normalized chord Boltzmann law. -/
theorem forestSlice_law_eq_map_chordWilsonLaw {T : Finset (Link4D L)}
    {rank : Site4D L → ℕ} (hT : IsRankedForest T rank) {ε : ℝ} (hε : ε < 1) (β : ℝ) :
    ((wilsonMeasure N L β).restrict (smallFieldSet N L ε)).map
        (fun U => gaugeTransform (forestGauge T rank (fun e => U e.1)) U) =
      ((forestChordWilsonLaw N T β).restrict (forestChordEmbed T ⁻¹' smallFieldSet N L ε)).map
        (forestChordEmbed T) := by
  let c := forestChordCoordinate (N := N) T rank
  let μ := wilsonMeasure N L β
  let ν := forestChordWilsonLaw N T β
  let S := smallFieldSet N L ε
  let C := forestChordEmbed T ⁻¹' S
  have hCS : c ⁻¹' C = S := by
    ext U
    change forestChordEmbed T (forestChordCoordinate T rank U) ∈ S ↔ U ∈ S
    rw [forestChordEmbed_forestChordCoordinate hT]
    exact smallFieldSet_gaugeTransform_iff _ U
  have hC : MeasurableSet C :=
    (continuous_forestChordEmbed T).measurable (isClosed_wilson_smallCurvature hε).measurableSet
  have hp' := (measurePreserving_forestChordCoordinate_wilson (N := N) hT β).restrict_preimage hC
  change MeasurePreserving c (μ.restrict (c ⁻¹' C)) (ν.restrict C) at hp'
  have hp : MeasurePreserving c (μ.restrict S) (ν.restrict C) := by rwa [hCS] at hp'
  rw [← hp.map_eq, Measure.map_map (continuous_forestChordEmbed T).measurable hp.measurable]
  congr 1
  exact funext fun U => (forestChordEmbed_forestChordCoordinate hT U).symm

/-- The chord variables whose native pinned-forest embedding has the
declared small curvature. No green-field or coarse Wilson model is added. -/
abbrev SmallChord (N : ℕ) (T : Finset (Link4D L)) (ε : ℝ) :=
  {u : ChordLinkSub T → SUN N // forestChordEmbed T u ∈ smallFieldSet N L ε}

noncomputable def smallChordWilsonLaw (N : ℕ) (T : Finset (Link4D L)) (ε β : ℝ) :
    Measure (SmallChord N T ε) :=
  (forestChordWilsonLaw N T β).comap Subtype.val

def embedSmallChord {T : Finset (Link4D L)} {ε : ℝ} (v : SmallChord N T ε) : SmallField N L ε :=
  ⟨forestChordEmbed T v.1, v.2⟩

omit [∀ i : Fin 4, NeZero (L i)] in
theorem continuous_embedSmallChord {T : Finset (Link4D L)} {ε : ℝ} :
    Continuous (embedSmallChord (N := N) (T := T) (ε := ε)) :=
  ((continuous_forestChordEmbed T).comp continuous_subtype_val).subtype_mk _

noncomputable def smallChordCoordinate {T : Finset (Link4D L)} {rank : Site4D L → ℕ}
    (hT : IsRankedForest T rank) {ε : ℝ} (U : SmallField N L ε) : SmallChord N T ε :=
  ⟨forestChordCoordinate T rank U.1, by
    rw [forestChordEmbed_forestChordCoordinate hT]
    exact (smallFieldSet_gaugeTransform_iff _ U.1).mpr U.2⟩

/-- The genuine restricted Wilson law yields the explicit chord Boltzmann
measure even as a measure on the small-curvature subtype. -/
theorem measurePreserving_smallChordCoordinate {T : Finset (Link4D L)}
    {rank : Site4D L → ℕ} (hT : IsRankedForest T rank) {ε : ℝ} (hε : ε < 1) (β : ℝ) :
    MeasurePreserving (smallChordCoordinate (N := N) hT (ε := ε))
      (smallFieldMeasure N L ε β) (smallChordWilsonLaw N T ε β) := by
  let c := forestChordCoordinate (N := N) T rank
  let p := smallChordCoordinate (N := N) hT (ε := ε)
  let μ := wilsonMeasure N L β
  let ν := forestChordWilsonLaw N T β
  let μS := smallFieldMeasure N L ε β
  let νC := smallChordWilsonLaw N T ε β
  let S := smallFieldSet N L ε
  let C := forestChordEmbed T ⁻¹' S
  let ι (U : SmallField N L ε) : GaugeConfig N L := U.1
  let π (v : SmallChord N T ε) : ChordLinkSub T → SUN N := v.1
  have hS : MeasurableSet S := (isClosed_wilson_smallCurvature hε).measurableSet
  have hC : MeasurableSet C := (continuous_forestChordEmbed T).measurable hS
  have hπ : MeasurableEmbedding π := MeasurableEmbedding.subtype_coe hC
  have hμ : μS.map ι = μ.restrict S := map_comap_subtype_coe hS μ
  have hν : νC.map π = ν.restrict C := map_comap_subtype_coe hC ν
  have hCS : c ⁻¹' C = S := by
    ext U
    change forestChordEmbed T (forestChordCoordinate T rank U) ∈ S ↔ U ∈ S
    rw [forestChordEmbed_forestChordCoordinate hT]
    exact smallFieldSet_gaugeTransform_iff _ U
  have hc' := (measurePreserving_forestChordCoordinate_wilson (N := N) hT β).restrict_preimage hC
  change MeasurePreserving c (μ.restrict (c ⁻¹' C)) (ν.restrict C) at hc'
  have hc : MeasurePreserving c (μ.restrict S) (ν.restrict C) := by rwa [hCS] at hc'
  have hp : Continuous p :=
    ((continuous_forestChordCoordinate (N := N) T rank).comp continuous_subtype_val).subtype_mk _
  have hcomm : π ∘ p = c ∘ ι := rfl
  refine ⟨hp.measurable, hπ.map_injective ?_⟩
  change (μS.map p).map π = νC.map π
  rw [Measure.map_map hπ.measurable hp.measurable, hcomm,
    ← Measure.map_map hc.measurable measurable_subtype_coe, hμ, hν, hc.map_eq]

end TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge
