/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge.PermutationGauge
public import TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge.ChordLaw

/-!
# Exact finite Wilson law in the coordinate-permutation axial gauge

The true identity slice of the averaged contour has an exact law:
push forward the explicit small-curvature chord Boltzmann law via the
existing forest embedding and the nonlinear averaged gauge.
The independent gauge coordinate is product Haar. The inverse recovers the
restricted source law, and the integral formula applies without gauge
invariance of the observable.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge

open _root_.MeasureTheory Function

variable {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)] [NeZero N] {T : Finset (Link4D L)}
variable {ρ ε : ℝ} (D : BlockContourData T ρ ε)
variable (hρ : 0 ≤ ρ) (hρs : ρ ≤ 1/128) (hε : 0 ≤ ε) (hεs : ε ≤ 1/16)
variable (W : BlockContourWeights D)

local notation "Q" => blockAveragedCoordinate (N := N) D hρ hρs hε hεs W
local notation "Qeq" => blockAveragedCoordinate_basedAction (N := N) D hρ hρs hε hεs W
local notation "Qcont" => continuous_blockAveragedCoordinate (N := N) D hρ hρs hε hεs W
local notation "Act" => continuous_basedAction (N := N) T ε

/-- The entire genuine averaged axial coordinate chart, not an almost-everywhere
change of coordinates. The inverse is `(g,v) ↦ g⁻¹ • v`. -/
noncomputable def permutationAxialGaugeHomeomorph :
    SmallField N L ε ≃ₜ BasedGauge N T × GaugeSlice Q :=
  gaugeOrbitHomeomorph Q Qcont Act Qeq

theorem existsUnique_basedGauge_in_permutationAxialSlice (U : SmallField N L ε) :
    ∃! g : BasedGauge N T, Q (g • U) = 1 := by
  refine ⟨Q U, ?_, ?_⟩
  · change Q (Q U • U) = 1
    rw [Qeq, mul_inv_cancel]
  · intro g hg
    change Q (g • U) = 1 at hg
    have hh := Qeq g U
    rw [hg] at hh
    calc
      g = 1 * g := (one_mul g).symm
      _ = (Q U * g⁻¹) * g := congrArg (· * g) hh
      _ = Q U := by rw [mul_assoc, inv_mul_cancel, mul_one]

/-- Map the concrete small-curvature chord coordinates to the true averaged
identity slice. The embedding used before normalization is the old forest embedding. -/
noncomputable def averagedSliceFromChord (v : SmallChord N T ε) : GaugeSlice Q :=
  normalForm Q Qeq (embedSmallChord v)

theorem continuous_averagedSliceFromChord :
    Continuous (averagedSliceFromChord (N := N) D hρ hρs hε hεs W) :=
  (continuous_normalForm Q Qcont Act Qeq).comp continuous_embedSmallChord

variable {rank : Site4D L → ℕ} (hT : IsRankedForest T rank)
include hT

local notation "FCoord" => (fun U : SmallField N L ε => basedForestCoordinate T rank (Subtype.val U))
local notation "FEq" => basedForestCoordinate_smallField_action (N := N) (ε := ε) hT

/-- The original pinned-forest identity slice and the coordinate-permutation
averaged identity slice are homeomorphic via taking the other normal form. -/
noncomputable def forestPermutationSliceHomeomorph :
    GaugeSlice FCoord ≃ₜ GaugeSlice Q :=
  gaugeSliceHomeomorph FCoord Q
    ((continuous_basedForestCoordinate (N := N) T rank).comp continuous_subtype_val)
    Qcont Act FEq Qeq

theorem measurePreserving_forestPermutationSliceHomeomorph (β : ℝ) :
    let μ := smallFieldMeasure N L ε β
    MeasurePreserving (forestPermutationSliceHomeomorph (N := N) D hρ hρs hε hεs W hT)
      (μ.map (normalForm FCoord FEq))
      (μ.map (normalForm Q Qeq)) :=
  measurePreserving_gaugeSliceHomeomorph FCoord Q
    ((continuous_basedForestCoordinate (N := N) T rank).comp continuous_subtype_val)
    Qcont Act FEq Qeq
    (smallFieldMeasure N L ε β)

/-- The exact averaged slice law is an explicit chord Boltzmann pushforward,
rather than an unspecified measure on a representative of each orbit. -/
theorem averagedSliceLaw_eq_map_smallChordWilsonLaw (β : ℝ) :
    (smallFieldMeasure N L ε β).map (normalForm Q Qeq) =
      (smallChordWilsonLaw N T ε β).map (averagedSliceFromChord D hρ hρs hε hεs W) := by
  have hε1 : ε < 1 := hεs.trans_lt (by norm_num)
  let p := smallChordCoordinate (N := N) hT (ε := ε)
  let A := averagedSliceFromChord (N := N) D hρ hρs hε hεs W
  have hm := measurePreserving_smallChordCoordinate (N := N) hT hε1 β
  have hA : Measurable A := (continuous_averagedSliceFromChord D hρ hρs hε hεs W).measurable
  have hcomp : A ∘ p = normalForm Q Qeq := by
    funext U
    have he : embedSmallChord (p U) = basedForestCoordinate T rank U.1 • U := by
      apply Subtype.ext
      change forestChordEmbed T (forestChordCoordinate T rank U.1) = _
      rw [forestChordEmbed_forestChordCoordinate hT, forestNormalForm_val]
    change normalForm Q Qeq (embedSmallChord (p U)) = normalForm Q Qeq U
    rw [he, normalForm_smul]
  change _ = (smallChordWilsonLaw N T ε β).map A
  rw [← hm.map_eq, Measure.map_map hA hm.measurable, hcomp]

/-- Full product disintegration of the real finite Wilson law in the
coordinate-permutation averaged axial gauge. -/
theorem measurePreserving_permutationAxialGaugeHomeomorph (β : ℝ) :
    MeasurePreserving (permutationAxialGaugeHomeomorph (N := N) D hρ hρs hε hεs W)
      (smallFieldMeasure N L ε β)
      ((basedGaugeHaar N T).prod
        ((smallChordWilsonLaw N T ε β).map (averagedSliceFromChord D hρ hρs hε hεs W))) := by
  have hε1 : ε < 1 := hεs.trans_lt (by norm_num)
  let _ : IsFiniteMeasure (smallFieldMeasure N L ε β) := isFiniteMeasure_smallFieldMeasure hε1
  rw [← averagedSliceLaw_eq_map_smallChordWilsonLaw D hρ hρs hε hεs W hT β]
  exact measurePreserving_gaugeOrbitHomeomorph Q Qcont Act Qeq
    (basedGaugeHaar N T) (smallFieldMeasure N L ε β) (measurePreserving_basedSmallFieldAction hε1)

/-- Lift the concrete chord variables with an independent product-Haar based
orientation and recover the native small-curvature Wilson law exactly. -/
theorem measurePreserving_smallChordWilsonReconstruction (β : ℝ) :
    MeasurePreserving
      (fun p : BasedGauge N T × SmallChord N T ε =>
        p.1⁻¹ • (averagedSliceFromChord D hρ hρs hε hεs W p.2).val)
      ((basedGaugeHaar N T).prod (smallChordWilsonLaw N T ε β))
      (smallFieldMeasure N L ε β) := by
  let A := averagedSliceFromChord (N := N) D hρ hρs hε hεs W
  let σ := smallChordWilsonLaw N T ε β
  let ν := basedGaugeHaar N T
  let μ := smallFieldMeasure N L ε β
  let e : SmallField N L ε ≃ᵐ BasedGauge N T × GaugeSlice Q :=
    (permutationAxialGaugeHomeomorph (N := N) D hρ hρs hε hεs W).toMeasurableEquiv
  have he : MeasurePreserving e μ (ν.prod (σ.map A)) :=
    measurePreserving_permutationAxialGaugeHomeomorph D hρ hρs hε hεs W hT β
  have hε1 : ε < 1 := hεs.trans_lt (by norm_num)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_smallFieldMeasure hε1
  let _ : IsFiniteMeasure σ := by
    change IsFiniteMeasure (smallChordWilsonLaw N T ε β)
    rw [← (measurePreserving_smallChordCoordinate (N := N) hT hε1 β).map_eq]
    infer_instance
  have hA : MeasurePreserving A σ (σ.map A) :=
    ⟨(continuous_averagedSliceFromChord D hρ hρs hε hεs W).measurable, rfl⟩
  have hprod : MeasurePreserving (Prod.map (id : BasedGauge N T → BasedGauge N T) A)
      (ν.prod σ) (ν.prod (σ.map A)) := (MeasurePreserving.id ν).prod hA
  change MeasurePreserving (e.symm ∘ Prod.map (id : BasedGauge N T → BasedGauge N T) A)
    (ν.prod σ) μ
  exact he.symm.comp hprod

/-- Exact finite Wilson integration with an explicit chord Boltzmann law.
The Haar integral over orientations is retained, including for observables
that are not invariant under the based action. -/
theorem integral_smallFieldMeasure_permutationAxial {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (β : ℝ) (F : SmallField N L ε → E) (hF : Integrable F (smallFieldMeasure N L ε β)) :
    (∫ U, F U ∂smallFieldMeasure N L ε β) = ∫ g : BasedGauge N T,
      ∫ v : SmallChord N T ε,
        F (g⁻¹ • (averagedSliceFromChord D hρ hρs hε hεs W v).val)
        ∂smallChordWilsonLaw N T ε β ∂basedGaugeHaar N T := by
  have hε1 : ε < 1 := hεs.trans_lt (by norm_num)
  let _ : IsFiniteMeasure (smallFieldMeasure N L ε β) := isFiniteMeasure_smallFieldMeasure hε1
  let _ : IsFiniteMeasure (smallChordWilsonLaw N T ε β) := by
    rw [← (measurePreserving_smallChordCoordinate (N := N) hT hε1 β).map_eq]
    infer_instance
  have hm := measurePreserving_smallChordWilsonReconstruction (N := N) D hρ hρs hε hεs W hT β
  have hi := hm.integrable_comp_of_integrable hF
  let prodLaw := (basedGaugeHaar N T).prod (smallChordWilsonLaw N T ε β)
  let R (p : BasedGauge N T × SmallChord N T ε) : SmallField N L ε :=
    p.1⁻¹ • (averagedSliceFromChord D hρ hρs hε hεs W p.2).val
  have hm' : MeasurePreserving R prodLaw (smallFieldMeasure N L ε β) := hm
  have hFmap : AEStronglyMeasurable F (prodLaw.map R) :=
    hm'.map_eq.symm ▸ hF.aestronglyMeasurable
  have hpush : (∫ p, F (R p) ∂prodLaw) = ∫ U, F U ∂smallFieldMeasure N L ε β := by
    rw [← hm'.map_eq]
    exact (integral_map hm'.measurable.aemeasurable hFmap).symm
  exact hpush.symm.trans (integral_prod _ hi)

end TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge
