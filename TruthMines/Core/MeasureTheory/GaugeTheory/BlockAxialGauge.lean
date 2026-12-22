/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge.BasedSmallField
public import TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge.OrbitCoordinates
import Mathlib.Tactic.Group

/-!
# Averaged axial gauge on the native small-curvature Wilson torus

The intrinsic SU(N) mean is applied to true rectangular contour decorations of
existing rooted-forest paths. The actual gauge-fixed Wilson law in these coordinates
is related exactly to the ranked-forest gauge, with independent product Haar for
the based orientation. This is a finite result, not an effective-action expansion.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge

open _root_.MeasureTheory Function LogMean
open scoped ENNReal

variable {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

/-- A finite family of genuine rectangular loop corrections for every
non-root site of an existing ranked forest. -/
structure RectangleDecoration {ι : Type*} (T : Finset (Link4D L)) (ρ ε : ℝ) where
  μ : BasedSite T → ι → Fin 4
  ν : BasedSite T → ι → Fin 4
  a : BasedSite T → ι → ℕ
  b : BasedSite T → ι → ℕ
  distinct : ∀ x i, μ x i ≠ ν x i
  area : ∀ x i, (((a x i)*(b x i) : ℕ) : ℝ)*ε ≤ ρ/2

def rectangleCloud {ι : Type*} {T : Finset (Link4D L)} {ρ ε : ℝ}
    (E : RectangleDecoration (ι := ι) T ρ ε) (U : SmallField N L ε)
    (x : BasedSite T) (i : ι) : SUN N :=
  rectangleHolonomy U.1 x.1 (E.μ x i) (E.ν x i) (E.a x i) (E.b x i)

theorem rectangleCloud_small {ι : Type*} {T : Finset (Link4D L)} {ρ ε : ℝ}
    (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128) (hε : 0 ≤ ε) (hεs : ε ≤ 1/16)
    (E : RectangleDecoration (ι := ι) T ρ ε) (U : SmallField N L ε) (x : BasedSite T) (i : ι) :
    sunLogWithin ρ 1 (rectangleCloud E U x i) :=
  sunLogWithin_rectangle_of_fine_curvature hρ hsmall hε hεs U.1 x.1
    (E.distinct x i) (E.a x i) (E.b x i) U.2 (E.area x i)

noncomputable def curvatureDecorationMean [NeZero N] {ι : Type*} [Fintype ι]
    {T : Finset (Link4D L)} {ρ ε : ℝ}
    (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128) (hε : 0 ≤ ε) (hεs : ε ≤ 1/16)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (E : RectangleDecoration (ι := ι) T ρ ε) (U : SmallField N L ε) (x : BasedSite T) : SUN N :=
  sunLogMean hρ hsmall w hw hsum 1 (rectangleCloud E U x)
    (rectangleCloud_small hρ hsmall hε hεs E U x)

theorem continuous_curvatureDecorationMean [NeZero N] {ι : Type*} [Fintype ι]
    {T : Finset (Link4D L)} {ρ ε : ℝ}
    (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128) (hε : 0 ≤ ε) (hεs : ε ≤ 1/16)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (E : RectangleDecoration (ι := ι) T ρ ε) (x : BasedSite T) :
    Continuous (fun U : SmallField N L ε => curvatureDecorationMean hρ hsmall hε hεs w hw hsum E U x) := by
  let C := {u : ι → SUN N // ∀ i, sunLogWithin ρ 1 (u i)}
  have h : Continuous (fun U : SmallField N L ε => rectangleCloud E U x) := by
    apply continuous_pi
    intro i
    exact (continuous_rectangleHolonomy x.1 (E.μ x i) (E.ν x i) (E.a x i) (E.b x i)).comp
      continuous_subtype_val
  have h' : Continuous (fun U : SmallField N L ε =>
      (⟨rectangleCloud E U x, rectangleCloud_small hρ hsmall hε hεs E U x⟩ : C)) :=
    h.subtype_mk _
  let mf (u : C) : SUN N := sunLogMean hρ hsmall w hw hsum (1 : SUN N) u.1 u.2
  have hmf : Continuous mf := continuous_sunLogMean hρ hsmall w hw hsum (1 : SUN N)
  change Continuous (mf ∘ fun U : SmallField N L ε =>
    (⟨rectangleCloud E U x, rectangleCloud_small hρ hsmall hε hεs E U x⟩ : C))
  exact hmf.comp h'

private theorem sunLogMean_conjugate_at_identity {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (g : SUN N)
    (u v : ι → SUN N) (hu : ∀ i, sunLogWithin ρ 1 (u i))
    (hv : ∀ i, sunLogWithin ρ 1 (v i)) (hV : v = fun i => g * u i * g⁻¹) :
    sunLogMean hρ hsmall w hw hsum 1 v hv =
      g*sunLogMean hρ hsmall w hw hsum 1 u hu*g⁻¹ := by
  subst v
  symm
  simpa only [mul_one, mul_inv_cancel] using sunLogMean_mul_mul hρ hsmall w hw hsum 1 u hu g g⁻¹

theorem curvatureDecorationMean_basedAction [NeZero N] {ι : Type*} [Fintype ι]
    {T : Finset (Link4D L)} {ρ ε : ℝ}
    (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128) (hε : 0 ≤ ε) (hεs : ε ≤ 1/16)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (E : RectangleDecoration (ι := ι) T ρ ε) (g : BasedGauge N T) (U : SmallField N L ε) (x : BasedSite T) :
    curvatureDecorationMean hρ hsmall hε hεs w hw hsum E (g • U) x =
      g x * curvatureDecorationMean hρ hsmall hε hεs w hw hsum E U x * (g x)⁻¹ := by
  apply sunLogMean_conjugate_at_identity
  funext i
  change rectangleHolonomy (gaugeTransform (extendBased g) U.1) x.1 (E.μ x i) (E.ν x i)
      (E.a x i) (E.b x i) = _
  rw [rectangleHolonomy_gaugeTransform, extendBased_apply]
  rfl

/-- The actual averaged gauge orientation attached to a ranked forest
and its curvature decorations. No new link-configuration model is used. -/
noncomputable def basedAveragedCoordinate [NeZero N] {ι : Type*} [Fintype ι]
    {T : Finset (Link4D L)} (rank : Site4D L → ℕ) {ρ ε : ℝ}
    (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128) (hε : 0 ≤ ε) (hεs : ε ≤ 1/16)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (E : RectangleDecoration (ι := ι) T ρ ε) (U : SmallField N L ε) : BasedGauge N T :=
  fun x => basedForestCoordinate T rank U.1 x * curvatureDecorationMean hρ hsmall hε hεs w hw hsum E U x

theorem basedAveragedCoordinate_basedAction [NeZero N] {ι : Type*} [Fintype ι]
    {T : Finset (Link4D L)} {rank : Site4D L → ℕ} (hT : IsRankedForest T rank) {ρ ε : ℝ}
    (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128) (hε : 0 ≤ ε) (hεs : ε ≤ 1/16)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (E : RectangleDecoration (ι := ι) T ρ ε) (g : BasedGauge N T) (U : SmallField N L ε) :
    basedAveragedCoordinate rank hρ hsmall hε hεs w hw hsum E (g • U) =
      basedAveragedCoordinate rank hρ hsmall hε hεs w hw hsum E U * g⁻¹ := by
  funext x
  have hF : basedForestCoordinate T rank (g • U).1 x =
      basedForestCoordinate T rank U.1 x * (g x)⁻¹ :=
    congrFun (basedForestCoordinate_gaugeTransform hT g U.1) x
  simp only [basedAveragedCoordinate, Pi.mul_apply, Pi.inv_apply, hF,
    curvatureDecorationMean_basedAction]
  group

theorem continuous_basedAveragedCoordinate [NeZero N] {ι : Type*} [Fintype ι]
    {T : Finset (Link4D L)} (rank : Site4D L → ℕ) {ρ ε : ℝ}
    (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128) (hε : 0 ≤ ε) (hεs : ε ≤ 1/16)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (E : RectangleDecoration (ι := ι) T ρ ε) :
    Continuous (basedAveragedCoordinate (N := N) rank hρ hsmall hε hεs w hw hsum E) := by
  refine continuous_pi fun x => ?_
  have h := (continuous_apply x).comp ((continuous_basedForestCoordinate (N := N) T rank).comp
    (continuous_subtype_val : Continuous (fun U : SmallField N L ε => U.1)))
  exact h.mul (continuous_curvatureDecorationMean hρ hsmall hε hεs w hw hsum E x)

/-- Exact based-gauge Haar factorization for the actual finite periodic
Wilson law restricted to the declared small-curvature domain.
The slice law itself is not asserted to be Haar or Wilson. -/
theorem averagedGaugeHaarFactorization [NeZero N] {ι : Type*} [Fintype ι]
    {T : Finset (Link4D L)} {rank : Site4D L → ℕ} (hT : IsRankedForest T rank) {ρ ε : ℝ}
    (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128) (hε : 0 ≤ ε) (hεs : ε ≤ 1/16)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (E : RectangleDecoration (ι := ι) T ρ ε) (β : ℝ) :
    let Q := basedAveragedCoordinate (N := N) rank hρ hsmall hε hεs w hw hsum E
    let μ := smallFieldMeasure N L ε β
    μ.map (fun U => (Q U, Q U • U)) =
      (basedGaugeHaar N T).prod (μ.map (fun U => Q U • U)) := by
  have hε1 : ε < 1 := hεs.trans_lt (by norm_num)
  let _ : IsFiniteMeasure (smallFieldMeasure N L ε β) := isFiniteMeasure_smallFieldMeasure (N := N) (L := L) (β := β) hε1
  have hact : Measurable (fun p : BasedGauge N T × SmallField N L ε => p.1 • p.2) :=
    (continuous_basedAction (N := N) T ε).measurable
  exact map_gaugeCoordinate_and_section hact (basedGaugeHaar N T) (smallFieldMeasure N L ε β)
    (basedAveragedCoordinate rank hρ hsmall hε hεs w hw hsum E)
    (continuous_basedAveragedCoordinate rank hρ hsmall hε hεs w hw hsum E).measurable
    (basedAveragedCoordinate_basedAction hT hρ hsmall hε hεs w hw hsum E)
    (measurePreserving_basedSmallFieldAction hε1)

private theorem basedForest_onSmallField_equivariant
    {T : Finset (Link4D L)} {rank : Site4D L → ℕ} (hT : IsRankedForest T rank) {ε : ℝ}
    (g : BasedGauge N T) (U : SmallField N L ε) :
    basedForestCoordinate T rank (g • U).1 = basedForestCoordinate T rank U.1 * g⁻¹ :=
  basedForestCoordinate_gaugeTransform hT g U.1

/-- Exact equivalence of the two gauge-fixed laws, in either direction.
The two normalizations represent the same based gauge orbits; the
ordinary Wilson restricted law needs no density comparison assumption. -/
theorem map_averaged_and_ranked_forest_slices [NeZero N] {ι : Type*} [Fintype ι]
    {T : Finset (Link4D L)} {rank : Site4D L → ℕ} (hT : IsRankedForest T rank) {ρ ε : ℝ}
    (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128) (hε : 0 ≤ ε) (hεs : ε ≤ 1/16)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (E : RectangleDecoration (ι := ι) T ρ ε) (β : ℝ) :
    let μ := smallFieldMeasure N L ε β
    let A (U : SmallField N L ε) := basedAveragedCoordinate (N := N) rank hρ hsmall hε hεs w hw hsum E U • U
    let Tfix (U : SmallField N L ε) := basedForestCoordinate T rank U.1 • U
    (μ.map Tfix).map A = μ.map A ∧ (μ.map A).map Tfix = μ.map Tfix := by
  let qA := basedAveragedCoordinate (N := N) rank hρ hsmall hε hεs w hw hsum E
  let qT (U : SmallField N L ε) := basedForestCoordinate T rank U.1
  let A (U : SmallField N L ε) := qA U • U
  let Tfix (U : SmallField N L ε) := qT U • U
  have ha := continuous_basedAveragedCoordinate (N := N) rank hρ hsmall hε hεs w hw hsum E
  have ht : Continuous qT := (continuous_basedForestCoordinate (N := N) T rank).comp continuous_subtype_val
  have hA : Measurable A := ((continuous_basedAction (N := N) T ε).comp (ha.prodMk continuous_id)).measurable
  have hTfix : Measurable Tfix := ((continuous_basedAction (N := N) T ε).comp (ht.prodMk continuous_id)).measurable
  have hAT : A ∘ Tfix = A := funext fun U =>
    gaugeSection_compare qT qA (basedAveragedCoordinate_basedAction hT hρ hsmall hε hεs w hw hsum E) U
  have hTA : Tfix ∘ A = Tfix := funext fun U =>
    gaugeSection_compare qA qT (basedForest_onSmallField_equivariant hT) U
  change ((smallFieldMeasure N L ε β).map Tfix).map A = _ ∧
    ((smallFieldMeasure N L ε β).map A).map Tfix = _
  constructor
  · rw [Measure.map_map hA hTfix, hAT]
  · rw [Measure.map_map hTfix hA, hTA]

end TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge
