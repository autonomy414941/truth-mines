import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Order.LiminfLimsup

/-!
# Centered-Cube Upper Density of Unit-Distance-Avoiding Sets in `ℝ³`

This module defines the Euclidean space `Space3 = ℝ³`, centered axis-aligned cubes
`centeredCube L = [-L/2, L/2]³`, unit-distance-avoiding sets `IsUnitDistanceAvoiding A`
(`∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1`), the centered-cube upper density

  `upperCubeDensity A = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]³) / L³`,

and the supreme measurable unit-distance-avoiding density `unitDistanceSupremeDensity`
(`m₁(ℝ³)`). It also proves the Borel-subset-of-equal-measure reduction
(`exists_measurable_subset_avoiding_eq_density`) and inner-regularity reduction from arbitrary
Lebesgue-measurable (`NullMeasurableSet · volume`) unit-distance-avoiding sets in `ℝ³` to compact
subsets of `centeredCube L` inside a periodized box of side `L + 2`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity3D

open MeasureTheory Filter Topology Set

/-- Three-dimensional Euclidean space `ℝ³` equipped with the `L²` norm. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The closed centered cube `[-L / 2, L / 2]³` of side length `L` in `ℝ³`. -/
def centeredCube (L : ℝ) : Set Space3 :=
  {x : Space3 | ∀ i : Fin 3, |x i| ≤ L / 2}

/-- A subset `A ⊆ ℝ³` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
def IsUnitDistanceAvoiding (A : Set Space3) : Prop :=
  ∀ ⦃x : Space3⦄, x ∈ A → ∀ ⦃y : Space3⦄, y ∈ A → dist x y ≠ 1

/-- Normalized volume fraction of `A` inside the centered cube `[-L / 2, L / 2]³`. -/
noncomputable def cubeDensityAt (A : Set Space3) (L : ℝ) : ℝ :=
  (volume (A ∩ centeredCube L)).toReal / L ^ 3

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]³) / L³`. -/
noncomputable def upperCubeDensity (A : Set Space3) : ℝ :=
  Filter.limsup (cubeDensityAt A) Filter.atTop

/-- The set of centered-cube upper densities of all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ³`. -/
def unitDistanceDensitySet : Set ℝ :=
  {d : ℝ | ∃ A : Set Space3,
    NullMeasurableSet A volume ∧ IsUnitDistanceAvoiding A ∧ d = upperCubeDensity A}

/-- The supreme centered-cube upper density `m₁(ℝ³)` over all Lebesgue-measurable
unit-distance-avoiding sets `A ⊆ ℝ³`. -/
noncomputable def unitDistanceSupremeDensity : ℝ :=
  sSup unitDistanceDensitySet

theorem isUnitDistanceAvoiding_empty : IsUnitDistanceAvoiding (∅ : Set Space3) := by
  intro x hx
  exact False.elim hx

theorem IsUnitDistanceAvoiding.mono {A B : Set Space3} (hB : IsUnitDistanceAvoiding B)
    (hAB : A ⊆ B) : IsUnitDistanceAvoiding A :=
  fun _ hx _ hy => hB (hAB hx) (hAB hy)

theorem centeredCube_eq_preimage_Icc (L : ℝ) :
    centeredCube L =
      WithLp.ofLp ⁻¹' Set.Icc (fun _ : Fin 3 => -(L / 2)) (fun _ : Fin 3 => L / 2) := by
  ext x
  simp only [centeredCube, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, abs_le]
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩⟩

theorem isClosed_centeredCube (L : ℝ) : IsClosed (centeredCube L) := by
  have h : centeredCube L = ⋂ i : Fin 3, {x : Space3 | |x i| ≤ L / 2} := by
    ext x
    simp [centeredCube]
  rw [h]
  refine isClosed_iInter fun i => ?_
  have hc : Continuous (fun x : Space3 => |x i|) :=
    continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i)
  exact isClosed_le hc continuous_const

theorem measurableSet_centeredCube (L : ℝ) : MeasurableSet (centeredCube L) :=
  (isClosed_centeredCube L).measurableSet

theorem volume_centeredCube {L : ℝ} (hL : 0 ≤ L) :
    volume (centeredCube L) = ENNReal.ofReal (L ^ 3) := by
  rw [centeredCube_eq_preimage_Icc]
  have hmp := PiLp.volume_preserving_ofLp (Fin 3)
  rw [hmp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp only [Fin.prod_univ_three]
  have hsub : L / 2 - -(L / 2) = L := by ring
  rw [hsub, ← ENNReal.ofReal_mul hL, ← ENNReal.ofReal_mul (mul_nonneg hL hL)]
  congr 1
  ring

theorem volume_centeredCube_lt_top (L : ℝ) :
    volume (centeredCube L) < ⊤ := by
  by_cases hL : 0 ≤ L
  · rw [volume_centeredCube hL]
    exact ENNReal.ofReal_lt_top
  · push Not at hL
    have hempty : centeredCube L = ∅ := by
      ext x
      simp only [centeredCube, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
      refine ⟨0, ?_⟩
      have h0 : 0 ≤ |x 0| := abs_nonneg _
      linarith
    rw [hempty, measure_empty]
    exact ENNReal.zero_lt_top

theorem cubeDensityAt_nonneg (A : Set Space3) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ cubeDensityAt A L :=
  div_nonneg ENNReal.toReal_nonneg (pow_nonneg hL 3)

theorem cubeDensityAt_le_one (A : Set Space3) {L : ℝ} (hL : 0 < L) :
    cubeDensityAt A L ≤ 1 := by
  unfold cubeDensityAt
  have hL3 : 0 < L ^ 3 := pow_pos hL 3
  rw [div_le_one hL3]
  have hmono : volume (A ∩ centeredCube L) ≤ volume (centeredCube L) :=
    measure_mono inter_subset_right
  have htop : volume (centeredCube L) ≠ ⊤ := (volume_centeredCube_lt_top L).ne
  have htoReal : (volume (A ∩ centeredCube L)).toReal ≤ (volume (centeredCube L)).toReal :=
    ENNReal.toReal_mono htop hmono
  rwa [volume_centeredCube hL.le, ENNReal.toReal_ofReal hL3.le] at htoReal

theorem isBoundedUnder_cubeDensityAt (A : Set Space3) :
    IsBoundedUnder (· ≤ ·) Filter.atTop (cubeDensityAt A) := by
  refine ⟨1, eventually_atTop.mpr ⟨1, fun L hL => ?_⟩⟩
  exact cubeDensityAt_le_one A (lt_of_lt_of_le zero_lt_one hL)

theorem isCoboundedUnder_cubeDensityAt (A : Set Space3) :
    IsCoboundedUnder (· ≤ ·) Filter.atTop (cubeDensityAt A) := by
  refine ⟨0, ?_⟩
  intro a ha
  rcases eventually_atTop.mp ha with ⟨M, hM⟩
  let L : ℝ := max 1 M
  have h1 : (0 : ℝ) ≤ L := le_trans zero_le_one (le_max_left 1 M)
  exact le_trans (cubeDensityAt_nonneg A h1) (hM L (le_max_right 1 M))

theorem upperCubeDensity_nonneg (A : Set Space3) :
    0 ≤ upperCubeDensity A := by
  unfold upperCubeDensity
  refine Filter.le_limsup_of_frequently_le ?_ (isBoundedUnder_cubeDensityAt A)
  refine Eventually.frequently (eventually_atTop.mpr ⟨1, fun L hL => ?_⟩)
  exact cubeDensityAt_nonneg A (le_trans zero_le_one hL)

theorem upperCubeDensity_le_one (A : Set Space3) :
    upperCubeDensity A ≤ 1 := by
  unfold upperCubeDensity
  refine Filter.limsup_le_of_le (isCoboundedUnder_cubeDensityAt A) ?_
  refine eventually_atTop.mpr ⟨1, fun L hL => ?_⟩
  exact cubeDensityAt_le_one A (lt_of_lt_of_le zero_lt_one hL)

theorem upperCubeDensity_empty : upperCubeDensity (∅ : Set Space3) = 0 := by
  apply le_antisymm
  · unfold upperCubeDensity
    refine Filter.limsup_le_of_le (isCoboundedUnder_cubeDensityAt ∅) ?_
    refine eventually_atTop.mpr ⟨1, fun L _ => ?_⟩
    simp [cubeDensityAt]
  · exact upperCubeDensity_nonneg ∅

theorem nonempty_unitDistanceDensitySet : unitDistanceDensitySet.Nonempty :=
  ⟨0, ∅, nullMeasurableSet_empty, isUnitDistanceAvoiding_empty, upperCubeDensity_empty.symm⟩

theorem bddAbove_unitDistanceDensitySet : BddAbove unitDistanceDensitySet := by
  refine ⟨1, ?_⟩
  rintro d ⟨A, _, _, rfl⟩
  exact upperCubeDensity_le_one A

theorem upperCubeDensity_le_unitDistanceSupremeDensity {A : Set Space3}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ unitDistanceSupremeDensity :=
  le_csSup bddAbove_unitDistanceDensitySet ⟨A, hA_meas, hA_avoid, rfl⟩

theorem volume_inter_centeredCube_congr_ae {A B : Set Space3}
    (hBA : (B : Set Space3) =ᵐ[volume] A) (L : ℝ) :
    volume (B ∩ centeredCube L) = volume (A ∩ centeredCube L) :=
  measure_congr (ae_eq_set_inter hBA (ae_eq_refl _))

theorem cubeDensityAt_congr_ae {A B : Set Space3}
    (hBA : (B : Set Space3) =ᵐ[volume] A) (L : ℝ) :
    cubeDensityAt B L = cubeDensityAt A L := by
  unfold cubeDensityAt
  rw [volume_inter_centeredCube_congr_ae hBA L]

theorem upperCubeDensity_congr_ae {A B : Set Space3}
    (hBA : (B : Set Space3) =ᵐ[volume] A) :
    upperCubeDensity B = upperCubeDensity A := by
  unfold upperCubeDensity
  have hfun : cubeDensityAt B = cubeDensityAt A := funext (cubeDensityAt_congr_ae hBA)
  rw [hfun]

/-- **Borel-Subset Reduction for Lebesgue-Measurable Sets**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) unit-distance-avoiding set `A ⊆ ℝ³`
contains a Borel (`MeasurableSet`) unit-distance-avoiding subset `B ⊆ A` with identical volume
in every centered cube and hence identical `upperCubeDensity`. -/
theorem exists_measurable_subset_avoiding_eq_density {A : Set Space3}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    ∃ B : Set Space3,
      B ⊆ A ∧ MeasurableSet B ∧ IsUnitDistanceAvoiding B ∧
      (∀ L : ℝ, volume (B ∩ centeredCube L) = volume (A ∩ centeredCube L)) ∧
      upperCubeDensity B = upperCubeDensity A := by
  rcases hA_meas.exists_measurable_subset_ae_eq with ⟨B, hB_sub, hB_meas, hBA_ae⟩
  exact ⟨B, hB_sub, hB_meas, hA_avoid.mono hB_sub,
    volume_inter_centeredCube_congr_ae hBA_ae, upperCubeDensity_congr_ae hBA_ae⟩

/-- **Compact Periodized Reduction for Borel Sets**:
If every compact unit-distance-avoiding subset `K ⊆ centeredCube L` (`L > 0`) has Lebesgue volume
at most `B * (L + 2)³`, then every Borel (`MeasurableSet`) unit-distance-avoiding set `A ⊆ ℝ³`
satisfies `upperCubeDensity A ≤ B`. -/
theorem upperCubeDensity_le_of_compact_volume_bound_of_measurableSet {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space3},
      IsCompact K → K ⊆ centeredCube L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 3)
    {A : Set Space3} (hA_meas : MeasurableSet A) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B := by
  have hvol_bound : ∀ {L : ℝ}, 0 < L →
      (volume (A ∩ centeredCube L)).toReal ≤ B * (L + 2) ^ 3 := by
    intro L hL
    let AL : Set Space3 := A ∩ centeredCube L
    have hAL_meas : MeasurableSet AL := hA_meas.inter (measurableSet_centeredCube L)
    have hAL_lt_top : volume AL < ⊤ :=
      (measure_mono inter_subset_right).trans_lt (volume_centeredCube_lt_top L)
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hδ_ne : ENNReal.ofReal δ ≠ 0 := by
      simp [ENNReal.ofReal_eq_zero, not_le.mpr hδ]
    obtain ⟨K, hK_sub, hK_comp, hK_lt⟩ :=
      hAL_meas.exists_isCompact_lt_add hAL_lt_top.ne hδ_ne
    have hK_lt_top : volume K < ⊤ := (measure_mono hK_sub).trans_lt hAL_lt_top
    have hK_avoid : IsUnitDistanceAvoiding K :=
      hA_avoid.mono (hK_sub.trans inter_subset_left)
    have hK_cube : K ⊆ centeredCube L := hK_sub.trans inter_subset_right
    have hK_vol : (volume K).toReal ≤ B * (L + 2) ^ 3 :=
      hK_bound hL hK_comp hK_cube hK_avoid
    have hsum_ne_top : volume K + ENNReal.ofReal δ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hK_lt_top.ne, ENNReal.ofReal_ne_top⟩
    have hAL_le : (volume AL).toReal ≤ (volume K + ENNReal.ofReal δ).toReal :=
      ENNReal.toReal_mono hsum_ne_top hK_lt.le
    rw [ENNReal.toReal_add hK_lt_top.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hδ.le] at hAL_le
    linarith
  have htend : Tendsto (fun L : ℝ => B * (1 + 2 / L) ^ 3) Filter.atTop (nhds B) := by
    have hdiv : Tendsto (fun L : ℝ => (2 : ℝ) / L) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h1 : Tendsto (fun L : ℝ => (1 : ℝ) + 2 / L) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hdiv
    rw [add_zero] at h1
    have hpow : Tendsto (fun L : ℝ => (1 + 2 / L) ^ 3) Filter.atTop (nhds ((1 : ℝ) ^ 3)) :=
      h1.pow 3
    have hmul : Tendsto (fun L : ℝ => B * (1 + 2 / L) ^ 3) Filter.atTop (nhds (B * 1 ^ 3)) :=
      tendsto_const_nhds.mul hpow
    simpa using hmul
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev_lt : ∀ᶠ L : ℝ in Filter.atTop, B * (1 + 2 / L) ^ 3 < B + ε :=
    htend.eventually (gt_mem_nhds (by linarith))
  have hev : ∀ᶠ L : ℝ in Filter.atTop, cubeDensityAt A L ≤ B + ε := by
    filter_upwards [hev_lt, eventually_gt_atTop (0 : ℝ)] with L hL_lt hL_pos
    have hL3 : 0 < L ^ 3 := pow_pos hL_pos 3
    have hdens : cubeDensityAt A L ≤ B * (L + 2) ^ 3 / L ^ 3 := by
      unfold cubeDensityAt
      exact div_le_div_of_nonneg_right (hvol_bound hL_pos) hL3.le
    have hrat : B * (L + 2) ^ 3 / L ^ 3 = B * (1 + 2 / L) ^ 3 := by
      have hne : L ≠ 0 := hL_pos.ne'
      field_simp [hne]
    linarith
  exact Filter.limsup_le_of_le (isCoboundedUnder_cubeDensityAt A) hev

/-- **Compact Periodized Reduction for Centered-Cube Upper Density**:
If every compact unit-distance-avoiding subset `K ⊆ centeredCube L` (`L > 0`) has Lebesgue volume
at most `B * (L + 2)³`, then every Lebesgue-measurable (`NullMeasurableSet · volume`)
unit-distance-avoiding set `A ⊆ ℝ³` satisfies `upperCubeDensity A ≤ B`. -/
theorem upperCubeDensity_le_of_compact_volume_bound {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space3},
      IsCompact K → K ⊆ centeredCube L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 3)
    {A : Set Space3} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B := by
  rcases exists_measurable_subset_avoiding_eq_density hA_meas hA_avoid with
    ⟨C, _, hC_meas, hC_avoid, _, hC_dens⟩
  rw [← hC_dens]
  exact upperCubeDensity_le_of_compact_volume_bound_of_measurableSet hK_bound hC_meas hC_avoid

/-- **Supreme Density Reduction to Compact Subsets**:
If every compact unit-distance-avoiding subset `K ⊆ centeredCube L` (`L > 0`) has Lebesgue volume
at most `B * (L + 2)³`, then `unitDistanceSupremeDensity ≤ B`. -/
theorem unitDistanceSupremeDensity_le_of_compact_volume_bound {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space3},
      IsCompact K → K ⊆ centeredCube L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 3) :
    unitDistanceSupremeDensity ≤ B := by
  refine csSup_le nonempty_unitDistanceDensitySet ?_
  rintro d ⟨A, hA_meas, hA_avoid, rfl⟩
  exact upperCubeDensity_le_of_compact_volume_bound hK_bound hA_meas hA_avoid

end TruthMines.UnitDistanceDensity3D
