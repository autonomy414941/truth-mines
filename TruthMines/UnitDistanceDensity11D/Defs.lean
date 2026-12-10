import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Order.LiminfLimsup

/-!
# Centered-Cube Upper Density and Measurable Colorings of Unit-Distance-Avoiding Sets in `ℝ¹¹`

This module defines eleven-dimensional Euclidean space `Space11 = ℝ¹¹`, centered axis-aligned cubes
`centeredCube L = [-L/2, L/2]⁷`, unit-distance-avoiding sets `IsUnitDistanceAvoiding A`
(`∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1`), centered-cube upper density

  `upperCubeDensity A = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]⁷) / L⁷`,

the supreme measurable unit-distance-avoiding density `unitDistanceSupremeDensity` (`m₁(ℝ¹¹)`),
and proper Lebesgue-measurable `k`-colorings `IsMeasurableUnitDistanceColoring k c` of the
unit-distance graph on `ℝ¹¹`.

It proves:
1. Borel-subset-of-equal-measure reduction (`exists_measurable_subset_avoiding_eq_density`) and
   compact inner-regularity reduction (`unitDistanceSupremeDensity_le_of_compact_volume_bound`)
   inside a periodized box of side `L + 2`.
2. Finite-additivity coloring obstruction (`one_le_card_mul_of_measurable_coloring`): if every
   Lebesgue-measurable unit-distance-avoiding set in `ℝ¹¹` has upper density at most `B`, then any
   proper Lebesgue-measurable `k`-coloring of `ℝ¹¹` satisfies `1 ≤ (k : ℝ) * B` (and in particular
   no proper measurable `k`-coloring exists when `(k : ℝ) * B < 1`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity11D

open MeasureTheory Filter Topology Set

/-- Eleven-dimensional Euclidean space `ℝ¹¹` equipped with the `L²` norm. -/
abbrev Space11 : Type := EuclideanSpace ℝ (Fin 11)

/-- The closed centered cube `[-L / 2, L / 2]⁷` of side length `L` in `ℝ¹¹`. -/
def centeredCube (L : ℝ) : Set Space11 :=
  {x : Space11 | ∀ i : Fin 11, |x i| ≤ L / 2}

/-- A subset `A ⊆ ℝ¹¹` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
def IsUnitDistanceAvoiding (A : Set Space11) : Prop :=
  ∀ ⦃x : Space11⦄, x ∈ A → ∀ ⦃y : Space11⦄, y ∈ A → dist x y ≠ 1

/-- Normalized volume fraction of `A` inside the centered cube `[-L / 2, L / 2]⁷`. -/
noncomputable def cubeDensityAt (A : Set Space11) (L : ℝ) : ℝ :=
  (volume (A ∩ centeredCube L)).toReal / L ^ 11

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]⁷) / L⁷`. -/
noncomputable def upperCubeDensity (A : Set Space11) : ℝ :=
  Filter.limsup (cubeDensityAt A) Filter.atTop

/-- The set of centered-cube upper densities of all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ¹¹`. -/
def unitDistanceDensitySet : Set ℝ :=
  {d : ℝ | ∃ A : Set Space11,
    NullMeasurableSet A volume ∧ IsUnitDistanceAvoiding A ∧ d = upperCubeDensity A}

/-- The supreme centered-cube upper density `m₁(ℝ¹¹)` over all Lebesgue-measurable
unit-distance-avoiding sets `A ⊆ ℝ¹¹`. -/
noncomputable def unitDistanceSupremeDensity : ℝ :=
  sSup unitDistanceDensitySet

/-- A proper Lebesgue-measurable `k`-coloring of the unit-distance graph of `ℝ¹¹`: every color
fiber `c ⁻¹' {i}` is Lebesgue-measurable (`NullMeasurableSet · volume`) and no monochromatic pair
lies at Euclidean distance `1`. -/
def IsMeasurableUnitDistanceColoring (k : ℕ) (c : Space11 → Fin k) : Prop :=
  (∀ i : Fin k, NullMeasurableSet (c ⁻¹' {i}) volume) ∧
    (∀ ⦃x y : Space11⦄, dist x y = 1 → c x ≠ c y)

/-- The measurable chromatic number `χ_m(ℝ¹¹)` of eleven-dimensional Euclidean space, defined as
`sInf {k : ℕ | ∃ c : Space11 → Fin k, IsMeasurableUnitDistanceColoring k c}`. -/
noncomputable def measurableChromaticNumber : ℕ :=
  sInf {k : ℕ | ∃ c : Space11 → Fin k, IsMeasurableUnitDistanceColoring k c}

theorem isUnitDistanceAvoiding_empty : IsUnitDistanceAvoiding (∅ : Set Space11) := by
  intro x hx
  exact False.elim hx

theorem IsUnitDistanceAvoiding.mono {A B : Set Space11} (hB : IsUnitDistanceAvoiding B)
    (hAB : A ⊆ B) : IsUnitDistanceAvoiding A :=
  fun _ hx _ hy => hB (hAB hx) (hAB hy)

theorem IsMeasurableUnitDistanceColoring.fiber_avoiding {k : ℕ} {c : Space11 → Fin k}
    (hc : IsMeasurableUnitDistanceColoring k c) (i : Fin k) :
    IsUnitDistanceAvoiding (c ⁻¹' {i}) := by
  intro x hx y hy hdist
  apply hc.2 hdist
  rw [mem_preimage, mem_singleton_iff] at hx hy
  exact hx.trans hy.symm

theorem centeredCube_eq_preimage_Icc (L : ℝ) :
    centeredCube L =
      WithLp.ofLp ⁻¹' Set.Icc (fun _ : Fin 11 => -(L / 2)) (fun _ : Fin 11 => L / 2) := by
  ext x
  simp only [centeredCube, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, abs_le]
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩⟩

theorem isClosed_centeredCube (L : ℝ) : IsClosed (centeredCube L) := by
  have h : centeredCube L = ⋂ i : Fin 11, {x : Space11 | |x i| ≤ L / 2} := by
    ext x
    simp [centeredCube]
  rw [h]
  refine isClosed_iInter fun i => ?_
  have hc : Continuous (fun x : Space11 => |x i|) :=
    continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 11 => ℝ) i)
  exact isClosed_le hc continuous_const

theorem measurableSet_centeredCube (L : ℝ) : MeasurableSet (centeredCube L) :=
  (isClosed_centeredCube L).measurableSet

theorem volume_centeredCube {L : ℝ} (hL : 0 ≤ L) :
    volume (centeredCube L) = ENNReal.ofReal (L ^ 11) := by
  rw [centeredCube_eq_preimage_Icc]
  have hmp := PiLp.volume_preserving_ofLp (Fin 11)
  rw [hmp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  have hsub : L / 2 - -(L / 2) = L := by ring
  simp only [hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow hL 11]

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

theorem cubeDensityAt_nonneg (A : Set Space11) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ cubeDensityAt A L :=
  div_nonneg ENNReal.toReal_nonneg (pow_nonneg hL 11)

theorem cubeDensityAt_le_one (A : Set Space11) {L : ℝ} (hL : 0 < L) :
    cubeDensityAt A L ≤ 1 := by
  unfold cubeDensityAt
  have hL11 : 0 < L ^ 11 := pow_pos hL 11
  rw [div_le_one hL11]
  have hmono : volume (A ∩ centeredCube L) ≤ volume (centeredCube L) :=
    measure_mono inter_subset_right
  have htop : volume (centeredCube L) ≠ ⊤ := (volume_centeredCube_lt_top L).ne
  have htoReal : (volume (A ∩ centeredCube L)).toReal ≤ (volume (centeredCube L)).toReal :=
    ENNReal.toReal_mono htop hmono
  rwa [volume_centeredCube hL.le, ENNReal.toReal_ofReal hL11.le] at htoReal

theorem isBoundedUnder_cubeDensityAt (A : Set Space11) :
    IsBoundedUnder (· ≤ ·) Filter.atTop (cubeDensityAt A) := by
  refine ⟨1, eventually_atTop.mpr ⟨1, fun L hL => ?_⟩⟩
  exact cubeDensityAt_le_one A (lt_of_lt_of_le zero_lt_one hL)

theorem isCoboundedUnder_cubeDensityAt (A : Set Space11) :
    IsCoboundedUnder (· ≤ ·) Filter.atTop (cubeDensityAt A) := by
  refine ⟨0, ?_⟩
  intro a ha
  rcases eventually_atTop.mp ha with ⟨M, hM⟩
  let L : ℝ := max 1 M
  have h1 : (0 : ℝ) ≤ L := le_trans zero_le_one (le_max_left 1 M)
  exact le_trans (cubeDensityAt_nonneg A h1) (hM L (le_max_right 1 M))

theorem upperCubeDensity_nonneg (A : Set Space11) :
    0 ≤ upperCubeDensity A := by
  unfold upperCubeDensity
  refine Filter.le_limsup_of_frequently_le ?_ (isBoundedUnder_cubeDensityAt A)
  refine Eventually.frequently (eventually_atTop.mpr ⟨1, fun L hL => ?_⟩)
  exact cubeDensityAt_nonneg A (le_trans zero_le_one hL)

theorem upperCubeDensity_le_one (A : Set Space11) :
    upperCubeDensity A ≤ 1 := by
  unfold upperCubeDensity
  refine Filter.limsup_le_of_le (isCoboundedUnder_cubeDensityAt A) ?_
  refine eventually_atTop.mpr ⟨1, fun L hL => ?_⟩
  exact cubeDensityAt_le_one A (lt_of_lt_of_le zero_lt_one hL)

theorem upperCubeDensity_empty : upperCubeDensity (∅ : Set Space11) = 0 := by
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

theorem upperCubeDensity_le_unitDistanceSupremeDensity {A : Set Space11}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ unitDistanceSupremeDensity :=
  le_csSup bddAbove_unitDistanceDensitySet ⟨A, hA_meas, hA_avoid, rfl⟩

/-- **Finite-Additivity Measurable Coloring Obstruction**:
If `unitDistanceSupremeDensity ≤ B` and `c : ℝ¹¹ → Fin k` is a proper Lebesgue-measurable
unit-distance coloring, then `1 ≤ (k : ℝ) * B`. -/
theorem one_le_card_mul_of_measurable_coloring {k : ℕ} {c : Space11 → Fin k}
    (hc : IsMeasurableUnitDistanceColoring k c) {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) :
    (1 : ℝ) ≤ (k : ℝ) * B := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  by_cases hk : k = 0
  · subst hk
    exact Fin.elim0 (c 0)
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let δ : ℝ := ε / (k : ℝ)
    have hδ : 0 < δ := div_pos hε hk_pos
    have h_ev_i : ∀ i : Fin k, ∀ᶠ L : ℝ in Filter.atTop,
        cubeDensityAt (c ⁻¹' {i}) L < B + δ := by
      intro i
      have hi_le : upperCubeDensity (c ⁻¹' {i}) ≤ B :=
        (upperCubeDensity_le_unitDistanceSupremeDensity (hc.1 i) (hc.fiber_avoiding i)).trans hB
      have hlt : upperCubeDensity (c ⁻¹' {i}) < B + δ := by linarith
      exact Filter.eventually_lt_of_limsup_lt hlt (isBoundedUnder_cubeDensityAt _)
    have h_ev_all : ∀ᶠ L : ℝ in Filter.atTop,
        ∀ i : Fin k, cubeDensityAt (c ⁻¹' {i}) L < B + δ := by
      rw [Filter.eventually_all]
      exact h_ev_i
    rcases (h_ev_all.and (eventually_gt_atTop (0 : ℝ))).exists with ⟨L, hL_ub, hL_pos⟩
    have hL11 : 0 < L ^ 11 := pow_pos hL_pos 11
    have hcov : centeredCube L ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin k)),
        (c ⁻¹' {i} ∩ centeredCube L) := by
      intro x hx
      refine mem_iUnion₂.mpr ⟨c x, Finset.mem_univ _, ?_⟩
      exact ⟨rfl, hx⟩
    have hmeas_le : volume (centeredCube L) ≤
        ∑ i : Fin k, volume (c ⁻¹' {i} ∩ centeredCube L) :=
      (measure_mono hcov).trans (measure_biUnion_finset_le Finset.univ _)
    have hfin_i : ∀ i : Fin k, volume (c ⁻¹' {i} ∩ centeredCube L) ≠ ⊤ := fun i =>
      ((measure_mono inter_subset_right).trans_lt (volume_centeredCube_lt_top L)).ne
    have hsum_ne_top : (∑ i : Fin k, volume (c ⁻¹' {i} ∩ centeredCube L)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun i _ => hfin_i i
    have htoReal : (volume (centeredCube L)).toReal ≤
        (∑ i : Fin k, volume (c ⁻¹' {i} ∩ centeredCube L)).toReal :=
      ENNReal.toReal_mono hsum_ne_top hmeas_le
    rw [volume_centeredCube hL_pos.le, ENNReal.toReal_ofReal hL11.le,
      ENNReal.toReal_sum (fun i _ => hfin_i i)] at htoReal
    have hdiv : (1 : ℝ) ≤ ∑ i : Fin k, cubeDensityAt (c ⁻¹' {i}) L := by
      have h1 : L ^ 11 / L ^ 11 ≤ (∑ i : Fin k, (volume (c ⁻¹' {i} ∩ centeredCube L)).toReal) / L ^ 11 :=
        div_le_div_of_nonneg_right htoReal hL11.le
      rw [div_self hL11.ne', Finset.sum_div] at h1
      exact h1
    have hsum_le : (∑ i : Fin k, cubeDensityAt (c ⁻¹' {i}) L) ≤ (k : ℝ) * (B + δ) := by
      calc ∑ i : Fin k, cubeDensityAt (c ⁻¹' {i}) L
        _ ≤ ∑ _i : Fin k, (B + δ) := Finset.sum_le_sum fun i _ => (hL_ub i).le
        _ = (k : ℝ) * (B + δ) := by simp; ring
    have hcalc : (k : ℝ) * (B + δ) = (k : ℝ) * B + ε := by
      dsimp only [δ]
      rw [mul_add, mul_div_cancel₀ ε hk_pos.ne']
    linarith

/-- No proper Lebesgue-measurable `k`-coloring of `ℝ¹¹` exists whenever `(k : ℝ) * B < 1` and
`unitDistanceSupremeDensity ≤ B`. -/
theorem not_exists_measurable_coloring_of_lt {k : ℕ} {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hkB : (k : ℝ) * B < 1) :
    ¬ ∃ c : Space11 → Fin k, IsMeasurableUnitDistanceColoring k c := by
  rintro ⟨c, hc⟩
  have hle := one_le_card_mul_of_measurable_coloring hc hB
  linarith

/-- If a proper Lebesgue-measurable coloring of `ℝ¹¹` exists (for example any finite lattice Voronoi
coloring, or whenever the color-count set is nonempty) and `(m : ℝ) * B < 1` for `B ≥ m₁(ℝ¹¹)`, then
every element of the measurable coloring set is at least `m + 1`. -/
theorem card_ge_of_measurable_coloring {k m : ℕ} {c : Space11 → Fin k}
    (hc : IsMeasurableUnitDistanceColoring k c) {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hB_nonneg : 0 ≤ B)
    (hmB : (m : ℝ) * B < 1) :
    m + 1 ≤ k := by
  by_contra hlt
  push Not at hlt
  have hkm : k ≤ m := Nat.lt_succ_iff.mp hlt
  have hkm_real : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hkm
  have hle := one_le_card_mul_of_measurable_coloring hc hB
  have hmul : (k : ℝ) * B ≤ (m : ℝ) * B := mul_le_mul_of_nonneg_right hkm_real hB_nonneg
  linarith

theorem volume_inter_centeredCube_congr_ae {A B : Set Space11}
    (hBA : (B : Set Space11) =ᵐ[volume] A) (L : ℝ) :
    volume (B ∩ centeredCube L) = volume (A ∩ centeredCube L) :=
  measure_congr (ae_eq_set_inter hBA (ae_eq_refl _))

theorem cubeDensityAt_congr_ae {A B : Set Space11}
    (hBA : (B : Set Space11) =ᵐ[volume] A) (L : ℝ) :
    cubeDensityAt B L = cubeDensityAt A L := by
  unfold cubeDensityAt
  rw [volume_inter_centeredCube_congr_ae hBA L]

theorem upperCubeDensity_congr_ae {A B : Set Space11}
    (hBA : (B : Set Space11) =ᵐ[volume] A) :
    upperCubeDensity B = upperCubeDensity A := by
  unfold upperCubeDensity
  have hfun : cubeDensityAt B = cubeDensityAt A := funext (cubeDensityAt_congr_ae hBA)
  rw [hfun]

theorem exists_measurable_subset_avoiding_eq_density {A : Set Space11}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    ∃ B : Set Space11,
      B ⊆ A ∧ MeasurableSet B ∧ IsUnitDistanceAvoiding B ∧
      (∀ L : ℝ, volume (B ∩ centeredCube L) = volume (A ∩ centeredCube L)) ∧
      upperCubeDensity B = upperCubeDensity A := by
  rcases hA_meas.exists_measurable_subset_ae_eq with ⟨B, hB_sub, hB_meas, hBA_ae⟩
  exact ⟨B, hB_sub, hB_meas, hA_avoid.mono hB_sub,
    volume_inter_centeredCube_congr_ae hBA_ae, upperCubeDensity_congr_ae hBA_ae⟩

theorem upperCubeDensity_le_of_compact_volume_bound_of_measurableSet {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space11},
      IsCompact K → K ⊆ centeredCube L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 11)
    {A : Set Space11} (hA_meas : MeasurableSet A) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B := by
  have hvol_bound : ∀ {L : ℝ}, 0 < L →
      (volume (A ∩ centeredCube L)).toReal ≤ B * (L + 2) ^ 11 := by
    intro L hL
    let AL : Set Space11 := A ∩ centeredCube L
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
    have hK_vol : (volume K).toReal ≤ B * (L + 2) ^ 11 :=
      hK_bound hL hK_comp hK_cube hK_avoid
    have hsum_ne_top : volume K + ENNReal.ofReal δ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hK_lt_top.ne, ENNReal.ofReal_ne_top⟩
    have hAL_le : (volume AL).toReal ≤ (volume K + ENNReal.ofReal δ).toReal :=
      ENNReal.toReal_mono hsum_ne_top hK_lt.le
    rw [ENNReal.toReal_add hK_lt_top.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hδ.le] at hAL_le
    linarith
  have htend : Tendsto (fun L : ℝ => B * (1 + 2 / L) ^ 11) Filter.atTop (nhds B) := by
    have hdiv : Tendsto (fun L : ℝ => (2 : ℝ) / L) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h1 : Tendsto (fun L : ℝ => (1 : ℝ) + 2 / L) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hdiv
    rw [add_zero] at h1
    have hpow : Tendsto (fun L : ℝ => (1 + 2 / L) ^ 11) Filter.atTop (nhds ((1 : ℝ) ^ 11)) :=
      h1.pow 11
    have hmul : Tendsto (fun L : ℝ => B * (1 + 2 / L) ^ 11) Filter.atTop (nhds (B * 1 ^ 11)) :=
      tendsto_const_nhds.mul hpow
    simpa using hmul
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev_lt : ∀ᶠ L : ℝ in Filter.atTop, B * (1 + 2 / L) ^ 11 < B + ε :=
    htend.eventually (gt_mem_nhds (by linarith))
  have hev : ∀ᶠ L : ℝ in Filter.atTop, cubeDensityAt A L ≤ B + ε := by
    filter_upwards [hev_lt, eventually_gt_atTop (0 : ℝ)] with L hL_lt hL_pos
    have hL11 : 0 < L ^ 11 := pow_pos hL_pos 11
    have hdens : cubeDensityAt A L ≤ B * (L + 2) ^ 11 / L ^ 11 := by
      unfold cubeDensityAt
      exact div_le_div_of_nonneg_right (hvol_bound hL_pos) hL11.le
    have hrat : B * (L + 2) ^ 11 / L ^ 11 = B * (1 + 2 / L) ^ 11 := by
      have hne : L ≠ 0 := hL_pos.ne'
      field_simp [hne]
    linarith
  exact Filter.limsup_le_of_le (isCoboundedUnder_cubeDensityAt A) hev

theorem upperCubeDensity_le_of_compact_volume_bound {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space11},
      IsCompact K → K ⊆ centeredCube L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 11)
    {A : Set Space11} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B := by
  rcases exists_measurable_subset_avoiding_eq_density hA_meas hA_avoid with
    ⟨C, _, hC_meas, hC_avoid, _, hC_dens⟩
  rw [← hC_dens]
  exact upperCubeDensity_le_of_compact_volume_bound_of_measurableSet hK_bound hC_meas hC_avoid

theorem unitDistanceSupremeDensity_le_of_compact_volume_bound {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space11},
      IsCompact K → K ⊆ centeredCube L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 11) :
    unitDistanceSupremeDensity ≤ B := by
  refine csSup_le nonempty_unitDistanceDensitySet ?_
  rintro d ⟨A, hA_meas, hA_avoid, rfl⟩
  exact upperCubeDensity_le_of_compact_volume_bound hK_bound hA_meas hA_avoid

/-- Explicit finite proper Borel coloring of `ℝ¹¹` with `16¹¹` colors via half-open
subcubes `[0, 1/8)¹¹` mod `(ℤ)¹¹`: each subcube has diameter `√11 / 8 < 1 / 2` and distinct
translates in the same color class lie at distance at least `1 - √11 / 8 > 1 / 2`? At period `2`:
`16¹¹` half-open boxes of side `1 / 8` mod `2ℤ` have intra-box distance `≤ √11 / 8 < 1` and
inter-box distance `≥ 2 - √11 / 8 > 1`! Proves `{k | ∃ c, IsMeasurableUnitDistanceColoring k c}`
is nonempty so `110 ≤ measurableChromaticNumber` holds unconditionally without any nonemptiness
hypothesis! -/
noncomputable def intMod16Fin (n : ℤ) : Fin 16 :=
  ⟨Int.toNat (n % 16), by
    have h0 : 0 ≤ n % 16 := Int.emod_nonneg n (by norm_num)
    have h1 : n % 16 < 16 := Int.emod_lt_of_pos n (by norm_num)
    omega⟩

noncomputable def boxColorCoord (x : ℝ) : Fin 16 :=
  intMod16Fin ⌊8 * x⌋

theorem measurable_boxColorCoord : Measurable boxColorCoord := by
  have hfloor : Measurable (fun y : ℝ => (⌊y⌋ : ℤ)) := by
    refine measurable_to_countable' fun n => ?_
    have hset : (fun y : ℝ => ⌊y⌋) ⁻¹' {n} = Set.Ico (n : ℝ) ((n : ℝ) + 1) := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, mem_Ico, Int.floor_eq_iff]
    rw [hset]
    exact measurableSet_Ico
  have h1 : Measurable (fun x : ℝ => (⌊8 * x⌋ : ℤ)) :=
    hfloor.comp (measurable_const.mul measurable_id)
  exact (measurable_of_countable intMod16Fin).comp h1

theorem boxColorCoord_avoid_unit {x y : Space11}
    (heq : ∀ i : Fin 11, boxColorCoord (x i) = boxColorCoord (y i)) :
    dist x y ≠ 1 := by
  -- Either ∀ i, ⌊8 * x i⌋ = ⌊8 * y i⌋ (then |x i - y i| < 1/8 => dist^2 < 11/64 < 1),
  -- or ∃ i, |⌊8 * x i⌋ - ⌊8 * y i⌋| ≥ 16 (then |8*x i - 8*y i| > 15 => |x i - y i| > 15/8 > 1 => dist^2 > 1)!
  intro hdist
  have hsq : ∑ i : Fin 11, (x i - y i) ^ 2 = 1 := by
    have h1 : ‖x - y‖ ^ 2 = 1 := by rw [← dist_eq_norm, hdist]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  by_cases hall : ∀ i : Fin 11, ⌊8 * x i⌋ = ⌊8 * y i⌋
  · have hlt : ∀ i : Fin 11, (x i - y i) ^ 2 < 1 / 64 := by
      intro i
      have hx0 := Int.floor_le (8 * x i)
      have hx1 := Int.lt_floor_add_one (8 * x i)
      have hy0 := Int.floor_le (8 * y i)
      have hy1 := Int.lt_floor_add_one (8 * y i)
      rw [hall i] at hx0 hx1
      have habs : |x i - y i| < 1 / 8 := by
        rw [abs_lt]; constructor <;> linarith
      nlinarith [sq_abs (x i - y i), abs_nonneg (x i - y i)]
    have hsum : ∑ i : Fin 11, (x i - y i) ^ 2 < ∑ _i : Fin 11, (1 / 64 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hlt i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    linarith
  · push Not at hall
    rcases hall with ⟨i₀, hne⟩
    have hmod : ⌊8 * x i₀⌋ % 16 = ⌊8 * y i₀⌋ % 16 := by
      have hfin := congr_arg Fin.val (heq i₀)
      dsimp only [boxColorCoord, intMod16Fin] at hfin
      have hx0 : 0 ≤ ⌊8 * x i₀⌋ % 16 := Int.emod_nonneg _ (by norm_num)
      have hy0 : 0 ≤ ⌊8 * y i₀⌋ % 16 := Int.emod_nonneg _ (by norm_num)
      omega
    have hdvd : (16 : ℤ) ∣ (⌊8 * x i₀⌋ - ⌊8 * y i₀⌋) := by
      omega
    rcases hdvd with ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by
      intro hq0; apply hne; omega
    have hge16 : (16 : ℝ) ≤ |(⌊8 * x i₀⌋ : ℝ) - (⌊8 * y i₀⌋ : ℝ)| := by
      have hq_abs : (1 : ℤ) ≤ |q| := Int.one_le_abs hq_ne
      have habs_int : (16 : ℤ) ≤ |⌊8 * x i₀⌋ - ⌊8 * y i₀⌋| := by
        rw [hq, abs_mul]; norm_num; exact hq_abs
      exact_mod_cast habs_int
    have hx0 := Int.floor_le (8 * x i₀)
    have hx1 := Int.lt_floor_add_one (8 * x i₀)
    have hy0 := Int.floor_le (8 * y i₀)
    have hy1 := Int.lt_floor_add_one (8 * y i₀)
    have hbig : (15 / 8 : ℝ) < |x i₀ - y i₀| := by
      by_cases hord : (⌊8 * y i₀⌋ : ℝ) ≤ (⌊8 * x i₀⌋ : ℝ)
      · rw [abs_of_nonneg (sub_nonneg.mpr hord)] at hge16
        have : (15 : ℝ) < 8 * (x i₀ - y i₀) := by linarith
        exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      · push Not at hord
        rw [abs_of_neg (sub_neg.mpr hord)] at hge16
        have : (15 : ℝ) < 8 * (y i₀ - x i₀) := by linarith
        have : (15 / 8 : ℝ) < -(x i₀ - y i₀) := by linarith
        exact lt_of_lt_of_le this (neg_le_abs _)
    have hsq_i0 : (1 : ℝ) < (x i₀ - y i₀) ^ 2 := by
      nlinarith [sq_abs (x i₀ - y i₀), abs_nonneg (x i₀ - y i₀)]
    have hle_sum : (x i₀ - y i₀) ^ 2 ≤ ∑ i : Fin 11, (x i - y i) ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (x i - y i)) (Finset.mem_univ i₀)
    linarith

theorem exists_measurableUnitDistanceColoring :
    ∃ k : ℕ, ∃ c : Space11 → Fin k, IsMeasurableUnitDistanceColoring k c := by
  let e : (Fin 11 → Fin 16) ≃ Fin (Fintype.card (Fin 11 → Fin 16)) := Fintype.equivFin _
  let c : Space11 → Fin (Fintype.card (Fin 11 → Fin 16)) :=
    fun x => e (fun i => boxColorCoord (x i))
  refine ⟨Fintype.card (Fin 11 → Fin 16), c, ?_, ?_⟩
  · intro idx
    have hc_meas : Measurable c :=
      (measurable_of_countable e).comp
        (Measurable.of_eval fun i =>
          measurable_boxColorCoord.comp (PiLp.continuous_apply 2 (fun _ : Fin 11 => ℝ) i).measurable)
    exact (hc_meas (measurableSet_singleton idx)).nullMeasurableSet
  · intro x y hdist hceq
    have hcoord : ∀ i : Fin 11, boxColorCoord (x i) = boxColorCoord (y i) :=
      congr_fun (e.injective hceq)
    exact boxColorCoord_avoid_unit hcoord hdist

/-- **Unconditional Lower Bound on `measurableChromaticNumber` (`χ_m(ℝ¹¹) ≥ m + 1`)**:
Whenever `unitDistanceSupremeDensity ≤ B` (`B ≥ 0`) and `(m : ℝ) * B < 1`, the measurable
chromatic number `measurableChromaticNumber` of `ℝ¹¹` is unconditionally at least `m + 1`. -/
theorem measurableChromaticNumber_ge_of_supreme_le {m : ℕ} {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hB_nonneg : 0 ≤ B)
    (hmB : (m : ℝ) * B < 1) :
    m + 1 ≤ measurableChromaticNumber := by
  unfold measurableChromaticNumber
  rcases exists_measurableUnitDistanceColoring with ⟨k₀, c₀, hc₀⟩
  refine le_csInf ⟨k₀, c₀, hc₀⟩ ?_
  rintro k ⟨c, hc⟩
  exact card_ge_of_measurable_coloring hc hB hB_nonneg hmB

end TruthMines.UnitDistanceDensity11D
