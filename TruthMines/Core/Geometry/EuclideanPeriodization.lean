module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Order.LiminfLimsup

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dimension-Generic Unit-Distance Density, Measurable Colorings, and Torus Periodization

This module provides the dimension-parameterized (`d : ℕ`) foundation for Euclidean
unit-distance-avoiding density bounds and measurable chromatic-number obstructions in `ℝ^d`:

1. `Space d = EuclideanSpace ℝ (Fin d)`, centered axis-aligned cubes
   `centeredCube d L = [-L/2, L/2]^d`, unit-distance-avoiding sets `IsUnitDistanceAvoiding`,
   centered-cube upper density `upperCubeDensity`, supreme measurable density
   `unitDistanceSupremeDensity d` (`m₁(ℝ^d)`), and measurable `k`-colorings
   `IsMeasurableUnitDistanceColoring` with `measurableChromaticNumber d` (`χ_m(ℝ^d)`).
2. Borel-subset-of-equal-measure and compact inner-regularity reductions
   (`exists_measurable_subset_avoiding_eq_density`,
   `unitDistanceSupremeDensity_le_of_compact_volume_bound`) inside boxes of side `L + 2`,
   together with the finite-additivity measurable coloring obstruction
   (`one_le_card_mul_of_measurable_coloring`), an explicit periodic box coloring in every
   dimension `d : ℕ` (`exists_measurableUnitDistanceColoring`), and the unconditional bound
   `measurableChromaticNumber_ge_of_supreme_le`.
3. Compact distance-gap thickening (`exists_thickened_unit_distance_gap`) and periodic embedding
   `scaledTorusSet L K ⊆ UnitAddTorus (Fin d)` of Haar probability measure
   `(volume K).toReal / (L + 2)^d` avoiding all displacements `torusProj ((L + 2)⁻¹ • h)` with
   `‖h‖ ∈ (1 - η, 1 + η)`.
-/

@[expose] public section

namespace TruthMines.Core.Geometry.EuclideanPeriodization

open MeasureTheory Filter Topology Set

/-! ## Euclidean Space, Centered-Cube Upper Density, and Measurable Colorings -/

/-- `d`-dimensional Euclidean space `ℝ^d` equipped with the `L²` norm. -/
abbrev Space (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The closed centered cube `[-L / 2, L / 2]^d` of side length `L` in `ℝ^d`. -/
def centeredCube (d : ℕ) (L : ℝ) : Set (Space d) :=
  {x : Space d | ∀ i : Fin d, |x i| ≤ L / 2}

/-- A subset `A ⊆ ℝ^d` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
def IsUnitDistanceAvoiding {d : ℕ} (A : Set (Space d)) : Prop :=
  ∀ ⦃x : Space d⦄, x ∈ A → ∀ ⦃y : Space d⦄, y ∈ A → dist x y ≠ 1

/-- Normalized volume fraction of `A` inside the centered cube `[-L / 2, L / 2]^d`. -/
noncomputable def cubeDensityAt {d : ℕ} (A : Set (Space d)) (L : ℝ) : ℝ :=
  (volume (A ∩ centeredCube d L)).toReal / L ^ d

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]^d) / L^d`. -/
noncomputable def upperCubeDensity {d : ℕ} (A : Set (Space d)) : ℝ :=
  Filter.limsup (cubeDensityAt A) Filter.atTop

/-- The set of centered-cube upper densities of all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ^d`. -/
def unitDistanceDensitySet (d : ℕ) : Set ℝ :=
  {r : ℝ | ∃ A : Set (Space d),
    NullMeasurableSet A volume ∧ IsUnitDistanceAvoiding A ∧ r = upperCubeDensity A}

/-- The supreme centered-cube upper density `m₁(ℝ^d)` over all Lebesgue-measurable
unit-distance-avoiding sets `A ⊆ ℝ^d`. -/
noncomputable def unitDistanceSupremeDensity (d : ℕ) : ℝ :=
  sSup (unitDistanceDensitySet d)

/-- A proper Lebesgue-measurable `k`-coloring of the unit-distance graph of `ℝ^d`: every color
fiber `c ⁻¹' {i}` is Lebesgue-measurable (`NullMeasurableSet · volume`) and no monochromatic pair
lies at Euclidean distance `1`. -/
def IsMeasurableUnitDistanceColoring {d : ℕ} (k : ℕ) (c : Space d → Fin k) : Prop :=
  (∀ i : Fin k, NullMeasurableSet (c ⁻¹' {i}) volume) ∧
    (∀ ⦃x y : Space d⦄, dist x y = 1 → c x ≠ c y)

/-- The measurable chromatic number `χ_m(ℝ^d)` of `d`-dimensional Euclidean space, defined as
`sInf {k : ℕ | ∃ c : Space d → Fin k, IsMeasurableUnitDistanceColoring k c}`. -/
noncomputable def measurableChromaticNumber (d : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ c : Space d → Fin k, IsMeasurableUnitDistanceColoring k c}

theorem isUnitDistanceAvoiding_empty (d : ℕ) : IsUnitDistanceAvoiding (∅ : Set (Space d)) := by
  intro x hx
  exact False.elim hx

theorem IsUnitDistanceAvoiding.mono {d : ℕ} {A B : Set (Space d)} (hB : IsUnitDistanceAvoiding B)
    (hAB : A ⊆ B) : IsUnitDistanceAvoiding A :=
  fun _ hx _ hy => hB (hAB hx) (hAB hy)

theorem IsMeasurableUnitDistanceColoring.fiber_avoiding {d k : ℕ} {c : Space d → Fin k}
    (hc : IsMeasurableUnitDistanceColoring k c) (i : Fin k) :
    IsUnitDistanceAvoiding (c ⁻¹' {i}) := by
  intro x hx y hy hdist
  apply hc.2 hdist
  rw [mem_preimage, mem_singleton_iff] at hx hy
  exact hx.trans hy.symm

theorem centeredCube_eq_preimage_Icc (d : ℕ) (L : ℝ) :
    centeredCube d L =
      WithLp.ofLp ⁻¹' Set.Icc (fun _ : Fin d => -(L / 2)) (fun _ : Fin d => L / 2) := by
  ext x
  simp only [centeredCube, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, abs_le]
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩⟩

theorem isClosed_centeredCube (d : ℕ) (L : ℝ) : IsClosed (centeredCube d L) := by
  have h : centeredCube d L = ⋂ i : Fin d, {x : Space d | |x i| ≤ L / 2} := by
    ext x
    simp [centeredCube]
  rw [h]
  refine isClosed_iInter fun i => ?_
  have hc : Continuous (fun x : Space d => |x i|) :=
    continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i)
  exact isClosed_le hc continuous_const

theorem measurableSet_centeredCube (d : ℕ) (L : ℝ) : MeasurableSet (centeredCube d L) :=
  (isClosed_centeredCube d L).measurableSet

theorem volume_centeredCube (d : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    volume (centeredCube d L) = ENNReal.ofReal (L ^ d) := by
  rw [centeredCube_eq_preimage_Icc]
  have hmp := PiLp.volume_preserving_ofLp (Fin d)
  rw [hmp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  have hsub : L / 2 - -(L / 2) = L := by ring
  simp only [hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow hL d]

theorem volume_centeredCube_lt_top (d : ℕ) (L : ℝ) :
    volume (centeredCube d L) < ⊤ := by
  have hsub : centeredCube d L ⊆ centeredCube d (max L 0) := by
    intro x hx i
    exact (hx i).trans (by linarith [le_max_left L 0])
  calc volume (centeredCube d L)
    _ ≤ volume (centeredCube d (max L 0)) := measure_mono hsub
    _ = ENNReal.ofReal ((max L 0) ^ d) := volume_centeredCube d (le_max_right L 0)
    _ < ⊤ := ENNReal.ofReal_lt_top

theorem cubeDensityAt_nonneg {d : ℕ} (A : Set (Space d)) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ cubeDensityAt A L :=
  div_nonneg ENNReal.toReal_nonneg (pow_nonneg hL d)

theorem cubeDensityAt_le_one {d : ℕ} (A : Set (Space d)) {L : ℝ} (hL : 0 < L) :
    cubeDensityAt A L ≤ 1 := by
  unfold cubeDensityAt
  have hLd : 0 < L ^ d := pow_pos hL d
  rw [div_le_one hLd]
  have hmono : volume (A ∩ centeredCube d L) ≤ volume (centeredCube d L) :=
    measure_mono inter_subset_right
  have htop : volume (centeredCube d L) ≠ ⊤ := (volume_centeredCube_lt_top d L).ne
  have htoReal : (volume (A ∩ centeredCube d L)).toReal ≤ (volume (centeredCube d L)).toReal :=
    ENNReal.toReal_mono htop hmono
  rwa [volume_centeredCube d hL.le, ENNReal.toReal_ofReal hLd.le] at htoReal

theorem isBoundedUnder_cubeDensityAt {d : ℕ} (A : Set (Space d)) :
    IsBoundedUnder (· ≤ ·) Filter.atTop (cubeDensityAt A) := by
  refine ⟨1, eventually_atTop.mpr ⟨1, fun L hL => ?_⟩⟩
  exact cubeDensityAt_le_one A (lt_of_lt_of_le zero_lt_one hL)

theorem isCoboundedUnder_cubeDensityAt {d : ℕ} (A : Set (Space d)) :
    IsCoboundedUnder (· ≤ ·) Filter.atTop (cubeDensityAt A) := by
  refine ⟨0, ?_⟩
  intro a ha
  rcases eventually_atTop.mp ha with ⟨M, hM⟩
  let L : ℝ := max 1 M
  have h1 : (0 : ℝ) ≤ L := le_trans zero_le_one (le_max_left 1 M)
  exact le_trans (cubeDensityAt_nonneg A h1) (hM L (le_max_right 1 M))

theorem upperCubeDensity_nonneg {d : ℕ} (A : Set (Space d)) :
    0 ≤ upperCubeDensity A := by
  unfold upperCubeDensity
  refine Filter.le_limsup_of_frequently_le ?_ (isBoundedUnder_cubeDensityAt A)
  refine Eventually.frequently (eventually_atTop.mpr ⟨1, fun L hL => ?_⟩)
  exact cubeDensityAt_nonneg A (le_trans zero_le_one hL)

theorem upperCubeDensity_le_one {d : ℕ} (A : Set (Space d)) :
    upperCubeDensity A ≤ 1 := by
  unfold upperCubeDensity
  refine Filter.limsup_le_of_le (isCoboundedUnder_cubeDensityAt A) ?_
  refine eventually_atTop.mpr ⟨1, fun L hL => ?_⟩
  exact cubeDensityAt_le_one A (lt_of_lt_of_le zero_lt_one hL)

theorem upperCubeDensity_empty (d : ℕ) : upperCubeDensity (∅ : Set (Space d)) = 0 := by
  apply le_antisymm
  · unfold upperCubeDensity
    refine Filter.limsup_le_of_le (isCoboundedUnder_cubeDensityAt (∅ : Set (Space d))) ?_
    refine eventually_atTop.mpr ⟨1, fun L _ => ?_⟩
    simp [cubeDensityAt]
  · exact upperCubeDensity_nonneg (∅ : Set (Space d))

theorem nonempty_unitDistanceDensitySet (d : ℕ) : (unitDistanceDensitySet d).Nonempty :=
  ⟨0, ∅, nullMeasurableSet_empty, isUnitDistanceAvoiding_empty d, (upperCubeDensity_empty d).symm⟩

theorem bddAbove_unitDistanceDensitySet (d : ℕ) : BddAbove (unitDistanceDensitySet d) := by
  refine ⟨1, ?_⟩
  rintro r ⟨A, _, _, rfl⟩
  exact upperCubeDensity_le_one A

theorem unitDistanceSupremeDensity_nonneg (d : ℕ) : 0 ≤ unitDistanceSupremeDensity d :=
  le_csSup_of_le (bddAbove_unitDistanceDensitySet d)
    ⟨∅, nullMeasurableSet_empty, isUnitDistanceAvoiding_empty d, (upperCubeDensity_empty d).symm⟩
    le_rfl

theorem upperCubeDensity_le_unitDistanceSupremeDensity {d : ℕ} {A : Set (Space d)}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ unitDistanceSupremeDensity d :=
  le_csSup (bddAbove_unitDistanceDensitySet d) ⟨A, hA_meas, hA_avoid, rfl⟩

/-- **Finite-Additivity Measurable Cover Obstruction**:
If `ℝ^d` is covered by `k` Lebesgue-measurable unit-distance-avoiding sets `C₀, …, C_{k-1}`, then
`1 ≤ (k : ℝ) * unitDistanceSupremeDensity d`. -/
theorem one_le_card_mul_unitDistanceSupremeDensity_of_cover {d k : ℕ} (C : Fin k → Set (Space d))
    (hC_meas : ∀ i : Fin k, NullMeasurableSet (C i) volume)
    (hC_avoid : ∀ i : Fin k, IsUnitDistanceAvoiding (C i))
    (hC_cover : (⋃ i : Fin k, C i) = Set.univ) :
    (1 : ℝ) ≤ (k : ℝ) * unitDistanceSupremeDensity d := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  by_cases hk : k = 0
  · subst hk
    have hempty : (⋃ i : Fin 0, C i) = ∅ := by simp
    rw [hempty] at hC_cover
    exact False.elim (Set.notMem_empty (0 : Space d) (hC_cover ▸ Set.mem_univ 0))
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let δ : ℝ := ε / (k : ℝ)
    have hδ : 0 < δ := div_pos hε hk_pos
    have h_ev_i : ∀ i : Fin k, ∀ᶠ L : ℝ in Filter.atTop,
        cubeDensityAt (C i) L < unitDistanceSupremeDensity d + δ := by
      intro i
      have hi_le : upperCubeDensity (C i) ≤ unitDistanceSupremeDensity d :=
        upperCubeDensity_le_unitDistanceSupremeDensity (hC_meas i) (hC_avoid i)
      have hlt : upperCubeDensity (C i) < unitDistanceSupremeDensity d + δ := by linarith
      exact Filter.eventually_lt_of_limsup_lt hlt (isBoundedUnder_cubeDensityAt _)
    have h_ev_all : ∀ᶠ L : ℝ in Filter.atTop,
        ∀ i : Fin k, cubeDensityAt (C i) L < unitDistanceSupremeDensity d + δ := by
      rw [Filter.eventually_all]
      exact h_ev_i
    rcases (h_ev_all.and (eventually_gt_atTop (0 : ℝ))).exists with ⟨L, hL_ub, hL_pos⟩
    have hLd : 0 < L ^ d := pow_pos hL_pos d
    have hcov : centeredCube d L ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin k)),
        (C i ∩ centeredCube d L) := by
      intro x hx
      have hxu : x ∈ ⋃ i : Fin k, C i := hC_cover.symm ▸ Set.mem_univ x
      rcases Set.mem_iUnion.mp hxu with ⟨i, hi⟩
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, hi, hx⟩
    have hmeas_le : volume (centeredCube d L) ≤
        ∑ i : Fin k, volume (C i ∩ centeredCube d L) :=
      (measure_mono hcov).trans (measure_biUnion_finset_le Finset.univ _)
    have hfin_i : ∀ i : Fin k, volume (C i ∩ centeredCube d L) ≠ ⊤ := fun i =>
      ((measure_mono inter_subset_right).trans_lt (volume_centeredCube_lt_top d L)).ne
    have hsum_ne_top : (∑ i : Fin k, volume (C i ∩ centeredCube d L)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun i _ => hfin_i i
    have htoReal : (volume (centeredCube d L)).toReal ≤
        (∑ i : Fin k, volume (C i ∩ centeredCube d L)).toReal :=
      ENNReal.toReal_mono hsum_ne_top hmeas_le
    rw [volume_centeredCube d hL_pos.le, ENNReal.toReal_ofReal hLd.le,
      ENNReal.toReal_sum (fun i _ => hfin_i i)] at htoReal
    have hdiv : (1 : ℝ) ≤ ∑ i : Fin k, cubeDensityAt (C i) L := by
      have h1 : L ^ d / L ^ d ≤ (∑ i : Fin k, (volume (C i ∩ centeredCube d L)).toReal) / L ^ d :=
        div_le_div_of_nonneg_right htoReal hLd.le
      rw [div_self hLd.ne', Finset.sum_div] at h1
      exact h1
    have hsum_le : (∑ i : Fin k, cubeDensityAt (C i) L) ≤
        (k : ℝ) * (unitDistanceSupremeDensity d + δ) := by
      calc ∑ i : Fin k, cubeDensityAt (C i) L
        _ ≤ ∑ _i : Fin k, (unitDistanceSupremeDensity d + δ) :=
            Finset.sum_le_sum fun i _ => (hL_ub i).le
        _ = (k : ℝ) * (unitDistanceSupremeDensity d + δ) := by simp; ring
    have hcalc : (k : ℝ) * (unitDistanceSupremeDensity d + δ) =
        (k : ℝ) * unitDistanceSupremeDensity d + ε := by
      dsimp only [δ]
      rw [mul_add, mul_div_cancel₀ ε hk_pos.ne']
    linarith

/-- If `unitDistanceSupremeDensity d < 1 / (m : ℝ)`, every measurable unit-distance-avoiding cover
of `ℝ^d` requires at least `m + 1` sets. -/
theorem measurable_unitDistanceAvoiding_cover_succ_le_of_lt_inv {d m k : ℕ} (hm : 0 < m)
    (hbound : unitDistanceSupremeDensity d < 1 / (m : ℝ))
    (C : Fin k → Set (Space d))
    (hC_meas : ∀ i : Fin k, NullMeasurableSet (C i) volume)
    (hC_avoid : ∀ i : Fin k, IsUnitDistanceAvoiding (C i))
    (hC_cover : (⋃ i : Fin k, C i) = Set.univ) :
    m + 1 ≤ k := by
  have h1 := one_le_card_mul_unitDistanceSupremeDensity_of_cover C hC_meas hC_avoid hC_cover
  by_contra hlt
  push Not at hlt
  have hk_le : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hlt
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hkm : (k : ℝ) * unitDistanceSupremeDensity d ≤ (m : ℝ) * unitDistanceSupremeDensity d :=
    mul_le_mul_of_nonneg_right hk_le (unitDistanceSupremeDensity_nonneg d)
  have hlt1 : (m : ℝ) * unitDistanceSupremeDensity d < 1 := by
    have := mul_lt_mul_of_pos_left hbound hm_pos
    rwa [mul_one_div_cancel hm_pos.ne'] at this
  linarith

/-- **Finite-Additivity Measurable Coloring Obstruction**:
If `unitDistanceSupremeDensity d ≤ B` and `c : ℝ^d → Fin k` is a proper Lebesgue-measurable
unit-distance coloring, then `1 ≤ (k : ℝ) * B`. -/
theorem one_le_card_mul_of_measurable_coloring {d k : ℕ} {c : Space d → Fin k}
    (hc : IsMeasurableUnitDistanceColoring k c) {B : ℝ}
    (hB : unitDistanceSupremeDensity d ≤ B) :
    (1 : ℝ) ≤ (k : ℝ) * B := by
  have hcov : (⋃ i : Fin k, c ⁻¹' {i}) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact ⟨c x, rfl⟩
  have h1 := one_le_card_mul_unitDistanceSupremeDensity_of_cover (fun i => c ⁻¹' {i})
    hc.1 hc.fiber_avoiding hcov
  exact h1.trans (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg k))

/-- No proper Lebesgue-measurable `k`-coloring of `ℝ^d` exists whenever `(k : ℝ) * B < 1` and
`unitDistanceSupremeDensity d ≤ B`. -/
theorem not_exists_measurable_coloring_of_lt {d k : ℕ} {B : ℝ}
    (hB : unitDistanceSupremeDensity d ≤ B) (hkB : (k : ℝ) * B < 1) :
    ¬ ∃ c : Space d → Fin k, IsMeasurableUnitDistanceColoring k c := by
  rintro ⟨c, hc⟩
  have hle := one_le_card_mul_of_measurable_coloring hc hB
  linarith

/-- If `c : ℝ^d → Fin k` is a proper Lebesgue-measurable coloring and `(m : ℝ) * B < 1` for
`B ≥ m₁(ℝ^d)` (`B ≥ 0`), then `m + 1 ≤ k`. -/
theorem card_ge_of_measurable_coloring {d k m : ℕ} {c : Space d → Fin k}
    (hc : IsMeasurableUnitDistanceColoring k c) {B : ℝ}
    (hB : unitDistanceSupremeDensity d ≤ B) (hB_nonneg : 0 ≤ B)
    (hmB : (m : ℝ) * B < 1) :
    m + 1 ≤ k := by
  by_contra hlt
  push Not at hlt
  have hkm : k ≤ m := Nat.lt_succ_iff.mp hlt
  have hkm_real : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hkm
  have hle := one_le_card_mul_of_measurable_coloring hc hB
  have hmul : (k : ℝ) * B ≤ (m : ℝ) * B := mul_le_mul_of_nonneg_right hkm_real hB_nonneg
  linarith

theorem volume_inter_centeredCube_congr_ae {d : ℕ} {A B : Set (Space d)}
    (hBA : (B : Set (Space d)) =ᵐ[volume] A) (L : ℝ) :
    volume (B ∩ centeredCube d L) = volume (A ∩ centeredCube d L) :=
  measure_congr (ae_eq_set_inter hBA (ae_eq_refl _))

theorem cubeDensityAt_congr_ae {d : ℕ} {A B : Set (Space d)}
    (hBA : (B : Set (Space d)) =ᵐ[volume] A) (L : ℝ) :
    cubeDensityAt B L = cubeDensityAt A L := by
  unfold cubeDensityAt
  rw [volume_inter_centeredCube_congr_ae hBA L]

theorem upperCubeDensity_congr_ae {d : ℕ} {A B : Set (Space d)}
    (hBA : (B : Set (Space d)) =ᵐ[volume] A) :
    upperCubeDensity B = upperCubeDensity A := by
  unfold upperCubeDensity
  have hfun : cubeDensityAt B = cubeDensityAt A := funext (cubeDensityAt_congr_ae hBA)
  rw [hfun]

theorem exists_measurable_subset_avoiding_eq_density {d : ℕ} {A : Set (Space d)}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    ∃ B : Set (Space d),
      B ⊆ A ∧ MeasurableSet B ∧ IsUnitDistanceAvoiding B ∧
      (∀ L : ℝ, volume (B ∩ centeredCube d L) = volume (A ∩ centeredCube d L)) ∧
      upperCubeDensity B = upperCubeDensity A := by
  rcases hA_meas.exists_measurable_subset_ae_eq with ⟨B, hB_sub, hB_meas, hBA_ae⟩
  exact ⟨B, hB_sub, hB_meas, hA_avoid.mono hB_sub,
    volume_inter_centeredCube_congr_ae hBA_ae, upperCubeDensity_congr_ae hBA_ae⟩

/-- A compact-set volume bound extends to intersections of any Lebesgue-measurable
unit-distance-avoiding set with each centered cube `[-L/2, L/2]^d`. -/
theorem volume_inter_centeredCube_le_of_compact_volume_bound {d : ℕ} {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set (Space d)},
      IsCompact K → K ⊆ centeredCube d L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ d)
    {A : Set (Space d)} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A)
    {L : ℝ} (hL : 0 < L) :
    (volume (A ∩ centeredCube d L)).toReal ≤ B * (L + 2) ^ d := by
  obtain ⟨A₀, hA₀_sub, hA₀_meas, hA₀_ae⟩ := hA_meas.exists_measurable_subset_ae_eq
  rw [← volume_inter_centeredCube_congr_ae hA₀_ae L]
  let AL : Set (Space d) := A₀ ∩ centeredCube d L
  have hAL_meas : MeasurableSet AL := hA₀_meas.inter (measurableSet_centeredCube d L)
  have hAL_lt_top : volume AL < ⊤ :=
    (measure_mono inter_subset_right).trans_lt (volume_centeredCube_lt_top d L)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hδ_ne : ENNReal.ofReal δ ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, not_le.mpr hδ]
  obtain ⟨K, hK_sub, hK_comp, hK_lt⟩ :=
    hAL_meas.exists_isCompact_lt_add hAL_lt_top.ne hδ_ne
  have hK_lt_top : volume K < ⊤ := (measure_mono hK_sub).trans_lt hAL_lt_top
  have hK_avoid : IsUnitDistanceAvoiding K :=
    hA_avoid.mono ((hK_sub.trans inter_subset_left).trans hA₀_sub)
  have hK_cube : K ⊆ centeredCube d L := hK_sub.trans inter_subset_right
  have hK_vol : (volume K).toReal ≤ B * (L + 2) ^ d :=
    hK_bound hL hK_comp hK_cube hK_avoid
  have hsum_ne_top : volume K + ENNReal.ofReal δ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hK_lt_top.ne, ENNReal.ofReal_ne_top⟩
  have hAL_le : (volume AL).toReal ≤ (volume K + ENNReal.ofReal δ).toReal :=
    ENNReal.toReal_mono hsum_ne_top hK_lt.le
  rw [ENNReal.toReal_add hK_lt_top.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hδ.le] at hAL_le
  linarith

theorem upperCubeDensity_le_of_compact_volume_bound_of_measurableSet {d : ℕ} {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set (Space d)},
      IsCompact K → K ⊆ centeredCube d L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ d)
    {A : Set (Space d)} (hA_meas : MeasurableSet A) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B := by
  have htend : Tendsto (fun L : ℝ => B * (1 + 2 / L) ^ d) Filter.atTop (nhds B) := by
    have hdiv : Tendsto (fun L : ℝ => (2 : ℝ) / L) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h1 : Tendsto (fun L : ℝ => (1 : ℝ) + 2 / L) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hdiv
    rw [add_zero] at h1
    have hpow : Tendsto (fun L : ℝ => (1 + 2 / L) ^ d) Filter.atTop (nhds ((1 : ℝ) ^ d)) :=
      h1.pow d
    have hmul : Tendsto (fun L : ℝ => B * (1 + 2 / L) ^ d) Filter.atTop (nhds (B * 1 ^ d)) :=
      tendsto_const_nhds.mul hpow
    simpa using hmul
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev_lt : ∀ᶠ L : ℝ in Filter.atTop, B * (1 + 2 / L) ^ d < B + ε :=
    htend.eventually (gt_mem_nhds (by linarith))
  have hev : ∀ᶠ L : ℝ in Filter.atTop, cubeDensityAt A L ≤ B + ε := by
    filter_upwards [hev_lt, eventually_gt_atTop (0 : ℝ)] with L hL_lt hL_pos
    have hLd : 0 < L ^ d := pow_pos hL_pos d
    have hdens : cubeDensityAt A L ≤ B * (L + 2) ^ d / L ^ d := by
      unfold cubeDensityAt
      exact div_le_div_of_nonneg_right
        (volume_inter_centeredCube_le_of_compact_volume_bound hK_bound
          hA_meas.nullMeasurableSet hA_avoid hL_pos) hLd.le
    have hrat : B * (L + 2) ^ d / L ^ d = B * (1 + 2 / L) ^ d := by
      rw [mul_div_assoc, ← div_pow, add_div, div_self hL_pos.ne']
    linarith
  exact Filter.limsup_le_of_le (isCoboundedUnder_cubeDensityAt A) hev

theorem upperCubeDensity_le_of_compact_volume_bound {d : ℕ} {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set (Space d)},
      IsCompact K → K ⊆ centeredCube d L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ d)
    {A : Set (Space d)} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B := by
  rcases exists_measurable_subset_avoiding_eq_density hA_meas hA_avoid with
    ⟨C, _, hC_meas, hC_avoid, _, hC_dens⟩
  rw [← hC_dens]
  exact upperCubeDensity_le_of_compact_volume_bound_of_measurableSet hK_bound hC_meas hC_avoid

theorem unitDistanceSupremeDensity_le_of_compact_volume_bound {d : ℕ} {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set (Space d)},
      IsCompact K → K ⊆ centeredCube d L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ d) :
    unitDistanceSupremeDensity d ≤ B := by
  refine csSup_le (nonempty_unitDistanceDensitySet d) ?_
  rintro r ⟨A, hA_meas, hA_avoid, rfl⟩
  exact upperCubeDensity_le_of_compact_volume_bound hK_bound hA_meas hA_avoid

/-- Reduction of an integer modulo `M > 0` into `Fin M`. -/
def intModFin (M : ℕ) [NeZero M] (n : ℤ) : Fin M :=
  ⟨Int.toNat (n % (M : ℤ)), by
    have hM_pos : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr (NeZero.pos M)
    have h0 : 0 ≤ n % (M : ℤ) := Int.emod_nonneg n hM_pos.ne'
    have h1 : n % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos n hM_pos
    omega⟩

/-- Coordinate color for the periodic half-open box tiling of side `1 / m` with period `2`
(`2 * m` colors per axis). -/
noncomputable def boxColorCoord (m : ℕ) [NeZero m] (x : ℝ) : Fin (2 * m) :=
  intModFin (2 * m) ⌊(m : ℝ) * x⌋

theorem measurable_boxColorCoord (m : ℕ) [NeZero m] : Measurable (boxColorCoord m) := by
  have hfloor : Measurable (fun y : ℝ => (⌊y⌋ : ℤ)) := by
    refine measurable_to_countable' fun n => ?_
    have hset : (fun y : ℝ => ⌊y⌋) ⁻¹' {n} = Set.Ico (n : ℝ) ((n : ℝ) + 1) := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, mem_Ico, Int.floor_eq_iff]
    rw [hset]
    exact measurableSet_Ico
  have h1 : Measurable (fun x : ℝ => (⌊(m : ℝ) * x⌋ : ℤ)) :=
    hfloor.comp (measurable_const.mul measurable_id)
  exact (measurable_of_countable (intModFin (2 * m))).comp h1

/-- Whenever `d < m ^ 2`, points in `ℝ^d` sharing all periodic box-tiling coordinates cannot lie
at unit Euclidean distance: intra-box distance is at most `√d / m < 1`, while distinct boxes of
the same color differ by at least `(2m - 1) / m ≥ 1` (strictly) in some coordinate. -/
theorem boxColorCoord_avoid_unit {d m : ℕ} [NeZero m] (hdm : d < m ^ 2) {x y : Space d}
    (heq : ∀ i : Fin d, boxColorCoord m (x i) = boxColorCoord m (y i)) :
    dist x y ≠ 1 := by
  intro hdist
  have hm_nat : 1 ≤ m := NeZero.one_le
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_nat
  have hsq : ∑ i : Fin d, (x i - y i) ^ 2 = 1 := by
    have h1 : ‖x - y‖ ^ 2 = 1 := by rw [← dist_eq_norm, hdist]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  by_cases hall : ∀ i : Fin d, ⌊(m : ℝ) * x i⌋ = ⌊(m : ℝ) * y i⌋
  · have hle : ∀ i : Fin d, (x i - y i) ^ 2 ≤ (1 / (m : ℝ)) ^ 2 := by
      intro i
      have hx0 := Int.floor_le ((m : ℝ) * x i)
      have hx1 := Int.lt_floor_add_one ((m : ℝ) * x i)
      have hy0 := Int.floor_le ((m : ℝ) * y i)
      have hy1 := Int.lt_floor_add_one ((m : ℝ) * y i)
      rw [hall i] at hx0 hx1
      have hmul_abs : |(m : ℝ) * (x i - y i)| < 1 := by
        rw [abs_lt]; constructor <;> linarith
      have habs : |x i - y i| < 1 / (m : ℝ) := by
        rw [abs_mul, abs_of_pos hm_pos] at hmul_abs
        exact (lt_div_iff₀' hm_pos).mpr hmul_abs
      have h1 : |x i - y i| ^ 2 ≤ (1 / (m : ℝ)) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (x i - y i)]) habs.le
      rwa [sq_abs] at h1
    have hsum_le : ∑ i : Fin d, (x i - y i) ^ 2 ≤ (d : ℝ) * (1 / (m : ℝ)) ^ 2 := by
      calc ∑ i : Fin d, (x i - y i) ^ 2
        _ ≤ ∑ _i : Fin d, (1 / (m : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => hle i
        _ = (d : ℝ) * (1 / (m : ℝ)) ^ 2 := by simp
    have hdm_real : (d : ℝ) < (m : ℝ) ^ 2 := by exact_mod_cast hdm
    have hlt_one : (d : ℝ) * (1 / (m : ℝ)) ^ 2 < 1 := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (pow_pos hm_pos 2)]
      exact hdm_real
    linarith
  · push Not at hall
    rcases hall with ⟨i₀, hne⟩
    have h2m_pos : (0 : ℤ) < ((2 * m : ℕ) : ℤ) := by omega
    have hmod : ⌊(m : ℝ) * x i₀⌋ % ((2 * m : ℕ) : ℤ) =
        ⌊(m : ℝ) * y i₀⌋ % ((2 * m : ℕ) : ℤ) := by
      have hfin := congr_arg Fin.val (heq i₀)
      dsimp only [boxColorCoord, intModFin] at hfin
      have hx0 : 0 ≤ ⌊(m : ℝ) * x i₀⌋ % ((2 * m : ℕ) : ℤ) := Int.emod_nonneg _ h2m_pos.ne'
      have hy0 : 0 ≤ ⌊(m : ℝ) * y i₀⌋ % ((2 * m : ℕ) : ℤ) := Int.emod_nonneg _ h2m_pos.ne'
      omega
    have hdvd : (((2 * m : ℕ) : ℤ)) ∣ (⌊(m : ℝ) * x i₀⌋ - ⌊(m : ℝ) * y i₀⌋) := by
      refine ⟨⌊(m : ℝ) * x i₀⌋ / ((2 * m : ℕ) : ℤ) - ⌊(m : ℝ) * y i₀⌋ / ((2 * m : ℕ) : ℤ), ?_⟩
      have hx_eq := Int.mul_ediv_add_emod ⌊(m : ℝ) * x i₀⌋ ((2 * m : ℕ) : ℤ)
      have hy_eq := Int.mul_ediv_add_emod ⌊(m : ℝ) * y i₀⌋ ((2 * m : ℕ) : ℤ)
      rw [mul_sub]
      linarith
    rcases hdvd with ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hq
      exact hne (sub_eq_zero.mp hq)
    have hge2m : (2 * (m : ℝ)) ≤ |(⌊(m : ℝ) * x i₀⌋ : ℝ) - (⌊(m : ℝ) * y i₀⌋ : ℝ)| := by
      have hq_abs : (1 : ℤ) ≤ |q| := Int.one_le_abs hq_ne
      have habs_int : ((2 * m : ℕ) : ℤ) ≤ |⌊(m : ℝ) * x i₀⌋ - ⌊(m : ℝ) * y i₀⌋| := by
        rw [hq, abs_mul, abs_of_pos h2m_pos]
        exact le_mul_of_one_le_right h2m_pos.le hq_abs
      have hcast : (((2 * m : ℕ) : ℤ) : ℝ) ≤
          ((|⌊(m : ℝ) * x i₀⌋ - ⌊(m : ℝ) * y i₀⌋| : ℤ) : ℝ) := by
        exact_mod_cast habs_int
      simpa using hcast
    have hx0 := Int.floor_le ((m : ℝ) * x i₀)
    have hx1 := Int.lt_floor_add_one ((m : ℝ) * x i₀)
    have hy0 := Int.floor_le ((m : ℝ) * y i₀)
    have hy1 := Int.lt_floor_add_one ((m : ℝ) * y i₀)
    have hbig : (m : ℝ) < (m : ℝ) * |x i₀ - y i₀| := by
      by_cases hord : (⌊(m : ℝ) * y i₀⌋ : ℝ) ≤ (⌊(m : ℝ) * x i₀⌋ : ℝ)
      · rw [abs_of_nonneg (sub_nonneg.mpr hord)] at hge2m
        have h1 : (m : ℝ) < (m : ℝ) * (x i₀ - y i₀) := by linarith
        exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left (le_abs_self _) hm_pos.le)
      · push Not at hord
        rw [abs_of_neg (sub_neg.mpr hord)] at hge2m
        have h1 : (m : ℝ) < (m : ℝ) * (-(x i₀ - y i₀)) := by linarith
        exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left (neg_le_abs _) hm_pos.le)
    have habs_gt1 : (1 : ℝ) < |x i₀ - y i₀| := by nlinarith
    have hsq_i0 : (1 : ℝ) < (x i₀ - y i₀) ^ 2 := by
      nlinarith [sq_abs (x i₀ - y i₀), abs_nonneg (x i₀ - y i₀)]
    have hle_sum : (x i₀ - y i₀) ^ 2 ≤ ∑ i : Fin d, (x i - y i) ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (x i - y i)) (Finset.mem_univ i₀)
    linarith

/-- Explicit finite proper Borel coloring of `ℝ^d` for every `d : ℕ`, showing that the set of
measurable coloring cardinalities is nonempty. -/
theorem exists_measurableUnitDistanceColoring (d : ℕ) :
    ∃ k : ℕ, ∃ c : Space d → Fin k, IsMeasurableUnitDistanceColoring k c := by
  let m : ℕ := d + 1
  have hdm : d < m ^ 2 := by
    dsimp only [m]
    nlinarith
  let e : (Fin d → Fin (2 * m)) ≃ Fin (Fintype.card (Fin d → Fin (2 * m))) := Fintype.equivFin _
  let c : Space d → Fin (Fintype.card (Fin d → Fin (2 * m))) :=
    fun x => e (fun i => boxColorCoord m (x i))
  refine ⟨Fintype.card (Fin d → Fin (2 * m)), c, ?_, ?_⟩
  · intro idx
    have hc_meas : Measurable c :=
      (measurable_of_countable e).comp
        (Measurable.of_eval fun i =>
          (measurable_boxColorCoord m).comp
            (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable)
    exact (hc_meas (measurableSet_singleton idx)).nullMeasurableSet
  · intro x y hdist hceq
    have hcoord : ∀ i : Fin d, boxColorCoord m (x i) = boxColorCoord m (y i) :=
      congr_fun (e.injective hceq)
    exact boxColorCoord_avoid_unit hdm hcoord hdist

/-- **Unconditional Lower Bound on `measurableChromaticNumber d` (`χ_m(ℝ^d) ≥ m + 1`)**:
Whenever `unitDistanceSupremeDensity d ≤ B` (`B ≥ 0`) and `(m : ℝ) * B < 1`, the measurable
chromatic number `measurableChromaticNumber d` is unconditionally at least `m + 1`. -/
theorem measurableChromaticNumber_ge_of_supreme_le {d m : ℕ} {B : ℝ}
    (hB : unitDistanceSupremeDensity d ≤ B) (hB_nonneg : 0 ≤ B)
    (hmB : (m : ℝ) * B < 1) :
    m + 1 ≤ measurableChromaticNumber d := by
  unfold measurableChromaticNumber
  rcases exists_measurableUnitDistanceColoring d with ⟨k₀, c₀, hc₀⟩
  refine le_csInf ⟨k₀, c₀, hc₀⟩ ?_
  rintro k ⟨c, hc⟩
  exact card_ge_of_measurable_coloring hc hB hB_nonneg hmB

/-! ## Compact Distance-Gap Thickening and Periodic Torus Embedding -/

noncomputable section

scoped instance instMeasureSpaceUnitAddCircle : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

scoped instance instIsAddHaarMeasureUnitAddCircle :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

scoped instance instIsProbabilityMeasureUnitAddCircle :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Quotient projection `ℝ^d → (ℝ / ℤ)^d` from `Space d` to `UnitAddTorus (Fin d)`. -/
def torusProj {d : ℕ} (x : Space d) : UnitAddTorus (Fin d) :=
  fun i => ((x i : ℝ) : UnitAddCircle)

@[simp]
theorem torusProj_apply {d : ℕ} (x : Space d) (i : Fin d) :
    torusProj x i = ((x i : ℝ) : UnitAddCircle) := rfl

@[simp]
theorem torusProj_zero (d : ℕ) : torusProj (0 : Space d) = 0 := by
  ext i
  simp [torusProj]

theorem torusProj_add {d : ℕ} (x y : Space d) :
    torusProj (x + y) = torusProj x + torusProj y := by
  ext i
  simp [torusProj, QuotientAddGroup.mk_add]

theorem torusProj_sub {d : ℕ} (x y : Space d) :
    torusProj (x - y) = torusProj x - torusProj y := by
  ext i
  simp [torusProj, QuotientAddGroup.mk_sub]

theorem continuous_torusProj (d : ℕ) : Continuous (torusProj (d := d)) := by
  unfold torusProj
  refine continuous_pi fun i => ?_
  exact continuous_quotient_mk'.comp (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i)

/-- Compact unit-distance-avoiding sets admit a positive thickened distance gap
`(1 - η, 1 + η)` (`0 < η < 1 / 2`). -/
theorem exists_thickened_unit_distance_gap {d : ℕ} {K : Set (Space d)}
    (hK_comp : IsCompact K) (hK_avoid : IsUnitDistanceAvoiding K) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      ∀ ⦃x : Space d⦄, x ∈ K → ∀ ⦃y : Space d⦄, y ∈ K →
        dist x y ∉ Set.Ioo (1 - η) (1 + η) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
    intro x hx
    exact False.elim hx
  · have hKK_comp : IsCompact (K ×ˢ K) := hK_comp.prod hK_comp
    have hKK_ne : (K ×ˢ K).Nonempty := hKne.prod hKne
    let g : Space d × Space d → ℝ := fun p => |dist p.1 p.2 - 1|
    have hg_cont : Continuous g := by
      have hd : Continuous (fun p : Space d × Space d => dist p.1 p.2 - 1) :=
        (continuous_fst.dist continuous_snd).sub continuous_const
      exact continuous_abs.comp hd
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hKK_comp.exists_isMinOn hKK_ne hg_cont.continuousOn
    have hp₀_pos : 0 < g p₀ := by
      have hne1 : dist p₀.1 p₀.2 ≠ 1 := hK_avoid hp₀_mem.1 hp₀_mem.2
      exact abs_pos.mpr (sub_ne_zero.mpr hne1)
    let η : ℝ := min (1 / 4) (g p₀ / 2)
    have hη_pos : 0 < η := lt_min (by norm_num) (half_pos hp₀_pos)
    have hη_lt : η < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨η, hη_pos, hη_lt, ?_⟩
    intro x hx y hy hmem
    have hle : g p₀ ≤ g (x, y) := isMinOn_iff.mp hp₀_min (x, y) ⟨hx, hy⟩
    have hη_le : η ≤ g p₀ / 2 := min_le_right _ _
    have habs : |dist x y - 1| < η :=
      abs_sub_lt_iff.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    dsimp only [g] at hle
    linarith

/-- Image of `(L + 2)⁻¹ • K` under the quotient projection `ℝ^d → UnitAddTorus (Fin d)`. -/
def scaledTorusSet {d : ℕ} (L : ℝ) (K : Set (Space d)) : Set (UnitAddTorus (Fin d)) :=
  (fun x : Space d => torusProj ((L + 2)⁻¹ • x)) '' K

theorem isCompact_scaledTorusSet {d : ℕ} (L : ℝ) {K : Set (Space d)} (hK : IsCompact K) :
    IsCompact (scaledTorusSet L K) := by
  have hc : Continuous (fun x : Space d => torusProj ((L + 2)⁻¹ • x)) :=
    (continuous_torusProj d).comp (continuous_const_smul ((L + 2)⁻¹))
  exact hK.image hc

theorem measurableSet_scaledTorusSet {d : ℕ} (L : ℝ) {K : Set (Space d)} (hK : IsCompact K) :
    MeasurableSet (scaledTorusSet L K) :=
  (isCompact_scaledTorusSet L hK).isClosed.measurableSet

theorem mem_scaledTorusSet_iff_on_Ioc {d : ℕ} {L : ℝ} (hL : 0 < L) {K : Set (Space d)}
    (hK_cube : K ⊆ centeredCube d L) {y : Fin d → ℝ}
    (hy : ∀ i : Fin d, y i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)) :
    ((fun i : Fin d => (y i : UnitAddCircle)) ∈ scaledTorusSet L K) ↔
      WithLp.toLp 2 ((L + 2) • y) ∈ K := by
  have hP_pos : 0 < L + 2 := by linarith
  constructor
  · rintro ⟨x, hxK, hxeq⟩
    have hx_cube := hK_cube hxK
    have hcoord : WithLp.toLp 2 ((L + 2) • y) = x := by
      ext i
      have hi : ((L + 2)⁻¹ * x i : ℝ) ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
        have hxi : |x i| ≤ L / 2 := hx_cube i
        rw [abs_le] at hxi
        refine ⟨?_, ?_⟩
        · have hdiv := (lt_div_iff₀ hP_pos).mpr (by linarith : (-(1 / 2 : ℝ)) * (L + 2) < x i)
          simpa [div_eq_inv_mul] using hdiv
        · have hdiv := (div_le_iff₀ hP_pos).mpr
            (by linarith : x i ≤ (-(1 / 2 : ℝ) + 1) * (L + 2))
          simpa [div_eq_inv_mul] using hdiv
      have heq_circle :
          (((L + 2)⁻¹ * x i : ℝ) : AddCircle (1 : ℝ)) = (y i : AddCircle (1 : ℝ)) := by
        have := congr_fun hxeq i
        simpa [torusProj] using this
      have heq_real : (L + 2)⁻¹ * x i = y i :=
        (AddCircle.coe_eq_coe_iff_of_mem_Ioc hi (hy i)).mp heq_circle
      change (L + 2) * y i = x i
      rw [← heq_real]
      field_simp [hP_pos.ne']
    rwa [hcoord]
  · intro hyK
    refine ⟨WithLp.toLp 2 ((L + 2) • y), hyK, ?_⟩
    ext i
    change (((L + 2)⁻¹ * ((L + 2) * y i) : ℝ) : UnitAddCircle) = (y i : UnitAddCircle)
    congr 1
    field_simp [hP_pos.ne']

theorem integral_indicator_scaledTorusSet {d : ℕ} {L : ℝ} (hL : 0 < L) {K : Set (Space d)}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube d L) :
    (∫ u : UnitAddTorus (Fin d), (scaledTorusSet L K).indicator (fun _ => (1 : ℝ)) u) =
      (volume K).toReal / (L + 2) ^ d := by
  have hP_pos : 0 < L + 2 := by linarith
  let a : Fin d → ℝ := fun _ => -(1 / 2 : ℝ)
  rw [UnitAddTorus.integral_preimage _ a]
  let S_fund : Set (Fin d → ℝ) := {y : Fin d → ℝ | ∀ i : Fin d, y i ∈ Set.Ioc (a i) (a i + 1)}
  let g : (Fin d → ℝ) → ℝ := fun y =>
    K.indicator (fun _ => (1 : ℝ)) (WithLp.toLp 2 ((L + 2) • y))
  have hcongr :
      EqOn (fun y : Fin d → ℝ =>
        (scaledTorusSet L K).indicator (fun _ => (1 : ℝ)) (fun i => (y i : UnitAddCircle)))
        g S_fund := by
    intro y hy
    have hiff := mem_scaledTorusSet_iff_on_Ioc hL hK_cube hy
    dsimp only [g]
    by_cases hmem : WithLp.toLp 2 ((L + 2) • y) ∈ K
    · rw [Set.indicator_of_mem (hiff.mpr hmem), Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem (mt hiff.mp hmem), Set.indicator_of_notMem hmem]
  have hS_meas : MeasurableSet S_fund :=
    MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  rw [MeasureTheory.setIntegral_congr_fun hS_meas hcongr]
  have hout : ∀ y : Fin d → ℝ, y ∉ S_fund → g y = 0 := by
    intro y hy
    dsimp only [g]
    refine Set.indicator_of_notMem (fun hmem => hy fun i => ?_) _
    have hcube : |(L + 2) * y i| ≤ L / 2 := hK_cube hmem i
    rw [abs_le] at hcube
    refine ⟨?_, ?_⟩
    · exact lt_of_mul_lt_mul_left (by linarith : (L + 2) * (-(1 / 2 : ℝ)) < (L + 2) * y i) hP_pos.le
    · exact le_of_mul_le_mul_left
        (by linarith : (L + 2) * y i ≤ (L + 2) * (-(1 / 2 : ℝ) + 1)) hP_pos
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  have hsmul :=
    Measure.integral_comp_smul (volume : Measure (Fin d → ℝ))
      (fun z : Fin d → ℝ => K.indicator (fun _ => (1 : ℝ)) (WithLp.toLp 2 z)) (L + 2)
  change (∫ y : Fin d → ℝ, K.indicator (fun _ => (1 : ℝ)) (WithLp.toLp 2 ((L + 2) • y))) = _
  rw [hsmul]
  have hrank : Module.finrank ℝ (Fin d → ℝ) = d := by simp
  rw [hrank, smul_eq_mul]
  let K_pi : Set (Fin d → ℝ) := (WithLp.toLp 2) ⁻¹' K
  have hK_pi_meas : MeasurableSet K_pi :=
    hK_comp.isClosed.measurableSet.preimage (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable
  have hfn_eq : (fun z : Fin d → ℝ => K.indicator (fun _ => (1 : ℝ)) (WithLp.toLp 2 z)) =
      K_pi.indicator (fun _ => (1 : ℝ)) := rfl
  rw [hfn_eq, MeasureTheory.integral_indicator hK_pi_meas,
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  have hvol_eq : volume K_pi = volume K :=
    (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      hK_comp.isClosed.measurableSet.nullMeasurableSet
  rw [hvol_eq]
  have hPd : 0 < (L + 2) ^ d := pow_pos hP_pos d
  rw [abs_of_pos (inv_pos.mpr hPd)]
  ring

theorem abs_coord_le_norm {d : ℕ} (h : Space d) (i : Fin d) : |h i| ≤ ‖h‖ := by
  have hle : (h i) ^ 2 ≤ ‖h‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : (h i) ^ 2 = ‖h i‖ ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
    rw [h1]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖h j‖) (Finset.mem_univ i)
  have hn : 0 ≤ ‖h‖ := norm_nonneg h
  nlinarith [sq_abs (h i), abs_nonneg (h i)]

theorem scaledTorusSet_disjoint_shift {d : ℕ} {L η : ℝ} (hL : 0 < L) (hη : η < 1 / 2)
    {K : Set (Space d)} (hK_cube : K ⊆ centeredCube d L)
    (hK_gap : ∀ ⦃x : Space d⦄, x ∈ K → ∀ ⦃y : Space d⦄, y ∈ K →
      dist x y ∉ Set.Ioo (1 - η) (1 + η))
    {h : Space d} (hh : ‖h‖ ∈ Set.Ioo (1 - η) (1 + η))
    {u : UnitAddTorus (Fin d)} (hu : u ∈ scaledTorusSet L K) :
    u + torusProj ((L + 2)⁻¹ • h) ∉ scaledTorusSet L K := by
  have hP_pos : 0 < L + 2 := by linarith
  rcases hu with ⟨x, hxK, rfl⟩
  rintro ⟨y, hyK, hyeq⟩
  have hxy : y = x + h := by
    ext i
    have hhi_le : |h i| ≤ ‖h‖ := abs_coord_le_norm h i
    have hnorm_lt : ‖h‖ < 3 / 2 := lt_trans hh.2 (by linarith)
    have hxi : |x i| ≤ L / 2 := hK_cube hxK i
    have hyi : |y i| ≤ L / 2 := hK_cube hyK i
    have hdiff_lt : |x i + h i - y i| < L + 2 := by
      rw [abs_le] at hxi hyi hhi_le
      rw [abs_lt]
      constructor <;> linarith
    have hzero_circle : (((x i + h i - y i) / (L + 2) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      have h1 : torusProj ((L + 2)⁻¹ • y) i =
          torusProj ((L + 2)⁻¹ • x) i + torusProj ((L + 2)⁻¹ • h) i :=
        congr_fun hyeq i
      have h2 :
          torusProj ((L + 2)⁻¹ • x) i + torusProj ((L + 2)⁻¹ • h) i -
            torusProj ((L + 2)⁻¹ • y) i = 0 := by
        rw [h1]
        abel
      have h3 :
          (((x i + h i - y i) / (L + 2) : ℝ) : UnitAddCircle) =
            torusProj ((L + 2)⁻¹ • x) i + torusProj ((L + 2)⁻¹ • h) i -
              torusProj ((L + 2)⁻¹ • y) i := by
        simp only [torusProj_apply, PiLp.smul_apply, smul_eq_mul,
          ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub]
        congr 1
        field_simp [hP_pos.ne']
      exact h3.trans h2
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hzero_circle
    have hm' : (m : ℝ) = (x i + h i - y i) / (L + 2) := by
      simpa [zsmul_eq_mul] using hm
    have hm_abs : |(m : ℝ)| < 1 := by
      rw [hm', abs_div, abs_of_pos hP_pos]
      exact (div_lt_one hP_pos).mpr hdiff_lt
    have hm_zero : m = 0 := by
      have hlt : (-1 : ℤ) < m ∧ m < 1 := by
        rw [abs_lt] at hm_abs
        exact ⟨by exact_mod_cast hm_abs.1, by exact_mod_cast hm_abs.2⟩
      omega
    have hdiv_zero : (x i + h i - y i) / (L + 2) = 0 := by
      rw [← hm', hm_zero]
      simp
    have hnum_zero : x i + h i - y i = 0 :=
      (div_eq_zero_iff.mp hdiv_zero).resolve_right hP_pos.ne'
    change y i = x i + h i
    linarith
  have hdist : dist y x = ‖h‖ := by
    rw [dist_eq_norm, hxy, add_sub_cancel_left]
  exact hK_gap hyK hxK (hdist.symm ▸ hh)

end

end TruthMines.Core.Geometry.EuclideanPeriodization
