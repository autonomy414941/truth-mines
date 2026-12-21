module

public import TruthMines.Core.Geometry.EuclideanPeriodization

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euclidean Ramsey Simplex-Avoiding Densities, Measurable Colorings, and Torus Lifting

Dimension- and arity-generic (`d k : ℕ`) foundation for measurable simplex-avoiding sets and
measurable Euclidean Ramsey chromatic numbers in `ℝ^d`:

1. `IsUnitSimplex k f` and `IsUnitSimplexAvoiding k A`: subsets `A ⊆ ℝ^d` containing no regular
   `k`-simplex of unit Euclidean edge length (`dist (f i) (f j) = 1` for all `i ≠ j`).
2. `unitSimplexSupremeDensity d k` (`α(ℝ^d, k)`): supreme centered-cube upper density over all
   Lebesgue-measurable (`NullMeasurableSet · volume`) unit-`k`-simplex-avoiding subsets of `ℝ^d`.
3. `IsMeasurableUnitSimplexColoring k r c` and `measurableSimplexChromaticNumber d k` (`χ_m(ℝ^d, k)`),
   with finite-additivity measurable coloring obstructions and unconditional lower bounds
   `m + 1 ≤ measurableSimplexChromaticNumber d k` whenever `(m : ℝ) * B < 1` and
   `unitSimplexSupremeDensity d k ≤ B`.
4. Compact inner-regularity volume reduction (`unitSimplexSupremeDensity_le_of_compact_volume_bound`)
   and exact wrap-around-free torus unit-simplex lifting (`scaledTorusSet_no_centered_unit_clique`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.EuclideanRamseySimplices

open MeasureTheory Filter Topology Set TruthMines.Core.EuclideanPeriodization
open scoped ENNReal TruthMines.Core.EuclideanPeriodization

/-! ## Section 1: Unit Regular `k`-Simplices, Avoiding Densities, and Measurable Colorings -/

/-- A configuration `f : Fin k → ℝ^d` is a unit regular `k`-simplex if every pair of distinct
vertices lies at Euclidean distance `1`. -/
def IsUnitSimplex {d : ℕ} (k : ℕ) (f : Fin k → Space d) : Prop :=
  ∀ i j : Fin k, i ≠ j → dist (f i) (f j) = 1

/-- A subset `A ⊆ ℝ^d` avoids unit regular `k`-simplices if no `f : Fin k → ℝ^d` with image in `A`
forms a unit regular `k`-simplex. -/
def IsUnitSimplexAvoiding {d : ℕ} (k : ℕ) (A : Set (Space d)) : Prop :=
  ∀ f : Fin k → Space d, (∀ i : Fin k, f i ∈ A) → ¬ IsUnitSimplex k f

/-- Centered-cube upper densities of all Lebesgue-measurable unit-`k`-simplex-avoiding sets in `ℝ^d`. -/
def unitSimplexDensitySet (d k : ℕ) : Set ℝ :=
  {r : ℝ | ∃ A : Set (Space d),
    NullMeasurableSet A volume ∧ IsUnitSimplexAvoiding k A ∧ r = upperCubeDensity A}

/-- Supreme centered-cube upper density `α(ℝ^d, k)` over all Lebesgue-measurable subsets of `ℝ^d`
avoiding unit regular `k`-simplices. -/
noncomputable def unitSimplexSupremeDensity (d k : ℕ) : ℝ :=
  sSup (unitSimplexDensitySet d k)

/-- A proper Lebesgue-measurable `r`-coloring of the unit regular `k`-simplex hypergraph on `ℝ^d`:
every color class is `NullMeasurableSet · volume` and no unit regular `k`-simplex is monochromatic. -/
def IsMeasurableUnitSimplexColoring {d : ℕ} (k r : ℕ) (c : Space d → Fin r) : Prop :=
  (∀ i : Fin r, NullMeasurableSet (c ⁻¹' {i}) volume) ∧
    (∀ f : Fin k → Space d, IsUnitSimplex k f → ¬ ∃ i : Fin r, ∀ j : Fin k, c (f j) = i)

/-- Measurable Euclidean Ramsey simplex chromatic number `χ_m(ℝ^d, k)`. -/
noncomputable def measurableSimplexChromaticNumber (d k : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ c : Space d → Fin r, IsMeasurableUnitSimplexColoring k r c}

theorem isUnitSimplexAvoiding_empty (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    IsUnitSimplexAvoiding k (∅ : Set (Space d)) := by
  intro f hf
  exact False.elim (hf ⟨0, hk⟩)

theorem IsUnitSimplexAvoiding.mono {d k : ℕ} {A B : Set (Space d)}
    (hB : IsUnitSimplexAvoiding k B) (hAB : A ⊆ B) : IsUnitSimplexAvoiding k A :=
  fun f hf => hB f (fun i => hAB (hf i))

theorem isUnitSimplexAvoiding_of_unitDistanceAvoiding {d k : ℕ} (hk : 2 ≤ k)
    {A : Set (Space d)} (hA : IsUnitDistanceAvoiding A) :
    IsUnitSimplexAvoiding k A := by
  intro f hf hsimp
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have hv := congr_arg Fin.val h
    dsimp only [i0, i1] at hv
    omega
  exact hA (hf i0) (hf i1) (hsimp i0 i1 hne)

theorem IsMeasurableUnitSimplexColoring.fiber_avoiding {d k r : ℕ} {c : Space d → Fin r}
    (hc : IsMeasurableUnitSimplexColoring k r c) (i : Fin r) :
    IsUnitSimplexAvoiding k (c ⁻¹' {i}) := by
  intro f hf hsimp
  apply hc.2 f hsimp
  refine ⟨i, fun j => ?_⟩
  simpa using hf j

theorem isMeasurableUnitSimplexColoring_of_unitDistance {d k r : ℕ} (hk : 2 ≤ k)
    {c : Space d → Fin r} (hc : IsMeasurableUnitDistanceColoring r c) :
    IsMeasurableUnitSimplexColoring k r c := by
  refine ⟨hc.1, ?_⟩
  rintro f hsimp ⟨i, hi⟩
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have hv := congr_arg Fin.val h
    dsimp only [i0, i1] at hv
    omega
  exact hc.2 (hsimp i0 i1 hne) ((hi i0).trans (hi i1).symm)

theorem exists_measurableUnitSimplexColoring (d : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    ∃ r : ℕ, ∃ c : Space d → Fin r, IsMeasurableUnitSimplexColoring k r c := by
  rcases exists_measurableUnitDistanceColoring d with ⟨r, c, hc⟩
  exact ⟨r, c, isMeasurableUnitSimplexColoring_of_unitDistance hk hc⟩

theorem nonempty_unitSimplexDensitySet (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (unitSimplexDensitySet d k).Nonempty :=
  ⟨0, ∅, nullMeasurableSet_empty, isUnitSimplexAvoiding_empty d hk,
    (upperCubeDensity_empty d).symm⟩

theorem bddAbove_unitSimplexDensitySet (d k : ℕ) :
    BddAbove (unitSimplexDensitySet d k) := by
  refine ⟨1, ?_⟩
  rintro r ⟨A, _, _, rfl⟩
  exact upperCubeDensity_le_one A

theorem upperCubeDensity_le_unitSimplexSupremeDensity {d k : ℕ} {A : Set (Space d)}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitSimplexAvoiding k A) :
    upperCubeDensity A ≤ unitSimplexSupremeDensity d k :=
  le_csSup (bddAbove_unitSimplexDensitySet d k) ⟨A, hA_meas, hA_avoid, rfl⟩

/-- **Finite-Additivity Measurable Simplex Coloring Obstruction**:
If `unitSimplexSupremeDensity d k ≤ B` and `c : ℝ^d → Fin r` is a proper Lebesgue-measurable
unit-`k`-simplex coloring, then `1 ≤ (r : ℝ) * B`. -/
theorem one_le_card_mul_of_measurable_simplex_coloring {d k r : ℕ} {c : Space d → Fin r}
    (hc : IsMeasurableUnitSimplexColoring k r c) {B : ℝ}
    (hB : unitSimplexSupremeDensity d k ≤ B) :
    (1 : ℝ) ≤ (r : ℝ) * B := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  by_cases hr : r = 0
  · subst hr
    exact Fin.elim0 (c 0)
  · have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
    let δ : ℝ := ε / (r : ℝ)
    have hδ : 0 < δ := div_pos hε hr_pos
    have h_ev_i : ∀ i : Fin r, ∀ᶠ L : ℝ in Filter.atTop,
        cubeDensityAt (c ⁻¹' {i}) L < B + δ := by
      intro i
      have hi_le : upperCubeDensity (c ⁻¹' {i}) ≤ B :=
        (upperCubeDensity_le_unitSimplexSupremeDensity (hc.1 i) (hc.fiber_avoiding i)).trans hB
      have hlt : upperCubeDensity (c ⁻¹' {i}) < B + δ := by linarith
      exact Filter.eventually_lt_of_limsup_lt hlt (isBoundedUnder_cubeDensityAt _)
    have h_ev_all : ∀ᶠ L : ℝ in Filter.atTop,
        ∀ i : Fin r, cubeDensityAt (c ⁻¹' {i}) L < B + δ :=
      Filter.eventually_all.mpr h_ev_i
    rcases (h_ev_all.and (eventually_gt_atTop (0 : ℝ))).exists with ⟨L, hL_ub, hL_pos⟩
    have hLd : 0 < L ^ d := pow_pos hL_pos d
    have hcov : centeredCube d L ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin r)),
        (c ⁻¹' {i} ∩ centeredCube d L) := by
      intro x hx
      refine mem_iUnion₂.mpr ⟨c x, Finset.mem_univ _, ?_⟩
      exact ⟨rfl, hx⟩
    have hmeas_le : volume (centeredCube d L) ≤
        ∑ i : Fin r, volume (c ⁻¹' {i} ∩ centeredCube d L) :=
      (measure_mono hcov).trans (measure_biUnion_finset_le Finset.univ _)
    have hfin_i : ∀ i : Fin r, volume (c ⁻¹' {i} ∩ centeredCube d L) ≠ ⊤ := fun i =>
      ((measure_mono inter_subset_right).trans_lt (volume_centeredCube_lt_top d L)).ne
    have hsum_ne_top : (∑ i : Fin r, volume (c ⁻¹' {i} ∩ centeredCube d L)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun i _ => hfin_i i
    have htoReal : (volume (centeredCube d L)).toReal ≤
        (∑ i : Fin r, volume (c ⁻¹' {i} ∩ centeredCube d L)).toReal :=
      ENNReal.toReal_mono hsum_ne_top hmeas_le
    rw [volume_centeredCube d hL_pos.le, ENNReal.toReal_ofReal hLd.le,
      ENNReal.toReal_sum (fun i _ => hfin_i i)] at htoReal
    have hdiv : (1 : ℝ) ≤ ∑ i : Fin r, cubeDensityAt (c ⁻¹' {i}) L := by
      have h1 : L ^ d / L ^ d ≤
          (∑ i : Fin r, (volume (c ⁻¹' {i} ∩ centeredCube d L)).toReal) / L ^ d :=
        div_le_div_of_nonneg_right htoReal hLd.le
      rw [div_self hLd.ne', Finset.sum_div] at h1
      exact h1
    have hsum_le : (∑ i : Fin r, cubeDensityAt (c ⁻¹' {i}) L) ≤ (r : ℝ) * (B + δ) := by
      calc ∑ i : Fin r, cubeDensityAt (c ⁻¹' {i}) L
        _ ≤ ∑ _i : Fin r, (B + δ) := Finset.sum_le_sum fun i _ => (hL_ub i).le
        _ = (r : ℝ) * (B + δ) := by simp; ring
    have hcalc : (r : ℝ) * (B + δ) = (r : ℝ) * B + ε := by
      dsimp only [δ]
      rw [mul_add, mul_div_cancel₀ ε hr_pos.ne']
    linarith

theorem card_ge_of_measurable_simplex_coloring {d k r m : ℕ} {c : Space d → Fin r}
    (hc : IsMeasurableUnitSimplexColoring k r c) {B : ℝ}
    (hB : unitSimplexSupremeDensity d k ≤ B) (hB_nonneg : 0 ≤ B)
    (hmB : (m : ℝ) * B < 1) :
    m + 1 ≤ r := by
  by_contra hlt
  push Not at hlt
  have hrm : r ≤ m := Nat.lt_succ_iff.mp hlt
  have hrm_real : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hrm
  have hle := one_le_card_mul_of_measurable_simplex_coloring hc hB
  have hmul : (r : ℝ) * B ≤ (m : ℝ) * B := mul_le_mul_of_nonneg_right hrm_real hB_nonneg
  linarith

/-- **Unconditional Lower Bound on `measurableSimplexChromaticNumber d k` (`χ_m(ℝ^d, k) ≥ m + 1`)**:
Whenever `2 ≤ k`, `unitSimplexSupremeDensity d k ≤ B` (`0 ≤ B`), and `(m : ℝ) * B < 1`,
every proper Lebesgue-measurable unit-`k`-simplex coloring of `ℝ^d` uses at least `m + 1` colors. -/
theorem measurableSimplexChromaticNumber_ge_of_supreme_le {d k m : ℕ} (hk : 2 ≤ k) {B : ℝ}
    (hB : unitSimplexSupremeDensity d k ≤ B) (hB_nonneg : 0 ≤ B)
    (hmB : (m : ℝ) * B < 1) :
    m + 1 ≤ measurableSimplexChromaticNumber d k := by
  unfold measurableSimplexChromaticNumber
  rcases exists_measurableUnitSimplexColoring d hk with ⟨r₀, c₀, hc₀⟩
  refine le_csInf ⟨r₀, c₀, hc₀⟩ ?_
  rintro r ⟨c, hc⟩
  exact card_ge_of_measurable_simplex_coloring hc hB hB_nonneg hmB

/-! ## Section 2: Compact Inner-Regularity Reduction -/

theorem exists_measurable_subset_simplexAvoiding_eq_density {d k : ℕ} {A : Set (Space d)}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitSimplexAvoiding k A) :
    ∃ B : Set (Space d),
      B ⊆ A ∧ MeasurableSet B ∧ IsUnitSimplexAvoiding k B ∧
      (∀ L : ℝ, volume (B ∩ centeredCube d L) = volume (A ∩ centeredCube d L)) ∧
      upperCubeDensity B = upperCubeDensity A := by
  rcases hA_meas.exists_measurable_subset_ae_eq with ⟨B, hB_sub, hB_meas, hBA_ae⟩
  exact ⟨B, hB_sub, hB_meas, hA_avoid.mono hB_sub,
    volume_inter_centeredCube_congr_ae hBA_ae, upperCubeDensity_congr_ae hBA_ae⟩

theorem upperCubeDensity_le_of_compact_simplex_volume_bound_of_measurableSet {d k : ℕ} {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set (Space d)},
      IsCompact K → K ⊆ centeredCube d L → IsUnitSimplexAvoiding k K →
        (volume K).toReal ≤ B * (L + 2) ^ d)
    {A : Set (Space d)} (hA_meas : MeasurableSet A) (hA_avoid : IsUnitSimplexAvoiding k A) :
    upperCubeDensity A ≤ B := by
  have hvol_bound : ∀ {L : ℝ}, 0 < L →
      (volume (A ∩ centeredCube d L)).toReal ≤ B * (L + 2) ^ d := by
    intro L hL
    let AL : Set (Space d) := A ∩ centeredCube d L
    have hAL_meas : MeasurableSet AL := hA_meas.inter (measurableSet_centeredCube d L)
    have hAL_lt_top : volume AL < ⊤ :=
      (measure_mono inter_subset_right).trans_lt (volume_centeredCube_lt_top d L)
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hδ_ne : ENNReal.ofReal δ ≠ 0 := by
      simp [ENNReal.ofReal_eq_zero, not_le.mpr hδ]
    obtain ⟨K, hK_sub, hK_comp, hK_lt⟩ :=
      hAL_meas.exists_isCompact_lt_add hAL_lt_top.ne hδ_ne
    have hK_lt_top : volume K < ⊤ := (measure_mono hK_sub).trans_lt hAL_lt_top
    have hK_avoid : IsUnitSimplexAvoiding k K :=
      hA_avoid.mono (hK_sub.trans inter_subset_left)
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
      exact div_le_div_of_nonneg_right (hvol_bound hL_pos) hLd.le
    have hrat : B * (L + 2) ^ d / L ^ d = B * (1 + 2 / L) ^ d := by
      rw [mul_div_assoc, ← div_pow, add_div, div_self hL_pos.ne']
    linarith
  exact Filter.limsup_le_of_le (isCoboundedUnder_cubeDensityAt A) hev

theorem upperCubeDensity_le_of_compact_simplex_volume_bound {d k : ℕ} {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set (Space d)},
      IsCompact K → K ⊆ centeredCube d L → IsUnitSimplexAvoiding k K →
        (volume K).toReal ≤ B * (L + 2) ^ d)
    {A : Set (Space d)} (hA_meas : NullMeasurableSet A volume)
    (hA_avoid : IsUnitSimplexAvoiding k A) :
    upperCubeDensity A ≤ B := by
  rcases exists_measurable_subset_simplexAvoiding_eq_density hA_meas hA_avoid with
    ⟨C, _, hC_meas, hC_avoid, _, hC_dens⟩
  rw [← hC_dens]
  exact upperCubeDensity_le_of_compact_simplex_volume_bound_of_measurableSet
    hK_bound hC_meas hC_avoid

theorem unitSimplexSupremeDensity_le_of_compact_volume_bound {d k : ℕ} (hk : 1 ≤ k) {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set (Space d)},
      IsCompact K → K ⊆ centeredCube d L → IsUnitSimplexAvoiding k K →
        (volume K).toReal ≤ B * (L + 2) ^ d) :
    unitSimplexSupremeDensity d k ≤ B := by
  refine csSup_le (nonempty_unitSimplexDensitySet d hk) ?_
  rintro r ⟨A, hA_meas, hA_avoid, rfl⟩
  exact upperCubeDensity_le_of_compact_simplex_volume_bound hK_bound hA_meas hA_avoid

/-! ## Section 3: Exact Torus Unit-Displacement Lifting for Centered Unit Simplices -/

/-- Because `K ⊆ [-L / 2, L / 2]^d` is embedded into a torus of side `L + 2` and `‖h‖ ≤ 1 < 2`,
any torus shift `torusProj ((L + 2)⁻¹ • x) + torusProj ((L + 2)⁻¹ • h) ∈ scaledTorusSet L K`
(`x ∈ K`, `‖h‖ ≤ 1`) lifts uniquely without wrap-around to `x + h ∈ K`. -/
theorem scaledTorusSet_unit_shift_mem {d : ℕ} {L : ℝ} (hL : 0 < L)
    {K : Set (Space d)} (hK_cube : K ⊆ centeredCube d L)
    {x h : Space d} (hxK : x ∈ K) (hh : ‖h‖ ≤ 1)
    (hmem : torusProj ((L + 2)⁻¹ • x) + torusProj ((L + 2)⁻¹ • h) ∈ scaledTorusSet L K) :
    x + h ∈ K := by
  have hP_pos : 0 < L + 2 := by linarith
  rcases hmem with ⟨y, hyK, hyeq⟩
  have hxy : y = x + h := by
    ext i
    have hhi_le : |h i| ≤ ‖h‖ := abs_coord_le_norm h i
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
  rwa [← hxy]

/-- **Centered Link-Sphere Clique Exclusion on the Scaled Torus**:
If `K ⊆ [-L / 2, L / 2]^d` avoids unit regular `(m + 1)`-simplices and `u ∈ scaledTorusSet L K`,
then `scaledTorusSet L K` cannot simultaneously contain all `m` unit-chord shifts
`u + torusProj ((L + 2)⁻¹ • w a)` of any `m`-clique `w : Fin m → S^{d - 1}` of pairwise
Euclidean distance `1`. -/
theorem scaledTorusSet_no_centered_unit_clique {d m : ℕ} {L : ℝ} (hL : 0 < L)
    {K : Set (Space d)} (hK_cube : K ⊆ centeredCube d L)
    (hK_avoid : IsUnitSimplexAvoiding (m + 1) K)
    {u : UnitAddTorus (Fin d)} (hu : u ∈ scaledTorusSet L K)
    {w : Fin m → Space d} (hw_unit : ∀ a : Fin m, ‖w a‖ = 1)
    (hw_dist : ∀ a b : Fin m, a ≠ b → dist (w a) (w b) = 1) :
    ¬ (∀ a : Fin m, u + torusProj ((L + 2)⁻¹ • w a) ∈ scaledTorusSet L K) := by
  intro hall
  rcases hu with ⟨x₀, hx₀K, rfl⟩
  let f : Fin (m + 1) → Space d := Fin.cases x₀ (fun a => x₀ + w a)
  apply hK_avoid f
  · intro i
    refine Fin.cases ?_ ?_ i
    · exact hx₀K
    · intro a
      exact scaledTorusSet_unit_shift_mem hL hK_cube hx₀K (hw_unit a).le (hall a)
  · intro i j
    revert i j
    intro i
    refine Fin.cases ?_ ?_ i
    · intro j
      refine Fin.cases ?_ ?_ j
      · intro hij
        exact False.elim (hij rfl)
      · intro b _
        dsimp only [f]
        simp only [Fin.cases_zero, Fin.cases_succ]
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
        exact hw_unit b
    · intro a j
      refine Fin.cases ?_ ?_ j
      · intro _
        dsimp only [f]
        simp only [Fin.cases_zero, Fin.cases_succ]
        rw [dist_eq_norm, add_sub_cancel_left]
        exact hw_unit a
      · intro b hij
        have hab : a ≠ b := fun h => hij (congr_arg Fin.succ h)
        dsimp only [f]
        simp only [Fin.cases_succ, dist_add_left]
        exact hw_dist a b hab

end TruthMines.EuclideanRamseySimplices
