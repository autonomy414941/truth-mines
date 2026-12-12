import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Order.LiminfLimsup

/-!
# Centered-Square Upper Density of Unit-Distance-Avoiding Sets in `ℝ²`

This module defines the Euclidean plane `Space2 = ℝ²`, centered axis-aligned squares
`centeredSquare L = [-L/2, L/2]²`, unit-distance-avoiding sets `IsUnitDistanceAvoiding A`
(`∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1`), the centered-square upper density

  `upperSquareDensity A = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]²) / L²`,

and the supreme measurable unit-distance-avoiding density `unitDistanceSupremeDensity`
(`m₁(ℝ²)`, Erdős Problem #232). It proves:

1. Inner-regularity reduction from arbitrary Lebesgue-measurable unit-distance-avoiding sets in
   `ℝ²` to compact subsets of `centeredSquare L` inside a periodized box of side `L + 2`.
2. Falconer's measurable Hadwiger–Nelson density-to-chromatic lower bound
   (`one_le_card_mul_unitDistanceSupremeDensity_of_cover` and
   `measurable_unitDistanceAvoiding_cover_five_le_of_lt_quarter`): every cover of `ℝ²` by `k`
   Lebesgue-measurable unit-distance-avoiding sets satisfies `1 ≤ k * m₁(ℝ²)`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity2D

open MeasureTheory Filter Topology Set

/-- Two-dimensional Euclidean space `ℝ²` equipped with the `L²` norm. -/
abbrev Space2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a vector `(x, y)` in `Space2 = ℝ²`. -/
noncomputable def mk2 (x y : ℝ) : Space2 :=
  WithLp.toLp 2 ![x, y]

@[simp]
theorem mk2_apply_zero (x y : ℝ) : mk2 x y 0 = x := rfl

@[simp]
theorem mk2_apply_one (x y : ℝ) : mk2 x y 1 = y := rfl

theorem norm_sq_eq_two (v : Space2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

theorem inner_eq_two (u v : Space2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- The closed centered square `[-L / 2, L / 2]²` of side length `L` in `ℝ²`. -/
def centeredSquare (L : ℝ) : Set Space2 :=
  {x : Space2 | ∀ i : Fin 2, |x i| ≤ L / 2}

/-- A subset `A ⊆ ℝ²` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
def IsUnitDistanceAvoiding (A : Set Space2) : Prop :=
  ∀ ⦃x : Space2⦄, x ∈ A → ∀ ⦃y : Space2⦄, y ∈ A → dist x y ≠ 1

/-- Normalized area fraction of `A` inside the centered square `[-L / 2, L / 2]²`. -/
noncomputable def squareDensityAt (A : Set Space2) (L : ℝ) : ℝ :=
  (volume (A ∩ centeredSquare L)).toReal / L ^ 2

/-- Centered-square upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]²) / L²`. -/
noncomputable def upperSquareDensity (A : Set Space2) : ℝ :=
  Filter.limsup (squareDensityAt A) Filter.atTop

/-- The set of centered-square upper densities of all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ²`. -/
def unitDistanceDensitySet : Set ℝ :=
  {d : ℝ | ∃ A : Set Space2, NullMeasurableSet A volume ∧ IsUnitDistanceAvoiding A ∧
    d = upperSquareDensity A}

/-- The supreme centered-square upper density `m₁(ℝ²)` over all Lebesgue-measurable
unit-distance-avoiding sets `A ⊆ ℝ²`. -/
noncomputable def unitDistanceSupremeDensity : ℝ :=
  sSup unitDistanceDensitySet

theorem isUnitDistanceAvoiding_empty : IsUnitDistanceAvoiding (∅ : Set Space2) := by
  intro x hx
  exact False.elim hx

theorem IsUnitDistanceAvoiding.mono {A B : Set Space2} (hB : IsUnitDistanceAvoiding B)
    (hAB : A ⊆ B) : IsUnitDistanceAvoiding A :=
  fun _ hx _ hy => hB (hAB hx) (hAB hy)

theorem centeredSquare_eq_preimage_Icc (L : ℝ) :
    centeredSquare L =
      WithLp.ofLp ⁻¹' Set.Icc (fun _ : Fin 2 => -(L / 2)) (fun _ : Fin 2 => L / 2) := by
  ext x
  simp only [centeredSquare, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, abs_le]
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩⟩

theorem isClosed_centeredSquare (L : ℝ) : IsClosed (centeredSquare L) := by
  have h : centeredSquare L = ⋂ i : Fin 2, {x : Space2 | |x i| ≤ L / 2} := by
    ext x
    simp [centeredSquare]
  rw [h]
  refine isClosed_iInter fun i => ?_
  have hc : Continuous (fun x : Space2 => |x i|) :=
    continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i)
  exact isClosed_le hc continuous_const

theorem measurableSet_centeredSquare (L : ℝ) : MeasurableSet (centeredSquare L) :=
  (isClosed_centeredSquare L).measurableSet

theorem volume_centeredSquare {L : ℝ} (hL : 0 ≤ L) :
    volume (centeredSquare L) = ENNReal.ofReal (L ^ 2) := by
  rw [centeredSquare_eq_preimage_Icc]
  have hmp := PiLp.volume_preserving_ofLp (Fin 2)
  rw [hmp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp only [Fin.prod_univ_two]
  have hsub : L / 2 - -(L / 2) = L := by ring
  rw [hsub, ← ENNReal.ofReal_mul hL]
  congr 1
  ring

theorem volume_centeredSquare_lt_top (L : ℝ) :
    volume (centeredSquare L) < ⊤ := by
  by_cases hL : 0 ≤ L
  · rw [volume_centeredSquare hL]
    exact ENNReal.ofReal_lt_top
  · push Not at hL
    have hempty : centeredSquare L = ∅ := by
      ext x
      simp only [centeredSquare, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
      refine ⟨0, ?_⟩
      have h0 : 0 ≤ |x 0| := abs_nonneg _
      linarith
    rw [hempty, measure_empty]
    exact ENNReal.zero_lt_top

theorem squareDensityAt_nonneg (A : Set Space2) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ squareDensityAt A L :=
  div_nonneg ENNReal.toReal_nonneg (pow_nonneg hL 2)

theorem squareDensityAt_le_one (A : Set Space2) {L : ℝ} (hL : 0 < L) :
    squareDensityAt A L ≤ 1 := by
  unfold squareDensityAt
  have hL2 : 0 < L ^ 2 := pow_pos hL 2
  rw [div_le_one hL2]
  have hmono : volume (A ∩ centeredSquare L) ≤ volume (centeredSquare L) :=
    measure_mono inter_subset_right
  have htop : volume (centeredSquare L) ≠ ⊤ := (volume_centeredSquare_lt_top L).ne
  have htoReal : (volume (A ∩ centeredSquare L)).toReal ≤ (volume (centeredSquare L)).toReal :=
    ENNReal.toReal_mono htop hmono
  rwa [volume_centeredSquare hL.le, ENNReal.toReal_ofReal hL2.le] at htoReal

theorem isBoundedUnder_squareDensityAt (A : Set Space2) :
    IsBoundedUnder (· ≤ ·) Filter.atTop (squareDensityAt A) := by
  refine ⟨1, eventually_atTop.mpr ⟨1, fun L hL => ?_⟩⟩
  exact squareDensityAt_le_one A (lt_of_lt_of_le zero_lt_one hL)

theorem isCoboundedUnder_squareDensityAt (A : Set Space2) :
    IsCoboundedUnder (· ≤ ·) Filter.atTop (squareDensityAt A) := by
  refine ⟨0, ?_⟩
  intro a ha
  rcases eventually_atTop.mp ha with ⟨M, hM⟩
  let L : ℝ := max 1 M
  have h1 : (0 : ℝ) ≤ L := le_trans zero_le_one (le_max_left 1 M)
  exact le_trans (squareDensityAt_nonneg A h1) (hM L (le_max_right 1 M))

theorem upperSquareDensity_nonneg (A : Set Space2) :
    0 ≤ upperSquareDensity A := by
  unfold upperSquareDensity
  refine Filter.le_limsup_of_frequently_le ?_ (isBoundedUnder_squareDensityAt A)
  refine Eventually.frequently (eventually_atTop.mpr ⟨1, fun L hL => ?_⟩)
  exact squareDensityAt_nonneg A (le_trans zero_le_one hL)

theorem upperSquareDensity_le_one (A : Set Space2) :
    upperSquareDensity A ≤ 1 := by
  unfold upperSquareDensity
  refine Filter.limsup_le_of_le (isCoboundedUnder_squareDensityAt A) ?_
  refine eventually_atTop.mpr ⟨1, fun L hL => ?_⟩
  exact squareDensityAt_le_one A (lt_of_lt_of_le zero_lt_one hL)

theorem upperSquareDensity_empty : upperSquareDensity (∅ : Set Space2) = 0 := by
  apply le_antisymm
  · unfold upperSquareDensity
    refine Filter.limsup_le_of_le (isCoboundedUnder_squareDensityAt ∅) ?_
    refine eventually_atTop.mpr ⟨1, fun L _ => ?_⟩
    simp [squareDensityAt]
  · exact upperSquareDensity_nonneg ∅

theorem nonempty_unitDistanceDensitySet : unitDistanceDensitySet.Nonempty :=
  ⟨0, ∅, nullMeasurableSet_empty, isUnitDistanceAvoiding_empty, upperSquareDensity_empty.symm⟩

theorem bddAbove_unitDistanceDensitySet : BddAbove unitDistanceDensitySet := by
  refine ⟨1, ?_⟩
  rintro d ⟨A, _, _, rfl⟩
  exact upperSquareDensity_le_one A

theorem unitDistanceSupremeDensity_nonneg : 0 ≤ unitDistanceSupremeDensity :=
  le_csSup_of_le bddAbove_unitDistanceDensitySet
    ⟨∅, nullMeasurableSet_empty, isUnitDistanceAvoiding_empty, upperSquareDensity_empty.symm⟩ le_rfl

theorem upperSquareDensity_le_unitDistanceSupremeDensity {A : Set Space2}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperSquareDensity A ≤ unitDistanceSupremeDensity :=
  le_csSup bddAbove_unitDistanceDensitySet ⟨A, hA_meas, hA_avoid, rfl⟩

/-- **Falconer's Measurable Hadwiger–Nelson Density-to-Coloring Inequality**:
If `ℝ²` is covered by `k` Lebesgue-measurable unit-distance-avoiding sets `C₀, …, C_{k-1}`, then
`1 ≤ (k : ℝ) * unitDistanceSupremeDensity`. -/
theorem one_le_card_mul_unitDistanceSupremeDensity_of_cover {k : ℕ} (C : Fin k → Set Space2)
    (hC_meas : ∀ i : Fin k, NullMeasurableSet (C i) volume)
    (hC_avoid : ∀ i : Fin k, IsUnitDistanceAvoiding (C i))
    (hC_cover : (⋃ i : Fin k, C i) = Set.univ) :
    (1 : ℝ) ≤ (k : ℝ) * unitDistanceSupremeDensity := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  by_cases hk : k = 0
  · subst hk
    have hempty : (⋃ i : Fin 0, C i) = ∅ := by simp
    rw [hempty] at hC_cover
    exact False.elim (Set.notMem_empty (0 : Space2) (hC_cover ▸ Set.mem_univ 0))
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let δ : ℝ := ε / (k : ℝ)
    have hδ_pos : 0 < δ := div_pos hε hk_pos
    have hev_each : ∀ i : Fin k,
        ∀ᶠ L : ℝ in Filter.atTop, squareDensityAt (C i) L < unitDistanceSupremeDensity + δ := by
      intro i
      have hsup_lt : upperSquareDensity (C i) < unitDistanceSupremeDensity + δ :=
        lt_of_le_of_lt (upperSquareDensity_le_unitDistanceSupremeDensity (hC_meas i) (hC_avoid i))
          (lt_add_of_pos_right _ hδ_pos)
      exact Filter.eventually_lt_of_limsup_lt hsup_lt (isBoundedUnder_squareDensityAt (C i))
    have hev_all : ∀ᶠ L : ℝ in Filter.atTop,
        ∀ i : Fin k, squareDensityAt (C i) L < unitDistanceSupremeDensity + δ :=
      Filter.eventually_all.mpr hev_each
    rcases (hev_all.and (eventually_gt_atTop (0 : ℝ))).exists with ⟨L, hL_all, hL_pos⟩
    have hL2 : 0 < L ^ 2 := pow_pos hL_pos 2
    have hcover_sq : centeredSquare L ⊆ ⋃ i : Fin k, (C i ∩ centeredSquare L) := by
      intro x hx
      have hxu : x ∈ ⋃ i : Fin k, C i := hC_cover.symm ▸ Set.mem_univ x
      rcases Set.mem_iUnion.mp hxu with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨i, hi, hx⟩
    have hvol_le : volume (centeredSquare L) ≤ ∑ i : Fin k, volume (C i ∩ centeredSquare L) :=
      (measure_mono hcover_sq).trans (measure_iUnion_fintype_le volume _)
    have hfin_each : ∀ i : Fin k, volume (C i ∩ centeredSquare L) ≠ ⊤ :=
      fun i => ((measure_mono inter_subset_right).trans_lt (volume_centeredSquare_lt_top L)).ne
    have hsum_ne_top : (∑ i : Fin k, volume (C i ∩ centeredSquare L)) ≠ ⊤ :=
      (ENNReal.sum_lt_top.mpr fun i _ => (hfin_each i).lt_top).ne
    have htoReal : (volume (centeredSquare L)).toReal ≤
        (∑ i : Fin k, volume (C i ∩ centeredSquare L)).toReal :=
      ENNReal.toReal_mono hsum_ne_top hvol_le
    rw [volume_centeredSquare hL_pos.le, ENNReal.toReal_ofReal hL2.le,
      ENNReal.toReal_sum fun i _ => hfin_each i] at htoReal
    have hdiv : (1 : ℝ) ≤ ∑ i : Fin k, squareDensityAt (C i) L := by
      have h1 : L ^ 2 / L ^ 2 ≤ (∑ i : Fin k, (volume (C i ∩ centeredSquare L)).toReal) / L ^ 2 :=
        div_le_div_of_nonneg_right htoReal hL2.le
      rw [div_self hL2.ne', Finset.sum_div] at h1
      exact h1
    have hsum_lt : (∑ i : Fin k, squareDensityAt (C i) L) ≤
        ∑ _i : Fin k, (unitDistanceSupremeDensity + δ) :=
      Finset.sum_le_sum fun i _ => (hL_all i).le
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
    have hmul_eq : (k : ℝ) * (unitDistanceSupremeDensity + δ) =
        (k : ℝ) * unitDistanceSupremeDensity + ε := by
      dsimp only [δ]
      rw [mul_add, mul_div_cancel₀ _ hk_pos.ne']
    linarith

/-- If `unitDistanceSupremeDensity < 1 / (m : ℝ)`, every measurable unit-distance-avoiding cover of
`ℝ²` requires at least `m + 1` colors. -/
theorem measurable_unitDistanceAvoiding_cover_succ_le_of_lt_inv {m k : ℕ} (hm : 0 < m)
    (hbound : unitDistanceSupremeDensity < 1 / (m : ℝ))
    (C : Fin k → Set Space2)
    (hC_meas : ∀ i : Fin k, NullMeasurableSet (C i) volume)
    (hC_avoid : ∀ i : Fin k, IsUnitDistanceAvoiding (C i))
    (hC_cover : (⋃ i : Fin k, C i) = Set.univ) :
    m + 1 ≤ k := by
  have h1 := one_le_card_mul_unitDistanceSupremeDensity_of_cover C hC_meas hC_avoid hC_cover
  by_contra hlt
  push Not at hlt
  have hk_le : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hlt
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hkm : (k : ℝ) * unitDistanceSupremeDensity ≤ (m : ℝ) * unitDistanceSupremeDensity :=
    mul_le_mul_of_nonneg_right hk_le unitDistanceSupremeDensity_nonneg
  have hlt1 : (m : ℝ) * unitDistanceSupremeDensity < 1 := by
    have := mul_lt_mul_of_pos_left hbound hm_pos
    rwa [mul_one_div_cancel hm_pos.ne'] at this
  linarith

/-- A compact-set area bound extends to intersections of a Lebesgue-measurable
unit-distance-avoiding set with each centered square. -/
theorem volume_inter_centeredSquare_le_of_compact_volume_bound {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space2},
      IsCompact K → K ⊆ centeredSquare L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 2)
    {A : Set Space2} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A)
    {L : ℝ} (hL : 0 < L) :
    (volume (A ∩ centeredSquare L)).toReal ≤ B * (L + 2) ^ 2 := by
  obtain ⟨A₀, hA₀_sub, hA₀_meas, hA₀_ae⟩ := hA_meas.exists_measurable_subset_ae_eq
  have hvol_eq : volume (A₀ ∩ centeredSquare L) = volume (A ∩ centeredSquare L) :=
    measure_congr (ae_eq_set_inter hA₀_ae (ae_eq_refl _))
  rw [← hvol_eq]
  let AL : Set Space2 := A₀ ∩ centeredSquare L
  have hAL_meas : MeasurableSet AL := hA₀_meas.inter (measurableSet_centeredSquare L)
  have hAL_lt_top : volume AL < ⊤ :=
    (measure_mono inter_subset_right).trans_lt (volume_centeredSquare_lt_top L)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hδ_ne : ENNReal.ofReal δ ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, not_le.mpr hδ]
  obtain ⟨K, hK_sub, hK_comp, hK_lt⟩ :=
    hAL_meas.exists_isCompact_lt_add hAL_lt_top.ne hδ_ne
  have hK_lt_top : volume K < ⊤ := (measure_mono hK_sub).trans_lt hAL_lt_top
  have hK_avoid : IsUnitDistanceAvoiding K :=
    hA_avoid.mono ((hK_sub.trans inter_subset_left).trans hA₀_sub)
  have hK_sq : K ⊆ centeredSquare L := hK_sub.trans inter_subset_right
  have hK_vol : (volume K).toReal ≤ B * (L + 2) ^ 2 :=
    hK_bound hL hK_comp hK_sq hK_avoid
  have hsum_ne_top : volume K + ENNReal.ofReal δ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hK_lt_top.ne, ENNReal.ofReal_ne_top⟩
  have hAL_le : (volume AL).toReal ≤ (volume K + ENNReal.ofReal δ).toReal :=
    ENNReal.toReal_mono hsum_ne_top hK_lt.le
  rw [ENNReal.toReal_add hK_lt_top.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hδ.le] at hAL_le
  linarith

/-- **Compact Periodized Reduction for Centered-Square Upper Density in `ℝ²`**:
If every compact unit-distance-avoiding subset `K ⊆ centeredSquare L` (`L > 0`) has Lebesgue area
at most `B * (L + 2)²`, then every Lebesgue-measurable unit-distance-avoiding set `A ⊆ ℝ²`
satisfies `upperSquareDensity A ≤ B`. -/
theorem upperSquareDensity_le_of_compact_volume_bound {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space2},
      IsCompact K → K ⊆ centeredSquare L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 2)
    {A : Set Space2} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperSquareDensity A ≤ B := by
  have htend : Tendsto (fun L : ℝ => B * (1 + 2 / L) ^ 2) Filter.atTop (nhds B) := by
    have hdiv : Tendsto (fun L : ℝ => (2 : ℝ) / L) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h1 : Tendsto (fun L : ℝ => (1 : ℝ) + 2 / L) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hdiv
    rw [add_zero] at h1
    have hpow : Tendsto (fun L : ℝ => (1 + 2 / L) ^ 2) Filter.atTop (nhds ((1 : ℝ) ^ 2)) :=
      h1.pow 2
    have hmul : Tendsto (fun L : ℝ => B * (1 + 2 / L) ^ 2) Filter.atTop (nhds (B * 1 ^ 2)) :=
      tendsto_const_nhds.mul hpow
    simpa using hmul
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev_lt : ∀ᶠ L : ℝ in Filter.atTop, B * (1 + 2 / L) ^ 2 < B + ε :=
    htend.eventually (gt_mem_nhds (by linarith))
  have hev : ∀ᶠ L : ℝ in Filter.atTop, squareDensityAt A L ≤ B + ε := by
    filter_upwards [hev_lt, eventually_gt_atTop (0 : ℝ)] with L hL_lt hL_pos
    have hL2 : 0 < L ^ 2 := pow_pos hL_pos 2
    have hdens : squareDensityAt A L ≤ B * (L + 2) ^ 2 / L ^ 2 := by
      unfold squareDensityAt
      exact div_le_div_of_nonneg_right
        (volume_inter_centeredSquare_le_of_compact_volume_bound hK_bound hA_meas hA_avoid hL_pos)
        hL2.le
    have hrat : B * (L + 2) ^ 2 / L ^ 2 = B * (1 + 2 / L) ^ 2 := by
      have hne : L ≠ 0 := hL_pos.ne'
      field_simp [hne]
    linarith
  exact Filter.limsup_le_of_le (isCoboundedUnder_squareDensityAt A) hev

/-- **Supreme Density Reduction to Compact Subsets in `ℝ²`**:
If every compact unit-distance-avoiding subset `K ⊆ centeredSquare L` (`L > 0`) has Lebesgue area
at most `B * (L + 2)²`, then `unitDistanceSupremeDensity ≤ B`. -/
theorem unitDistanceSupremeDensity_le_of_compact_volume_bound {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space2},
      IsCompact K → K ⊆ centeredSquare L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 2) :
    unitDistanceSupremeDensity ≤ B := by
  refine csSup_le nonempty_unitDistanceDensitySet ?_
  rintro d ⟨A, hA_meas, hA_avoid, rfl⟩
  exact upperSquareDensity_le_of_compact_volume_bound hK_bound hA_meas hA_avoid

end TruthMines.UnitDistanceDensity2D
