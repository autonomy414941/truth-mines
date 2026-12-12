import TruthMines.UnitDistanceDensity5D.HypermetricBarrier

/-!
# Certified Closed-Form Bessel-Extremal Density Bound, Measurable Chromatic Bound, and Minimax Optimality in `ℝ⁵`

This module assembles the unconditional five-dimensional unit-distance-avoiding upper density bounds,
the 24-color measurable chromatic number lower bound, and the exact minimax optimality theorems for
the radial-derivative and cut-augmented spectral duals in `ℝ⁵`:

* `unitDistanceSupremeDensity ≤ besselDualOpt` (`B₅* = 3 cos y₀ / (y₀² - 3 + (y₀² + 3) cos y₀)`),
* `unitDistanceSupremeDensity < 2111724251 / 50000000000` (`= 0.04223448502`),
* `unitDistanceSupremeDensity < 42234949 / 1000000000` (`= 0.042234949`, strictly improving
  James Davies, October 2026),
* `24 ≤ measurableChromaticNumber` (`χ_m(ℝ⁵) ≥ 24`) and `24 ≤ k` for every finite cover of `ℝ⁵`
  by `k` Lebesgue-measurable unit-distance-avoiding sets,
* `isLeast_radialDual_besselDualOpt` and `isLeast_generalCutDual_besselDualOpt`: `besselDualOpt`
  is the exact global minimum of both the radial-derivative spectral dual and any cut-augmented
  spectral dual whose cuts have nonnegative expectation under `dualCorrKernel` (including all
  arbitrary-arity `DNN` / `ϑ'` SDP cuts, integer hypermetric cuts of every arity,
  all 3-point avoiding `BQP₃` cuts, and all centered 5D regular-polytope spherical shells).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity5D

noncomputable section

open MeasureTheory Set

/-- Realization of `extremalProfile` as an instance of `dualProfile` with `(c5, c3, cCos) =
(1 + B₅*, -3 B₅*, B₅*)` and empty cut list `[]`. -/
theorem extremalProfile_eq_dualProfile (t : ℝ) :
    extremalProfile t =
      dualProfile besselDualOpt (1 + besselDualOpt) (-3 * besselDualOpt) besselDualOpt [] t := by
  unfold extremalProfile dualProfile
  simp only [List.map_nil, List.sum_nil, sub_zero]
  ring

/-- **Compact Unit-Distance-Avoiding Set Volume Bound in `ℝ⁵` (`B₅* · (L + 2)⁵`)**:
Every compact unit-distance-avoiding set `K ⊆ [-L / 2, L / 2]⁵` (`L > 0`) satisfies
`(volume K).toReal ≤ besselDualOpt * (L + 2) ^ 5`. -/
theorem compact_volume_le_besselDualOpt {L : ℝ} (hL : 0 < L) {K : Set Space5}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L) (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ besselDualOpt * (L + 2) ^ 5 :=
  compact_volume_le_of_dualProfile besselDualOpt_pos.le
    (1 + besselDualOpt) (-3 * besselDualOpt) besselDualOpt []
    (by rw [← extremalProfile_eq_dualProfile, extremalProfile_zero])
    (fun t ht => by rw [← extremalProfile_eq_dualProfile]; exact extremalProfile_nonneg ht.le)
    hL hK_comp hK_cube hK_avoid

/-- **Closed-Form Bessel-Extremal Upper Density Bound for Measurable Sets in `ℝ⁵`**:
Every Lebesgue-measurable unit-distance-avoiding subset `A ⊆ ℝ⁵` has centered-cube upper density
at most `besselDualOpt` (`B₅* ≈ 0.0422344850146194`). -/
theorem upperCubeDensity_le_besselDualOpt {A : Set Space5}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ besselDualOpt :=
  upperCubeDensity_le_of_dualProfile besselDualOpt_pos.le
    (1 + besselDualOpt) (-3 * besselDualOpt) besselDualOpt []
    (by rw [← extremalProfile_eq_dualProfile, extremalProfile_zero])
    (fun t ht => by rw [← extremalProfile_eq_dualProfile]; exact extremalProfile_nonneg ht.le)
    hA_meas hA_avoid

/-- **Closed-Form Bessel-Extremal Supreme Density Bound (`m₁(ℝ⁵) ≤ B₅*`)**:
The supreme centered-cube upper density `unitDistanceSupremeDensity` of Lebesgue-measurable
unit-distance-avoiding sets in `ℝ⁵` is at most `besselDualOpt`. -/
theorem unitDistanceSupremeDensity_le_besselDualOpt :
    unitDistanceSupremeDensity ≤ besselDualOpt :=
  unitDistanceSupremeDensity_le_of_dualProfile besselDualOpt_pos.le
    (1 + besselDualOpt) (-3 * besselDualOpt) besselDualOpt []
    (by rw [← extremalProfile_eq_dualProfile, extremalProfile_zero])
    (fun t ht => by rw [← extremalProfile_eq_dualProfile]; exact extremalProfile_nonneg ht.le)

/-- **Exact Minimax Optimality of the 5D Radial-Derivative Spectral Dual**:
`besselDualOpt` is the exact minimum objective value achieved by any radial-derivative dual
certificate `(B, c5, c3, cCos)` in `ℝ⁵`. -/
theorem isLeast_radialDual_besselDualOpt :
    IsLeast
      {B : ℝ | ∃ c5 c3 cCos : ℝ,
        1 ≤ dualProfile B c5 c3 cCos [] 0 ∧
        ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c5 c3 cCos [] t}
      besselDualOpt := by
  refine ⟨⟨1 + besselDualOpt, -3 * besselDualOpt, besselDualOpt, ?_, ?_⟩, ?_⟩
  · rw [← extremalProfile_eq_dualProfile, extremalProfile_zero]
  · intro t ht
    rw [← extremalProfile_eq_dualProfile]
    exact extremalProfile_nonneg ht.le
  · rintro B ⟨c5, c3, cCos, h0, hpos⟩
    exact radialDual_ge_besselDualOpt h0 hpos

/-- **Exact Minimax Optimality of the Cut-Augmented 5D Spectral Dual**:
`besselDualOpt` remains the exact minimum objective value across all finite cut-augmented spectral
dual profiles whose cuts have nonnegative expectation under `dualCorrKernel`. -/
theorem isLeast_generalCutDual_besselDualOpt :
    IsLeast
      {B : ℝ | ∃ (c5 c3 cCos : ℝ) (cuts : List AvoidingCut5D),
        (∀ C ∈ cuts, 0 ≤ C.dualExpectation) ∧
        1 ≤ B + c5 + c3 + cCos - (cuts.map fun C => C.weight * C.response 0).sum ∧
        ∀ t : ℝ, 0 < t →
          0 ≤ B + c5 * omega5 t + c3 * Real.sinc t + cCos * Real.cos t -
            (cuts.map fun C => C.weight * C.response t).sum}
      besselDualOpt := by
  refine ⟨⟨1 + besselDualOpt, -3 * besselDualOpt, besselDualOpt, [], ?_, ?_, ?_⟩, ?_⟩
  · intro _ hmem; cases hmem
  · simp only [List.map_nil, List.sum_nil, sub_zero]
    have h := extremalProfile_zero
    unfold extremalProfile at h
    simp only [omega5_zero, Real.sinc_zero, Real.cos_zero] at h
    linarith
  · intro t ht
    simp only [List.map_nil, List.sum_nil, sub_zero]
    have h := extremalProfile_nonneg ht.le
    unfold extremalProfile at h
    linarith
  · rintro B ⟨c5, c3, cCos, cuts, hcuts, h0, hpos⟩
    exact generalCutDual_ge_besselDualOpt cuts hcuts h0 hpos

/-- **Exact minimum with arbitrary integer hypermetric cuts.**
The cut condition specifies only their form. Arity, locations, integer coefficients
and nonnegative multipliers can be chosen independently for each cut. -/
theorem isLeast_integerHypermetricDual_besselDualOpt :
    IsLeast
      {B : ℝ | ∃ (c5 c3 cCos : ℝ) (cuts : List AvoidingCut5D),
        (∀ C ∈ cuts, ∃ (m : ℕ) (pts : Fin m → Space5) (b : Fin m → ℤ)
          (w : ℝ) (hw : 0 ≤ w), C = hypermetricCut5D pts b hw) ∧
        1 ≤ B + c5 + c3 + cCos - (cuts.map fun C => C.weight * C.response 0).sum ∧
        ∀ t : ℝ, 0 < t →
          0 ≤ B + c5 * omega5 t + c3 * Real.sinc t + cCos * Real.cos t -
            (cuts.map fun C => C.weight * C.response t).sum}
      besselDualOpt := by
  constructor
  · obtain ⟨c5, c3, cCos, h0, hpos⟩ := isLeast_radialDual_besselDualOpt.1
    refine ⟨c5, c3, cCos, [], by simp, ?_, ?_⟩
    · simpa [dualProfile, omega5_zero] using h0
    · simpa [dualProfile] using hpos
  · rintro B ⟨c5, c3, cCos, cuts, hcuts, h0, hpos⟩
    refine generalCutDual_ge_besselDualOpt cuts ?_ h0 hpos
    intro C hC
    obtain ⟨m, pts, b, w, hw, rfl⟩ := hcuts C hC
    exact hypermetricCut5D_dualExpectation_nonneg pts b hw

/-- **Strict 11-Digit Rational Upper Bound for Measurable Sets (`2111724251 / 50000000000`)**:
Every Lebesgue-measurable unit-distance-avoiding set `A ⊆ ℝ⁵` satisfies
`upperCubeDensity A < 2111724251 / 50000000000` (`= 0.04223448502`). -/
theorem upperCubeDensity_lt_2111724251_div_50000000000 {A : Set Space5}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A < 2111724251 / 50000000000 :=
  (upperCubeDensity_le_besselDualOpt hA_meas hA_avoid).trans_lt besselDualOpt_lt_rat

/-- **11-Digit Rational Upper Bound for Measurable Sets (`2111724251 / 50000000000`)**:
Every Lebesgue-measurable unit-distance-avoiding set `A ⊆ ℝ⁵` satisfies
`upperCubeDensity A ≤ 2111724251 / 50000000000`. -/
theorem upperCubeDensity_le_2111724251_div_50000000000 {A : Set Space5}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ 2111724251 / 50000000000 :=
  (upperCubeDensity_lt_2111724251_div_50000000000 hA_meas hA_avoid).le

/-- **Strict 11-Digit Rational Supreme Density Bound (`m₁(ℝ⁵) < 2111724251 / 50000000000`)**:
The supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in `ℝ⁵`
is strictly below `2111724251 / 50000000000` (`= 0.04223448502`). -/
theorem unitDistanceSupremeDensity_lt_2111724251_div_50000000000 :
    unitDistanceSupremeDensity < 2111724251 / 50000000000 :=
  unitDistanceSupremeDensity_le_besselDualOpt.trans_lt besselDualOpt_lt_rat

/-- **11-Digit Rational Supreme Density Bound (`m₁(ℝ⁵) ≤ 2111724251 / 50000000000`)**:
The supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in `ℝ⁵`
is at most `2111724251 / 50000000000`. -/
theorem unitDistanceSupremeDensity_le_2111724251_div_50000000000 :
    unitDistanceSupremeDensity ≤ 2111724251 / 50000000000 :=
  unitDistanceSupremeDensity_lt_2111724251_div_50000000000.le

/-- **Strict Improvement over Davies's October 2026 Bound (`m₁(ℝ⁵) < 42234949 / 1000000000`)**:
Strictly improves James Davies's bound `m₁(ℝ⁵) ≤ 0.042234949` (`arXiv:2610.12301`). -/
theorem unitDistanceSupremeDensity_lt_davies :
    unitDistanceSupremeDensity < 42234949 / 1000000000 :=
  unitDistanceSupremeDensity_lt_2111724251_div_50000000000.trans (by norm_num)

/-- Strict 23-coloring density threshold `m₁(ℝ⁵) < 1 / 23`. -/
theorem unitDistanceSupremeDensity_lt_one_div_twentyThree :
    unitDistanceSupremeDensity < 1 / 23 :=
  unitDistanceSupremeDensity_lt_2111724251_div_50000000000.trans (by norm_num)

/-- **Obstruction to `< 24`-Color Measurable Unit-Distance Colorings of `ℝ⁵`**:
No proper Lebesgue-measurable `k`-coloring of `ℝ⁵` exists for any `k < 24`. -/
theorem not_exists_measurableUnitDistanceColoring_of_lt_twentyFour {k : ℕ} (hk : k < 24) :
    ¬ ∃ c : Space5 → Fin k, IsMeasurableUnitDistanceColoring k c := by
  refine not_exists_measurable_coloring_of_lt
    unitDistanceSupremeDensity_le_2111724251_div_50000000000 ?_
  have hk_le : (k : ℝ) ≤ 23 := by exact_mod_cast (by omega : k ≤ 23)
  calc (k : ℝ) * (2111724251 / 50000000000)
    _ ≤ 23 * (2111724251 / 50000000000) := by nlinarith
    _ < 1 := by norm_num

/-- **Unconditional 24-Color Measurable Chromatic Number Bound (`χ_m(ℝ⁵) ≥ 24`)**:
The measurable chromatic number of five-dimensional Euclidean space is at least `24`. -/
theorem twentyFour_le_measurableChromaticNumber :
    24 ≤ measurableChromaticNumber :=
  measurableChromaticNumber_ge_of_supreme_le (m := 23)
    unitDistanceSupremeDensity_le_2111724251_div_50000000000 (by norm_num) (by norm_num)

/-- **24-Set Lower Bound for Measurable Unit-Distance-Avoiding Covers of `ℝ⁵`**:
Every finite cover `⋃ i : Fin k, C i = ℝ⁵` of five-dimensional Euclidean space by
Lebesgue-measurable unit-distance-avoiding sets requires at least `24` sets (`24 ≤ k`). -/
theorem measurable_unitDistanceAvoiding_cover_twentyFour_le {k : ℕ} (C : Fin k → Set Space5)
    (hC_meas : ∀ i : Fin k, NullMeasurableSet (C i) volume)
    (hC_avoid : ∀ i : Fin k, IsUnitDistanceAvoiding (C i))
    (hC_cover : (⋃ i : Fin k, C i) = Set.univ) :
    24 ≤ k := by
  classical
  have hex : ∀ x : Space5, ∃ n : ℕ, ∃ h : n < k, x ∈ C ⟨n, h⟩ := by
    intro x
    have hx_univ : x ∈ ⋃ i : Fin k, C i := by rw [hC_cover]; trivial
    rcases Set.mem_iUnion.mp hx_univ with ⟨i, hxi⟩
    exact ⟨i.1, i.2, hxi⟩
  let c : Space5 → Fin k := fun x => ⟨Nat.find (hex x), (Nat.find_spec (hex x)).1⟩
  have hpre : ∀ i : Fin k,
      c ⁻¹' {i} = C i \ ⋃ j ∈ Finset.univ.filter (fun j : Fin k => j < i), C j := by
    intro i
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_iUnion, exists_prop, not_exists, not_and]
    constructor
    · intro hcx
      have hfind_eq : Nat.find (hex x) = i.1 := congr_arg Fin.val hcx
      refine ⟨?_, ?_⟩
      · have hspec := (Nat.find_spec (hex x)).2
        have hfin_eq : (⟨Nat.find (hex x), (Nat.find_spec (hex x)).1⟩ : Fin k) = i :=
          Fin.ext hfind_eq
        rwa [hfin_eq] at hspec
      · intro j hj hxj
        have hj_lt : j.1 < Nat.find (hex x) := by rw [hfind_eq]; exact hj
        exact Nat.find_min (hex x) hj_lt ⟨j.2, hxj⟩
    · rintro ⟨hxi, hmin⟩
      apply Fin.ext
      dsimp [c]
      have hle : Nat.find (hex x) ≤ i.1 := Nat.find_le ⟨i.2, hxi⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exfalso
        let j : Fin k := ⟨Nat.find (hex x), (Nat.find_spec (hex x)).1⟩
        exact hmin j hlt (Nat.find_spec (hex x)).2
      · exact heq
  have hc : IsMeasurableUnitDistanceColoring k c := by
    refine ⟨fun i => ?_, fun x y hdist heq => ?_⟩
    · rw [hpre i]
      refine (hC_meas i).diff ?_
      exact NullMeasurableSet.biUnion (Finset.countable_toSet _) fun j _ => hC_meas j
    · have hx_in : x ∈ C (c x) := (Nat.find_spec (hex x)).2
      have hy_in : y ∈ C (c x) := by
        have hy_cy : y ∈ C (c y) := (Nat.find_spec (hex y)).2
        rwa [← heq] at hy_cy
      exact hC_avoid (c x) hx_in hy_in hdist
  exact card_ge_of_measurable_coloring hc
    unitDistanceSupremeDensity_le_2111724251_div_50000000000 (by norm_num) (by norm_num)

end

end TruthMines.UnitDistanceDensity5D
