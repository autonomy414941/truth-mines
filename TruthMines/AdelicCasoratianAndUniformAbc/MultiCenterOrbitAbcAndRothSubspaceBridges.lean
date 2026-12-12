import Mathlib.FieldTheory.SplittingField.Construction
import TruthMines.AdelicCasoratianAndUniformAbc.CasoratianMultiCenterFiltration
import TruthMines.AdelicCasoratianAndUniformAbc.GeneralizedWronskianSubspaceFiltration
import TruthMines.NumberFieldSubexponentialAbc.SubexponentialBound

/-!
# Three-Cusp Orbit Casoratian Contraction and Galois-Splitting `EffectiveSubspace → EffectiveRoth`

This module completes the unifying Diophantine bridge connecting Levent Alpöge's
`AbcInequality.lean`, `EffectiveSubspace.lean`, and `EffectiveRoth.lean`:

1. **Simultaneous Three-Cusp `S₃`-Orbit Adelic Proximity Partition and Casoratian Contraction
   (`extract_sThreeOrbit_simultaneous_proximity`,
   `sThreeOrbit_three_cusp_casoratian_height_contraction`)**:
   - Maps `x ∈ K \ {0, 1}` along the source triple `u = ![x⁻¹, (1 - x)⁻¹, x]` whose images under
     `abcInvolution` are the three distinct `S₃`-orbit centers
     `sThreeOrbitCenters x = ![(1 - x)⁻¹, x⁻¹, x / (x - 1)]`.
   - Proves that the three finite-place cusp regimes `{v | v x < 1}`, `{v | v (1 - x) < 1}`, and
     `{v | 1 < v x}` form an **exact pairwise-disjoint partition** of `abcFinSupport x`, while the
     three archimedean proximity regimes `8 < w (u j)` also have pairwise-disjoint supports.
   - Consequently, simultaneous three-cusp proximity extraction captures **three times** the
     logarithmic height `(2 * Height.logHeight₁ x + Height.logHeight₁ (1 - x)) / d ≥
     (3 * Height.logHeight₁ x - [K : ℚ] * log 2) / d` while paying **only once** (`1 × [K : ℚ] * W`,
     not `3 ×`) for radical integer-division rounding across `abcFinSupport x`.
   - Feeding this disjoint three-cusp partition into
     `casoratian_placeDependent_adelic_determinant_bound` (for generic `x ∉ {0, 1, -1}` with
     `2 * x ≠ 1`, `x ^ 2 - x + 1 ≠ 0`, and auxiliary `S₃`-orbit multiplier/proximity data)
     contracts all three `{0, 1, ∞}` cusps inside a single non-singular multi-center Casoratian
     determinant, amortizing both the `1 × [K : ℚ] * W` radical loss and the shared `AIndex m q`
     polynomial base block `(m + 1) * 2 ^ m` across `3 * Height.logHeight₁ x`.

2. **Galois-Splitting Multi-Conjugate Escape: `EffectiveSubspaceStatement → EffectiveRoth`
   (`splittingField_multiConjugate_subspace_leftHandSide`,
   `effectiveSubspace_implies_effective_roth_splittingField`,
   `galois_splitting_subspace_vs_roth_threshold_gap`)**:
   - Escapes the single-conjugate `[K : ℚ]` rational-exponent collapse proved in
     `MultiCenterPadeDeterminantBarriers.baseField_subspace_rational_exponent_collapse` by lifting
     `f : ℤ[X]` (`2 ≤ f.natDegree`) to its Galois splitting field
     `E = (f.map (Int.castRingHom ℚ)).SplittingField` and equipping every infinite place
     `w : InfinitePlace E` with the specific Galois root `r_w ∈ E` satisfying
     `w.embedding r_w = (α : ℂ)`.
   - Proves the exact `[E : ℚ]`-power Subspace product identity
     `leftHandSide L ∅ fI fF ![(p : E), (q : E)] =
       ((q : ℝ) * |p - α * q| / (max |p| q) ^ 2) ^ [E : ℚ]`
     together with the Cauchy–Mahler cancellation bound
     `listHeight L ≤ Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)` and projective-hyperplane
     rigidity `affineHeight y = Real.log (max |p| q)` for every nonzero `y ⊥ ![p, q]`.
   - Deduces conditionally on the open `EffectiveSubspaceStatement` an explicit all-degree
     effective Roth inequality `(q : ℝ) ^ (-2 - 1 / (n + 1)) < |α - p / q|` for all reduced
     rationals `p / q` above the splitting-field threshold, and proves the explicit threshold
     formula comparison `(rothExplicitThreshold d n) ^ (d ^ 7) < singleBound 2 (d + 1) d (2 * n + 1)`
     specialized at degree `d ≥ 2`.
-/

set_option autoImplicit false

namespace TruthMines.AdelicCasoratianAndUniformAbc

open Polynomial
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.MultiCenterPadeDeterminantBarriers
open scoped Classical Finset BigOperators NumberField Matrix

/-! ## Section 1: Three-Cusp `S₃`-Orbit Simultaneous Adelic Proximity Partition and Casoratian Contraction -/

/-- Source triple `u = ![x⁻¹, (1 - x)⁻¹, x]` mapping under `abcInvolution` to
`sThreeOrbitCenters x = ![(1 - x)⁻¹, x⁻¹, x / (x - 1)]`, sending the `{0, 1, ∞}` proximity regimes
`v x < 1`, `v (1 - x) < 1`, and `1 < v x` respectively to `1 < v (u j)`. -/
noncomputable def sThreeSourceOrbit {K : Type*} [Field K] (x : K) : Fin 3 → K :=
  ![x⁻¹, (1 - x)⁻¹, x]

/-- Applying `abcInvolution` coordinatewise to `sThreeSourceOrbit x` yields `sThreeOrbitCenters x`. -/
lemma abcInvolution_sThreeSourceOrbit_eq {K : Type*} [Field K] {x : K}
    (hx_zero : x ≠ 0) (hx_one : x ≠ 1) (j : Fin 3) :
    abcInvolution (sThreeSourceOrbit x j) = sThreeOrbitCenters x j := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx_one.symm
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx_one
  fin_cases j
  · change abcInvolution (x⁻¹) = (1 - x)⁻¹
    unfold abcInvolution
    have hinv1 : x⁻¹ - 1 ≠ 0 := by
      intro h
      apply hx_one
      exact inv_eq_one.mp (sub_eq_zero.mp h)
    field_simp [hx_zero, h1x, hinv1]
  · change abcInvolution ((1 - x)⁻¹) = x⁻¹
    unfold abcInvolution
    have hinv1 : (1 - x)⁻¹ - 1 ≠ 0 := by
      intro h
      have h1 : 1 - x = 1 := inv_eq_one.mp (sub_eq_zero.mp h)
      exact hx_zero (by linear_combination -h1)
    field_simp [hx_zero, h1x, hinv1]
    ring
  · rfl

/-- Each coordinate of `sThreeSourceOrbit x` is nonzero and distinct from `1` when `x ∈ K \ {0, 1}`. -/
lemma sThreeSourceOrbit_ne_zero_and_ne_one {K : Type*} [Field K] {x : K}
    (hx_zero : x ≠ 0) (hx_one : x ≠ 1) (j : Fin 3) :
    sThreeSourceOrbit x j ≠ 0 ∧ sThreeSourceOrbit x j ≠ 1 := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx_one.symm
  fin_cases j
  · refine ⟨inv_ne_zero hx_zero, ?_⟩
    intro h
    exact hx_one (inv_eq_one.mp h)
  · refine ⟨inv_ne_zero h1x, ?_⟩
    intro h
    have h1 : 1 - x = 1 := inv_eq_one.mp h
    exact hx_zero (by linear_combination -h1)
  · exact ⟨hx_zero, hx_one⟩

/-- Exact finite-place `{0, 1, ∞}` trichotomy on `abcFinSupport x`:
for `x ∈ K \ {0, 1}` and any finite place `v`,
1. the three pole conditions `1 < v (sThreeSourceOrbit x j)` (`j = 0, 1, 2`, equivalent respectively
   to `v x < 1`, `v (1 - x) < 1`, and `1 < v x`) are **pairwise mutually exclusive**, and
2. `v ∈ abcFinSupport x hx_zero hx_one` holds if and only if `1 < v (sThreeSourceOrbit x j)` holds
   for some `j : Fin 3`, in which case `∑ j : Fin 3, Real.posLog (v (sThreeSourceOrbit x j)) =
   Real.posLog (v (sThreeSourceOrbit x j₀))` for that unique `j₀`. -/
lemma finitePlace_trichotomy_disjoint {K : Type*} [Field K] [NumberField K]
    {x : K} (hx_zero : x ≠ 0) (hx_one : x ≠ 1) (v : NumberField.FinitePlace K) :
    (∀ j₁ j₂ : Fin 3,
      (1 : ℝ) < v (sThreeSourceOrbit x j₁) →
      (1 : ℝ) < v (sThreeSourceOrbit x j₂) → j₁ = j₂) ∧
    (v ∈ abcFinSupport x hx_zero hx_one ↔
      ∃ j : Fin 3, (1 : ℝ) < v (sThreeSourceOrbit x j)) := by
  have hvx_pos : 0 < v x := NumberField.FinitePlace.pos_iff.mpr hx_zero
  have hv1x_pos : 0 < v (1 - x) :=
    NumberField.FinitePlace.pos_iff.mpr (sub_ne_zero.mpr hx_one.symm)
  have hv1 : v (1 : K) = 1 := map_one v
  -- Ultrametric consequences of v x < 1, v (1 - x) < 1, and 1 < v x
  have hlt_x : v x < 1 → v (1 - x) = 1 := by
    intro hlt
    have hle : v (1 - x) ≤ 1 := by
      have h := NumberField.FinitePlace.add_le v 1 (-x)
      rw [← sub_eq_add_neg, map_neg_eq_map, hv1] at h
      exact h.trans (max_le le_rfl hlt.le)
    have hge : 1 ≤ v (1 - x) := by
      have h := NumberField.FinitePlace.add_le v (1 - x) x
      rw [sub_add_cancel, hv1] at h
      rcases le_max_iff.mp h with h1 | h2
      · exact h1
      · linarith
    exact le_antisymm hle hge
  have hlt_1x : v (1 - x) < 1 → v x = 1 := by
    intro hlt
    have hle : v x ≤ 1 := by
      have h := NumberField.FinitePlace.add_le v 1 (-(1 - x))
      have heq : (1 : K) + -(1 - x) = x := by ring
      rw [heq, map_neg_eq_map, hv1] at h
      exact h.trans (max_le le_rfl hlt.le)
    have hge : 1 ≤ v x := by
      have h := NumberField.FinitePlace.add_le v (1 - x) x
      rw [sub_add_cancel, hv1] at h
      rcases le_max_iff.mp h with h1 | h2
      · linarith
      · exact h2
    exact le_antisymm hle hge
  have hgt_x : 1 < v x → v (1 - x) = v x := by
    intro hgt
    have hle : v (1 - x) ≤ v x := by
      have h := NumberField.FinitePlace.add_le v 1 (-x)
      rw [← sub_eq_add_neg, map_neg_eq_map, hv1] at h
      exact h.trans (max_le hgt.le le_rfl)
    have hge : v x ≤ v (1 - x) := by
      have h := NumberField.FinitePlace.add_le v (1 - x) (-1)
      have heq : (1 - x) + (-1 : K) = -x := by ring
      rw [heq, map_neg_eq_map, map_neg_eq_map, hv1] at h
      rcases le_max_iff.mp h with h1 | h2
      · exact h1
      · linarith
    exact le_antisymm hle hge
  have hj0_iff : (1 : ℝ) < v (sThreeSourceOrbit x 0) ↔ v x < 1 := by
    change (1 : ℝ) < v (x⁻¹) ↔ v x < 1
    rw [map_inv₀, one_lt_inv₀ hvx_pos]
  have hj1_iff : (1 : ℝ) < v (sThreeSourceOrbit x 1) ↔ v (1 - x) < 1 := by
    change (1 : ℝ) < v ((1 - x)⁻¹) ↔ v (1 - x) < 1
    rw [map_inv₀, one_lt_inv₀ hv1x_pos]
  have hj2_iff : (1 : ℝ) < v (sThreeSourceOrbit x 2) ↔ 1 < v x := Iff.rfl
  refine ⟨?_, ?_⟩
  · intro j₁ j₂ h1 h2
    fin_cases j₁ <;> fin_cases j₂
    · rfl
    · exfalso; have ha := hj0_iff.mp h1; have hb := hj1_iff.mp h2; have := hlt_x ha; linarith
    · exfalso; have ha := hj0_iff.mp h1; have hb := hj2_iff.mp h2; linarith
    · exfalso; have ha := hj1_iff.mp h1; have hb := hj0_iff.mp h2; have := hlt_1x ha; linarith
    · rfl
    · exfalso; have ha := hj1_iff.mp h1; have hb := hj2_iff.mp h2; have := hlt_1x ha; linarith
    · exfalso; have ha := hj2_iff.mp h1; have hb := hj0_iff.mp h2; linarith
    · exfalso; have ha := hj2_iff.mp h1; have hb := hj1_iff.mp h2; have := hgt_x ha; linarith
    · rfl
  · rw [mem_abcFinSupport_iff hx_zero hx_one]
    constructor
    · intro h
      by_cases hx_lt : v x < 1
      · exact ⟨0, hj0_iff.mpr hx_lt⟩
      · by_cases hx_gt : 1 < v x
        · exact ⟨2, hj2_iff.mpr hx_gt⟩
        · have hx_eq : v x = 1 := le_antisymm (not_lt.mp hx_gt) (not_lt.mp hx_lt)
          have h1x_ne : v (1 - x) ≠ 1 := h.resolve_left (by simp [hx_eq])
          have h1x_le : v (1 - x) ≤ 1 := by
            have htri := NumberField.FinitePlace.add_le v 1 (-x)
            rw [← sub_eq_add_neg, map_neg_eq_map, hv1, hx_eq, max_self] at htri
            exact htri
          exact ⟨1, hj1_iff.mpr (lt_of_le_of_ne h1x_le h1x_ne)⟩
    · rintro ⟨j, hj⟩
      fin_cases j
      · exact Or.inl (hj0_iff.mp hj).ne
      · exact Or.inr (hj1_iff.mp hj).ne
      · exact Or.inl (hj2_iff.mp hj).ne'

/-- Unpowered (`M = 1`) archimedean involution proximity: if `8 < w u` (`u ≠ 1`), then
`1 / 2 ≤ w (abcInvolution u)` and `w (abcInvolution u - 1) ≤ 8 / w u`. -/
lemma infinitePlace_involution_sub_one_le {K : Type*} [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K) {u : K} (hu_one : u ≠ 1) (hwu : (8 : ℝ) < w u) :
    1 / 2 ≤ w (abcInvolution u) ∧ w (abcInvolution u - 1) ≤ 8 / w u := by
  have h := infinitePlace_involution_pow_sub_one_le w hu_one (M := 1) le_rfl (by simpa using hwu)
  simpa using h

/-- Archimedean `{0, 1, ∞}` disjointness: at any infinite place `w : InfinitePlace K` and
`x ∈ K \ {0, 1}`, at most one `j : Fin 3` satisfies `8 < w (sThreeSourceOrbit x j)`. -/
lemma infinitePlace_sThreeSourceOrbit_disjoint {K : Type*} [Field K] [NumberField K]
    {x : K} (hx_zero : x ≠ 0) (hx_one : x ≠ 1) (w : NumberField.InfinitePlace K)
    (j₁ j₂ : Fin 3)
    (h1 : (8 : ℝ) < w (sThreeSourceOrbit x j₁))
    (h2 : (8 : ℝ) < w (sThreeSourceOrbit x j₂)) :
    j₁ = j₂ := by
  have hwx_pos : 0 < w x := NumberField.InfinitePlace.pos_iff.mpr hx_zero
  have hw1x_pos : 0 < w (1 - x) :=
    NumberField.InfinitePlace.pos_iff.mpr (sub_ne_zero.mpr hx_one.symm)
  have hw1 : w (1 : K) = 1 := map_one w
  have hj0 : (8 : ℝ) < w (sThreeSourceOrbit x 0) → w x < 1 / 8 := by
    intro h
    change (8 : ℝ) < w (x⁻¹) at h
    rw [map_inv₀] at h
    simpa only [one_div] using (lt_inv_comm₀ (by norm_num) hwx_pos).mp h
  have hj1 : (8 : ℝ) < w (sThreeSourceOrbit x 1) → w (1 - x) < 1 / 8 := by
    intro h
    change (8 : ℝ) < w ((1 - x)⁻¹) at h
    rw [map_inv₀] at h
    simpa only [one_div] using (lt_inv_comm₀ (by norm_num) hw1x_pos).mp h
  have htri_sum : (1 : ℝ) ≤ w x + w (1 - x) := by
    have h : w (x + (1 - x)) ≤ w x + w (1 - x) := w.val.add_le x (1 - x)
    rwa [add_sub_cancel, hw1] at h
  have htri_x : w x ≤ 1 + w (1 - x) := by
    have h : w (1 + -(1 - x)) ≤ w (1 : K) + w (-(1 - x)) := w.val.add_le 1 (-(1 - x))
    have heq : (1 : K) + -(1 - x) = x := by ring
    have hneg : w (-(1 - x)) = w (1 - x) := w.val.map_neg (1 - x)
    rwa [heq, hneg, hw1] at h
  fin_cases j₁ <;> fin_cases j₂
  · rfl
  · exfalso; have ha := hj0 h1; have hb := hj1 h2; linarith
  · exfalso; have ha := hj0 h1; change (8 : ℝ) < w x at h2; linarith
  · exfalso; have ha := hj1 h1; have hb := hj0 h2; linarith
  · rfl
  · exfalso; have ha := hj1 h1; change (8 : ℝ) < w x at h2; linarith
  · exfalso; change (8 : ℝ) < w x at h1; have hb := hj0 h2; linarith
  · exfalso; change (8 : ℝ) < w x at h1; have hb := hj1 h2; linarith
  · rfl

/-- **Simultaneous Three-Cusp `S₃`-Orbit Adelic Proximity Partition**:
For any `x ∈ K \ {0, 1}`, scale `d ≥ 1`, and radical bound `logarithmicRadical x ≤ W`, extracts
pairwise-disjoint active finite-place sets `T_fin : Fin 3 → Finset (FinitePlace K)`, a unified
local proximity radius `δ_fin : FinitePlace K → ℝ`, and non-negative archimedean proximity weights
`g_arch : Fin 3 → InfinitePlace K → ℝ` with pairwise-disjoint positive supports on
`z = sThreeOrbitCenters x = ![(1 - x)⁻¹, x⁻¹, x / (x - 1)]`, capturing
`(2 * Height.logHeight₁ x + Height.logHeight₁ (1 - x)) / d ≥
 (3 * Height.logHeight₁ x - [K : ℚ] * log 2) / d`
while losing only **one** copy (`1 × [K : ℚ] * W`, not `3 ×`) of the logarithmic radical to
integer-division rounding across `abcFinSupport x`. -/
theorem extract_sThreeOrbit_simultaneous_proximity {K : Type*} [Field K] [NumberField K]
    {x : K} (hx_zero : x ≠ 0) (hx_one : x ≠ 1)
    {W : ℝ} (hW_rad : logarithmicRadical x ≤ W)
    {d : ℕ} (hd : 1 ≤ d) :
    let z : Fin 3 → K := sThreeOrbitCenters x
    let n_K : ℝ := (Module.finrank ℚ K : ℝ)
    ∃ (T_fin : Fin 3 → Finset (NumberField.FinitePlace K))
      (δ_fin : NumberField.FinitePlace K → ℝ)
      (g_arch : Fin 3 → NumberField.InfinitePlace K → ℝ),
      let G_center : Fin 3 → ℝ := fun j =>
        (∑ v ∈ T_fin j, Real.log ((δ_fin v)⁻¹)) +
          ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch j w
      Pairwise (fun j₁ j₂ => Disjoint (T_fin j₁) (T_fin j₂)) ∧
      (∀ (j : Fin 3), ∀ v ∈ T_fin j, 0 < δ_fin v ∧ δ_fin v ≤ 1) ∧
      (∀ (j : Fin 3), ∀ v ∈ T_fin j,
        v (z j) = 1 ∧ ∀ q : ℕ, q ≤ d → v (z j - 1) ≤ (δ_fin v) ^ q) ∧
      (∀ (j : Fin 3) (w : NumberField.InfinitePlace K), 0 ≤ g_arch j w) ∧
      (∀ (w : NumberField.InfinitePlace K) (j₁ j₂ : Fin 3),
        0 < g_arch j₁ w → 0 < g_arch j₂ w → j₁ = j₂) ∧
      (∀ (j : Fin 3) (w : NumberField.InfinitePlace K), 0 < g_arch j w →
        1 / 2 ≤ w (z j) ∧
          ∀ q : ℕ, q ≤ d → w (z j - 1) ≤ Real.exp (-(q : ℝ) * g_arch j w)) ∧
      (2 * Height.logHeight₁ x + Height.logHeight₁ (1 - x)) / (d : ℝ) -
          n_K * W - 3 * n_K * Real.log 8 ≤ ∑ j : Fin 3, G_center j ∧
      (3 * Height.logHeight₁ x - n_K * Real.log 2) / (d : ℝ) -
          n_K * W - 3 * n_K * Real.log 8 ≤ ∑ j : Fin 3, G_center j ∧
      ∑ j : Fin 3, G_center j ≤
        (2 * Height.logHeight₁ x + Height.logHeight₁ (1 - x)) / (d : ℝ) := by
  classical
  intro z n_K
  let u : Fin 3 → K := sThreeSourceOrbit x
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hd)
  have hu_nz : ∀ j : Fin 3, u j ≠ 0 :=
    fun j => (sThreeSourceOrbit_ne_zero_and_ne_one hx_zero hx_one j).1
  have hu_n1 : ∀ j : Fin 3, u j ≠ 1 :=
    fun j => (sThreeSourceOrbit_ne_zero_and_ne_one hx_zero hx_one j).2
  -- 1. Fractional ideal valuation decomposition of u j = a_u j / b_u j for each j : Fin 3
  have hdiv_u : ∀ j : Fin 3, ∃ (a b : 𝓞 K), b ≠ 0 ∧ a ≠ 0 ∧ u j = (a : K) / (b : K) := by
    intro j
    obtain ⟨a, b, hb_mem, heq⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (u j)
    have hb_ne : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb_mem
    have hdiv : u j = (a : K) / (b : K) := by
      simpa [NumberField.RingOfIntegers.coe_eq_algebraMap] using heq.symm
    have ha_ne : a ≠ 0 := by
      intro ha0
      apply hu_nz j
      rw [hdiv, ha0]
      simp
    exact ⟨a, b, hb_ne, ha_ne, hdiv⟩
  choose a_u b_u hb_ne ha_ne hu_div using hdiv_u
  let m_a : Fin 3 → NumberField.FinitePlace K → ℕ :=
    fun j v => multiplicity v.maximalIdeal.asIdeal (Ideal.span {a_u j})
  let m_b : Fin 3 → NumberField.FinitePlace K → ℕ :=
    fun j v => multiplicity v.maximalIdeal.asIdeal (Ideal.span {b_u j})
  let k_v : Fin 3 → NumberField.FinitePlace K → ℕ := fun j v => m_b j v - m_a j v
  let e_j : Fin 3 → NumberField.FinitePlace K → ℕ := fun j v => (k_v j v) / d
  let T_fin : Fin 3 → Finset (NumberField.FinitePlace K) := fun j =>
    (abcFinSupport x hx_zero hx_one).filter fun v => (1 : ℝ) < v (u j) ∧ 1 ≤ e_j j v
  let e_fin : NumberField.FinitePlace K → ℕ := fun v =>
    ∑ j : Fin 3, if (1 : ℝ) < v (u j) then e_j j v else 0
  let δ_fin : NumberField.FinitePlace K → ℝ :=
    fun v => (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (e_fin v))⁻¹
  let g_arch : Fin 3 → NumberField.InfinitePlace K → ℝ :=
    fun j w => max 0 (Real.log (w (u j) / 8) / (d : ℝ))
  -- Exact valuation formula v (u j) = N(v) ^ (m_b j v - m_a j v)
  have hvu_zpow : ∀ (j : Fin 3) (v : NumberField.FinitePlace K),
      v (u j) = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ ((m_b j v : ℤ) - (m_a j v : ℤ)) := by
    intro j v
    have hma := NumberField.FinitePlace.apply_mul_absNorm_pow_eq_one v (ha_ne j)
    have hmb := NumberField.FinitePlace.apply_mul_absNorm_pow_eq_one v (hb_ne j)
    have hN_pos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast
        (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
    have hva : v (a_u j : K) =
        ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (-(m_a j v : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      apply mul_right_cancel₀ (pow_pos hN_pos (m_a j v)).ne'
      rw [inv_mul_cancel₀ (pow_pos hN_pos (m_a j v)).ne']
      exact hma
    have hvb : v (b_u j : K) =
        ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (-(m_b j v : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      apply mul_right_cancel₀ (pow_pos hN_pos (m_b j v)).ne'
      rw [inv_mul_cancel₀ (pow_pos hN_pos (m_b j v)).ne']
      exact hmb
    rw [hu_div j, map_div₀, hva, hvb, ← zpow_sub₀ hN_pos.ne']
    congr 1
    ring
  have hvu_gt_iff : ∀ (j : Fin 3) (v : NumberField.FinitePlace K),
      (1 : ℝ) < v (u j) →
        v (u j) = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (k_v j v) ∧
        Real.posLog (v (u j)) =
          (k_v j v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    intro j v hvu
    have hN_gt1 : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    have hmb_gt : m_a j v < m_b j v := by
      by_contra hle
      have hnonpos : (m_b j v : ℤ) - (m_a j v : ℤ) ≤ 0 := by omega
      have hle1 : v (u j) ≤ 1 := by
        rw [hvu_zpow j v]
        exact zpow_le_one_of_nonpos₀ hN_gt1.le hnonpos
      linarith
    have hk_eq : ((m_b j v : ℤ) - (m_a j v : ℤ)) = (k_v j v : ℤ) := by
      dsimp only [k_v]
      omega
    have hv_pow : v (u j) = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (k_v j v) := by
      rw [hvu_zpow j v, hk_eq, zpow_natCast]
    refine ⟨hv_pow, ?_⟩
    rw [Real.posLog_eq_log_max_one (apply_nonneg v (u j)), max_eq_right hvu.le, hv_pow, Real.log_pow]
  -- Unified exponent collapses to e_j j v whenever 1 < v (u j)
  have he_fin_eq : ∀ (j : Fin 3) (v : NumberField.FinitePlace K),
      (1 : ℝ) < v (u j) → e_fin v = e_j j v := by
    intro j v hvu
    dsimp only [e_fin]
    rw [Finset.sum_eq_single j]
    · simp only [hvu, ↓reduceIte]
    · intro j' _ hne
      have hnot : ¬ ((1 : ℝ) < v (u j')) := fun h' =>
        hne ((finitePlace_trichotomy_disjoint hx_zero hx_one v).1 j' j h' hvu)
      simp only [hnot, ↓reduceIte]
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot
  have hT_disj : Pairwise fun j₁ j₂ => Disjoint (T_fin j₁) (T_fin j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hne ((finitePlace_trichotomy_disjoint hx_zero hx_one v).1 j₁ j₂
      (Finset.mem_filter.mp hv1).2.1 (Finset.mem_filter.mp hv2).2.1)
  have hg_pos_iff : ∀ (j : Fin 3) (w : NumberField.InfinitePlace K),
      0 < g_arch j w →
        g_arch j w = Real.log (w (u j) / 8) / (d : ℝ) ∧ (8 : ℝ) < w (u j) := by
    intro j w hgw
    have hlog_pos : 0 < Real.log (w (u j) / 8) / (d : ℝ) := by
      dsimp only [g_arch] at hgw
      by_contra hle
      have hmax : max (0 : ℝ) (Real.log (w (u j) / 8) / (d : ℝ)) = 0 :=
        max_eq_left (not_lt.mp hle)
      linarith
    have hgw_eq : g_arch j w = Real.log (w (u j) / 8) / (d : ℝ) :=
      max_eq_right hlog_pos.le
    have hdiv_gt1 : 1 < w (u j) / 8 := by
      have hl : 0 < Real.log (w (u j) / 8) := (div_pos_iff_of_pos_right hd_pos).mp hlog_pos
      by_contra hle
      have hnn : 0 ≤ w (u j) / 8 := div_nonneg (apply_nonneg w (u j)) (by norm_num)
      exact not_le_of_gt hl (Real.log_nonpos hnn (not_lt.mp hle))
    exact ⟨hgw_eq, by linarith⟩
  let G_center : Fin 3 → ℝ := fun j =>
    (∑ v ∈ T_fin j, Real.log ((δ_fin v)⁻¹)) +
      ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch j w
  refine ⟨T_fin, δ_fin, g_arch, hT_disj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 0 < δ_fin v ∧ δ_fin v ≤ 1
    intro j v _
    have hN_gt1 : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    refine ⟨by dsimp only [δ_fin]; positivity, ?_⟩
    dsimp only [δ_fin]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hN_gt1.le)
  · -- Finite-place unit and q-adic proximity on z j = abcInvolution (u j)
    intro j v hv
    have hvu : (1 : ℝ) < v (u j) := (Finset.mem_filter.mp hv).2.1
    have hv1 : v (1 : K) = 1 := map_one v
    have hvu_le : v (u j) ≤ v (u j - 1) := by
      have h := NumberField.FinitePlace.add_le v (u j - 1) 1
      rw [sub_add_cancel, hv1] at h
      rcases le_max_iff.mp h with h1 | h2
      · exact h1
      · linarith
    have hvsub_le : v (u j - 1) ≤ v (u j) := by
      have h := NumberField.FinitePlace.add_le v (u j) (-1)
      rw [← sub_eq_add_neg, map_neg_eq_map, hv1] at h
      exact h.trans (max_eq_left hvu.le).le
    have hv_eq : v (u j - 1) = v (u j) := le_antisymm hvsub_le hvu_le
    have hz_eq : z j = abcInvolution (u j) :=
      (abcInvolution_sThreeSourceOrbit_eq hx_zero hx_one j).symm
    have hvz1 : v (z j) = 1 := by
      rw [hz_eq]
      dsimp only [abcInvolution]
      rw [map_div₀, hv_eq, div_self (zero_lt_one.trans hvu).ne']
    refine ⟨hvz1, ?_⟩
    intro q hqd
    have hvz_sub : v (z j - 1) =
        (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (k_v j v))⁻¹ := by
      rw [hz_eq, abcInvolution_sub_one (hu_n1 j), map_inv₀, hv_eq, (hvu_gt_iff j v hvu).1]
    have hqe_le : e_fin v * q ≤ k_v j v := by
      rw [he_fin_eq j v hvu]
      dsimp only [e_j]
      calc
        (k_v j v / d) * q ≤ (k_v j v / d) * d := Nat.mul_le_mul_left _ hqd
        _ = d * (k_v j v / d) := mul_comm _ _
        _ ≤ k_v j v := Nat.mul_div_le (k_v j v) d
    have hN_gt1 : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    calc
      v (z j - 1) = (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (k_v j v))⁻¹ := hvz_sub
      _ ≤ (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (e_fin v * q))⁻¹ := by
          rw [inv_le_inv₀ (by positivity) (by positivity)]
          exact pow_le_pow_right₀ hN_gt1.le hqe_le
      _ = (δ_fin v) ^ q := by
          dsimp only [δ_fin]
          rw [pow_mul, inv_pow]
  · intro j w
    exact le_max_left 0 _
  · -- Archimedean support disjointness
    intro w j₁ j₂ h1 h2
    exact infinitePlace_sThreeSourceOrbit_disjoint hx_zero hx_one w j₁ j₂
      (hg_pos_iff j₁ w h1).2 (hg_pos_iff j₂ w h2).2
  · -- Active archimedean proximity on z j = abcInvolution (u j)
    intro j w hgw
    obtain ⟨hgw_eq, hwu_gt⟩ := hg_pos_iff j w hgw
    have hz_eq : z j = abcInvolution (u j) :=
      (abcInvolution_sThreeSourceOrbit_eq hx_zero hx_one j).symm
    obtain ⟨hw_half, hw_sub⟩ := infinitePlace_involution_sub_one_le w (hu_n1 j) hwu_gt
    rw [← hz_eq] at hw_half hw_sub
    refine ⟨hw_half, ?_⟩
    intro q hqd
    have hexp_d : 8 / w (u j) = Real.exp (-(d : ℝ) * g_arch j w) := by
      rw [hgw_eq]
      have hmul : -(d : ℝ) * (Real.log (w (u j) / 8) / (d : ℝ)) =
          -Real.log (w (u j) / 8) := by
        field_simp [hd_pos.ne']
      rw [hmul, Real.exp_neg, Real.exp_log (by linarith), inv_div]
    calc
      w (z j - 1) ≤ 8 / w (u j) := hw_sub
      _ = Real.exp (-(d : ℝ) * g_arch j w) := hexp_d
      _ ≤ Real.exp (-(q : ℝ) * g_arch j w) := by
          apply Real.exp_le_exp.mpr
          have hq_le : (q : ℝ) ≤ (d : ℝ) := by exact_mod_cast hqd
          nlinarith [hgw.le]
  -- Shared height and sum decompositions for the final three bounds
  all_goals
    have hlog_δ : ∀ j : Fin 3,
        (∑ v ∈ T_fin j, Real.log ((δ_fin v)⁻¹)) =
          ∑ v ∈ T_fin j,
            (e_j j v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      intro j
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvu : (1 : ℝ) < v (u j) := (Finset.mem_filter.mp hv).2.1
      dsimp only [δ_fin]
      rw [inv_inv, Real.log_pow, he_fin_eq j v hvu]
    have hHu_sum :
        (∑ j : Fin 3, Height.logHeight₁ (u j)) =
          2 * Height.logHeight₁ x + Height.logHeight₁ (1 - x) := by
      rw [Fin.sum_univ_three]
      change Height.logHeight₁ (x⁻¹) + Height.logHeight₁ ((1 - x)⁻¹) + Height.logHeight₁ x = _
      rw [Height.logHeight₁_inv, Height.logHeight₁_inv]
      ring
    have hHu_each : ∀ j : Fin 3,
        Height.logHeight₁ (u j) =
          (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.posLog (w (u j))) +
            ∑ v ∈ abcFinSupport x hx_zero hx_one, Real.posLog (v (u j)) := by
      intro j
      rw [NumberField.logHeight₁_eq (u j)]
      congr 1
      refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
      rw [Function.mem_support] at hv
      have hgt1 : (1 : ℝ) < v (u j) := by
        by_contra hle
        apply hv
        rw [Real.posLog_eq_log_max_one (apply_nonneg v (u j)), max_eq_left (not_lt.mp hle),
          Real.log_one]
      exact Finset.mem_coe.mpr ((finitePlace_trichotomy_disjoint hx_zero hx_one v).2.mpr ⟨j, hgt1⟩)
  · -- Lower bound 1: (2 * h(x) + h(1 - x)) / d - n_K * W - 3 * n_K * log 8 ≤ ∑ j, G_center j
    -- 1a. Non-archimedean sum across all three cusps loses only 1 × n_K * W!
    have hfin_joint_low :
        (∑ j : Fin 3, ∑ v ∈ abcFinSupport x hx_zero hx_one, Real.posLog (v (u j))) / (d : ℝ) -
            n_K * W ≤
          ∑ j : Fin 3, ∑ v ∈ T_fin j, Real.log ((δ_fin v)⁻¹) := by
      have hrhs_swap :
          (∑ j : Fin 3, ∑ v ∈ T_fin j, Real.log ((δ_fin v)⁻¹)) =
            ∑ v ∈ abcFinSupport x hx_zero hx_one,
              ∑ j : Fin 3,
                (if v ∈ T_fin j then
                  (e_j j v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
                else 0) := by
        calc
          (∑ j : Fin 3, ∑ v ∈ T_fin j, Real.log ((δ_fin v)⁻¹))
            = ∑ j : Fin 3,
                ∑ v ∈ abcFinSupport x hx_zero hx_one,
                  (if v ∈ T_fin j then
                    (e_j j v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
                  else 0) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hlog_δ j, ← Finset.sum_filter]
              congr 1
              ext v
              simp only [Finset.mem_filter]
              exact ⟨fun hv => ⟨Finset.filter_subset _ _ hv, hv⟩, fun h => h.2⟩
          _ = _ := Finset.sum_comm
      rw [Finset.sum_comm (s := Finset.univ), Finset.sum_div, hrhs_swap]
      have hrad_le :
          (∑ v ∈ abcFinSupport x hx_zero hx_one,
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤ n_K * W := by
        rw [← finrank_mul_logarithmicRadical_eq hx_zero hx_one]
        exact mul_le_mul_of_nonneg_left hW_rad (finrank_rat_cast_pos K).le
      suffices hpt :
          ∀ v ∈ abcFinSupport x hx_zero hx_one,
            (∑ j : Fin 3, Real.posLog (v (u j))) / (d : ℝ) -
                Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
              ∑ j : Fin 3,
                (if v ∈ T_fin j then
                  (e_j j v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
                else 0) by
        have hsum_pt := Finset.sum_le_sum hpt
        rw [Finset.sum_sub_distrib] at hsum_pt
        linarith
      intro v hv
      obtain ⟨j₀, hj₀⟩ := (finitePlace_trichotomy_disjoint hx_zero hx_one v).2.mp hv
      have hsum_single :
          (∑ j : Fin 3, Real.posLog (v (u j))) = Real.posLog (v (u j₀)) := by
        rw [Finset.sum_eq_single j₀]
        · intro j _ hne
          have hle1 : v (u j) ≤ 1 := by
            by_contra hgt
            exact hne ((finitePlace_trichotomy_disjoint hx_zero hx_one v).1 j j₀
              (not_le.mp hgt) hj₀)
          rw [Real.posLog_eq_log_max_one (apply_nonneg v (u j)), max_eq_left hle1, Real.log_one]
        · intro hnot
          exact absurd (Finset.mem_univ j₀) hnot
      rw [hsum_single, (hvu_gt_iff j₀ v hj₀).2]
      have hlogN_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
        Real.log_nonneg (by
          exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
      have hnonneg_other : ∀ j : Fin 3,
          0 ≤ (if v ∈ T_fin j then
                (e_j j v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
              else 0) := by
        intro j
        split_ifs
        · positivity
        · exact le_rfl
      refine le_trans ?_
        (Finset.single_le_sum (fun j _ => hnonneg_other j) (Finset.mem_univ j₀))
      by_cases hvT : v ∈ T_fin j₀
      · simp only [hvT, ↓reduceIte]
        have hdiv_lt : (k_v j₀ v : ℝ) / (d : ℝ) - 1 ≤ (e_j j₀ v : ℝ) := by
          dsimp only [e_j]
          rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
          have hnat : k_v j₀ v < d * (k_v j₀ v / d + 1) := by
            have h1 := Nat.div_add_mod (k_v j₀ v) d
            have h2 := Nat.mod_lt (k_v j₀ v) (zero_lt_one.trans_le hd)
            nlinarith
          have hcast : (k_v j₀ v : ℝ) ≤ ((k_v j₀ v / d : ℕ) + 1) * (d : ℝ) := by
            have hc : (k_v j₀ v : ℝ) < (d : ℝ) * ((k_v j₀ v / d : ℕ) + 1) := by
              exact_mod_cast hnat
            linarith
          linarith
        have hm := mul_le_mul_of_nonneg_right hdiv_lt hlogN_nn
        have hrw :
            (k_v j₀ v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) / (d : ℝ) -
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) =
            ((k_v j₀ v : ℝ) / (d : ℝ) - 1) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
          ring
        rwa [hrw]
      · simp only [hvT, ↓reduceIte]
        have he0 : e_j j₀ v = 0 := by
          by_contra hne
          exact hvT (Finset.mem_filter.mpr ⟨hv, hj₀, Nat.one_le_iff_ne_zero.mpr hne⟩)
        have hk_lt : k_v j₀ v < d :=
          (Nat.div_eq_zero_iff.mp he0).resolve_left (by omega)
        have hk_le : (k_v j₀ v : ℝ) / (d : ℝ) ≤ 1 := by
          rw [div_le_one hd_pos]
          exact_mod_cast hk_lt.le
        have hm := mul_le_mul_of_nonneg_right hk_le hlogN_nn
        linarith [show
          (k_v j₀ v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) / (d : ℝ) =
          ((k_v j₀ v : ℝ) / (d : ℝ)) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) by
            ring]
    -- 1b. Archimedean lower bound per cusp j
    have harch_low : ∀ j : Fin 3,
        (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.posLog (w (u j))) / (d : ℝ) -
            n_K * Real.log 8 ≤
          ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch j w := by
      intro j
      have htot_w : (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ)) = n_K := by
        dsimp only [n_K]
        have hsum_nat : (∑ w : NumberField.InfinitePlace K, w.mult) = Module.finrank ℚ K := by
          rw [← NumberField.totalWeight_eq_sum_mult, NumberField.totalWeight_eq_finrank]
        exact_mod_cast hsum_nat
      have hlog8_nn : (0 : ℝ) ≤ Real.log 8 := Real.log_nonneg (by norm_num)
      suffices hpt : ∀ w : NumberField.InfinitePlace K,
          (w.mult : ℝ) * Real.posLog (w (u j)) / (d : ℝ) - (w.mult : ℝ) * Real.log 8 ≤
            (w.mult : ℝ) * g_arch j w by
        have hs := Finset.sum_le_sum (s := Finset.univ) fun w _ => hpt w
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, htot_w] at hs
        exact hs
      intro w
      have hwm_nn : (0 : ℝ) ≤ (w.mult : ℝ) := Nat.cast_nonneg w.mult
      have hwu_pos : 0 < w (u j) := NumberField.InfinitePlace.pos_iff.mpr (hu_nz j)
      have hsingle : Real.posLog (w (u j)) / (d : ℝ) - Real.log 8 ≤ g_arch j w := by
        dsimp only [g_arch]
        by_cases hwu1 : w (u j) ≤ 1
        · rw [Real.posLog_eq_log_max_one hwu_pos.le, max_eq_left hwu1, Real.log_one, zero_div,
            zero_sub]
          have : -Real.log 8 ≤ 0 := by linarith
          exact this.trans (le_max_left 0 _)
        · push Not at hwu1
          rw [Real.posLog_eq_log_max_one hwu_pos.le, max_eq_right hwu1.le, Real.log_div hwu_pos.ne'
            (by norm_num)]
          refine le_trans ?_ (le_max_right 0 _)
          rw [sub_div]
          have hdiv_le : Real.log 8 / (d : ℝ) ≤ Real.log 8 :=
            div_le_self hlog8_nn (by exact_mod_cast hd)
          linarith
      have hm := mul_le_mul_of_nonneg_left hsingle hwm_nn
      linarith [show (w.mult : ℝ) * (Real.posLog (w (u j)) / (d : ℝ) - Real.log 8) =
        (w.mult : ℝ) * Real.posLog (w (u j)) / (d : ℝ) - (w.mult : ℝ) * Real.log 8 by ring]
    have harch_sum := Finset.sum_le_sum (s := Finset.univ) fun j _ => harch_low j
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_fin] at harch_sum
    have htot_eq :
        (2 * Height.logHeight₁ x + Height.logHeight₁ (1 - x)) / (d : ℝ) =
          (∑ j : Fin 3, ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.posLog (w (u j))) /
              (d : ℝ) +
            (∑ j : Fin 3, ∑ v ∈ abcFinSupport x hx_zero hx_one, Real.posLog (v (u j))) /
              (d : ℝ) := by
      rw [← hHu_sum, ← add_div]
      congr 1
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => hHu_each j
    have hG_sum :
        (∑ j : Fin 3, G_center j) =
          (∑ j : Fin 3, ∑ v ∈ T_fin j, Real.log ((δ_fin v)⁻¹)) +
            ∑ j : Fin 3, ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch j w :=
      Finset.sum_add_distrib
    rw [htot_eq, hG_sum]
    rw [nsmul_eq_mul] at harch_sum
    push_cast at harch_sum
    linarith
  · -- Lower bound 2: (3 * h(x) - n_K * log 2) / d - n_K * W - 3 * n_K * log 8 ≤ ∑ j, G_center j
    have h1x_bound : Height.logHeight₁ x ≤ Height.logHeight₁ (1 - x) + n_K * Real.log 2 := by
      have h := Height.logHeight₁_sub_le (1 : K) (1 - x)
      have heq : (1 : K) - (1 - x) = x := by ring
      rw [heq, Height.logHeight₁_one, NumberField.totalWeight_eq_finrank] at h
      dsimp only [n_K]
      linarith
    have h1x_div :
        (3 * Height.logHeight₁ x - n_K * Real.log 2) / (d : ℝ) ≤
          (2 * Height.logHeight₁ x + Height.logHeight₁ (1 - x)) / (d : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hd_pos.le
    have hfin_joint_low :
        (∑ j : Fin 3, ∑ v ∈ abcFinSupport x hx_zero hx_one, Real.posLog (v (u j))) / (d : ℝ) -
            n_K * W ≤
          ∑ j : Fin 3, ∑ v ∈ T_fin j, Real.log ((δ_fin v)⁻¹) := by
      have hrhs_swap :
          (∑ j : Fin 3, ∑ v ∈ T_fin j, Real.log ((δ_fin v)⁻¹)) =
            ∑ v ∈ abcFinSupport x hx_zero hx_one,
              ∑ j : Fin 3,
                (if v ∈ T_fin j then
                  (e_j j v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
                else 0) := by
        calc
          (∑ j : Fin 3, ∑ v ∈ T_fin j, Real.log ((δ_fin v)⁻¹))
            = ∑ j : Fin 3,
                ∑ v ∈ abcFinSupport x hx_zero hx_one,
                  (if v ∈ T_fin j then
                    (e_j j v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
                  else 0) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hlog_δ j, ← Finset.sum_filter]
              congr 1
              ext v
              simp only [Finset.mem_filter]
              exact ⟨fun hv => ⟨Finset.filter_subset _ _ hv, hv⟩, fun h => h.2⟩
          _ = _ := Finset.sum_comm
      rw [Finset.sum_comm (s := Finset.univ), Finset.sum_div, hrhs_swap]
      have hrad_le :
          (∑ v ∈ abcFinSupport x hx_zero hx_one,
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤ n_K * W := by
        rw [← finrank_mul_logarithmicRadical_eq hx_zero hx_one]
        exact mul_le_mul_of_nonneg_left hW_rad (finrank_rat_cast_pos K).le
      suffices hpt :
          ∀ v ∈ abcFinSupport x hx_zero hx_one,
            (∑ j : Fin 3, Real.posLog (v (u j))) / (d : ℝ) -
                Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
              ∑ j : Fin 3,
                (if v ∈ T_fin j then
                  (e_j j v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
                else 0) by
        have hsum_pt := Finset.sum_le_sum hpt
        rw [Finset.sum_sub_distrib] at hsum_pt
        linarith
      intro v hv
      obtain ⟨j₀, hj₀⟩ := (finitePlace_trichotomy_disjoint hx_zero hx_one v).2.mp hv
      have hsum_single :
          (∑ j : Fin 3, Real.posLog (v (u j))) = Real.posLog (v (u j₀)) := by
        rw [Finset.sum_eq_single j₀]
        · intro j _ hne
          have hle1 : v (u j) ≤ 1 := by
            by_contra hgt
            exact hne ((finitePlace_trichotomy_disjoint hx_zero hx_one v).1 j j₀
              (not_le.mp hgt) hj₀)
          rw [Real.posLog_eq_log_max_one (apply_nonneg v (u j)), max_eq_left hle1, Real.log_one]
        · intro hnot
          exact absurd (Finset.mem_univ j₀) hnot
      rw [hsum_single, (hvu_gt_iff j₀ v hj₀).2]
      have hlogN_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
        Real.log_nonneg (by
          exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
      refine le_trans ?_
        (Finset.single_le_sum
          (fun j _ => by split_ifs <;> positivity)
          (Finset.mem_univ j₀))
      by_cases hvT : v ∈ T_fin j₀
      · simp only [hvT, ↓reduceIte]
        have hdiv_lt : (k_v j₀ v : ℝ) / (d : ℝ) - 1 ≤ (e_j j₀ v : ℝ) := by
          dsimp only [e_j]
          rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
          have hnat : k_v j₀ v < d * (k_v j₀ v / d + 1) := by
            have h1 := Nat.div_add_mod (k_v j₀ v) d
            have h2 := Nat.mod_lt (k_v j₀ v) (zero_lt_one.trans_le hd)
            nlinarith
          have hcast : (k_v j₀ v : ℝ) ≤ ((k_v j₀ v / d : ℕ) + 1) * (d : ℝ) := by
            have hc : (k_v j₀ v : ℝ) < (d : ℝ) * ((k_v j₀ v / d : ℕ) + 1) := by
              exact_mod_cast hnat
            linarith
          linarith
        have hm := mul_le_mul_of_nonneg_right hdiv_lt hlogN_nn
        linarith [show
          (k_v j₀ v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) / (d : ℝ) -
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) =
          ((k_v j₀ v : ℝ) / (d : ℝ) - 1) *
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) by ring]
      · simp only [hvT, ↓reduceIte]
        have he0 : e_j j₀ v = 0 := by
          by_contra hne
          exact hvT (Finset.mem_filter.mpr ⟨hv, hj₀, Nat.one_le_iff_ne_zero.mpr hne⟩)
        have hk_lt : k_v j₀ v < d :=
          (Nat.div_eq_zero_iff.mp he0).resolve_left (by omega)
        have hk_le : (k_v j₀ v : ℝ) / (d : ℝ) ≤ 1 := by
          rw [div_le_one hd_pos]
          exact_mod_cast hk_lt.le
        have hm := mul_le_mul_of_nonneg_right hk_le hlogN_nn
        linarith [show
          (k_v j₀ v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) / (d : ℝ) =
          ((k_v j₀ v : ℝ) / (d : ℝ)) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) by
            ring]
    have harch_low : ∀ j : Fin 3,
        (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.posLog (w (u j))) / (d : ℝ) -
            n_K * Real.log 8 ≤
          ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch j w := by
      intro j
      have htot_w : (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ)) = n_K := by
        dsimp only [n_K]
        have hsum_nat : (∑ w : NumberField.InfinitePlace K, w.mult) = Module.finrank ℚ K := by
          rw [← NumberField.totalWeight_eq_sum_mult, NumberField.totalWeight_eq_finrank]
        exact_mod_cast hsum_nat
      have hlog8_nn : (0 : ℝ) ≤ Real.log 8 := Real.log_nonneg (by norm_num)
      suffices hpt : ∀ w : NumberField.InfinitePlace K,
          (w.mult : ℝ) * Real.posLog (w (u j)) / (d : ℝ) - (w.mult : ℝ) * Real.log 8 ≤
            (w.mult : ℝ) * g_arch j w by
        have hs := Finset.sum_le_sum (s := Finset.univ) fun w _ => hpt w
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, htot_w] at hs
        exact hs
      intro w
      have hwm_nn : (0 : ℝ) ≤ (w.mult : ℝ) := Nat.cast_nonneg w.mult
      have hwu_pos : 0 < w (u j) := NumberField.InfinitePlace.pos_iff.mpr (hu_nz j)
      have hsingle : Real.posLog (w (u j)) / (d : ℝ) - Real.log 8 ≤ g_arch j w := by
        dsimp only [g_arch]
        by_cases hwu1 : w (u j) ≤ 1
        · rw [Real.posLog_eq_log_max_one hwu_pos.le, max_eq_left hwu1, Real.log_one, zero_div,
            zero_sub]
          exact (by linarith : -Real.log 8 ≤ 0).trans (le_max_left 0 _)
        · push Not at hwu1
          rw [Real.posLog_eq_log_max_one hwu_pos.le, max_eq_right hwu1.le, Real.log_div hwu_pos.ne'
            (by norm_num)]
          refine le_trans ?_ (le_max_right 0 _)
          rw [sub_div]
          have hdiv_le : Real.log 8 / (d : ℝ) ≤ Real.log 8 :=
            div_le_self hlog8_nn (by exact_mod_cast hd)
          linarith
      have hm := mul_le_mul_of_nonneg_left hsingle hwm_nn
      linarith [show (w.mult : ℝ) * (Real.posLog (w (u j)) / (d : ℝ) - Real.log 8) =
        (w.mult : ℝ) * Real.posLog (w (u j)) / (d : ℝ) - (w.mult : ℝ) * Real.log 8 by ring]
    have harch_sum := Finset.sum_le_sum (s := Finset.univ) fun j _ => harch_low j
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_fin] at harch_sum
    have htot_eq :
        (2 * Height.logHeight₁ x + Height.logHeight₁ (1 - x)) / (d : ℝ) =
          (∑ j : Fin 3, ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.posLog (w (u j))) /
              (d : ℝ) +
            (∑ j : Fin 3, ∑ v ∈ abcFinSupport x hx_zero hx_one, Real.posLog (v (u j))) /
              (d : ℝ) := by
      rw [← hHu_sum, ← add_div]
      congr 1
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => hHu_each j
    have hG_sum :
        (∑ j : Fin 3, G_center j) =
          (∑ j : Fin 3, ∑ v ∈ T_fin j, Real.log ((δ_fin v)⁻¹)) +
            ∑ j : Fin 3, ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch j w :=
      Finset.sum_add_distrib
    rw [nsmul_eq_mul] at harch_sum
    push_cast at harch_sum
    linarith [h1x_div, htot_eq, hG_sum, hfin_joint_low, harch_sum]
  · -- Upper bound: ∑ j, G_center j ≤ (2 * h(x) + h(1 - x)) / d
    have hup_each : ∀ j : Fin 3, G_center j ≤ Height.logHeight₁ (u j) / (d : ℝ) := by
      intro j
      dsimp only [G_center]
      rw [hlog_δ j, hHu_each j, add_comm (∑ w : NumberField.InfinitePlace K, _), add_div]
      refine add_le_add ?_ ?_
      · rw [Finset.sum_div]
        have hsub : T_fin j ⊆ abcFinSupport x hx_zero hx_one := Finset.filter_subset _ _
        refine le_trans (Finset.sum_le_sum fun v hv => ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ =>
            div_nonneg Real.posLog_nonneg hd_pos.le)
        have hvu : (1 : ℝ) < v (u j) := (Finset.mem_filter.mp hv).2.1
        rw [(hvu_gt_iff j v hvu).2]
        have hlogN_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
          Real.log_nonneg (by
            exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
        have hdiv_le : (e_j j v : ℝ) ≤ (k_v j v : ℝ) / (d : ℝ) := by
          dsimp only [e_j]
          rw [le_div_iff₀ hd_pos]
          have hnat : (k_v j v / d) * d ≤ k_v j v := by
            rw [mul_comm]
            exact Nat.mul_div_le (k_v j v) d
          exact_mod_cast hnat
        have hm := mul_le_mul_of_nonneg_right hdiv_le hlogN_nn
        linarith [show
          (k_v j v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) / (d : ℝ) =
          ((k_v j v : ℝ) / (d : ℝ)) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) by ring]
      · rw [Finset.sum_div]
        refine Finset.sum_le_sum fun w _ => ?_
        have hwm_nn : (0 : ℝ) ≤ (w.mult : ℝ) := Nat.cast_nonneg w.mult
        have hwu_pos : 0 < w (u j) := NumberField.InfinitePlace.pos_iff.mpr (hu_nz j)
        have hsingle : g_arch j w ≤ Real.posLog (w (u j)) / (d : ℝ) := by
          dsimp only [g_arch]
          refine max_le (div_nonneg Real.posLog_nonneg hd_pos.le) ?_
          refine div_le_div_of_nonneg_right ?_ hd_pos.le
          by_cases hwu1 : w (u j) ≤ 1
          · rw [Real.posLog_eq_log_max_one hwu_pos.le, max_eq_left hwu1, Real.log_one]
            exact Real.log_nonpos (div_nonneg hwu_pos.le (by norm_num))
              ((div_le_one (by norm_num)).mpr (hwu1.trans (by norm_num)))
          · push Not at hwu1
            rw [Real.posLog_eq_log_max_one hwu_pos.le, max_eq_right hwu1.le]
            exact Real.log_le_log (div_pos hwu_pos (by norm_num)) (by linarith)
        have hm := mul_le_mul_of_nonneg_left hsingle hwm_nn
        linarith [show (w.mult : ℝ) * (Real.posLog (w (u j)) / (d : ℝ)) =
          (w.mult : ℝ) * Real.posLog (w (u j)) / (d : ℝ) by ring]
    calc
      ∑ j : Fin 3, G_center j
        ≤ ∑ j : Fin 3, Height.logHeight₁ (u j) / (d : ℝ) :=
          Finset.sum_le_sum fun j _ => hup_each j
      _ = (2 * Height.logHeight₁ x + Height.logHeight₁ (1 - x)) / (d : ℝ) := by
          rw [← Finset.sum_div, hHu_sum]

/-- **Three-Cusp `S₃`-Orbit Casoratian Height Contraction Theorem**:
Combining the disjoint `{0, 1, ∞}` three-cusp proximity partition with
`casoratian_placeDependent_adelic_determinant_bound` (`k = 3`) on a generic point
`x ∈ K \ {0, 1, -1, 1/2}` (`x ^ 2 - x + 1 ≠ 0`) contracts `3 * Height.logHeight₁ x / (2 * q)` inside
a single non-singular multi-center Casoratian determinant, amortizing both the single radical loss
`[K : ℚ] * W / 2` and the shared `AIndex m q` polynomial base block `(m + 1) * 2 ^ m` across three
orbit cusps simultaneously. -/
theorem sThreeOrbit_three_cusp_casoratian_height_contraction
    {K : Type*} [Field K] [NumberField K]
    {m q : ℕ} (hm : 2 ≤ m) (hq : q.Prime)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    (hv_mod : ∀ i : Fin m, ∃ n_i : ℤ, v_vec i = (i.val : ℤ) + (m : ℤ) * n_i)
    {x : K} (hx_zero : x ≠ 0) (hx_one : x ≠ 1) (hx_neg : x ≠ -1)
    (hx_half : 2 * x ≠ 1) (hx_cyc : x ^ 2 - x + 1 ≠ 0)
    {W : ℝ} (hW_rad : logarithmicRadical x ≤ W)
    {T_fin : Fin 3 → Finset (NumberField.FinitePlace K)}
    (hT_disj : Pairwise fun j₁ j₂ => Disjoint (T_fin j₁) (T_fin j₂))
    {δ_fin : NumberField.FinitePlace K → ℝ}
    (hδ_bounds : ∀ (j : Fin 3), ∀ v ∈ T_fin j, 0 < δ_fin v ∧ δ_fin v ≤ 1)
    (hv_prox : ∀ (j : Fin 3), ∀ v ∈ T_fin j,
      v (sThreeOrbitCenters x j) = 1 ∧
        v (sThreeOrbitCenters x j - 1) ≤ (δ_fin v) ^ q)
    {g_arch : Fin 3 → NumberField.InfinitePlace K → ℝ}
    (hg_nn : ∀ (j : Fin 3) (w : NumberField.InfinitePlace K), 0 ≤ g_arch j w)
    (hg_disj : ∀ (w : NumberField.InfinitePlace K) (j₁ j₂ : Fin 3),
      0 < g_arch j₁ w → 0 < g_arch j₂ w → j₁ = j₂)
    (hw_prox : ∀ (j : Fin 3) (w : NumberField.InfinitePlace K), 0 < g_arch j w →
      1 / 2 ≤ w (sThreeOrbitCenters x j) ∧
        w (sThreeOrbitCenters x j - 1) ≤ Real.exp (-(q : ℝ) * g_arch j w))
    (hG_capture :
      (3 * Height.logHeight₁ x - (Module.finrank ℚ K : ℝ) * Real.log 2) / (q : ℝ) -
          (Module.finrank ℚ K : ℝ) * W - 3 * (Module.finrank ℚ K : ℝ) * Real.log 8 ≤
        ∑ j : Fin 3,
          ((∑ v ∈ T_fin j, Real.log ((δ_fin v)⁻¹)) +
            ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch j w))
    {ϖ : Fin 3 → Fin m → K} (hϖ : ∀ (j : Fin 3) (i : Fin m), ϖ j i ≠ 0)
    {ρ_star : Fin 3 → K} (hρ_star : ∀ j : Fin 3, ρ_star j ≠ 0)
    {ρ : Fin 3 → Fin m → K} (hρ : ∀ (j : Fin 3) (i : Fin m), ρ j i ≠ 0)
    (hv_int_star : ∀ (v : NumberField.FinitePlace K) (j : Fin 3), v (ρ_star j) ≤ 1)
    (hv_int_ρ : ∀ (v : NumberField.FinitePlace K) (j : Fin 3) (i : Fin m), v (ρ j i) ≤ 1)
    (hv_unit_ϖ : ∀ (j : Fin 3), ∀ v ∈ T_fin j, ∀ i : Fin m, v (ϖ j i) = 1)
    (hv_prox_f : ∀ (j : Fin 3), ∀ v ∈ T_fin j, ∀ i : Fin m,
      v (ρ j i * ϖ j i - ρ_star j) ≤ δ_fin v)
    (B_arch : Fin 3 → ℝ) (hB_one : ∀ j : Fin 3, 1 ≤ B_arch j)
    (hw_ρs : ∀ (w : NumberField.InfinitePlace K) (j : Fin 3), w (ρ_star j) ≤ B_arch j)
    (hw_ρ : ∀ (w : NumberField.InfinitePlace K) (j : Fin 3) (i : Fin m), w (ρ j i) ≤ B_arch j)
    (hw_prox_f : ∀ (j : Fin 3) (w : NumberField.InfinitePlace K), 0 < g_arch j w →
      ∀ i : Fin m, w (ρ j i * ϖ j i / ρ_star j - 1) ≤ Real.exp (-g_arch j w)) :
    let n_K : ℝ := (Module.finrank ℚ K : ℝ)
    (3 * Height.logHeight₁ x - n_K * Real.log 2) / (2 * (q : ℝ)) ≤
      (∑ j : Fin 3, Height.logHeight (casoratianPsi 3 m q v_vec (sThreeOrbitCenters x j) (ϖ j))) /
          (paramD m q : ℝ) +
        n_K * W / 2 +
        n_K * (1 / 2 + 1 / ((m : ℝ) + 1)) * (∑ j : Fin 3, Real.log (B_arch j)) +
        n_K * (((m : ℝ) + 1) * (2 : ℝ) ^ m *
            (9 + 6 / (paramD m q : ℝ)) +
          3 * (28 + 9 / (paramD m q : ℝ)) + 3 * Real.log 8 / 2) := by
  intro n_K
  have _ := hW_rad
  obtain ⟨hz_zero, hz_one, hz_inj⟩ :=
    sThreeOrbitCenters_valid_and_injective hx_zero hx_one hx_neg hx_half hx_cyc
  have hcas := casoratian_placeDependent_adelic_determinant_bound
    (k := 3) (by decide) hm hq hv hv_mod hz_inj hz_zero hz_one hϖ hρ_star hρ
    hv_int_star hv_int_ρ T_fin hT_disj δ_fin
    (fun j v hv_mem => (hδ_bounds j v hv_mem).1)
    (fun j v hv_mem => (hδ_bounds j v hv_mem).2)
    (fun j v hv_mem => (hv_prox j v hv_mem).1)
    hv_unit_ϖ
    (fun j v hv_mem => (hv_prox j v hv_mem).2)
    hv_prox_f B_arch hB_one hw_ρs hw_ρ g_arch hg_nn hg_disj
    (fun j w hgw => ⟨(hw_prox j w hgw).1, (hw_prox j w hgw).2, hw_prox_f j w hgw⟩)
  dsimp only at hcas
  have hdiv :
      (3 * Height.logHeight₁ x - n_K * Real.log 2) / (2 * (q : ℝ)) =
        ((3 * Height.logHeight₁ x - n_K * Real.log 2) / (q : ℝ)) / 2 := by
    ring
  have hB_split :
      n_K * (1 / 2 + 1 / ((m : ℝ) + 1)) * (∑ j : Fin 3, Real.log (B_arch j)) =
        (n_K * ∑ j : Fin 3, Real.log (B_arch j)) / 2 +
          (n_K * ∑ j : Fin 3, Real.log (B_arch j)) / ((m : ℝ) + 1) := by
    ring
  have hconst_split :
      n_K * (((m : ℝ) + 1) * (2 : ℝ) ^ m * (9 + 6 / (paramD m q : ℝ)) +
        3 * (28 + 9 / (paramD m q : ℝ)) + 3 * Real.log 8 / 2) =
      n_K * (((m : ℝ) + 1) * (2 : ℝ) ^ m * (9 + 2 * 3 / (paramD m q : ℝ)) +
        3 * (28 + 3 * 3 / (paramD m q : ℝ))) + (3 * n_K * Real.log 8) / 2 := by
    ring
  rw [hdiv, hB_split, hconst_split]
  dsimp only [n_K] at *
  push_cast at hcas
  linarith [hG_capture, hcas]

/-! ## Section 2: Galois-Splitting Multi-Conjugate Escape (`EffectiveSubspaceStatement → EffectiveRoth`) -/

/-- Canonical `NumberField` instance on the splitting field of any rational polynomial `g : ℚ[X]`. -/
instance instNumberFieldSplittingField (g : ℚ[X]) : NumberField g.SplittingField where

/-- Every rational integer `m : ℤ` has non-archimedean valuation `v (m : K) ≤ 1` at every finite
place `v` of a number field `K`. -/
lemma finitePlace_intCast_le_one {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) (m : ℤ) :
    v (m : K) ≤ 1 := by
  have hnat_le : ∀ k : ℕ, v (k : K) ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      exact (NumberField.FinitePlace.add_le v (k : K) 1).trans (max_le ih (by simp))
  rcases Int.natAbs_eq m with hm | hm
  · rw [hm, Int.cast_natCast]
    exact hnat_le m.natAbs
  · rw [hm, Int.cast_neg, Int.cast_natCast, map_neg_eq_map]
    exact hnat_le m.natAbs

/-- Every rational integer `m : ℤ` has archimedean norm `w (m : K) = |(m : ℝ)|` at every infinite
place `w` of a number field `K`. -/
lemma infinitePlace_intCast_eq_abs {K : Type*} [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K) (m : ℤ) :
    w (m : K) = |(m : ℝ)| := by
  rw [← NumberField.InfinitePlace.norm_embedding_eq w (m : K), map_intCast, Complex.norm_intCast]

/-- **Projective Height & Orthogonal Hyperplane Rigidity of Coprime Integer Pairs**:
For any number field `K`, integer `p : ℤ`, and positive natural `q : ℕ` (`0 < q`) with
`Nat.Coprime p.natAbs q`:
1. `finiteNorm v ![(p : K), (q : K)] = 1` at every finite place `v`,
2. `infiniteNorm w ![(p : K), (q : K)] = max |(p : ℝ)| (q : ℝ)` at every infinite place `w`,
3. `affineHeight ![(p : K), (q : K)] = Real.log (max |(p : ℝ)| (q : ℝ))`, and
4. every nonzero hyperplane vector `y : Fin 2 → K` orthogonal to `![(p : K), (q : K)]` satisfies
   `affineHeight y = Real.log (max |(p : ℝ)| (q : ℝ))`. -/
theorem coprime_int_pair_affineHeight_and_orthogonal
    {K : Type} [Field K] [NumberField K] {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : Nat.Coprime p.natAbs q) :
    (∀ v : NumberField.FinitePlace K, finiteNorm v ![(p : K), (q : K)] = 1) ∧
    (∀ w : NumberField.InfinitePlace K,
      infiniteNorm w ![(p : K), (q : K)] = max |(p : ℝ)| (q : ℝ)) ∧
    affineHeight ![(p : K), (q : K)] = Real.log (max |(p : ℝ)| (q : ℝ)) ∧
    (∀ y : Fin 2 → K, y ≠ 0 → y ⬝ᵥ ![(p : K), (q : K)] = 0 →
      affineHeight y = Real.log (max |(p : ℝ)| (q : ℝ))) := by
  set x_K : Fin 2 → K := ![(p : K), (q : K)]
  have hx_ne : x_K ≠ 0 := by
    intro h0
    have hq0 : x_K 1 = 0 := congr_fun h0 1
    dsimp only [x_K] at hq0
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hq0
    exact (Nat.cast_ne_zero.mpr hq.ne') hq0
  have hfin_pair :
      ∀ (a b : ℤ), Int.gcd a b = 1 →
        ∀ v : NumberField.FinitePlace K, finiteNorm v ![(a : K), (b : K)] = 1 := by
    intro a b hgcd v
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      fin_cases i
      · exact finitePlace_intCast_le_one v a
      · exact finitePlace_intCast_le_one v b
    · have hbez : a * Int.gcdA a b + b * Int.gcdB a b = 1 := by
        have h1 := Int.gcd_eq_gcd_ab a b
        rw [hgcd] at h1
        exact_mod_cast h1.symm
      have hbezK :
          ((a : K) * (Int.gcdA a b : K)) + ((b : K) * (Int.gcdB a b : K)) = 1 := by
        exact_mod_cast hbez
      have h1_le :
          (1 : ℝ) ≤ max (v ((a : K) * (Int.gcdA a b : K)))
                        (v ((b : K) * (Int.gcdB a b : K))) := by
        calc
          (1 : ℝ) = v 1 := (map_one v.val).symm
          _ = v (((a : K) * (Int.gcdA a b : K)) +
                 ((b : K) * (Int.gcdB a b : K))) := by rw [hbezK]
          _ ≤ max _ _ := NumberField.FinitePlace.add_le v _ _
      refine h1_le.trans (max_le ?_ ?_)
      · rw [map_mul]
        calc
          v (a : K) * v (Int.gcdA a b : K)
            ≤ v (a : K) * 1 :=
              mul_le_mul_of_nonneg_left (finitePlace_intCast_le_one v _) (apply_nonneg v _)
          _ = v (a : K) := mul_one _
          _ ≤ finiteNorm v ![(a : K), (b : K)] :=
              Finite.le_ciSup_of_le (0 : Fin 2) (by simp)
      · rw [map_mul]
        calc
          v (b : K) * v (Int.gcdB a b : K)
            ≤ v (b : K) * 1 :=
              mul_le_mul_of_nonneg_left (finitePlace_intCast_le_one v _) (apply_nonneg v _)
          _ = v (b : K) := mul_one _
          _ ≤ finiteNorm v ![(a : K), (b : K)] :=
              Finite.le_ciSup_of_le (1 : Fin 2) (by simp)
  have hinf_pair :
      ∀ (a b : ℤ) (w : NumberField.InfinitePlace K),
        infiniteNorm w ![(a : K), (b : K)] = max |(a : ℝ)| |(b : ℝ)| := by
    intro a b w
    unfold infiniteNorm
    have ha := infinitePlace_intCast_eq_abs w a
    have hb := infinitePlace_intCast_eq_abs w b
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      fin_cases i
      · simp [ha]
      · simp [hb]
    · refine max_le ?_ ?_
      · exact Finite.le_ciSup_of_le (0 : Fin 2) (by simp [ha])
      · exact Finite.le_ciSup_of_le (1 : Fin 2) (by simp [hb])
  have hgcd_pq : Int.gcd p (q : ℤ) = 1 := by simpa [Int.gcd] using hcop
  have hfin : ∀ v : NumberField.FinitePlace K, finiteNorm v x_K = 1 := by
    intro v
    simpa [x_K] using hfin_pair p (q : ℤ) hgcd_pq v
  have hinf : ∀ w : NumberField.InfinitePlace K,
      infiniteNorm w x_K = max |(p : ℝ)| (q : ℝ) := by
    intro w
    have h := hinf_pair p (q : ℤ) w
    have hq_abs : |((q : ℤ) : ℝ)| = (q : ℝ) := by
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)]
    simpa [x_K, hq_abs] using h
  have hM_pos : 0 < max |(p : ℝ)| (q : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast hq) (le_max_right _ _)
  have hn_K_ne : (Module.finrank ℚ K : ℝ) ≠ 0 := (finrank_rat_cast_pos K).ne'
  have haff_pair :
      ∀ (a b : ℤ), Int.gcd a b = 1 → (a ≠ 0 ∨ b ≠ 0) →
        affineHeight ![(a : K), (b : K)] = Real.log (max |(a : ℝ)| |(b : ℝ)|) := by
    intro a b hgcd _
    unfold affineHeight relativeLogHeight
    have hfp_one : (∏ᶠ v : NumberField.FinitePlace K, finiteNorm v ![(a : K), (b : K)]) = 1 :=
      finprod_eq_one_of_forall_eq_one (hfin_pair a b hgcd)
    have hinf_prod :
        (∏ w : NumberField.InfinitePlace K,
            (infiniteNorm w ![(a : K), (b : K)]) ^ w.mult) =
          (max |(a : ℝ)| |(b : ℝ)|) ^ (Module.finrank ℚ K) := by
      calc
        (∏ w : NumberField.InfinitePlace K,
            (infiniteNorm w ![(a : K), (b : K)]) ^ w.mult)
          = ∏ w : NumberField.InfinitePlace K,
              (max |(a : ℝ)| |(b : ℝ)|) ^ w.mult := by
            refine Finset.prod_congr rfl fun w _ => ?_
            rw [hinf_pair a b w]
        _ = (max |(a : ℝ)| |(b : ℝ)|) ^
              (∑ w : NumberField.InfinitePlace K, w.mult) :=
            Finset.prod_pow_eq_pow_sum Finset.univ (fun w : NumberField.InfinitePlace K => w.mult) _
        _ = (max |(a : ℝ)| |(b : ℝ)|) ^ (Module.finrank ℚ K) := by
            rw [← NumberField.totalWeight_eq_sum_mult, NumberField.totalWeight_eq_finrank]
    rw [hfp_one, mul_one, hinf_prod, Real.log_pow, mul_div_cancel_left₀ _ hn_K_ne]
  have haff_x : affineHeight x_K = Real.log (max |(p : ℝ)| (q : ℝ)) := by
    have h := haff_pair p (q : ℤ) hgcd_pq (Or.inr (Nat.cast_ne_zero.mpr hq.ne'))
    have hq_abs : |((q : ℤ) : ℝ)| = (q : ℝ) := by
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)]
    simpa [x_K, hq_abs] using h
  refine ⟨hfin, hinf, haff_x, ?_⟩
  -- Orthogonal hyperplane rigidity: y = (y 0 / q) • ![q, -p]
  intro y hy hdot
  have hqK_ne : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hdot_eq : y 0 * (p : K) + y 1 * (q : K) = 0 := by
    simpa [dotProduct, Fin.sum_univ_two, x_K] using hdot
  have hy0_ne : y 0 ≠ 0 := by
    intro hy0
    rw [hy0, zero_mul, zero_add] at hdot_eq
    have hy1 : y 1 = 0 := (mul_eq_zero.mp hdot_eq).resolve_right hqK_ne
    apply hy
    ext i
    fin_cases i
    · exact hy0
    · exact hy1
  let c : K := y 0 / (q : K)
  have hc_ne : c ≠ 0 := div_ne_zero hy0_ne hqK_ne
  let y_std : Fin 2 → K := ![((q : ℤ) : K), ((-p : ℤ) : K)]
  have hy_std_ne : y_std ≠ 0 := by
    intro h0
    have hq0 : y_std 0 = 0 := congr_fun h0 0
    dsimp only [y_std] at hq0
    simp only [Matrix.cons_val_zero, Int.cast_natCast] at hq0
    exact hqK_ne hq0
  have hy_smul : y = c • y_std := by
    ext i
    fin_cases i
    · change y 0 = c * y_std 0
      dsimp only [c, y_std]
      simp only [Matrix.cons_val_zero, Int.cast_natCast]
      exact (div_mul_cancel₀ (y 0) hqK_ne).symm
    · change y 1 = c * y_std 1
      dsimp only [c, y_std]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_neg]
      have hy1_eq : y 1 * (q : K) = -(y 0 * (p : K)) := eq_neg_of_add_eq_zero_right hdot_eq
      apply mul_right_cancel₀ hqK_ne
      rw [hy1_eq]
      field_simp [hqK_ne]
  rw [affineHeight_eq_logHeight_div hy, hy_smul,
    Height.logHeight_smul_eq_logHeight y_std hc_ne, ← affineHeight_eq_logHeight_div hy_std_ne]
  have hgcd_qp : Int.gcd (q : ℤ) (-p) = 1 := by
    rw [Int.gcd_neg, Int.gcd_comm]
    exact hgcd_pq
  have haff_y := haff_pair (q : ℤ) (-p) hgcd_qp (Or.inl (Nat.cast_ne_zero.mpr hq.ne'))
  rw [haff_y]
  have hq_abs : |((q : ℤ) : ℝ)| = (q : ℝ) := by
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)]
  simp only [Int.cast_neg, abs_neg, hq_abs, max_comm]

/-- **Galois Splitting-Field Root Matching at Every Infinite Place**:
For any polynomial `f : ℤ[X]` with `1 ≤ f.natDegree` and any real root `α : ℝ`
(`Polynomial.aeval α f = 0`), in the Galois splitting field
`E = (f.map (Int.castRingHom ℚ)).SplittingField`, at **every** infinite place
`w : NumberField.InfinitePlace E` there exists a root
`r_w ∈ ((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).roots.toFinset` such that
`w.embedding r_w = (α : ℂ)`. -/
theorem exists_splittingField_root_matching_infinitePlace
    {f : ℤ[X]} (hf_deg : 1 ≤ f.natDegree) {α : ℝ} (hα : Polynomial.aeval α f = 0) :
    let E : Type := (f.map (Int.castRingHom ℚ)).SplittingField
    let g_E : E[X] := (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)
    ∀ w : NumberField.InfinitePlace E,
      ∃ r_w ∈ g_E.roots.toFinset, w.embedding r_w = (α : ℂ) := by
  intro E g_E w
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hf_deg
    omega
  have hg_E_eq : g_E = f.map (Int.castRingHom E) := by
    dsimp only [g_E]
    rw [Polynomial.map_map]
    congr 1
  have hg_E_lead_ne : g_E.leadingCoeff ≠ 0 := by
    rw [hg_E_eq, Polynomial.leadingCoeff_map_of_injective (Int.cast_injective (α := E))]
    exact Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf_ne)
  have hsplit : g_E.Splits := Polynomial.SplittingField.splits (f.map (Int.castRingHom ℚ))
  have heval_zero : Polynomial.eval₂ w.embedding (α : ℂ) g_E = 0 := by
    rw [hg_E_eq, Polynomial.eval₂_map]
    have hhom : w.embedding.comp (Int.castRingHom E) =
        Complex.ofRealHom.comp (algebraMap ℤ ℝ) :=
      RingHom.ext_int _ _
    rw [hhom, ← Complex.ofRealHom_eq_coe, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
      hα, map_zero]
  have hprod_eval :
      Polynomial.eval₂ w.embedding (α : ℂ) g_E =
        w.embedding g_E.leadingCoeff *
          (g_E.roots.map fun a : E => (α : ℂ) - w.embedding a).prod := by
    conv_lhs => rw [hsplit.eq_prod_roots]
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_multiset_prod,
      Multiset.map_map]
    congr 2
    ext a
    simp
  rw [heval_zero] at hprod_eval
  have hlead_C_ne : w.embedding g_E.leadingCoeff ≠ 0 :=
    (map_ne_zero w.embedding).mpr hg_E_lead_ne
  have hmprod_zero :
      (g_E.roots.map fun a : E => (α : ℂ) - w.embedding a).prod = 0 :=
    (mul_eq_zero.mp hprod_eval.symm).resolve_left hlead_C_ne
  obtain ⟨r_w, hr_mem, hr_sub⟩ :=
    Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hmprod_zero)
  exact ⟨r_w, Multiset.mem_toFinset.mpr hr_mem, (sub_eq_zero.mp hr_sub).symm⟩

/-- **Cauchy–Mahler Leading-Coefficient Cancellation Bound for Root Linear Forms**:
For any integer polynomial `f : ℤ[X]` with `1 ≤ f.natDegree`, any number field `K`, and any root
`r : K` of `f.map (Int.castRingHom K)`:
1. `w r ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ)|` at every infinite place `w` of `K`, and
2. `formHeight ![(1 : K), -r] ≤ Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)` (with exact
   cancellation of `|(f.leadingCoeff : ℝ)|` between archimedean Cauchy bounds and non-archimedean
   pole denominators via the global product formula!). -/
theorem cauchy_mahler_root_formHeight_le
    {K : Type} [Field K] [NumberField K] {f : ℤ[X]} (hf_deg : 1 ≤ f.natDegree)
    {r : K} (hr : (f.map (Int.castRingHom K)).eval r = 0) :
    (∀ w : NumberField.InfinitePlace K,
      w r ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ)|) ∧
    formHeight ![(1 : K), -r] ≤
      Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|) := by
  classical
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hf_deg
    omega
  set d : ℕ := f.natDegree
  have hd_mem : d ∈ f.support := by
    rw [Polynomial.mem_support_iff]
    change f.coeff f.natDegree ≠ 0
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  have hlead_int_ne : f.coeff d ≠ 0 := Polynomial.mem_support_iff.mp hd_mem
  have hlead_K_ne : ((f.coeff d : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr hlead_int_ne
  have hlead_ge1 : (1 : ℝ) ≤ |(f.coeff d : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |f.coeff d| := Int.one_le_abs hlead_int_ne
    rw [← Int.cast_abs]
    exact_mod_cast h1
  set L1_norm : ℝ := ∑ i ∈ f.support, |(f.coeff i : ℝ)|
  have hlead_le_L1 : |(f.coeff d : ℝ)| ≤ L1_norm :=
    Finset.single_le_sum (f := fun i => |(f.coeff i : ℝ)|) (fun i _ => abs_nonneg _) hd_mem
  have hL1_ge1 : (1 : ℝ) ≤ L1_norm := hlead_ge1.trans hlead_le_L1
  have hL1_pos : (0 : ℝ) < L1_norm := zero_lt_one.trans_le hL1_ge1
  -- Isolate leading term: (f.coeff d : K) * r ^ d = - ∑ i ∈ f.support.erase d, (f.coeff i : K) * r ^ i
  have hsum_zero : (∑ i ∈ f.support, ((f.coeff i : ℤ) : K) * r ^ i) = 0 := by
    have hev := hr
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hev
    simpa using hev
  have hlead_isolate :
      ((f.coeff d : ℤ) : K) * r ^ d =
        -(∑ i ∈ f.support.erase d, ((f.coeff i : ℤ) : K) * r ^ i) := by
    have hsplit_sum :=
      Finset.add_sum_erase f.support (fun i => ((f.coeff i : ℤ) : K) * r ^ i) hd_mem
    rw [hsum_zero] at hsplit_sum
    exact eq_neg_of_add_eq_zero_left hsplit_sum
  have hi_le_pred : ∀ i ∈ f.support.erase d, i ≤ d - 1 := by
    intro i hi
    have hne : i ≠ d := (Finset.mem_erase.mp hi).1
    have hle : i ≤ d := Polynomial.le_natDegree_of_mem_supp i (Finset.mem_erase.mp hi).2
    omega
  -- 1. Archimedean Cauchy bound: |(f.coeff d : ℝ)| * max 1 (w r) ≤ L1_norm
  have harch_cauchy :
      ∀ w : NumberField.InfinitePlace K,
        |(f.coeff d : ℝ)| * max 1 (w r) ≤ L1_norm := by
    intro w
    by_cases hwr : w r ≤ 1
    · rw [max_eq_left hwr, mul_one]
      exact hlead_le_L1
    · push Not at hwr
      rw [max_eq_right hwr.le]
      have hwr_pos : 0 < w r := zero_lt_one.trans hwr
      have hpow_pos : 0 < (w r) ^ (d - 1) := pow_pos hwr_pos (d - 1)
      have hlhs :
          |(f.coeff d : ℝ)| * ((w r) ^ (d - 1) * w r) =
            w (((f.coeff d : ℤ) : K) * r ^ d) := by
        rw [map_mul, infinitePlace_intCast_eq_abs w (f.coeff d), map_pow]
        have hd_eq : (d - 1) + 1 = d := by omega
        rw [← pow_succ, hd_eq]
      have hrhs_tri :
          w (-(∑ i ∈ f.support.erase d, ((f.coeff i : ℤ) : K) * r ^ i)) ≤
            (∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)|) * (w r) ^ (d - 1) := by
        have hneg_sum :
            w (-(∑ i ∈ f.support.erase d, ((f.coeff i : ℤ) : K) * r ^ i)) =
              w (∑ i ∈ f.support.erase d, ((f.coeff i : ℤ) : K) * r ^ i) :=
          w.val.map_neg _
        rw [hneg_sum]
        calc
          w (∑ i ∈ f.support.erase d, ((f.coeff i : ℤ) : K) * r ^ i)
            ≤ ∑ i ∈ f.support.erase d, w (((f.coeff i : ℤ) : K) * r ^ i) := by
              rw [← NumberField.InfinitePlace.norm_embedding_eq, map_sum]
              refine (norm_sum_le _ _).trans (le_of_eq ?_)
              refine Finset.sum_congr rfl fun i _ =>
                NumberField.InfinitePlace.norm_embedding_eq w _
          _ ≤ ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)| * (w r) ^ (d - 1) := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [map_mul, infinitePlace_intCast_eq_abs w (f.coeff i), map_pow]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hwr.le (hi_le_pred i hi)) (abs_nonneg _)
          _ = (∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)|) * (w r) ^ (d - 1) :=
              (Finset.sum_mul _ _ _).symm
      rw [hlead_isolate] at hlhs
      have hmul_le :
          (|(f.coeff d : ℝ)| * w r) * (w r) ^ (d - 1) ≤
            (∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)|) * (w r) ^ (d - 1) := by
        linarith [hlhs, hrhs_tri,
          show (|(f.coeff d : ℝ)| * w r) * (w r) ^ (d - 1) =
            |(f.coeff d : ℝ)| * ((w r) ^ (d - 1) * w r) by ring]
      have hcancel := le_of_mul_le_mul_right hmul_le hpow_pos
      refine hcancel.trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset d f.support)
        fun i _ _ => abs_nonneg _
  have hw_le_L1 : ∀ w : NumberField.InfinitePlace K, w r ≤ L1_norm := by
    intro w
    calc
      w r ≤ 1 * max 1 (w r) := by rw [one_mul]; exact le_max_right 1 (w r)
      _ ≤ |(f.coeff d : ℝ)| * max 1 (w r) :=
          mul_le_mul_of_nonneg_right hlead_ge1 (by positivity)
      _ ≤ L1_norm := harch_cauchy w
  refine ⟨hw_le_L1, ?_⟩
  -- 2. Non-archimedean Gauss/pole bound: finiteNorm v (Fin.cons 1 ![1, -r]) ≤ (v (f.coeff d))⁻¹
  set vec_r : Fin 3 → K := Fin.cons 1 ![(1 : K), -r]
  have hinf_vec : ∀ w : NumberField.InfinitePlace K,
      infiniteNorm w vec_r = max 1 (w r) := by
    intro w
    have hneg_r : w (-r) = w r := w.val.map_neg r
    unfold infiniteNorm
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      fin_cases i
      · simp [vec_r]
      · simp [vec_r]
      · simp [vec_r, hneg_r]
    · refine max_le ?_ ?_
      · exact Finite.le_ciSup_of_le (0 : Fin 3) (by simp [vec_r])
      · exact Finite.le_ciSup_of_le (2 : Fin 3) (by simp [vec_r, hneg_r])
  have hfin_vec_eq : ∀ v : NumberField.FinitePlace K,
      finiteNorm v vec_r = max 1 (v r) := by
    intro v
    unfold finiteNorm
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      fin_cases i
      · simp [vec_r]
      · simp [vec_r]
      · simp [vec_r, map_neg_eq_map]
    · refine max_le ?_ ?_
      · exact Finite.le_ciSup_of_le (0 : Fin 3) (by simp [vec_r])
      · exact Finite.le_ciSup_of_le (2 : Fin 3) (by simp [vec_r, map_neg_eq_map])
  have hfin_gauss :
      ∀ v : NumberField.FinitePlace K,
        finiteNorm v vec_r ≤ (v ((f.coeff d : ℤ) : K))⁻¹ := by
    intro v
    rw [hfin_vec_eq v]
    have hv_lead_pos : 0 < v ((f.coeff d : ℤ) : K) :=
      NumberField.FinitePlace.pos_iff.mpr hlead_K_ne
    have hv_lead_le1 : v ((f.coeff d : ℤ) : K) ≤ 1 :=
      finitePlace_intCast_le_one v (f.coeff d)
    refine max_le (one_le_inv₀ hv_lead_pos |>.mpr hv_lead_le1) ?_
    by_cases hvr : v r ≤ 1
    · exact hvr.trans ((one_le_inv₀ hv_lead_pos).mpr hv_lead_le1)
    · push Not at hvr
      have hvr_pos : 0 < v r := zero_lt_one.trans hvr
      have hpow_pos : 0 < (v r) ^ (d - 1) := pow_pos hvr_pos (d - 1)
      -- Ultrametric bound on ∑ i ∈ f.support.erase d, (f.coeff i) * r ^ i
      have hultra_sum :
          ∀ S : Finset ℕ, S ⊆ f.support.erase d →
            v (∑ i ∈ S, ((f.coeff i : ℤ) : K) * r ^ i) ≤ (v r) ^ (d - 1) := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro _
          simp [hpow_pos.le]
        | @insert i S hnot ih =>
          intro hsub
          rw [Finset.sum_insert hnot]
          refine (NumberField.FinitePlace.add_le v _ _).trans (max_le ?_
            (ih ((Finset.subset_insert i S).trans hsub)))
          rw [map_mul, map_pow]
          have hi_mem : i ∈ f.support.erase d := hsub (Finset.mem_insert_self i S)
          calc
            v ((f.coeff i : ℤ) : K) * (v r) ^ i
              ≤ 1 * (v r) ^ (d - 1) :=
                mul_le_mul (finitePlace_intCast_le_one v (f.coeff i))
                  (pow_le_pow_right₀ hvr.le (hi_le_pred i hi_mem))
                  (by positivity) zero_le_one
            _ = (v r) ^ (d - 1) := one_mul _
      have hlhs :
          v ((f.coeff d : ℤ) : K) * ((v r) ^ (d - 1) * v r) ≤ (v r) ^ (d - 1) := by
        have hd_eq : (d - 1) + 1 = d := by omega
        calc
          v ((f.coeff d : ℤ) : K) * ((v r) ^ (d - 1) * v r)
            = v (((f.coeff d : ℤ) : K) * r ^ d) := by
              rw [map_mul, map_pow, ← pow_succ, hd_eq]
          _ = v (∑ i ∈ f.support.erase d, ((f.coeff i : ℤ) : K) * r ^ i) := by
              rw [hlead_isolate, map_neg_eq_map]
          _ ≤ (v r) ^ (d - 1) := hultra_sum (f.support.erase d) Finset.Subset.rfl
      have hmul_le :
          (v ((f.coeff d : ℤ) : K) * v r) * (v r) ^ (d - 1) ≤ 1 * (v r) ^ (d - 1) := by
        linarith [hlhs,
          show (v ((f.coeff d : ℤ) : K) * v r) * (v r) ^ (d - 1) =
            v ((f.coeff d : ℤ) : K) * ((v r) ^ (d - 1) * v r) by ring]
      have hcancel := le_of_mul_le_mul_right hmul_le hpow_pos
      calc
        v r = (v ((f.coeff d : ℤ) : K))⁻¹ * (v ((f.coeff d : ℤ) : K) * v r) := by
          field_simp [hv_lead_pos.ne']
        _ ≤ (v ((f.coeff d : ℤ) : K))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hcancel (by positivity)
        _ = (v ((f.coeff d : ℤ) : K))⁻¹ := mul_one _
  -- 3. Global product formula cancellation of |(f.coeff d : ℝ)| and v(f.coeff d)
  let S_fin : Finset (NumberField.FinitePlace K) :=
    (NumberField.FinitePlace.hasFiniteMulSupport hlead_K_ne).toFinset ∪
      (if hr0 : r = 0 then ∅
       else (NumberField.FinitePlace.hasFiniteMulSupport hr0).toFinset)
  have hfp_vec :
      (∏ᶠ v : NumberField.FinitePlace K, finiteNorm v vec_r) =
        ∏ v ∈ S_fin, finiteNorm v vec_r := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
    rw [Function.mem_mulSupport] at hv
    by_cases hr0 : r = 0
    · exfalso
      apply hv
      rw [hfin_vec_eq v, hr0, map_zero, max_eq_left zero_le_one]
    · have hvr_ne1 : v r ≠ 1 := by
        intro h1
        apply hv
        rw [hfin_vec_eq v, h1, max_self]
      refine Finset.mem_coe.mpr (Finset.mem_union_right _ ?_)
      simp only [hr0, ↓reduceDIte]
      exact (Set.Finite.mem_toFinset _).mpr hvr_ne1
  have hfp_lead :
      (∏ᶠ v : NumberField.FinitePlace K, v ((f.coeff d : ℤ) : K)) =
        ∏ v ∈ S_fin, v ((f.coeff d : ℤ) : K) := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
    exact Finset.mem_coe.mpr (Finset.mem_union_left _
      ((Set.Finite.mem_toFinset _).mpr hv))
  have hpf_lead := NumberField.prod_abs_eq_one hlead_K_ne
  have hpf_inf_lead :
      (∏ w : NumberField.InfinitePlace K, (w ((f.coeff d : ℤ) : K)) ^ w.mult) =
        |(f.coeff d : ℝ)| ^ (Module.finrank ℚ K) := by
    calc
      (∏ w : NumberField.InfinitePlace K, (w ((f.coeff d : ℤ) : K)) ^ w.mult)
        = ∏ w : NumberField.InfinitePlace K, |(f.coeff d : ℝ)| ^ w.mult := by
          refine Finset.prod_congr rfl fun w _ => ?_
          rw [infinitePlace_intCast_eq_abs w (f.coeff d)]
      _ = |(f.coeff d : ℝ)| ^ (∑ w : NumberField.InfinitePlace K, w.mult) :=
          Finset.prod_pow_eq_pow_sum Finset.univ (fun w : NumberField.InfinitePlace K => w.mult) _
      _ = |(f.coeff d : ℝ)| ^ (Module.finrank ℚ K) := by
          rw [← NumberField.totalWeight_eq_sum_mult, NumberField.totalWeight_eq_finrank]
  rw [hpf_inf_lead, hfp_lead] at hpf_lead
  have hfin_prod_inv :
      (∏ v ∈ S_fin, (v ((f.coeff d : ℤ) : K))⁻¹) =
        |(f.coeff d : ℝ)| ^ (Module.finrank ℚ K) := by
    rw [Finset.prod_inv_distrib]
    have hprod_pos : 0 < ∏ v ∈ S_fin, v ((f.coeff d : ℤ) : K) :=
      Finset.prod_pos fun v _ => NumberField.FinitePlace.pos_iff.mpr hlead_K_ne
    apply mul_right_cancel₀ hprod_pos.ne'
    rw [inv_mul_cancel₀ hprod_pos.ne', hpf_lead]
  have hrel_le :
      relativeLogHeight vec_r ≤ L1_norm ^ (Module.finrank ℚ K) := by
    unfold relativeLogHeight
    rw [hfp_vec]
    have hinf_le :
        (∏ w : NumberField.InfinitePlace K, (infiniteNorm w vec_r) ^ w.mult) ≤
          (|(f.coeff d : ℝ)| ^ (Module.finrank ℚ K))⁻¹ * L1_norm ^ (Module.finrank ℚ K) := by
      calc
        (∏ w : NumberField.InfinitePlace K, (infiniteNorm w vec_r) ^ w.mult)
          ≤ ∏ w : NumberField.InfinitePlace K,
              (|(f.coeff d : ℝ)|⁻¹ * L1_norm) ^ w.mult := by
            refine Finset.prod_le_prod₀ (fun w _ => by rw [hinf_vec w]; positivity) fun w _ => ?_
            refine pow_le_pow_left₀ (by rw [hinf_vec w]; positivity) ?_ w.mult
            rw [hinf_vec w]
            exact (le_inv_mul_iff₀ (zero_lt_one.trans_le hlead_ge1)).mpr (harch_cauchy w)
        _ = (|(f.coeff d : ℝ)|⁻¹ * L1_norm) ^
              (∑ w : NumberField.InfinitePlace K, w.mult) :=
            Finset.prod_pow_eq_pow_sum Finset.univ (fun w : NumberField.InfinitePlace K => w.mult) _
        _ = (|(f.coeff d : ℝ)| ^ (Module.finrank ℚ K))⁻¹ * L1_norm ^ (Module.finrank ℚ K) := by
            rw [← NumberField.totalWeight_eq_sum_mult, NumberField.totalWeight_eq_finrank,
              mul_pow, inv_pow]
    have hfin_le :
        (∏ v ∈ S_fin, finiteNorm v vec_r) ≤ |(f.coeff d : ℝ)| ^ (Module.finrank ℚ K) := by
      rw [← hfin_prod_inv]
      refine Finset.prod_le_prod₀ (fun v _ => by
        rw [hfin_vec_eq v]; positivity) fun v _ => hfin_gauss v
    calc
      (∏ w : NumberField.InfinitePlace K, (infiniteNorm w vec_r) ^ w.mult) *
          (∏ v ∈ S_fin, finiteNorm v vec_r)
        ≤ ((|(f.coeff d : ℝ)| ^ (Module.finrank ℚ K))⁻¹ * L1_norm ^ (Module.finrank ℚ K)) *
            (|(f.coeff d : ℝ)| ^ (Module.finrank ℚ K)) :=
          mul_le_mul hinf_le hfin_le
            (Finset.prod_nonneg fun v _ => by rw [hfin_vec_eq v]; positivity)
            (by positivity)
      _ = L1_norm ^ (Module.finrank ℚ K) := by
          have hpow_ne : |(f.coeff d : ℝ)| ^ (Module.finrank ℚ K) ≠ 0 :=
            pow_ne_zero _ (zero_lt_one.trans_le hlead_ge1).ne'
          field_simp [hpow_ne]
  have hrel_pos : 0 < relativeLogHeight vec_r := by
    have hne : vec_r ≠ 0 := by
      intro h0
      have h00 : vec_r 0 = 0 := congr_fun h0 0
      simp [vec_r] at h00
    rw [relativeLogHeight_eq_mulHeight hne]
    exact zero_lt_one.trans_le (Height.one_le_mulHeight vec_r)
  unfold formHeight affineHeight
  change Real.log (relativeLogHeight vec_r) / (Module.finrank ℚ K : ℝ) ≤ Real.log L1_norm
  rw [div_le_iff₀ (finrank_rat_cast_pos K)]
  calc
    Real.log (relativeLogHeight vec_r)
      ≤ Real.log (L1_norm ^ (Module.finrank ℚ K)) := Real.log_le_log hrel_pos hrel_le
    _ = Real.log L1_norm * (Module.finrank ℚ K : ℝ) := by
        rw [Real.log_pow]; ring

/-- **Galois-Splitting Multi-Conjugate Subspace Product Identity**:
For any polynomial `f : ℤ[X]` (`2 ≤ f.natDegree`) and real root `α : ℝ` (`Polynomial.aeval α f = 0`),
over the Galois splitting field `E = (f.map (Int.castRingHom ℚ)).SplittingField` there exist
`R ≤ f.natDegree + 1` linear forms `L : Fin R → Fin 2 → E` and local frame selectors `fI, fF` such
that:
1. `Frames L ∅ fI fF` holds,
2. `listHeight L ≤ Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)`, and
3. for **every** coprime integer pair `(p : ℤ, q : ℕ)` (`0 < q`, `Nat.Coprime p.natAbs q`),
   `leftHandSide L ∅ fI fF ![(p : E), (q : E)] =
     ((q : ℝ) * |(p : ℝ) - α * (q : ℝ)| / (max |(p : ℝ)| (q : ℝ)) ^ 2) ^ (Module.finrank ℚ E)`,
   matching the full `[E : ℚ]`-power Subspace exponent without `[E : ℚ]` rational-exponent collapse! -/
theorem splittingField_multiConjugate_subspace_leftHandSide
    {f : ℤ[X]} (hf_deg : 2 ≤ f.natDegree) {α : ℝ} (hα : Polynomial.aeval α f = 0) :
    let E : Type := (f.map (Int.castRingHom ℚ)).SplittingField
    ∃ (R : ℕ) (L : Fin R → Fin 2 → E)
      (fI : NumberField.InfinitePlace E → Fin 2 → Fin R)
      (fF : NumberField.FinitePlace E → Fin 2 → Fin R),
      2 ≤ R ∧ R ≤ f.natDegree + 1 ∧
      Frames L ∅ fI fF ∧
      listHeight L ≤ Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|) ∧
      (|α| ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ)|) ∧
      ∀ (p : ℤ) (q : ℕ), 0 < q → Nat.Coprime p.natAbs q →
        leftHandSide L ∅ fI fF ![(p : E), (q : E)] =
          ((q : ℝ) * |(p : ℝ) - α * (q : ℝ)| /
            (max |(p : ℝ)| (q : ℝ)) ^ 2) ^ (Module.finrank ℚ E) := by
  classical
  intro E
  let g_E : E[X] := (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)
  have hg_E_eq : g_E = f.map (Int.castRingHom E) := by
    dsimp only [g_E]
    rw [Polynomial.map_map]
    congr 1
  have hsplit : g_E.Splits := Polynomial.SplittingField.splits (f.map (Int.castRingHom ℚ))
  let S_roots : Finset E := g_E.roots.toFinset
  have hmatch := exists_splittingField_root_matching_infinitePlace (by omega : 1 ≤ f.natDegree) hα
  -- At least one infinite place exists since [E : ℚ] > 0
  have hne_inf : Nonempty (NumberField.InfinitePlace E) := by
    by_contra h_emp
    rw [not_nonempty_iff] at h_emp
    have hsum : (∑ w : NumberField.InfinitePlace E, w.mult) = Module.finrank ℚ E := by
      rw [← NumberField.totalWeight_eq_sum_mult, NumberField.totalWeight_eq_finrank]
    have h0 : (∑ w : NumberField.InfinitePlace E, w.mult) = 0 := Finset.sum_of_isEmpty _
    have hpos := finrank_rat_pos E
    omega
  obtain ⟨w₀⟩ := hne_inf
  obtain ⟨r₀, hr₀_mem, hr₀_emb⟩ := hmatch w₀
  have hS_card_pos : 1 ≤ S_roots.card := Finset.card_pos.mpr ⟨r₀, hr₀_mem⟩
  have hS_card_le : S_roots.card ≤ f.natDegree := by
    calc
      S_roots.card ≤ g_E.roots.card := Multiset.toFinset_card_le _
      _ = g_E.natDegree := hsplit.natDegree_eq_card_roots.symm
      _ ≤ f.natDegree := by rw [hg_E_eq]; exact Polynomial.natDegree_map_le
  let e_roots : Fin S_roots.card ≃ S_roots := S_roots.equivFin.symm
  let R : ℕ := S_roots.card + 1
  let L : Fin R → Fin 2 → E :=
    Fin.cases ![(0 : E), (1 : E)] (fun s => ![(1 : E), -((e_roots s : S_roots) : E)])
  -- At each infinite place w, select the index s_w with w.embedding (e_roots s_w) = (α : ℂ)
  have hsel_w : ∀ w : NumberField.InfinitePlace E,
      ∃ s : Fin S_roots.card, w.embedding ((e_roots s : S_roots) : E) = (α : ℂ) := by
    intro w
    obtain ⟨r_w, hr_w, hemb_w⟩ := hmatch w
    refine ⟨e_roots.symm ⟨r_w, hr_w⟩, ?_⟩
    simp [hemb_w]
  choose s_w hs_w using hsel_w
  let fI : NumberField.InfinitePlace E → Fin 2 → Fin R :=
    fun w => ![0, Fin.succ (s_w w)]
  let fF : NumberField.FinitePlace E → Fin 2 → Fin R :=
    fun _ => ![0, 0]
  refine ⟨R, L, fI, fF, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · -- 1. Frames L ∅ fI fF
    refine ⟨fun w => ?_, fun v hv => absurd hv (Finset.notMem_empty v)⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : (∑ j : Fin 2, c j • L (fI w j)) 0 = 0 := congr_fun hc 0
    have h1 : (∑ j : Fin 2, c j • L (fI w j)) 1 = 0 := congr_fun hc 1
    simp only [Fin.sum_univ_two, fI, L, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.cases_zero, Fin.cases_succ, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mul_zero, mul_one, zero_add] at h0 h1
    rw [h0, mul_neg, zero_mul, neg_zero, add_zero] at h1
    fin_cases i
    · exact h1
    · exact h0
  · -- 2. listHeight L ≤ Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)
    unfold listHeight
    have : Nonempty (Fin R) := ⟨0⟩
    have hr0_eval : (f.map (Int.castRingHom E)).eval r₀ = 0 := by
      rw [← hg_E_eq]
      exact (Polynomial.IsRoot.def.mp
        (Polynomial.mem_roots'.mp (Multiset.mem_toFinset.mp hr₀_mem)).2)
    have hL1_nn : 0 ≤ Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|) := by
      have hw_r0 := (cauchy_mahler_root_formHeight_le (by omega) hr0_eval).1 w₀
      have _ := hw_r0
      have hlead_ge1 : (1 : ℝ) ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ)| := by
        have hf_ne : f ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hf_deg; omega
        have hd_mem : f.natDegree ∈ f.support := by
          rw [Polynomial.mem_support_iff, Polynomial.coeff_natDegree]
          exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne
        have h1 : (1 : ℤ) ≤ |f.coeff f.natDegree| :=
          Int.one_le_abs (Polynomial.mem_support_iff.mp hd_mem)
        have h1R : (1 : ℝ) ≤ |(f.coeff f.natDegree : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast h1
        exact h1R.trans (Finset.single_le_sum (f := fun i => |(f.coeff i : ℝ)|)
          (fun i _ => abs_nonneg _) hd_mem)
      exact Real.log_nonneg hlead_ge1
    refine ciSup_le fun idx => ?_
    refine Fin.cases ?_ (fun s => ?_) idx
    · -- idx = 0: L 0 = ![0, 1], formHeight ![0, 1] = 0
      dsimp only [L]
      rw [Fin.cases_zero]
      have hvec0 : formHeight ![(0 : E), (1 : E)] = 0 := by
        unfold formHeight affineHeight relativeLogHeight
        have hinf1 : ∀ w : NumberField.InfinitePlace E,
            infiniteNorm w (Fin.cons 1 ![(0 : E), (1 : E)]) = 1 := by
          intro w
          unfold infiniteNorm
          apply le_antisymm
          · refine ciSup_le fun j => ?_
            fin_cases j <;> simp
          · exact Finite.le_ciSup_of_le (0 : Fin 3) (by simp)
        have hfin1 : ∀ v : NumberField.FinitePlace E,
            finiteNorm v (Fin.cons 1 ![(0 : E), (1 : E)]) = 1 := by
          intro v
          unfold finiteNorm
          apply le_antisymm
          · refine ciSup_le fun j => ?_
            fin_cases j <;> simp
          · exact Finite.le_ciSup_of_le (0 : Fin 3) (by simp)
        rw [finprod_eq_one_of_forall_eq_one hfin1, mul_one]
        have hprod1 :
            (∏ w : NumberField.InfinitePlace E,
                (infiniteNorm w (Fin.cons 1 ![(0 : E), (1 : E)])) ^ w.mult) = 1 := by
          refine Finset.prod_eq_one fun w _ => ?_
          rw [hinf1 w, one_pow]
        rw [hprod1, Real.log_one, zero_div]
      rw [hvec0]
      exact hL1_nn
    · -- idx = Fin.succ s: L (Fin.succ s) = ![1, -r_s]
      dsimp only [L]
      rw [Fin.cases_succ]
      have hrs_mem : ((e_roots s : S_roots) : E) ∈ g_E.roots :=
        Multiset.mem_toFinset.mp (e_roots s).2
      have hrs_eval : (f.map (Int.castRingHom E)).eval ((e_roots s : S_roots) : E) = 0 := by
        rw [← hg_E_eq]
        exact (Polynomial.IsRoot.def.mp (Polynomial.mem_roots'.mp hrs_mem).2)
      exact (cauchy_mahler_root_formHeight_le (by omega) hrs_eval).2
  · -- 3. |α| ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ)|
    have hr0_eval : (f.map (Int.castRingHom E)).eval r₀ = 0 := by
      rw [← hg_E_eq]
      exact (Polynomial.IsRoot.def.mp
        (Polynomial.mem_roots'.mp (Multiset.mem_toFinset.mp hr₀_mem)).2)
    have hw0_le := (cauchy_mahler_root_formHeight_le (by omega) hr0_eval).1 w₀
    have hw0_eq : w₀ r₀ = |α| := by
      rw [← NumberField.InfinitePlace.norm_embedding_eq w₀ r₀, hr₀_emb, Complex.norm_real,
        Real.norm_eq_abs]
    rwa [hw0_eq] at hw0_le
  · -- 4. Exact [E : ℚ]-power leftHandSide identity
    intro p q hq hcop
    obtain ⟨_, hinf_x, _, _⟩ := coprime_int_pair_affineHeight_and_orthogonal (K := E) hq hcop
    unfold leftHandSide
    simp only [Finset.prod_empty, mul_one, Fin.prod_univ_two]
    have hw_term : ∀ w : NumberField.InfinitePlace E,
        (w (L (fI w 0) ⬝ᵥ ![(p : E), (q : E)]) / infiniteNorm w ![(p : E), (q : E)]) ^ w.mult *
        (w (L (fI w 1) ⬝ᵥ ![(p : E), (q : E)]) / infiniteNorm w ![(p : E), (q : E)]) ^ w.mult =
          ((q : ℝ) * |(p : ℝ) - α * (q : ℝ)| /
            (max |(p : ℝ)| (q : ℝ)) ^ 2) ^ w.mult := by
      intro w
      rw [← mul_pow, hinf_x w]
      congr 1
      have hdot0 : L (fI w 0) ⬝ᵥ ![(p : E), (q : E)] = (q : E) := by
        simp [fI, L, dotProduct, Fin.sum_univ_two]
      have hdot1 :
          L (fI w 1) ⬝ᵥ ![(p : E), (q : E)] =
            (p : E) - ((e_roots (s_w w) : S_roots) : E) * (q : E) := by
        simp [fI, L, dotProduct, Fin.sum_univ_two]
        ring
      have hw0_val : w (q : E) = (q : ℝ) := by
        have h := infinitePlace_intCast_eq_abs w (q : ℤ)
        rw [Int.cast_natCast] at h
        rw [h, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)]
      have hw1_val :
          w ((p : E) - ((e_roots (s_w w) : S_roots) : E) * (q : E)) =
            |(p : ℝ) - α * (q : ℝ)| := by
        rw [← NumberField.InfinitePlace.norm_embedding_eq w]
        have hp_emb : w.embedding (p : E) = (p : ℂ) := map_intCast w.embedding p
        have hq_emb : w.embedding (q : E) = (q : ℂ) := map_natCast w.embedding q
        rw [map_sub, map_mul, hp_emb, hq_emb, hs_w w]
        have hreal :
            (p : ℂ) - (α : ℂ) * (q : ℂ) = (((p : ℝ) - α * (q : ℝ) : ℝ) : ℂ) := by
          push_cast
          ring
        rw [hreal, Complex.norm_real, Real.norm_eq_abs]
      rw [hdot0, hdot1, hw0_val, hw1_val]
      ring
    calc
      (∏ w : NumberField.InfinitePlace E,
          (w (L (fI w 0) ⬝ᵥ ![(p : E), (q : E)]) / infiniteNorm w ![(p : E), (q : E)]) ^ w.mult *
          (w (L (fI w 1) ⬝ᵥ ![(p : E), (q : E)]) / infiniteNorm w ![(p : E), (q : E)]) ^ w.mult)
        = ∏ w : NumberField.InfinitePlace E,
            ((q : ℝ) * |(p : ℝ) - α * (q : ℝ)| /
              (max |(p : ℝ)| (q : ℝ)) ^ 2) ^ w.mult :=
          Finset.prod_congr rfl fun w _ => hw_term w
      _ = ((q : ℝ) * |(p : ℝ) - α * (q : ℝ)| /
            (max |(p : ℝ)| (q : ℝ)) ^ 2) ^
              (∑ w : NumberField.InfinitePlace E, w.mult) :=
          Finset.prod_pow_eq_pow_sum Finset.univ (fun w : NumberField.InfinitePlace E => w.mult) _
      _ = ((q : ℝ) * |(p : ℝ) - α * (q : ℝ)| /
            (max |(p : ℝ)| (q : ℝ)) ^ 2) ^ (Module.finrank ℚ E) := by
          rw [← NumberField.totalWeight_eq_sum_mult, NumberField.totalWeight_eq_finrank]

/-- `singleBound` monotonicity in the form-count argument `R₁ ≤ R₂`. -/
lemma singleBound_mono_forms {r R₁ R₂ d t : ℕ} (hR : R₁ ≤ R₂) :
    singleBound r R₁ d t ≤ singleBound r R₂ d t := by
  unfold singleBound
  refine Nat.pow_le_pow_right (by norm_num) ?_
  refine Nat.mul_le_mul_right _ ?_
  refine Nat.pow_le_pow_left ?_ _
  omega

/-- Elementary lower bounds on `singleBound 2 R d (2 * n + 1)` (`R ≥ 2`): it strictly exceeds both
`144` and `2 * (n + 1)`. -/
lemma singleBound_two_gt_aux {R d n : ℕ} (hR : 2 ≤ R) :
    144 < singleBound 2 R d (2 * n + 1) ∧
      2 * (n + 1) < singleBound 2 R d (2 * n + 1) := by
  unfold singleBound
  set B_base : ℕ := 16 * (2 + R + 1)
  set K_exp : ℕ := 3 * 2 + 70
  set E_exp : ℕ :=
    B_base ^ K_exp *
      ((d + 1) ^ 7 * (2 * n + 1 + 1) ^ 6 *
        (Nat.log 2 ((d + 1) * (2 * n + 1 + 1)) + 1) ^ 7)
  have h16_pos : 16 ≤ B_base := by dsimp only [B_base]; omega
  have hK_pos : K_exp ≠ 0 := by dsimp only [K_exp]; omega
  have hpow76 : 16 ≤ B_base ^ K_exp := by
    calc
      16 ≤ B_base := h16_pos
      _ ≤ B_base ^ K_exp := Nat.le_self_pow hK_pos B_base
  have hd_pos : 1 ≤ (d + 1) ^ 7 := Nat.one_le_pow _ _ (by omega)
  have hlog_pos : 1 ≤ (Nat.log 2 ((d + 1) * (2 * n + 1 + 1)) + 1) ^ 7 :=
    Nat.one_le_pow _ _ (by omega)
  have hn_pow : 2 * n + 2 ≤ (2 * n + 1 + 1) ^ 6 := by
    have h1 : 2 * n + 2 = 2 * n + 1 + 1 := by omega
    rw [← h1]
    exact Nat.le_self_pow (by decide) (2 * n + 2)
  have hE_ge : 16 * (2 * n + 2) ≤ E_exp := by
    dsimp only [E_exp]
    have hright : 2 * n + 2 ≤
        (d + 1) ^ 7 * (2 * n + 1 + 1) ^ 6 *
          (Nat.log 2 ((d + 1) * (2 * n + 1 + 1)) + 1) ^ 7 := by
      calc
        2 * n + 2 = 1 * (2 * n + 2) * 1 := by ring
        _ ≤ (d + 1) ^ 7 * (2 * n + 1 + 1) ^ 6 *
              (Nat.log 2 ((d + 1) * (2 * n + 1 + 1)) + 1) ^ 7 :=
          Nat.mul_le_mul (Nat.mul_le_mul hd_pos hn_pow) hlog_pos
    exact Nat.mul_le_mul hpow76 hright
  refine ⟨?_, ?_⟩
  · have hE8 : 8 ≤ E_exp := by omega
    have h144 : 144 < 2 ^ 8 := by decide
    exact h144.trans_le (Nat.pow_le_pow_right (by decide) hE8)
  · calc
      2 * (n + 1) < E_exp := by omega
      _ < 2 ^ E_exp := Nat.lt_two_pow_self

/-- **Galois-Splitting Multi-Conjugate Reduction: `EffectiveSubspaceStatement → EffectiveRoth`**:
Assuming Alpöge's `EffectiveSubspaceStatement`, every integer polynomial `f : ℤ[X]` with
`2 ≤ f.natDegree`, every real root `α : ℝ` (`Polynomial.aeval α f = 0`), every exponent parameter
`n : ℕ`, and every coprime rational approximation `(p : ℤ, q : ℕ)` (`0 < q`,
`Nat.Coprime p.natAbs q`) above the explicit splitting-field height threshold satisfies the
effective Roth inequality
`(q : ℝ) ^ (-2 - 1 / (n + 1)) < |α - p / q|`. -/
theorem effectiveSubspace_implies_effective_roth_splittingField
    (hSub : EffectiveSubspaceStatement) :
    ∀ (n : ℕ) (f : ℤ[X]), 2 ≤ f.natDegree →
      ∀ (α : ℝ), Polynomial.aeval α f = 0 →
        ∀ (p : ℤ) (q : ℕ), 0 < q → Nat.Coprime p.natAbs q →
          let E : Type := (f.map (Int.castRingHom ℚ)).SplittingField
          (singleBound 2 (f.natDegree + 1) (Module.finrank ℚ E) (2 * n + 1) : ℝ) *
            (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|) +
              Real.log |(NumberField.discr E : ℝ)|) < Real.log (q : ℝ) →
          (q : ℝ) ^ (-(2 : ℝ) - 1 / ((n : ℝ) + 1)) < |α - (p : ℝ) / (q : ℝ)| := by
  intro n f hf_deg α hα p q hq hcop E hthresh
  obtain ⟨R, L, fI, fF, hR_ge2, hR_le, hFrames, hlist_le, hα_le, hlhs_eq⟩ :=
    splittingField_multiConjugate_subspace_leftHandSide hf_deg hα
  obtain ⟨_, _, haff_x, horth_y⟩ :=
    coprime_int_pair_affineHeight_and_orthogonal (K := E) hq hcop
  set x_E : Fin 2 → E := ![(p : E), (q : E)]
  have hx_ne : x_E ≠ 0 := by
    intro h0
    have hq0 : x_E 1 = 0 := congr_fun h0 1
    dsimp only [x_E] at hq0
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hq0
    exact (Nat.cast_ne_zero.mpr hq.ne') hq0
  set H : ℝ := max |(p : ℝ)| (q : ℝ)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_le_H : (q : ℝ) ≤ H := le_max_right _ _
  have hH_ge1 : (1 : ℝ) ≤ H := hq_ge1.trans hq_le_H
  have hH_pos : 0 < H := zero_lt_one.trans_le hH_ge1
  set L1_norm : ℝ := ∑ i ∈ f.support, |(f.coeff i : ℝ)|
  have hL1_ge1 : (1 : ℝ) ≤ L1_norm := by
    have hf_ne : f ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hf_deg; omega
    have hd_mem : f.natDegree ∈ f.support := by
      rw [Polynomial.mem_support_iff, Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne
    have h1 : (1 : ℤ) ≤ |f.coeff f.natDegree| :=
      Int.one_le_abs (Polynomial.mem_support_iff.mp hd_mem)
    have h1R : (1 : ℝ) ≤ |(f.coeff f.natDegree : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast h1
    exact h1R.trans (Finset.single_le_sum (f := fun i => |(f.coeff i : ℝ)|)
      (fun i _ => abs_nonneg _) hd_mem)
  have hdiscr_nn : 0 ≤ Real.log |(NumberField.discr E : ℝ)| := by
    have hd_ne : NumberField.discr E ≠ 0 := NumberField.discr_ne_zero E
    have hd1 : (1 : ℤ) ≤ |NumberField.discr E| := Int.one_le_abs hd_ne
    have hd1R : (1 : ℝ) ≤ |(NumberField.discr E : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast hd1
    exact Real.log_nonneg hd1R
  have hlist_nn : 0 ≤ listHeight L := by
    unfold listHeight
    let idx0 : Fin R := ⟨0, by omega⟩
    have : Nonempty (Fin R) := ⟨idx0⟩
    have h0_nn : 0 ≤ formHeight (L idx0) := by
      unfold formHeight
      have hne : (Fin.cons 1 (L idx0) : Fin 3 → E) ≠ 0 := by
        intro h0
        have := congr_fun h0 0
        simp at this
      rw [affineHeight_eq_logHeight_div hne]
      exact div_nonneg (Height.logHeight_nonneg _) (finrank_rat_cast_pos E).le
    exact h0_nn.trans (Finite.le_ciSup_of_le idx0 le_rfl)
  -- Extract bounds on singleBound and generalize it to opaque ℝ variables so tactics never unfold it!
  obtain ⟨hSB_gt144_nat, hSB_gt2n_nat⟩ :=
    singleBound_two_gt_aux (R := R) (d := Module.finrank ℚ E) (n := n) hR_ge2
  have hSB_mono_nat :
      singleBound 2 R (Module.finrank ℚ E) (2 * n + 1) ≤
        singleBound 2 (f.natDegree + 1) (Module.finrank ℚ E) (2 * n + 1) :=
    singleBound_mono_forms hR_le
  -- Assume by contradiction |α - p / q| ≤ q ^ (-2 - 1 / (n + 1))
  by_contra hnot_lt
  push Not at hnot_lt
  -- Bound H = max |p| q ≤ (|α| + 1) * q and log (|α| + 1) ≤ 1 + log L1_norm in a singleBound-free context!
  have hH_and_log :
      H ≤ (|α| + 1) * (q : ℝ) ∧ Real.log (|α| + 1) ≤ 1 + Real.log L1_norm := by
    clear hSub hthresh hSB_gt144_nat hSB_gt2n_nat hSB_mono_nat
    have hdiff_le1 : |α - (p : ℝ) / (q : ℝ)| ≤ 1 := by
      refine hnot_lt.trans ?_
      have hexp_np : -(2 : ℝ) - 1 / ((n : ℝ) + 1) ≤ 0 := by
        have hpos_inv : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        linarith
      exact Real.rpow_le_one_of_one_le_of_nonpos hq_ge1 hexp_np
    have hp_le : |(p : ℝ)| ≤ (|α| + 1) * (q : ℝ) := by
      have hdiv_le : |(p : ℝ) / (q : ℝ)| ≤ |α| + 1 := by
        have htri : |(p : ℝ) / (q : ℝ)| ≤ |α| + |(p : ℝ) / (q : ℝ) - α| := by
          have heq : (p : ℝ) / (q : ℝ) = α + ((p : ℝ) / (q : ℝ) - α) := by ring
          conv_lhs => rw [heq]
          exact abs_add_le _ _
        rw [abs_sub_comm] at htri
        linarith
      rw [abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos] at hdiv_le
      exact hdiv_le
    have hH_le_C : H ≤ (|α| + 1) * (q : ℝ) :=
      max_le hp_le (by nlinarith [abs_nonneg α, hq_pos])
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h1 := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hlog_alpha1 : Real.log (|α| + 1) ≤ 1 + Real.log L1_norm := by
      have hle2 : |α| + 1 ≤ 2 * L1_norm := by linarith
      calc
        Real.log (|α| + 1) ≤ Real.log (2 * L1_norm) :=
          Real.log_le_log (by positivity) hle2
        _ = Real.log 2 + Real.log L1_norm :=
          Real.log_mul (by norm_num) (zero_lt_one.trans_le hL1_ge1).ne'
        _ ≤ 1 + Real.log L1_norm := by linarith
    exact ⟨hH_le_C, hlog_alpha1⟩
  obtain ⟨hH_le_C, hlog_alpha1⟩ := hH_and_log
  -- Deduce q * |p - α * q| / H ^ 2 ≤ exp (-(2 + 1 / ((2 * n + 1) + 1)) * log H)
  -- inside a singleBound-free subproof to guarantee zero WHNF unfolding of singleBound
  have hlogq_gt_2n : 2 * ((n : ℝ) + 1) * Real.log (|α| + 1) < Real.log (q : ℝ) := by
    have h2n_lt_SB :
        2 * ((n : ℝ) + 1) <
          (singleBound 2 (f.natDegree + 1) (Module.finrank ℚ E) (2 * n + 1) : ℝ) := by
      have hlt_cur :
          ((2 * (n + 1) : ℕ) : ℝ) <
            (singleBound 2 R (Module.finrank ℚ E) (2 * n + 1) : ℝ) :=
        Nat.cast_lt.mpr hSB_gt2n_nat
      have hcur_le :
          (singleBound 2 R (Module.finrank ℚ E) (2 * n + 1) : ℝ) ≤
            (singleBound 2 (f.natDegree + 1) (Module.finrank ℚ E) (2 * n + 1) : ℝ) :=
        Nat.cast_le.mpr hSB_mono_nat
      have h2n_eq : 2 * ((n : ℝ) + 1) = ((2 * (n + 1) : ℕ) : ℝ) := by
        clear hSub hthresh hSB_gt144_nat hSB_gt2n_nat hSB_mono_nat hlt_cur hcur_le
        push_cast
        ring
      exact h2n_eq.trans_lt (hlt_cur.trans_le hcur_le)
    have h1L_pos : 0 < 1 + Real.log L1_norm :=
      add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg hL1_ge1)
    have hSB_top_nn :
        (0 : ℝ) ≤ (singleBound 2 (f.natDegree + 1) (Module.finrank ℚ E) (2 * n + 1) : ℝ) :=
      Nat.cast_nonneg _
    calc
      2 * ((n : ℝ) + 1) * Real.log (|α| + 1)
        ≤ 2 * ((n : ℝ) + 1) * (1 + Real.log L1_norm) :=
          mul_le_mul_of_nonneg_left hlog_alpha1 (by clear hSub hthresh hSB_gt144_nat hSB_gt2n_nat hSB_mono_nat h2n_lt_SB hSB_top_nn; positivity)
      _ < (singleBound 2 (f.natDegree + 1) (Module.finrank ℚ E) (2 * n + 1) : ℝ) *
            (1 + Real.log L1_norm) :=
          mul_lt_mul_of_pos_right h2n_lt_SB h1L_pos
      _ ≤ (singleBound 2 (f.natDegree + 1) (Module.finrank ℚ E) (2 * n + 1) : ℝ) *
            (1 + Real.log L1_norm + Real.log |(NumberField.discr E : ℝ)|) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hdiscr_nn) hSB_top_nn
      _ < Real.log (q : ℝ) := hthresh
  have hsingle_factor_le :
      (q : ℝ) * |(p : ℝ) - α * (q : ℝ)| / H ^ 2 ≤
        Real.exp (-((2 : ℝ) + 1 / (((2 * n + 1 : ℕ) : ℝ) + 1)) * Real.log H) := by
    clear hSub hthresh hSB_gt144_nat hSB_gt2n_nat hSB_mono_nat
    have hrew : |(p : ℝ) - α * (q : ℝ)| = (q : ℝ) * |α - (p : ℝ) / (q : ℝ)| := by
      have h1 : (p : ℝ) - α * (q : ℝ) = -(q : ℝ) * (α - (p : ℝ) / (q : ℝ)) := by
        field_simp [hq_pos.ne']
        ring
      rw [h1, abs_mul, abs_neg, abs_of_pos hq_pos]
    have hq_prod :
        (q : ℝ) * |(p : ℝ) - α * (q : ℝ)| ≤ (q : ℝ) ^ (-1 / ((n : ℝ) + 1)) := by
      rw [hrew, ← mul_assoc, ← sq]
      calc
        (q : ℝ) ^ 2 * |α - (p : ℝ) / (q : ℝ)|
          ≤ (q : ℝ) ^ 2 * (q : ℝ) ^ (-(2 : ℝ) - 1 / ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hnot_lt (sq_nonneg _)
        _ = (q : ℝ) ^ (((2 : ℕ) : ℝ) + (-(2 : ℝ) - 1 / ((n : ℝ) + 1))) := by
            rw [← Real.rpow_natCast (q : ℝ) 2, ← Real.rpow_add hq_pos]
        _ = (q : ℝ) ^ (-1 / ((n : ℝ) + 1)) := by
            congr 1
            push_cast
            ring
    have hlog_q_vs_H :
        Real.log H / 2 ≤ Real.log (q : ℝ) := by
      have h1 : Real.log H ≤ Real.log (|α| + 1) + Real.log (q : ℝ) := by
        rw [← Real.log_mul (by positivity) hq_pos.ne']
        exact Real.log_le_log hH_pos hH_le_C
      have h2 : Real.log (|α| + 1) ≤ Real.log (q : ℝ) / 2 := by
        have : 2 * Real.log (|α| + 1) ≤ 2 * ((n : ℝ) + 1) * Real.log (|α| + 1) := by
          nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ |α| + 1 by linarith [abs_nonneg α])]
        linarith
      linarith [Real.log_nonneg hq_ge1]
    have hq_rpow_le :
        (q : ℝ) ^ (-1 / ((n : ℝ) + 1)) ≤
          Real.exp (-1 / (((2 * n + 1 : ℕ) : ℝ) + 1) * Real.log H) := by
      rw [Real.rpow_def_of_pos hq_pos]
      apply Real.exp_le_exp.mpr
      have hcast_2n : (((2 * n + 1 : ℕ) : ℝ) + 1) = 2 * ((n : ℝ) + 1) := by
        push_cast; ring
      rw [hcast_2n]
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hdiv_ineq :
          Real.log H / (2 * ((n : ℝ) + 1)) ≤ Real.log (q : ℝ) / ((n : ℝ) + 1) := by
        rw [← div_div]
        exact div_le_div_of_nonneg_right hlog_q_vs_H hn_pos.le
      linarith [show -1 / ((n : ℝ) + 1) * Real.log (q : ℝ) =
          -(Real.log (q : ℝ) / ((n : ℝ) + 1)) by ring,
        show -1 / (2 * ((n : ℝ) + 1)) * Real.log H =
          -(Real.log H / (2 * ((n : ℝ) + 1))) by ring]
    have hH2_eq : H ^ 2 = Real.exp (2 * Real.log H) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hH_pos, Real.rpow_two]
    calc
      (q : ℝ) * |(p : ℝ) - α * (q : ℝ)| / H ^ 2
        ≤ Real.exp (-1 / (((2 * n + 1 : ℕ) : ℝ) + 1) * Real.log H) /
            Real.exp (2 * Real.log H) := by
          rw [hH2_eq]
          exact div_le_div_of_nonneg_right (hq_prod.trans hq_rpow_le) (Real.exp_nonneg _)
      _ = Real.exp (-((2 : ℝ) + 1 / (((2 * n + 1 : ℕ) : ℝ) + 1)) * Real.log H) := by
          rw [← Real.exp_sub]
          congr 1
          ring
  -- Raise to [E : ℚ] to satisfy EffectiveSubspaceStatement's leftHandSide hypothesis
  have hlhs_sub :
      leftHandSide L ∅ fI fF x_E ≤
        Real.exp (-(((2 : ℕ) : ℝ) + 1 / (((2 * n + 1 : ℕ) : ℝ) + 1)) *
          (Module.finrank ℚ E : ℝ) * affineHeight x_E) := by
    rw [hlhs_eq p q hq hcop, haff_x]
    calc
      ((q : ℝ) * |(p : ℝ) - α * (q : ℝ)| / H ^ 2) ^ (Module.finrank ℚ E)
        ≤ (Real.exp (-((2 : ℝ) + 1 / (((2 * n + 1 : ℕ) : ℝ) + 1)) * Real.log H)) ^
            (Module.finrank ℚ E) :=
          pow_le_pow_left₀ (div_nonneg (mul_nonneg hq_pos.le (abs_nonneg _)) (sq_nonneg _))
            hsingle_factor_le _
      _ = Real.exp (-(((2 : ℕ) : ℝ) + 1 / (((2 * n + 1 : ℕ) : ℝ) + 1)) *
            (Module.finrank ℚ E : ℝ) * Real.log H) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
  -- Verify height threshold hypothesis for EffectiveSubspaceStatement without rw/kabstract on singleBound!
  have hSB_mono :
      (singleBound 2 R (Module.finrank ℚ E) (2 * n + 1) : ℝ) ≤
        (singleBound 2 (f.natDegree + 1) (Module.finrank ℚ E) (2 * n + 1) : ℝ) :=
    Nat.cast_le.mpr hSB_mono_nat
  have hempty_sum_eq :
      1 + listHeight L + Real.log |(NumberField.discr E : ℝ)| +
        (∑ v ∈ (∅ : Finset (NumberField.FinitePlace E)),
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
      1 + listHeight L + Real.log |(NumberField.discr E : ℝ)| := by
    rw [Finset.sum_empty, add_zero]
  have hfac_le_full :
      1 + listHeight L + Real.log |(NumberField.discr E : ℝ)| +
        (∑ v ∈ (∅ : Finset (NumberField.FinitePlace E)),
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
      1 + Real.log L1_norm + Real.log |(NumberField.discr E : ℝ)| := by
    refine hempty_sum_eq.trans_le ?_
    clear hSub hthresh hSB_gt144_nat hSB_gt2n_nat hSB_mono_nat hSB_mono
    linarith
  have hfac_nn_full :
      0 ≤ 1 + listHeight L + Real.log |(NumberField.discr E : ℝ)| +
        (∑ v ∈ (∅ : Finset (NumberField.FinitePlace E)),
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) :=
    (add_nonneg (add_nonneg zero_le_one hlist_nn) hdiscr_nn).trans_eq hempty_sum_eq.symm
  have haff_gt_H :
      (singleBound 2 R (Module.finrank ℚ E) (2 * n + 1) : ℝ) *
        (1 + listHeight L + Real.log |(NumberField.discr E : ℝ)| +
          ∑ v ∈ (∅ : Finset (NumberField.FinitePlace E)),
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) < Real.log H :=
    ((mul_le_mul hSB_mono hfac_le_full hfac_nn_full (Nat.cast_nonneg _)).trans_lt
      hthresh).trans_le (Real.log_le_log hq_pos hq_le_H)
  have haff_gt :
      (singleBound 2 R (Module.finrank ℚ E) (2 * n + 1) : ℝ) *
        (1 + listHeight L + Real.log |(NumberField.discr E : ℝ)| +
          ∑ v ∈ (∅ : Finset (NumberField.FinitePlace E)),
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) <
        affineHeight x_E :=
    haff_gt_H.trans_eq haff_x.symm
  -- Apply EffectiveSubspaceStatement and derive contradiction via orthogonal hyperplane rigidity!
  obtain ⟨y, hy_ne, hy_orth, hy_aff⟩ :=
    hSub 2 R (2 * n + 1) E L ∅ fI fF le_rfl hFrames x_E hx_ne hlhs_sub haff_gt
  have hy_aff_H : Real.log H ≤ (4 : ℝ) ^ 2 * ((2 : ℝ) + 1) ^ 2 * (1 + listHeight L) :=
    (horth_y y hy_ne hy_orth).symm.trans_le hy_aff
  have h144_lt :
      ((4 : ℝ) ^ 2 * ((2 : ℝ) + 1) ^ 2) * (1 + listHeight L) < Real.log H := by
    have h144_eq : (4 : ℝ) ^ 2 * ((2 : ℝ) + 1) ^ 2 = ((144 : ℕ) : ℝ) := by
      clear hSub hthresh hSB_gt144_nat hSB_gt2n_nat hSB_mono_nat hSB_mono haff_gt_H haff_gt hy_aff
      norm_num
    have h144_SB :
        (4 : ℝ) ^ 2 * ((2 : ℝ) + 1) ^ 2 <
          (singleBound 2 R (Module.finrank ℚ E) (2 * n + 1) : ℝ) :=
      h144_eq.trans_lt (Nat.cast_lt.mpr hSB_gt144_nat)
    have h1L_pos : 0 < 1 + listHeight L := add_pos_of_pos_of_nonneg zero_lt_one hlist_nn
    have h1L_le_full :
        1 + listHeight L ≤
          1 + listHeight L + Real.log |(NumberField.discr E : ℝ)| +
            (∑ v ∈ (∅ : Finset (NumberField.FinitePlace E)),
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) :=
      (le_add_of_nonneg_right hdiscr_nn).trans_eq hempty_sum_eq.symm
    exact ((mul_lt_mul_of_pos_right h144_SB h1L_pos).trans_le
      (mul_le_mul_of_nonneg_left h1L_le_full (Nat.cast_nonneg _))).trans haff_gt_H
  exact absurd hy_aff_H (not_le_of_gt h144_lt)

/-- **Quantitative Degree-Exponent Separation (`EffectiveSubspace` Splitting-Field Lift vs.
Direct `EffectiveRoth`)**:
For every algebraic degree `d ≥ 2` and approximation parameter `n : ℕ`, even in the minimal Galois
case `[E : ℚ] = d` with `R = d + 1` forms, the splitting-field Subspace height threshold
`singleBound 2 (d + 1) d (2 * n + 1)` strictly exceeds `(rothExplicitThreshold d n) ^ (d ^ 7)` (and
a fortiori `rothExplicitThreshold d n`). Thus Alpöge's polylogarithmic-in-`d` height threshold in
`EffectiveRothStatement` cannot be obtained by black-box splitting-field lifting of
`EffectiveSubspaceStatement`. -/
theorem galois_splitting_subspace_vs_roth_threshold_gap
    (d n : ℕ) (hd : 2 ≤ d) :
    rothExplicitThreshold d n < singleBound 2 (d + 1) d (2 * n + 1) ∧
      (rothExplicitThreshold d n) ^ (d ^ 7) < singleBound 2 (d + 1) d (2 * n + 1) := by
  unfold rothExplicitThreshold singleBound
  rw [← pow_mul]
  set K_roth : ℕ := 64
  set B_sub : ℕ := 16 * (2 + (d + 1) + 1)
  set K_sub : ℕ := 3 * 2 + 70
  set E_roth : ℕ :=
    2 ^ K_roth * (n + 1) ^ 6 * (Nat.log 2 (d * (n + 1)) + 2) ^ 5
  set E_sub : ℕ :=
    B_sub ^ K_sub *
      ((d + 1) ^ 7 * (2 * n + 1 + 1) ^ 6 *
        (Nat.log 2 ((d + 1) * (2 * n + 1 + 1)) + 1) ^ 7)
  -- 1. 2 ^ 64 < (16 * (d + 4)) ^ 76 without WHNF unfolding of large powers!
  have h1 : 2 ^ K_roth < B_sub ^ K_sub := by
    have h16 : (2 : ℕ) ^ 4 ≤ B_sub := by dsimp only [B_sub]; omega
    have hpow4 : (2 : ℕ) ^ (4 * K_sub) ≤ B_sub ^ K_sub := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left h16 K_sub
    have hlt_exp : K_roth < 4 * K_sub := by dsimp only [K_roth, K_sub]; omega
    exact (Nat.pow_lt_pow_right (by decide) hlt_exp).trans_le hpow4
  -- 2. (n + 1) ^ 6 ≤ (2 * n + 2) ^ 6
  have h2 : (n + 1) ^ 6 ≤ (2 * n + 1 + 1) ^ 6 :=
    Nat.pow_le_pow_left (by omega) 6
  -- 3. (Nat.log 2 (d * (n + 1)) + 2) ^ 5 ≤ (Nat.log 2 ((d + 1) * (2 * n + 2)) + 1) ^ 7
  have hlog_step :
      Nat.log 2 (d * (n + 1)) + 2 ≤
        Nat.log 2 ((d + 1) * (2 * n + 1 + 1)) + 1 := by
    have hdn_pos : 0 < d * (n + 1) := Nat.mul_pos (by omega) (by omega)
    have hmul2 : 2 * (d * (n + 1)) ≤ (d + 1) * (2 * n + 1 + 1) := by nlinarith
    have hlog_mul : Nat.log 2 (2 * (d * (n + 1))) = Nat.log 2 (d * (n + 1)) + 1 := by
      rw [mul_comm, Nat.log_mul_base (by decide) hdn_pos.ne']
    have hlog_mono :
        Nat.log 2 (2 * (d * (n + 1))) ≤ Nat.log 2 ((d + 1) * (2 * n + 1 + 1)) :=
      Nat.log_mono_right hmul2
    omega
  have h3 :
      (Nat.log 2 (d * (n + 1)) + 2) ^ 5 ≤
        (Nat.log 2 ((d + 1) * (2 * n + 1 + 1)) + 1) ^ 7 := by
    calc
      (Nat.log 2 (d * (n + 1)) + 2) ^ 5
        ≤ (Nat.log 2 ((d + 1) * (2 * n + 1 + 1)) + 1) ^ 5 :=
          Nat.pow_le_pow_left hlog_step 5
      _ ≤ (Nat.log 2 ((d + 1) * (2 * n + 1 + 1)) + 1) ^ 7 :=
          Nat.pow_le_pow_right (by omega) (by decide)
  -- 4. d ^ 7 < (d + 1) ^ 7
  have h4 : d ^ 7 < (d + 1) ^ 7 :=
    Nat.pow_lt_pow_left (by omega) (by decide)
  have hE_lt : E_roth * d ^ 7 < E_sub := by
    dsimp only [E_roth, E_sub]
    have hright_lt :
        (n + 1) ^ 6 * (Nat.log 2 (d * (n + 1)) + 2) ^ 5 * d ^ 7 <
          (d + 1) ^ 7 * (2 * n + 1 + 1) ^ 6 *
            (Nat.log 2 ((d + 1) * (2 * n + 1 + 1)) + 1) ^ 7 := by
      calc
        (n + 1) ^ 6 * (Nat.log 2 (d * (n + 1)) + 2) ^ 5 * d ^ 7
          = d ^ 7 * ((n + 1) ^ 6 * (Nat.log 2 (d * (n + 1)) + 2) ^ 5) := by ring
        _ < (d + 1) ^ 7 * ((n + 1) ^ 6 * (Nat.log 2 (d * (n + 1)) + 2) ^ 5) := by
            have hpos_mid : 0 < (n + 1) ^ 6 * (Nat.log 2 (d * (n + 1)) + 2) ^ 5 :=
              Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
            exact Nat.mul_lt_mul_of_pos_right h4 hpos_mid
        _ = (d + 1) ^ 7 * (n + 1) ^ 6 * (Nat.log 2 (d * (n + 1)) + 2) ^ 5 := by ring
        _ ≤ (d + 1) ^ 7 * (2 * n + 1 + 1) ^ 6 *
              (Nat.log 2 ((d + 1) * (2 * n + 1 + 1)) + 1) ^ 7 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h3
    calc
      2 ^ K_roth * (n + 1) ^ 6 * (Nat.log 2 (d * (n + 1)) + 2) ^ 5 * d ^ 7
        = 2 ^ K_roth * ((n + 1) ^ 6 * (Nat.log 2 (d * (n + 1)) + 2) ^ 5 * d ^ 7) := by ring
      _ < B_sub ^ K_sub * ((n + 1) ^ 6 * (Nat.log 2 (d * (n + 1)) + 2) ^ 5 * d ^ 7) := by
          refine Nat.mul_lt_mul_of_pos_right h1 ?_
          exact Nat.mul_pos
            (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
            (Nat.pow_pos (by omega))
      _ < B_sub ^ K_sub *
            ((d + 1) ^ 7 * (2 * n + 1 + 1) ^ 6 *
              (Nat.log 2 ((d + 1) * (2 * n + 1 + 1)) + 1) ^ 7) :=
          Nat.mul_lt_mul_of_pos_left hright_lt (Nat.pow_pos (by dsimp only [B_sub]; omega))
  have hd7_ge1 : 1 ≤ d ^ 7 := Nat.one_le_pow 7 d (by omega)
  have hE_base_lt : E_roth < E_sub :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right E_roth (by omega)) hE_lt
  exact ⟨Nat.pow_lt_pow_right (by decide) hE_base_lt,
    Nat.pow_lt_pow_right (by decide) hE_lt⟩

end TruthMines.AdelicCasoratianAndUniformAbc
