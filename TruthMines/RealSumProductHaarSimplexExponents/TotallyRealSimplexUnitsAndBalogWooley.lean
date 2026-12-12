import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.Units.Regulator
import TruthMines.RealSumProductHaarSimplexExponents.HaarLatticeDoublingAndTraceSimplex

/-!
# Totally Real Haar-Simplex Unit Sets and Linear-Regulator Balog–Wooley Constructions

This module applies the Haar-expectation lattice doubling theorem, exact orthant-simplex volume,
and unimodular trace-zero anisotropic box packing from
`HaarLatticeDoublingAndTraceSimplex.lean` to arbitrary totally real number fields `K` of degree
`d = finrank ℚ K ≥ 2`, improving the core algebraic-number-theoretic construction of
T. F. Bloom, W. Sawin, C. Schildkraut, and D. Zhelezov (*The sum-product conjecture is false for
real numbers*, `arXiv:2605.28781`, May 2026):

1. **Unimodular Anisotropic Algebraic-Integer Packing & Two-Sided Minkowski Boxes
   (`totallyReal_prod_abs_diff_ge_one`, `card_anisotropic_ringOfIntegers_le`,
   `card_additiveIntegerBox_mul_sqrt_discr_ge`)**:
   Proves from the product formula `∏_w |σ_w(α - β)| = |N_{K/ℚ}(α - β)| ≥ 1` that any finite
   subset `S ⊆ K` of algebraic integers satisfying `w a ≤ R * exp (u w)` with `∑ w, u w = 0` has
   cardinality at most `(2 * R + 3) ^ d`, completely eliminating any dependence on the shift `u`.
2. **Total-Positivity Rational `[5/13, 13/5]` Unit Separation
   (`totallyReal_pos_unit_eq_one_of_five_thirteenths_thirteen_fifths`)**:
   Exploiting the automatic total positivity of ratios `p₂ / p₁` of elements in
   `9 M + B^+(K, 4 M)`, traps `u + u⁻¹ - 2 ∈ 𝓞 K` inside `[0, 64 / 65]` across all real places to
   force `u = 1`, nearly doubling the admissible relative box width from `0.236` (`arXiv:2605.28781`
   §5) to `4 / 9 ≈ 0.444`.
3. **Haar-Simplex Unit Set with `2^d` Doubling & Base-`e` Volume Gain
   (`exists_haarSimplex_unitSet`)**:
   Constructs for every totally real field `K` (`d ≥ 2`) and `Y > 0` a finite unit set
   `G ⊆ (𝓞 K)ˣ` and a trace-zero shift `u : InfinitePlace K → ℝ` (`∑ w, u w = 0`) such that:
   - `((d : ℝ) * Y) ^ (d - 1) / (d - 1)! ≤ #G * regulator K`,
   - `#(G * G) ≤ 2 ^ d * #G` (removing both `regulator K` and unit-separation constants from the
     multiplicative doubling ratio), and
   - `∀ g ∈ G, ∀ w, w (g : K) ≤ exp (u w + Y)`.
4. **Unconditional Linear-Regulator Balog–Wooley Construction & Non-Degenerate Unit-Sum Bounds
   (`exists_haarSimplex_balogWooley_set`, `exists_positive_simplex_unit_solutions`)**:
   Reduces the productset loss in `arXiv:2605.28781` Lemma 4.1 from quadratic `R_K^2` to linear
   `R_K^1` with doubling constant `2^d`, and establishes a simplex-boosted lower bound on
   automatically non-degenerate positive solutions to `z₁ + ⋯ + z_k = 1`.
-/

set_option autoImplicit false

namespace TruthMines.RealSumProductHaarSimplexExponents

open scoped Classical Finset Pointwise BigOperators ENNReal NumberField
open MeasureTheory NumberField

/-! ## Section 1: Totally Real Embeddings, Anisotropic Integer Packing, and Minkowski Boxes -/

/-- Over a totally real number field `K`, the real embedding associated to `w : InfinitePlace K`. -/
noncomputable def totallyRealEmbedding
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] (w : InfinitePlace K) : K →+* ℝ :=
  InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)

lemma abs_totallyRealEmbedding_apply
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K] (w : InfinitePlace K) (x : K) :
    |totallyRealEmbedding K w x| = w x := by
  simpa [totallyRealEmbedding, Real.norm_eq_abs] using
    InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal w) x

lemma card_infinitePlace_eq_finrank
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] :
    Fintype.card (InfinitePlace K) = Module.finrank ℚ K := by
  rw [IsTotallyReal.finrank K, InfinitePlace.nrRealPlaces]
  exact (Fintype.card_congr
    (Equiv.subtypeUnivEquiv (fun w : InfinitePlace K => IsTotallyReal.isReal w))).symm

lemma totallyReal_place_neg
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K] (w : InfinitePlace K) (x : K) :
    w (-x) = w x := by
  rw [← abs_totallyRealEmbedding_apply w (-x), ← abs_totallyRealEmbedding_apply w x,
    map_neg, abs_neg]

lemma totallyReal_place_add_le
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K] (w : InfinitePlace K) (x y : K) :
    w (x + y) ≤ w x + w y := by
  rw [← abs_totallyRealEmbedding_apply w (x + y), ← abs_totallyRealEmbedding_apply w x,
    ← abs_totallyRealEmbedding_apply w y, map_add]
  exact abs_add_le _ _

/-- Product-formula norm lower bound for distinct algebraic integers in a totally real field:
`1 ≤ ∏ w : InfinitePlace K, |σ_w(α) - σ_w(β)|`. -/
theorem totallyReal_prod_abs_diff_ge_one
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
    {α β : 𝓞 K} (hne : α ≠ β) :
    (1 : ℝ) ≤ ∏ w : InfinitePlace K,
      |totallyRealEmbedding K w (α : K) - totallyRealEmbedding K w (β : K)| := by
  have hprod_eq :
      (∏ w : InfinitePlace K,
        |totallyRealEmbedding K w (α : K) - totallyRealEmbedding K w (β : K)|) =
      |(Algebra.norm ℚ (((α - β : 𝓞 K) : K)) : ℝ)| := by
    have hterm : ∀ w : InfinitePlace K,
        |totallyRealEmbedding K w (α : K) - totallyRealEmbedding K w (β : K)| =
          w (((α - β : 𝓞 K) : K)) ^ InfinitePlace.mult w := by
      intro w
      rw [IsTotallyReal.mult_eq w, pow_one, ← abs_totallyRealEmbedding_apply]
      push_cast
      rw [map_sub]
    simp_rw [hterm]
    simpa using InfinitePlace.prod_eq_abs_norm (((α - β : 𝓞 K) : K))
  rw [hprod_eq]
  have hsub_ne : (α - β : 𝓞 K) ≠ 0 := sub_ne_zero.mpr hne
  rw [← Algebra.coe_norm_int, Rat.cast_intCast, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hsub_ne)

/-- **Unimodular Trace-Zero Anisotropic Algebraic-Integer Packing Bound**:
Any finite set `S : Finset K` of algebraic integers satisfying `w a ≤ R * exp (u w)` across all
infinite places `w` with `∑ w, u w = 0` (`0 ≤ R`) has cardinality at most
`(2 * R + 3) ^ finrank ℚ K`. -/
theorem card_anisotropic_ringOfIntegers_le
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
    (S : Finset K) (u : InfinitePlace K → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hsum : ∑ w : InfinitePlace K, u w = 0)
    (hint : ∀ a ∈ S, ∃ α : 𝓞 K, (α : K) = a)
    (hbox : ∀ a ∈ S, ∀ w : InfinitePlace K, w a ≤ R * Real.exp (u w)) :
    (S.card : ℝ) ≤ (2 * R + 3) ^ Module.finrank ℚ K := by
  classical
  have hbd := card_unimodularRescaled_one_separated_le
    S (fun a w => totallyRealEmbedding K w a) u hR hsum
    (fun a ha w => by
      rw [abs_totallyRealEmbedding_apply]
      exact hbox a ha w)
    (fun a ha b hb hab => by
      rcases hint a ha with ⟨α, rfl⟩
      rcases hint b hb with ⟨β, rfl⟩
      have hne : α ≠ β := fun h => hab (by rw [h])
      exact totallyReal_prod_abs_diff_ge_one hne)
  rwa [card_infinitePlace_eq_finrank K] at hbd

/-- Over a totally real number field `K`, the covolume of `mixedEmbedding.integerLattice K` is
`√|discr K|`. -/
theorem totallyReal_covolume_integerLattice
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] :
    ZLattice.covolume (mixedEmbedding.integerLattice K) =
      Real.sqrt |(NumberField.discr K : ℝ)| := by
  rw [mixedEmbedding.covolume_integerLattice, IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero,
    one_mul]

/-- Injective ring-of-integers map into `mixedSpace K`. -/
noncomputable def intToMixed (K : Type*) [Field K] [NumberField K] :
    𝓞 K → mixedEmbedding.mixedSpace K :=
  fun α => mixedEmbedding K (α : K)

lemma intToMixed_injective (K : Type*) [Field K] [NumberField K] :
    Function.Injective (intToMixed K) :=
  fun _ _ h => RingOfIntegers.ext (mixedEmbedding_injective K h)

lemma mem_integerLattice_iff_exists_intToMixed
    {K : Type*} [Field K] [NumberField K] (v : mixedEmbedding.mixedSpace K) :
    v ∈ mixedEmbedding.integerLattice K ↔ ∃ α : 𝓞 K, intToMixed K α = v :=
  Iff.rfl

lemma totallyReal_norm_mixedEmbedding_eq_iff_le
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
    (x : K) {X : ℝ} (_hX : 0 ≤ X) :
    ‖mixedEmbedding K x‖ ≤ X ↔ ∀ w : InfinitePlace K, w x ≤ X := by
  rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
  simp only [Finset.sup'_le_iff, Finset.mem_univ, forall_true_left,
    mixedEmbedding.normAtPlace_apply]

lemma setFinite_additiveIntegerBox
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] (X : ℝ) :
    {α : 𝓞 K | ∀ w : InfinitePlace K, w (α : K) ≤ X}.Finite := by
  by_cases hX : 0 ≤ X
  · have hlat :=
      ZSpan.setFinite_inter (mixedEmbedding.latticeBasis K)
        (Metric.isBounded_closedBall (x := (0 : mixedEmbedding.mixedSpace K)) (r := X))
    rw [mixedEmbedding.span_latticeBasis K] at hlat
    refine (hlat.preimage (intToMixed_injective K).injOn).subset ?_
    intro α hα
    refine ⟨?_, ⟨α, rfl⟩⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖mixedEmbedding K (α : K)‖ ≤ X
    rw [totallyReal_norm_mixedEmbedding_eq_iff_le (α : K) hX]
    exact hα
  · obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
    convert Set.finite_empty
    ext α
    simp only [Set.mem_empty_iff_false, iff_false]
    intro h
    have h0 : 0 ≤ w₀ (α : K) := apply_nonneg w₀ (α : K)
    have h1 : w₀ (α : K) ≤ X := h w₀
    linarith

/-- **The Additive Minkowski Integer Box `B^+(K, X)`**:
`{α ∈ 𝓞 K : ∀ w : InfinitePlace K, w (α : K) ≤ X}`. -/
noncomputable def additiveIntegerBox
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] (X : ℝ) : Finset (𝓞 K) :=
  (setFinite_additiveIntegerBox K X).toFinset

theorem mem_additiveIntegerBox_iff
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K] (X : ℝ) (α : 𝓞 K) :
    α ∈ additiveIntegerBox K X ↔ ∀ w : InfinitePlace K, w (α : K) ≤ X := by
  simp [additiveIntegerBox]

/-- **Upper Bound on `#B^+(K, X)`**:
For every totally real number field `K` and `0 ≤ X`,
`((additiveIntegerBox K X).card : ℝ) ≤ (2 * X + 3) ^ Module.finrank ℚ K`. -/
theorem card_additiveIntegerBox_le
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] {X : ℝ} (hX : 0 ≤ X) :
    ((additiveIntegerBox K X).card : ℝ) ≤ (2 * X + 3) ^ Module.finrank ℚ K := by
  classical
  let S : Finset K := (additiveIntegerBox K X).image (fun α : 𝓞 K => (α : K))
  have hcard : S.card = (additiveIntegerBox K X).card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  rw [← hcard]
  simpa using card_anisotropic_ringOfIntegers_le S (fun _ => (0 : ℝ)) hX (by simp)
    (fun a ha => by
      rcases Finset.mem_image.mp ha with ⟨α, _, rfl⟩
      exact ⟨α, rfl⟩)
    (fun a ha w => by
      rcases Finset.mem_image.mp ha with ⟨α, hα, rfl⟩
      simpa using (mem_additiveIntegerBox_iff X α).mp hα w)

/-- **Lower Bound on `#B^+(K, X)` via Multi-Point Blichfeldt**:
For every totally real number field `K` and `0 ≤ X`,
`X ^ Module.finrank ℚ K ≤ ((additiveIntegerBox K X).card : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)|`. -/
theorem card_additiveIntegerBox_mul_sqrt_discr_ge
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] {X : ℝ} (hX : 0 ≤ X) :
    X ^ Module.finrank ℚ K ≤
      ((additiveIntegerBox K X).card : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)| := by
  classical
  let Ω₁ : Set ({w : InfinitePlace K // InfinitePlace.IsReal w} → ℝ) :=
    Set.pi Set.univ fun _ => Set.Icc (-(X / 2)) (X / 2)
  let Ω₂ : Set ({w : InfinitePlace K // InfinitePlace.IsComplex w} → ℂ) := Set.univ
  let Ω : Set (mixedEmbedding.mixedSpace K) := Ω₁ ×ˢ Ω₂
  have hΩ_meas : MeasurableSet Ω :=
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).prod MeasurableSet.univ
  have h_empty_c : IsEmpty {w : InfinitePlace K // InfinitePlace.IsComplex w} := by
    refine ⟨fun ⟨w, hw⟩ => ?_⟩
    exact InfinitePlace.not_isReal_iff_isComplex.mpr hw (IsTotallyReal.isReal w)
  have hΩ₂_vol : volume Ω₂ = 1 := by
    rw [volume_pi, Measure.pi_of_empty]
    simp [Ω₂]
  have hΩ₁_vol : volume Ω₁ = (ENNReal.ofReal X) ^ Module.finrank ℚ K := by
    rw [volume_pi_pi, Finset.prod_const, Finset.card_univ, Real.volume_Icc]
    have hlen : X / 2 - -(X / 2) = X := by ring
    rw [hlen, ← InfinitePlace.nrRealPlaces, ← IsTotallyReal.finrank K]
  have hΩ_vol : (volume Ω).toReal = X ^ Module.finrank ℚ K := by
    have hprod : volume Ω = volume Ω₁ * volume Ω₂ := Measure.prod_prod Ω₁ Ω₂
    rw [hprod, hΩ₂_vol, mul_one, hΩ₁_vol, ENNReal.toReal_pow, ENNReal.toReal_ofReal hX]
  let S : Finset (mixedEmbedding.mixedSpace K) :=
    (additiveIntegerBox K X).image (intToMixed K)
  have hS_card : S.card = (additiveIntegerBox K X).card :=
    Finset.card_image_of_injective _ (intToMixed_injective K)
  have hsub : ∀ x ∈ Ω, ∀ y ∈ Ω,
      x - y ∈ (mixedEmbedding.integerLattice K : Set (mixedEmbedding.mixedSpace K)) →
      x - y ∈ (S : Set (mixedEmbedding.mixedSpace K)) := by
    intro x hx y hy hxy
    rcases (mem_integerLattice_iff_exists_intToMixed (x - y)).mp hxy with ⟨α, hα⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨α, (mem_additiveIntegerBox_iff X α).mpr ?_, hα⟩
    intro w
    let wr : {w : InfinitePlace K // InfinitePlace.IsReal w} := ⟨w, IsTotallyReal.isReal w⟩
    have hx_w : x.1 wr ∈ Set.Icc (-(X / 2)) (X / 2) := hx.1 wr trivial
    have hy_w : y.1 wr ∈ Set.Icc (-(X / 2)) (X / 2) := hy.1 wr trivial
    have hcomp : (intToMixed K α).1 wr = x.1 wr - y.1 wr := by
      rw [hα]
      rfl
    have hemb : (intToMixed K α).1 wr = totallyRealEmbedding K w (α : K) := by
      simp [intToMixed, totallyRealEmbedding, wr]
    rw [← abs_totallyRealEmbedding_apply w (α : K), ← hemb, hcomp, abs_le]
    exact ⟨by linarith [hx_w.1, hy_w.2], by linarith [hx_w.2, hy_w.1]⟩
  have hblich := zLattice_measure_toReal_le_card_sub_mul_covolume
    (mixedEmbedding.integerLattice K) Ω hΩ_meas S hsub
  rwa [hΩ_vol, hS_card, totallyReal_covolume_integerLattice K] at hblich

/-! ## Section 2: Sharpened Total-Positivity Rational `[5/13, 13/5]` Unit Separation -/

/-- **Sharpened Total-Positivity Rational Unit Separation Lemma**:
If a unit `u ∈ (𝓞 K)ˣ` in a totally real number field `K` satisfies
`5 / 13 ≤ σ_w(u) ≤ 13 / 5` across every real embedding `σ_w`, then `u = 1` (trapping
`u + u⁻¹ - 2 ∈ 𝓞 K` inside `[0, 64 / 65] ⊂ [0, 1)`, nearly doubling the relative shift width of
`arXiv:2605.28781` §5 from `0.236` to `4 / 9`). -/
theorem totallyReal_pos_unit_eq_one_of_five_thirteenths_thirteen_fifths
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K] (u : (𝓞 K)ˣ)
    (hu : ∀ w : InfinitePlace K,
      (5 / 13 : ℝ) ≤ totallyRealEmbedding K w (u : K) ∧
        totallyRealEmbedding K w (u : K) ≤ 13 / 5) :
    u = 1 := by
  let β : 𝓞 K := (u : 𝓞 K) + ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) - 2
  have hβ_lt_one : ∀ w : InfinitePlace K, w (β : K) < 1 := by
    intro w
    let σ := totallyRealEmbedding K w
    let t : ℝ := σ (u : K)
    have ht_lo : (5 / 13 : ℝ) ≤ t := (hu w).1
    have ht_hi : t ≤ 13 / 5 := (hu w).2
    have ht_pos : 0 < t := by linarith
    have hu_inv : σ (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = t⁻¹ := by
      have hmul : t * σ (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
        dsimp [t]
        rw [← map_mul]
        have h1 : ((u : 𝓞 K) : K) * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
          norm_cast
          exact Units.mul_inv u
        rw [h1, map_one]
      exact eq_inv_of_mul_eq_one_right hmul
    have hσβ : σ (β : K) = t + t⁻¹ - 2 := by
      dsimp [β]
      push_cast
      rw [map_sub, map_add, hu_inv]
      have h2 : σ ((2 : 𝓞 K) : K) = 2 := by
        change σ (2 : K) = 2
        exact map_ofNat σ 2
      rw [h2]
    have hnonneg : 0 ≤ t + t⁻¹ - 2 := by
      have hsq : 0 ≤ (t - 1) ^ 2 / t := div_nonneg (sq_nonneg (t - 1)) ht_pos.le
      have hexp : (t - 1) ^ 2 / t = t + t⁻¹ - 2 := by
        field_simp [ht_pos.ne']
        ring
      linarith
    have hupper : t + t⁻¹ - 2 ≤ 64 / 65 := by
      rw [← sub_nonpos]
      have hmul_le : t * (t + t⁻¹ - 2 - 64 / 65) ≤ 0 := by
        have hident : t * (t + t⁻¹ - 2 - 64 / 65) = (t - 5 / 13) * (t - 13 / 5) := by
          field_simp [ht_pos.ne']
          ring
        rw [hident]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      exact nonpos_of_mul_nonpos_right hmul_le ht_pos
    rw [← abs_totallyRealEmbedding_apply w (β : K)]
    change |σ (β : K)| < 1
    rw [hσβ, abs_of_nonneg hnonneg]
    linarith
  have hβ_zero : β = 0 := by
    by_contra hne
    obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
    have hge := InfinitePlace.one_le_of_lt_one (w := w₀) hne (fun z _ => hβ_lt_one z)
    linarith [hβ_lt_one w₀]
  let z : K := ((u : 𝓞 K) : K)
  have h1 : z * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
    dsimp [z]
    norm_cast
    exact Units.mul_inv u
  have hK0 : ((β : 𝓞 K) : K) = 0 := by simp [hβ_zero]
  have hsq0 : (z - 1) ^ 2 = 0 := by
    have hb : ((β : 𝓞 K) : K) = z + (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) - 2 := by
      dsimp [β, z]
      push_cast
      rfl
    have hexp : (z - 1) ^ 2 = z * ((β : 𝓞 K) : K) := by
      rw [hb]
      linear_combination -h1
    rw [hexp, hK0, mul_zero]
  have hz1 : z = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  exact Units.ext (RingOfIntegers.ext hz1)

/-! ## Section 3: Haar-Simplex and Supremum-Simplex Unit Constructions -/

/-- Canonical `σ`-positive unit representative of an element `g : unitLattice K`. -/
noncomputable def posUnitOfLattice
    (K : Type*) [Field K] [NumberField K] (σ : K →+* ℝ)
    (g : NumberField.Units.unitLattice K) : (𝓞 K)ˣ :=
  let u := Additive.toMul (Classical.choose (Submodule.mem_map.mp g.2))
  if 0 < σ (u : K) then u else -u

lemma logEmbedding_neg_unit
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K] (u : (𝓞 K)ˣ) :
    NumberField.Units.logEmbedding K (Additive.ofMul (-u)) =
      NumberField.Units.logEmbedding K (Additive.ofMul u) := by
  ext iw
  rw [NumberField.Units.dirichletUnitTheorem.logEmbedding_component,
    NumberField.Units.dirichletUnitTheorem.logEmbedding_component]
  have hneg : iw.val (((-u : (𝓞 K)ˣ) : K)) = iw.val (u : K) := by
    push_cast
    exact totallyReal_place_neg iw.val (u : K)
  rw [hneg]

lemma logEmbedding_posUnitOfLattice
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K] (σ : K →+* ℝ)
    (g : NumberField.Units.unitLattice K) :
    NumberField.Units.logEmbedding K (Additive.ofMul (posUnitOfLattice K σ g)) =
      (g : NumberField.Units.dirichletUnitTheorem.logSpace K) := by
  have hspec := (Classical.choose_spec (Submodule.mem_map.mp g.2)).2
  unfold posUnitOfLattice
  dsimp only
  split_ifs
  · simpa using hspec
  · rw [logEmbedding_neg_unit]
    simpa using hspec

lemma pos_posUnitOfLattice
    {K : Type*} [Field K] [NumberField K] (σ : K →+* ℝ)
    (g : NumberField.Units.unitLattice K) :
    0 < σ ((posUnitOfLattice K σ g : 𝓞 K) : K) := by
  let u := Additive.toMul (Classical.choose (Submodule.mem_map.mp g.2))
  have hne : σ ((u : 𝓞 K) : K) ≠ 0 := by
    intro h0
    have hu_ne : ((u : 𝓞 K) : K) ≠ 0 := fun h => Units.ne_zero u (RingOfIntegers.ext h)
    exact hu_ne ((map_eq_zero_iff σ σ.injective).mp h0)
  unfold posUnitOfLattice
  change 0 < σ (((if 0 < σ (u : K) then u else -u : (𝓞 K)ˣ) : 𝓞 K) : K)
  split_ifs with hpos
  · exact hpos
  · push_cast
    rw [map_neg]
    rcases lt_trichotomy (σ ((u : 𝓞 K) : K)) 0 with hlt | h0 | hgt
    · linarith
    · exact False.elim (hne h0)
    · exact False.elim (hpos hgt)

lemma posUnitOfLattice_injective
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] (σ : K →+* ℝ) :
    Function.Injective (posUnitOfLattice K σ) := by
  intro g₁ g₂ h
  apply Subtype.ext
  rw [← logEmbedding_posUnitOfLattice σ g₁, ← logEmbedding_posUnitOfLattice σ g₂, h]

lemma posUnitOfLattice_ne_neg
    {K : Type*} [Field K] [NumberField K] (σ : K →+* ℝ)
    (g₁ g₂ : NumberField.Units.unitLattice K) :
    posUnitOfLattice K σ g₁ ≠ -(posUnitOfLattice K σ g₂) := by
  intro h
  have hp1 := pos_posUnitOfLattice σ g₁
  have hp2 := pos_posUnitOfLattice σ g₂
  have hcongr : σ ((posUnitOfLattice K σ g₁ : 𝓞 K) : K) =
      σ (((-(posUnitOfLattice K σ g₂) : (𝓞 K)ˣ) : 𝓞 K) : K) := by
    rw [h]
  push_cast at hcongr
  rw [map_neg] at hcongr
  linarith

/-- In a totally real number field `K`, two units have the same `logEmbedding` if and only if they
are equal or negatives of each other. -/
lemma eq_or_eq_neg_of_logEmbedding_eq
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K] {u₁ u₂ : (𝓞 K)ˣ}
    (h : NumberField.Units.logEmbedding K (Additive.ofMul u₁) =
      NumberField.Units.logEmbedding K (Additive.ofMul u₂)) :
    u₁ = u₂ ∨ u₁ = -u₂ := by
  let v : (𝓞 K)ˣ := u₁ * u₂⁻¹
  have hv_zero : NumberField.Units.logEmbedding K (Additive.ofMul v) = 0 := by
    change NumberField.Units.logEmbedding K (Additive.ofMul u₁ + (-Additive.ofMul u₂)) = 0
    rw [map_add, map_neg, h, add_neg_cancel]
  let w₀ := NumberField.Units.dirichletUnitTheorem.w₀ (K := K)
  have hsum := NumberField.Units.dirichletUnitTheorem.sum_logEmbedding_component v
  rw [hv_zero, IsTotallyReal.mult_eq, Nat.cast_one, neg_one_mul] at hsum
  simp only [Pi.zero_apply, Finset.sum_const_zero] at hsum
  have hlog0 : Real.log (w₀ (v : K)) = 0 := by linarith
  have hw0_pos : 0 < w₀ (v : K) := by
    rw [InfinitePlace.pos_iff]
    exact fun h0 => Units.ne_zero v (RingOfIntegers.ext h0)
  have hw0_one : w₀ (v : K) = 1 := by
    have := congrArg Real.exp hlog0
    rwa [Real.exp_log hw0_pos, Real.exp_zero] at this
  let σ₀ := totallyRealEmbedding K w₀
  have habs : |σ₀ (v : K)| = 1 := (abs_totallyRealEmbedding_apply w₀ (v : K)).trans hw0_one
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h1 | hm1
  · left
    have hv1 : v = 1 :=
      Units.ext (RingOfIntegers.ext (σ₀.injective (by simpa using h1)))
    exact mul_inv_eq_one.mp hv1
  · right
    have hvm1 : v = -1 :=
      Units.ext (RingOfIntegers.ext (σ₀.injective (by simpa using hm1)))
    calc u₁ = v * u₂ := by simp [v]
      _ = (-1) * u₂ := by rw [hvm1]
      _ = -u₂ := by simp

private lemma card_unitLogIndex_eq_finrank_sub_one
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] :
    Fintype.card {w : InfinitePlace K // w ≠ NumberField.Units.dirichletUnitTheorem.w₀} =
      Module.finrank ℚ K - 1 := by
  let w0 : InfinitePlace K := NumberField.Units.dirichletUnitTheorem.w₀
  have hw0_card : Fintype.card {w : InfinitePlace K // w = w0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨w0, rfl⟩, fun x => Subtype.ext x.2⟩
  rw [Fintype.card_subtype_compl (fun w : InfinitePlace K => w = w0), hw0_card,
    card_infinitePlace_eq_finrank K]

private lemma finrank_logSpace_eq_finrank_sub_one
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] :
    Module.finrank ℝ (NumberField.Units.dirichletUnitTheorem.logSpace K) =
      Module.finrank ℚ K - 1 := by
  change Module.finrank ℝ
    ({w : InfinitePlace K // w ≠ NumberField.Units.dirichletUnitTheorem.w₀} → ℝ) = _
  rw [Module.finrank_pi]
  exact card_unitLogIndex_eq_finrank_sub_one K

/-- Trace-zero shift vector `u : InfinitePlace K → ℝ` induced by `shift : logSpace K` and `Y : ℝ`:
`u w = shift w - Y` for `w ≠ w₀` and `u w₀ = -∑_{w ≠ w₀} (shift w - Y)`. -/
noncomputable def traceZeroShift
    {K : Type*} [Field K] [NumberField K]
    (shift : NumberField.Units.dirichletUnitTheorem.logSpace K) (Y : ℝ)
    (w : InfinitePlace K) : ℝ :=
  if hw : w = NumberField.Units.dirichletUnitTheorem.w₀ then
    -(∑ iw : {v : InfinitePlace K // v ≠ NumberField.Units.dirichletUnitTheorem.w₀},
        (shift iw - Y))
  else
    shift ⟨w, hw⟩ - Y

lemma sum_traceZeroShift_eq_zero
    {K : Type*} [Field K] [NumberField K]
    (shift : NumberField.Units.dirichletUnitTheorem.logSpace K) (Y : ℝ) :
    ∑ w : InfinitePlace K, traceZeroShift shift Y w = 0 := by
  classical
  let w0 : InfinitePlace K := NumberField.Units.dirichletUnitTheorem.w₀
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w0)]
  have hw0_val : traceZeroShift shift Y w0 =
      -(∑ iw : {v : InfinitePlace K // v ≠ w0}, (shift iw - Y)) := by
    simp [traceZeroShift, w0]
  have herase :
      (∑ w ∈ Finset.univ.erase w0, traceZeroShift shift Y w) =
        ∑ iw : {v : InfinitePlace K // v ≠ w0}, (shift iw - Y) := by
    refine Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_erase.mp hw).1⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨w, hw⟩ _ => ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩, rfl⟩) ?_
    intro w hw
    have hne : w ≠ w0 := (Finset.mem_erase.mp hw).1
    simp [traceZeroShift, w0, hne]
  rw [hw0_val, herase, neg_add_cancel]

lemma unit_place_le_exp_traceZeroShift_of_mem_negSimplex
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
    (shift : NumberField.Units.dirichletUnitTheorem.logSpace K) {Y : ℝ}
    (u : (𝓞 K)ˣ)
    (hmem : NumberField.Units.logEmbedding K (Additive.ofMul u) ∈
      shift +ᵥ (-(orthantPiSimplex
        {v : InfinitePlace K // v ≠ NumberField.Units.dirichletUnitTheorem.w₀}
        ((Module.finrank ℚ K : ℝ) * Y)))) :
    ∀ w : InfinitePlace K, w (u : K) ≤ Real.exp (traceZeroShift shift Y w + Y) := by
  rcases hmem with ⟨z, hz, hgz⟩
  have hneg_mem : -z ∈ orthantPiSimplex
      {v : InfinitePlace K // v ≠ NumberField.Units.dirichletUnitTheorem.w₀}
      ((Module.finrank ℚ K : ℝ) * Y) := by
    simpa using hz
  let y := -z
  have hy_nn : ∀ iw, 0 ≤ y iw := hneg_mem.1
  have hy_sum : (∑ iw, y iw) ≤ (Module.finrank ℚ K : ℝ) * Y := hneg_mem.2
  have hcoord : ∀ iw,
      NumberField.Units.logEmbedding K (Additive.ofMul u) iw = shift iw - y iw := by
    intro iw
    have := congrFun hgz.symm iw
    dsimp [VAdd.vadd, y] at this ⊢
    linarith
  intro w
  have hw_pos : 0 < w (u : K) := by
    rw [InfinitePlace.pos_iff]
    exact fun h0 => Units.ne_zero u (RingOfIntegers.ext h0)
  rw [← Real.exp_log hw_pos]
  apply Real.exp_le_exp.mpr
  by_cases hw : w = NumberField.Units.dirichletUnitTheorem.w₀
  · subst hw
    have hsum := NumberField.Units.dirichletUnitTheorem.sum_logEmbedding_component u
    rw [IsTotallyReal.mult_eq, Nat.cast_one, neg_one_mul] at hsum
    have hlog_w0 : Real.log (NumberField.Units.dirichletUnitTheorem.w₀ (u : K)) =
        -(∑ iw, (shift iw - y iw)) := by
      simp_rw [← hcoord]
      linarith
    have hd_pos : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
    have hcard_cast :
        ((Fintype.card {v : InfinitePlace K //
            v ≠ NumberField.Units.dirichletUnitTheorem.w₀} : ℕ) : ℝ) =
          (Module.finrank ℚ K : ℝ) - 1 := by
      rw [card_unitLogIndex_eq_finrank_sub_one K, Nat.cast_sub hd_pos, Nat.cast_one]
    have hrhs :
        traceZeroShift shift Y NumberField.Units.dirichletUnitTheorem.w₀ + Y =
          -(∑ iw, shift iw) + (Module.finrank ℚ K : ℝ) * Y := by
      simp only [traceZeroShift, ↓reduceDIte, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, hcard_cast]
      ring
    rw [hlog_w0, hrhs, Finset.sum_sub_distrib]
    linarith
  · let iw : {v : InfinitePlace K // v ≠ NumberField.Units.dirichletUnitTheorem.w₀} := ⟨w, hw⟩
    have hcomp : NumberField.Units.logEmbedding K (Additive.ofMul u) iw =
        Real.log (w (u : K)) := by
      rw [NumberField.Units.dirichletUnitTheorem.logEmbedding_component,
        IsTotallyReal.mult_eq, Nat.cast_one, one_mul]
    have hrhs : traceZeroShift shift Y w + Y = shift iw := by
      simp [traceZeroShift, hw, iw]
    rw [← hcomp, hcoord iw, hrhs]
    linarith [hy_nn iw]

/-- **Haar-Simplex Unit Set Construction over Arbitrary Totally Real Number Fields**:
For every totally real number field `K` (`d = finrank ℚ K`) and `0 < Y`, there exist a finite
nonempty unit set `G : Finset (𝓞 K)ˣ` and a trace-zero shift `u : InfinitePlace K → ℝ`
(`∑ w, u w = 0`) such that:
1. `((d : ℝ) * Y) ^ (d - 1) / (d - 1)! ≤ (G.card : ℝ) * NumberField.Units.regulator K`,
2. `(G * G).card ≤ 2 ^ d * G.card`, and
3. `∀ g ∈ G, ∀ w : InfinitePlace K, w (g : K) ≤ Real.exp (u w + Y)`. -/
theorem exists_haarSimplex_unitSet
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] {Y : ℝ} (hY : 0 < Y) :
    let d := Module.finrank ℚ K
    ∃ (G : Finset (𝓞 K)ˣ) (u : InfinitePlace K → ℝ),
      G.Nonempty ∧
      (∑ w : InfinitePlace K, u w = 0) ∧
      ((d : ℝ) * Y) ^ (d - 1) / ((d - 1).factorial : ℝ) ≤
        (G.card : ℝ) * NumberField.Units.regulator K ∧
      (G * G).card ≤ 2 ^ d * G.card ∧
      (∀ g ∈ G, ∀ w : InfinitePlace K, w (g : K) ≤ Real.exp (u w + Y)) := by
  classical
  intro d
  have hd_pos : 1 ≤ d := Module.finrank_pos
  let ι := {v : InfinitePlace K // v ≠ NumberField.Units.dirichletUnitTheorem.w₀}
  have hcard_ι : Fintype.card ι = d - 1 := card_unitLogIndex_eq_finrank_sub_one K
  have hfin_log : Module.finrank ℝ (NumberField.Units.dirichletUnitTheorem.logSpace K) = d - 1 :=
    finrank_logSpace_eq_finrank_sub_one K
  let S_rad : ℝ := (d : ℝ) * Y
  have hS_pos : 0 < S_rad := mul_pos (by exact_mod_cast hd_pos) hY
  let Δ : Set (NumberField.Units.dirichletUnitTheorem.logSpace K) := orthantPiSimplex ι S_rad
  let Ω : Set (NumberField.Units.dirichletUnitTheorem.logSpace K) := -Δ
  have hΩ_meas : MeasurableSet Ω := (measurableSet_orthantPiSimplex ι S_rad).neg
  have hΩ_bdd : Bornology.IsBounded Ω := (isBounded_orthantPiSimplex ι S_rad).neg
  have hΩ_vol_eq : volume Ω = ENNReal.ofReal (S_rad ^ (d - 1) / ((d - 1).factorial : ℝ)) := by
    change volume (-Δ) = _
    rw [Measure.measure_neg, volume_orthantPiSimplex_eq ι hS_pos.le, hcard_ι]
  have hvol_real : (volume Ω).toReal = S_rad ^ (d - 1) / ((d - 1).factorial : ℝ) := by
    rw [hΩ_vol_eq, ENNReal.toReal_ofReal (by positivity)]
  have hvol_pos : 0 < (volume Ω).toReal := by
    rw [hvol_real]
    have hfac_pos : (0 : ℝ) < ((d - 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  obtain ⟨shift, S₁, S₂, hS₁_mem, hS₂_mem, hS₁_lo, hS₂_hi⟩ :=
    zLattice_exists_shift_card_ge_and_double_le
      (NumberField.Units.unitLattice K) Ω hΩ_meas hΩ_bdd hvol_pos
  obtain ⟨w_anchor⟩ := (inferInstance : Nonempty (InfinitePlace K))
  let σ₀ := totallyRealEmbedding K w_anchor
  let fullUnits : Finset (NumberField.Units.unitLattice K) → Finset (𝓞 K)ˣ :=
    fun S => S.image (posUnitOfLattice K σ₀) ∪ S.image (fun g => -(posUnitOfLattice K σ₀ g))
  have hfull_card : ∀ S : Finset (NumberField.Units.unitLattice K),
      (fullUnits S).card = 2 * S.card := by
    intro S
    have hdisj : Disjoint (S.image (posUnitOfLattice K σ₀))
        (S.image (fun g => -(posUnitOfLattice K σ₀ g))) := by
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      rcases Finset.mem_image.mp hu₁ with ⟨g₁, _, rfl⟩
      rcases Finset.mem_image.mp hu₂ with ⟨g₂, _, heq⟩
      exact posUnitOfLattice_ne_neg σ₀ g₁ g₂ heq.symm
    have hinj_neg : Function.Injective (fun g => -(posUnitOfLattice K σ₀ g)) :=
      fun g₁ g₂ h => posUnitOfLattice_injective K σ₀ (neg_inj.mp h)
    dsimp [fullUnits]
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (posUnitOfLattice_injective K σ₀),
      Finset.card_image_of_injective _ hinj_neg, two_mul]
  let G := fullUnits S₁
  have hG_card : G.card = 2 * S₁.card := hfull_card S₁
  have hreg_pos : 0 < NumberField.Units.regulator K := NumberField.Units.regulator_pos K
  have hG_lo : S_rad ^ (d - 1) / ((d - 1).factorial : ℝ) ≤
      (G.card : ℝ) * NumberField.Units.regulator K := by
    have hcov_eq : ZLattice.covolume (NumberField.Units.unitLattice K) =
        NumberField.Units.regulator K := rfl
    rw [hvol_real, hcov_eq] at hS₁_lo
    rw [hG_card]
    push_cast
    linarith
  have hG_ne : G.Nonempty := by
    apply Finset.card_pos.mp
    by_contra h0
    have hG0 : G.card = 0 := Nat.eq_zero_of_not_pos h0
    rw [hG0, Nat.cast_zero, zero_mul] at hG_lo
    linarith [hvol_real ▸ hvol_pos]
  have hG_log : ∀ u ∈ G,
      NumberField.Units.logEmbedding K (Additive.ofMul u) ∈ shift +ᵥ Ω := by
    intro u hu
    rcases Finset.mem_union.mp hu with hpos | hneg
    · rcases Finset.mem_image.mp hpos with ⟨g, hg, rfl⟩
      rw [logEmbedding_posUnitOfLattice]
      exact (hS₁_mem g).mp hg
    · rcases Finset.mem_image.mp hneg with ⟨g, hg, rfl⟩
      rw [logEmbedding_neg_unit, logEmbedding_posUnitOfLattice]
      exact (hS₁_mem g).mp hg
  have hGG_sub : G * G ⊆ fullUnits S₂ := by
    intro w hw
    rcases Finset.mem_mul.mp hw with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    rcases hG_log u₁ hu₁ with ⟨z₁, hz₁, hgz₁⟩
    rcases hG_log u₂ hu₂ with ⟨z₂, hz₂, hgz₂⟩
    have hy₁ : -z₁ ∈ Δ := Set.mem_neg.mp hz₁
    have hy₂ : -z₂ ∈ Δ := Set.mem_neg.mp hz₂
    have hhalf_mem : -((1 / 2 : ℝ) • (z₁ + z₂)) ∈ Δ := by
      refine ⟨fun iw => ?_, ?_⟩
      · have h1 := hy₁.1 iw
        have h2 := hy₂.1 iw
        change 0 ≤ -((1 / 2 : ℝ) * (z₁ iw + z₂ iw))
        have h1' : 0 ≤ -z₁ iw := h1
        have h2' : 0 ≤ -z₂ iw := h2
        linarith
      · have hsum_eq :
            (∑ iw : ι, (-((1 / 2 : ℝ) • (z₁ + z₂))) iw) =
              (1 / 2 : ℝ) * ((∑ iw : ι, (-z₁) iw) + (∑ iw : ι, (-z₂) iw)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun iw _ => ?_
          change -((1 / 2 : ℝ) * (z₁ iw + z₂ iw)) = (1 / 2 : ℝ) * (-z₁ iw + -z₂ iw)
          ring
        rw [hsum_eq]
        linarith [hy₁.2, hy₂.2]
    have hsum_in_twoΩ : z₁ + z₂ ∈ (2 : ℝ) • Ω := by
      refine ⟨(1 / 2 : ℝ) • (z₁ + z₂), Set.mem_neg.mpr hhalf_mem, ?_⟩
      dsimp only
      rw [smul_smul]
      norm_num
    have hprod_in :
        NumberField.Units.logEmbedding K (Additive.ofMul (u₁ * u₂)) ∈
          ((2 : ℝ) • shift) +ᵥ ((2 : ℝ) • Ω) := by
      refine ⟨z₁ + z₂, hsum_in_twoΩ, ?_⟩
      rw [ofMul_mul, map_add, ← hgz₁, ← hgz₂]
      dsimp [VAdd.vadd]
      rw [two_smul]
      abel
    let g_prod : NumberField.Units.unitLattice K :=
      ⟨NumberField.Units.logEmbedding K (Additive.ofMul (u₁ * u₂)),
       Submodule.mem_map.mpr ⟨Additive.ofMul (u₁ * u₂), trivial, rfl⟩⟩
    have hg_S₂ : g_prod ∈ S₂ := (hS₂_mem g_prod).mpr hprod_in
    have hlog_eq : NumberField.Units.logEmbedding K (Additive.ofMul (u₁ * u₂)) =
        NumberField.Units.logEmbedding K (Additive.ofMul (posUnitOfLattice K σ₀ g_prod)) := by
      rw [logEmbedding_posUnitOfLattice]
    rcases eq_or_eq_neg_of_logEmbedding_eq hlog_eq with heq | hneg
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨g_prod, hg_S₂, heq.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g_prod, hg_S₂, hneg.symm⟩)
  have hGG_le : (G * G).card ≤ 2 ^ d * G.card := by
    have hd_sub : d - 1 + 1 = d := Nat.sub_add_cancel hd_pos
    rw [hfin_log, hd_sub] at hS₂_hi
    calc (G * G).card ≤ (fullUnits S₂).card := Finset.card_le_card hGG_sub
      _ = 2 * S₂.card := hfull_card S₂
      _ ≤ 2 * (2 ^ d * S₁.card) := Nat.mul_le_mul_left 2 hS₂_hi
      _ = 2 ^ d * (2 * S₁.card) := by ring
      _ = 2 ^ d * G.card := by rw [hG_card]
  refine ⟨G, traceZeroShift shift Y, hG_ne, sum_traceZeroShift_eq_zero shift Y,
    hG_lo, hGG_le, ?_⟩
  intro g hg w
  exact unit_place_le_exp_traceZeroShift_of_mem_negSimplex shift g (hG_log g hg) w

/-- **Direct Supremum-Simplex `σ`-Positive Unit Set Construction**:
For every totally real number field `K` (`d = finrank ℚ K`), real embedding `σ : K →+* ℝ`, and
`0 < Y`, constructs a finite nonempty set `G_+ : Finset (𝓞 K)ˣ` of `σ`-positive units and a
trace-zero shift `u : InfinitePlace K → ℝ` (`∑ w, u w = 0`) such that
`((d : ℝ) * Y) ^ (d - 1) / (d - 1)! ≤ (G_+.card : ℝ) * regulator K` without the factor-of-`2`
doubling loss. -/
theorem exists_supremumSimplex_posUnitSet
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] (σ : K →+* ℝ)
    {Y : ℝ} (hY : 0 < Y) :
    let d := Module.finrank ℚ K
    ∃ (Gpos : Finset (𝓞 K)ˣ) (u : InfinitePlace K → ℝ),
      Gpos.Nonempty ∧
      (∑ w : InfinitePlace K, u w = 0) ∧
      (∀ g ∈ Gpos, 0 < σ ((g : 𝓞 K) : K)) ∧
      ((d : ℝ) * Y) ^ (d - 1) / ((d - 1).factorial : ℝ) ≤
        (Gpos.card : ℝ) * NumberField.Units.regulator K ∧
      (∀ g ∈ Gpos, ∀ w : InfinitePlace K, w (g : K) ≤ Real.exp (u w + Y)) := by
  classical
  intro d
  have hd_pos : 1 ≤ d := Module.finrank_pos
  let ι := {v : InfinitePlace K // v ≠ NumberField.Units.dirichletUnitTheorem.w₀}
  have hcard_ι : Fintype.card ι = d - 1 := card_unitLogIndex_eq_finrank_sub_one K
  let S_rad : ℝ := (d : ℝ) * Y
  have hS_pos : 0 < S_rad := mul_pos (by exact_mod_cast hd_pos) hY
  let Ω : Set (NumberField.Units.dirichletUnitTheorem.logSpace K) :=
    -(orthantPiSimplex ι S_rad)
  have hΩ_meas : MeasurableSet Ω := (measurableSet_orthantPiSimplex ι S_rad).neg
  have hΩ_bdd : Bornology.IsBounded Ω := (isBounded_orthantPiSimplex ι S_rad).neg
  have hvol_real : (volume Ω).toReal = S_rad ^ (d - 1) / ((d - 1).factorial : ℝ) := by
    change (volume (-(orthantPiSimplex ι S_rad))).toReal = _
    rw [Measure.measure_neg, volume_orthantPiSimplex_eq ι hS_pos.le, hcard_ι,
      ENNReal.toReal_ofReal (by positivity)]
  have hvol_pos : 0 < (volume Ω).toReal := by
    rw [hvol_real]
    have hfac_pos : (0 : ℝ) < ((d - 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  obtain ⟨shift, S, hS_mem, hS_lo⟩ :=
    zLattice_exists_shift_card_ge
      (NumberField.Units.unitLattice K) Ω hΩ_meas hΩ_bdd hvol_pos
  let Gpos : Finset (𝓞 K)ˣ := S.image (posUnitOfLattice K σ)
  have hcard : Gpos.card = S.card :=
    Finset.card_image_of_injective _ (posUnitOfLattice_injective K σ)
  have hG_lo : S_rad ^ (d - 1) / ((d - 1).factorial : ℝ) ≤
      (Gpos.card : ℝ) * NumberField.Units.regulator K := by
    have hcov_eq : ZLattice.covolume (NumberField.Units.unitLattice K) =
        NumberField.Units.regulator K := rfl
    rw [hvol_real, hcov_eq, ← hcard] at hS_lo
    exact hS_lo
  have hG_ne : Gpos.Nonempty := by
    apply Finset.card_pos.mp
    by_contra h0
    have hG0 : Gpos.card = 0 := Nat.eq_zero_of_not_pos h0
    rw [hG0, Nat.cast_zero, zero_mul] at hG_lo
    linarith [hvol_real ▸ hvol_pos]
  refine ⟨Gpos, traceZeroShift shift Y, hG_ne, sum_traceZeroShift_eq_zero shift Y,
    ?_, hG_lo, ?_⟩
  · intro g hg
    rcases Finset.mem_image.mp hg with ⟨x, _, rfl⟩
    exact pos_posUnitOfLattice σ x
  · intro g hg w
    rcases Finset.mem_image.mp hg with ⟨x, hx, rfl⟩
    have hmem : NumberField.Units.logEmbedding K (Additive.ofMul (posUnitOfLattice K σ x)) ∈
        shift +ᵥ Ω := by
      rw [logEmbedding_posUnitOfLattice]
      exact (hS_mem x).mp hx
    exact unit_place_le_exp_traceZeroShift_of_mem_negSimplex shift _ hmem w

/-! ## Section 4: Wide Shifted Integer Boxes and Linear-Regulator Haar-Simplex Balog–Wooley Sets -/

/-- Wide shifted integer box `9 M + B^+(K, 4 M) ⊆ 𝓞 K` (`M : ℕ`), achieving relative width
`ε = 4 / 9` via total-positivity unit separation `[5/13, 13/5]`. -/
noncomputable def wideShiftedIntegerBox
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] (M : ℕ) : Finset (𝓞 K) :=
  (additiveIntegerBox K (4 * (M : ℝ))).image fun α => (9 * (M : 𝓞 K)) + α

theorem card_wideShiftedIntegerBox
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] (M : ℕ) :
    (wideShiftedIntegerBox K M).card = (additiveIntegerBox K (4 * (M : ℝ))).card :=
  Finset.card_image_of_injective _ (add_right_injective _)

lemma wideShiftedIntegerBox_embedding_bounds
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
    {M : ℕ} {p : 𝓞 K} (hp : p ∈ wideShiftedIntegerBox K M) (w : InfinitePlace K) :
    5 * (M : ℝ) ≤ totallyRealEmbedding K w (p : K) ∧
      totallyRealEmbedding K w (p : K) ≤ 13 * (M : ℝ) := by
  rcases Finset.mem_image.mp hp with ⟨α, hα, rfl⟩
  have hα_w : |totallyRealEmbedding K w (α : K)| ≤ 4 * (M : ℝ) := by
    rw [abs_totallyRealEmbedding_apply]
    exact (mem_additiveIntegerBox_iff (4 * (M : ℝ)) α).mp hα w
  have hmap : totallyRealEmbedding K w (((9 * (M : 𝓞 K) + α : 𝓞 K) : K)) =
      9 * (M : ℝ) + totallyRealEmbedding K w (α : K) := by
    push_cast
    simp [map_ofNat]
  rw [hmap]
  rcases abs_le.mp hα_w with ⟨hlo, hhi⟩
  exact ⟨by linarith, by linarith⟩

/-- Product set `G · P' ⊆ K` of a finite unit set `G ⊆ (𝓞 K)ˣ` and an integer subset `P' ⊆ 𝓞 K`. -/
noncomputable def simplexBalogWooleySet
    {K : Type*} [Field K] [DecidableEq K] [NumberField K]
    (G : Finset (𝓞 K)ˣ) (P : Finset (𝓞 K)) : Finset K :=
  (G ×ˢ P).image fun gp => ((gp.1 : 𝓞 K) : K) * (gp.2 : K)

theorem card_simplexBalogWooleySet_eq_mul
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K] [DecidableEq K]
    {M : ℕ} (hM : 1 ≤ M) (G : Finset (𝓞 K)ˣ) {P : Finset (𝓞 K)}
    (hP : P ⊆ wideShiftedIntegerBox K M) :
    (simplexBalogWooleySet G P).card = G.card * P.card := by
  have hinj : Set.InjOn (fun gp : (𝓞 K)ˣ × (𝓞 K) => ((gp.1 : 𝓞 K) : K) * (gp.2 : K))
      (((G ×ˢ P) : Finset _) : Set _) := by
    rintro ⟨u₁, p₁⟩ h₁ ⟨u₂, p₂⟩ h₂ heq
    dsimp at heq
    have hp₁ : p₁ ∈ wideShiftedIntegerBox K M := hP (Finset.mem_product.mp h₁).2
    have hp₂ : p₂ ∈ wideShiftedIntegerBox K M := hP (Finset.mem_product.mp h₂).2
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    let v : (𝓞 K)ˣ := u₁ * u₂⁻¹
    have hv_bd : ∀ w : InfinitePlace K,
        (5 / 13 : ℝ) ≤ totallyRealEmbedding K w (v : K) ∧
          totallyRealEmbedding K w (v : K) ≤ 13 / 5 := by
      intro w
      let σ := totallyRealEmbedding K w
      have hp₁_bd := wideShiftedIntegerBox_embedding_bounds hp₁ w
      have hp₂_bd := wideShiftedIntegerBox_embedding_bounds hp₂ w
      have hp₁_pos : 0 < σ (p₁ : K) := by linarith
      have hu₂_ne : σ ((u₂ : 𝓞 K) : K) ≠ 0 := by
        intro h0
        have : ((u₂ : 𝓞 K) : K) ≠ 0 := fun h => Units.ne_zero u₂ (RingOfIntegers.ext h)
        exact this ((map_eq_zero_iff σ σ.injective).mp h0)
      have hv_K : ((v : 𝓞 K) : K) = ((u₁ : 𝓞 K) : K) / ((u₂ : 𝓞 K) : K) := by
        dsimp [v]
        rw [div_eq_mul_inv]
        push_cast
        congr 1
        refine eq_inv_of_mul_eq_one_left ?_
        norm_cast
        exact Units.inv_mul u₂
      have hσ_eq : σ ((u₁ : 𝓞 K) : K) * σ (p₁ : K) = σ ((u₂ : 𝓞 K) : K) * σ (p₂ : K) := by
        simpa [map_mul] using congrArg σ heq
      have hv_div : σ ((v : 𝓞 K) : K) = σ (p₂ : K) / σ (p₁ : K) := by
        rw [hv_K, map_div₀, div_eq_div_iff hu₂_ne hp₁_pos.ne']
        linarith
      change (5 / 13 : ℝ) ≤ σ ((v : 𝓞 K) : K) ∧ σ ((v : 𝓞 K) : K) ≤ 13 / 5
      rw [hv_div]
      exact ⟨(le_div_iff₀ hp₁_pos).mpr (by linarith), (div_le_iff₀ hp₁_pos).mpr (by linarith)⟩
    have hv1 : v = 1 :=
      totallyReal_pos_unit_eq_one_of_five_thirteenths_thirteen_fifths v hv_bd
    have hu_eq : u₁ = u₂ := mul_inv_eq_one.mp hv1
    subst hu_eq
    have hu₁_ne : ((u₁ : 𝓞 K) : K) ≠ 0 := fun h => Units.ne_zero u₁ (RingOfIntegers.ext h)
    have hp_eq : p₁ = p₂ := RingOfIntegers.ext (mul_left_cancel₀ hu₁_ne heq)
    subst hp_eq
    rfl
  rw [simplexBalogWooleySet, Finset.card_image_of_injOn hinj, Finset.card_product]

/-- **Trimmed Haar-Simplex Linear-Regulator Balog–Wooley Theorem over Arbitrary Totally Real Fields**:
Over every totally real number field `K` (`d = finrank ℚ K`), for every `1 ≤ M`, `0 < Y`, and
target additive factor size `1 ≤ pTarget ≤ #(9 M + B^+(K, 4 M))`, there exist a Haar-simplex unit
set `G ⊆ (𝓞 K)ˣ` and `A ⊆ K` such that:
1. `#A = #G * pTarget`,
2. `((d : ℝ) * Y) ^ (d - 1) / (d - 1)! ≤ #G * regulator K`,
3. `#(A * A) ≤ 2 ^ d * #G * pTarget ^ 2`, and
4. `#(A + A) ≤ (52 * M * exp Y + 3) ^ d`. -/
theorem exists_trimmed_haarSimplex_balogWooley_set
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] [DecidableEq K]
    {M : ℕ} (hM : 1 ≤ M) {Y : ℝ} (hY : 0 < Y)
    {pTarget : ℕ} (hp_le : pTarget ≤ (wideShiftedIntegerBox K M).card) :
    let d := Module.finrank ℚ K
    ∃ (G : Finset (𝓞 K)ˣ) (A : Finset K),
      A.card = G.card * pTarget ∧
      ((d : ℝ) * Y) ^ (d - 1) / ((d - 1).factorial : ℝ) ≤
        (G.card : ℝ) * NumberField.Units.regulator K ∧
      (A * A).card ≤ 2 ^ d * G.card * pTarget ^ 2 ∧
      ((A + A).card : ℝ) ≤ (52 * (M : ℝ) * Real.exp Y + 3) ^ d := by
  classical
  intro d
  obtain ⟨G, u, _, hu_sum, hG_lo, hGG_le, hG_place⟩ := exists_haarSimplex_unitSet K hY
  obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq hp_le
  let A := simplexBalogWooleySet G P
  have hA_card : A.card = G.card * pTarget := by
    rw [card_simplexBalogWooleySet_eq_mul hM G hP_sub, hP_card]
  have hA_int : ∀ a ∈ A, ∃ α : 𝓞 K, (α : K) = a := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨⟨g, p⟩, _, rfl⟩
    exact ⟨(g : 𝓞 K) * p, by push_cast; rfl⟩
  have hA_place : ∀ a ∈ A, ∀ w : InfinitePlace K,
      w a ≤ (13 * (M : ℝ) * Real.exp Y) * Real.exp (u w) := by
    intro a ha w
    rcases Finset.mem_image.mp ha with ⟨⟨g, p⟩, hgp, rfl⟩
    rcases Finset.mem_product.mp hgp with ⟨hg, hp⟩
    have hp_w : w (p : K) ≤ 13 * (M : ℝ) := by
      have hbd := wideShiftedIntegerBox_embedding_bounds (hP_sub hp) w
      have hpos : 0 < totallyRealEmbedding K w (p : K) := by
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
        linarith [hbd.1]
      rw [← abs_totallyRealEmbedding_apply w (p : K), abs_of_pos hpos]
      exact hbd.2
    have hg_w : w ((g : 𝓞 K) : K) ≤ Real.exp (u w + Y) := hG_place g hg w
    rw [map_mul]
    calc w ((g : 𝓞 K) : K) * w (p : K)
        ≤ Real.exp (u w + Y) * (13 * (M : ℝ)) :=
          mul_le_mul hg_w hp_w (apply_nonneg w _) (Real.exp_pos _).le
      _ = (13 * (M : ℝ) * Real.exp Y) * Real.exp (u w) := by
          rw [Real.exp_add]; ring
  have hsum_int : ∀ s ∈ A + A, ∃ α : 𝓞 K, (α : K) = s := by
    intro s hs
    rcases Finset.mem_add.mp hs with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    rcases hA_int a₁ ha₁ with ⟨α₁, rfl⟩
    rcases hA_int a₂ ha₂ with ⟨α₂, rfl⟩
    exact ⟨α₁ + α₂, by push_cast; rfl⟩
  have hsum_place : ∀ s ∈ A + A, ∀ w : InfinitePlace K,
      w s ≤ (26 * (M : ℝ) * Real.exp Y) * Real.exp (u w) := by
    intro s hs w
    rcases Finset.mem_add.mp hs with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    calc w (a₁ + a₂) ≤ w a₁ + w a₂ := totallyReal_place_add_le w a₁ a₂
      _ ≤ (13 * (M : ℝ) * Real.exp Y) * Real.exp (u w) +
            (13 * (M : ℝ) * Real.exp Y) * Real.exp (u w) :=
          add_le_add (hA_place a₁ ha₁ w) (hA_place a₂ ha₂ w)
      _ = (26 * (M : ℝ) * Real.exp Y) * Real.exp (u w) := by ring
  have hAA_add_le : ((A + A).card : ℝ) ≤ (52 * (M : ℝ) * Real.exp Y + 3) ^ d := by
    have hR_nn : 0 ≤ 26 * (M : ℝ) * Real.exp Y := by positivity
    have hbd := card_anisotropic_ringOfIntegers_le (A + A) u hR_nn hu_sum hsum_int hsum_place
    convert hbd using 2
    ring
  have hAA_mul_sub :
      A * A ⊆ ((G * G) ×ˢ (P ×ˢ P)).image
        (fun x : (𝓞 K)ˣ × (𝓞 K × 𝓞 K) => ((x.1 : 𝓞 K) : K) * ((x.2.1 : K) * (x.2.2 : K))) := by
    intro z hz
    rcases Finset.mem_mul.mp hz with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    rcases Finset.mem_image.mp ha₁ with ⟨⟨g₁, p₁⟩, h₁, rfl⟩
    rcases Finset.mem_image.mp ha₂ with ⟨⟨g₂, p₂⟩, h₂, rfl⟩
    rcases Finset.mem_product.mp h₁ with ⟨hg₁, hp₁⟩
    rcases Finset.mem_product.mp h₂ with ⟨hg₂, hp₂⟩
    refine Finset.mem_image.mpr
      ⟨(g₁ * g₂, (p₁, p₂)),
       Finset.mem_product.mpr ⟨Finset.mul_mem_mul hg₁ hg₂, Finset.mem_product.mpr ⟨hp₁, hp₂⟩⟩,
       ?_⟩
    dsimp
    push_cast
    ring
  have hAA_mul_le : (A * A).card ≤ 2 ^ d * G.card * pTarget ^ 2 := by
    calc (A * A).card
        ≤ (((G * G) ×ˢ (P ×ˢ P)).image
            (fun x : (𝓞 K)ˣ × (𝓞 K × 𝓞 K) =>
              ((x.1 : 𝓞 K) : K) * ((x.2.1 : K) * (x.2.2 : K)))).card :=
          Finset.card_le_card hAA_mul_sub
      _ ≤ ((G * G) ×ˢ (P ×ˢ P)).card := Finset.card_image_le
      _ = (G * G).card * (P.card * P.card) := by
          rw [Finset.card_product, Finset.card_product]
      _ = (G * G).card * pTarget ^ 2 := by rw [hP_card, sq]
      _ ≤ (2 ^ d * G.card) * pTarget ^ 2 := Nat.mul_le_mul_right _ hGG_le
  exact ⟨G, A, hA_card, hG_lo, hAA_mul_le, hAA_add_le⟩

/-- **Unconditional Full-Box Haar-Simplex Linear-Regulator Balog–Wooley Theorem**:
Over every totally real number field `K` (`d = finrank ℚ K`), for every `1 ≤ M` and `0 < Y`,
setting `pFull = #(9 M + B^+(K, 4 M))` yields `A ⊆ K` with
`(4 * M)^d * ((d * Y)^(d - 1) / (d - 1)!) ≤ #A * (√|discr K| * regulator K)`,
`#(A * A) * #G ≤ 2^d * (#A)^2`, and `#(A + A) ≤ (52 * M * exp Y + 3)^d`. -/
theorem exists_haarSimplex_balogWooley_set
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] [DecidableEq K]
    {M : ℕ} (hM : 1 ≤ M) {Y : ℝ} (hY : 0 < Y) :
    let d := Module.finrank ℚ K
    ∃ (G : Finset (𝓞 K)ˣ) (A : Finset K),
      (4 * (M : ℝ)) ^ d * (((d : ℝ) * Y) ^ (d - 1) / ((d - 1).factorial : ℝ)) ≤
        (A.card : ℝ) *
          (Real.sqrt |(NumberField.discr K : ℝ)| * NumberField.Units.regulator K) ∧
      (A * A).card * G.card ≤ 2 ^ d * A.card ^ 2 ∧
      ((A + A).card : ℝ) ≤ (52 * (M : ℝ) * Real.exp Y + 3) ^ d := by
  intro d
  let pFull := (wideShiftedIntegerBox K M).card
  obtain ⟨G, A, hA_card, hG_lo, hAA_mul, hAA_add⟩ :=
    exists_trimmed_haarSimplex_balogWooley_set K hM hY (le_refl pFull)
  have hP_lo : (4 * (M : ℝ)) ^ d ≤
      (pFull : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)| := by
    dsimp [pFull]
    rw [card_wideShiftedIntegerBox]
    exact card_additiveIntegerBox_mul_sqrt_discr_ge K (by positivity)
  refine ⟨G, A, ?_, ?_, hAA_add⟩
  · have hmul := mul_le_mul hP_lo hG_lo (by positivity) (by positivity)
    calc (4 * (M : ℝ)) ^ d * (((d : ℝ) * Y) ^ (d - 1) / ((d - 1).factorial : ℝ))
        ≤ ((pFull : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)|) *
            ((G.card : ℝ) * NumberField.Units.regulator K) := hmul
      _ = ((G.card : ℝ) * (pFull : ℝ)) *
            (Real.sqrt |(NumberField.discr K : ℝ)| * NumberField.Units.regulator K) := by ring
      _ = (A.card : ℝ) *
            (Real.sqrt |(NumberField.discr K : ℝ)| * NumberField.Units.regulator K) := by
          rw [hA_card]; push_cast; rfl
  · calc (A * A).card * G.card
        ≤ (2 ^ d * G.card * pFull ^ 2) * G.card := Nat.mul_le_mul_right _ hAA_mul
      _ = 2 ^ d * (G.card * pFull) ^ 2 := by ring
      _ = 2 ^ d * A.card ^ 2 := by rw [hA_card]

/-! ## Section 5: `k`-Fold Sumsets and Positive Non-Degenerate Unit-Sum Solutions -/

/-- `k`-fold sumset `{∑ i : Fin k, x i | x ∈ A^k}` matching `ErdosSzemeredi.Corollaries.SumProduct.sums`. -/
def manySums {R : Type*} [AddCommMonoid R] [DecidableEq R] (k : ℕ) (A : Finset R) : Finset R :=
  (Fintype.piFinset fun _ : Fin k => A).image fun x => ∑ i : Fin k, x i

/-- **Sharpened Non-Degenerate Positive Unit-Sum Lower Bound**:
Over every totally real number field `K` (`d = finrank ℚ K`), real embedding `σ : K →+* ℝ`,
`1 ≤ k`, and `0 < Y`, there exist a positive target `x₀ > 0` and a finite family
`Sol : Finset (Fin k → ℝ)` of real tuples `z` satisfying:
1. `∑ i : Fin k, z i = 1` and `∀ i, 0 < z i` (hence every nonempty subsum `∑ i ∈ I, z i > 0` is
   strictly non-degenerate),
2. every coordinate `z i` has the form `σ (u : K) / x₀` for some unit `u ∈ (𝓞 K)ˣ`, and
3. `(((d : ℝ) * Y) ^ (d - 1) / ((d - 1)! * regulator K)) ^ k ≤ #Sol * (2 * k * exp Y + 3) ^ d`. -/
theorem exists_positive_simplex_unit_solutions
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (σ : K →+* ℝ) {k : ℕ} (hk : 1 ≤ k) {Y : ℝ} (hY : 0 < Y) :
    let d := Module.finrank ℚ K
    ∃ (x₀ : ℝ) (Sol : Finset (Fin k → ℝ)),
      0 < x₀ ∧
      (∀ z ∈ Sol, (∑ i : Fin k, z i) = 1 ∧ (∀ i : Fin k, 0 < z i) ∧
        (∀ I : Finset (Fin k), I.Nonempty → (∑ i ∈ I, z i) ≠ 0) ∧
        (∀ i : Fin k, ∃ u : (𝓞 K)ˣ, z i = σ ((u : 𝓞 K) : K) / x₀)) ∧
      (((d : ℝ) * Y) ^ (d - 1) /
          (((d - 1).factorial : ℝ) * NumberField.Units.regulator K)) ^ k ≤
        (Sol.card : ℝ) * (2 * (k : ℝ) * Real.exp Y + 3) ^ d := by
  classical
  intro d
  obtain ⟨Gpos, u, hG_ne, hu_sum, hG_pos, hG_lo, hG_place⟩ :=
    exists_supremumSimplex_posUnitSet K σ hY
  let A : Finset K := Gpos.image (fun g : (𝓞 K)ˣ => ((g : 𝓞 K) : K))
  have hA_card : A.card = Gpos.card :=
    Finset.card_image_of_injective _ (fun g₁ g₂ h => Units.ext (RingOfIntegers.ext h))
  have hA_ne : A.Nonempty := hG_ne.image _
  let tuples : Finset (Fin k → K) := Fintype.piFinset fun _ : Fin k => A
  let sumMap : (Fin k → K) → K := fun x => ∑ i : Fin k, x i
  have htuples_ne : tuples.Nonempty := by
    rcases hA_ne with ⟨a₀, ha₀⟩
    exact ⟨fun _ => a₀, Fintype.mem_piFinset.mpr fun _ => ha₀⟩
  have himg_ne : (manySums k A).Nonempty := htuples_ne.image sumMap
  -- Pigeonhole over fibers of `sumMap : tuples → manySums k A`:
  have hex_fiber :
      ∃ s₀ ∈ manySums k A,
        tuples.card ≤ (manySums k A).card * (tuples.filter fun x => sumMap x = s₀).card := by
    by_contra hno
    push Not at hno
    have hpart : tuples.card =
        ∑ s ∈ manySums k A, (tuples.filter fun x => sumMap x = s).card :=
      Finset.card_eq_sum_card_image sumMap tuples
    have hlt :
        (manySums k A).card * tuples.card <
          (manySums k A).card * tuples.card := by
      calc (manySums k A).card * tuples.card
          = ∑ s ∈ manySums k A, (manySums k A).card *
              (tuples.filter fun x => sumMap x = s).card := by
              rw [hpart, Finset.mul_sum]
        _ < ∑ _s ∈ manySums k A, tuples.card :=
              Finset.sum_lt_sum_of_nonempty himg_ne hno
        _ = (manySums k A).card * tuples.card := by
              rw [Finset.sum_const, smul_eq_mul]
    exact lt_irrefl _ hlt
  rcases hex_fiber with ⟨s₀, hs₀, hfib_ge⟩
  let Fib := tuples.filter fun x => sumMap x = s₀
  have hA_pos : ∀ a ∈ A, 0 < σ a := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨g, hg, rfl⟩
    exact hG_pos g hg
  have hs₀_pos : 0 < σ s₀ := by
    rcases Finset.mem_image.mp hs₀ with ⟨x, hx, rfl⟩
    rw [map_sum]
    have hfin_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
    exact Finset.sum_pos (fun i _ => hA_pos (x i) ((Fintype.mem_piFinset.mp hx) i)) hfin_ne
  let toRealTuple : (Fin k → K) → (Fin k → ℝ) := fun x i => σ (x i) / σ s₀
  have htoReal_inj : Function.Injective toRealTuple := by
    intro x₁ x₂ h
    funext i
    have hi := congrFun h i
    dsimp [toRealTuple] at hi
    have hσ_eq : σ (x₁ i) = σ (x₂ i) := (div_left_inj' hs₀_pos.ne').mp hi
    exact σ.injective hσ_eq
  let Sol : Finset (Fin k → ℝ) := Fib.image toRealTuple
  have hSol_card : Sol.card = Fib.card := Finset.card_image_of_injective _ htoReal_inj
  -- Upper bound on `#(manySums k A)`:
  have hsum_int : ∀ s ∈ manySums k A, ∃ α : 𝓞 K, (α : K) = s := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨x, hx, rfl⟩
    have hx_int : ∀ i : Fin k, ∃ α : 𝓞 K, (α : K) = x i := by
      intro i
      rcases Finset.mem_image.mp ((Fintype.mem_piFinset.mp hx) i) with ⟨g, _, hgx⟩
      exact ⟨(g : 𝓞 K), hgx⟩
    choose α hα using hx_int
    refine ⟨∑ i : Fin k, α i, ?_⟩
    push_cast
    exact Finset.sum_congr rfl fun i _ => hα i
  have hsum_place : ∀ s ∈ manySums k A, ∀ w : InfinitePlace K,
      w s ≤ ((k : ℝ) * Real.exp Y) * Real.exp (u w) := by
    intro s hs w
    rcases Finset.mem_image.mp hs with ⟨x, hx, rfl⟩
    -- Triangle inequality for `w` across `Finset.univ : Finset (Fin k)`:
    have htri : ∀ (T : Finset (Fin k)),
        w (∑ i ∈ T, x i) ≤ ∑ i ∈ T, w (x i) := by
      intro T
      induction T using Finset.cons_induction with
      | empty =>
        simp
      | cons i T hi ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact (totallyReal_place_add_le w (x i) _).trans (add_le_add_right ih (w (x i)))
    calc w (∑ i : Fin k, x i)
        ≤ ∑ i : Fin k, w (x i) := htri Finset.univ
      _ ≤ ∑ _i : Fin k, Real.exp (u w + Y) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rcases Finset.mem_image.mp ((Fintype.mem_piFinset.mp hx) i) with ⟨g, hg, hgx⟩
          rw [← hgx]
          exact hG_place g hg w
      _ = ((k : ℝ) * Real.exp Y) * Real.exp (u w) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.exp_add]
          ring
  have hmany_le : ((manySums k A).card : ℝ) ≤ (2 * (k : ℝ) * Real.exp Y + 3) ^ d := by
    have hR_nn : 0 ≤ (k : ℝ) * Real.exp Y := by positivity
    have hbd := card_anisotropic_ringOfIntegers_le (manySums k A) u hR_nn hu_sum hsum_int hsum_place
    convert hbd using 2
    ring
  refine ⟨σ s₀, Sol, hs₀_pos, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx_fib, rfl⟩
    have hx_tup : x ∈ tuples := (Finset.mem_filter.mp hx_fib).1
    have hx_sum : sumMap x = s₀ := (Finset.mem_filter.mp hx_fib).2
    have hz_pos : ∀ i : Fin k, 0 < toRealTuple x i := fun i =>
      div_pos (hA_pos (x i) ((Fintype.mem_piFinset.mp hx_tup) i)) hs₀_pos
    refine ⟨?_, hz_pos, ?_, ?_⟩
    · dsimp [toRealTuple]
      rw [← Finset.sum_div, ← map_sum]
      change σ (sumMap x) / σ s₀ = 1
      rw [hx_sum, div_self hs₀_pos.ne']
    · intro I hI
      exact (Finset.sum_pos (fun i _ => hz_pos i) hI).ne'
    · intro i
      rcases Finset.mem_image.mp ((Fintype.mem_piFinset.mp hx_tup) i) with ⟨g, _, hgx⟩
      exact ⟨g, by dsimp [toRealTuple]; rw [← hgx]⟩
  · have hreg_pos : 0 < NumberField.Units.regulator K := NumberField.Units.regulator_pos K
    have hG_div :
        ((d : ℝ) * Y) ^ (d - 1) / (((d - 1).factorial : ℝ) * NumberField.Units.regulator K) ≤
          (A.card : ℝ) := by
      rw [hA_card, div_mul_eq_div_div, div_le_iff₀ hreg_pos]
      exact hG_lo
    have htuples_card : tuples.card = A.card ^ k := by
      simp [tuples, Fintype.card_piFinset]
    calc (((d : ℝ) * Y) ^ (d - 1) /
            (((d - 1).factorial : ℝ) * NumberField.Units.regulator K)) ^ k
        ≤ (A.card : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hG_div k
      _ = (tuples.card : ℝ) := by exact_mod_cast htuples_card.symm
      _ ≤ ((manySums k A).card : ℝ) * (Fib.card : ℝ) := by exact_mod_cast hfib_ge
      _ = (Sol.card : ℝ) * ((manySums k A).card : ℝ) := by rw [hSol_card, mul_comm]
      _ ≤ (Sol.card : ℝ) * (2 * (k : ℝ) * Real.exp Y + 3) ^ d :=
          mul_le_mul_of_nonneg_left hmany_le (Nat.cast_nonneg _)

end TruthMines.RealSumProductHaarSimplexExponents
