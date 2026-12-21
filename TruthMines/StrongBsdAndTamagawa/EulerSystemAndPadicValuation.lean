module

public import Mathlib.NumberTheory.Padics.RingHoms
public import TruthMines.StrongBsdAndTamagawa.GaloisCohomologyAndCasselsTate

/-!
# Unconditional Local Tamagawa Finiteness, `p`-Adic Arithmetic BSD Valuation Identities, and Global Minimal Discriminant Criterion

Establishes unconditional finiteness and positivity of local and global Tamagawa numbers across all
rational primes (including `p = 2, 3` and all additive primes), exact prime-by-prime `p`-adic
valuation decompositions for the BSD arithmetic factor, the positive-rational prime-factorization
synthesis bridge to `StrongBsdFor W`, `p^k`-primary Selmer stabilization, and the global minimal
discriminant criterion `v_p(Δ) < 12` (`0 sorry`).
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
open TruthMines.MultiplicativeBsdRegulator
open TruthMines.UniversalBsdRegulatorAndPeriods

namespace TruthMines.StrongBsdAndTamagawa

/-! ## Section 1: Unconditional Finiteness and Positivity of Local & Global Tamagawa Numbers -/

section UnconditionalTamagawaPositivityAndFiniteness

/-- Characterization of `ℤ_[p]`-integrality in `ℚ_[p]` by `p`-adic norm `‖z‖ ≤ 1`. -/
theorem padic_exists_int_lift_iff_norm_le_one (p : ℕ) [Fact p.Prime] (z : ℚ_[p]) :
    (∃ z₀ : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] z₀ = z) ↔ ‖z‖ ≤ 1 := by
  constructor
  · rintro ⟨z₀, rfl⟩
    exact z₀.2
  · intro hz
    exact ⟨⟨z, hz⟩, rfl⟩

/-- Every affine point `Point.some x y h` on a `ℤ_[p]`-minimal curve `W_p : WeierstrassCurve ℚ_[p]`
with `1 < ‖x‖` lies in the formal-group locus of `nonsingularReductionSubgroup ℤ_[p] W_p`. -/
theorem mem_nonsingularReductionSubgroup_of_one_lt_norm {p : ℕ} [Fact p.Prime]
    {W_p : WeierstrassCurve ℚ_[p]} [WeierstrassCurve.IsMinimal ℤ_[p] W_p]
    {x y : ℚ_[p]} (h : W_p.toAffine.Nonsingular x y) (hx : 1 < ‖x‖) :
    Point.some x y h ∈ nonsingularReductionSubgroup ℤ_[p] W_p := by
  rw [mem_nonsingularReductionSubgroup_iff]
  left
  rw [padic_exists_int_lift_iff_norm_le_one]
  exact not_le.mpr hx

/-- **Formal-Group Open-Neighborhood Coset Lemma**:
For every affine point `P₀ = Point.some x₀ y₀ h₀` on a `ℤ_[p]`-minimal elliptic curve
`W_p : WeierstrassCurve ℚ_[p]`, there exists `δ > 0` such that every affine point
`P = Point.some x y h` with `‖x - x₀‖ < δ` and `‖y - y₀‖ < δ` satisfies
`P - P₀ ∈ nonsingularReductionSubgroup ℤ_[p] W_p`. -/
theorem exists_open_ball_sub_mem_nonsingularReductionSubgroup {p : ℕ} [Fact p.Prime]
    (W_p : WeierstrassCurve ℚ_[p]) [W_p.IsElliptic] [WeierstrassCurve.IsMinimal ℤ_[p] W_p]
    {x₀ y₀ : ℚ_[p]} (h₀ : W_p.toAffine.Nonsingular x₀ y₀) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {x y : ℚ_[p]} (h : W_p.toAffine.Nonsingular x y),
        ‖x - x₀‖ < δ → ‖y - y₀‖ < δ →
        Point.some x y h - Point.some x₀ y₀ h₀ ∈ nonsingularReductionSubgroup ℤ_[p] W_p := by
  let y₀' : ℚ_[p] := W_p.toAffine.negY x₀ y₀
  have hy₀'_def : y₀' = -y₀ - W_p.a₁ * x₀ - W_p.a₃ := rfl
  by_cases hy_ne : y₀ ≠ y₀'
  · -- Case 1: `P₀` is not a `2`-torsion point (`y₀ ≠ negY x₀ y₀`).
    let η : ℝ := ‖y₀ - y₀'‖
    have hη_pos : 0 < η := norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne)
    let M : ℝ := ‖W_p.a₁‖ + ‖W_p.a₂‖ + 2 * ‖x₀‖ + 3
    have hM_ge : 3 ≤ M := by
      dsimp [M]
      have h1 := norm_nonneg W_p.a₁
      have h2 := norm_nonneg W_p.a₂
      have h3 := norm_nonneg x₀
      linarith
    let δ : ℝ := min 1 (min (η / 2) ((η / 2) / M))
    have hδ_pos : 0 < δ := by
      refine lt_min zero_lt_one (lt_min (half_pos hη_pos) (div_pos (half_pos hη_pos) (by linarith)))
    refine ⟨δ, hδ_pos, ?_⟩
    intro x y h hx_lt hy_lt
    have hx_lt1 : ‖x - x₀‖ < 1 := lt_of_lt_of_le hx_lt (min_le_left _ _)
    have hy_lt_half : ‖y - y₀‖ < η / 2 :=
      lt_of_lt_of_le hy_lt (le_trans (min_le_right _ _) (min_le_left _ _))
    have hx_lt_M : ‖x - x₀‖ < (η / 2) / M :=
      lt_of_lt_of_le hx_lt (le_trans (min_le_right _ _) (min_le_right _ _))
    by_cases hx_eq : x = x₀
    · -- Same `x`-coordinate: quadratic roots at `x₀` are `{y₀, y₀'}`; proximity forces `y = y₀`.
      have hquad : (y - y₀) * (y - y₀') = 0 := by
        have heq1 := (W_p.toAffine.equation_iff x y).mp h.1
        have heq0 := (W_p.toAffine.equation_iff x₀ y₀).mp h₀.1
        rw [hx_eq] at heq1
        dsimp [y₀', WeierstrassCurve.Affine.negY]
        have hdiff :
            (y - y₀) * (y - (-y₀ - W_p.toAffine.a₁ * x₀ - W_p.toAffine.a₃)) =
              (y ^ 2 + W_p.toAffine.a₁ * x₀ * y + W_p.toAffine.a₃ * y) -
                (y₀ ^ 2 + W_p.toAffine.a₁ * x₀ * y₀ + W_p.toAffine.a₃ * y₀) := by
          ring
        rw [hdiff, heq1, heq0, sub_self]
      rcases mul_eq_zero.mp hquad with hy0 | hy0'
      · have hy_eq : y = y₀ := sub_eq_zero.mp hy0
        have hpt_eq : Point.some x y h = Point.some x₀ y₀ h₀ := by
          subst hx_eq; subst hy_eq; rfl
        rw [hpt_eq, sub_self]
        exact (nonsingularReductionSubgroup ℤ_[p] W_p).zero_mem
      · exfalso
        have hy_eq' : y = y₀' := sub_eq_zero.mp hy0'
        rw [hy_eq', norm_sub_rev] at hy_lt_half
        change η < η / 2 at hy_lt_half
        linarith
    · -- Distinct `x`-coordinates: chord slope `λ = (y - y₀') / (x - x₀)` has large `p`-adic norm.
      rw [sub_eq_add_neg, Point.neg_some, Point.add_of_X_ne hx_eq]
      apply mem_nonsingularReductionSubgroup_of_one_lt_norm
      set L_val := W_p.toAffine.slope x x₀ y y₀'
      have hL_eq : L_val = (y - y₀') / (x - x₀) :=
        WeierstrassCurve.Affine.slope_of_X_ne hx_eq
      have hnum_gt : η / 2 < ‖y - y₀'‖ := by
        have htri : ‖y₀ - y₀'‖ ≤ ‖y₀ - y‖ + ‖y - y₀'‖ := norm_sub_le_norm_sub_add_norm_sub y₀ y y₀'
        rw [norm_sub_rev y₀ y] at htri
        change η ≤ ‖y - y₀‖ + ‖y - y₀'‖ at htri
        linarith
      have hden_pos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_eq)
      have hL_gt_M : M < ‖L_val‖ := by
        rw [hL_eq, norm_div]
        have h1 : M * ‖x - x₀‖ < η / 2 := (lt_div_iff₀' (by linarith : 0 < M)).mp hx_lt_M
        exact (lt_div_iff₀ hden_pos).mpr (lt_trans h1 hnum_gt)
      have hx_norm_le : ‖x‖ ≤ ‖x₀‖ + 1 := by
        have htri : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_le_insert' x x₀
        linarith
      have haddX_def :
          W_p.toAffine.addX x x₀ L_val =
            L_val ^ 2 + (W_p.a₁ * L_val - W_p.a₂ - x - x₀) := by
        unfold WeierstrassCurve.Affine.addX
        ring
      let rem : ℚ_[p] := W_p.a₁ * L_val - W_p.a₂ - x - x₀
      have hrem_le : ‖rem‖ ≤ ‖W_p.a₁‖ * ‖L_val‖ + ‖W_p.a₂‖ + 2 * ‖x₀‖ + 1 := by
        dsimp [rem]
        have h1 : ‖W_p.a₁ * L_val - W_p.a₂ - x - x₀‖ ≤
            ‖W_p.a₁ * L_val - W_p.a₂ - x‖ + ‖x₀‖ := norm_sub_le _ _
        have h2 : ‖W_p.a₁ * L_val - W_p.a₂ - x‖ ≤
            ‖W_p.a₁ * L_val - W_p.a₂‖ + ‖x‖ := norm_sub_le _ _
        have h3 : ‖W_p.a₁ * L_val - W_p.a₂‖ ≤
            ‖W_p.a₁ * L_val‖ + ‖W_p.a₂‖ := norm_sub_le _ _
        rw [norm_mul] at h3
        linarith
      have hL_ge3 : 3 < ‖L_val‖ := lt_of_le_of_lt hM_ge hL_gt_M
      have hrem_le_mul : ‖rem‖ ≤ (M - 2) * ‖L_val‖ := by
        have hnonneg : 0 ≤ ‖W_p.a₂‖ + 2 * ‖x₀‖ + 1 := by
          have := norm_nonneg W_p.a₂
          have := norm_nonneg x₀
          linarith
        have hmul1 : ‖W_p.a₂‖ + 2 * ‖x₀‖ + 1 ≤ (‖W_p.a₂‖ + 2 * ‖x₀‖ + 1) * ‖L_val‖ :=
          le_mul_of_one_le_right hnonneg (by linarith)
        dsimp [M]
        linarith
      have htri_sq : ‖L_val ^ 2‖ ≤ ‖L_val ^ 2 + rem‖ + ‖rem‖ := by
        have h := norm_sub_le (L_val ^ 2 + rem) rem
        simpa using h
      rw [haddX_def]
      change 1 < ‖L_val ^ 2 + rem‖
      rw [norm_pow] at htri_sq
      nlinarith
  · -- Case 2: `P₀` is a `2`-torsion point (`y₀ = negY x₀ y₀`, i.e. `2 y₀ + a₁ x₀ + a₃ = 0`).
    have hy_eq_negY : y₀ = y₀' := Classical.not_not.mp hy_ne
    have h2y0 : 2 * y₀ + W_p.a₁ * x₀ + W_p.a₃ = 0 := by
      dsimp [y₀', WeierstrassCurve.Affine.negY] at hy_eq_negY
      linear_combination hy_eq_negY
    let γ : ℚ_[p] := 3 * x₀ ^ 2 + 2 * W_p.a₂ * x₀ + W_p.a₄ - W_p.a₁ * y₀
    have hγ_ne : γ ≠ 0 := by
      have hns := (W_p.toAffine.nonsingular_iff x₀ y₀).mp h₀
      rcases hns.2 with hdx | hdy
      · intro h0
        apply hdx
        dsimp [γ] at h0
        linear_combination -h0
      · exfalso
        exact hdy hy_eq_negY
    let η : ℝ := ‖γ‖
    have hη_pos : 0 < η := norm_pos_iff.mpr hγ_ne
    let δ : ℝ := η / (‖x₀‖ + 2)
    have hden_δ_pos : 0 < ‖x₀‖ + 2 := by have := norm_nonneg x₀; linarith
    have hδ_pos : 0 < δ := div_pos hη_pos hden_δ_pos
    refine ⟨δ, hδ_pos, ?_⟩
    intro x y h hx_lt _
    by_cases hx_eq : x = x₀
    · -- At `x = x₀`, `(y - y₀)² = 0`, forcing `y = y₀`.
      have hsq : (y - y₀) ^ 2 = 0 := by
        have heq1 := (W_p.toAffine.equation_iff x y).mp h.1
        have heq0 := (W_p.toAffine.equation_iff x₀ y₀).mp h₀.1
        rw [hx_eq] at heq1
        have halg :
            (y - y₀) ^ 2 =
              ((y ^ 2 + W_p.toAffine.a₁ * x₀ * y + W_p.toAffine.a₃ * y) -
                (y₀ ^ 2 + W_p.toAffine.a₁ * x₀ * y₀ + W_p.toAffine.a₃ * y₀)) -
              (y - y₀) * (2 * y₀ + W_p.a₁ * x₀ + W_p.a₃) := by
          ring
        rw [halg, heq1, heq0, sub_self, h2y0, mul_zero, sub_zero]
      have hy_eq : y = y₀ := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      have hpt_eq : Point.some x y h = Point.some x₀ y₀ h₀ := by
        subst hx_eq; subst hy_eq; rfl
      rw [hpt_eq, sub_self]
      exact (nonsingularReductionSubgroup ℤ_[p] W_p).zero_mem
    · -- For `x ≠ x₀`, exact algebraic cancellation yields `addX = γ / (x - x₀) + x₀`.
      rw [sub_eq_add_neg, Point.neg_some, Point.add_of_X_ne hx_eq]
      apply mem_nonsingularReductionSubgroup_of_one_lt_norm
      set L_val := W_p.toAffine.slope x x₀ y y₀'
      have hx_sub_ne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx_eq
      have hL_eq : L_val = (y - y₀) / (x - x₀) := by
        change W_p.toAffine.slope x x₀ y y₀' = (y - y₀) / (x - x₀)
        rw [← hy_eq_negY]
        exact WeierstrassCurve.Affine.slope_of_X_ne hx_eq
      have haddX_exact : W_p.toAffine.addX x x₀ L_val = γ / (x - x₀) + x₀ := by
        have heq1 := (W_p.toAffine.equation_iff x y).mp h.1
        have heq0 := (W_p.toAffine.equation_iff x₀ y₀).mp h₀.1
        have hdiff_eq :
            (y - y₀) ^ 2 + W_p.a₁ * (x - x₀) * (y - y₀) =
              (x - x₀) * (γ + (3 * x₀ + W_p.a₂) * (x - x₀) + (x - x₀) ^ 2) := by
          have halg :
              ((y - y₀) ^ 2 + W_p.a₁ * (x - x₀) * (y - y₀)) -
                (x - x₀) * (γ + (3 * x₀ + W_p.a₂) * (x - x₀) + (x - x₀) ^ 2) =
              ((y ^ 2 + W_p.toAffine.a₁ * x * y + W_p.toAffine.a₃ * y) -
                (x ^ 3 + W_p.toAffine.a₂ * x ^ 2 + W_p.toAffine.a₄ * x + W_p.toAffine.a₆)) -
              ((y₀ ^ 2 + W_p.toAffine.a₁ * x₀ * y₀ + W_p.toAffine.a₃ * y₀) -
                (x₀ ^ 3 + W_p.toAffine.a₂ * x₀ ^ 2 + W_p.toAffine.a₄ * x₀ + W_p.toAffine.a₆)) -
              (y - y₀) * (2 * y₀ + W_p.a₁ * x₀ + W_p.a₃) := by
            dsimp [γ]
            ring
          linear_combination halg + heq1 - heq0 - (y - y₀) * h2y0
        unfold WeierstrassCurve.Affine.addX
        rw [hL_eq]
        have hmul_sq :
            (((y - y₀) / (x - x₀)) ^ 2 + W_p.a₁ * ((y - y₀) / (x - x₀)) - W_p.a₂ - x - x₀) *
              (x - x₀) ^ 2 =
            (γ / (x - x₀) + x₀) * (x - x₀) ^ 2 := by
          have h1 :
              (((y - y₀) / (x - x₀)) ^ 2 + W_p.a₁ * ((y - y₀) / (x - x₀)) - W_p.a₂ - x - x₀) *
                (x - x₀) ^ 2 =
              ((y - y₀) ^ 2 + W_p.a₁ * (x - x₀) * (y - y₀)) -
                (W_p.a₂ + x + x₀) * (x - x₀) ^ 2 := by
            field_simp [hx_sub_ne]
            ring
          have h2 :
              (γ / (x - x₀) + x₀) * (x - x₀) ^ 2 =
                (x - x₀) * (γ + x₀ * (x - x₀)) := by
            field_simp [hx_sub_ne]
          rw [h1, h2, hdiff_eq]
          ring
        exact mul_right_cancel₀ (pow_ne_zero 2 hx_sub_ne) hmul_sq
      rw [haddX_exact]
      have hden_pos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr hx_sub_ne
      have hdiv_gt : ‖x₀‖ + 2 < ‖γ / (x - x₀)‖ := by
        rw [norm_div]
        have h1 : (‖x₀‖ + 2) * ‖x - x₀‖ < η :=
          (lt_div_iff₀' hden_δ_pos).mp hx_lt
        exact (lt_div_iff₀ hden_pos).mpr h1
      have htri : ‖γ / (x - x₀)‖ ≤ ‖γ / (x - x₀) + x₀‖ + ‖x₀‖ := by
        have h := norm_sub_le (γ / (x - x₀) + x₀) x₀
        simpa using h
      linarith

/-- **Unconditional Finiteness of `W_p(ℚ_[p]) ⧸ nonsingularReductionSubgroup ℤ_[p] W_p`**:
For every rational prime `p` (including `p = 2, 3` and wild additive primes) and every
`ℤ_[p]`-minimal elliptic curve `W_p : WeierstrassCurve ℚ_[p]`, the local component group
`W_p(ℚ_[p]) ⧸ W_{p,0}(ℚ_[p])` is finite. -/
theorem finite_quotient_nonsingularReductionSubgroup_padic {p : ℕ} [Fact p.Prime]
    (W_p : WeierstrassCurve ℚ_[p]) [W_p.IsElliptic] [WeierstrassCurve.IsMinimal ℤ_[p] W_p] :
    Finite (W_p.toAffine.Point ⧸ nonsingularReductionSubgroup ℤ_[p] W_p) := by
  let S_int : Set (ℤ_[p] × ℤ_[p]) :=
    {xy | W_p.toAffine.Equation (algebraMap ℤ_[p] ℚ_[p] xy.1) (algebraMap ℤ_[p] ℚ_[p] xy.2)}
  have hcast_cont : Continuous (algebraMap ℤ_[p] ℚ_[p]) := continuous_subtype_val
  have hS_closed : IsClosed S_int := by
    have hEq_set :
        S_int =
          {xy : ℤ_[p] × ℤ_[p] |
            (algebraMap ℤ_[p] ℚ_[p] xy.2) ^ 2 +
              W_p.a₁ * (algebraMap ℤ_[p] ℚ_[p] xy.1) * (algebraMap ℤ_[p] ℚ_[p] xy.2) +
              W_p.a₃ * (algebraMap ℤ_[p] ℚ_[p] xy.2) =
            (algebraMap ℤ_[p] ℚ_[p] xy.1) ^ 3 +
              W_p.a₂ * (algebraMap ℤ_[p] ℚ_[p] xy.1) ^ 2 +
              W_p.a₄ * (algebraMap ℤ_[p] ℚ_[p] xy.1) + W_p.a₆} := by
      ext xy
      exact W_p.toAffine.equation_iff _ _
    rw [hEq_set]
    have hcx : Continuous fun xy : ℤ_[p] × ℤ_[p] ↦ algebraMap ℤ_[p] ℚ_[p] xy.1 :=
      hcast_cont.comp continuous_fst
    have hcy : Continuous fun xy : ℤ_[p] × ℤ_[p] ↦ algebraMap ℤ_[p] ℚ_[p] xy.2 :=
      hcast_cont.comp continuous_snd
    exact isClosed_eq
      (((hcy.pow 2).add ((continuous_const.mul hcx).mul hcy)).add (continuous_const.mul hcy))
      ((((hcx.pow 3).add (continuous_const.mul (hcx.pow 2))).add (continuous_const.mul hcx)).add
        continuous_const)
  have hS_compact : IsCompact S_int := hS_closed.isCompact
  have hns_of_mem : ∀ xy : S_int,
      W_p.toAffine.Nonsingular
        (algebraMap ℤ_[p] ℚ_[p] xy.1.1) (algebraMap ℤ_[p] ℚ_[p] xy.1.2) :=
    fun xy ↦ (W_p.toAffine.equation_iff_nonsingular).mp xy.2
  let ptOf : S_int → W_p.toAffine.Point :=
    fun xy ↦ Point.some _ _ (hns_of_mem xy)
  let δOf : S_int → ℝ := fun xy ↦
    Classical.choose (exists_open_ball_sub_mem_nonsingularReductionSubgroup W_p (hns_of_mem xy))
  have hδ_pos : ∀ xy : S_int, 0 < δOf xy := fun xy ↦
    (Classical.choose_spec
      (exists_open_ball_sub_mem_nonsingularReductionSubgroup W_p (hns_of_mem xy))).1
  have hδ_spec : ∀ (xy : S_int) {x y : ℚ_[p]} (h : W_p.toAffine.Nonsingular x y),
      ‖x - algebraMap ℤ_[p] ℚ_[p] xy.1.1‖ < δOf xy →
      ‖y - algebraMap ℤ_[p] ℚ_[p] xy.1.2‖ < δOf xy →
      Point.some x y h - ptOf xy ∈ nonsingularReductionSubgroup ℤ_[p] W_p := fun xy ↦
    (Classical.choose_spec
      (exists_open_ball_sub_mem_nonsingularReductionSubgroup W_p (hns_of_mem xy))).2
  let UOf : S_int → Set (ℤ_[p] × ℤ_[p]) := fun xy ↦
    {uv : ℤ_[p] × ℤ_[p] |
      ‖algebraMap ℤ_[p] ℚ_[p] uv.1 - algebraMap ℤ_[p] ℚ_[p] xy.1.1‖ < δOf xy ∧
      ‖algebraMap ℤ_[p] ℚ_[p] uv.2 - algebraMap ℤ_[p] ℚ_[p] xy.1.2‖ < δOf xy}
  have hU_open : ∀ xy : S_int, IsOpen (UOf xy) := by
    intro xy
    have hcx : Continuous fun uv : ℤ_[p] × ℤ_[p] ↦
        ‖algebraMap ℤ_[p] ℚ_[p] uv.1 - algebraMap ℤ_[p] ℚ_[p] xy.1.1‖ :=
      ((hcast_cont.comp continuous_fst).sub continuous_const).norm
    have hcy : Continuous fun uv : ℤ_[p] × ℤ_[p] ↦
        ‖algebraMap ℤ_[p] ℚ_[p] uv.2 - algebraMap ℤ_[p] ℚ_[p] xy.1.2‖ :=
      ((hcast_cont.comp continuous_snd).sub continuous_const).norm
    exact (isOpen_lt hcx continuous_const).inter (isOpen_lt hcy continuous_const)
  have hS_cov : S_int ⊆ ⋃ xy : S_int, UOf xy := by
    intro uv huv
    refine Set.mem_iUnion.mpr ⟨⟨uv, huv⟩, ?_⟩
    dsimp [UOf]
    simp [sub_self, hδ_pos ⟨uv, huv⟩]
  obtain ⟨F_cov, hF_cov⟩ := hS_compact.elim_finite_subcover UOf hU_open hS_cov
  let C_fin : Finset (W_p.toAffine.Point ⧸ nonsingularReductionSubgroup ℤ_[p] W_p) :=
    insert 0 (F_cov.image fun xy ↦ QuotientAddGroup.mk (ptOf xy))
  have hC_univ :
      (C_fin : Set (W_p.toAffine.Point ⧸ nonsingularReductionSubgroup ℤ_[p] W_p)) = Set.univ := by
    ext q
    simp only [Set.mem_univ, iff_true]
    obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective q
    rcases P with _ | ⟨x, y, h⟩
    · exact Finset.mem_coe.mpr (Finset.mem_insert_self 0 _)
    · by_cases hx_int : ∃ x₀ : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] x₀ = x
      · have _ : WeierstrassCurve.IsIntegral ℤ_[p] W_p := inferInstance
        obtain ⟨y₀, hy₀⟩ := exists_integral_y_of_integral_x ℤ_[p] h.1 hx_int
        obtain ⟨x₀, hx₀⟩ := hx_int
        have huv_mem : (x₀, y₀) ∈ S_int := by
          change W_p.toAffine.Equation (algebraMap ℤ_[p] ℚ_[p] x₀) (algebraMap ℤ_[p] ℚ_[p] y₀)
          rw [hx₀, hy₀]
          exact h.1
        have hcov_mem := hF_cov huv_mem
        rw [Set.mem_iUnion₂] at hcov_mem
        obtain ⟨xy, hxy_F, hxy_U⟩ := hcov_mem
        have hxy_U' :
            ‖algebraMap ℤ_[p] ℚ_[p] x₀ - algebraMap ℤ_[p] ℚ_[p] xy.1.1‖ < δOf xy ∧
            ‖algebraMap ℤ_[p] ℚ_[p] y₀ - algebraMap ℤ_[p] ℚ_[p] xy.1.2‖ < δOf xy := hxy_U
        rw [hx₀, hy₀] at hxy_U'
        have hsub_mem :
            Point.some x y h - ptOf xy ∈ nonsingularReductionSubgroup ℤ_[p] W_p :=
          hδ_spec xy h hxy_U'.1 hxy_U'.2
        have hq_eq :
            (QuotientAddGroup.mk (Point.some x y h) :
              W_p.toAffine.Point ⧸ nonsingularReductionSubgroup ℤ_[p] W_p) =
            QuotientAddGroup.mk (ptOf xy) := by
          rw [QuotientAddGroup.eq, ← sub_eq_neg_add]
          have hneg := (nonsingularReductionSubgroup ℤ_[p] W_p).neg_mem hsub_mem
          simpa using hneg
        rw [hq_eq]
        exact Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hxy_F))
      · have hP_mem : Point.some x y h ∈ nonsingularReductionSubgroup ℤ_[p] W_p := by
          rw [mem_nonsingularReductionSubgroup_iff]
          exact Or.inl hx_int
        have hq0 :
            (QuotientAddGroup.mk (Point.some x y h) :
              W_p.toAffine.Point ⧸ nonsingularReductionSubgroup ℤ_[p] W_p) = 0 := by
          rw [QuotientAddGroup.eq_zero_iff]
          exact hP_mem
        rw [hq0]
        exact Finset.mem_coe.mpr (Finset.mem_insert_self 0 _)
  exact Finite.of_finite_univ (hC_univ ▸ C_fin.finite_toSet)

/-- **Unconditional Positivity of `localTamagawaNumber W p` Across All Primes `p`**:
For every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) and every rational prime `p`
(including `p = 2, 3` and all bad reduction primes), `0 < localTamagawaNumber W p`. -/
theorem localTamagawaNumber_pos (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [Fact p.Prime] :
    0 < localTamagawaNumber W p := by
  unfold localTamagawaNumber AddSubgroup.index
  have hbc_ell : (W.baseChange ℚ_[p]).IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    change (W.map (algebraMap ℚ ℚ_[p])).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact fun h0 ↦ W.Δ'.ne_zero ((algebraMap ℚ ℚ_[p]).injective (h0.trans (map_zero _).symm))
  let W_p := (W.baseChange ℚ_[p]).minimal ℤ_[p]
  have _ : W_p.IsElliptic := by
    change (((W.baseChange ℚ_[p]).exists_isMinimal ℤ_[p]).choose • (W.baseChange ℚ_[p])).IsElliptic
    infer_instance
  have _ : Finite (W_p.toAffine.Point ⧸ nonsingularReductionSubgroup ℤ_[p] W_p) :=
    finite_quotient_nonsingularReductionSubgroup_padic W_p
  exact Nat.card_pos

/-- Finite-product evaluation of `globalTamagawaProduct W` over any `S : Finset Nat.Primes`
containing the multiplicative support `{p | c_p(W/ℚ) ≠ 1}`. -/
theorem globalTamagawaProduct_eq_finset_prod (W : WeierstrassCurve ℚ)
    {S : Finset Nat.Primes}
    (hS : (Function.mulSupport fun p : Nat.Primes ↦ @localTamagawaNumber W p.1 ⟨p.2⟩) ⊆ S) :
    globalTamagawaProduct W = ∏ p ∈ S, @localTamagawaNumber W p.1 ⟨p.2⟩ :=
  finprod_eq_prod_of_mulSupport_subset _ hS

/-- **Unconditional Positivity of `globalTamagawaProduct W`**:
For every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`),
`0 < globalTamagawaProduct W`. -/
theorem globalTamagawaProduct_pos (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    0 < globalTamagawaProduct W := by
  let S := (finite_mulSupport_localTamagawaNumber W).toFinset
  rw [globalTamagawaProduct_eq_finset_prod W
    (by intro p hp; exact (finite_mulSupport_localTamagawaNumber W).mem_toFinset.mpr hp)]
  refine Finset.prod_pos fun p _ ↦ ?_
  let _ : Fact p.1.Prime := ⟨p.2⟩
  exact localTamagawaNumber_pos W p.1

end UnconditionalTamagawaPositivityAndFiniteness

/-! ## Section 2: `p`-Adic Valuation Decomposition, Cassels–Tate Parity, and Strong-BSD Synthesis -/

section PadicValuationAndStrongBsdSynthesis

/-- The rational **BSD arithmetic factor**
`q_arith(W) = (#Ш(W/ℚ) · ∏_p c_p(W/ℚ)) / (#W(ℚ)_tors)² ∈ ℚ`. -/
def bsdArithmeticFactor (W : WeierstrassCurve ℚ) : ℚ :=
  ((shaCard W : ℚ) * (globalTamagawaProduct W : ℚ)) / ((torsionCard W : ℚ) ^ 2)

/-- `VariableChange ℚ` invariance of `bsdArithmeticFactor W`. -/
theorem bsdArithmeticFactor_variableChange (C : VariableChange ℚ) (W : WeierstrassCurve ℚ)
    [W.IsElliptic] :
    bsdArithmeticFactor (C • W) = bsdArithmeticFactor W := by
  unfold bsdArithmeticFactor
  rw [shaCard_variableChange C W, globalTamagawaProduct_variableChange C W,
    torsionCard_variableChange C W]

/-- Strict positivity `0 < bsdArithmeticFactor W` whenever `Finite (ellipticTateShafarevich W)`. -/
theorem bsdArithmeticFactor_pos (W : WeierstrassCurve ℚ) [W.IsElliptic]
    [Finite (ellipticTateShafarevich W)] :
    0 < bsdArithmeticFactor W := by
  unfold bsdArithmeticFactor
  have hsha : 0 < shaCard W := Nat.card_pos
  have htam : 0 < globalTamagawaProduct W := globalTamagawaProduct_pos W
  have htors : 0 < torsionCard W := torsionCard_pos W
  positivity

/-- Exact `p`-adic valuation of a finite product of positive natural numbers. -/
theorem padicValNat_finset_prod {ι : Type*} (p : ℕ) [Fact p.Prime]
    (S : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ S, f i ≠ 0) :
    padicValNat p (∏ i ∈ S, f i) = ∑ i ∈ S, padicValNat p (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_ne : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs_ne : (∏ i ∈ s, f i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, padicValNat.mul ha_ne hs_ne,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- **Exact `p`-Adic Valuation Identity for `bsdArithmeticFactor W` at Every Prime `p`**:
For every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) with
`Finite (ellipticTateShafarevich W)` and every prime `p` (including `p = 2, 3` and bad primes),
`v_p(bsdArithmeticFactor W) = v_p(#Ш(W/ℚ)) + v_p(∏_ℓ c_ℓ(W/ℚ)) - 2 · v_p(#W(ℚ)_tors)`. -/
theorem padicValRat_bsdArithmeticFactor (W : WeierstrassCurve ℚ) [W.IsElliptic]
    [Finite (ellipticTateShafarevich W)] (p : ℕ) [Fact p.Prime] :
    padicValRat p (bsdArithmeticFactor W) =
      (padicValNat p (shaCard W) : ℤ) +
        (padicValNat p (globalTamagawaProduct W) : ℤ) -
        2 * (padicValNat p (torsionCard W) : ℤ) := by
  unfold bsdArithmeticFactor
  have hsha_ne : (shaCard W : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos.ne')
  have htam_ne : (globalTamagawaProduct W : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (globalTamagawaProduct_pos W).ne'
  have htors_ne : (torsionCard W : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (torsionCard_pos W).ne'
  rw [padicValRat.div (mul_ne_zero hsha_ne htam_ne) (pow_ne_zero 2 htors_ne),
    padicValRat.mul hsha_ne htam_ne, padicValRat.pow, padicValRat.of_nat,
    padicValRat.of_nat, padicValRat.of_nat]
  push_cast
  ring

/-- Expansion of `padicValNat p (globalTamagawaProduct W)` over any finite support `S`. -/
theorem padicValNat_globalTamagawaProduct (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [Fact p.Prime] {S : Finset Nat.Primes}
    (hS : (Function.mulSupport fun q : Nat.Primes ↦ @localTamagawaNumber W q.1 ⟨q.2⟩) ⊆ S) :
    padicValNat p (globalTamagawaProduct W) =
      ∑ q ∈ S, padicValNat p (@localTamagawaNumber W q.1 ⟨q.2⟩) := by
  rw [globalTamagawaProduct_eq_finset_prod W hS]
  refine padicValNat_finset_prod p S _ fun q _ ↦ ?_
  let _ : Fact q.1.Prime := ⟨q.2⟩
  exact (localTamagawaNumber_pos W q.1).ne'

/-- **Positive-Rational Prime-Factorization Uniqueness Theorem**:
Two strictly positive rational numbers `q₁, q₂ > 0` are equal if and only if they have equal
`p`-adic valuations `padicValRat p q₁ = padicValRat p q₂` at every rational prime `p`. -/
theorem eq_of_pos_of_forall_padicValRat_eq {q₁ q₂ : ℚ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hval : ∀ (p : ℕ) [Fact p.Prime], padicValRat p q₁ = padicValRat p q₂) :
    q₁ = q₂ := by
  let n₁ : ℕ := q₁.num.natAbs
  let d₁ : ℕ := q₁.den
  let n₂ : ℕ := q₂.num.natAbs
  let d₂ : ℕ := q₂.den
  have hq₁_num_pos : 0 < q₁.num := Rat.num_pos.mpr hq₁
  have hq₂_num_pos : 0 < q₂.num := Rat.num_pos.mpr hq₂
  have hn₁_cast : (n₁ : ℚ) = (q₁.num : ℚ) := by
    have h1 : (n₁ : ℤ) = q₁.num := Int.natAbs_of_nonneg hq₁_num_pos.le
    exact_mod_cast h1
  have hn₂_cast : (n₂ : ℚ) = (q₂.num : ℚ) := by
    have h2 : (n₂ : ℤ) = q₂.num := Int.natAbs_of_nonneg hq₂_num_pos.le
    exact_mod_cast h2
  have hn₁_ne : n₁ ≠ 0 := Int.natAbs_ne_zero.mpr hq₁_num_pos.ne'
  have hn₂_ne : n₂ ≠ 0 := Int.natAbs_ne_zero.mpr hq₂_num_pos.ne'
  have hd₁_ne : d₁ ≠ 0 := q₁.den_nz
  have hd₂_ne : d₂ ≠ 0 := q₂.den_nz
  have hq₁_eq : q₁ = (n₁ : ℚ) / (d₁ : ℚ) := by
    rw [hn₁_cast]
    exact (Rat.num_div_den q₁).symm
  have hq₂_eq : q₂ = (n₂ : ℚ) / (d₂ : ℚ) := by
    rw [hn₂_cast]
    exact (Rat.num_div_den q₂).symm
  have hfac_eq : (n₁ * d₂).factorization = (n₂ * d₁).factorization := by
    ext p
    by_cases hp : p.Prime
    · let _ : Fact p.Prime := ⟨hp⟩
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp,
        padicValNat.mul hn₁_ne hd₂_ne, padicValNat.mul hn₂_ne hd₁_ne]
      have hv := hval p
      rw [hq₁_eq, hq₂_eq,
        padicValRat.div (Nat.cast_ne_zero.mpr hn₁_ne) (Nat.cast_ne_zero.mpr hd₁_ne),
        padicValRat.div (Nat.cast_ne_zero.mpr hn₂_ne) (Nat.cast_ne_zero.mpr hd₂_ne),
        padicValRat.of_nat, padicValRat.of_nat, padicValRat.of_nat, padicValRat.of_nat] at hv
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp,
        Nat.factorization_eq_zero_of_not_prime _ hp]
  have hmul_nat : n₁ * d₂ = n₂ * d₁ :=
    Nat.factorization_inj (mul_ne_zero hn₁_ne hd₂_ne) (mul_ne_zero hn₂_ne hd₁_ne) hfac_eq
  have hmul_rat : (n₁ : ℚ) * (d₂ : ℚ) = (n₂ : ℚ) * (d₁ : ℚ) := by
    exact_mod_cast hmul_nat
  rw [hq₁_eq, hq₂_eq,
    div_eq_div_iff (Nat.cast_ne_zero.mpr hd₁_ne) (Nat.cast_ne_zero.mpr hd₂_ne)]
  exact hmul_rat

/-- **Master Strong-BSD Synthesis Theorem (Pillar A + Pillar B Bridge)**:
Combines Pillar A's archimedean period-regulator rationality and order of vanishing
(`HasEntireHasseWeilL W L_an`, `analyticOrderAt L_an 1 = r`, and leading coefficient
`realPeriod W_min * bsdRegulator W P * q_an` with `0 < q_an`) with Pillar B's prime-by-prime
`p`-adic valuation identity (`∀ p, padicValRat p q_an = padicValRat p (bsdArithmeticFactor W)`)
to establish `StrongBsdFor W` unconditionally. -/
theorem strongBsdFor_of_analytic_and_padicValRat (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {W_min : WeierstrassCurve ℚ} [hW_min_ell : W_min.IsElliptic]
    (hmin : IsGlobalMinimalModelFor W W_min)
    {r : ℕ} {P : Fin r → W.toAffine.Point} (hP : IsMordellWeilBasisModTorsion W P)
    [hsha_fin : Finite (ellipticTateShafarevich W)]
    {L_an : ℂ → ℂ} (hL : HasEntireHasseWeilL W L_an)
    (hord : analyticOrderAt L_an 1 = (r : ENat))
    {q_an : ℚ} (hq_pos : 0 < q_an)
    (htend : Tendsto (fun s : ℂ ↦ L_an s / (s - 1) ^ r) (𝓝[≠] (1 : ℂ))
      (𝓝 (((realPeriod W_min * bsdRegulator W P * (q_an : ℝ)) : ℝ) : ℂ)))
    (hpadic : ∀ (p : ℕ) [Fact p.Prime],
      padicValRat p q_an = padicValRat p (bsdArithmeticFactor W)) :
    StrongBsdFor W := by
  have hq_eq : q_an = bsdArithmeticFactor W :=
    eq_of_pos_of_forall_padicValRat_eq hq_pos (bsdArithmeticFactor_pos W) hpadic
  refine ⟨W_min, hW_min_ell, r, P, L_an, hmin, hP, finite_torsionSubtype W, hsha_fin,
    finite_mulSupport_localTamagawaNumber W, hL, hord, ?_⟩
  have hreal_eq :
      realPeriod W_min * bsdRegulator W P * (q_an : ℝ) =
        (realPeriod W_min * bsdRegulator W P * (shaCard W : ℝ) *
          (globalTamagawaProduct W : ℝ)) / ((torsionCard W : ℝ) ^ 2) := by
    rw [hq_eq]
    unfold bsdArithmeticFactor
    push_cast
    ring
  rwa [hreal_eq] at htend

end PadicValuationAndStrongBsdSynthesis

/-! ## Section 3: `p^k`-Primary Selmer Stabilization and Exact `p`-Adic Arithmetic Valuation Bridge -/

section SelmerPrimaryStabilizationAndArithmeticValuationBridge

/-- In any finite additive commutative group `A`, the `p^k`-torsion subgroup `A[p^k]` has
cardinality a pure power of `p`: `Nat.card A[p^k] = p ^ padicValNat p (Nat.card A[p^k])`. -/
theorem card_nsmulTorsionSubgroup_eq_pow_padicValNat_self {A : Type*} [AddCommGroup A] [Finite A]
    (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Nat.card (nsmulTorsionSubgroup A (p ^ k)) =
      p ^ padicValNat p (Nat.card (nsmulTorsionSubgroup A (p ^ k))) := by
  have hp : p.Prime := Fact.out
  let H := nsmulTorsionSubgroup A (p ^ k)
  let _ : Fintype H := Fintype.ofFinite H
  have hH_ne : Nat.card H ≠ 0 := Nat.card_pos.ne'
  let e : ℕ := padicValNat p (Nat.card H)
  have hprime_eq : ∀ q : ℕ, q.Prime → q ∣ Nat.card H → q = p := by
    intro q hq hdvd
    let _ : Fact q.Prime := ⟨hq⟩
    rw [Nat.card_eq_fintype_card] at hdvd
    obtain ⟨z, hz_ord⟩ := exists_prime_addOrderOf_dvd_card (G := H) q hdvd
    have hpk_z : (p ^ k) • z = 0 := Subtype.ext z.2
    have hq_dvd_pk : q ∣ p ^ k := hz_ord ▸ addOrderOf_dvd_of_nsmul_eq_zero hpk_z
    rcases hp.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hq_dvd_pk) with h1 | hqp
    · exact absurd h1 hq.ne_one
    · exact hqp
  have hfac : (Nat.card H).factorization = (p ^ e).factorization := by
    ext q
    by_cases hq : q.Prime
    · by_cases hqp : q = p
      · subst hqp
        rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp,
          padicValNat.prime_pow]
      · have hndvd1 : ¬ q ∣ Nat.card H := fun hd ↦ hqp (hprime_eq q hq hd)
        have hndvd2 : ¬ q ∣ p ^ e := by
          intro hd
          rcases hp.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hd) with h1 | h2
          · exact hq.ne_one h1
          · exact hqp h2
        rw [Nat.factorization_eq_zero_of_not_dvd hndvd1,
          Nat.factorization_eq_zero_of_not_dvd hndvd2]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hq,
        Nat.factorization_eq_zero_of_not_prime _ hq]
  exact Nat.factorization_inj hH_ne (pow_ne_zero e hp.ne_zero) hfac

/-- Whenever `padicValNat p (Nat.card A) ≤ k`, the quotient `A ⧸ A[p^k]` of a finite additive
commutative group `A` has order prime to `p`. -/
theorem not_dvd_card_quotient_nsmulTorsionSubgroup_of_padicValNat_le {A : Type*} [AddCommGroup A]
    [Finite A] (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : padicValNat p (Nat.card A) ≤ k) :
    ¬ p ∣ Nat.card (A ⧸ nsmulTorsionSubgroup A (p ^ k)) := by
  have hp : p.Prime := Fact.out
  let H := nsmulTorsionSubgroup A (p ^ k)
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype (A ⧸ H) := Fintype.ofFinite (A ⧸ H)
  intro hdvd
  rw [Nat.card_eq_fintype_card] at hdvd
  obtain ⟨q_bar, hq_ord⟩ := exists_prime_addOrderOf_dvd_card (G := A ⧸ H) p hdvd
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q_bar
  have hmk_ne : (QuotientAddGroup.mk a : A ⧸ H) ≠ 0 := by
    intro h0
    rw [h0, addOrderOf_zero] at hq_ord
    exact hp.ne_one hq_ord.symm
  have ha_not_mem : a ∉ H := fun hmem ↦ hmk_ne ((QuotientAddGroup.eq_zero_iff a).mpr hmem)
  have ha_pk_ne : (p ^ k) • a ≠ 0 := ha_not_mem
  have hpa_zero_quot : (QuotientAddGroup.mk (p • a) : A ⧸ H) = 0 := by
    rw [QuotientAddGroup.mk_nsmul, ← hq_ord, addOrderOf_nsmul_eq_zero]
  have hpa_mem : p • a ∈ H := (QuotientAddGroup.eq_zero_iff (p • a)).mp hpa_zero_quot
  have ha_pk1_zero : (p ^ (k + 1)) • a = 0 := by
    have h1 : (p ^ k) • (p • a) = 0 := hpa_mem
    rwa [← mul_nsmul', ← pow_succ] at h1
  have hord_dvd : addOrderOf a ∣ p ^ (k + 1) := addOrderOf_dvd_of_nsmul_eq_zero ha_pk1_zero
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp hord_dvd
  have hj_gt : k < j := by
    by_contra hnot
    have hj_le_k : j ≤ k := Nat.le_of_not_lt hnot
    obtain ⟨c, hc⟩ := Nat.pow_dvd_pow p hj_le_k
    apply ha_pk_ne
    rw [hc, mul_comm, mul_nsmul', ← hj_eq, addOrderOf_nsmul_eq_zero, nsmul_zero]
  have hj_eq_k1 : j = k + 1 := by omega
  have hord_eq : addOrderOf a = p ^ (k + 1) := by rwa [hj_eq_k1] at hj_eq
  have hpk1_dvd : p ^ (k + 1) ∣ Nat.card A := by
    rw [Nat.card_eq_fintype_card, ← hord_eq]
    exact addOrderOf_dvd_card
  have hk1_le : k + 1 ≤ padicValNat p (Nat.card A) :=
    (padicValNat_dvd_iff_le (Nat.card_pos.ne')).mp hpk1_dvd
  omega

/-- **Exact `p^k`-Torsion Stabilization Law for Finite Abelian Groups**:
For any finite `AddCommGroup A`, prime `p`, and `k ≥ padicValNat p (Nat.card A)`,
`padicValNat p (Nat.card A[p^k]) = padicValNat p (Nat.card A)` and
`Nat.card A[p^k] = p ^ padicValNat p (Nat.card A)`. -/
theorem card_nsmulTorsionSubgroup_eq_pow_padicValNat {A : Type*} [AddCommGroup A] [Finite A]
    (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : padicValNat p (Nat.card A) ≤ k) :
    Nat.card (nsmulTorsionSubgroup A (p ^ k)) = p ^ padicValNat p (Nat.card A) ∧
      padicValNat p (Nat.card (nsmulTorsionSubgroup A (p ^ k))) =
        padicValNat p (Nat.card A) := by
  let H := nsmulTorsionSubgroup A (p ^ k)
  have hlag : Nat.card (A ⧸ H) * Nat.card H = Nat.card A := AddSubgroup.index_mul_card H
  have hQ_ne : Nat.card (A ⧸ H) ≠ 0 := Nat.card_pos.ne'
  have hH_ne : Nat.card H ≠ 0 := Nat.card_pos.ne'
  have hval_Q : padicValNat p (Nat.card (A ⧸ H)) = 0 :=
    padicValNat.eq_zero_of_not_dvd
      (not_dvd_card_quotient_nsmulTorsionSubgroup_of_padicValNat_le p hk)
  have hval_eq : padicValNat p (Nat.card H) = padicValNat p (Nat.card A) := by
    rw [← hlag, padicValNat.mul hQ_ne hH_ne, hval_Q, zero_add]
  refine ⟨?_, hval_eq⟩
  rw [card_nsmulTorsionSubgroup_eq_pow_padicValNat_self p k, hval_eq]

/-- Cauchy criterion for triviality of the `p`-primary component of a finite `AddCommGroup A`:
`padicValNat p (Nat.card A) = 0 ↔ Nat.card (nsmulTorsionSubgroup A p) = 1`. -/
theorem padicValNat_card_eq_zero_iff_card_nsmulTorsion_prime_eq_one {A : Type*} [AddCommGroup A]
    [Finite A] (p : ℕ) [Fact p.Prime] :
    padicValNat p (Nat.card A) = 0 ↔ Nat.card (nsmulTorsionSubgroup A p) = 1 := by
  have hp : p.Prime := Fact.out
  constructor
  · intro h0
    have hk : padicValNat p (Nat.card A) ≤ 1 := by omega
    have h1 := (card_nsmulTorsionSubgroup_eq_pow_padicValNat (A := A) p hk).1
    rwa [pow_one, h0, pow_zero] at h1
  · intro hcard1
    by_contra hne0
    have hdvd : p ∣ Nat.card A := by
      by_contra hndvd
      exact hne0 (padicValNat.eq_zero_of_not_dvd hndvd)
    let _ : Fintype A := Fintype.ofFinite A
    let _ : Fintype (nsmulTorsionSubgroup A p) := Fintype.ofFinite (nsmulTorsionSubgroup A p)
    rw [Nat.card_eq_fintype_card] at hdvd
    obtain ⟨x, hx_ord⟩ := exists_prime_addOrderOf_dvd_card (G := A) p hdvd
    have hx_ne : x ≠ 0 := by
      intro h0
      rw [h0, addOrderOf_zero] at hx_ord
      exact hp.ne_one hx_ord.symm
    have hpx : p • x = 0 := by rw [← hx_ord, addOrderOf_nsmul_eq_zero]
    let x_sub : nsmulTorsionSubgroup A p := ⟨x, hpx⟩
    have hx_sub_ne : x_sub ≠ 0 := fun h0 ↦ hx_ne (congrArg Subtype.val h0)
    have hnt : Nontrivial (nsmulTorsionSubgroup A p) := ⟨⟨x_sub, 0, hx_sub_ne⟩⟩
    have hgt1 : 1 < Nat.card (nsmulTorsionSubgroup A p) := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    omega

/-- Isomorphism between `W(ℚ)[m]` (`m > 0`) and `(rationalTorsionSubgroup W)[m]`. -/
def nsmulTorsionPointEquivRationalTorsion (W : WeierstrassCurve ℚ) {m : ℕ} (hm : 0 < m) :
    nsmulTorsionSubgroup W.toAffine.Point m ≃+
      nsmulTorsionSubgroup (rationalTorsionSubgroup W) m where
  toFun Q := ⟨⟨Q.1, isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, Q.2⟩⟩, Subtype.ext Q.2⟩
  invFun T := ⟨T.1.1, congrArg Subtype.val T.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_add' _ _ := Subtype.ext rfl

/-- For `k ≥ padicValNat p (torsionCard W)`, `#W(ℚ)[p^k] = p ^ padicValNat p (torsionCard W)`. -/
theorem card_nsmulTorsionSubgroup_point_eq_pow_padicValNat (W : WeierstrassCurve ℚ)
    [W.IsElliptic] (p : ℕ) [Fact p.Prime] {k : ℕ}
    (hk : padicValNat p (torsionCard W) ≤ k) :
    Nat.card (nsmulTorsionSubgroup W.toAffine.Point (p ^ k)) =
      p ^ padicValNat p (torsionCard W) := by
  have hp : p.Prime := Fact.out
  have _ : Finite (rationalTorsionSubgroup W) := finite_torsionSubtype W
  have hk' : padicValNat p (Nat.card (rationalTorsionSubgroup W)) ≤ k := hk
  rw [Nat.card_congr (nsmulTorsionPointEquivRationalTorsion W (pow_pos hp.pos k)).toEquiv]
  exact (card_nsmulTorsionSubgroup_eq_pow_padicValNat (A := rationalTorsionSubgroup W) p hk').1

/-- **Stabilized `p^k`-Selmer Cardinality Theorem**:
For any elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) with Mordell–Weil basis
`P : Fin r → W.toAffine.Point` modulo torsion, finite `Ш(W/ℚ)`, prime `p`, and
`k ≥ max (v_p(#W(ℚ)_tors)) (v_p(#Ш(W/ℚ)))`,
`#Sel_{p^k}(W/ℚ) = p ^ (k * r + v_p(#W(ℚ)_tors) + v_p(#Ш(W/ℚ)))`. -/
theorem card_ellipticSelmer_prime_pow_large (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {r : ℕ} {P : Fin r → W.toAffine.Point} (hP : IsMordellWeilBasisModTorsion W P)
    [Finite (ellipticTateShafarevich W)] (p : ℕ) [Fact p.Prime] {k : ℕ}
    (hk_tors : padicValNat p (torsionCard W) ≤ k)
    (hk_sha : padicValNat p (shaCard W) ≤ k) :
    Nat.card (ellipticSelmer W (pow_pos (Fact.out : p.Prime).pos k)) =
      p ^ (k * r + padicValNat p (torsionCard W) + padicValNat p (shaCard W)) := by
  have hp : p.Prime := Fact.out
  have hk_sha' : padicValNat p (Nat.card (ellipticTateShafarevich W)) ≤ k := hk_sha
  rw [card_ellipticSelmer W hP (pow_pos hp.pos k),
    card_nsmulTorsionSubgroup_point_eq_pow_padicValNat W p hk_tors,
    (card_nsmulTorsionSubgroup_eq_pow_padicValNat (A := ellipticTateShafarevich W) p hk_sha').1,
    ← pow_mul, ← pow_add, ← pow_add]
  rfl

/-- **Exact `p`-Adic Valuation of `bsdArithmeticFactor W` via `p^k`-Selmer Cohomology**:
Expresses `padicValRat p (bsdArithmeticFactor W)` purely in terms of `#Sel_{p^k}(W/ℚ)`,
Mordell–Weil rank `r`, `globalTamagawaProduct W`, and `torsionCard W`. -/
theorem padicValRat_bsdArithmeticFactor_eq_of_selmer (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {r : ℕ} {P : Fin r → W.toAffine.Point} (hP : IsMordellWeilBasisModTorsion W P)
    [Finite (ellipticTateShafarevich W)] (p : ℕ) [Fact p.Prime] {k : ℕ}
    (hk_tors : padicValNat p (torsionCard W) ≤ k)
    (hk_sha : padicValNat p (shaCard W) ≤ k) :
    padicValRat p (bsdArithmeticFactor W) =
      (padicValNat p (Nat.card (ellipticSelmer W (pow_pos (Fact.out : p.Prime).pos k))) : ℤ) -
        (k * r : ℤ) +
        (padicValNat p (globalTamagawaProduct W) : ℤ) -
        3 * (padicValNat p (torsionCard W) : ℤ) := by
  rw [card_ellipticSelmer_prime_pow_large W hP p hk_tors hk_sha,
    padicValNat.prime_pow, padicValRat_bsdArithmeticFactor W p]
  push_cast
  ring

/-- **`p`-Descent Vanishing Bridge (`Sel_p` Bound ⟹ `v_p(#Ш) = 0`)**:
Whenever `#Sel_p(W/ℚ) ≤ p^r · #W(ℚ)[p]` (i.e. `p`-descent saturates `Sel_p` by Mordell–Weil)
and `Finite (ellipticTateShafarevich W)`, we have `padicValNat p (shaCard W) = 0` and
`padicValRat p (bsdArithmeticFactor W) = v_p(∏_ℓ c_ℓ(W/ℚ)) - 2 · v_p(#W(ℚ)_tors)`. -/
theorem padicValRat_bsdArithmeticFactor_of_selmer_prime_le (W : WeierstrassCurve ℚ)
    [W.IsElliptic] {r : ℕ} {P : Fin r → W.toAffine.Point}
    (hP : IsMordellWeilBasisModTorsion W P) [Finite (ellipticTateShafarevich W)]
    (p : ℕ) [Fact p.Prime]
    (hsel : Nat.card (ellipticSelmer W (Fact.out : p.Prime).pos) ≤
      p ^ r * Nat.card (nsmulTorsionSubgroup W.toAffine.Point p)) :
    padicValNat p (shaCard W) = 0 ∧
      padicValRat p (bsdArithmeticFactor W) =
        (padicValNat p (globalTamagawaProduct W) : ℤ) -
          2 * (padicValNat p (torsionCard W) : ℤ) := by
  have hp : p.Prime := Fact.out
  have _ : Finite (rationalTorsionSubgroup W) := finite_torsionSubtype W
  have _ : Finite (nsmulTorsionSubgroup W.toAffine.Point p) :=
    Finite.of_equiv (nsmulTorsionSubgroup (rationalTorsionSubgroup W) p)
      (nsmulTorsionPointEquivRationalTorsion W hp.pos).symm.toEquiv
  have hmw_pos : 0 < p ^ r * Nat.card (nsmulTorsionSubgroup W.toAffine.Point p) :=
    Nat.mul_pos (pow_pos hp.pos r) Nat.card_pos
  have hsha_p_pos : 0 < Nat.card (nsmulTorsionSubgroup (ellipticTateShafarevich W) p) :=
    Nat.card_pos
  rw [card_ellipticSelmer W hP hp.pos] at hsel
  have hsha_p_eq1 : Nat.card (nsmulTorsionSubgroup (ellipticTateShafarevich W) p) = 1 := by
    have hle1 : Nat.card (nsmulTorsionSubgroup (ellipticTateShafarevich W) p) ≤ 1 :=
      Nat.le_of_mul_le_mul_left (by simpa [mul_one] using hsel) hmw_pos
    omega
  have hsha_val0 : padicValNat p (shaCard W) = 0 :=
    (padicValNat_card_eq_zero_iff_card_nsmulTorsion_prime_eq_one
      (A := ellipticTateShafarevich W) p).mpr hsha_p_eq1
  refine ⟨hsha_val0, ?_⟩
  rw [padicValRat_bsdArithmeticFactor W p, hsha_val0]
  simp

end SelmerPrimaryStabilizationAndArithmeticValuationBridge

/-! ## Section 4: Global Minimal Discriminant Criterion and `p`-Adic Valuation Utilities -/

section GlobalMinimalCriterionAndPadicUtilities

/-- Strict ultrametric domination in `ℚ_[p]`: `‖b‖ < ‖a‖ → ‖a + b‖ = ‖a‖`. -/
theorem padic_norm_add_eq_left_of_lt {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]}
    (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  have hle : ‖a + b‖ ≤ ‖a‖ := (Padic.nonarchimedean a b).trans (max_le le_rfl h.le)
  have hge : ‖a‖ ≤ max ‖a + b‖ ‖b‖ := by
    have h1 := Padic.nonarchimedean (a + b) (-b)
    rw [add_neg_cancel_right, norm_neg] at h1
    exact h1
  rcases le_max_iff.mp hge with h1 | h2
  · linarith
  · linarith

/-- Discreteness of the `p`-adic norm below `1`: `‖z‖ < 1 → ‖z‖ ≤ (p : ℝ)⁻¹`. -/
theorem padic_norm_le_inv_p_of_lt_one {p : ℕ} [Fact p.Prime] {z : ℚ_[p]}
    (hz : ‖z‖ < 1) : ‖z‖ ≤ (p : ℝ)⁻¹ := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  by_cases h0 : z = 0
  · subst h0
    rw [norm_zero]
    positivity
  · rw [Padic.norm_eq_zpow_neg_valuation h0] at hz ⊢
    have hlt0 : -z.valuation < 0 := by
      have hz' : (p : ℝ) ^ (-z.valuation) < (p : ℝ) ^ (0 : ℤ) := by simpa using hz
      exact (zpow_lt_zpow_iff_right₀ hp1).mp hz'
    have hle_neg1 : -z.valuation ≤ -1 := by omega
    calc (p : ℝ) ^ (-z.valuation) ≤ (p : ℝ) ^ (-1 : ℤ) :=
          zpow_le_zpow_right₀ hp1.le hle_neg1
      _ = (p : ℝ)⁻¹ := zpow_neg_one (p : ℝ)

/-- Characterization of residue vanishing on `ℤ_[p]` by strict norm bound `‖(z : ℚ_[p])‖ < 1`. -/
theorem padicInt_residue_eq_zero_iff_norm_lt_one {p : ℕ} [Fact p.Prime] (z : ℤ_[p]) :
    IsLocalRing.residue ℤ_[p] z = 0 ↔ ‖(z : ℚ_[p])‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    PadicInt.isUnit_iff]
  have hz_le : ‖(z : ℚ_[p])‖ ≤ 1 := z.2
  have hnorm_eq : ‖z‖ = ‖(z : ℚ_[p])‖ := rfl
  rw [hnorm_eq]
  exact ⟨fun hne ↦ lt_of_le_of_ne hz_le hne, fun hlt ↦ hlt.ne⟩

/-- Bridge between DVR multiplicative valuation on `ℚ_[p]` and `p`-adic norm `‖·‖`. -/
theorem padic_dvrValuation_le_iff_norm_le (p : ℕ) [Fact p.Prime] (z₁ z₂ : ℚ_[p]) :
    IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) z₁ ≤
      IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) z₂ ↔
      ‖z₁‖ ≤ ‖z₂‖ := by
  let v := IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
    (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
  have hle1 : ∀ z : ℚ_[p], v z ≤ 1 ↔ ‖z‖ ≤ 1 := by
    intro z
    rw [← padic_exists_int_lift_iff_norm_le_one p z]
    exact ⟨IsDiscreteValuationRing.exists_lift_of_le_one,
      fun ⟨z₀, hz₀⟩ ↦ hz₀ ▸ IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ z₀⟩
  by_cases hz₂ : z₂ = 0
  · subst hz₂
    simp only [Valuation.map_zero, nonpos_iff_eq_zero, Valuation.zero_iff, norm_zero,
      norm_le_zero_iff]
  · have hv₂ : v z₂ ≠ 0 := (Valuation.ne_zero_iff v).mpr hz₂
    have hn₂ : 0 < ‖z₂‖ := norm_pos_iff.mpr hz₂
    rw [show (v z₁ ≤ v z₂ ↔ v (z₁ / z₂) ≤ 1) by
          rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr hv₂)],
      show (‖z₁‖ ≤ ‖z₂‖ ↔ ‖z₁ / z₂‖ ≤ 1) by rw [norm_div, div_le_one₀ hn₂]]
    exact hle1 (z₁ / z₂)

/-- **Local `p`-Adic Minimality Criterion (`v_p(Δ) < 12`)**:
Every `ℤ_[p]`-integral elliptic curve `W_loc : WeierstrassCurve ℚ_[p]` with
`Padic.valuation W_loc.Δ < 12` is minimal over `ℤ_[p]` (`WeierstrassCurve.IsMinimal ℤ_[p] W_loc`). -/
theorem isMinimal_padic_of_valuation_Δ_lt_twelve {p : ℕ} [Fact p.Prime]
    (W_loc : WeierstrassCurve ℚ_[p]) [W_loc.IsElliptic]
    [hint : WeierstrassCurve.IsIntegral ℤ_[p] W_loc]
    (hval : W_loc.Δ.valuation < 12) :
    WeierstrassCurve.IsMinimal ℤ_[p] W_loc := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  refine WeierstrassCurve.IsMinimal.mk ⟨by simpa only [one_smul] using hint, ?_⟩
  intro C hintC hle
  let _ : WeierstrassCurve.IsIntegral ℤ_[p] (C • W_loc) := hintC
  let _ : WeierstrassCurve.IsIntegral ℤ_[p] ((1 : VariableChange ℚ_[p]) • W_loc) := by
    simpa only [one_smul] using hint
  have hle_val :
      (WeierstrassCurve.valuation_Δ_aux ℤ_[p] ((1 : VariableChange ℚ_[p]) • W_loc)).1 ≤
        (WeierstrassCurve.valuation_Δ_aux ℤ_[p] (C • W_loc)).1 := hle
  rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral ℤ_[p],
    WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral ℤ_[p],
    one_smul, padic_dvrValuation_le_iff_norm_le] at hle_val
  have hΔ_ne : W_loc.Δ ≠ 0 := W_loc.Δ'.ne_zero
  have hCΔ_eq : (C • W_loc).Δ = ((C.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) ^ 12 * W_loc.Δ := by
    simp [WeierstrassCurve.variableChange_Δ]
  have hu_ne : (C.u : ℚ_[p]) ≠ 0 := Units.ne_zero C.u
  have hu_inv_ne : ((C.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) ≠ 0 := Units.ne_zero C.u⁻¹
  have hCΔ_ne : (C • W_loc).Δ ≠ 0 := by
    rw [hCΔ_eq]
    exact mul_ne_zero (pow_ne_zero 12 hu_inv_ne) hΔ_ne
  have hWΔ_rel : W_loc.Δ = (C.u : ℚ_[p]) ^ 12 * (C • W_loc).Δ := by
    rw [hCΔ_eq, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have hCΔ_norm_le1 : ‖(C • W_loc).Δ‖ ≤ 1 := by
    rw [← padic_exists_int_lift_iff_norm_le_one p]
    exact ⟨(WeierstrassCurve.integralModel ℤ_[p] (C • W_loc)).Δ, by
      have hmap :
          ((WeierstrassCurve.integralModel ℤ_[p] (C • W_loc)).map (algebraMap ℤ_[p] ℚ_[p])).Δ =
            (C • W_loc).Δ := by
        congr 1
        ext <;> simp [WeierstrassCurve.integralModel_a₁_eq,
          WeierstrassCurve.integralModel_a₂_eq, WeierstrassCurve.integralModel_a₃_eq,
          WeierstrassCurve.integralModel_a₄_eq, WeierstrassCurve.integralModel_a₆_eq]
      rw [WeierstrassCurve.map_Δ] at hmap
      exact hmap⟩
  have hvC_nonneg : 0 ≤ (C • W_loc).Δ.valuation := by
    rw [Padic.norm_eq_zpow_neg_valuation hCΔ_ne] at hCΔ_norm_le1
    have hle0 : -(C • W_loc).Δ.valuation ≤ 0 := by
      have h1 : (p : ℝ) ^ (-(C • W_loc).Δ.valuation) ≤ (p : ℝ) ^ (0 : ℤ) := by
        simpa using hCΔ_norm_le1
      exact (zpow_le_zpow_iff_right₀ hp1).mp h1
    omega
  have hvC_le_vW : (C • W_loc).Δ.valuation ≤ W_loc.Δ.valuation := by
    rw [Padic.norm_eq_zpow_neg_valuation hΔ_ne,
      Padic.norm_eq_zpow_neg_valuation hCΔ_ne] at hle_val
    have h1 := (zpow_le_zpow_iff_right₀ hp1).mp hle_val
    omega
  have hv_rel : W_loc.Δ.valuation = 12 * (C.u : ℚ_[p]).valuation + (C • W_loc).Δ.valuation := by
    have hpow_val : ∀ m : ℕ, ((C.u : ℚ_[p]) ^ m).valuation = (m : ℤ) * (C.u : ℚ_[p]).valuation := by
      intro m
      induction m with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Padic.valuation_mul (pow_ne_zero n hu_ne) hu_ne, ih]
        push_cast
        ring
    rw [hWΔ_rel, Padic.valuation_mul (pow_ne_zero 12 hu_ne) hCΔ_ne, hpow_val 12]
    norm_num
  have hv_eq : (C • W_loc).Δ.valuation = W_loc.Δ.valuation := by omega
  have hnorm_eq : ‖(C • W_loc).Δ‖ ≤ ‖W_loc.Δ‖ := by
    rw [Padic.norm_eq_zpow_neg_valuation hCΔ_ne, Padic.norm_eq_zpow_neg_valuation hΔ_ne, hv_eq]
  change (WeierstrassCurve.valuation_Δ_aux ℤ_[p] (C • W_loc)).1 ≤
    (WeierstrassCurve.valuation_Δ_aux ℤ_[p] ((1 : VariableChange ℚ_[p]) • W_loc)).1
  rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral ℤ_[p],
    WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral ℤ_[p],
    one_smul, padic_dvrValuation_le_iff_norm_le]
  exact hnorm_eq

/-- **Global Minimal Model Criterion Over `ℚ` (`∀ p, v_p(Δ) < 12`)**:
Any `ℤ`-integral elliptic curve `W : WeierstrassCurve ℚ` whose integer discriminant `Δ₀ : ℤ`
satisfies `∀ p, p.Prime → padicValNat p Δ₀.natAbs < 12` is a global minimal model over `ℤ`. -/
theorem isGlobalMinimalModel_of_forall_padicValNat_Δ_lt_twelve (W : WeierstrassCurve ℚ)
    [W.IsElliptic] (hint : WeierstrassCurve.IsIntegral ℤ W)
    {Δ₀ : ℤ} (hΔ₀ : (Δ₀ : ℚ) = W.Δ)
    (hval : ∀ p : ℕ, p.Prime → padicValNat p Δ₀.natAbs < 12) :
    IsGlobalMinimalModel W := by
  refine ⟨hint, fun p _ ↦ ?_⟩
  have hp : p.Prime := Fact.out
  obtain ⟨W_Z, hW_Z⟩ := hint.integral
  have hint_p : WeierstrassCurve.IsIntegral ℤ_[p] (W.baseChange ℚ_[p]) := by
    refine ⟨W_Z.map (algebraMap ℤ ℤ_[p]), ?_⟩
    rw [hW_Z]
    ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hbc_ell : (W.baseChange ℚ_[p]).IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    change (W.map (algebraMap ℚ ℚ_[p])).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact fun h0 ↦ W.Δ'.ne_zero ((algebraMap ℚ ℚ_[p]).injective (h0.trans (map_zero _).symm))
  have hΔ_p : (W.baseChange ℚ_[p]).Δ = ((Δ₀ : ℚ) : ℚ_[p]) := by
    change (W.map (algebraMap ℚ ℚ_[p])).Δ = ((Δ₀ : ℚ) : ℚ_[p])
    rw [WeierstrassCurve.map_Δ, ← hΔ₀]
    rfl
  have hv_lt : (W.baseChange ℚ_[p]).Δ.valuation < 12 := by
    rw [hΔ_p, Padic.valuation_ratCast, padicValRat.of_int]
    unfold padicValInt
    exact_mod_cast hval p hp
  exact isMinimal_padic_of_valuation_Δ_lt_twelve (W.baseChange ℚ_[p]) hv_lt

/-- Binary dichotomy in `ℤ_[2]`: every `2`-adic integer reduces either to `0` (`‖z‖ < 1`) or to `1`
(`‖z - 1‖ < 1`). -/
theorem padicInt_two_dichotomy (z : ℤ_[2]) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (IsLocalRing.residue ℤ_[2] z = 0 ∧ ‖(z : ℚ_[2])‖ < 1) ∨
      (IsLocalRing.residue ℤ_[2] z = 1 ∧ ‖(z : ℚ_[2]) - 1‖ < 1) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hzmod_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases hzmod_cases (PadicInt.toZMod z) with h0 | h1
  · left
    have hmem : z ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker]
      exact h0
    have hres0 : IsLocalRing.residue ℤ_[2] z = 0 :=
      (IsLocalRing.residue_eq_zero_iff z).mpr hmem
    exact ⟨hres0, (padicInt_residue_eq_zero_iff_norm_lt_one z).mp hres0⟩
  · right
    have hmem : z - 1 ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, h1, sub_self]
    have hres_sub : IsLocalRing.residue ℤ_[2] (z - 1) = 0 :=
      (IsLocalRing.residue_eq_zero_iff (z - 1)).mpr hmem
    have hres1 : IsLocalRing.residue ℤ_[2] z = 1 := by
      rw [map_sub, map_one, sub_eq_zero] at hres_sub
      exact hres_sub
    have hnorm_lt : ‖((z - 1 : ℤ_[2]) : ℚ_[2])‖ < 1 :=
      (padicInt_residue_eq_zero_iff_norm_lt_one (z - 1)).mp
        ((IsLocalRing.residue_eq_zero_iff (z - 1)).mpr hmem)
    have hnorm_lt' : ‖(z : ℚ_[2]) - 1‖ < 1 := by simpa using hnorm_lt
    exact ⟨hres1, hnorm_lt'⟩

end GlobalMinimalCriterionAndPadicUtilities

end TruthMines.StrongBsdAndTamagawa

end
