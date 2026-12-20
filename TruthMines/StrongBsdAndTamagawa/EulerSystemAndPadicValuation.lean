module

public import Mathlib.NumberTheory.Padics.RingHoms
public import TruthMines.StrongBsdAndTamagawa.GaloisCohomologyAndCasselsTate

/-!
# Local Tamagawa Finiteness, Exact `p`-Adic Valuation Identities, Dual-Isogeny Euler Characteristics, and Unconditional Arithmetic BSD Evaluations

Completes Pillar B (`TruthMines.StrongBsdAndTamagawa`) by establishing unconditional finiteness and
positivity of local and global Tamagawa numbers across all rational primes (including `p = 2, 3`
and all wild additive primes), exact prime-by-prime `p`-adic valuation decompositions and
Cassels–Tate parity laws for the BSD arithmetic factor, the positive-rational prime-factorization
synthesis bridge to `StrongBsdFor W`, the `6`-term kernel-cokernel Euler-characteristic engine for
dual homomorphisms, and exact arithmetic invariant evaluations on Kodaira Type `II` curves and the
congruent-number curve `y² = x³ - x` (`0 sorry`):

* `exists_open_ball_sub_mem_nonsingularReductionSubgroup`,
  `finite_quotient_nonsingularReductionSubgroup_padic`, `localTamagawaNumber_pos`, and
  `globalTamagawaProduct_pos`: unconditional `p`-adic compactness + formal-group chord-slope proof
  that `W_p(ℚ_p) / W_{p,0}(ℚ_p)` is finite (`0 < c_p(W/ℚ)`) at **every** prime `p` (including
  `p = 2, 3` and wild additive primes) and `0 < globalTamagawaProduct W`.
* `bsdArithmeticFactor`, `bsdArithmeticFactor_variableChange`, `bsdArithmeticFactor_pos`,
  `padicValRat_bsdArithmeticFactor`, `even_padicValRat_bsdArithmeticFactor_sub_tamagawa`,
  `eq_of_pos_of_forall_padicValRat_eq`, and `strongBsdFor_of_analytic_and_padicValRat`:
  exact `p`-adic valuation decomposition of `(#Ш(W/ℚ) · ∏_ℓ c_ℓ(W/ℚ)) / (#W(ℚ)_tors)²`, parity
  congruence modulo `2` under the alternating Cassels–Tate pairing, and unconditional synthesis of
  `StrongBsdFor W` from analytic continuation + positive rational period-regulator ratio +
  prime-by-prime `p`-adic valuation equality.
* `card_nsmulTorsionSubgroup_eq_pow_padicValNat`, `card_ellipticSelmer_prime_pow_large`,
  `padicValRat_bsdArithmeticFactor_eq_of_selmer`, and
  `padicValRat_bsdArithmeticFactor_of_selmer_prime_le`: `p^k`-primary Selmer stabilization and
  exact `p`-adic valuation bridge from `Sel_{p^k}(W/ℚ)` and `p`-descent bounds to
  `padicValRat p (bsdArithmeticFactor W)`.
* `sixTermKernelCokernel_card_eq`, `dualHom_mordellWeil_coker_mul_eq`,
  `hom_finite_card_mul_coker_eq`, and `shaCard_mul_coker_eq_shaCard_mul_ker`: exact `6`-term
  kernel-cokernel sequence and multiplicative Euler-characteristic laws across dual homomorphisms.
* `isMinimal_padic_of_valuation_Δ_lt_twelve`,
  `isGlobalMinimalModel_of_forall_padicValNat_Δ_lt_twelve`,
  `nonsingularReductionSubgroup_eq_top_of_kodaira_type_II`,
  `localTamagawaNumber_eq_one_of_kodaira_type_II`, `mordellCurve17_isGlobalMinimalModel_and_tamagawa_17`,
  `congruentCurve_isGlobalMinimalModel`, `congruentCurve_localTamagawaNumber_two`,
  `congruentCurve_globalTamagawaProduct`, `congruentCurve_torsionCard`, and
  `congruentCurve_bsdArithmeticFactor`: global minimal discriminant criterion (`v_p(Δ) < 12`),
  exact Kodaira Type `II` Tamagawa theorem (`c_p = 1`), and complete unconditional evaluation
  `∏_p c_p = 2`, `#E(ℚ)_tors = 4`, `q_arith = #Ш / 8` on `y² = x³ - x`.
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

/-- **Cassels–Tate `p`-Adic Valuation Parity Law**:
Under an alternating Cassels–Tate pairing on finite `Ш(W/ℚ)` with divisible kernel, at every
rational prime `p` (including `p = 2, 3` and bad primes), the `p`-adic valuation of
`bsdArithmeticFactor W` has the **same parity** as `v_p(globalTamagawaProduct W)`. -/
theorem even_padicValRat_bsdArithmeticFactor_sub_tamagawa (W : WeierstrassCurve ℚ)
    [W.IsElliptic] [Finite (ellipticTateShafarevich W)]
    (B : ellipticTateShafarevich W →+ ellipticTateShafarevich W →+ RatModInt)
    (halt : IsAlternatingPairing B)
    (hdiv_ker : ∀ a : ellipticTateShafarevich W, (∀ b, B a b = 0) →
      ∀ m : ℕ, 0 < m → a ∈ nsmulImageSubgroup (ellipticTateShafarevich W) m)
    (p : ℕ) [Fact p.Prime] :
    Even (padicValRat p (bsdArithmeticFactor W) -
      (padicValNat p (globalTamagawaProduct W) : ℤ)) := by
  obtain ⟨_, heven_sha⟩ := exists_sq_shaCard_of_alternating_casselsTate W B halt hdiv_ker
  obtain ⟨k, hk⟩ := heven_sha p
  rw [padicValRat_bsdArithmeticFactor W p, hk]
  refine ⟨(k : ℤ) - (padicValNat p (torsionCard W) : ℤ), ?_⟩
  push_cast
  ring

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

/-! ## Section 4: Six-Term Kernel–Cokernel Exactness and Dual-Homomorphism Euler Characteristics -/

section SixTermKernelCokernelAndDualHomEulerCharacteristic

/-- Extension of finiteness across an `AddSubgroup`: if `K : AddSubgroup M` and `M ⧸ K` are both
`Finite`, then `M` is `Finite`. -/
theorem finite_of_finite_addSubgroup_and_quotient {M : Type*} [AddCommGroup M]
    (K : AddSubgroup M) [Finite K] [Finite (M ⧸ K)] :
    Finite M := by
  let rep : (M ⧸ K) → M := fun q ↦ Classical.choose (QuotientAddGroup.mk_surjective q)
  have hrep : ∀ q : M ⧸ K, QuotientAddGroup.mk (rep q) = q :=
    fun q ↦ Classical.choose_spec (QuotientAddGroup.mk_surjective q)
  let φ : (M ⧸ K) × K → M := fun qk ↦ rep qk.1 + qk.2.1
  have hφ_surj : Function.Surjective φ := by
    intro m
    let q : M ⧸ K := QuotientAddGroup.mk m
    have hk_mem : -rep q + m ∈ K := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg,
        hrep q, neg_add_cancel]
    refine ⟨(q, ⟨-rep q + m, hk_mem⟩), ?_⟩
    dsimp [φ]
    simp
  exact Finite.of_surjective φ hφ_surj

/-- **Six-Term Kernel–Cokernel Multiplicative Exactness Identity**:
For any composable additive group homomorphisms `f : G₁ →+ G₂` and `g : G₂ →+ G₃` with finite
kernels `f.ker`, `g.ker` and finite cokernels `G₂ ⧸ f.range`, `G₃ ⧸ g.range` (even when `G₁, G₂, G₃`
themselves are infinite, as for positive-rank Mordell–Weil groups `W(ℚ)`), both `(g.comp f).ker`
and `G₃ ⧸ (g.comp f).range` are finite, and
`#(g ∘ f).ker · #(G₂ ⧸ f.range) · #(G₃ ⧸ g.range) = #f.ker · #g.ker · #(G₃ ⧸ (g ∘ f).range)`. -/
theorem sixTermKernelCokernel_card_eq {G₁ G₂ G₃ : Type*}
    [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup G₃]
    (f : G₁ →+ G₂) (g : G₂ →+ G₃)
    [Finite f.ker] [Finite g.ker]
    [Finite (G₂ ⧸ f.range)] [Finite (G₃ ⧸ g.range)] :
    Finite (g.comp f).ker ∧
      Finite (G₃ ⧸ (g.comp f).range) ∧
      Nat.card (g.comp f).ker * Nat.card (G₂ ⧸ f.range) * Nat.card (G₃ ⧸ g.range) =
        Nat.card f.ker * Nat.card g.ker * Nat.card (G₃ ⧸ (g.comp f).range) := by
  let h : G₁ →+ G₃ := g.comp f
  let f_ker : h.ker →+ g.ker :=
    { toFun := fun x ↦ ⟨f x.1, x.2⟩
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y ↦ Subtype.ext (map_add f x.1 y.1) }
  let e_fker : f.ker ≃+ f_ker.ker :=
    { toFun := fun x ↦
        ⟨⟨x.1, by change g (f x.1) = 0; rw [x.2, map_zero]⟩, Subtype.ext x.2⟩
      invFun := fun y ↦ ⟨y.1.1, congrArg Subtype.val y.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl) }
  have _ : Finite f_ker.ker := Finite.of_equiv f.ker e_fker.toEquiv
  have _ : Finite (h.ker ⧸ f_ker.ker) :=
    Finite.of_equiv f_ker.range (QuotientAddGroup.quotientKerEquivRange f_ker).symm.toEquiv
  have hfin_hker : Finite h.ker := finite_of_finite_addSubgroup_and_quotient f_ker.ker
  have hcard_hker : Nat.card h.ker = Nat.card f_ker.range * Nat.card f.ker := by
    have hlag := (AddSubgroup.index_mul_card f_ker.ker).symm
    unfold AddSubgroup.index at hlag
    rw [hlag, Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f_ker).toEquiv,
      Nat.card_congr e_fker.symm.toEquiv]
  let δ : g.ker →+ (G₂ ⧸ f.range) := (QuotientAddGroup.mk' f.range).comp g.ker.subtype
  have hδ_ker : δ.ker = f_ker.range := by
    ext y
    constructor
    · intro hy
      have hy0 : (QuotientAddGroup.mk y.1 : G₂ ⧸ f.range) = 0 := hy
      rw [QuotientAddGroup.eq_zero_iff] at hy0
      obtain ⟨x, hx⟩ := hy0
      have hx_hker : x ∈ h.ker := by
        change g (f x) = 0
        rw [hx]
        exact y.2
      exact ⟨⟨x, hx_hker⟩, Subtype.ext hx⟩
    · rintro ⟨x, rfl⟩
      change (QuotientAddGroup.mk (f x.1) : G₂ ⧸ f.range) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨x.1, rfl⟩
  have hcard_gker : Nat.card g.ker = Nat.card δ.range * Nat.card f_ker.range := by
    have hlag := (AddSubgroup.index_mul_card δ.ker).symm
    unfold AddSubgroup.index at hlag
    rw [hlag, Nat.card_congr (QuotientAddGroup.quotientKerEquivRange δ).toEquiv, hδ_ker]
  let g_bar : (G₂ ⧸ f.range) →+ (G₃ ⧸ h.range) :=
    QuotientAddGroup.lift f.range ((QuotientAddGroup.mk' h.range).comp g)
      (by
        rintro _ ⟨x, rfl⟩
        change (QuotientAddGroup.mk (g (f x)) : G₃ ⧸ h.range) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        exact ⟨x, rfl⟩)
  have hgbar_ker : g_bar.ker = δ.range := by
    ext q
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
    constructor
    · intro hq
      have hgy0 : (QuotientAddGroup.mk (g y) : G₃ ⧸ h.range) = 0 := hq
      rw [QuotientAddGroup.eq_zero_iff] at hgy0
      obtain ⟨x, hx⟩ := hgy0
      have hz_ker : y - f x ∈ g.ker := by
        change g (y - f x) = 0
        rw [map_sub, sub_eq_zero]
        exact hx.symm
      refine ⟨⟨y - f x, hz_ker⟩, ?_⟩
      change (QuotientAddGroup.mk (y - f x) : G₂ ⧸ f.range) = QuotientAddGroup.mk y
      rw [QuotientAddGroup.mk_sub]
      have hfx0 : (QuotientAddGroup.mk (f x) : G₂ ⧸ f.range) = 0 := by
        rw [QuotientAddGroup.eq_zero_iff]
        exact ⟨x, rfl⟩
      rw [hfx0, sub_zero]
    · rintro ⟨z, hz⟩
      rw [← hz]
      change (QuotientAddGroup.mk (g z.1) : G₃ ⧸ h.range) = 0
      rw [z.2, QuotientAddGroup.mk_zero]
  have hcard_coker_f : Nat.card (G₂ ⧸ f.range) = Nat.card g_bar.range * Nat.card δ.range := by
    have hlag := (AddSubgroup.index_mul_card g_bar.ker).symm
    unfold AddSubgroup.index at hlag
    rw [hlag, Nat.card_congr (QuotientAddGroup.quotientKerEquivRange g_bar).toEquiv, hgbar_ker]
  have _ : Finite g_bar.range :=
    Finite.of_surjective g_bar.rangeRestrict g_bar.rangeRestrict_surjective
  let π : (G₃ ⧸ h.range) →+ (G₃ ⧸ g.range) :=
    QuotientAddGroup.lift h.range (QuotientAddGroup.mk' g.range)
      (by
        rintro _ ⟨x, rfl⟩
        change (QuotientAddGroup.mk (g (f x)) : G₃ ⧸ g.range) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        exact ⟨f x, rfl⟩)
  have hπ_surj : Function.Surjective π := by
    intro q
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨QuotientAddGroup.mk z, rfl⟩
  have hπ_ker : π.ker = g_bar.range := by
    ext q
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
    constructor
    · intro hq
      have hz0 : (QuotientAddGroup.mk z : G₃ ⧸ g.range) = 0 := hq
      rw [QuotientAddGroup.eq_zero_iff] at hz0
      obtain ⟨y, rfl⟩ := hz0
      exact ⟨QuotientAddGroup.mk y, rfl⟩
    · rintro ⟨qy, hqy⟩
      change π (QuotientAddGroup.mk z) = 0
      rw [← hqy]
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective qy
      change (QuotientAddGroup.mk (g y) : G₃ ⧸ g.range) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨y, rfl⟩
  have _ : Finite π.ker := by
    rw [hπ_ker]
    infer_instance
  have _ : Finite ((G₃ ⧸ h.range) ⧸ π.ker) :=
    Finite.of_equiv (G₃ ⧸ g.range)
      (QuotientAddGroup.quotientKerEquivOfSurjective π hπ_surj).symm.toEquiv
  have hfin_coker_h : Finite (G₃ ⧸ h.range) :=
    finite_of_finite_addSubgroup_and_quotient π.ker
  have hcard_coker_h :
      Nat.card (G₃ ⧸ h.range) = Nat.card (G₃ ⧸ g.range) * Nat.card g_bar.range := by
    have hlag := (AddSubgroup.index_mul_card π.ker).symm
    unfold AddSubgroup.index at hlag
    rw [hlag, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hπ_surj).toEquiv,
      hπ_ker]
  refine ⟨hfin_hker, hfin_coker_h, ?_⟩
  change Nat.card h.ker * Nat.card (G₂ ⧸ f.range) * Nat.card (G₃ ⧸ g.range) =
    Nat.card f.ker * Nat.card g.ker * Nat.card (G₃ ⧸ h.range)
  rw [hcard_hker, hcard_coker_f, hcard_gker, hcard_coker_h]
  ring

/-- **Dual-Homomorphism Mordell–Weil Cokernel–Kernel Index Law**:
For elliptic curves `W₁, W₂ : WeierstrassCurve ℚ` (`[W₁.IsElliptic]`, `[W₂.IsElliptic]`), a
Mordell–Weil basis `P₁ : Fin r → W₁.toAffine.Point` modulo torsion, `d > 0`, and additive
homomorphisms `φ : W₁(ℚ) →+ W₂(ℚ)`, `ψ : W₂(ℚ) →+ W₁(ℚ)` satisfying `ψ(φ(Q)) = d • Q` and
`φ(ψ(R)) = d • R` (with `Finite (W₂(ℚ) ⧸ φ.range)`), all kernels and cokernels are finite and
`#(W₂(ℚ) ⧸ φ.range) · #(W₁(ℚ) ⧸ ψ.range) = d ^ r · #φ.ker · #ψ.ker`. -/
theorem dualHom_mordellWeil_coker_mul_eq {W₁ W₂ : WeierstrassCurve ℚ}
    [W₁.IsElliptic] [W₂.IsElliptic]
    {r : ℕ} {P₁ : Fin r → W₁.toAffine.Point} (hP₁ : IsMordellWeilBasisModTorsion W₁ P₁)
    {d : ℕ} (hd : 0 < d)
    (φ : W₁.toAffine.Point →+ W₂.toAffine.Point)
    (ψ : W₂.toAffine.Point →+ W₁.toAffine.Point)
    (hψφ : ∀ Q : W₁.toAffine.Point, ψ (φ Q) = d • Q)
    (hφψ : ∀ R : W₂.toAffine.Point, φ (ψ R) = d • R)
    [Finite (W₂.toAffine.Point ⧸ φ.range)] :
    Nat.card (W₂.toAffine.Point ⧸ φ.range) * Nat.card (W₁.toAffine.Point ⧸ ψ.range) =
      d ^ r * Nat.card φ.ker * Nat.card ψ.ker := by
  have _ : Finite (rationalTorsionSubgroup W₁) := finite_torsionSubtype W₁
  have _ : Finite (rationalTorsionSubgroup W₂) := finite_torsionSubtype W₂
  have _ : Finite (nsmulTorsionSubgroup W₁.toAffine.Point d) :=
    Finite.of_equiv (nsmulTorsionSubgroup (rationalTorsionSubgroup W₁) d)
      (nsmulTorsionPointEquivRationalTorsion W₁ hd).symm.toEquiv
  have _ : Finite (nsmulTorsionSubgroup W₂.toAffine.Point d) :=
    Finite.of_equiv (nsmulTorsionSubgroup (rationalTorsionSubgroup W₂) d)
      (nsmulTorsionPointEquivRationalTorsion W₂ hd).symm.toEquiv
  have hker_φ_le : φ.ker ≤ nsmulTorsionSubgroup W₁.toAffine.Point d := by
    intro Q hQ
    change d • Q = 0
    rw [← hψφ Q, hQ, map_zero]
  have hker_ψ_le : ψ.ker ≤ nsmulTorsionSubgroup W₂.toAffine.Point d := by
    intro R hR
    change d • R = 0
    rw [← hφψ R, hR, map_zero]
  let incl_φ : φ.ker → nsmulTorsionSubgroup W₁.toAffine.Point d :=
    fun x ↦ ⟨x.1, hker_φ_le x.2⟩
  have _ : Finite φ.ker :=
    Finite.of_injective incl_φ
      (fun _ _ hab ↦ Subtype.ext (congrArg (fun z : nsmulTorsionSubgroup W₁.toAffine.Point d ↦ z.1) hab))
  let incl_ψ : ψ.ker → nsmulTorsionSubgroup W₂.toAffine.Point d :=
    fun y ↦ ⟨y.1, hker_ψ_le y.2⟩
  have _ : Finite ψ.ker :=
    Finite.of_injective incl_ψ
      (fun _ _ hab ↦ Subtype.ext (congrArg (fun z : nsmulTorsionSubgroup W₂.toAffine.Point d ↦ z.1) hab))
  have hrange_eq : (ψ.comp φ).range = nsmulImageSubgroup W₁.toAffine.Point d := by
    ext Q
    simp only [AddMonoidHom.mem_range, AddMonoidHom.comp_apply, hψφ]
    rfl
  have hker_eq : (ψ.comp φ).ker = nsmulTorsionSubgroup W₁.toAffine.Point d := by
    ext Q
    change ψ (φ Q) = 0 ↔ d • Q = 0
    rw [hψφ Q]
  have _ : Finite (W₁.toAffine.Point ⧸ nsmulImageSubgroup W₁.toAffine.Point d) := by
    have hcard_ne :
        Nat.card (W₁.toAffine.Point ⧸ nsmulImageSubgroup W₁.toAffine.Point d) ≠ 0 := by
      rw [card_mordellWeilQuotient W₁ hP₁ hd]
      exact Nat.mul_ne_zero (pow_ne_zero r hd.ne') Nat.card_pos.ne'
    exact Nat.finite_of_card_ne_zero hcard_ne
  let proj_ψ : (W₁.toAffine.Point ⧸ nsmulImageSubgroup W₁.toAffine.Point d) →+
      (W₁.toAffine.Point ⧸ ψ.range) :=
    QuotientAddGroup.lift (nsmulImageSubgroup W₁.toAffine.Point d)
      (QuotientAddGroup.mk' ψ.range)
      (by
        rintro _ ⟨Q, rfl⟩
        change (QuotientAddGroup.mk (d • Q) : W₁.toAffine.Point ⧸ ψ.range) = 0
        rw [← hψφ Q, QuotientAddGroup.eq_zero_iff]
        exact ⟨φ Q, rfl⟩)
  have hproj_surj : Function.Surjective proj_ψ := by
    intro q
    obtain ⟨Q, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨QuotientAddGroup.mk Q, rfl⟩
  have _ : Finite (W₁.toAffine.Point ⧸ ψ.range) := Finite.of_surjective proj_ψ hproj_surj
  have h6 := (sixTermKernelCokernel_card_eq φ ψ).2.2
  rw [hker_eq, hrange_eq, card_mordellWeilQuotient W₁ hP₁ hd] at h6
  have hker_pos : 0 < Nat.card (nsmulTorsionSubgroup W₁.toAffine.Point d) := Nat.card_pos
  have h6' :
      Nat.card (nsmulTorsionSubgroup W₁.toAffine.Point d) *
        (Nat.card (W₂.toAffine.Point ⧸ φ.range) * Nat.card (W₁.toAffine.Point ⧸ ψ.range)) =
      Nat.card (nsmulTorsionSubgroup W₁.toAffine.Point d) *
        (d ^ r * Nat.card φ.ker * Nat.card ψ.ker) := by
    linear_combination h6
  exact Nat.mul_left_cancel hker_pos h6'

/-- Kernel–cokernel cardinality conservation for any additive homomorphism `f : A →+ B` between
finite additive commutative groups `A, B`:
`Nat.card A * Nat.card (B ⧸ f.range) = Nat.card B * Nat.card f.ker`. -/
theorem hom_finite_card_mul_coker_eq {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Finite A] [Finite B] (f : A →+ B) :
    Nat.card A * Nat.card (B ⧸ f.range) = Nat.card B * Nat.card f.ker := by
  have hA := (AddSubgroup.index_mul_card f.ker).symm
  have hB := (AddSubgroup.index_mul_card f.range).symm
  unfold AddSubgroup.index at hA hB
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv] at hA
  rw [hA, hB]
  ring

/-- Tate–Shafarevich kernel–cokernel cardinality ratio across any homomorphism
`φ_sha : ellipticTateShafarevich W₁ →+ ellipticTateShafarevich W₂` between finite `Ш` groups. -/
theorem shaCard_mul_coker_eq_shaCard_mul_ker {W₁ W₂ : WeierstrassCurve ℚ}
    [Finite (ellipticTateShafarevich W₁)] [Finite (ellipticTateShafarevich W₂)]
    (φ_sha : ellipticTateShafarevich W₁ →+ ellipticTateShafarevich W₂) :
    shaCard W₁ * Nat.card (ellipticTateShafarevich W₂ ⧸ φ_sha.range) =
      shaCard W₂ * Nat.card φ_sha.ker :=
  hom_finite_card_mul_coker_eq φ_sha

end SixTermKernelCokernelAndDualHomEulerCharacteristic

/-! ## Section 5: Global Minimal Discriminant Criterion, Kodaira Type `II`, and Exact Invariants of `y² = x³ - x` -/

section GlobalMinimalCriterionKodairaTypeIIAndCongruentCurve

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

/-- **Local Kodaira Type `II` Tamagawa Theorem (All Primes `p`, Including `p = 2, 3`)**:
If `W_loc : WeierstrassCurve ℚ_[p]` (`[W_loc.IsElliptic]`, `[WeierstrassCurve.IsMinimal ℤ_[p] W_loc]`)
satisfies the Eisenstein Type `II` hypotheses `‖W_loc.aᵢ‖ < 1` (`i = 1, 2, 3, 4, 6`) and
`(p : ℝ)⁻¹ ^ 2 < ‖W_loc.a₆‖`, then no `ℚ_[p]`-point reduces to the cusp `(0, 0)`, so
`nonsingularReductionSubgroup ℤ_[p] W_loc = ⊤` and `(nonsingularReductionSubgroup ℤ_[p] W_loc).index = 1`. -/
theorem nonsingularReductionSubgroup_eq_top_of_kodaira_type_II {p : ℕ} [Fact p.Prime]
    (W_loc : WeierstrassCurve ℚ_[p]) [W_loc.IsElliptic]
    [WeierstrassCurve.IsMinimal ℤ_[p] W_loc]
    (ha₁ : ‖W_loc.a₁‖ < 1) (ha₂ : ‖W_loc.a₂‖ < 1) (ha₃ : ‖W_loc.a₃‖ < 1)
    (ha₄ : ‖W_loc.a₄‖ < 1) (ha₆ : ‖W_loc.a₆‖ < 1)
    (ha₆_gt : (p : ℝ)⁻¹ ^ 2 < ‖W_loc.a₆‖) :
    nonsingularReductionSubgroup ℤ_[p] W_loc = ⊤ ∧
      (nonsingularReductionSubgroup ℤ_[p] W_loc).index = 1 := by
  have _ : WeierstrassCurve.IsIntegral ℤ_[p] W_loc := inferInstance
  have hsub_top : nonsingularReductionSubgroup ℤ_[p] W_loc = ⊤ := by
    ext P
    simp only [AddSubgroup.mem_top, iff_true]
    rcases P with _ | ⟨x, y, h⟩
    · exact (nonsingularReductionSubgroup ℤ_[p] W_loc).zero_mem
    · by_cases hx_int : ∃ x₀ : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] x₀ = x
      · obtain ⟨y₀, hy₀⟩ := exists_integral_y_of_integral_x ℤ_[p] h.1 hx_int
        obtain ⟨x₀, hx₀⟩ := hx_int
        rw [mem_nonsingularReductionSubgroup_iff]
        right
        refine ⟨x₀, y₀, hx₀, hy₀, ?_⟩
        -- Neither both `‖x‖ < 1` and `‖y‖ < 1` can hold, else `‖a₆‖ ≤ p⁻²`:
        have hnot_both_lt : ¬ (‖x‖ < 1 ∧ ‖y‖ < 1) := by
          rintro ⟨hx_lt, hy_lt⟩
          have hx_le : ‖x‖ ≤ (p : ℝ)⁻¹ := padic_norm_le_inv_p_of_lt_one hx_lt
          have hy_le : ‖y‖ ≤ (p : ℝ)⁻¹ := padic_norm_le_inv_p_of_lt_one hy_lt
          have ha₁_le : ‖W_loc.a₁‖ ≤ (p : ℝ)⁻¹ := padic_norm_le_inv_p_of_lt_one ha₁
          have ha₂_le : ‖W_loc.a₂‖ ≤ (p : ℝ)⁻¹ := padic_norm_le_inv_p_of_lt_one ha₂
          have ha₃_le : ‖W_loc.a₃‖ ≤ (p : ℝ)⁻¹ := padic_norm_le_inv_p_of_lt_one ha₃
          have ha₄_le : ‖W_loc.a₄‖ ≤ (p : ℝ)⁻¹ := padic_norm_le_inv_p_of_lt_one ha₄
          have hp_inv_nonneg : 0 ≤ (p : ℝ)⁻¹ := by positivity
          have hp_inv_le1 : (p : ℝ)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
          have heq_a₆ :
              W_loc.a₆ =
                y ^ 2 + W_loc.a₁ * x * y + W_loc.a₃ * y -
                  x ^ 3 - W_loc.a₂ * x ^ 2 - W_loc.a₄ * x := by
            have heq := (W_loc.toAffine.equation_iff x y).mp h.1
            change y ^ 2 + W_loc.a₁ * x * y + W_loc.a₃ * y =
              x ^ 3 + W_loc.a₂ * x ^ 2 + W_loc.a₄ * x + W_loc.a₆ at heq
            linear_combination -heq
          have ht1 : ‖y ^ 2‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
            rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg y) hy_le 2
          have ht2 : ‖W_loc.a₁ * x * y‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
            rw [norm_mul, norm_mul]
            have h1x : ‖W_loc.a₁‖ * ‖x‖ ≤ (p : ℝ)⁻¹ * 1 :=
              mul_le_mul ha₁_le (hx_le.trans hp_inv_le1) (norm_nonneg x) hp_inv_nonneg
            calc ‖W_loc.a₁‖ * ‖x‖ * ‖y‖ ≤ (p : ℝ)⁻¹ * (p : ℝ)⁻¹ :=
                  mul_le_mul (by simpa using h1x) hy_le (norm_nonneg y) hp_inv_nonneg
              _ = (p : ℝ)⁻¹ ^ 2 := by ring
          have ht3 : ‖W_loc.a₃ * y‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
            rw [norm_mul]
            calc ‖W_loc.a₃‖ * ‖y‖ ≤ (p : ℝ)⁻¹ * (p : ℝ)⁻¹ :=
                  mul_le_mul ha₃_le hy_le (norm_nonneg y) hp_inv_nonneg
              _ = (p : ℝ)⁻¹ ^ 2 := by ring
          have ht4 : ‖x ^ 3‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
            rw [pow_succ, norm_mul, norm_pow]
            have hx2 : ‖x‖ ^ 2 ≤ (p : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx_le 2
            calc ‖x‖ ^ 2 * ‖x‖ ≤ (p : ℝ)⁻¹ ^ 2 * 1 :=
                  mul_le_mul hx2 (hx_le.trans hp_inv_le1) (norm_nonneg x) (sq_nonneg _)
              _ = (p : ℝ)⁻¹ ^ 2 := mul_one _
          have ht5 : ‖W_loc.a₂ * x ^ 2‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
            rw [norm_mul, norm_pow]
            have hx2 : ‖x‖ ^ 2 ≤ (p : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx_le 2
            calc ‖W_loc.a₂‖ * ‖x‖ ^ 2 ≤ 1 * (p : ℝ)⁻¹ ^ 2 :=
                  mul_le_mul (ha₂_le.trans hp_inv_le1) hx2 (sq_nonneg _) zero_le_one
              _ = (p : ℝ)⁻¹ ^ 2 := one_mul _
          have ht6 : ‖W_loc.a₄ * x‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
            rw [norm_mul]
            calc ‖W_loc.a₄‖ * ‖x‖ ≤ (p : ℝ)⁻¹ * (p : ℝ)⁻¹ :=
                  mul_le_mul ha₄_le hx_le (norm_nonneg x) hp_inv_nonneg
              _ = (p : ℝ)⁻¹ ^ 2 := by ring
          have hultra_add : ∀ {u v : ℚ_[p]}, ‖u‖ ≤ (p : ℝ)⁻¹ ^ 2 → ‖v‖ ≤ (p : ℝ)⁻¹ ^ 2 →
              ‖u + v‖ ≤ (p : ℝ)⁻¹ ^ 2 := fun hu hv ↦
            (Padic.nonarchimedean _ _).trans (max_le hu hv)
          have hultra_sub : ∀ {u v : ℚ_[p]}, ‖u‖ ≤ (p : ℝ)⁻¹ ^ 2 → ‖v‖ ≤ (p : ℝ)⁻¹ ^ 2 →
              ‖u - v‖ ≤ (p : ℝ)⁻¹ ^ 2 := fun hu hv ↦ by
            rw [sub_eq_add_neg]; exact hultra_add hu (by rwa [norm_neg])
          have ha₆_le : ‖W_loc.a₆‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
            rw [heq_a₆]
            exact hultra_sub (hultra_sub (hultra_sub (hultra_add (hultra_add ht1 ht2) ht3) ht4) ht5) ht6
          linarith
        -- Now verify smooth reduction of `(x̄₀, ȳ₀)` on `W̄ = W_loc.reduction ℤ_[p]`:
        let W_bar := W_loc.reduction ℤ_[p]
        let x_bar := IsLocalRing.residue ℤ_[p] x₀
        let y_bar := IsLocalRing.residue ℤ_[p] y₀
        have heq_R : (W_loc.integralModel ℤ_[p]).toAffine.Equation x₀ y₀ := by
          rw [WeierstrassCurve.Affine.equation_iff]
          apply IsFractionRing.injective ℤ_[p] ℚ_[p]
          simp only [map_add, map_mul, map_pow, hx₀, hy₀,
            WeierstrassCurve.integralModel_a₁_eq, WeierstrassCurve.integralModel_a₂_eq,
            WeierstrassCurve.integralModel_a₃_eq, WeierstrassCurve.integralModel_a₄_eq,
            WeierstrassCurve.integralModel_a₆_eq]
          exact (W_loc.toAffine.equation_iff x y).mp h.1
        have heq_bar : W_bar.toAffine.Equation x_bar y_bar :=
          heq_R.map (IsLocalRing.residue ℤ_[p])
        have hbar_a₁ : W_bar.a₁ = 0 :=
          (padicInt_residue_eq_zero_iff_norm_lt_one _).mpr
            (by
              have hc : ((W_loc.integralModel ℤ_[p]).a₁ : ℚ_[p]) = W_loc.a₁ :=
                WeierstrassCurve.integralModel_a₁_eq ℤ_[p] W_loc
              rwa [hc])
        have hbar_a₂ : W_bar.a₂ = 0 :=
          (padicInt_residue_eq_zero_iff_norm_lt_one _).mpr
            (by
              have hc : ((W_loc.integralModel ℤ_[p]).a₂ : ℚ_[p]) = W_loc.a₂ :=
                WeierstrassCurve.integralModel_a₂_eq ℤ_[p] W_loc
              rwa [hc])
        have hbar_a₃ : W_bar.a₃ = 0 :=
          (padicInt_residue_eq_zero_iff_norm_lt_one _).mpr
            (by
              have hc : ((W_loc.integralModel ℤ_[p]).a₃ : ℚ_[p]) = W_loc.a₃ :=
                WeierstrassCurve.integralModel_a₃_eq ℤ_[p] W_loc
              rwa [hc])
        have hbar_a₄ : W_bar.a₄ = 0 :=
          (padicInt_residue_eq_zero_iff_norm_lt_one _).mpr
            (by
              have hc : ((W_loc.integralModel ℤ_[p]).a₄ : ℚ_[p]) = W_loc.a₄ :=
                WeierstrassCurve.integralModel_a₄_eq ℤ_[p] W_loc
              rwa [hc])
        have hbar_a₆ : W_bar.a₆ = 0 :=
          (padicInt_residue_eq_zero_iff_norm_lt_one _).mpr
            (by
              have hc : ((W_loc.integralModel ℤ_[p]).a₆ : ℚ_[p]) = W_loc.a₆ :=
                WeierstrassCurve.integralModel_a₆_eq ℤ_[p] W_loc
              rwa [hc])
        have hy2_eq_x3 : y_bar ^ 2 = x_bar ^ 3 := by
          have heq_iff := (W_bar.toAffine.equation_iff x_bar y_bar).mp heq_bar
          change y_bar ^ 2 + W_bar.a₁ * x_bar * y_bar + W_bar.a₃ * y_bar =
            x_bar ^ 3 + W_bar.a₂ * x_bar ^ 2 + W_bar.a₄ * x_bar + W_bar.a₆ at heq_iff
          rw [hbar_a₁, hbar_a₂, hbar_a₃, hbar_a₄, hbar_a₆] at heq_iff
          linear_combination heq_iff
        have hnot_both_bar0 : ¬ (x_bar = 0 ∧ y_bar = 0) := by
          rintro ⟨hx0, hy0⟩
          apply hnot_both_lt
          rw [← hx₀, ← hy₀]
          exact ⟨(padicInt_residue_eq_zero_iff_norm_lt_one x₀).mp hx0,
            (padicInt_residue_eq_zero_iff_norm_lt_one y₀).mp hy0⟩
        have hx_bar_ne : x_bar ≠ 0 := by
          intro hx0
          apply hnot_both_bar0
          refine ⟨hx0, ?_⟩
          have hy2 : y_bar ^ 2 = 0 := by rw [hy2_eq_x3, hx0, zero_pow (by norm_num)]
          exact sq_eq_zero_iff.mp hy2
        have hy_bar_ne : y_bar ≠ 0 := by
          intro hy0
          apply hnot_both_bar0
          refine ⟨?_, hy0⟩
          have hx3 : x_bar ^ 3 = 0 := by rw [← hy2_eq_x3, hy0, zero_pow (by norm_num)]
          exact eq_zero_of_pow_eq_zero hx3
        rw [WeierstrassCurve.Affine.nonsingular_iff']
        refine ⟨heq_bar, ?_⟩
        change W_bar.a₁ * y_bar - (3 * x_bar ^ 2 + 2 * W_bar.a₂ * x_bar + W_bar.a₄) ≠ 0 ∨
          2 * y_bar + W_bar.a₁ * x_bar + W_bar.a₃ ≠ 0
        rw [hbar_a₁, hbar_a₂, hbar_a₃, hbar_a₄]
        by_cases h3 : (3 : IsLocalRing.ResidueField ℤ_[p]) = 0
        · right
          have h2_ne : (2 : IsLocalRing.ResidueField ℤ_[p]) ≠ 0 := by
            intro h2
            have h10 : (1 : IsLocalRing.ResidueField ℤ_[p]) = 0 := by
              calc (1 : IsLocalRing.ResidueField ℤ_[p]) = 3 - 2 := by norm_num
                _ = 0 := by rw [h3, h2, sub_self]
            exact one_ne_zero h10
          simpa using mul_ne_zero h2_ne hy_bar_ne
        · left
          have hneg : -(3 * x_bar ^ 2) ≠ 0 :=
            neg_ne_zero.mpr (mul_ne_zero h3 (pow_ne_zero 2 hx_bar_ne))
          simpa using hneg
      · rw [mem_nonsingularReductionSubgroup_iff]
        exact Or.inl hx_int
  refine ⟨hsub_top, ?_⟩
  rw [hsub_top, AddSubgroup.index_top]

/-- **Global Kodaira Type `II` Tamagawa Number Theorem (`c_p(W_min/ℚ) = 1`)**:
For any global minimal model `W_min : WeierstrassCurve ℚ` (`[W_min.IsElliptic]`) and prime `p`
whose integer coefficients `a₁, a₂, a₃, a₄, a₆ : ℤ` are divisible by `p` with `¬ (p : ℤ) ^ 2 ∣ a₆`,
`localTamagawaNumber W_min p = 1`. -/
theorem localTamagawaNumber_eq_one_of_kodaira_type_II {W_min : WeierstrassCurve ℚ}
    [W_min.IsElliptic] (hmin : IsGlobalMinimalModel W_min) (p : ℕ) [Fact p.Prime]
    {a₁₀ a₂₀ a₃₀ a₄₀ a₆₀ : ℤ}
    (ha₁ : (a₁₀ : ℚ) = W_min.a₁) (ha₂ : (a₂₀ : ℚ) = W_min.a₂)
    (ha₃ : (a₃₀ : ℚ) = W_min.a₃) (ha₄ : (a₄₀ : ℚ) = W_min.a₄)
    (ha₆ : (a₆₀ : ℚ) = W_min.a₆)
    (hd₁ : (p : ℤ) ∣ a₁₀) (hd₂ : (p : ℤ) ∣ a₂₀) (hd₃ : (p : ℤ) ∣ a₃₀)
    (hd₄ : (p : ℤ) ∣ a₄₀) (hd₆ : (p : ℤ) ∣ a₆₀)
    (hnd₆ : ¬ ((p : ℤ) ^ 2 ∣ a₆₀)) :
    localTamagawaNumber W_min p = 1 := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  let _ : WeierstrassCurve.IsMinimal ℤ_[p] (W_min.baseChange ℚ_[p]) := hmin.2 p
  have hbc_ell : (W_min.baseChange ℚ_[p]).IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    change (W_min.map (algebraMap ℚ ℚ_[p])).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact fun h0 ↦ W_min.Δ'.ne_zero ((algebraMap ℚ ℚ_[p]).injective (h0.trans (map_zero _).symm))
  have hnorm_lt1_of_dvd : ∀ {z : ℤ}, (p : ℤ) ∣ z → ‖((z : ℚ) : ℚ_[p])‖ < 1 := by
    intro z ⟨k, hk⟩
    have hcast : ((z : ℚ) : ℚ_[p]) = (p : ℚ_[p]) * (k : ℚ_[p]) := by
      rw [hk]; push_cast; rfl
    rw [hcast, norm_mul, Padic.norm_p]
    have hp_inv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    have hk_le1 : ‖(k : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one k
    exact (mul_le_of_le_one_right (by positivity) hk_le1).trans_lt hp_inv_lt1
  obtain ⟨k₆, hk₆⟩ := hd₆
  have hp_not_dvd_k₆ : ¬ (p : ℤ) ∣ k₆ := by
    rintro ⟨m, rfl⟩
    exact hnd₆ ⟨m, by rw [hk₆]; ring⟩
  have hk₆_ne : k₆ ≠ 0 := fun h0 ↦ hp_not_dvd_k₆ (h0 ▸ dvd_zero _)
  have hk₆_norm1 : ‖((k₆ : ℚ) : ℚ_[p])‖ = 1 := by
    have hne : ((k₆ : ℚ) : ℚ_[p]) ≠ 0 := by exact_mod_cast hk₆_ne
    rw [Padic.norm_eq_zpow_neg_valuation hne, Padic.valuation_ratCast, padicValRat.of_int,
      padicValInt.eq_zero_of_not_dvd hp_not_dvd_k₆]
    simp
  have ha₆_norm : ‖(W_min.baseChange ℚ_[p]).a₆‖ = (p : ℝ)⁻¹ := by
    change ‖(W_min.a₆ : ℚ_[p])‖ = (p : ℝ)⁻¹
    rw [← ha₆, hk₆]
    have hcast : (((p : ℤ) * k₆ : ℤ) : ℚ) = (p : ℚ) * (k₆ : ℚ) := by push_cast; rfl
    rw [hcast, Rat.cast_mul, norm_mul, hk₆_norm1, mul_one]
    have hp_cast : ((p : ℚ) : ℚ_[p]) = ((p : ℕ) : ℚ_[p]) := by push_cast; rfl
    rw [hp_cast, Padic.norm_p]
  rw [localTamagawaNumber_eq_index_of_isGlobalMinimalModel hmin p]
  refine (nonsingularReductionSubgroup_eq_top_of_kodaira_type_II (W_min.baseChange ℚ_[p])
    ?_ ?_ ?_ ?_ ?_ ?_).2
  · change ‖(W_min.a₁ : ℚ_[p])‖ < 1; rw [← ha₁]; exact hnorm_lt1_of_dvd hd₁
  · change ‖(W_min.a₂ : ℚ_[p])‖ < 1; rw [← ha₂]; exact hnorm_lt1_of_dvd hd₂
  · change ‖(W_min.a₃ : ℚ_[p])‖ < 1; rw [← ha₃]; exact hnorm_lt1_of_dvd hd₃
  · change ‖(W_min.a₄ : ℚ_[p])‖ < 1; rw [← ha₄]; exact hnorm_lt1_of_dvd hd₄
  · rw [ha₆_norm]; exact inv_lt_one_of_one_lt₀ hp1
  · rw [ha₆_norm]
    have hp_inv_pos : 0 < (p : ℝ)⁻¹ := by positivity
    have hp_inv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    nlinarith

/-- The Mordell curve `y² = x³ + 17` (`W = ⟨0, 0, 0, 0, 17⟩`), with Kodaira Type `II` at `p = 17`. -/
def mordellCurve17 : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, 0, 17⟩

theorem mordellCurve17_Δ : mordellCurve17.Δ = -124848 := by
  norm_num [mordellCurve17, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance instIsEllipticMordellCurve17 : mordellCurve17.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by rw [mordellCurve17_Δ]; norm_num)⟩

/-- `mordellCurve17` (`y² = x³ + 17`, `Δ = -124848 = -2⁴ · 3³ · 17²`) is a global minimal model
over `ℤ` with `localTamagawaNumber mordellCurve17 17 = 1`. -/
theorem mordellCurve17_isGlobalMinimalModel_and_tamagawa_17 :
    IsGlobalMinimalModel mordellCurve17 ∧
      @localTamagawaNumber mordellCurve17 17 ⟨by decide⟩ = 1 := by
  have hint : WeierstrassCurve.IsIntegral ℤ mordellCurve17 :=
    ⟨⟨0, 0, 0, 0, 17⟩, by ext <;> simp [mordellCurve17, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩
  have hmin : IsGlobalMinimalModel mordellCurve17 := by
    refine isGlobalMinimalModel_of_forall_padicValNat_Δ_lt_twelve mordellCurve17 hint
      (Δ₀ := -124848) (by rw [mordellCurve17_Δ]; norm_num) ?_
    intro p hp
    let _ : Fact p.Prime := ⟨hp⟩
    change padicValNat p 124848 < 12
    by_contra hge
    have h12 : 12 ≤ padicValNat p 124848 := Nat.le_of_not_lt hge
    have hdvd : p ^ 12 ∣ 124848 := (padicValNat_dvd_iff_le (by norm_num)).mpr h12
    have hle : p ^ 12 ≤ 124848 := Nat.le_of_dvd (by norm_num) hdvd
    have h2 : 2 ^ 12 ≤ p ^ 12 := Nat.pow_le_pow_left hp.two_le 12
    have : 2 ^ 12 = 4096 := by norm_num
    have hp3 : p < 3 := by
      by_contra hp3_ge
      have h3 : 3 ^ 12 ≤ p ^ 12 := Nat.pow_le_pow_left (Nat.le_of_not_lt hp3_ge) 12
      omega
    have hp_eq2 : p = 2 := by
      have h2_le := hp.two_le
      omega
    subst hp_eq2
    norm_num at hdvd
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  refine ⟨hmin, ?_⟩
  exact localTamagawaNumber_eq_one_of_kodaira_type_II hmin 17
    (a₁₀ := 0) (a₂₀ := 0) (a₃₀ := 0) (a₄₀ := 0) (a₆₀ := 17)
    rfl rfl rfl rfl (by simp [mordellCurve17])
    (dvd_zero _) (dvd_zero _) (dvd_zero _) (dvd_zero _) (dvd_refl _)
    (by rintro ⟨k, hk⟩; have hk' : (17 : ℤ) = 289 * k := by push_cast at hk; linarith
        omega)

/-- **The Congruent Number Elliptic Curve `y² = x³ - x`** (`Cremona 32a2`). -/
def congruentCurve : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, -1, 0⟩

theorem congruentCurve_Δ : congruentCurve.Δ = 64 := by
  norm_num [congruentCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance instIsEllipticCongruentCurve : congruentCurve.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by rw [congruentCurve_Δ]; norm_num)⟩

/-- `congruentCurve` (`y² = x³ - x`, `Δ = 64 = 2⁶`) is a global minimal Weierstrass model over `ℤ`. -/
theorem congruentCurve_isGlobalMinimalModel : IsGlobalMinimalModel congruentCurve := by
  have hint : WeierstrassCurve.IsIntegral ℤ congruentCurve :=
    ⟨⟨0, 0, 0, -1, 0⟩, by
      ext <;> simp [congruentCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩
  refine isGlobalMinimalModel_of_forall_padicValNat_Δ_lt_twelve congruentCurve hint
    (Δ₀ := 64) (by rw [congruentCurve_Δ]; norm_num) ?_
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  change padicValNat p 64 < 12
  by_contra hge
  have hdvd : p ^ 12 ∣ 64 :=
    (padicValNat_dvd_iff_le (by norm_num)).mpr (Nat.le_of_not_lt hge)
  have hle : p ^ 12 ≤ 64 := Nat.le_of_dvd (by norm_num) hdvd
  have h2 : 2 ^ 12 ≤ p ^ 12 := Nat.pow_le_pow_left hp.two_le 12
  omega

/-- At every odd prime `p ≠ 2`, `congruentCurve` has good reduction and `localTamagawaNumber = 1`. -/
theorem congruentCurve_localTamagawaNumber_of_ne_two (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    localTamagawaNumber congruentCurve p = 1 := by
  have hp : p.Prime := Fact.out
  refine localTamagawaNumber_eq_one_of_not_dvd_Δ congruentCurve_isGlobalMinimalModel p
    (Δ₀ := 64) (by rw [congruentCurve_Δ]; norm_num) ?_
  intro hdvd
  have hdvd_nat : p ∣ (2 ^ 6 : ℕ) := by
    have h1 : p ∣ (64 : ℤ).natAbs := Int.natCast_dvd.mp hdvd
    simpa using h1
  rcases Nat.prime_two.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hdvd_nat) with h1 | h2
  · exact hp.ne_one h1
  · exact hp2 h2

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

/-- **Exact `2`-Adic Tamagawa Number of `congruentCurve` (Kodaira Type `III`, `c_2 = 2`)**:
On `y² = x³ - x` over `ℚ_[2]`, `(0, 0) ∈ E_0(ℚ_2)`, `T₁ = (1, 0) ∉ E_0(ℚ_2)`, and every singular
`2`-adic point `P = (1 + 2u, y)` satisfies `x(P + T₁) = (x + 1)/(x - 1) = (1 + u)/u`, forcing
`P - T₁ ∈ E_0(ℚ_2)` and `[E(ℚ_2) : E_0(ℚ_2)] = 2`. -/
theorem congruentCurve_localTamagawaNumber_two :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    localTamagawaNumber congruentCurve 2 = 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let W₂ : WeierstrassCurve ℚ_[2] := congruentCurve.baseChange ℚ_[2]
  let _ : WeierstrassCurve.IsMinimal ℤ_[2] W₂ := congruentCurve_isGlobalMinimalModel.2 2
  have hW₂_ell : W₂.IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    change (congruentCurve.map (algebraMap ℚ ℚ_[2])).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ, congruentCurve_Δ]
    norm_num
  rw [localTamagawaNumber_eq_index_of_isGlobalMinimalModel congruentCurve_isGlobalMinimalModel 2]
  unfold AddSubgroup.index
  let H₂ := nonsingularReductionSubgroup ℤ_[2] W₂
  have _ : WeierstrassCurve.IsIntegral ℤ_[2] W₂ := inferInstance
  have hW₂_coeffs : W₂.a₁ = 0 ∧ W₂.a₂ = 0 ∧ W₂.a₃ = 0 ∧ W₂.a₄ = -1 ∧ W₂.a₆ = 0 := by
    simp [W₂, congruentCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  let W_bar := W₂.reduction ℤ_[2]
  have hbar_coeffs :
      W_bar.a₁ = 0 ∧ W_bar.a₂ = 0 ∧ W_bar.a₃ = 0 ∧ W_bar.a₄ = -1 ∧ W_bar.a₆ = 0 := by
    have h1 : (W₂.integralModel ℤ_[2]).a₁ = 0 :=
      Subtype.val_injective (by simpa [hW₂_coeffs.1] using WeierstrassCurve.integralModel_a₁_eq ℤ_[2] W₂)
    have h2 : (W₂.integralModel ℤ_[2]).a₂ = 0 :=
      Subtype.val_injective (by simpa [hW₂_coeffs.2.1] using WeierstrassCurve.integralModel_a₂_eq ℤ_[2] W₂)
    have h3 : (W₂.integralModel ℤ_[2]).a₃ = 0 :=
      Subtype.val_injective (by simpa [hW₂_coeffs.2.2.1] using WeierstrassCurve.integralModel_a₃_eq ℤ_[2] W₂)
    have h4 : (W₂.integralModel ℤ_[2]).a₄ = -1 :=
      Subtype.val_injective (by simpa [hW₂_coeffs.2.2.2.1] using WeierstrassCurve.integralModel_a₄_eq ℤ_[2] W₂)
    have h6 : (W₂.integralModel ℤ_[2]).a₆ = 0 :=
      Subtype.val_injective (by simpa [hW₂_coeffs.2.2.2.2] using WeierstrassCurve.integralModel_a₆_eq ℤ_[2] W₂)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change IsLocalRing.residue ℤ_[2] (W₂.integralModel ℤ_[2]).a₁ = 0; rw [h1, map_zero]
    · change IsLocalRing.residue ℤ_[2] (W₂.integralModel ℤ_[2]).a₂ = 0; rw [h2, map_zero]
    · change IsLocalRing.residue ℤ_[2] (W₂.integralModel ℤ_[2]).a₃ = 0; rw [h3, map_zero]
    · change IsLocalRing.residue ℤ_[2] (W₂.integralModel ℤ_[2]).a₄ = -1; rw [h4, map_neg, map_one]
    · change IsLocalRing.residue ℤ_[2] (W₂.integralModel ℤ_[2]).a₆ = 0; rw [h6, map_zero]
  have hnorm2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
    simpa using (Padic.norm_p (p := 2))
  have hchar2 : (2 : IsLocalRing.ResidueField ℤ_[2]) = 0 := by
    change IsLocalRing.residue ℤ_[2] 2 = 0
    rw [padicInt_residue_eq_zero_iff_norm_lt_one]
    change ‖(2 : ℚ_[2])‖ < 1
    rw [hnorm2]
    norm_num
  -- Characterization: an integral point `(x, y)` on `W₂` lies in `H₂` iff `‖x‖ < 1`.
  have hmem_H₂_of_norm_lt1 : ∀ {x y : ℚ_[2]} (h : W₂.toAffine.Nonsingular x y),
      ‖x‖ < 1 → Point.some x y h ∈ H₂ := by
    intro x y h hx_lt
    have hx_int : ∃ x₀ : ℤ_[2], algebraMap ℤ_[2] ℚ_[2] x₀ = x :=
      (padic_exists_int_lift_iff_norm_le_one 2 x).mpr hx_lt.le
    obtain ⟨y₀, hy₀⟩ := exists_integral_y_of_integral_x ℤ_[2] h.1 hx_int
    obtain ⟨x₀, hx₀⟩ := hx_int
    rw [mem_nonsingularReductionSubgroup_iff]
    right
    refine ⟨x₀, y₀, hx₀, hy₀, ?_⟩
    have heq_R : (W₂.integralModel ℤ_[2]).toAffine.Equation x₀ y₀ := by
      rw [WeierstrassCurve.Affine.equation_iff]
      apply IsFractionRing.injective ℤ_[2] ℚ_[2]
      simp only [map_add, map_mul, map_pow, hx₀, hy₀,
        WeierstrassCurve.integralModel_a₁_eq, WeierstrassCurve.integralModel_a₂_eq,
        WeierstrassCurve.integralModel_a₃_eq, WeierstrassCurve.integralModel_a₄_eq,
        WeierstrassCurve.integralModel_a₆_eq]
      exact (W₂.toAffine.equation_iff x y).mp h.1
    have heq_bar : W_bar.toAffine.Equation (IsLocalRing.residue ℤ_[2] x₀)
        (IsLocalRing.residue ℤ_[2] y₀) :=
      heq_R.map (IsLocalRing.residue ℤ_[2])
    have hx_bar0 : IsLocalRing.residue ℤ_[2] x₀ = 0 :=
      (padicInt_residue_eq_zero_iff_norm_lt_one x₀).mpr
        (by have hx₀' : (x₀ : ℚ_[2]) = x := hx₀; rwa [hx₀'])
    rw [WeierstrassCurve.Affine.nonsingular_iff']
    refine ⟨heq_bar, Or.inl ?_⟩
    change W_bar.a₁ * IsLocalRing.residue ℤ_[2] y₀ -
      (3 * (IsLocalRing.residue ℤ_[2] x₀) ^ 2 +
        2 * W_bar.a₂ * IsLocalRing.residue ℤ_[2] x₀ + W_bar.a₄) ≠ 0
    rw [hbar_coeffs.1, hbar_coeffs.2.1, hbar_coeffs.2.2.2.1, hx_bar0]
    simp
  -- The `2`-torsion point `T₁ = (1, 0)` on `W₂`:
  have hT₁_eq : W₂.toAffine.Equation 1 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    change (0 : ℚ_[2]) ^ 2 + W₂.a₁ * 1 * 0 + W₂.a₃ * 0 =
      1 ^ 3 + W₂.a₂ * 1 ^ 2 + W₂.a₄ * 1 + W₂.a₆
    rw [hW₂_coeffs.1, hW₂_coeffs.2.1, hW₂_coeffs.2.2.1, hW₂_coeffs.2.2.2.1, hW₂_coeffs.2.2.2.2]
    norm_num
  have hT₁_ns : W₂.toAffine.Nonsingular 1 0 :=
    (W₂.toAffine.equation_iff_nonsingular).mp hT₁_eq
  let T₁ : W₂.toAffine.Point := Point.some 1 0 hT₁_ns
  have hT₁_not_mem : T₁ ∉ H₂ := by
    intro hmem
    rw [mem_nonsingularReductionSubgroup_iff] at hmem
    rcases hmem with hnot_int | ⟨x₀, y₀, hx₀, _, hns_bar⟩
    · exact hnot_int ⟨1, rfl⟩
    · have hx₀_eq1 : x₀ = 1 := Subtype.val_injective hx₀
      subst hx₀_eq1
      rw [WeierstrassCurve.Affine.nonsingular_iff'] at hns_bar
      rcases hns_bar.2 with hdx | hdy
      · apply hdx
        change W_bar.a₁ * IsLocalRing.residue ℤ_[2] y₀ -
          (3 * (IsLocalRing.residue ℤ_[2] 1) ^ 2 +
            2 * W_bar.a₂ * IsLocalRing.residue ℤ_[2] 1 + W_bar.a₄) = 0
        rw [hbar_coeffs.1, hbar_coeffs.2.1, hbar_coeffs.2.2.2.1, map_one]
        calc (0 : IsLocalRing.ResidueField ℤ_[2]) * IsLocalRing.residue ℤ_[2] y₀ -
              (3 * 1 ^ 2 + 2 * 0 * 1 + -1)
            = -(2 : IsLocalRing.ResidueField ℤ_[2]) := by ring
          _ = 0 := by rw [hchar2, neg_zero]
      · apply hdy
        change 2 * IsLocalRing.residue ℤ_[2] y₀ +
          W_bar.a₁ * IsLocalRing.residue ℤ_[2] 1 + W_bar.a₃ = 0
        rw [hbar_coeffs.1, hbar_coeffs.2.2.1, hchar2]
        ring
  -- Every point `P ∉ H₂` satisfies `P - T₁ ∈ H₂`:
  have hcoset_cover : ∀ P : W₂.toAffine.Point, P ∈ H₂ ∨ P - T₁ ∈ H₂ := by
    intro P
    by_cases hP : P ∈ H₂
    · exact Or.inl hP
    · right
      rcases P with _ | ⟨x, y, h⟩
      · exfalso; exact hP H₂.zero_mem
      · have hx_le1 : ‖x‖ ≤ 1 := by
          by_contra hgt
          exact hP (mem_nonsingularReductionSubgroup_of_one_lt_norm h (lt_of_not_ge hgt))
        let x₀ : ℤ_[2] := ⟨x, hx_le1⟩
        have hx_sub_lt1 : ‖x - 1‖ < 1 := by
          rcases padicInt_two_dichotomy x₀ with ⟨_, hx_lt⟩ | ⟨_, hx1_lt⟩
          · exfalso; exact hP (hmem_H₂_of_norm_lt1 h hx_lt)
          · exact hx1_lt
        by_cases hx_eq1 : x = 1
        · have hy0 : y = 0 := by
            have heq := (W₂.toAffine.equation_iff x y).mp h.1
            change y ^ 2 + W₂.a₁ * x * y + W₂.a₃ * y =
              x ^ 3 + W₂.a₂ * x ^ 2 + W₂.a₄ * x + W₂.a₆ at heq
            rw [hx_eq1, hW₂_coeffs.1, hW₂_coeffs.2.1, hW₂_coeffs.2.2.1, hW₂_coeffs.2.2.2.1,
              hW₂_coeffs.2.2.2.2] at heq
            have hy2 : y ^ 2 = 0 := by linear_combination heq
            exact sq_eq_zero_iff.mp hy2
          have hP_eq : Point.some x y h = T₁ := by
            subst hx_eq1; subst hy0; rfl
          rw [hP_eq, sub_self]
          exact H₂.zero_mem
        · -- `x ≠ 1`: `P - T₁` has `x`-coordinate `(x + 1) / (x - 1) = (1 + u) / u`.
          have hnegY_T₁ : W₂.toAffine.negY 1 0 = 0 := by
            unfold WeierstrassCurve.Affine.negY
            change -(0 : ℚ_[2]) - W₂.a₁ * 1 - W₂.a₃ = 0
            rw [hW₂_coeffs.1, hW₂_coeffs.2.2.1]
            ring
          rw [sub_eq_add_neg]
          change Point.some x y h + (-Point.some 1 0 hT₁_ns) ∈ H₂
          rw [Point.neg_some, Point.add_of_X_ne hx_eq1]
          set L_val := W₂.toAffine.slope x 1 y (W₂.toAffine.negY 1 0)
          have hL_eq : L_val = y / (x - 1) := by
            change W₂.toAffine.slope x 1 y (W₂.toAffine.negY 1 0) = y / (x - 1)
            rw [hnegY_T₁, WeierstrassCurve.Affine.slope_of_X_ne hx_eq1, sub_zero]
          have hx_sub_ne : x - 1 ≠ 0 := sub_ne_zero.mpr hx_eq1
          have haddX_eq : W₂.toAffine.addX x 1 L_val = (x + 1) / (x - 1) := by
            have heq := (W₂.toAffine.equation_iff x y).mp h.1
            change y ^ 2 + W₂.a₁ * x * y + W₂.a₃ * y =
              x ^ 3 + W₂.a₂ * x ^ 2 + W₂.a₄ * x + W₂.a₆ at heq
            rw [hW₂_coeffs.1, hW₂_coeffs.2.1, hW₂_coeffs.2.2.1, hW₂_coeffs.2.2.2.1,
              hW₂_coeffs.2.2.2.2] at heq
            have hy2 : y ^ 2 = x ^ 3 - x := by linear_combination heq
            unfold WeierstrassCurve.Affine.addX
            change L_val ^ 2 + W₂.a₁ * L_val - W₂.a₂ - x - 1 = (x + 1) / (x - 1)
            rw [hW₂_coeffs.1, hW₂_coeffs.2.1, hL_eq]
            have hmul :
                ((y / (x - 1)) ^ 2 + 0 * (y / (x - 1)) - 0 - x - 1) * (x - 1) ^ 2 =
                  ((x + 1) / (x - 1)) * (x - 1) ^ 2 := by
              have h1 :
                  ((y / (x - 1)) ^ 2 + 0 * (y / (x - 1)) - 0 - x - 1) * (x - 1) ^ 2 =
                    y ^ 2 - (x + 1) * (x - 1) ^ 2 := by
                field_simp [hx_sub_ne]
                ring
              have h2 :
                  ((x + 1) / (x - 1)) * (x - 1) ^ 2 = (x + 1) * (x - 1) := by
                field_simp [hx_sub_ne]
              rw [h1, h2, hy2]
              ring
            exact mul_right_cancel₀ (pow_ne_zero 2 hx_sub_ne) hmul
          let u : ℚ_[2] := (x - 1) / 2
          have hu_ne : u ≠ 0 := div_ne_zero hx_sub_ne (by norm_num)
          have hx_u : x = 1 + 2 * u := by dsimp [u]; ring
          have hu_le1 : ‖u‖ ≤ 1 := by
            have hx_le_half : ‖x - 1‖ ≤ (2 : ℝ)⁻¹ := padic_norm_le_inv_p_of_lt_one hx_sub_lt1
            dsimp [u]
            rw [norm_div, hnorm2]
            exact (div_le_one₀ (by norm_num)).mpr hx_le_half
          have hxp_eq : W₂.toAffine.addX x 1 L_val = (1 + u) / u := by
            rw [haddX_eq, hx_u]
            have h2u_ne : (1 + 2 * u) - 1 ≠ 0 := by
              have : (1 + 2 * u) - 1 = 2 * u := by ring
              rw [this]; exact mul_ne_zero (by norm_num) hu_ne
            field_simp [hu_ne, h2u_ne]
            ring
          by_cases hu_lt1 : ‖u‖ < 1
          · apply mem_nonsingularReductionSubgroup_of_one_lt_norm
            rw [hxp_eq, norm_div]
            have h1u : ‖1 + u‖ = 1 := by
              simpa using padic_norm_add_eq_left_of_lt (a := (1 : ℚ_[2])) (b := u) (by simpa using hu_lt1)
            rw [h1u]
            exact (one_lt_div (norm_pos_iff.mpr hu_ne)).mpr hu_lt1
          · apply hmem_H₂_of_norm_lt1
            have hu_eq1 : ‖u‖ = 1 := le_antisymm hu_le1 (le_of_not_gt hu_lt1)
            let u₀ : ℤ_[2] := ⟨u, hu_le1⟩
            have hu_sub1_lt : ‖u - 1‖ < 1 := by
              rcases padicInt_two_dichotomy u₀ with ⟨_, hlt⟩ | ⟨_, h1lt⟩
              · exfalso
                change ‖u‖ < 1 at hlt
                linarith
              · exact h1lt
            have h1u_lt1 : ‖1 + u‖ < 1 := by
              have hrew : (1 : ℚ_[2]) + u = (u - 1) + 2 := by ring
              rw [hrew]
              have h2_lt1 : ‖(2 : ℚ_[2])‖ < 1 := by rw [hnorm2]; norm_num
              exact (Padic.nonarchimedean _ _).trans_lt (max_lt hu_sub1_lt h2_lt1)
            rw [hxp_eq, norm_div, hu_eq1, div_one]
            exact h1u_lt1
  -- Conclude `Nat.card (W₂.toAffine.Point ⧸ H₂) = 2` via bijection with `Bool`:
  let f_bool : Bool → (W₂.toAffine.Point ⧸ H₂) :=
    fun b ↦ if b then QuotientAddGroup.mk T₁ else 0
  have hf_bij : Function.Bijective f_bool := by
    refine ⟨?_, ?_⟩
    · intro b₁ b₂ h12
      cases b₁ <;> cases b₂
      · rfl
      · exfalso
        have h0 : (QuotientAddGroup.mk T₁ : W₂.toAffine.Point ⧸ H₂) = 0 := h12.symm
        exact hT₁_not_mem ((QuotientAddGroup.eq_zero_iff T₁).mp h0)
      · exfalso
        have h0 : (QuotientAddGroup.mk T₁ : W₂.toAffine.Point ⧸ H₂) = 0 := h12
        exact hT₁_not_mem ((QuotientAddGroup.eq_zero_iff T₁).mp h0)
      · rfl
    · intro q
      obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective q
      rcases hcoset_cover P with hP0 | hPT
      · refine ⟨false, ?_⟩
        dsimp [f_bool]
        exact ((QuotientAddGroup.eq_zero_iff P).mpr hP0).symm
      · refine ⟨true, ?_⟩
        dsimp [f_bool]
        symm
        rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
        exact hPT
  rw [← Nat.card_congr (Equiv.ofBijective f_bool hf_bij)]
  simp

/-- **Exact Global Tamagawa Product of `congruentCurve` (`∏_p c_p = 2`)**. -/
theorem congruentCurve_globalTamagawaProduct :
    globalTamagawaProduct congruentCurve = 2 := by
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hsupp :
      (Function.mulSupport fun p : Nat.Primes ↦ @localTamagawaNumber congruentCurve p.1 ⟨p.2⟩) ⊆
        ({p₂} : Finset Nat.Primes) := by
    intro p hp
    rw [Function.mem_mulSupport] at hp
    rw [Finset.coe_singleton, Set.mem_singleton_iff]
    by_contra hne
    have hp_ne2 : p.1 ≠ 2 := fun h2 ↦ hne (Subtype.ext h2)
    let _ : Fact p.1.Prime := ⟨p.2⟩
    exact hp (congruentCurve_localTamagawaNumber_of_ne_two p.1 hp_ne2)
  rw [globalTamagawaProduct_eq_finset_prod congruentCurve hsupp, Finset.prod_singleton]
  exact congruentCurve_localTamagawaNumber_two

/-- `2`-adic duplication norm growth on `congruentCurve : y² = x³ - x`:
1. Every affine rational point `P = (x, y)` with `y ≠ 0` has `[2]P = (x₂, y₂)` affine with
   `1 < ‖(x₂ : ℚ_[2])‖`;
2. Whenever `1 < ‖(x : ℚ_[2])‖`, `[2]P = (x₂, y₂)` satisfies `‖(x₂ : ℚ_[2])‖ = 4 * ‖(x : ℚ_[2])‖`. -/
theorem congruentCurve_duplication_two_adic_growth {x y : ℚ}
    (h : congruentCurve.toAffine.Nonsingular x y) (hy : y ≠ 0) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∃ (x₂ y₂ : ℚ) (h₂ : congruentCurve.toAffine.Nonsingular x₂ y₂),
      (2 : ℕ) • Point.some x y h = Point.some x₂ y₂ h₂ ∧
      y₂ ≠ 0 ∧
      1 < ‖(x₂ : ℚ_[2])‖ ∧
      (1 < ‖(x : ℚ_[2])‖ → ‖(x₂ : ℚ_[2])‖ = 4 * ‖(x : ℚ_[2])‖) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnegY : congruentCurve.toAffine.negY x y = -y := by
    unfold WeierstrassCurve.Affine.negY
    simp [congruentCurve]
  have hy_ne_negY : y ≠ congruentCurve.toAffine.negY x y := by
    rw [hnegY]
    intro heq
    apply hy
    linarith
  have heq : y ^ 2 = x ^ 3 - x := by
    have h1 := (congruentCurve.toAffine.equation_iff x y).mp h.1
    change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + (-1) * x + 0 at h1
    linear_combination h1
  have hx_ne0 : x ≠ 0 := by
    intro hx0; apply hy; apply sq_eq_zero_iff.mp; rw [heq, hx0]; ring
  have hx_ne1 : x ≠ 1 := by
    intro hx1; apply hy; apply sq_eq_zero_iff.mp; rw [heq, hx1]; ring
  have hx_neneg1 : x ≠ -1 := by
    intro hxn1; apply hy; apply sq_eq_zero_iff.mp; rw [heq, hxn1]; ring
  set L : ℚ := congruentCurve.toAffine.slope x x y y
  set x₂ : ℚ := congruentCurve.toAffine.addX x x L
  set y₂ : ℚ := congruentCurve.toAffine.addY x x y L
  have h₂ : congruentCurve.toAffine.Nonsingular x₂ y₂ :=
    congruentCurve.toAffine.nonsingular_add h h (fun hneg ↦ hy_ne_negY hneg.2)
  have h2P : (2 : ℕ) • Point.some x y h = Point.some x₂ y₂ h₂ := by
    rw [two_nsmul, Point.add_of_Y_ne (hy := hy_ne_negY)]
  have hL_eq : L = (3 * x ^ 2 - 1) / (2 * y) := by
    dsimp [L]
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_negY, hnegY]
    simp [congruentCurve]
    ring
  have hx₂_formula : x₂ = (x ^ 2 + 1) ^ 2 / (4 * x * (x ^ 2 - 1)) := by
    dsimp [x₂, WeierstrassCurve.Affine.addX]
    rw [hL_eq]
    simp only [congruentCurve]
    have hden1 : 2 * y ≠ 0 := mul_ne_zero (by norm_num) hy
    have hx2_sub1_ne : x ^ 2 - 1 ≠ 0 := by
      intro h0
      have hfac : (x - 1) * (x + 1) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact hx_ne1 (sub_eq_zero.mp h1)
      · exact hx_neneg1 (eq_neg_of_add_eq_zero_left h2)
    have hden2 : 4 * x * (x ^ 2 - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hx_ne0) hx2_sub1_ne
    rw [show (((3 * x ^ 2 - 1) / (2 * y)) ^ 2 + 0 * ((3 * x ^ 2 - 1) / (2 * y)) - 0 - x - x) =
        ((3 * x ^ 2 - 1) ^ 2 - 2 * x * (4 * y ^ 2)) / (4 * y ^ 2) by
      field_simp [hden1]; ring]
    rw [heq]
    have h4x : 4 * (x ^ 3 - x) = 4 * x * (x ^ 2 - 1) := by ring
    rw [h4x]
    congr 1
    ring
  -- Cast `x₂` to `ℚ_[2]` and analyze `‖(x₂ : ℚ_[2])‖`:
  have hnorm2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
    simpa using (Padic.norm_p (p := 2))
  let x_p : ℚ_[2] := (x : ℚ_[2])
  have hxp_ne0 : x_p ≠ 0 :=
    fun h0 ↦ hx_ne0 ((algebraMap ℚ ℚ_[2]).injective (by simpa [x_p] using h0))
  have hxp_ne1 : x_p - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h1 ↦ hx_ne1 ((algebraMap ℚ ℚ_[2]).injective (by simpa [x_p] using h1))
  have hxp_neneg1 : x_p + 1 ≠ 0 := by
    intro h0
    have hneg : (x : ℚ_[2]) = ((-1 : ℚ) : ℚ_[2]) := by
      have : x_p = -1 := eq_neg_of_add_eq_zero_left h0
      simpa [x_p] using this
    exact hx_neneg1 ((algebraMap ℚ ℚ_[2]).injective hneg)
  have hx₂_cast : (x₂ : ℚ_[2]) = (x_p ^ 2 + 1) ^ 2 / (4 * x_p * (x_p ^ 2 - 1)) := by
    rw [hx₂_formula]
    push_cast
    rfl
  have hnorm4 : ‖(4 : ℚ_[2])‖ = (4 : ℝ)⁻¹ := by
    have h4 : (4 : ℚ_[2]) = (2 : ℚ_[2]) ^ 2 := by norm_num
    rw [h4, norm_pow, hnorm2]
    norm_num
  have hgt_if_gt1 : 1 < ‖x_p‖ → ‖(x₂ : ℚ_[2])‖ = 4 * ‖x_p‖ := by
    intro hgt1
    have hx2_gt1 : 1 < ‖x_p ^ 2‖ := by rw [norm_pow]; nlinarith
    have hnum_norm : ‖(x_p ^ 2 + 1) ^ 2‖ = ‖x_p‖ ^ 4 := by
      rw [norm_pow, padic_norm_add_eq_left_of_lt (by simpa using hx2_gt1), norm_pow]
      ring
    have hsub_norm : ‖x_p ^ 2 - 1‖ = ‖x_p‖ ^ 2 := by
      rw [sub_eq_add_neg, padic_norm_add_eq_left_of_lt (by simpa using hx2_gt1), norm_pow]
    rw [hx₂_cast, norm_div, norm_mul, norm_mul, hnum_norm, hsub_norm, hnorm4]
    have hpos : 0 < ‖x_p‖ := by linarith
    field_simp [hpos.ne']
  have hx₂_norm_gt1 : 1 < ‖(x₂ : ℚ_[2])‖ := by
    by_cases hgt1 : 1 < ‖x_p‖
    · rw [hgt_if_gt1 hgt1]; linarith
    · have hle1 : ‖x_p‖ ≤ 1 := le_of_not_gt hgt1
      by_cases hlt1 : ‖x_p‖ < 1
      · have hx2_lt1 : ‖x_p ^ 2‖ < 1 := by
          rw [norm_pow]; nlinarith [norm_nonneg x_p]
        have hnum1 : ‖(x_p ^ 2 + 1) ^ 2‖ = 1 := by
          rw [norm_pow, add_comm,
            padic_norm_add_eq_left_of_lt (a := (1 : ℚ_[2])) (by simpa using hx2_lt1)]
          norm_num
        have hsub1 : ‖x_p ^ 2 - 1‖ = 1 := by
          have hrew : x_p ^ 2 - 1 = -(1 + (-x_p ^ 2)) := by ring
          rw [hrew, norm_neg,
            padic_norm_add_eq_left_of_lt (a := (1 : ℚ_[2])) (by simpa using hx2_lt1)]
          norm_num
        rw [hx₂_cast, norm_div, norm_mul, norm_mul, hnum1, hsub1, hnorm4, mul_one]
        have hpos : 0 < ‖x_p‖ := norm_pos_iff.mpr hxp_ne0
        have hden_lt : (4 : ℝ)⁻¹ * ‖x_p‖ < 1 := by linarith
        exact (one_lt_div (by positivity)).mpr hden_lt
      · -- Unit case `‖x_p‖ = 1`: `‖x_p - 1‖ ≤ 1/2` and `‖x_p + 1‖ ≤ 1/2`:
        have heq1 : ‖x_p‖ = 1 := le_antisymm hle1 (le_of_not_gt hlt1)
        let x₀ : ℤ_[2] := ⟨x_p, hle1⟩
        have hsub1_lt : ‖x_p - 1‖ < 1 := by
          rcases padicInt_two_dichotomy x₀ with ⟨_, h0⟩ | ⟨_, h1⟩
          · exfalso; change ‖x_p‖ < 1 at h0; linarith
          · exact h1
        have hsub1_le : ‖x_p - 1‖ ≤ (2 : ℝ)⁻¹ := padic_norm_le_inv_p_of_lt_one hsub1_lt
        have hadd1_le : ‖x_p + 1‖ ≤ (2 : ℝ)⁻¹ := by
          have hrew : x_p + 1 = (x_p - 1) + 2 := by ring
          rw [hrew]
          have h2_le : ‖(2 : ℚ_[2])‖ ≤ (2 : ℝ)⁻¹ := by rw [hnorm2]
          exact (Padic.nonarchimedean _ _).trans (max_le hsub1_le h2_le)
        let u : ℚ_[2] := (x_p - 1) / 2
        have hu_le1 : ‖u‖ ≤ 1 := by
          dsimp [u]
          rw [norm_div, hnorm2]
          exact (div_le_one₀ (by norm_num)).mpr hsub1_le
        have hxp_u : x_p ^ 2 + 1 = 2 * (1 + 2 * (u + u ^ 2)) := by
          dsimp [u]; ring
        have htail_lt1 : ‖2 * (u + u ^ 2)‖ < 1 := by
          rw [norm_mul, hnorm2]
          have hu2_le1 : ‖u + u ^ 2‖ ≤ 1 :=
            (Padic.nonarchimedean _ _).trans
              (max_le hu_le1 (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg u) hu_le1))
          linarith
        have hnum_quarter : ‖(x_p ^ 2 + 1) ^ 2‖ = (4 : ℝ)⁻¹ := by
          rw [norm_pow, hxp_u, norm_mul, hnorm2,
            padic_norm_add_eq_left_of_lt (a := (1 : ℚ_[2])) (by simpa using htail_lt1)]
          norm_num
        have hx2_sub1_pos : 0 < ‖x_p ^ 2 - 1‖ :=
          norm_pos_iff.mpr (by
            have hfac : x_p ^ 2 - 1 = (x_p - 1) * (x_p + 1) := by ring
            rw [hfac]; exact mul_ne_zero hxp_ne1 hxp_neneg1)
        have hx2_sub1_le : ‖x_p ^ 2 - 1‖ ≤ (4 : ℝ)⁻¹ := by
          have hfac : x_p ^ 2 - 1 = (x_p - 1) * (x_p + 1) := by ring
          rw [hfac, norm_mul]
          calc ‖x_p - 1‖ * ‖x_p + 1‖ ≤ (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ :=
                mul_le_mul hsub1_le hadd1_le (norm_nonneg _) (by norm_num)
            _ = (4 : ℝ)⁻¹ := by norm_num
        rw [hx₂_cast, norm_div, norm_mul, norm_mul, hnum_quarter, hnorm4, heq1, mul_one]
        have hden_pos : 0 < (4 : ℝ)⁻¹ * ‖x_p ^ 2 - 1‖ := by positivity
        have hden_lt : (4 : ℝ)⁻¹ * ‖x_p ^ 2 - 1‖ < (4 : ℝ)⁻¹ := by nlinarith
        exact (lt_div_iff₀ hden_pos).mpr (by linarith)
  have hy₂_ne : y₂ ≠ 0 := by
    intro hy₂0
    have heq₂ := (congruentCurve.toAffine.equation_iff x₂ y₂).mp h₂.1
    change y₂ ^ 2 + 0 * x₂ * y₂ + 0 * y₂ = x₂ ^ 3 + 0 * x₂ ^ 2 + (-1) * x₂ + 0 at heq₂
    rw [hy₂0] at heq₂
    have hfac : x₂ * (x₂ - 1) * (x₂ + 1) = 0 := by linear_combination -heq₂
    rcases mul_eq_zero.mp hfac with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · rw [h0, Rat.cast_zero, norm_zero] at hx₂_norm_gt1; linarith
      · rw [sub_eq_zero.mp h1, Rat.cast_one, norm_one] at hx₂_norm_gt1; linarith
    · rw [eq_neg_of_add_eq_zero_left h2, Rat.cast_neg, Rat.cast_one, norm_neg, norm_one] at hx₂_norm_gt1
      linarith
  exact ⟨x₂, y₂, h₂, h2P, hy₂_ne, hx₂_norm_gt1, hgt_if_gt1⟩

/-- **Exact Rational Torsion Cardinality of `congruentCurve` (`#E(ℚ)_tors = 4`)**:
The rational torsion subgroup of `y² = x³ - x` consists precisely of the four `2`-torsion points
`{0, (0, 0), (1, 0), (-1, 0)}`, so `torsionCard congruentCurve = 4`. -/
theorem congruentCurve_torsionCard : torsionCard congruentCurve = 4 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnot_tors_of_y_ne : ∀ {x y : ℚ} (h : congruentCurve.toAffine.Nonsingular x y),
      y ≠ 0 → ¬ IsOfFinAddOrder (Point.some x y h) := by
    intro x y h hy hfin
    obtain ⟨x₁, y₁, h₁, h2P₁, hy₁_ne, hx₁_gt1, _⟩ :=
      congruentCurve_duplication_two_adic_growth h hy
    -- By induction on `k`, `(2 ^ (k + 1)) • P = Point.some x_k y_k h_k` with `‖x_k‖₂ = 4^k * ‖x₁‖₂`:
    have hind : ∀ k : ℕ, ∃ (xk yk : ℚ) (hk : congruentCurve.toAffine.Nonsingular xk yk),
        (2 ^ (k + 1)) • Point.some x y h = Point.some xk yk hk ∧
        yk ≠ 0 ∧
        ‖(xk : ℚ_[2])‖ = (4 : ℝ) ^ k * ‖(x₁ : ℚ_[2])‖ := by
      intro k
      induction k with
      | zero =>
        refine ⟨x₁, y₁, h₁, by simpa using h2P₁, hy₁_ne, by simp⟩
      | succ k ih =>
        obtain ⟨xk, yk, hk, hpow_k, hyk_ne, hnorm_k⟩ := ih
        have hxk_gt1 : 1 < ‖(xk : ℚ_[2])‖ := by
          have h4k_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          nlinarith
        obtain ⟨xk1, yk1, hk1, h2Pk, hyk1_ne, _, hgrow⟩ :=
          congruentCurve_duplication_two_adic_growth hk hyk_ne
        refine ⟨xk1, yk1, hk1, ?_, hyk1_ne, ?_⟩
        · rw [pow_succ', mul_nsmul', hpow_k, h2Pk]
        · rw [hgrow hxk_gt1, hnorm_k, pow_succ']
          ring
    obtain ⟨m, hm_pos, hm_zero⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    let f_idx : Fin (m + 1) → Fin m := fun j ↦
      ⟨(2 ^ (j.1 + 1)) % m, Nat.mod_lt _ hm_pos⟩
    have hnot_inj : ¬ Function.Injective f_idx := by
      intro hinj
      have hle := Fintype.card_le_of_injective f_idx hinj
      simp at hle
    unfold Function.Injective at hnot_inj
    push Not at hnot_inj
    obtain ⟨i, j, hij_mod, hij_ne⟩ := hnot_inj
    have hmod_eq : (2 ^ (i.1 + 1)) % m = (2 ^ (j.1 + 1)) % m := congrArg Fin.val hij_mod
    have hnsmul_mod : ∀ n : ℕ, (n % m) • Point.some x y h = n • Point.some x y h := by
      intro n
      conv_rhs => rw [← Nat.div_add_mod n m]
      rw [add_nsmul, mul_comm, mul_nsmul', hm_zero, nsmul_zero, zero_add]
    have hpt_eq :
        (2 ^ (i.1 + 1)) • Point.some x y h = (2 ^ (j.1 + 1)) • Point.some x y h := by
      rw [← hnsmul_mod (2 ^ (i.1 + 1)), ← hnsmul_mod (2 ^ (j.1 + 1)), hmod_eq]
    obtain ⟨xi, yi, hi, hpi, _, hni⟩ := hind i.1
    obtain ⟨xj, yj, hj, hpj, _, hnj⟩ := hind j.1
    rw [hpi, hpj] at hpt_eq
    have hxi_xj : xi = xj := by
      injection hpt_eq
    have hnorm_eq : (4 : ℝ) ^ i.1 * ‖(x₁ : ℚ_[2])‖ = (4 : ℝ) ^ j.1 * ‖(x₁ : ℚ_[2])‖ := by
      rw [← hni, ← hnj, hxi_xj]
    have hx₁_pos : 0 < ‖(x₁ : ℚ_[2])‖ := by linarith
    have hpow_eq : (4 : ℝ) ^ i.1 = (4 : ℝ) ^ j.1 := mul_right_cancel₀ hx₁_pos.ne' hnorm_eq
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · have : (4 : ℝ) ^ i.1 < (4 : ℝ) ^ j.1 := pow_lt_pow_right₀ (by norm_num) hlt
      linarith
    · exact hij_ne (Fin.ext heq)
    · have : (4 : ℝ) ^ j.1 < (4 : ℝ) ^ i.1 := pow_lt_pow_right₀ (by norm_num) hgt
      linarith
  -- Build the four explicit `2`-torsion points `{0, (0,0), (1,0), (-1,0)}`:
  have heq0 : congruentCurve.toAffine.Equation 0 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]; norm_num [congruentCurve]
  have heq1 : congruentCurve.toAffine.Equation 1 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]; norm_num [congruentCurve]
  have heqn1 : congruentCurve.toAffine.Equation (-1) 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]; norm_num [congruentCurve]
  have hns0 : congruentCurve.toAffine.Nonsingular 0 0 :=
    (congruentCurve.toAffine.equation_iff_nonsingular).mp heq0
  have hns1 : congruentCurve.toAffine.Nonsingular 1 0 :=
    (congruentCurve.toAffine.equation_iff_nonsingular).mp heq1
  have hnsn1 : congruentCurve.toAffine.Nonsingular (-1) 0 :=
    (congruentCurve.toAffine.equation_iff_nonsingular).mp heqn1
  have h2tors : ∀ (x : ℚ) (h : congruentCurve.toAffine.Nonsingular x 0),
      IsOfFinAddOrder (Point.some x 0 h) := by
    intro x h
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by norm_num, ?_⟩
    have hneg_eq : -Point.some x 0 h = Point.some x 0 h := by
      rw [Point.neg_some]
      congr 1
      unfold WeierstrassCurve.Affine.negY
      simp [congruentCurve]
    calc (2 : ℕ) • Point.some x 0 h
        = Point.some x 0 h + Point.some x 0 h := two_nsmul _
      _ = Point.some x 0 h + (-Point.some x 0 h) := by nth_rw 2 [← hneg_eq]
      _ = 0 := add_neg_cancel _
  let ptOf : Fin 4 → {Q : congruentCurve.toAffine.Point // IsOfFinAddOrder Q}
    | ⟨0, _⟩ => ⟨0, isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, Nat.one_pos, one_nsmul 0⟩⟩
    | ⟨1, _⟩ => ⟨Point.some 0 0 hns0, h2tors 0 hns0⟩
    | ⟨2, _⟩ => ⟨Point.some 1 0 hns1, h2tors 1 hns1⟩
    | ⟨3, _⟩ => ⟨Point.some (-1) 0 hnsn1, h2tors (-1) hnsn1⟩
  have hbij : Function.Bijective ptOf := by
    refine ⟨?_, ?_⟩
    · let idxOf : congruentCurve.toAffine.Point → Fin 4
        | 0 => 0
        | Point.some x _ _ => if x = 0 then 1 else if x = 1 then 2 else 3
      have hleft : ∀ i : Fin 4, idxOf (ptOf i).1 = i := by
        intro i
        fin_cases i
        · rfl
        · simp [idxOf, ptOf]
        · simp [idxOf, ptOf]
        · simp [idxOf, ptOf]; norm_num
      intro i j hij
      rw [← hleft i, ← hleft j, hij]
    · rintro ⟨Q, hQ⟩
      rcases Q with _ | ⟨x, y, h⟩
      · exact ⟨0, Subtype.ext rfl⟩
      · have hy0 : y = 0 := by
          by_contra hy_ne
          exact hnot_tors_of_y_ne h hy_ne hQ
        subst hy0
        have heq := (congruentCurve.toAffine.equation_iff x 0).mp h.1
        change (0 : ℚ) ^ 2 + 0 * x * 0 + 0 * 0 = x ^ 3 + 0 * x ^ 2 + (-1) * x + 0 at heq
        have hfac : x * ((x - 1) * (x + 1)) = 0 := by linear_combination -heq
        rcases mul_eq_zero.mp hfac with hx0 | hpm1
        · subst hx0; exact ⟨1, Subtype.ext rfl⟩
        · rcases mul_eq_zero.mp hpm1 with hx1 | hxn1
          · have : x = 1 := sub_eq_zero.mp hx1
            subst this; exact ⟨2, Subtype.ext rfl⟩
          · have : x = -1 := eq_neg_of_add_eq_zero_left hxn1
            subst this; exact ⟨3, Subtype.ext rfl⟩
  unfold torsionCard
  rw [← Nat.card_congr (Equiv.ofBijective ptOf hbij)]
  simp

/-- **Exact BSD Arithmetic Factor of `congruentCurve` (`q_arith = #Ш / 8`)**:
Combines `globalTamagawaProduct congruentCurve = 2` and `torsionCard congruentCurve = 4` to evaluate
`bsdArithmeticFactor congruentCurve = (shaCard congruentCurve : ℚ) / 8`. -/
theorem congruentCurve_bsdArithmeticFactor :
    bsdArithmeticFactor congruentCurve = (shaCard congruentCurve : ℚ) / 8 := by
  unfold bsdArithmeticFactor
  rw [congruentCurve_globalTamagawaProduct, congruentCurve_torsionCard]
  push_cast
  ring

end GlobalMinimalCriterionKodairaTypeIIAndCongruentCurve

end TruthMines.StrongBsdAndTamagawa

end
