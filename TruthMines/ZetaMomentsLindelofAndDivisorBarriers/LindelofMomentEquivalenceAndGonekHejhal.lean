import TruthMines.ZetaMomentsLindelofAndDivisorBarriers.DirichletEtaStripBoundsAndCauchyDerivatives
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Full Two-Way Hardy–Littlewood Moment Equivalence for the Lindelöf Hypothesis, Dyadic Moment Reduction, and Gonek–Hejhal Negative Derivative-Moment Barriers

Proves unconditionally in pure-kernel Lean 4 — directly on Mathlib's `riemannZeta`,
`deriv riemannZeta`, `hardyZ`, and `intervalIntegral` — the exact equivalence between the
**Lindelöf Hypothesis** and even-moment bounds on the critical line, together with unconditional
explicit close-pair derivative bounds and **Gonek–Hejhal negative-moment obstructions**
(Hardy–Littlewood 1923; Titchmarsh §13.2; Gonek 1989; Hejhal 1989; `aimpl-zetamoments`,
`aimpl-lprime`):

1. **Lindelöf Hypothesis ↔ `hardyZ` Sub-Polynomial Growth (`lindelofHypothesis_iff_hardyZ_growth`)**:
   `LindelofHypothesis` (`‖riemannZeta (1 / 2 + t * I)‖ = O_ε(|t| ^ ε)` for `|t| ≥ 1`) is equivalent
   to `|hardyZ t| = O_ε(t ^ ε)` for `t ≥ 1`.
2. **Full Unconditional Two-Way Hardy–Littlewood (1923) Even-Moment & Dyadic-Moment Equivalences
   (`lindelofHypothesis_iff_all_even_moments`, `even_moment_halving_reduction`,
   `lindelofHypothesis_iff_dyadic_moments`)**:
   - With **zero** auxiliary derivative-growth hypotheses (discharging Lipschitz spike-width control
     unconditionally via `riemannZeta_critical_line_explicit_bound` and
     `deriv_riemannZeta_critical_line_explicit_bound`), proves:
     `LindelofHypothesis ↔ ∀ k : ℕ, 1 ≤ k → ZetaEvenMomentBound k`,
     where `ZetaEvenMomentBound k` states
     `∫ t in (1 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k) = O_ε(T ^ (1 + ε))` (`T ≥ 1`).
   - Proves Cauchy–Schwarz moment interpolation on `[1, T]`, yielding
     `ZetaEvenMomentBound (2 * k) → ZetaEvenMomentBound k` and hence the **sparse dyadic moment
     equivalence** `LindelofHypothesis ↔ ∀ m : ℕ, ZetaEvenMomentBound (2 ^ m)`.
3. **Unconditional Explicit Close-Pair `ζ'(ρ)` Bound & Gonek–Hejhal Negative-Moment Blowup Barrier
   (`hardyZ_close_zeros_unconditional_explicit_deriv_bound`,
   `gonek_hejhal_negative_moment_lower_bound`,
   `gonek_hejhal_negative_moment_close_pair_blowup`)**:
   - Eliminates the external second-derivative parameter `M₂` using
     `iterated_deriv_two_riemannZeta_critical_line_bound`, proving unconditionally for **any** two
     real zeros `γ₁ < γ₂` of `hardyZ`:
     `‖deriv riemannZeta (1 / 2 + γ₁ * I)‖ ≤ 768 * (√(1 / 4 + max |γ₁| |γ₂| ^ 2) + 1 / 4) * (γ₂ - γ₁)`.
   - Formalizes the discrete Gonek–Hejhal negative derivative moment
     `gonekHejhalNegMoment k Z = ∑_{γ ∈ Z} ‖deriv riemannZeta (1 / 2 + γ * I)‖ ^ (-(2 * k : ℤ))`,
     proves the sharp Hölder/power-mean lower bound
     `(|Z| : ℝ) ^ (2 * k + 1) ≤ (∑_{γ ∈ Z} ‖ζ'(1 / 2 + γ * I)‖) ^ (2 * k) * J_{-k}(Z)`,
     and proves the explicit single-close-pair blowup barrier showing that any close `hardyZ` pair
     `(γ₁, γ₂)` with `γ₁ ∈ Z` forces
     `(768 * (√(1 / 4 + max |γ₁| |γ₂| ^ 2) + 1 / 4) * (γ₂ - γ₁)) ^ (-(2 * k : ℤ)) ≤ J_{-k}(Z)`,
     obstructing Gonek–Hejhal's `J_{-k}(T) ≪ T (log T) ^ (k ^ 2)` conjecture whenever close pairs
     narrow faster than `(γ_2 (T (log T) ^ (k ^ 2)) ^ (1 / (2k)))⁻¹`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ZetaMomentsLindelofAndDivisorBarriers

open scoped Real Topology
open Complex Finset Filter MeasureTheory Set

/-! ## Section 1: The Lindelöf Hypothesis and `hardyZ` sub-polynomial growth -/

/-- **The Lindelöf Hypothesis** (Lindelöf 1908): for every `ε > 0`, there exists `C ≥ 0` such that
`‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ ε` for all `|t| ≥ 1`. -/
def LindelofHypothesis : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ |t| →
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ε

/-- **Critical-Line `2k`-th Moment Power-Saving Bound**:
for every `ε > 0`, `∫_{1}^{T} ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k) dt ≤ C * T ^ (1 + ε)`
for all `T ≥ 1`. -/
def ZetaEvenMomentBound (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T →
      (∫ t in (1 : ℝ)..T,
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k)) ≤ C * T ^ (1 + ε)

/-- Equivalence between `LindelofHypothesis` and one-sided `hardyZ` growth on `[1, ∞)`. -/
theorem lindelofHypothesis_iff_hardyZ_growth :
    LindelofHypothesis ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → |hardyZ t| ≤ C * t ^ ε := by
  constructor
  · intro hL ε hε
    obtain ⟨C, hC, hbd⟩ := hL ε hε
    refine ⟨C, hC, fun t ht => ?_⟩
    have hpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    rw [abs_hardyZ]
    have h1 := hbd t (by rw [abs_of_pos hpos]; exact ht)
    rwa [abs_of_pos hpos] at h1
  · intro hZ ε hε
    obtain ⟨C, hC, hbd⟩ := hZ ε hε
    refine ⟨C, hC, fun t ht => ?_⟩
    rw [← abs_hardyZ]
    rcases le_or_gt 0 t with hnn | hneg
    · rw [abs_of_nonneg hnn] at ht ⊢
      exact hbd t ht
    · have habs : |t| = -t := abs_of_neg hneg
      rw [habs] at ht ⊢
      rw [← hardyZ_neg t]
      exact hbd (-t) ht

/-! ## Section 2: Unconditional two-way Hardy–Littlewood (1923) even-moment equivalence -/

private theorem continuous_norm_zeta_critical_pow (m : ℕ) :
    Continuous (fun t : ℝ => ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ m) := by
  have hfun :
      (fun t : ℝ => ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ m) =
        fun t : ℝ => |hardyZ t| ^ m := by
    ext t; rw [abs_hardyZ]
  rw [hfun]
  exact (continuous_hardyZ.abs).pow m

private theorem hasDerivAt_ofReal_c (t : ℝ) :
    HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t := by
  rw [hasDerivAt_iff_tendsto]
  refine tendsto_const_nhds.congr fun x => ?_
  have hzero : ((x : ℂ) - (t : ℂ) - (x - t) • (1 : ℂ)) = 0 := by
    rw [Complex.real_smul, mul_one]
    push_cast
    ring
  rw [hzero, norm_zero, mul_zero]

private theorem hasDerivAt_comp_ofReal_c {F : ℂ → ℂ} {F' : ℂ} {t : ℝ}
    (hF : HasDerivAt F F' (t : ℂ)) :
    HasDerivAt (fun x : ℝ => F (x : ℂ)) F' t := by
  have h := hF.scomp t (hasDerivAt_ofReal_c t)
  rw [one_smul] at h
  exact h

private theorem sqrt_quarter_add_sq_le (t : ℝ) :
    Real.sqrt (1 / 4 + t ^ 2) ≤ |t| + 1 / 2 := by
  have hnn : 0 ≤ |t| + 1 / 2 := by positivity
  rw [← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt ?_
  have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
  have habs_nn : 0 ≤ |t| := abs_nonneg t
  nlinarith

/-- Forward Hardy–Littlewood direction: `LindelofHypothesis` implies `ZetaEvenMomentBound k`
for every `k : ℕ`. -/
theorem lindelofHypothesis_implies_even_moments
    (hL : LindelofHypothesis) (k : ℕ) :
    ZetaEvenMomentBound k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · intro ε hε
    refine ⟨1, zero_le_one, fun T hT => ?_⟩
    simp only [mul_zero, pow_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one, one_mul]
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    calc T - 1 ≤ T := by linarith
      _ = T ^ (1 : ℝ) := (Real.rpow_one T).symm
      _ ≤ T ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  · intro ε hε
    have hk_pos : (0 : ℝ) < (2 * k : ℕ) := by exact_mod_cast (Nat.mul_pos two_pos (Nat.pos_of_ne_zero hk0))
    let δ : ℝ := ε / ((2 * k : ℕ) : ℝ)
    have hδ_pos : 0 < δ := div_pos hε hk_pos
    obtain ⟨C₀, hC₀, hbd⟩ := (lindelofHypothesis_iff_hardyZ_growth.mp hL) δ hδ_pos
    refine ⟨C₀ ^ (2 * k), pow_nonneg hC₀ _, fun T hT => ?_⟩
    have hint : IntervalIntegrable
        (fun t : ℝ => ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k))
        volume 1 T :=
      (continuous_norm_zeta_critical_pow (2 * k)).intervalIntegrable 1 T
    have hconst_int : IntervalIntegrable
        (fun _ : ℝ => C₀ ^ (2 * k) * T ^ ε) volume 1 T :=
      intervalIntegrable_const
    have hpt : ∀ t ∈ Set.Icc (1 : ℝ) T,
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) ≤
          C₀ ^ (2 * k) * T ^ ε := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      have h1 : ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₀ * t ^ δ := by
        rw [← abs_hardyZ]; exact hbd t ht.1
      calc ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k)
          ≤ (C₀ * t ^ δ) ^ (2 * k) := pow_le_pow_left₀ (norm_nonneg _) h1 (2 * k)
        _ = C₀ ^ (2 * k) * (t ^ δ) ^ (2 * k) := mul_pow _ _ _
        _ = C₀ ^ (2 * k) * t ^ ε := by
            rw [← Real.rpow_natCast (t ^ δ), ← Real.rpow_mul ht_pos.le]
            have hexp : δ * ((2 * k : ℕ) : ℝ) = ε := div_mul_cancel₀ ε hk_pos.ne'
            rw [hexp]
        _ ≤ C₀ ^ (2 * k) * T ^ ε :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht_pos.le ht.2 hε.le) (pow_nonneg hC₀ _)
    have hmono := intervalIntegral.integral_mono_on hT hint hconst_int hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    calc (∫ t in (1 : ℝ)..T,
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k))
        ≤ (T - 1) * (C₀ ^ (2 * k) * T ^ ε) := hmono
      _ ≤ T * (C₀ ^ (2 * k) * T ^ ε) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = C₀ ^ (2 * k) * (T ^ (1 : ℝ) * T ^ ε) := by rw [Real.rpow_one]; ring
      _ = C₀ ^ (2 * k) * T ^ (1 + ε) := by rw [← Real.rpow_add hT_pos]

/-- Reverse Hardy–Littlewood direction: if `ZetaEvenMomentBound k` holds along any unbounded supply
of exponents (in particular if `∀ k ≥ 1, ZetaEvenMomentBound k`), then `LindelofHypothesis` holds
**unconditionally** (using our explicit Cauchy bound on `deriv riemannZeta` to rule out narrow
spikes). -/
theorem even_moments_unbounded_imply_lindelofHypothesis
    (hmom : ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ZetaEvenMomentBound k) :
    LindelofHypothesis := by
  refine lindelofHypothesis_iff_hardyZ_growth.mpr fun ε hε => ?_
  let K₀ : ℕ := ⌊(3 : ℝ) / ε⌋₊ + 1
  obtain ⟨k, hK₀_le, hmom_k⟩ := hmom K₀
  have hk_ge1 : 1 ≤ k := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hK₀_le
  have hk_gt : (3 : ℝ) / ε < (k : ℝ) := by
    have hlt : (3 : ℝ) / ε < (K₀ : ℝ) := by
      dsimp [K₀]; push_cast; exact Nat.lt_floor_add_one _
    have hkle : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hK₀_le
    linarith
  have hexp_lt : (5 / 2 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ≤ ε := by
    have hden_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hden_pos]
    have hmul : (3 : ℝ) < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk_gt
    have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    nlinarith
  obtain ⟨C_k, hC_k_nn, hC_k_bd⟩ := hmom_k (1 / 2 : ℝ) (by norm_num)
  let B_big : ℝ := 384 * (2 : ℝ) ^ (2 * k) * C_k + 1
  have hB_pos : 0 < B_big := by dsimp [B_big]; positivity
  let C_final : ℝ := max 16 (B_big ^ ((1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)))
  refine ⟨C_final, by positivity, fun t₀ ht₀ => ?_⟩
  by_cases ht₀_lt2 : t₀ < 2
  · have hlin := hardyZ_explicit_linear_bound t₀
    have hsqrt_le : Real.sqrt (1 / 4 + t₀ ^ 2) ≤ 5 / 2 := by
      calc Real.sqrt (1 / 4 + t₀ ^ 2) ≤ |t₀| + 1 / 2 := sqrt_quarter_add_sq_le t₀
        _ = t₀ + 1 / 2 := by rw [abs_of_pos (lt_of_lt_of_le zero_lt_one ht₀)]
        _ ≤ 5 / 2 := by linarith
    have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h16 : |hardyZ t₀| ≤ 16 := by
      have h1 : 2 * (Real.sqrt 2 + 1) * Real.sqrt (1 / 4 + t₀ ^ 2) ≤ 2 * (3 / 2 + 1) * (5 / 2) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) zero_le_two) hsqrt_le
          (Real.sqrt_nonneg _) (by positivity)
      linarith
    have ht_pow : (1 : ℝ) ≤ t₀ ^ ε := Real.one_le_rpow ht₀ hε.le
    have hC_ge16 : (16 : ℝ) ≤ C_final := le_max_left _ _
    calc |hardyZ t₀| ≤ 16 := h16
      _ = 16 * 1 := (mul_one _).symm
      _ ≤ C_final * t₀ ^ ε := mul_le_mul hC_ge16 ht_pow zero_le_one (by positivity)
  · have ht₀_ge2 : 2 ≤ t₀ := not_lt.mp ht₀_lt2
    have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_two ht₀_ge2
    let M : ℝ := |hardyZ t₀|
    rcases eq_or_lt_of_le (abs_nonneg (hardyZ t₀)) with hM0 | hM_pos
    · rw [← hM0]; positivity
    · change 0 < M at hM_pos
      have hM_lt_cap : M < 384 * t₀ := by
        have hlin := hardyZ_explicit_linear_bound t₀
        have hsqrt_le : Real.sqrt (1 / 4 + t₀ ^ 2) ≤ t₀ + 1 / 2 := by
          calc Real.sqrt (1 / 4 + t₀ ^ 2) ≤ |t₀| + 1 / 2 := sqrt_quarter_add_sq_le t₀
            _ = t₀ + 1 / 2 := by rw [abs_of_pos ht₀_pos]
        have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
          exact Real.sqrt_le_sqrt (by norm_num)
        have h1 : 2 * (Real.sqrt 2 + 1) * Real.sqrt (1 / 4 + t₀ ^ 2) ≤
            2 * (3 / 2 + 1) * (t₀ + 1 / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) zero_le_two) hsqrt_le
            (Real.sqrt_nonneg _) (by positivity)
        change M ≤ _ at hlin
        linarith
      let w : ℝ := M / (384 * t₀)
      have hw_pos : 0 < w := div_pos hM_pos (by positivity)
      have hw_lt1 : w < 1 := (div_lt_one (by positivity)).mpr hM_lt_cap
      have h1_le_left : 1 ≤ t₀ - w := by linarith
      let ϕ_c : ℂ → ℂ := fun z => (1 / 2 : ℂ) + z * Complex.I
      let G : ℂ → ℂ := fun z => riemannZeta (ϕ_c z)
      let g : ℝ → ℂ := fun t => G (t : ℂ)
      let g' : ℝ → ℂ := fun t => deriv riemannZeta (ϕ_c (t : ℂ)) * Complex.I
      have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
        intro t
        have hne1 : ϕ_c (t : ℂ) ≠ 1 := by
          intro h1
          have hre1 : (ϕ_c (t : ℂ)).re = 1 := by rw [h1, Complex.one_re]
          have hre2 : (ϕ_c (t : ℂ)).re = 1 / 2 := by dsimp [ϕ_c]; simp
          linarith
        have hϕ : HasDerivAt ϕ_c Complex.I (t : ℂ) := by
          have h1 : HasDerivAt (fun z : ℂ => z * Complex.I) ((1 : ℂ) * Complex.I) (t : ℂ) :=
            (hasDerivAt_id (t : ℂ)).mul_const Complex.I
          have h2 := h1.const_add (1 / 2 : ℂ)
          rw [one_mul] at h2
          exact h2
        have hζ : HasDerivAt riemannZeta (deriv riemannZeta (ϕ_c (t : ℂ))) (ϕ_c (t : ℂ)) :=
          (differentiableAt_riemannZeta hne1).hasDerivAt
        exact hasDerivAt_comp_ofReal_c (hζ.comp (t : ℂ) hϕ)
      have hg'_bd : ∀ τ ∈ Set.Icc (t₀ - w) t₀, ‖g' τ‖ ≤ 192 * t₀ := by
        intro τ hτ
        dsimp [g', ϕ_c]
        rw [norm_mul, Complex.norm_I, mul_one]
        have hca := deriv_riemannZeta_critical_line_explicit_bound τ
        have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one (le_trans h1_le_left hτ.1)
        have hsqrt_τ : Real.sqrt (1 / 4 + τ ^ 2) ≤ τ + 1 / 2 := by
          calc Real.sqrt (1 / 4 + τ ^ 2) ≤ |τ| + 1 / 2 := sqrt_quarter_add_sq_le τ
            _ = τ + 1 / 2 := by rw [abs_of_pos hτ_pos]
        have hle_t₀ : τ ≤ t₀ := hτ.2
        linarith
      have hspike_lb : ∀ u ∈ Set.Icc (t₀ - w) t₀,
          (M / 2) ^ (2 * k) ≤ ‖g u‖ ^ (2 * k) := by
        intro u hu
        have hlip : ∀ x ∈ Set.Icc u t₀, ‖g x - g u‖ ≤ (192 * t₀) * (x - u) :=
          norm_image_sub_le_of_norm_deriv_le_segment'
            (fun x _ => (hg_deriv x).hasDerivWithinAt)
            (fun x hx => hg'_bd x ⟨le_trans hu.1 hx.1, le_of_lt hx.2⟩)
        have hdiff_le : ‖g t₀ - g u‖ ≤ M / 2 := by
          have h1 := hlip t₀ ⟨hu.2, le_rfl⟩
          have hw_le : t₀ - u ≤ w := by linarith [hu.1]
          calc ‖g t₀ - g u‖ ≤ (192 * t₀) * (t₀ - u) := h1
            _ ≤ (192 * t₀) * w := mul_le_mul_of_nonneg_left hw_le (by positivity)
            _ = M / 2 := by
                dsimp [w]
                field_simp [ht₀_pos.ne']
                ring
        have hnorm_t₀ : ‖g t₀‖ = M := by
          dsimp [M, g, G, ϕ_c]
          exact (abs_hardyZ t₀).symm
        have hgu_ge : M / 2 ≤ ‖g u‖ := by
          have htri : ‖g t₀‖ ≤ ‖g t₀ - g u‖ + ‖g u‖ := by
            calc ‖g t₀‖ = ‖(g t₀ - g u) + g u‖ := by congr 1; ring
              _ ≤ ‖g t₀ - g u‖ + ‖g u‖ := norm_add_le _ _
          linarith
        exact pow_le_pow_left₀ (by positivity) hgu_ge (2 * k)
      let f_int : ℝ → ℝ := fun u => ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ (2 * k)
      have hf_cont : Continuous f_int := continuous_norm_zeta_critical_pow (2 * k)
      have hsub_int :
          w * (M / 2) ^ (2 * k) ≤ ∫ u in (t₀ - w)..t₀, f_int u := by
        have hconst : IntervalIntegrable (fun _ : ℝ => (M / 2) ^ (2 * k)) volume (t₀ - w) t₀ :=
          intervalIntegrable_const
        have hmono := intervalIntegral.integral_mono_on (by linarith : t₀ - w ≤ t₀)
          hconst (hf_cont.intervalIntegrable _ _) hspike_lb
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        have hlen : t₀ - (t₀ - w) = w := by ring
        rwa [hlen] at hmono
      have hfull_int :
          (∫ u in (t₀ - w)..t₀, f_int u) ≤ ∫ u in (1 : ℝ)..t₀, f_int u := by
        have hint1 : IntervalIntegrable f_int volume 1 (t₀ - w) :=
          hf_cont.intervalIntegrable 1 (t₀ - w)
        have hint2 : IntervalIntegrable f_int volume (t₀ - w) t₀ :=
          hf_cont.intervalIntegrable (t₀ - w) t₀
        have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
        rw [hsplit]
        have hleft_nn : 0 ≤ ∫ u in (1 : ℝ)..(t₀ - w), f_int u :=
          intervalIntegral.integral_nonneg h1_le_left (fun u _ => by dsimp [f_int]; positivity)
        linarith
      have hmom_val : (∫ u in (1 : ℝ)..t₀, f_int u) ≤ C_k * t₀ ^ (3 / 2 : ℝ) := by
        have h1 := hC_k_bd t₀ (by linarith)
        have hrew : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
        rwa [hrew] at h1
      have hcomb_le : w * (M / 2) ^ (2 * k) ≤ C_k * t₀ ^ (3 / 2 : ℝ) :=
        le_trans hsub_int (le_trans hfull_int hmom_val)
      have hM_pow : M ^ (2 * k + 1) ≤ B_big * t₀ ^ (5 / 2 : ℝ) := by
        have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * k) := by positivity
        have hden_pos : (0 : ℝ) < 384 * t₀ * (2 : ℝ) ^ (2 * k) := by positivity
        have hlhs : w * (M / 2) ^ (2 * k) = M ^ (2 * k + 1) / (384 * t₀ * (2 : ℝ) ^ (2 * k)) := by
          dsimp [w]
          rw [div_pow, pow_succ]
          field_simp [ht₀_pos.ne', h2pow_pos.ne']
        rw [hlhs, div_le_iff₀ hden_pos] at hcomb_le
        have hrhs :
            C_k * t₀ ^ (3 / 2 : ℝ) * (384 * t₀ * (2 : ℝ) ^ (2 * k)) =
              (384 * (2 : ℝ) ^ (2 * k) * C_k) * t₀ ^ (5 / 2 : ℝ) := by
          have ht_mul : t₀ ^ (3 / 2 : ℝ) * t₀ = t₀ ^ (5 / 2 : ℝ) := by
            calc t₀ ^ (3 / 2 : ℝ) * t₀ = t₀ ^ (3 / 2 : ℝ) * t₀ ^ (1 : ℝ) := by
                  rw [Real.rpow_one]
              _ = t₀ ^ (5 / 2 : ℝ) := by
                  rw [← Real.rpow_add ht₀_pos]
                  norm_num
          calc C_k * t₀ ^ (3 / 2 : ℝ) * (384 * t₀ * (2 : ℝ) ^ (2 * k))
              = (384 * (2 : ℝ) ^ (2 * k) * C_k) * (t₀ ^ (3 / 2 : ℝ) * t₀) := by ring
            _ = (384 * (2 : ℝ) ^ (2 * k) * C_k) * t₀ ^ (5 / 2 : ℝ) := by rw [ht_mul]
        rw [hrhs] at hcomb_le
        have ht52_pos : 0 < t₀ ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos ht₀_pos _
        dsimp [B_big]
        nlinarith
      let p_inv : ℝ := (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)
      have hp_inv_nn : 0 ≤ p_inv := by dsimp [p_inv]; positivity
      have hroot := Real.rpow_le_rpow (by positivity) hM_pow hp_inv_nn
      have hlhs_root : (M ^ (2 * k + 1)) ^ p_inv = M := by
        rw [← Real.rpow_natCast M, ← Real.rpow_mul hM_pos.le]
        dsimp [p_inv]
        have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [mul_one_div_cancel hne, Real.rpow_one]
      have hrhs_root :
          (B_big * t₀ ^ (5 / 2 : ℝ)) ^ p_inv =
            B_big ^ p_inv * t₀ ^ ((5 / 2 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) := by
        rw [Real.mul_rpow hB_pos.le (Real.rpow_nonneg ht₀_pos.le _),
            ← Real.rpow_mul ht₀_pos.le]
        dsimp [p_inv]
        rw [mul_one_div]
      rw [hlhs_root, hrhs_root] at hroot
      calc M ≤ B_big ^ p_inv * t₀ ^ ((5 / 2 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) := hroot
        _ ≤ B_big ^ p_inv * t₀ ^ ε :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_lt) (by positivity)
        _ ≤ C_final * t₀ ^ ε :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Full Unconditional Two-Way Hardy–Littlewood (1923) Moment Equivalence**:
`LindelofHypothesis` holds **if and only if** `ZetaEvenMomentBound k` holds for every `k ≥ 1`. -/
theorem lindelofHypothesis_iff_all_even_moments :
    LindelofHypothesis ↔ ∀ k : ℕ, 1 ≤ k → ZetaEvenMomentBound k :=
  ⟨fun hL k _ => lindelofHypothesis_implies_even_moments hL k,
   fun hall => even_moments_unbounded_imply_lindelofHypothesis fun K =>
    ⟨max K 1, le_max_left K 1, hall (max K 1) (le_max_right K 1)⟩⟩

/-! ## Section 3: Cauchy–Schwarz moment interpolation and sparse dyadic moment equivalence -/

private theorem interval_cauchy_schwarz_nonneg {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ t in a..b, f t * g t) ^ 2 ≤
      (∫ t in a..b, (f t) ^ 2) * (∫ t in a..b, (g t) ^ 2) := by
  let A : ℝ := ∫ t in a..b, (f t) ^ 2
  let B : ℝ := ∫ t in a..b, f t * g t
  let C : ℝ := ∫ t in a..b, (g t) ^ 2
  have hC_nn : 0 ≤ C :=
    intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg (g t))
  have hquad : ∀ x : ℝ, 0 ≤ A + 2 * B * x + C * x ^ 2 := by
    intro x
    have hint_f2 : IntervalIntegrable (fun t => (f t) ^ 2) volume a b :=
      (hf.pow 2).intervalIntegrable a b
    have hint_fg : IntervalIntegrable (fun t => f t * g t) volume a b :=
      (hf.mul hg).intervalIntegrable a b
    have hint_g2 : IntervalIntegrable (fun t => (g t) ^ 2) volume a b :=
      (hg.pow 2).intervalIntegrable a b
    have hnn : 0 ≤ ∫ t in a..b, (f t + x * g t) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _)
    have hexp : (fun t : ℝ => (f t + x * g t) ^ 2) =
        fun t : ℝ => (f t) ^ 2 + (2 * x) * (f t * g t) + x ^ 2 * (g t) ^ 2 := by
      ext t; ring
    rw [hexp] at hnn
    have hlin1 := intervalIntegral.integral_add
      (hint_f2.add (hint_fg.const_mul (2 * x))) (hint_g2.const_mul (x ^ 2))
    have hlin2 := intervalIntegral.integral_add hint_f2 (hint_fg.const_mul (2 * x))
    rw [hlin1, hlin2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hnn
    dsimp [A, B, C]
    linarith
  change B ^ 2 ≤ A * C
  rcases eq_or_lt_of_le hC_nn with hC0 | hC_pos
  · rw [← hC0, mul_zero]
    by_contra hB_pos
    have hB2 : 0 < B ^ 2 := not_le.mp hB_pos
    have hspec := hquad (-(A + 1) / B)
    rw [← hC0, zero_mul, add_zero] at hspec
    have hB_ne : B ≠ 0 := fun h0 => by rw [h0] at hB2; norm_num at hB2
    have hsimp : 2 * B * (-(A + 1) / B) = -2 * (A + 1) := by field_simp [hB_ne]
    rw [hsimp] at hspec
    have hA_nn : 0 ≤ A :=
      intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg (f t))
    linarith
  · have hspec := hquad (-B / C)
    have hmul := mul_le_mul_of_nonneg_right hspec hC_pos.le
    rw [zero_mul] at hmul
    have hsimp : (A + 2 * B * (-B / C) + C * (-B / C) ^ 2) * C = A * C - B ^ 2 := by
      field_simp [hC_pos.ne']
      ring
    rw [hsimp] at hmul
    linarith

/-- **Critical-Line Moment Interpolation Inequality**:
For every `k : ℕ` and `T ≥ 1`,
`(∫_1^T ‖ζ(1 / 2 + t * I)‖ ^ (2 * k) dt) ^ 2 ≤ (T - 1) * ∫_1^T ‖ζ(1 / 2 + t * I)‖ ^ (4 * k) dt`. -/
theorem zeta_even_moment_sq_le_double_moment (k : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    (∫ t in (1 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k)) ^ 2 ≤
      (T - 1) *
        (∫ t in (1 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (4 * k)) := by
  let f : ℝ → ℝ := fun _ => 1
  let g : ℝ → ℝ := fun t => ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k)
  have hcs := interval_cauchy_schwarz_nonneg hT (continuous_const : Continuous f)
    (continuous_norm_zeta_critical_pow (2 * k))
  have hfg : (fun t : ℝ => f t * g t) = g := by ext t; simp [f, g]
  have hf2 : (∫ t in (1 : ℝ)..T, (f t) ^ 2) = T - 1 := by simp [f]
  have hg2 : (fun t : ℝ => (g t) ^ 2) =
      fun t : ℝ => ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (4 * k) := by
    ext t
    dsimp [g]
    rw [← pow_mul]
    congr 1
    omega
  rwa [hfg, hf2, hg2] at hcs

/-- **Even-Moment Halving Reduction**: `ZetaEvenMomentBound (2 * k)` implies `ZetaEvenMomentBound k`. -/
theorem even_moment_halving_reduction {k : ℕ} (h2k : ZetaEvenMomentBound (2 * k)) :
    ZetaEvenMomentBound k := by
  intro ε hε
  obtain ⟨C₂, hC₂_nn, hbd⟩ := h2k (2 * ε) (by positivity)
  refine ⟨Real.sqrt (C₂ + 1), Real.sqrt_nonneg _, fun T hT => ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hcs := zeta_even_moment_sq_le_double_moment k hT
  have h4k : 4 * k = 2 * (2 * k) := by omega
  rw [h4k] at hcs
  have h2 := hbd T hT
  have hsq_le :
      (∫ t in (1 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k)) ^ 2 ≤
        (Real.sqrt (C₂ + 1) * T ^ (1 + ε)) ^ 2 := by
    have hT_sub : T - 1 ≤ T := by linarith
    have hint_nn :
        0 ≤ ∫ t in (1 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * (2 * k)) :=
      intervalIntegral.integral_nonneg hT (fun _ _ => by positivity)
    calc (∫ t in (1 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k)) ^ 2
        ≤ (T - 1) *
            (∫ t in (1 : ℝ)..T,
              ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * (2 * k))) := hcs
      _ ≤ T * (C₂ * T ^ (1 + 2 * ε)) := mul_le_mul hT_sub h2 hint_nn hT_pos.le
      _ ≤ (C₂ + 1) * (T * T ^ (1 + 2 * ε)) := by
          have : 0 ≤ T * T ^ (1 + 2 * ε) := by positivity
          nlinarith
      _ = (C₂ + 1) * T ^ (2 * (1 + ε)) := by
          congr 1
          calc T * T ^ (1 + 2 * ε) = T ^ (1 : ℝ) * T ^ (1 + 2 * ε) := by
                rw [Real.rpow_one]
            _ = T ^ (2 * (1 + ε)) := by
                rw [← Real.rpow_add hT_pos]
                congr 1
                ring
      _ = (Real.sqrt (C₂ + 1) * T ^ (1 + ε)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (T ^ (1 + ε)),
              ← Real.rpow_mul hT_pos.le]
          congr 2
          push_cast
          ring
  have hint1_nn :
      0 ≤ ∫ t in (1 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) :=
    intervalIntegral.integral_nonneg hT (fun _ _ => by positivity)
  have hrhs_nn : 0 ≤ Real.sqrt (C₂ + 1) * T ^ (1 + ε) := by positivity
  nlinarith

/-- **Sparse Dyadic Moment Equivalence for the Lindelöf Hypothesis**:
`LindelofHypothesis` holds **if and only if** `ZetaEvenMomentBound (2 ^ m)` holds along the dyadic
subsequence `2 ^ m` (`m : ℕ`). -/
theorem lindelofHypothesis_iff_dyadic_moments :
    LindelofHypothesis ↔ ∀ m : ℕ, ZetaEvenMomentBound (2 ^ m) :=
  ⟨fun hL m => lindelofHypothesis_implies_even_moments hL (2 ^ m),
   fun hdy => even_moments_unbounded_imply_lindelofHypothesis fun K =>
    ⟨2 ^ K, le_of_lt (Nat.lt_two_pow_self), hdy K⟩⟩

/-! ## Section 4: Unconditional close-pair `ζ'(ρ)` bound and Gonek–Hejhal negative-moment barrier -/

/-- **Unconditional Explicit `hardyZ` Close-Zero Derivative Bound**:
For **any** pair of distinct real zeros `γ₁ < γ₂` of Mathlib's `hardyZ` (`hardyZ γ₁ = 0`,
`hardyZ γ₂ = 0`), with **no** external second-derivative bound assumption,
`‖deriv riemannZeta (1 / 2 + γ₁ * I)‖ ≤ 768 * (√(1 / 4 + max |γ₁| |γ₂| ^ 2) + 1 / 4) * (γ₂ - γ₁)`. -/
theorem hardyZ_close_zeros_unconditional_explicit_deriv_bound
    {γ₁ γ₂ : ℝ} (hlt : γ₁ < γ₂)
    (hZ₁ : hardyZ γ₁ = 0) (hZ₂ : hardyZ γ₂ = 0) :
    ‖deriv riemannZeta ((1 / 2 : ℂ) + (γ₁ : ℂ) * Complex.I)‖ ≤
      768 * (Real.sqrt (1 / 4 + (max |γ₁| |γ₂|) ^ 2) + 1 / 4) * (γ₂ - γ₁) := by
  let M₂ : ℝ := 1536 * (Real.sqrt (1 / 4 + (max |γ₁| |γ₂|) ^ 2) + 1 / 4)
  let ϕ_c : ℂ → ℂ := fun z => (1 / 2 : ℂ) + z * Complex.I
  have hϕ_ne1 : ∀ t : ℝ, ϕ_c (t : ℂ) ≠ 1 := by
    intro t h1
    have hre1 : (ϕ_c (t : ℂ)).re = 1 := by rw [h1, Complex.one_re]
    have hre2 : (ϕ_c (t : ℂ)).re = 1 / 2 := by dsimp [ϕ_c]; simp
    linarith
  have hϕ_deriv : ∀ z : ℂ, HasDerivAt ϕ_c Complex.I z := by
    intro z
    have h1 : HasDerivAt (fun w : ℂ => w * Complex.I) ((1 : ℂ) * Complex.I) z :=
      (hasDerivAt_id z).mul_const Complex.I
    have h2 := h1.const_add (1 / 2 : ℂ)
    rw [one_mul] at h2
    exact h2
  let G : ℂ → ℂ := fun z => riemannZeta (ϕ_c z)
  let G' : ℂ → ℂ := fun z => deriv riemannZeta (ϕ_c z) * Complex.I
  let G'' : ℂ → ℂ := fun z => (deriv (deriv riemannZeta) (ϕ_c z) * Complex.I) * Complex.I
  let g' : ℝ → ℂ := fun t => G' (t : ℂ)
  let g'' : ℝ → ℂ := fun t => G'' (t : ℂ)
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (G' (t : ℂ)) (t : ℂ) := by
    intro t
    exact ((differentiableAt_riemannZeta (hϕ_ne1 t)).hasDerivAt).comp (t : ℂ) (hϕ_deriv (t : ℂ))
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g' (g'' t) t := by
    intro t
    have han : AnalyticAt ℂ riemannZeta (ϕ_c (t : ℂ)) :=
      analyticOn_riemannZeta (ϕ_c (t : ℂ)) (hϕ_ne1 t)
    have hdζ : HasDerivAt (deriv riemannZeta)
        (deriv (deriv riemannZeta) (ϕ_c (t : ℂ))) (ϕ_c (t : ℂ)) :=
      han.deriv.differentiableAt.hasDerivAt
    have hcomp : HasDerivAt ((deriv riemannZeta) ∘ ϕ_c)
        (deriv (deriv riemannZeta) (ϕ_c (t : ℂ)) * Complex.I) (t : ℂ) :=
      HasDerivAt.comp (t : ℂ) hdζ (hϕ_deriv (t : ℂ))
    exact hasDerivAt_comp_ofReal_c (hcomp.mul_const Complex.I)
  have hg''_bd : ∀ t ∈ Set.Icc γ₁ γ₂, ‖g'' t‖ ≤ M₂ := by
    intro t ht
    dsimp [g'', G'', ϕ_c, M₂]
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, mul_one]
    have hca := iterated_deriv_two_riemannZeta_critical_line_bound t
    have habs_le : |t| ≤ max |γ₁| |γ₂| := by
      rw [abs_le]
      constructor
      · have h1 : -|γ₁| ≤ γ₁ := neg_abs_le γ₁
        have h2 : |γ₁| ≤ max |γ₁| |γ₂| := le_max_left _ _
        linarith [ht.1]
      · have h1 : γ₂ ≤ |γ₂| := le_abs_self γ₂
        have h2 : |γ₂| ≤ max |γ₁| |γ₂| := le_max_right _ _
        linarith [ht.2]
    have hsq_le : t ^ 2 ≤ (max |γ₁| |γ₂|) ^ 2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg t) habs_le 2
    have hsqrt_le :
        Real.sqrt (1 / 4 + t ^ 2) ≤ Real.sqrt (1 / 4 + (max |γ₁| |γ₂|) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith
  have hg'_lip : ∀ t ∈ Set.Icc γ₁ γ₂, ‖g' t - g' γ₁‖ ≤ M₂ * (t - γ₁) :=
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t _ => (hg'_deriv t).hasDerivWithinAt)
      (fun t ht => hg''_bd t (Set.Ico_subset_Icc_self ht))
  let F_c : ℂ → ℂ := fun z => G z - G (γ₁ : ℂ) - (z - (γ₁ : ℂ)) * G' (γ₁ : ℂ)
  let f : ℝ → ℂ := fun t => F_c (t : ℂ)
  let f' : ℝ → ℂ := fun t => g' t - g' γ₁
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := by
    intro t
    have hlin : HasDerivAt (fun z : ℂ => (z - (γ₁ : ℂ)) * G' (γ₁ : ℂ))
        ((1 : ℂ) * G' (γ₁ : ℂ)) (t : ℂ) :=
      ((hasDerivAt_id (t : ℂ)).sub_const (γ₁ : ℂ)).mul_const (G' (γ₁ : ℂ))
    rw [one_mul] at hlin
    exact hasDerivAt_comp_ofReal_c (((hG_deriv t).sub_const (G (γ₁ : ℂ))).sub hlin)
  let B : ℝ → ℝ := fun t => (M₂ / 2) * (t - γ₁) ^ 2
  let B' : ℝ → ℝ := fun t => M₂ * (t - γ₁)
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (B' t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x - γ₁) 1 t := (hasDerivAt_id t).sub_const γ₁
    have h2 := (h1.pow 2).const_mul (M₂ / 2)
    refine h2.congr_deriv ?_
    dsimp [B']; ring
  have hfence : ∀ ⦃t : ℝ⦄, t ∈ Set.Icc γ₁ γ₂ → ‖f t‖ ≤ B t :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hf_deriv t).hasDerivWithinAt)
      (by simp [f, F_c, B]) hB_deriv
      (fun t ht => hg'_lip t (Set.Ico_subset_Icc_self ht))
  have hγ₂ := hfence ⟨hlt.le, le_rfl⟩
  have hg₁_0 : G (γ₁ : ℂ) = 0 := (hardyZ_eq_zero_iff γ₁).mp hZ₁
  have hg₂_0 : G (γ₂ : ℂ) = 0 := (hardyZ_eq_zero_iff γ₂).mp hZ₂
  have hΔ_pos : 0 < γ₂ - γ₁ := sub_pos.mpr hlt
  have hf_norm : ‖f γ₂‖ = (γ₂ - γ₁) * ‖deriv riemannZeta (ϕ_c (γ₁ : ℂ))‖ := by
    dsimp [f, F_c, G']
    have hcast : ((γ₂ : ℂ) - (γ₁ : ℂ)) = ((γ₂ - γ₁ : ℝ) : ℂ) := by push_cast; rfl
    rw [hg₁_0, hg₂_0, sub_self, zero_sub, hcast, norm_neg, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ_pos, Complex.norm_I, mul_one]
  rw [hf_norm] at hγ₂
  dsimp [B, M₂] at hγ₂
  have hrew :
      (1536 * (Real.sqrt (1 / 4 + (max |γ₁| |γ₂|) ^ 2) + 1 / 4) / 2) * (γ₂ - γ₁) ^ 2 =
        (768 * (Real.sqrt (1 / 4 + (max |γ₁| |γ₂|) ^ 2) + 1 / 4) * (γ₂ - γ₁)) * (γ₂ - γ₁) := by
    ring
  rw [mul_comm (γ₂ - γ₁), hrew] at hγ₂
  exact le_of_mul_le_mul_right hγ₂ hΔ_pos

/-- Discrete Gonek–Hejhal negative derivative moment of order `2k` over a finite set `Z ⊂ ℝ` of
critical-line heights: `J_{-k}(Z) = ∑_{γ ∈ Z} 1 / ‖deriv riemannZeta (1 / 2 + γ * I)‖ ^ (2 * k)`. -/
noncomputable def gonekHejhalNegMoment (k : ℕ) (Z : Finset ℝ) : ℝ :=
  ∑ γ ∈ Z, 1 / ‖deriv riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)‖ ^ (2 * k)

private theorem inv_pow_tangent_ineq :
    ∀ (m : ℕ) {u : ℝ}, 0 < u → ((m : ℝ) + 1) - (m : ℝ) * u ≤ 1 / u ^ m
  | 0, u, _ => by simp
  | m + 1, u, hu => by
      have ih := inv_pow_tangent_ineq m hu
      have hum_pos : 0 < u ^ m := pow_pos hu m
      have hum1_pos : 0 < u ^ (m + 1) := pow_pos hu (m + 1)
      have hih_mul : (((m : ℝ) + 1) - (m : ℝ) * u) * u ^ m ≤ 1 :=
        (le_div_iff₀ hum_pos).mp ih
      rw [le_div_iff₀ hum1_pos]
      have hstep :
          0 ≤ ((m : ℝ) + 1) * u ^ m * (u - 1) ^ 2 := by positivity
      have halg :
          (((m + 1 : ℕ) : ℝ) + 1 - ((m + 1 : ℕ) : ℝ) * u) * u ^ (m + 1) =
            (((m : ℝ) + 1) - (m : ℝ) * u) * u ^ m -
              ((m : ℝ) + 1) * u ^ m * (u - 1) ^ 2 := by
        push_cast
        rw [pow_succ]
        ring
      rw [halg]
      linarith

/-- **Gonek–Hejhal Negative-Moment Power-Mean Lower Bound**:
For every finite set `Z : Finset ℝ` of simple critical-line ordinates
(`∀ γ ∈ Z, deriv riemannZeta (1 / 2 + γ * I) ≠ 0`) and every `k : ℕ`,
`(|Z| : ℝ) ^ (2 * k + 1) ≤ (∑_{γ ∈ Z} ‖deriv riemannZeta (1 / 2 + γ * I)‖) ^ (2 * k) * gonekHejhalNegMoment k Z`. -/
theorem gonek_hejhal_negative_moment_lower_bound (k : ℕ) (Z : Finset ℝ)
    (hsimple : ∀ γ ∈ Z, deriv riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) ≠ 0) :
    (Z.card : ℝ) ^ (2 * k + 1) ≤
      (∑ γ ∈ Z, ‖deriv riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)‖) ^ (2 * k) *
        gonekHejhalNegMoment k Z := by
  by_cases hZ : Z.card = 0
  · rw [hZ]
    simp
    have hnn : 0 ≤ gonekHejhalNegMoment k Z :=
      Finset.sum_nonneg fun γ _ => by positivity
    positivity
  · have hcard_pos : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hZ)
    let a : ℝ → ℝ := fun γ => ‖deriv riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)‖
    have ha_pos : ∀ γ ∈ Z, 0 < a γ := fun γ hγ => norm_pos_iff.mpr (hsimple γ hγ)
    let S : ℝ := ∑ γ ∈ Z, a γ
    have hZ_ne : Z.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hZ)
    have hS_pos : 0 < S := Finset.sum_pos ha_pos hZ_ne
    let m : ℕ := 2 * k
    have hpt : ∀ γ ∈ Z,
        ((m : ℝ) + 1) - (m : ℝ) * ((Z.card : ℝ) * a γ / S) ≤
          S ^ m / ((Z.card : ℝ) ^ m * (a γ) ^ m) := by
      intro γ hγ
      have hu_pos : 0 < (Z.card : ℝ) * a γ / S := by
        have := ha_pos γ hγ; positivity
      have htan := inv_pow_tangent_ineq m hu_pos
      have hrw : 1 / ((Z.card : ℝ) * a γ / S) ^ m = S ^ m / ((Z.card : ℝ) ^ m * (a γ) ^ m) := by
        rw [div_pow, mul_pow, one_div_div]
      rwa [hrw] at htan
    have hsum_le := Finset.sum_le_sum hpt
    have hlhs :
        (∑ γ ∈ Z, (((m : ℝ) + 1) - (m : ℝ) * ((Z.card : ℝ) * a γ / S))) = (Z.card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
      have hfactor :
          (∑ x ∈ Z, (Z.card : ℝ) * a x / S) = ((Z.card : ℝ) / S) * S := by
        dsimp [S]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
      rw [hfactor, div_mul_cancel₀ _ hS_pos.ne']
      ring
    have hrhs :
        (∑ γ ∈ Z, S ^ m / ((Z.card : ℝ) ^ m * (a γ) ^ m)) =
          (S ^ m / (Z.card : ℝ) ^ m) * gonekHejhalNegMoment k Z := by
      unfold gonekHejhalNegMoment
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      dsimp [a, m]
      ring
    rw [hlhs, hrhs] at hsum_le
    have hcm_pos : (0 : ℝ) < (Z.card : ℝ) ^ m := pow_pos hcard_pos m
    have hmul := mul_le_mul_of_nonneg_left hsum_le hcm_pos.le
    have hlhs2 : (Z.card : ℝ) ^ m * (Z.card : ℝ) = (Z.card : ℝ) ^ (2 * k + 1) := by
      dsimp [m]; rw [pow_succ]
    have hrhs2 :
        (Z.card : ℝ) ^ m * ((S ^ m / (Z.card : ℝ) ^ m) * gonekHejhalNegMoment k Z) =
          S ^ (2 * k) * gonekHejhalNegMoment k Z := by
      dsimp [m]
      field_simp [hcm_pos.ne']
    rwa [hlhs2, hrhs2] at hmul

/-- **Single Close-Pair Blowup Barrier for Gonek–Hejhal Negative Moments**:
If a finite set `Z : Finset ℝ` of critical-line zeros contains the left endpoint `γ₁ ∈ Z` of a
simple `hardyZ` zero pair `γ₁ < γ₂` (`hardyZ γ₁ = 0`, `hardyZ γ₂ = 0`,
`deriv riemannZeta (1 / 2 + γ₁ * I) ≠ 0`), then unconditionally
`1 / (768 * (√(1 / 4 + max |γ₁| |γ₂| ^ 2) + 1 / 4) * (γ₂ - γ₁)) ^ (2 * k) ≤ gonekHejhalNegMoment k Z`. -/
theorem gonek_hejhal_negative_moment_close_pair_blowup (k : ℕ) {Z : Finset ℝ}
    {γ₁ γ₂ : ℝ} (hmem : γ₁ ∈ Z) (hlt : γ₁ < γ₂)
    (hZ₁ : hardyZ γ₁ = 0) (hZ₂ : hardyZ γ₂ = 0)
    (hsimple₁ : deriv riemannZeta ((1 / 2 : ℂ) + (γ₁ : ℂ) * Complex.I) ≠ 0) :
    1 / (768 * (Real.sqrt (1 / 4 + (max |γ₁| |γ₂|) ^ 2) + 1 / 4) * (γ₂ - γ₁)) ^ (2 * k) ≤
      gonekHejhalNegMoment k Z := by
  have hd_pos : 0 < ‖deriv riemannZeta ((1 / 2 : ℂ) + (γ₁ : ℂ) * Complex.I)‖ :=
    norm_pos_iff.mpr hsimple₁
  have hd_ub := hardyZ_close_zeros_unconditional_explicit_deriv_bound hlt hZ₁ hZ₂
  have hsingle :
      1 / ‖deriv riemannZeta ((1 / 2 : ℂ) + (γ₁ : ℂ) * Complex.I)‖ ^ (2 * k) ≤
        gonekHejhalNegMoment k Z := by
    unfold gonekHejhalNegMoment
    exact Finset.single_le_sum
      (f := fun γ : ℝ => 1 / ‖deriv riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)‖ ^ (2 * k))
      (fun γ _ => by positivity) hmem
  rcases eq_or_ne k 0 with rfl | hk0
  · simp at hsingle ⊢
    exact hsingle
  · have hpow_pos : 0 < ‖deriv riemannZeta ((1 / 2 : ℂ) + (γ₁ : ℂ) * Complex.I)‖ ^ (2 * k) :=
      pow_pos hd_pos (2 * k)
    have hpow_le :
        ‖deriv riemannZeta ((1 / 2 : ℂ) + (γ₁ : ℂ) * Complex.I)‖ ^ (2 * k) ≤
          (768 * (Real.sqrt (1 / 4 + (max |γ₁| |γ₂|) ^ 2) + 1 / 4) * (γ₂ - γ₁)) ^ (2 * k) :=
      pow_le_pow_left₀ hd_pos.le hd_ub (2 * k)
    exact le_trans (div_le_div_of_nonneg_left zero_le_one hpow_pos hpow_le) hsingle

end TruthMines.ZetaMomentsLindelofAndDivisorBarriers
