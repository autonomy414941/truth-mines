import TruthMines.NumberFieldSubexponentialAbc.Questions
import TruthMines.AbcSingleCenterPadeBarrier.TrackedGenerators

/-!
# Log-Valuation Baselines and Pure `W / log W` Dyadic Shell Budgets

Establishes the unconditional sub-exponential log-valuation baseline, strict non-weakening under
`NumberFieldAbcConjecture`, and the pure `W / log W` dyadic scale, shell-radius, and Adelic–Step-7
contradiction lemmas.
-/

set_option autoImplicit false

namespace TruthMines.AbcSingleCenterPadeBarrier

open scoped Classical Finset BigOperators NumberField
open TruthMines.NumberFieldSubexponentialAbc

/-- **Unconditional Sub-Exponential Log-Valuation Baseline**:
Over every algebraic number field `K`, `number_field_abc_subexponential_quantitative` and the
elementary prime-ideal count bound `card_finset_finitePlace_le` unconditionally yield
`abcLogValuationSum hx0 hx1 ≤ C_uncond * (W ^ 2 * Real.log (Real.log W) / (Real.log W) ^ 2)`
for `W = max (logarithmicRadical x) 16`. -/
theorem unconditional_abcLogValuationSum_le (K : Type*) [Field K] [NumberField K] :
    ∃ C_uncond : ℝ, 0 < C_uncond ∧
      ∀ (x : K) (hx0 : x ≠ 0) (hx1 : x ≠ 1),
        let W := max (logarithmicRadical x) 16
        abcLogValuationSum hx0 hx1 ≤
          C_uncond * (W ^ 2 * Real.log (Real.log W) / (Real.log W) ^ 2) := by
  obtain ⟨C_sub, hC_sub_pos, hsub⟩ := number_field_abc_subexponential_quantitative K
  set n_K : ℝ := (Module.finrank ℚ K : ℝ)
  have hn_pos : 0 < n_K := finrank_rat_cast_pos K
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let B_const : ℝ := Real.posLog ((4 / Real.log 2) * n_K) + 2
  let C_uncond : ℝ := 3 * n_K * (C_sub + B_const)
  have hCu_pos : 0 < C_uncond := by
    dsimp only [C_uncond, B_const]
    have : 0 ≤ Real.posLog ((4 / Real.log 2) * n_K) := Real.posLog_nonneg
    positivity
  refine ⟨C_uncond, hCu_pos, ?_⟩
  intro x hx0 hx1 W
  have hW_ge16 : 16 ≤ W := le_max_right _ _
  have hW_rad : logarithmicRadical x ≤ W := le_max_left _ _
  have hΨ_ge2 : 2 ≤ W * Real.log (Real.log W) / Real.log W :=
    two_le_W_mul_log_log_div_log hW_ge16
  have hlogW_pos : 0 < Real.log W := Real.log_pos (by linarith)
  set y : K := abcInvolution x
  have hy0 : y ≠ 0 := abcInvolution_ne_zero hx0 hx1
  -- 1. Bound #abcFinSupport ≤ 3 * n_K * W / log W
  have hsum_logN :
      ∑ v ∈ abcFinSupport x hx0 hx1, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
        n_K * W := by
    rw [← finrank_mul_logarithmicRadical_eq hx0 hx1]
    exact mul_le_mul_of_nonneg_left hW_rad hn_pos.le
  have hcard_le :
      ((abcFinSupport x hx0 hx1).card : ℝ) ≤ 3 * n_K * W / Real.log W :=
    card_finset_finitePlace_le (abcFinSupport x hx0 hx1) hW_ge16 hsum_logN
  -- 2. Pointwise bound posLog (finitePlaceOrdAbs v y) ≤ (C_sub + B_const) * (W * log (log W) / log W)
  have hpt :
      ∀ v ∈ abcFinSupport x hx0 hx1,
        Real.posLog (finitePlaceOrdAbs v y) ≤
          (C_sub + B_const) * (W * Real.log (Real.log W) / Real.log W) := by
    intro v _
    have hord_le : finitePlaceOrdAbs v y ≤ (2 / Real.log 2) * Height.logHeight₁ y := by
      have hsingle : finitePlaceOrdAbs v y ≤ ∑ u ∈ ({v} : Finset _), finitePlaceOrdAbs u y := by
        simp
      exact hsingle.trans (sum_finitePlaceOrdAbs_le {v} hy0)
    have hHy_le :
        Height.logHeight₁ y ≤ n_K * (absoluteLogHeight x + 1) := by
      have h1 := logHeight₁_abcInvolution_le hx0
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        rw [Real.log_le_iff_le_exp zero_lt_two]
        linarith [Real.add_one_le_exp (1 : ℝ)]
      have hHx_eq : Height.logHeight₁ x = n_K * absoluteLogHeight x := by
        unfold absoluteLogHeight
        exact (mul_div_cancel₀ _ hn_pos.ne').symm
      nlinarith
    have habs_le :
        absoluteLogHeight x + 1 ≤
          2 * Real.exp (Real.posLog (absoluteLogHeight x)) := by
      have h1 := self_le_exp_posLog (absoluteLogHeight x)
      have h2 : (1 : ℝ) ≤ Real.exp (Real.posLog (absoluteLogHeight x)) :=
        Real.one_le_exp Real.posLog_nonneg
      linarith
    have hord_exp :
        max 1 (finitePlaceOrdAbs v y) ≤
          max 1 ((4 / Real.log 2) * n_K) *
            Real.exp (Real.posLog (absoluteLogHeight x)) := by
      have hexp_ge1 : 1 ≤ Real.exp (Real.posLog (absoluteLogHeight x)) :=
        Real.one_le_exp Real.posLog_nonneg
      refine max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hexp_ge1) ?_
      have hcomb :
          finitePlaceOrdAbs v y ≤
            ((4 / Real.log 2) * n_K) * Real.exp (Real.posLog (absoluteLogHeight x)) := by
        have h2n : (2 / Real.log 2) * (n_K * (2 * Real.exp (Real.posLog (absoluteLogHeight x)))) =
            ((4 / Real.log 2) * n_K) * Real.exp (Real.posLog (absoluteLogHeight x)) := by ring
        have hm1 : (2 / Real.log 2) * Height.logHeight₁ y ≤
            (2 / Real.log 2) * (n_K * (absoluteLogHeight x + 1)) :=
          mul_le_mul_of_nonneg_left hHy_le (by positivity)
        have hm2 : (2 / Real.log 2) * (n_K * (absoluteLogHeight x + 1)) ≤
            (2 / Real.log 2) * (n_K * (2 * Real.exp (Real.posLog (absoluteLogHeight x)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habs_le hn_pos.le) (by positivity)
        exact hord_le.trans (hm1.trans (hm2.trans_eq h2n))
      exact hcomb.trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.exp_pos _).le)
    have hlog := Real.log_le_log (lt_max_of_lt_left zero_lt_one) hord_exp
    have h4n_nn : 0 ≤ (4 / Real.log 2) * n_K :=
      mul_nonneg (div_nonneg (by norm_num) hlog2_pos.le) hn_pos.le
    rw [Real.log_mul (lt_max_of_lt_left zero_lt_one).ne' (Real.exp_pos _).ne',
      Real.log_exp, ← Real.posLog_eq_log_max_one (finitePlaceOrdAbs_nonneg v y),
      ← Real.posLog_eq_log_max_one h4n_nn] at hlog
    have hq := hsub x hx0 hx1
    dsimp only at hq
    have hB_le :
        Real.posLog ((4 / Real.log 2) * n_K) ≤
          B_const * (W * Real.log (Real.log W) / Real.log W) := by
      dsimp only [B_const]
      have : 0 ≤ Real.posLog ((4 / Real.log 2) * n_K) := Real.posLog_nonneg
      nlinarith
    linarith
  -- 3. Sum over abcFinSupport x hx0 hx1
  unfold abcLogValuationSum
  calc
    ∑ v ∈ abcFinSupport x hx0 hx1, Real.posLog (finitePlaceOrdAbs v y)
      ≤ ∑ _v ∈ abcFinSupport x hx0 hx1,
          (C_sub + B_const) * (W * Real.log (Real.log W) / Real.log W) :=
        Finset.sum_le_sum hpt
    _ = ((abcFinSupport x hx0 hx1).card : ℝ) *
          ((C_sub + B_const) * (W * Real.log (Real.log W) / Real.log W)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * n_K * W / Real.log W) *
          ((C_sub + B_const) * (W * Real.log (Real.log W) / Real.log W)) := by
        refine mul_le_mul_of_nonneg_right hcard_le ?_
        have : 0 ≤ B_const := by
          dsimp only [B_const]
          linarith [Real.posLog_nonneg (x := (4 / Real.log 2) * n_K)]
        positivity
    _ = C_uncond * (W ^ 2 * Real.log (Real.log W) / (Real.log W) ^ 2) := by
        dsimp only [C_uncond]
        field_simp [hlogW_pos.ne']

/-- **Strict Non-Weakening Verification (`NumberFieldAbcConjecture → O_K(W)` Log-Valuation Growth)**:
If `NumberFieldAbcConjecture` holds, then for every algebraic number field `K`, there exists
`κ_K > 0` such that `abcLogValuationSum hx0 hx1 ≤ κ_K * max (logarithmicRadical x) 16` for all
`x ∈ K \ {0, 1}`. -/
theorem abcConjecture_implies_linear_abcLogValuationSum
    (habc : NumberFieldAbcConjecture) (K : Type) [Field K] [NumberField K] :
    ∃ κ_K : ℝ, 0 < κ_K ∧
      ∀ (x : K) (hx0 : x ≠ 0) (hx1 : x ≠ 1),
        abcLogValuationSum hx0 hx1 ≤ κ_K * max (logarithmicRadical x) 16 := by
  obtain ⟨C₁, hC₁_pos, hlin⟩ := habc K 1 zero_lt_one
  set n_K : ℝ := (Module.finrank ℚ K : ℝ)
  have hn_pos : 0 < n_K := finrank_rat_cast_pos K
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let κ_K : ℝ := (2 / Real.log 2) * n_K * (3 + C₁)
  have hκ_pos : 0 < κ_K := by dsimp only [κ_K]; positivity
  refine ⟨κ_K, hκ_pos, ?_⟩
  intro x hx0 hx1
  set W : ℝ := max (logarithmicRadical x) 16
  have hW_ge16 : 16 ≤ W := le_max_right _ _
  have hW_rad : logarithmicRadical x ≤ W := le_max_left _ _
  set y : K := abcInvolution x
  have hy0 : y ≠ 0 := abcInvolution_ne_zero hx0 hx1
  have hposLog_le_self : ∀ u : ℝ, 0 ≤ u → Real.posLog u ≤ u := by
    intro u hu
    rw [Real.posLog_eq_log_max_one hu]
    rcases le_or_gt u 1 with h1 | h1
    · rw [max_eq_left h1, Real.log_one]
      exact hu
    · rw [max_eq_right h1.le]
      have h := Real.log_le_sub_one_of_pos (zero_lt_one.trans h1)
      linarith
  have hsum_le :
      abcLogValuationSum hx0 hx1 ≤ (2 / Real.log 2) * Height.logHeight₁ y := by
    unfold abcLogValuationSum
    calc
      ∑ v ∈ abcFinSupport x hx0 hx1, Real.posLog (finitePlaceOrdAbs v y)
        ≤ ∑ v ∈ abcFinSupport x hx0 hx1, finitePlaceOrdAbs v y :=
          Finset.sum_le_sum fun v _ => hposLog_le_self _ (finitePlaceOrdAbs_nonneg v y)
      _ ≤ (2 / Real.log 2) * Height.logHeight₁ y :=
          sum_finitePlaceOrdAbs_le (abcFinSupport x hx0 hx1) hy0
  have hHy_le : Height.logHeight₁ y ≤ n_K * ((3 + C₁) * W) := by
    have h1 := logHeight₁_abcInvolution_le hx0
    have h2 := hlin x hx0 hx1
    have hHx : Height.logHeight₁ x = n_K * absoluteLogHeight x := by
      unfold absoluteLogHeight
      exact (mul_div_cancel₀ _ hn_pos.ne').symm
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp zero_lt_two]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have habs_W : absoluteLogHeight x + Real.log 2 ≤ (3 + C₁) * W := by
      nlinarith
    have hm := mul_le_mul_of_nonneg_left habs_W hn_pos.le
    linarith
  calc
    abcLogValuationSum hx0 hx1
      ≤ (2 / Real.log 2) * Height.logHeight₁ y := hsum_le
    _ ≤ (2 / Real.log 2) * (n_K * ((3 + C₁) * W)) :=
        mul_le_mul_of_nonneg_left hHy_le (by positivity)
    _ = κ_K * W := by dsimp only [κ_K]; ring


/-! ## Section 4: Sub-Quadratic Log-Valuation Reduction for `NumberFieldAbcLogDenominatorQuestion` -/

/-- Exponent coefficient `C_star_sparse(K) = abcStarC K + 10` dominating all denominator factors
at pure `W / Real.log W` scale under the restricted shift window `J = Nat.sqrt A / (4 * m)`. -/
noncomputable def sparseStarC (K : Type*) [Field K] [NumberField K] : ℝ :=
  abcStarC K + 10

/-- Explicit pure `W / Real.log W` exponent constant `sparseMainExpC K κ` incorporating the
self-boosting Markov threshold `16 * κ + 4 * torsionCard K`. -/
noncomputable def sparseMainExpC (K : Type*) [Field K] [NumberField K] (κ : ℝ) : ℝ :=
  4 * sparseStarC K + 20000 * abcScaleC1 K + 20 * genConstantW K +
    16 * κ + 4 * (torsionCard K : ℝ)

/-- For every `W ≥ 16`, `4 ≤ W / Real.log W`. -/
lemma four_le_W_div_log {W : ℝ} (hW : 16 ≤ W) : 4 ≤ W / Real.log W := by
  have hW1 : 1 ≤ W := by linarith
  have hW_pos : 0 < W := by linarith
  have hlogW_pos : 0 < Real.log W := Real.log_pos (by linarith)
  rw [le_div_iff₀ hlogW_pos]
  have h1 : Real.log W ≤ Real.sqrt W := log_le_sqrt_of_one_le hW1
  have h2 : (4 : ℝ) ≤ Real.sqrt W := by
    have h16 : Real.sqrt 16 ≤ Real.sqrt W := Real.sqrt_le_sqrt hW
    have hs16 : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [hs16] at h16
  calc
    4 * Real.log W ≤ Real.sqrt W * Real.sqrt W :=
      mul_le_mul h2 h1 hlogW_pos.le (Real.sqrt_nonneg W)
    _ = W := Real.mul_self_sqrt hW_pos.le

/-- Elementary fourth-root logarithm identity `Real.log (Real.sqrt (Real.sqrt u)) = (1 / 4) * Real.log u`
for `0 < u` (avoiding `Real.rpow`). -/
lemma log_sqrt_sqrt {u : ℝ} (hu : 0 < u) :
    Real.log (Real.sqrt (Real.sqrt u)) = (1 / 4) * Real.log u := by
  have hs1 : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hs2 : 0 < Real.sqrt (Real.sqrt u) := Real.sqrt_pos.mpr hs1
  have h1 : Real.log u = 2 * Real.log (Real.sqrt u) := by
    have hsq : u = Real.sqrt u * Real.sqrt u := (Real.mul_self_sqrt hu.le).symm
    nth_rw 1 [hsq]
    rw [Real.log_mul hs1.ne' hs1.ne']
    ring
  have h2 : Real.log (Real.sqrt u) = 2 * Real.log (Real.sqrt (Real.sqrt u)) := by
    have hsq : Real.sqrt u = Real.sqrt (Real.sqrt u) * Real.sqrt (Real.sqrt u) :=
      (Real.mul_self_sqrt hs1.le).symm
    nth_rw 1 [hsq]
    rw [Real.log_mul hs2.ne' hs2.ne']
    ring
  linarith

/-- Elementary fourth-root upper bound `Real.log u ≤ 2 * Real.sqrt (Real.sqrt u)` for `1 ≤ u`. -/
lemma log_le_two_mul_sqrt_sqrt {u : ℝ} (hu : 1 ≤ u) :
    Real.log u ≤ 2 * Real.sqrt (Real.sqrt u) := by
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  have hs1_ge1 : 1 ≤ Real.sqrt u := Real.one_le_sqrt.mpr hu
  have hs1_pos : 0 < Real.sqrt u := zero_lt_one.trans_le hs1_ge1
  have h1 : Real.log (Real.sqrt u) ≤ Real.sqrt (Real.sqrt u) :=
    log_le_sqrt_of_one_le hs1_ge1
  have h2 : Real.log u = 2 * Real.log (Real.sqrt u) := by
    have hsq : u = Real.sqrt u * Real.sqrt u := (Real.mul_self_sqrt hu_pos.le).symm
    nth_rw 1 [hsq]
    rw [Real.log_mul hs1_pos.ne' hs1_pos.ne']
    ring
  linarith

lemma sparse_W_scale_bounds {K : Type*} [Field K] [NumberField K]
    {W : ℝ} (hWK_le : abcRadFloor K ≤ W) :
    0 < W ∧
    16 ≤ W ∧
    1 ≤ W ∧
    abcLogFloor K ≤ Real.log W ∧
    64 ≤ Real.log W ∧
    1 ≤ Real.log (Real.log W) ∧
    Real.log W ≤ W / Real.log W ∧
    64 ≤ W / Real.log W ∧
    W ≤ Real.exp (W / Real.log W) := by
  have hLK_ge64 : 64 ≤ abcLogFloor K := (abcLogFloor_bounds K).1
  have hW_pos : 0 < W := (Real.exp_pos (abcLogFloor K)).trans_le hWK_le
  have hlogW_ge_LK : abcLogFloor K ≤ Real.log W := by
    have h := Real.log_le_log (Real.exp_pos (abcLogFloor K)) hWK_le
    rwa [Real.log_exp] at h
  have hlogW_ge64 : 64 ≤ Real.log W := hLK_ge64.trans hlogW_ge_LK
  have hW_ge16 : 16 ≤ W := by
    have h16_le_exp64 : (16 : ℝ) ≤ Real.exp 64 := by
      have h2_le : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_lt_exp (one_ne_zero); linarith
      calc
        (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2_le 4
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp 64 := Real.exp_le_exp.mpr (by norm_num)
    exact (h16_le_exp64.trans (Real.exp_le_exp.mpr hLK_ge64)).trans hWK_le
  have hW1 : 1 ≤ W := by linarith only [hW_ge16]
  have hloglogW_ge1 : 1 ≤ Real.log (Real.log W) := by
    rw [Real.le_log_iff_exp_le (by linarith only [hlogW_ge64])]
    have hexp1_le4 : Real.exp 1 ≤ 4 := by
      have h2 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      rw [h2]
      nlinarith only [exp_half_le_two, Real.exp_pos (1 / 2 : ℝ)]
    linarith only [hlogW_ge64, hexp1_le4]
  have hlogW_le_div : Real.log W ≤ W / Real.log W := by
    rw [le_div_iff₀ (by linarith only [hlogW_ge64])]
    have h1 := log_le_sqrt_of_one_le hW1
    calc
      Real.log W * Real.log W ≤ Real.sqrt W * Real.sqrt W :=
        mul_self_le_mul_self (by linarith only [hlogW_ge64]) h1
      _ = W := Real.mul_self_sqrt hW_pos.le
  have hΦ_ge64 : 64 ≤ W / Real.log W := hlogW_ge64.trans hlogW_le_div
  have hW_le_expΦ : W ≤ Real.exp (W / Real.log W) :=
    calc
      W = Real.exp (Real.log W) := (Real.exp_log hW_pos).symm
      _ ≤ Real.exp (W / Real.log W) := Real.exp_le_exp.mpr hlogW_le_div
  exact ⟨hW_pos, hW_ge16, hW1, hlogW_ge_LK, hlogW_ge64, hloglogW_ge1,
    hlogW_le_div, hΦ_ge64, hW_le_expΦ⟩

noncomputable def sparseShellBoxRadius (K : Type*) [Field K] [NumberField K]
    (W G_tot : ℝ) : ℕ :=
  Nat.floor (Real.exp ((G_tot - abcNetC K * W / Real.log W) / (Module.finrank ℚ K : ℝ)) /
    shellArchFactor K)

lemma sparse_shell_box_budget_bounds {K : Type*} [Field K] [NumberField K]
    {W G_tot : ℝ} (hWK_le : abcRadFloor K ≤ W)
    (hG_lo_X0 :
      abcScaleC1 K * W - (Module.finrank ℚ K : ℝ) * W -
        (Module.finrank ℚ K : ℝ) * Real.log (8 * (fieldExponent K : ℝ)) ≤ G_tot) :
    1 ≤ sparseShellBoxRadius K W G_tot ∧
    1 ≤ shellArchFactor K * (sparseShellBoxRadius K W G_tot : ℝ) ∧
    abcNetC K * W / Real.log W ≤
      G_tot - (Module.finrank ℚ K : ℝ) *
        Real.log (shellArchFactor K * (sparseShellBoxRadius K W G_tot : ℝ)) ∧
    (Module.finrank ℚ K : ℝ) *
      Real.log (2 * (shellArchFactor K * (sparseShellBoxRadius K W G_tot : ℝ))) < G_tot ∧
    Real.exp (G_tot - abcNetC K * W / Real.log W) ≤
      (2 * shellArchFactor K) ^ (Module.finrank ℚ K) *
        (sparseShellBoxRadius K W G_tot : ℝ) ^ (Module.finrank ℚ K) := by
  obtain ⟨hW_pos, hW_ge16, hW1, hlogW_ge_LK, hlogW_ge64, _, _, _, _⟩ :=
    sparse_W_scale_bounds hWK_le
  let n : ℕ := Module.finrank ℚ K
  let n_K : ℝ := (n : ℝ)
  let B_0 : ℝ := shellArchFactor K
  let C_net : ℝ := abcNetC K
  let G_net : ℝ := C_net * W / Real.log W
  let R_real : ℝ := Real.exp ((G_tot - G_net) / n_K) / B_0
  let R_box : ℕ := sparseShellBoxRadius K W G_tot
  let B_arch : ℝ := B_0 * (R_box : ℝ)
  have hn_ge1 : (1 : ℝ) ≤ n_K := Nat.one_le_cast.mpr (finrank_rat_pos K)
  have hn_rpos : 0 < n_K := by linarith only [hn_ge1]
  have hB0_ge4 : 4 ≤ B_0 := shellArchFactor_ge_four K
  have hB0_pos : 0 < B_0 := by linarith only [hB0_ge4]
  have hCW_ge1 : 1 ≤ genConstantW K := one_le_genConstantW K
  have hCH_ge1 : 1 ≤ genConstantH K := one_le_genConstantH K
  have hC1_ge4 : 4 ≤ abcScaleC1 K := by
    have hd : abcScaleC1 K = 4 * n_K := rfl
    linarith only [hd, hn_ge1]
  have hCnet_ge : 128 * n_K ≤ C_net := by
    have hd : C_net = 2048 * genConstantH K * abcScaleC1 K +
        64 * abcScaleC1 K + 128 * genConstantW K + 128 * n_K := rfl
    nlinarith only [hd, hCH_ge1, hC1_ge4, hCW_ge1, hn_ge1]
  have hCnet_pos : 0 < C_net := by linarith only [hCnet_ge, hn_rpos]
  have hlogW_le_W : Real.log W ≤ W := by
    have hsq := log_le_sqrt_of_one_le hW1
    have hsr : Real.sqrt W ≤ W := by
      have hm : 1 * Real.sqrt W ≤ Real.sqrt W * Real.sqrt W :=
        mul_le_mul_of_nonneg_right
          (by have := Real.sqrt_le_sqrt hW1; rwa [Real.sqrt_one] at this)
          (Real.sqrt_nonneg W)
      rwa [one_mul, Real.mul_self_sqrt hW_pos.le] at hm
    exact hsq.trans hsr
  have hlog8M_le_W : Real.log (8 * (fieldExponent K : ℝ)) ≤ W :=
    ((abcLogFloor_bounds K).2.2.1.trans hlogW_ge_LK).trans hlogW_le_W
  have hG_ge_2nW : 2 * n_K * W ≤ G_tot := by
    have hd1 : abcScaleC1 K = 4 * n_K := rfl
    have h1 : n_K * Real.log (8 * (fieldExponent K : ℝ)) ≤ n_K * W :=
      mul_le_mul_of_nonneg_left hlog8M_le_W hn_rpos.le
    have hG_lo' : 4 * n_K * W - n_K * W - n_K * Real.log (8 * (fieldExponent K : ℝ)) ≤ G_tot := by
      rwa [← hd1]
    linarith only [hG_lo', h1]
  have hGnet_le_nW : G_net ≤ n_K * W := by
    have h1 : C_net / n_K ≤ Real.log W := (abcLogFloor_bounds K).2.1.trans hlogW_ge_LK
    dsimp only [G_net]
    rw [div_le_iff₀ (by linarith only [hlogW_ge64])]
    have hm := (div_le_iff₀ hn_rpos).mp h1
    have hm2 := mul_le_mul_of_nonneg_right hm hW_pos.le
    linarith only [hm2]
  have hGnet_gt_nlog2 : n_K * Real.log 2 < G_net := by
    have h4 : (4 : ℝ) ≤ W / Real.log W := four_le_W_div_log hW_ge16
    have hgn : 128 * n_K * 4 ≤ G_net := by
      dsimp only [G_net]
      rw [mul_div_assoc]
      exact mul_le_mul hCnet_ge h4 (by norm_num) hCnet_pos.le
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hnl : n_K * Real.log 2 ≤ n_K := by
      simpa using mul_le_mul_of_nonneg_left hlog2_le1 hn_rpos.le
    linarith only [hgn, hnl, hn_rpos]
  have hR_real_ge2 : 2 ≤ R_real := by
    dsimp only [R_real]
    rw [le_div_iff₀ hB0_pos]
    have hlog2B0 : Real.log (2 * B_0) ≤ (G_tot - G_net) / n_K := by
      have h1 : Real.log (2 * B_0) ≤ abcLogFloor K := (abcLogFloor_bounds K).2.2.2
      have h2 : abcLogFloor K ≤ W := hlogW_ge_LK.trans hlogW_le_W
      have h3 : W ≤ (G_tot - G_net) / n_K := by
        rw [le_div_iff₀ hn_rpos]
        linarith only [hG_ge_2nW, hGnet_le_nW]
      exact (h1.trans h2).trans h3
    have hexp := Real.exp_le_exp.mpr hlog2B0
    rwa [Real.exp_log (mul_pos (by norm_num) hB0_pos)] at hexp
  have hR_ge2 : 2 ≤ R_box := Nat.le_floor hR_real_ge2
  have hR_ge1 : 1 ≤ R_box := by omega
  have hR_le : (R_box : ℝ) ≤ R_real :=
    Nat.floor_le (div_nonneg (Real.exp_pos _).le hB0_pos.le)
  have hR_ge_half : R_real / 2 ≤ (R_box : ℝ) := by
    have hlt : R_real < (R_box : ℝ) + 1 := Nat.lt_floor_add_one R_real
    linarith only [hlt, hR_real_ge2]
  have hB_ge4 : 4 ≤ B_arch := by
    have hR1 : (1 : ℝ) ≤ (R_box : ℝ) := Nat.one_le_cast.mpr hR_ge1
    dsimp only [B_arch]
    calc
      (4 : ℝ) = 4 * 1 := by norm_num
      _ ≤ B_0 * (R_box : ℝ) := mul_le_mul hB0_ge4 hR1 zero_le_one hB0_pos.le
  have hB_ge1 : 1 ≤ B_arch := by linarith only [hB_ge4]
  have hB_le_exp : B_arch ≤ Real.exp ((G_tot - G_net) / n_K) := by
    dsimp only [B_arch]
    have hm := mul_le_mul_of_nonneg_left hR_le hB0_pos.le
    have hrw : B_0 * R_real = Real.exp ((G_tot - G_net) / n_K) := by
      dsimp only [R_real]
      exact mul_div_cancel₀ _ hB0_pos.ne'
    rwa [hrw] at hm
  have hGnet_le_diff : G_net ≤ G_tot - n_K * Real.log B_arch := by
    have hlog := Real.log_le_log (by linarith only [hB_ge1]) hB_le_exp
    rw [Real.log_exp] at hlog
    have hm := (le_div_iff₀ hn_rpos).mp hlog
    linarith only [hm]
  have hG_gt_shell : n_K * Real.log (2 * B_arch) < G_tot := by
    rw [Real.log_mul (by norm_num) (by linarith only [hB_ge1]), mul_add]
    linarith only [hGnet_gt_nlog2, hGnet_le_diff]
  have hR_pow : Real.exp (G_tot - G_net) ≤ (2 * B_0) ^ n * (R_box : ℝ) ^ n := by
    have h1 : Real.exp ((G_tot - G_net) / n_K) ≤ (2 * B_0) * (R_box : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hR_ge_half (by linarith only [hB0_pos] : 0 ≤ 2 * B_0)
      have hrw : (2 * B_0) * (R_real / 2) = Real.exp ((G_tot - G_net) / n_K) := by
        dsimp only [R_real]
        field_simp [hB0_pos.ne']
      rwa [hrw] at hm
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h1 n
    rw [← Real.exp_nat_mul, mul_pow] at hpow
    have hmul_n : (n : ℝ) * ((G_tot - G_net) / n_K) = G_tot - G_net :=
      mul_div_cancel₀ _ hn_rpos.ne'
    rwa [hmul_n] at hpow
  exact ⟨hR_ge1, hB_ge1, hGnet_le_diff, hG_gt_shell, hR_pow⟩

lemma sparse_large_height_dyadic_bounds {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    {W κ : ℝ} (hWK_le : abcRadFloor K ≤ W) (hκ : 0 < κ)
    (h_gt : Real.exp (sparseMainExpC K κ * (W / Real.log W)) < Height.logHeight₁ x) :
    20 * genConstantW K * W ≤ Height.logHeight₁ x ∧
    Height.logHeight₁ x / 2 ≤ Height.logHeight₁ (abcInvolution x) ∧
    Height.logHeight₁ (abcInvolution x) ≤ 2 * Height.logHeight₁ x ∧
    (abcInvolution x) ^ fieldExponent K ≠ 0 ∧
    (abcInvolution x) ^ fieldExponent K ≠ 1 ∧
    16384 ≤ Nat.floor (Height.logHeight₁ x / (abcScaleC1 K * W)) ∧
    (Nat.floor (Height.logHeight₁ x / (abcScaleC1 K * W)) : ℝ) ≤
      Height.logHeight₁ x / (abcScaleC1 K * W) ∧
    abcScaleC1 K * W ≤
      Height.logHeight₁ x / (Nat.floor (Height.logHeight₁ x / (abcScaleC1 K * W)) : ℝ) ∧
    Height.logHeight₁ x / (Nat.floor (Height.logHeight₁ x / (abcScaleC1 K * W)) : ℝ) ≤
      2 * (abcScaleC1 K * W) ∧
    Real.exp (sparseStarC K * (W / Real.log W)) ≤
      Real.sqrt (Real.sqrt (Nat.floor (Height.logHeight₁ x / (abcScaleC1 K * W)) : ℝ)) ∧
    Real.exp ((4 * sparseStarC K + 16 * κ + 4 * (torsionCard K : ℝ)) * (W / Real.log W)) *
      (2 * genConstantW K * W) ≤ Height.logHeight₁ x := by
  obtain ⟨hW_pos, hW_ge16, _, _, _, _, hlogW_le_Φ, hΦ_ge64, _⟩ :=
    sparse_W_scale_bounds hWK_le
  let n_K : ℝ := (Module.finrank ℚ K : ℝ)
  let M_K : ℕ := fieldExponent K
  let w_K : ℝ := (torsionCard K : ℝ)
  let C_W : ℝ := genConstantW K
  let C_H : ℝ := genConstantH K
  let B_0 : ℝ := shellArchFactor K
  let C_1 : ℝ := abcScaleC1 K
  let C_net : ℝ := abcNetC K
  let C_s : ℝ := sparseStarC K
  let Φ_W : ℝ := W / Real.log W
  let H_x : ℝ := Height.logHeight₁ x
  let y : K := abcInvolution x
  let H_y : ℝ := Height.logHeight₁ y
  let z_tilde : K := y ^ M_K
  let X_0 : ℝ := C_1 * W
  have hn_ge1 : (1 : ℝ) ≤ n_K := Nat.one_le_cast.mpr (finrank_rat_pos K)
  have hM_rge1 : (1 : ℝ) ≤ (M_K : ℝ) := Nat.one_le_cast.mpr (fieldExponent_pos K)
  have hw_pos : 0 < w_K := Nat.cast_pos.mpr (torsionCard_pos K)
  have hCW_ge1 : 1 ≤ C_W := one_le_genConstantW K
  have hCH_ge1 : 1 ≤ C_H := one_le_genConstantH K
  have hB0_ge4 : 4 ≤ B_0 := shellArchFactor_ge_four K
  have hC1_ge4 : 4 ≤ C_1 := by
    have hd : C_1 = 4 * n_K := rfl
    linarith only [hd, hn_ge1]
  have hCnet_pos : 0 < C_net := by
    have hd : C_net = 2048 * C_H * C_1 + 64 * C_1 + 128 * C_W + 128 * n_K := rfl
    nlinarith only [hd, hCH_ge1, hC1_ge4, hCW_ge1, hn_ge1]
  have hCs_pos : 0 < C_s := by
    have hd : C_s = (C_W + C_net + n_K * (2 * B_0 + 3000 * C_W) +
        655360 * C_H * C_1 + 16 * C_W + 32) + 10 := rfl
    nlinarith only [hd, hCW_ge1, hCnet_pos, hn_ge1, hB0_ge4, hCH_ge1, hC1_ge4]
  have hΦ_pos : 0 < Φ_W := by change 0 < W / Real.log W; linarith only [hΦ_ge64]
  have hX0_pos : 0 < X_0 := mul_pos (by linarith only [hC1_ge4]) hW_pos
  have hboost_pos : 0 < (16 * κ + 4 * w_K) * Φ_W := by positivity
  have hHx_gt_split :
      Real.exp (4 * C_s * Φ_W) *
        Real.exp (20000 * C_1 * Φ_W) *
        Real.exp (20 * C_W * Φ_W) *
        Real.exp ((16 * κ + 4 * w_K) * Φ_W) < H_x := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    have heq :
        4 * C_s * Φ_W + 20000 * C_1 * Φ_W + 20 * C_W * Φ_W +
          (16 * κ + 4 * w_K) * Φ_W =
          sparseMainExpC K κ * Φ_W := by
      have hd : sparseMainExpC K κ =
          4 * C_s + 20000 * C_1 + 20 * C_W + 16 * κ + 4 * w_K := rfl
      rw [hd]; ring
    rwa [heq]
  have hexp_20000 : 20000 * X_0 ≤ Real.exp (20000 * C_1 * Φ_W) := by
    have h1 : 20000 * C_1 + Real.log W ≤ 20000 * C_1 * Φ_W := by
      change 20000 * C_1 + Real.log W ≤ 20000 * C_1 * (W / Real.log W)
      nlinarith only [hC1_ge4, hΦ_ge64, hlogW_le_Φ]
    calc
      20000 * X_0 = (20000 * C_1) * Real.exp (Real.log W) := by
        dsimp only [X_0]; rw [Real.exp_log hW_pos]; ring
      _ ≤ Real.exp (20000 * C_1) * Real.exp (Real.log W) :=
        mul_le_mul_of_nonneg_right (self_le_exp _) (Real.exp_pos _).le
      _ = Real.exp (20000 * C_1 + Real.log W) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (20000 * C_1 * Φ_W) := Real.exp_le_exp.mpr h1
  have hexp_20CW : 20 * C_W * W ≤ Real.exp (20 * C_W * Φ_W) := by
    have h1 : 20 * C_W + Real.log W ≤ 20 * C_W * Φ_W := by
      change 20 * C_W + Real.log W ≤ 20 * C_W * (W / Real.log W)
      nlinarith only [hCW_ge1, hΦ_ge64, hlogW_le_Φ]
    calc
      20 * C_W * W = (20 * C_W) * Real.exp (Real.log W) := by
        rw [Real.exp_log hW_pos]
      _ ≤ Real.exp (20 * C_W) * Real.exp (Real.log W) :=
        mul_le_mul_of_nonneg_right (self_le_exp _) (Real.exp_pos _).le
      _ = Real.exp (20 * C_W + Real.log W) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (20 * C_W * Φ_W) := Real.exp_le_exp.mpr h1
  have h1_4Cs : (1 : ℝ) ≤ Real.exp (4 * C_s * Φ_W) := Real.one_le_exp (by positivity)
  have h1_20000 : (1 : ℝ) ≤ Real.exp (20000 * C_1 * Φ_W) := Real.one_le_exp (by positivity)
  have h1_20CW : (1 : ℝ) ≤ Real.exp (20 * C_W * Φ_W) := Real.one_le_exp (by positivity)
  have h1_boost : (1 : ℝ) ≤ Real.exp ((16 * κ + 4 * w_K) * Φ_W) :=
    Real.one_le_exp hboost_pos.le
  have hHx_ge_20000X0 : 20000 * X_0 ≤ H_x := by
    calc
      20000 * X_0 = 1 * (20000 * X_0) * 1 * 1 := by ring
      _ ≤ Real.exp (4 * C_s * Φ_W) * Real.exp (20000 * C_1 * Φ_W) *
            Real.exp (20 * C_W * Φ_W) * Real.exp ((16 * κ + 4 * w_K) * Φ_W) :=
          mul_le_mul
            (mul_le_mul
              (mul_le_mul h1_4Cs hexp_20000 (by positivity) (Real.exp_pos _).le)
              h1_20CW zero_le_one (by positivity))
            h1_boost zero_le_one (by positivity)
      _ ≤ H_x := hHx_gt_split.le
  have hHx_ge_20CWW : 20 * C_W * W ≤ H_x := by
    calc
      20 * C_W * W = 1 * 1 * (20 * C_W * W) * 1 := by ring
      _ ≤ Real.exp (4 * C_s * Φ_W) * Real.exp (20000 * C_1 * Φ_W) *
            Real.exp (20 * C_W * Φ_W) * Real.exp ((16 * κ + 4 * w_K) * Φ_W) :=
          mul_le_mul
            (mul_le_mul (mul_le_mul h1_4Cs h1_20000 zero_le_one (Real.exp_pos _).le)
              hexp_20CW (by positivity) (by positivity))
            h1_boost zero_le_one (by positivity)
      _ ≤ H_x := hHx_gt_split.le
  have hHx_boost :
      Real.exp ((4 * C_s + 16 * κ + 4 * w_K) * Φ_W) * (2 * C_W * W) ≤ H_x := by
    have h2CW : 2 * C_W * W ≤ Real.exp (20 * C_W * Φ_W) := by
      have : 0 < C_W * W := mul_pos (zero_lt_one.trans_le hCW_ge1) hW_pos
      linarith only [hexp_20CW, this]
    have hexp_merge :
        Real.exp ((4 * C_s + 16 * κ + 4 * w_K) * Φ_W) * (2 * C_W * W) =
          Real.exp (4 * C_s * Φ_W) * 1 * (2 * C_W * W) *
            Real.exp ((16 * κ + 4 * w_K) * Φ_W) := by
      have hrw : (4 * C_s + 16 * κ + 4 * w_K) * Φ_W =
          4 * C_s * Φ_W + (16 * κ + 4 * w_K) * Φ_W := by ring
      rw [hrw, Real.exp_add]
      ring
    rw [hexp_merge]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul
        (mul_le_mul_of_nonneg_left h1_20000 (Real.exp_pos _).le)
        h2CW (by positivity) (by positivity))
      (Real.exp_pos _).le).trans hHx_gt_split.le
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hHx_ge_2nlog2 : 2 * (n_K * Real.log 2) < H_x := by
    have hd1 : C_1 = 4 * n_K := rfl
    have hd2 : X_0 = C_1 * W := rfl
    have hX0_ge : 4 * n_K * 16 ≤ X_0 := by nlinarith only [hd1, hd2, hn_ge1, hW_ge16]
    nlinarith only [hn_ge1, hlog2_le1, hX0_ge, hHx_ge_20000X0]
  have hHy_ge_half : H_x / 2 ≤ H_y := by
    have h : H_x ≤ H_y + n_K * Real.log 2 := logHeight₁_le_abcInvolution_add hx0 hx1
    linarith only [h, hHx_ge_2nlog2]
  have hHy_le_two : H_y ≤ 2 * H_x := by
    have h : H_y ≤ H_x + n_K * Real.log 2 := logHeight₁_abcInvolution_le hx0
    have hnl_nn : 0 ≤ n_K * Real.log 2 :=
      mul_nonneg (by linarith only [hn_ge1]) (Real.log_nonneg (by norm_num))
    linarith only [h, hHx_ge_2nlog2, hnl_nn]
  have hz0 : z_tilde ≠ 0 := pow_ne_zero M_K (abcInvolution_ne_zero hx0 hx1)
  have hz1 : z_tilde ≠ 1 := by
    intro h1
    have hpow := Height.logHeight₁_pow y M_K
    rw [show y ^ M_K = z_tilde from rfl, h1, Height.logHeight₁_one] at hpow
    have hHy0 : H_y = 0 := by
      have : (M_K : ℝ) * H_y = 0 := hpow.symm
      rcases mul_eq_zero.mp this with hm0 | hy0
      · exfalso; linarith only [hm0, hM_rge1]
      · exact hy0
    linarith only [hHy0, hHy_ge_half, hX0_pos, hHx_ge_20000X0]
  let d : ℕ := Nat.floor (H_x / X_0)
  have hratio_ge20000 : (20000 : ℝ) ≤ H_x / X_0 := (le_div_iff₀ hX0_pos).mpr hHx_ge_20000X0
  have hd_ge20000 : 20000 ≤ d := Nat.le_floor hratio_ge20000
  have hd_ge16384 : 16384 ≤ d := by omega
  have hd_ge1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hd_ge1)
  have hd_le_ratio : (d : ℝ) ≤ H_x / X_0 := Nat.floor_le (by positivity)
  have hratio_le_2d : (H_x / X_0) / 2 ≤ (d : ℝ) := by
    have hlt := Nat.lt_floor_add_one (H_x / X_0)
    change H_x / X_0 < (d : ℝ) + 1 at hlt
    linarith only [hlt, hratio_ge20000]
  have hHxd_lo : X_0 ≤ H_x / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos, mul_comm]
    exact (le_div_iff₀ hX0_pos).mp hd_le_ratio
  have hHxd_hi : H_x / (d : ℝ) ≤ 2 * X_0 := by
    rw [div_le_iff₀ hd_pos]
    have h1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hratio_le_2d
    have h2 := (div_le_iff₀ hX0_pos).mp h1
    linarith only [h2]
  have hfourth_d_ge : Real.exp (C_s * Φ_W) ≤ Real.sqrt (Real.sqrt (d : ℝ)) := by
    have hd_ge_exp4 : Real.exp (4 * C_s * Φ_W) ≤ (d : ℝ) := by
      have h2X0 : 2 * X_0 ≤ Real.exp (20000 * C_1 * Φ_W) := by linarith only [hexp_20000, hX0_pos]
      have hprod : Real.exp (4 * C_s * Φ_W) * (2 * X_0) ≤ H_x := by
        have hm1 : Real.exp (4 * C_s * Φ_W) * (2 * X_0) ≤
            Real.exp (4 * C_s * Φ_W) * Real.exp (20000 * C_1 * Φ_W) :=
          mul_le_mul_of_nonneg_left h2X0 (Real.exp_pos _).le
        have hm2 : Real.exp (4 * C_s * Φ_W) * Real.exp (20000 * C_1 * Φ_W) ≤
            Real.exp (4 * C_s * Φ_W) * Real.exp (20000 * C_1 * Φ_W) *
              Real.exp (20 * C_W * Φ_W) :=
          le_mul_of_one_le_right (by positivity) h1_20CW
        have hm3 : Real.exp (4 * C_s * Φ_W) * Real.exp (20000 * C_1 * Φ_W) *
              Real.exp (20 * C_W * Φ_W) ≤
            Real.exp (4 * C_s * Φ_W) * Real.exp (20000 * C_1 * Φ_W) *
              Real.exp (20 * C_W * Φ_W) * Real.exp ((16 * κ + 4 * w_K) * Φ_W) :=
          le_mul_of_one_le_right (by positivity) h1_boost
        exact ((hm1.trans hm2).trans hm3).trans hHx_gt_split.le
      have hdiv : Real.exp (4 * C_s * Φ_W) ≤ (H_x / X_0) / 2 := by
        rw [div_div, le_div_iff₀ (by positivity)]
        rwa [mul_comm X_0 2]
      exact hdiv.trans hratio_le_2d
    have hsq1 : Real.exp (4 * C_s * Φ_W) =
        Real.exp (2 * C_s * Φ_W) * Real.exp (2 * C_s * Φ_W) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsqrt1 : Real.exp (2 * C_s * Φ_W) ≤ Real.sqrt (d : ℝ) := by
      rw [← Real.sqrt_mul_self (Real.exp_pos (2 * C_s * Φ_W)).le, ← hsq1]
      exact Real.sqrt_le_sqrt hd_ge_exp4
    have hsq2 : Real.exp (2 * C_s * Φ_W) =
        Real.exp (C_s * Φ_W) * Real.exp (C_s * Φ_W) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← Real.sqrt_mul_self (Real.exp_pos (C_s * Φ_W)).le, ← hsq2]
    exact Real.sqrt_le_sqrt hsqrt1
  exact ⟨hHx_ge_20CWW, hHy_ge_half, hHy_le_two, hz0, hz1,
    hd_ge16384, hd_le_ratio, hHxd_lo, hHxd_hi, hfourth_d_ge, hHx_boost⟩

lemma sparse_adelic_step7_contradiction {K : Type*} [Field K] [NumberField K]
    {W H_x H_y G_tot B_arch psi_height sum_eg sum_g : ℝ} {d q : ℕ}
    (hWK_le : abcRadFloor K ≤ W)
    (hHy_le_two : H_y ≤ 2 * H_x)
    (hd_ge16384 : 16384 ≤ d)
    (hHxd_hi : H_x / (d : ℝ) ≤ 2 * (abcScaleC1 K * W))
    (hG_le_2X0 : G_tot ≤ 2 * (abcScaleC1 K * W))
    (hGnet_le_diff :
      abcNetC K * W / Real.log W ≤ G_tot - (Module.finrank ℚ K : ℝ) * Real.log B_arch)
    (hsum_g_le : sum_g ≤ genConstantW K * W)
    (hsum_eg_le : sum_eg ≤ genConstantH K * H_y)
    (hq_gt : d / 2 < q)
    (hadelic :
      (G_tot - (Module.finrank ℚ K : ℝ) * Real.log B_arch) / 2 ≤
        psi_height / (paramD (Nat.floor ((1 / 4) * Real.log W)) q : ℝ) +
          (Module.finrank ℚ K : ℝ) * Real.log B_arch /
            ((Nat.floor ((1 / 4) * Real.log W) : ℝ) + 1) +
          30 * (Module.finrank ℚ K : ℝ) *
            ((Nat.floor ((1 / 4) * Real.log W) : ℝ) + 2) *
            (2 : ℝ) ^ (Nat.floor ((1 / 4) * Real.log W)))
    (hstep7 :
      psi_height ≤
        8 * sum_eg +
          (2 * (paramK (Nat.floor ((1 / 4) * Real.log W)) q : ℝ) /
              (Nat.floor ((1 / 4) * Real.log W) : ℝ) + 2) * sum_g) :
    False := by
  obtain ⟨hW_pos, _, hW1, _, hlogW_ge64, _, _, _, _⟩ := sparse_W_scale_bounds hWK_le
  let n_K : ℝ := (Module.finrank ℚ K : ℝ)
  let C_W : ℝ := genConstantW K
  let C_H : ℝ := genConstantH K
  let C_1 : ℝ := abcScaleC1 K
  let C_net : ℝ := abcNetC K
  let G_net : ℝ := C_net * W / Real.log W
  let m : ℕ := Nat.floor ((1 / 4) * Real.log W)
  have hn_ge1 : (1 : ℝ) ≤ n_K := Nat.one_le_cast.mpr (finrank_rat_pos K)
  have hCW_ge1 : 1 ≤ C_W := one_le_genConstantW K
  have hCH_ge1 : 1 ≤ C_H := one_le_genConstantH K
  have hCH_pos : 0 < C_H := by linarith only [hCH_ge1]
  have hC1_ge4 : 4 ≤ C_1 := by
    have hd : C_1 = 4 * n_K := rfl
    linarith only [hd, hn_ge1]
  have hd_ge1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hd_ge1)
  have hm_ge16 : 16 ≤ m := Nat.le_floor (by linarith only [hlogW_ge64])
  have hm_ge2 : 2 ≤ m := by omega
  have hm_ge1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hm_ge1)
  have hm_le : (m : ℝ) ≤ (1 / 4) * Real.log W := Nat.floor_le (by linarith only [hlogW_ge64])
  have hm1_ge : (1 / 4) * Real.log W ≤ (m : ℝ) + 1 :=
    (Nat.lt_floor_add_one ((1 / 4) * Real.log W)).le
  have hm_ge_eighth : (1 / 8) * Real.log W ≤ (m : ℝ) := by
    linarith only [hm1_ge, hm_ge16, hlogW_ge64]
  have hq_ge_half : (d : ℝ) / 2 ≤ (q : ℝ) := by
    have hnat : d < 2 * q := by omega
    have hc : (d : ℝ) < 2 * (q : ℝ) := by exact_mod_cast hnat
    linarith only [hc]
  have hD_pos : (0 : ℝ) < (paramD m q : ℝ) := by
    dsimp only [paramD]
    push_cast
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hq_ge_half, hd_pos]
    positivity
  have hD_ge : ((m : ℝ) + 1) * ((d : ℝ) / 2) ≤ (paramD m q : ℝ) := by
    dsimp only [paramD]
    push_cast
    exact mul_le_mul_of_nonneg_left hq_ge_half (by positivity)
  have hrhs1 :
      psi_height / (paramD m q : ℝ) ≤ (256 * C_H * C_1 + 33 * C_W) * (W / Real.log W) := by
    have hnum_le :
        psi_height ≤ 8 * (C_H * H_y) + (2 * (paramK m q : ℝ) / (m : ℝ) + 2) * (C_W * W) :=
      hstep7.trans (add_le_add
        (mul_le_mul_of_nonneg_left hsum_eg_le (by norm_num))
        (mul_le_mul_of_nonneg_left hsum_g_le (by positivity)))
    have hp1 :
        8 * (C_H * H_y) / (paramD m q : ℝ) ≤ (256 * C_H * C_1) * (W / Real.log W) := by
      have hHy_d : H_y ≤ 4 * C_1 * W * (d : ℝ) := by
        have : H_x ≤ 2 * (C_1 * W) * (d : ℝ) := (div_le_iff₀ hd_pos).mp hHxd_hi
        linarith only [hHy_le_two, this]
      have hD_lo : ((1 / 4) * Real.log W) * ((d : ℝ) / 2) ≤ (paramD m q : ℝ) :=
        (mul_le_mul_of_nonneg_right hm1_ge (by positivity)).trans hD_ge
      rw [div_le_iff₀ hD_pos]
      have hm := mul_le_mul_of_nonneg_left hD_lo
        (by positivity : 0 ≤ (256 * C_H * C_1) * (W / Real.log W))
      have hsimp :
          ((256 * C_H * C_1) * (W / Real.log W)) *
            (((1 / 4) * Real.log W) * ((d : ℝ) / 2)) =
          8 * (C_H * (4 * C_1 * W * (d : ℝ))) := by
        field_simp [(by linarith only [hlogW_ge64] : Real.log W ≠ 0)]
        ring
      rw [hsimp] at hm
      have hnum1 : 8 * (C_H * H_y) ≤ 8 * (C_H * (4 * C_1 * W * (d : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHy_d hCH_pos.le) (by norm_num)
      exact hnum1.trans hm
    have hp2 :
        ((2 * (paramK m q : ℝ) / (m : ℝ) + 2) * (C_W * W)) / (paramD m q : ℝ) ≤
          (33 * C_W) * (W / Real.log W) := by
      have hKD : (paramK m q : ℝ) ≤ 2 * (paramD m q : ℝ) := by
        dsimp only [paramK, paramD]
        push_cast
        have hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
        have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        nlinarith only [hq0, hm2_r]
      have hD_log : 2 * Real.log W ≤ (paramD m q : ℝ) := by
        have hq8 : (8192 : ℝ) ≤ (d : ℝ) / 2 := by
          have : (16384 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge16384
          linarith only [this]
        have h1 := mul_le_mul hm1_ge hq8 (by norm_num) (by linarith only [hlogW_ge64])
        have h2 : ((m : ℝ) + 1) * 8192 ≤ ((m : ℝ) + 1) * ((d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hq8 (by positivity)
        linarith only [h1, h2, hD_ge]
      have hcoef :
          (2 * (paramK m q : ℝ) / (m : ℝ) + 2) / (paramD m q : ℝ) ≤ 33 / Real.log W := by
        have hsplit :
            (2 * (paramK m q : ℝ) / (m : ℝ) + 2) / (paramD m q : ℝ) =
              (2 / (m : ℝ)) * ((paramK m q : ℝ) / (paramD m q : ℝ)) +
                2 / (paramD m q : ℝ) := by
          field_simp [hD_pos.ne', hm_pos.ne']
        rw [hsplit]
        have ha : (paramK m q : ℝ) / (paramD m q : ℝ) ≤ 2 := (div_le_iff₀ hD_pos).mpr hKD
        have hb : 2 / (m : ℝ) ≤ 16 / Real.log W := by
          rw [div_le_div_iff₀ hm_pos (by linarith only [hlogW_ge64])]
          linarith only [hm_ge_eighth]
        have hc : 2 / (paramD m q : ℝ) ≤ 1 / Real.log W := by
          rw [div_le_div_iff₀ hD_pos (by linarith only [hlogW_ge64])]
          linarith only [hD_log]
        have hab : (2 / (m : ℝ)) * ((paramK m q : ℝ) / (paramD m q : ℝ)) ≤ 32 / Real.log W := by
          calc
            (2 / (m : ℝ)) * ((paramK m q : ℝ) / (paramD m q : ℝ))
              ≤ (16 / Real.log W) * 2 := mul_le_mul hb ha (by positivity) (by positivity)
            _ = 32 / Real.log W := by ring
        linarith only [hab, hc, show (32 : ℝ) / Real.log W + 1 / Real.log W = 33 / Real.log W by ring]
      calc
        ((2 * (paramK m q : ℝ) / (m : ℝ) + 2) * (C_W * W)) / (paramD m q : ℝ)
          = ((2 * (paramK m q : ℝ) / (m : ℝ) + 2) / (paramD m q : ℝ)) * (C_W * W) := by ring
        _ ≤ (33 / Real.log W) * (C_W * W) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = (33 * C_W) * (W / Real.log W) := by ring
    have hdiv_sum :
        psi_height / (paramD m q : ℝ) ≤
          8 * (C_H * H_y) / (paramD m q : ℝ) +
            ((2 * (paramK m q : ℝ) / (m : ℝ) + 2) * (C_W * W)) / (paramD m q : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hnum_le hD_pos.le
    linarith only [hdiv_sum, hp1, hp2]
  have hrhs2 :
      n_K * Real.log B_arch / ((m : ℝ) + 1) ≤ (8 * C_1) * (W / Real.log W) := by
    have hCnet_pos : 0 < C_net := by
      have hd : C_net = 2048 * C_H * C_1 + 64 * C_1 + 128 * C_W + 128 * n_K := rfl
      nlinarith only [hd, hCH_ge1, hC1_ge4, hCW_ge1, hn_ge1]
    have hlogB_le : n_K * Real.log B_arch ≤ 2 * C_1 * W := by
      have h1 : n_K * Real.log B_arch ≤ G_tot := by
        have h0 : 0 ≤ G_net := by dsimp only [G_net]; positivity
        linarith only [hGnet_le_diff, h0]
      have h2 : G_tot ≤ 2 * C_1 * W := by change G_tot ≤ 2 * (C_1 * W) at hG_le_2X0; linarith only [hG_le_2X0]
      exact h1.trans h2
    calc
      n_K * Real.log B_arch / ((m : ℝ) + 1)
        ≤ (2 * C_1 * W) / ((1 / 4) * Real.log W) :=
          div_le_div₀ (by positivity) hlogB_le (by positivity) hm1_ge
      _ = (8 * C_1) * (W / Real.log W) := by
          field_simp [(by linarith only [hlogW_ge64] : Real.log W ≠ 0)]
          ring
  have hrhs3 :
      30 * n_K * ((m : ℝ) + 2) * (2 : ℝ) ^ m ≤ (30 * n_K) * (W / Real.log W) := by
    have hm_pow := m_add_two_mul_two_pow_le_div_log hW1 hlogW_ge64 hm_le
    calc
      30 * n_K * ((m : ℝ) + 2) * (2 : ℝ) ^ m
        = (30 * n_K) * (((m : ℝ) + 2) * (2 : ℝ) ^ m) := by ring
      _ ≤ (30 * n_K) * (W / Real.log W) :=
          mul_le_mul_of_nonneg_left hm_pow (by positivity)
  have hlhs_ge : (C_net / 2) * (W / Real.log W) ≤ (G_tot - n_K * Real.log B_arch) / 2 := by
    have h1 : G_net / 2 ≤ (G_tot - n_K * Real.log B_arch) / 2 := by linarith only [hGnet_le_diff]
    have hrw : G_net / 2 = (C_net / 2) * (W / Real.log W) := by
      dsimp only [G_net]; ring
    rwa [← hrw]
  have hWdiv_pos : 0 < W / Real.log W := div_pos hW_pos (by linarith only [hlogW_ge64])
  have hcomb_coef :
      (C_net / 2) * (W / Real.log W) ≤
        (256 * C_H * C_1 + 33 * C_W + 8 * C_1 + 30 * n_K) * (W / Real.log W) := by
    linarith only [hlhs_ge, hadelic, hrhs1, hrhs2, hrhs3]
  have hcoef_le := le_of_mul_le_mul_right hcomb_coef hWdiv_pos
  have hCnet_def :
      C_net = 2048 * C_H * C_1 + 64 * C_1 + 128 * C_W + 128 * n_K := rfl
  nlinarith only [hcoef_le, hCnet_def, hCH_ge1, hC1_ge4, hCW_ge1, hn_ge1]


end TruthMines.AbcSingleCenterPadeBarrier
