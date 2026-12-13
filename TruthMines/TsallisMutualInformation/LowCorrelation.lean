module

public import TruthMines.TsallisMutualInformation.RelativeConvexity
public import TruthMines.TsallisMutualInformation.Reductions
public import TruthMines.Core.BooleanAnalysis.LowCorrelation.Quarter

/-!
# Low-Correlation & Zero-Level-One Arbitrary-Bias Closure for Conjecture 3.11

Establishes three unconditional low-correlation and arbitrary-bias theorems for **Conjecture 3.11**
of Javanmard, Mirrokni, and Woodruff (`arXiv:2612.11578`) and its Courtade–Kumar Shannon mutual
information consequence:

1. **Balanced Low-Correlation Closure (`|ρ| ≤ 1/4`, `E g = 1/2`)** for all `{0, 1}` Boolean and
   `[0, 1]` unit-bounded functions (`tsallisMI_low_correlation_balanced_unitBounded`,
   `tsallisMI_low_correlation_balanced`), including strict dictator/anti-dictator equality
   characterization on `0 < |ρ| ≤ 1/4` for both order-1/2 Tsallis and Shannon mutual information.
2. **Exact Algebraic Global Quadratic Minorant of `D` at Arbitrary Bias**
   (`sqrt_ge_tangent_quad_minorant`, `D_ge_quadratic_minorant_of_bias`,
   `DDeficit_le_quadratic_variance_of_bias`), proved from the polynomial factorization
   `x (x - a)² (x + 2a) ≥ 0`.
3. **Uniform-in-Bias Closure of Zero-Level-One / Antipodally Symmetric Boolean Functions**
   (`tsallisMI_zero_level_one_unbalanced`, `tsallisMI_antipodal_even_unbalanced`) across all biases
   `E g ∈ [0, 1]` and all `0 < |ρ| ≤ 7/50`, using a pure-polynomial dual-Bonami `L^{4/3} → L²`
   variance bound `(E[(T_{1/√3}(g - p))²])² ≤ p³` that cancels the `p^{-3/2}` boundary curvature
   singularity of `D` identically as `p → 0⁺`.
-/

@[expose] public section

namespace TruthMines.TsallisMutualInformation

open TruthMines.Core.BooleanAnalysis
open TruthMines.Core.BooleanAnalysis.LowCorrelation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## 1. Balanced Low-Correlation Closure (`|ρ| ≤ 1/4`, `[0, 1]`-Bounded and `{0, 1}` Boolean) -/

/-- **Low-Correlation Closure (`|ρ| ≤ 1/4`) for Balanced `[0, 1]`-Bounded Functions**:
resolves the order-1/2 Tsallis mutual information inequality, the Courtade–Kumar Shannon mutual
information inequality, and strict `{0, 1}` dictator/anti-dictator equality uniqueness on
`0 < |ρ| ≤ 1/4` across all `[0, 1]`-valued balanced functions `g` (`E g = 1/2`). -/
theorem tsallisMI_low_correlation_balanced_unitBounded
    {ρ : ℝ} (hρ : |ρ| ≤ 1 / 4) {g : (ι → Bool) → ℝ}
    (hg : IsUnitBounded g) (hbal : E g = 1 / 2) :
    tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    (0 < |ρ| →
      (tsallisMI ρ g = tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ↔ IsZeroOneDictator g)) ∧
    shannonMI ρ g ≤ Real.log 2 - binEntropy (bscCrossover ρ) ∧
    (0 < |ρ| →
      (shannonMI ρ g = Real.log 2 - binEntropy (bscCrossover ρ) ↔ IsZeroOneDictator g)) := by
  have hρ1 : |ρ| ≤ 1 := by linarith
  let f := signedOfZeroOne g
  have hf_bd : IsBounded f := isBounded_signedOfZeroOne_iff.mpr hg
  have hf_bal : E f = 0 := by
    have h := E_signedOfZeroOne g
    change E f = 2 * E g - 1 at h
    linarith
  have hD_ge : D |ρ| ≤ E (fun x => D (T ρ f x)) := bounded_quarter_ineq hf_bd hf_bal hρ
  have hDef_le : DDeficit ρ f ≤ Real.sqrt 2 - D ρ := by
    unfold DDeficit
    rw [hf_bal, D_zero, ← D_abs ρ]
    linarith
  have hts_le : tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) := by
    rw [tsallisMI_eq_two_mul_DDeficit hρ1 hg, tsallisHalf_half_sub_bscCrossover hρ1]
    linarith
  obtain ⟨hsh_le, hsh_dict⟩ := shannonMI_le_and_dictator_of_DDeficit_le hρ1 hg hDef_le
  refine ⟨hts_le, fun hρ0 => ⟨fun hts_eq => ?_, fun hd => tsallisMI_of_isZeroOneDictator hρ1 hd⟩,
    hsh_le, fun hρ0 => ⟨fun hsh_eq => hsh_dict hρ0 (by linarith) hsh_eq, fun hd => ?_⟩⟩
  · rw [tsallisMI_eq_two_mul_DDeficit hρ1 hg, tsallisHalf_half_sub_bscCrossover hρ1] at hts_eq
    have hDef_eq : DDeficit ρ f = Real.sqrt 2 - D ρ := by linarith
    unfold DDeficit at hDef_eq
    rw [hf_bal, D_zero, ← D_abs ρ] at hDef_eq
    have hED_eq : E (fun x => D (T ρ f x)) = D |ρ| := by linarith
    exact isDictator_signedOfZeroOne_iff.mp ((bounded_quarter_eq hf_bd hf_bal hρ0 hρ).mp hED_eq)
  ·-- Dictator attains equality in Shannon MI
    have hf_dict : IsDictator f := isDictator_signedOfZeroOne_iff.mpr hd
    unfold shannonMI
    rw [hbal, binEntropy_half]
    have hconst : ∀ x, binEntropy (T ρ g x) = binEntropy (bscCrossover ρ) := by
      intro x
      obtain ⟨hTx0, hTx1⟩ := T_mem_Icc_of_isUnitBounded hρ1 hg x
      rw [binEntropy_eq_Gamma_D hTx0 hTx1, ← T_signedOfZeroOne]
      have hDT : D (T ρ f x) = D ρ := by
        obtain ⟨i, hi | hi⟩ := hf_dict
        · have hfe : f = fun y => sgn (y i) := funext hi
          rw [hfe, T_sgn]
          unfold sgn; split_ifs <;> simp [D_neg]
        · have hfe : f = fun y => (-1) * sgn (y i) := funext fun y => by rw [hi]; ring
          rw [hfe, T_smul, T_sgn]
          unfold sgn; split_ifs <;> simp [D_neg]
      rw [hDT, Gamma_D_eq_binEntropy_bscCrossover hρ1]
    simp_rw [hconst, E_const]

/-- Specialization of `tsallisMI_low_correlation_balanced_unitBounded` to `{0, 1}` Boolean functions. -/
theorem tsallisMI_low_correlation_balanced
    {ρ : ℝ} (hρ : |ρ| ≤ 1 / 4) {g : (ι → Bool) → ℝ}
    (hg : IsZeroOne g) (hbal : E g = 1 / 2) :
    tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    (0 < |ρ| →
      (tsallisMI ρ g = tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ↔ IsZeroOneDictator g)) ∧
    shannonMI ρ g ≤ Real.log 2 - binEntropy (bscCrossover ρ) ∧
    (0 < |ρ| →
      (shannonMI ρ g = Real.log 2 - binEntropy (bscCrossover ρ) ↔ IsZeroOneDictator g)) :=
  tsallisMI_low_correlation_balanced_unitBounded hρ (isUnitBounded_of_isZeroOne hg) hbal

/-! ## 2. Exact Algebraic Global Quadratic Minorant of `D` at Arbitrary Bias -/

/-- Exact one-variable quadratic minorant of `√t` anchored at `t₀ > 0` and passing through `0`:
`√t - (√t₀ + (t - t₀)/(2√t₀) - (t - t₀)²/(2√t₀³)) = √t (√t - √t₀)² (√t + 2√t₀) / (2√t₀³) ≥ 0`. -/
theorem sqrt_ge_tangent_quad_minorant {t t₀ : ℝ} (ht : 0 ≤ t) (ht₀ : 0 < t₀) :
    Real.sqrt t₀ + (t - t₀) / (2 * Real.sqrt t₀) - (t - t₀) ^ 2 / (2 * Real.sqrt t₀ ^ 3) ≤
      Real.sqrt t := by
  set x := Real.sqrt t
  set a := Real.sqrt t₀
  have hx : 0 ≤ x := Real.sqrt_nonneg t
  have ha : 0 < a := Real.sqrt_pos.mpr ht₀
  have hx2 : x ^ 2 = t := Real.sq_sqrt ht
  have ha2 : a ^ 2 = t₀ := Real.sq_sqrt ht₀.le
  have hden : 0 < 2 * a ^ 3 := by positivity
  suffices hdiff : 0 ≤ x - (a + (x ^ 2 - a ^ 2) / (2 * a) - (x ^ 2 - a ^ 2) ^ 2 / (2 * a ^ 3)) by
    rw [hx2, ha2] at hdiff
    linarith
  have hid : x - (a + (x ^ 2 - a ^ 2) / (2 * a) - (x ^ 2 - a ^ 2) ^ 2 / (2 * a ^ 3)) =
      (x * (x - a) ^ 2 * (x + 2 * a)) / (2 * a ^ 3) := by
    field_simp [ha.ne']
    ring
  rw [hid]
  positivity

/-- Global quadratic minorant of `D(u)` on `[-1, 1]` tangent at any bias `m ∈ (-1, 1)`. -/
theorem D_ge_quadratic_minorant_of_bias {m u : ℝ} (hm : |m| < 1) (hu : |u| ≤ 1) :
    D m + (1 / (4 * Real.sqrt ((1 + m) / 2)) - 1 / (4 * Real.sqrt ((1 - m) / 2))) * (u - m) -
      (1 / (8 * Real.sqrt ((1 + m) / 2) ^ 3) + 1 / (8 * Real.sqrt ((1 - m) / 2) ^ 3)) *
        (u - m) ^ 2 ≤ D u := by
  obtain ⟨hm0, hm1⟩ := abs_lt.mp hm
  obtain ⟨hu0, hu1⟩ := abs_le.mp hu
  have hq_pos : 0 < (1 + m) / 2 := by linarith
  have hp_pos : 0 < (1 - m) / 2 := by linarith
  have htu_p : 0 ≤ (1 + u) / 2 := by linarith
  have htu_m : 0 ≤ (1 - u) / 2 := by linarith
  have h1 := sqrt_ge_tangent_quad_minorant htu_p hq_pos
  have h2 := sqrt_ge_tangent_quad_minorant htu_m hp_pos
  rw [D_eq_add_sqrt hu]
  have e1 : (1 + u) / 2 - (1 + m) / 2 = (u - m) / 2 := by ring
  have e2 : (1 - u) / 2 - (1 - m) / 2 = -(u - m) / 2 := by ring
  rw [e1] at h1
  rw [e2] at h2
  have hsum := add_le_add h1 h2
  have hrew : Real.sqrt ((1 + m) / 2) + ((u - m) / 2) / (2 * Real.sqrt ((1 + m) / 2)) -
      ((u - m) / 2) ^ 2 / (2 * Real.sqrt ((1 + m) / 2) ^ 3) +
      (Real.sqrt ((1 - m) / 2) + (-(u - m) / 2) / (2 * Real.sqrt ((1 - m) / 2)) -
        (-(u - m) / 2) ^ 2 / (2 * Real.sqrt ((1 - m) / 2) ^ 3)) =
      D m + (1 / (4 * Real.sqrt ((1 + m) / 2)) - 1 / (4 * Real.sqrt ((1 - m) / 2))) * (u - m) -
        (1 / (8 * Real.sqrt ((1 + m) / 2) ^ 3) + 1 / (8 * Real.sqrt ((1 - m) / 2) ^ 3)) *
          (u - m) ^ 2 := by
    rw [D_eq_add_sqrt hm.le]
    ring
  rw [← hrew]
  exact hsum

/-- Variance upper bound on `DDeficit ρ f` for arbitrary-bias bounded functions `f` with `|E f| < 1`. -/
theorem DDeficit_le_quadratic_variance_of_bias {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : IsBounded f) (hm : |E f| < 1) :
    DDeficit ρ f ≤
      (1 / (8 * Real.sqrt ((1 + E f) / 2) ^ 3) + 1 / (8 * Real.sqrt ((1 - E f) / 2) ^ 3)) *
        E (fun x => (T ρ f x - E f) ^ 2) := by
  set m := E f
  set c₁ := 1 / (4 * Real.sqrt ((1 + m) / 2)) - 1 / (4 * Real.sqrt ((1 - m) / 2))
  set c₂ := 1 / (8 * Real.sqrt ((1 + m) / 2) ^ 3) + 1 / (8 * Real.sqrt ((1 - m) / 2) ^ 3)
  have hpt : ∀ x, D m + c₁ * (T ρ f x - m) - c₂ * (T ρ f x - m) ^ 2 ≤ D (T ρ f x) :=
    fun x => D_ge_quadratic_minorant_of_bias hm (abs_T_le_one hρ hf x)
  have hE := E_mono hpt
  have hlin : (fun x => D m + c₁ * (T ρ f x - m) - c₂ * (T ρ f x - m) ^ 2) =
      fun x => (D m - c₁ * m) + (c₁ * T ρ f x + (-c₂) * (T ρ f x - m) ^ 2) := by
    funext x; ring
  rw [hlin, E_add, E_const, E_add, E_smul, E_smul, E_T] at hE
  unfold DDeficit
  dsimp only [m] at hE
  linarith

/-! ## 3. Pure-Polynomial Dual-Bonami `L^{4/3} → L²` Cancellation & Zero-Level-One Arbitrary-Bias Closure -/

private lemma T_self_adjoint (σ : ℝ) (w u : (ι → Bool) → ℝ) :
    E (fun x => w x * T σ u x) = E (fun x => T σ w x * u x) := by
  rw [plancherel w (T σ u), plancherel (T σ w) u]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fc_T, fc_T]
  ring

omit [Fintype ι] [DecidableEq ι] in
private lemma sq_of_isZeroOne {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) (x : ι → Bool) :
    g x ^ 2 = g x := by
  rcases hg x with h0 | h1
  · rw [h0]; norm_num
  · rw [h1]; norm_num

/-- **Polynomial Dual-Bonami `L^{4/3} → L²` Inequality for `{0, 1}` Functions**:
for any `{0, 1}` Boolean function `g` of expectation `p = E g`,
`(E[(T_{√3/3}(g - p))²])² ≤ p³`. -/
theorem dual_bonami_sq_le_cube_of_isZeroOne {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) :
    E (fun x => T (Real.sqrt 3 / 3) (fun y => g y - E g) x ^ 2) ^ 2 ≤ E g ^ 3 := by
  set p := E g
  set σ := Real.sqrt 3 / 3
  set h := T σ (fun y => g y - p)
  set u := T σ h
  have hσ : σ ^ 2 ≤ 1 / 3 := by
    dsimp only [σ]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hp0 : 0 ≤ p := (E_mem_Icc_of_isUnitBounded (isUnitBounded_of_isZeroOne hg)).1
  have hEg2 : E (fun x => g x ^ 2) = p := by
    have : (fun x => g x ^ 2) = g := funext (sq_of_isZeroOne hg)
    rw [this]
  have hEh : E h = 0 := by
    dsimp only [h]
    rw [E_T]
    have : (fun y => g y - p) = fun y => g y + (-p) := funext fun _ => sub_eq_add_neg _ _
    rw [this, E_add, E_const]
    dsimp only [p]; ring
  have hEu : E u = 0 := by dsimp only [u]; rw [E_T, hEh]
  have hinner : E (fun x => h x ^ 2) = E (fun x => g x * u x) := by
    have h1 : E (fun x => h x ^ 2) = E (fun x => T σ (fun y => g y - p) x * h x) := by
      congr 1; funext x; dsimp only [h]; ring
    rw [h1, ← T_self_adjoint σ (fun y => g y - p) h]
    change E (fun x => (g x - p) * u x) = E (fun x => g x * u x)
    have hsplit : (fun x => (g x - p) * u x) = fun x => g x * u x + (-p) * u x := by
      funext x; ring
    rw [hsplit, E_add, E_smul, hEu, mul_zero, add_zero]
  -- Two applications of Cauchy–Schwarz (`HC.E_mul_sq_le`) using `g² = g`:
  have hcs1 : E (fun x => g x * u x) ^ 2 ≤ p * E (fun x => g x * u x ^ 2) := by
    have hrew : (fun x => g x * u x) = fun x => g x * (g x * u x) := by
      funext x
      calc g x * u x = g x ^ 2 * u x := by rw [sq_of_isZeroOne hg x]
        _ = g x * (g x * u x) := by ring
    rw [hrew]
    have h := HC.E_mul_sq_le g (fun x => g x * u x)
    rw [hEg2] at h
    have hrew2 : (fun x => (g x * u x) ^ 2) = fun x => g x * u x ^ 2 := by
      funext x
      calc (g x * u x) ^ 2 = g x ^ 2 * u x ^ 2 := by ring
        _ = g x * u x ^ 2 := by rw [sq_of_isZeroOne hg x]
    rwa [hrew2] at h
  have hcs2 : E (fun x => g x * u x ^ 2) ^ 2 ≤ p * E (fun x => u x ^ 4) := by
    have h := HC.E_mul_sq_le g (fun x => u x ^ 2)
    rw [hEg2] at h
    have hrew2 : (fun x => (u x ^ 2) ^ 2) = fun x => u x ^ 4 := funext fun x => by ring
    rwa [hrew2] at h
  have hpow4 : E (fun x => h x ^ 2) ^ 4 ≤ p ^ 3 * E (fun x => h x ^ 2) ^ 2 := by
    have hsq1 : (E (fun x => g x * u x) ^ 2) ^ 2 ≤ (p * E (fun x => g x * u x ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    have hhc := hypercontractive_four hσ h
    change E (fun x => u x ^ 4) ≤ E (fun x => h x ^ 2) ^ 2 at hhc
    calc E (fun x => h x ^ 2) ^ 4
        = E (fun x => g x * u x) ^ 4 := by rw [hinner]
      _ = (E (fun x => g x * u x) ^ 2) ^ 2 := by ring
      _ ≤ p ^ 2 * E (fun x => g x * u x ^ 2) ^ 2 := by linarith [show (p * E (fun x => g x * u x ^ 2)) ^ 2 = p ^ 2 * E (fun x => g x * u x ^ 2) ^ 2 by ring]
      _ ≤ p ^ 2 * (p * E (fun x => u x ^ 4)) :=
          mul_le_mul_of_nonneg_left hcs2 (sq_nonneg p)
      _ = p ^ 3 * E (fun x => u x ^ 4) := by ring
      _ ≤ p ^ 3 * E (fun x => h x ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hhc (pow_nonneg hp0 3)
  have hEh2_nn : 0 ≤ E (fun x => h x ^ 2) ^ 2 := sq_nonneg _
  rcases hEh2_nn.eq_or_lt with hz | hpos
  · rw [← hz]
    exact pow_nonneg hp0 3
  · exact le_of_mul_le_mul_right (by linarith [show E (fun x => h x ^ 2) ^ 2 * E (fun x => h x ^ 2) ^ 2 = E (fun x => h x ^ 2) ^ 4 by ring]) hpos

private lemma DDeficit_le_nine_rho_pow_four_of_W1_zero_le_half
    {ρ : ℝ} (hρ : |ρ| ≤ 7 / 50) {g : (ι → Bool) → ℝ} (hg : IsZeroOne g)
    (hp_le : E g ≤ 1 / 2) (hW1 : W1 (signedOfZeroOne g) = 0) :
    DDeficit ρ (signedOfZeroOne g) ≤ 9 * ρ ^ 4 := by
  set f := signedOfZeroOne g
  set p := E g
  have hρ1 : |ρ| ≤ 1 := by linarith
  have hf_bd : IsBounded f := isBounded_signedOfZeroOne_iff.mpr (isUnitBounded_of_isZeroOne hg)
  obtain ⟨hp0, _⟩ := E_mem_Icc_of_isUnitBounded (isUnitBounded_of_isZeroOne hg)
  rcases hp0.eq_or_lt with hp_zero | hp_pos
  · -- `E g = 0` forces `g ≡ 0`, hence `f ≡ -1` is constant and `DDeficit ρ f = 0 ≤ 9 ρ⁴`.
    have hg0 : ∀ x, g x = 0 :=
      HC.eq_zero_of_E_nonpos (fun x => by rcases hg x with h0 | h1 <;> linarith) hp_zero.symm.le
    have hfc : IsConst f := fun x y => by simp [f, signedOfZeroOne, hg0 x, hg0 y]
    rw [DDeficit_of_isConst ρ hfc]
    positivity
  · -- `0 < p ≤ 1/2`: `E f = 2p - 1 ∈ (-1, 0]`.
    have hEf : E f = 2 * p - 1 := E_signedOfZeroOne g
    have hm_abs : |E f| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hq_eq : (1 + E f) / 2 = p := by rw [hEf]; ring
    have hp_eq : (1 - E f) / 2 = 1 - p := by rw [hEf]; ring
    have hquad := DDeficit_le_quadratic_variance_of_bias hρ1 hf_bd hm_abs
    rw [hq_eq, hp_eq] at hquad
    have hsqrt_le : Real.sqrt p ≤ Real.sqrt (1 - p) := Real.sqrt_le_sqrt (by linarith)
    have hcube_le : Real.sqrt p ^ 3 ≤ Real.sqrt (1 - p) ^ 3 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg p) hsqrt_le 3
    have hsp_pos : 0 < Real.sqrt p ^ 3 := pow_pos (Real.sqrt_pos.mpr hp_pos) 3
    have hcoef_le : 1 / (8 * Real.sqrt p ^ 3) + 1 / (8 * Real.sqrt (1 - p) ^ 3) ≤
        1 / (4 * Real.sqrt p ^ 3) := by
      have h1 : 1 / (8 * Real.sqrt (1 - p) ^ 3) ≤ 1 / (8 * Real.sqrt p ^ 3) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h2 : 1 / (8 * Real.sqrt p ^ 3) + 1 / (8 * Real.sqrt p ^ 3) =
          1 / (4 * Real.sqrt p ^ 3) := by ring
      linarith
    have hvar_nn : 0 ≤ E (fun x => (T ρ f x - E f) ^ 2) := HC.E_nonneg_of fun _ => sq_nonneg _
    have hDef_le1 : DDeficit ρ f ≤
        (1 / (4 * Real.sqrt p ^ 3)) * E (fun x => (T ρ f x - E f) ^ 2) :=
      hquad.trans (mul_le_mul_of_nonneg_right hcoef_le hvar_nn)
    -- Bound `E[(T_ρ f - E f)²] ≤ 36 ρ⁴ E[h²]` via `T_ρ = T_{√3 ρ} ∘ T_{√3/3}` and `d = 2` level damping!
    set σ := Real.sqrt 3 / 3
    set τ := Real.sqrt 3 * ρ
    set h := T σ (fun y => g y - p)
    have hστ : τ * σ = ρ := by
      dsimp only [τ, σ]
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      calc (Real.sqrt 3 * ρ) * (Real.sqrt 3 / 3) = Real.sqrt 3 ^ 2 / 3 * ρ := by ring
        _ = ρ := by rw [hs3]; ring
    have hτ2 : τ ^ 2 ≤ 1 := by
      dsimp only [τ]
      rw [mul_pow, Real.sq_sqrt (by norm_num), ← sq_abs ρ]
      nlinarith [abs_nonneg ρ]
    have hfc_h : ∀ S : Finset ι, S.card < 2 → fc h S = 0 := by
      intro S hS
      dsimp only [h]
      rw [fc_T]
      interval_cases hcard : S.card
      · obtain rfl : S = ∅ := Finset.card_eq_zero.mp hcard
        rw [fc_empty]
        have : (fun y => g y - p) = fun y => g y + (-p) := funext fun _ => sub_eq_add_neg _ _
        rw [this, E_add, E_const]
        dsimp only [p]; ring
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
        have hfc_i : fc f {i} = 0 := by
          have hsum0 : ∑ j : ι, fc f {j} ^ 2 = 0 := hW1
          have hle : fc f {i} ^ 2 ≤ ∑ j : ι, fc f {j} ^ 2 :=
            Finset.single_le_sum (f := fun j : ι => fc f {j} ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          nlinarith [sq_nonneg (fc f {i})]
        have hrel : fc f {i} = 2 * fc (fun y => g y - p) {i} := by
          unfold fc
          have hpt : (fun x => f x * chi {i} x) =
              fun x => 2 * ((g x - p) * chi {i} x) + (2 * p - 1) * chi {i} x := by
            funext x; dsimp only [f]; unfold signedOfZeroOne; ring
          rw [hpt, E_add, E_smul, E_smul]
          have hchi0 : E (chi ({i} : Finset ι)) = 0 := by
            have := E_chi_mul_chi ({i} : Finset ι) ∅
            simpa only [chi_empty, mul_one, Finset.singleton_ne_empty, ↓reduceIte] using this
          rw [hchi0]; ring
        have : fc (fun y => g y - p) {i} = 0 := by linarith
        rw [this, mul_zero]
    have hvar_eq : E (fun x => (T ρ f x - E f) ^ 2) = 4 * E (fun x => T τ h x ^ 2) := by
      have hpt : (fun x => (T ρ f x - E f) ^ 2) = fun x => 4 * T τ h x ^ 2 := by
        funext x
        dsimp only [h]
        rw [HC.T_T, hστ]
        have hfg : f = fun y => 2 * (g y - p) + E f := by
          funext y; rw [hEf]; dsimp only [f]; unfold signedOfZeroOne; ring
        have hTf : T ρ f x = 2 * T ρ (fun y => g y - p) x + E f := by
          conv_lhs => rw [hfg]
          rw [T_add, T_smul, T_const]
        rw [hTf]; ring
      rw [hpt, E_smul]
    have hdamp := HC.E_T_sq_le_of_level hτ2 2 h hfc_h
    have hτ2_eq : τ ^ 2 = 3 * ρ ^ 2 := by
      dsimp only [τ]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [hτ2_eq] at hdamp
    have hvar_le : E (fun x => (T ρ f x - E f) ^ 2) ≤ 36 * ρ ^ 4 * E (fun x => h x ^ 2) := by
      rw [hvar_eq]
      nlinarith
    have hDef_le2 : DDeficit ρ f ≤ (9 * ρ ^ 4 / Real.sqrt p ^ 3) * E (fun x => h x ^ 2) := by
      calc DDeficit ρ f
          ≤ (1 / (4 * Real.sqrt p ^ 3)) * (36 * ρ ^ 4 * E (fun x => h x ^ 2)) :=
            hDef_le1.trans (mul_le_mul_of_nonneg_left hvar_le (by positivity))
        _ = (9 * ρ ^ 4 / Real.sqrt p ^ 3) * E (fun x => h x ^ 2) := by ring
    have hDef_nn : 0 ≤ DDeficit ρ f := DDeficit_nonneg hρ1 hf_bd
    have hbon := dual_bonami_sq_le_cube_of_isZeroOne hg
    have hsp6 : (Real.sqrt p ^ 3) ^ 2 = p ^ 3 := by
      calc (Real.sqrt p ^ 3) ^ 2 = (Real.sqrt p ^ 2) ^ 3 := by ring
        _ = p ^ 3 := by rw [Real.sq_sqrt hp0]
    have hsq : DDeficit ρ f ^ 2 ≤ (9 * ρ ^ 4) ^ 2 := by
      calc DDeficit ρ f ^ 2
          ≤ ((9 * ρ ^ 4 / Real.sqrt p ^ 3) * E (fun x => h x ^ 2)) ^ 2 :=
            pow_le_pow_left₀ hDef_nn hDef_le2 2
        _ = (9 * ρ ^ 4) ^ 2 * (E (fun x => h x ^ 2) ^ 2 / (Real.sqrt p ^ 3) ^ 2) := by ring
        _ = (9 * ρ ^ 4) ^ 2 * (E (fun x => h x ^ 2) ^ 2 / p ^ 3) := by rw [hsp6]
        _ ≤ (9 * ρ ^ 4) ^ 2 * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            rw [div_le_one (pow_pos hp_pos 3)]
            exact hbon
        _ = (9 * ρ ^ 4) ^ 2 := mul_one _
    nlinarith [show (0 : ℝ) ≤ 9 * ρ ^ 4 by positivity]

/-- **Uniform-in-Bias Closure of Zero-Level-One Arbitrary-Bias Boolean Functions (`0 < |ρ| ≤ 7/50`)**:
for *any* bias `E g ∈ [0, 1]` and *any* `{0, 1}` Boolean function `g` with zero linear Fourier weight
`W1 (signedOfZeroOne g) = 0`, both the order-1/2 Tsallis mutual information bound and the
Unbalanced Courtade–Kumar Shannon mutual information bound hold **with strict inequality** across
`0 < |ρ| ≤ 7/50`. -/
theorem tsallisMI_zero_level_one_unbalanced
    {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ : |ρ| ≤ 7 / 50)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g)
    (hW1 : W1 (signedOfZeroOne g) = 0) :
    tsallisMI ρ g < tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    shannonMI ρ g < Real.log 2 - binEntropy (bscCrossover ρ) := by
  have hρ1 : |ρ| < 1 := by linarith
  have hgU := isUnitBounded_of_isZeroOne hg
  -- Reduce `E g > 1/2` to `E (1 - g) ≤ 1/2` via negation symmetry of `DDeficit`.
  have hDef_9 : DDeficit ρ (signedOfZeroOne g) ≤ 9 * ρ ^ 4 := by
    rcases le_or_gt (E g) (1 / 2) with hle | hgt
    · exact DDeficit_le_nine_rho_pow_four_of_W1_zero_le_half hρ hg hle hW1
    · let g' : (ι → Bool) → ℝ := fun x => 1 - g x
      have hg' : IsZeroOne g' := fun x => by
        rcases hg x with h0 | h1
        · exact Or.inr (by dsimp [g']; linarith)
        · exact Or.inl (by dsimp [g']; linarith)
      have hEg' : E g' ≤ 1 / 2 := by
        have : g' = fun x => 1 + (-1 : ℝ) * g x := funext fun _ => by dsimp [g']; ring
        rw [this, E_add, E_const, E_smul]
        linarith
      have hfsym : signedOfZeroOne g' = fun x => -signedOfZeroOne g x := by
        funext x; unfold signedOfZeroOne; dsimp [g']; ring
      have hW1' : W1 (signedOfZeroOne g') = 0 := by
        unfold W1
        have : ∀ i : ι, fc (signedOfZeroOne g') {i} ^ 2 = fc (signedOfZeroOne g) {i} ^ 2 := by
          intro i
          rw [hfsym]
          unfold fc
          have hneg : (fun x => -signedOfZeroOne g x * chi {i} x) =
              fun x => (-1 : ℝ) * (signedOfZeroOne g x * chi {i} x) := funext fun _ => by ring
          rw [hneg, E_smul]; ring
        simp_rw [this]
        exact hW1
      have h' := DDeficit_le_nine_rho_pow_four_of_W1_zero_le_half hρ hg' hEg' hW1'
      rwa [hfsym, DDeficit_neg_fun] at h'
  -- Compare `9 ρ⁴ < (√2 / 8) ρ² ≤ √2 - D ρ` for `0 < |ρ| ≤ 7/50`:
  have hρ2_pos : 0 < ρ ^ 2 := by rw [← sq_abs]; positivity
  have hρ2_le : ρ ^ 2 ≤ (7 / 50) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg ρ) hρ 2
  have hsqrt2_gt : (3528 / 2500 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hphi_lb := phi_ge_partial hρ1.le
  have hD_gap : Real.sqrt 2 / 8 * ρ ^ 2 ≤ Real.sqrt 2 - D ρ := by
    have hphi_def : Real.sqrt 2 - D ρ = Real.sqrt 2 * phi ρ := by
      unfold phi
      have hs2 : (0 : ℝ) < Real.sqrt 2 := by positivity
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hs2.ne']
    rw [hphi_def]
    have hc1 : (c1 : ℝ) = 1 / 8 := by norm_num [c1]
    rw [hc1] at hphi_lb
    have hc2 : (0 : ℝ) ≤ (c2 : ℝ) * ρ ^ 4 := by norm_num [c2]; positivity
    have hc3 : (0 : ℝ) ≤ (c3 : ℝ) * ρ ^ 6 := by norm_num [c3]; positivity
    have h1 : (1 / 8 : ℝ) * ρ ^ 2 ≤ phi ρ := by linarith
    have hs2_nn : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith [mul_le_mul_of_nonneg_left h1 hs2_nn]
  have hstrict_Def : DDeficit ρ (signedOfZeroOne g) < Real.sqrt 2 - D ρ := by
    have h9 : 9 * ρ ^ 4 ≤ (441 / 2500 : ℝ) * ρ ^ 2 := by nlinarith
    have hrat : (441 / 2500 : ℝ) * ρ ^ 2 < (Real.sqrt 2 / 8) * ρ ^ 2 := by
      refine mul_lt_mul_of_pos_right ?_ hρ2_pos
      linarith
    linarith
  have hts_lt : tsallisMI ρ g < tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) := by
    rw [tsallisMI_eq_two_mul_DDeficit hρ1.le hgU, tsallisHalf_half_sub_bscCrossover hρ1.le]
    linarith
  obtain ⟨hsh_le, hsh_dict⟩ := shannonMI_le_and_dictator_of_tsallisMI_le hρ1.le hg hts_lt.le
  refine ⟨hts_lt, lt_of_le_of_ne hsh_le fun hsh_eq => ?_⟩
  have hd := hsh_dict hρ0 hρ1 hsh_eq
  have heq_ts := tsallisMI_of_isZeroOneDictator hρ1.le hd
  linarith

/-- **Corollary for All Antipodally Symmetric (`g(¬x) = g(x)`) Arbitrary-Bias Boolean Functions**:
every antipodally invariant Boolean function `g : (ι → Bool) → {0, 1}` of *any* bias `E g ∈ [0, 1]`
(such as symmetric Hamming-weight shells, threshold annuli, or even-degree polynomials) strictly
satisfies both Conjecture 3.11 and the Unbalanced Courtade–Kumar inequality for all `0 < |ρ| ≤ 7/50`. -/
theorem tsallisMI_antipodal_even_unbalanced
    {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ : |ρ| ≤ 7 / 50)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g)
    (heven : ∀ x : ι → Bool, g (fun i => !x i) = g x) :
    tsallisMI ρ g < tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    shannonMI ρ g < Real.log 2 - binEntropy (bscCrossover ρ) := by
  refine tsallisMI_zero_level_one_unbalanced hρ0 hρ hg ?_
  unfold W1
  refine Finset.sum_eq_zero fun i _ => ?_
  have hfc0 : fc (signedOfZeroOne g) {i} = 0 := by
    unfold fc
    have hcomp := E_comp_not (fun x => signedOfZeroOne g x * chi {i} x)
    have hneg : (fun x => signedOfZeroOne g (fun j => !x j) * chi {i} (fun j => !x j)) =
        fun x => -(signedOfZeroOne g x * chi {i} x) := by
      funext x
      simp only [signedOfZeroOne, heven x, chi_singleton]
      cases x i <;> dsimp [sgn] <;> ring
    rw [hneg] at hcomp
    have hsmul : (fun x => -(signedOfZeroOne g x * chi {i} x)) =
        fun x => (-1 : ℝ) * (signedOfZeroOne g x * chi {i} x) := funext fun _ => by ring
    rw [hsmul, E_smul] at hcomp
    linarith
  rw [hfc0]; norm_num

end TruthMines.TsallisMutualInformation
end
