import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.RadoBoundedness.Defs

/-!
# Multi-Scale Archimedean Colouring Lemmas for Three-Variable Equations

This module proves three multi-scale logarithmic 16-colouring lemmas for homogeneous three-variable
linear equations over positive integers using `col(n) = ⌊log_R n⌋ mod 16`:

1. `avoidsThree_arch_one_pos_two_neg`: handles `a₁ x₁ = a₂ x₂ + a₃ x₃` whenever `a₂ / a₁ ≥ 11 / 10`.
2. `avoidsThree_arch_two_pos_large_neg`: handles `a₁ x₁ + a₂ x₂ = c x₃` whenever `c / (a₁ + a₂) ≥ 7 / 5`.
3. `avoidsThree_arch_alternating_signs`: handles `a₁ x₁ + a₃ x₃ = a₂ x₂` whenever `a₂ / a₁ ≥ 7 / 4` and
   `a₃ / a₂ ≥ 7 / 5`.

All endpoint inequalities are verified by exact low-degree rational power bounds and monotonicity.
-/

set_option autoImplicit false

namespace TruthMines.RadoBoundedness

/-! ## Logarithmic 16-colouring engine -/

/-- The logarithmic bucket index `⌊log_R n⌋` for `n : ℕ`. -/
noncomputable def logBucket (R : ℝ) (n : ℕ) : ℤ :=
  Int.floor (Real.logb R (n : ℝ))

/-- The 16-colouring `n ↦ ⌊log_R n⌋ mod 16`. -/
noncomputable def logCol16 (R : ℝ) (n : ℕ) : Fin 16 :=
  ⟨(logBucket R n % 16).toNat, by
    have hnn : 0 ≤ logBucket R n % 16 := Int.emod_nonneg _ (by norm_num)
    have hlt : logBucket R n % 16 < 16 := Int.emod_lt_of_pos _ (by norm_num)
    omega⟩

private lemma rpow_logBucket_le {R : ℝ} (hR : 1 < R) {n : ℕ} (hn : 0 < n) :
    R ^ (logBucket R n : ℝ) ≤ (n : ℝ) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : R ^ (logBucket R n : ℝ) ≤ R ^ Real.logb R (n : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hR.le (Int.floor_le _)
  rwa [Real.rpow_logb (by linarith) (ne_of_gt hR) hn'] at h1

private lemma lt_rpow_logBucket_add_one {R : ℝ} (hR : 1 < R) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) < R ^ ((logBucket R n : ℝ) + 1) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : R ^ Real.logb R (n : ℝ) < R ^ ((logBucket R n : ℝ) + 1) :=
    Real.rpow_lt_rpow_of_exponent_lt hR (Int.lt_floor_add_one _)
  rwa [Real.rpow_logb (by linarith) (ne_of_gt hR) hn'] at h1

private lemma dvd_logBucket_sub {R : ℝ} {x y : ℕ} (hcol : logCol16 R x = logCol16 R y) :
    (16 : ℤ) ∣ logBucket R x - logBucket R y := by
  have hval : (logBucket R x % 16).toNat = (logBucket R y % 16).toNat :=
    congrArg Fin.val hcol
  have hx_nn : 0 ≤ logBucket R x % 16 := Int.emod_nonneg _ (by norm_num)
  have hy_nn : 0 ≤ logBucket R y % 16 := Int.emod_nonneg _ (by norm_num)
  have hmod : logBucket R x % 16 = logBucket R y % 16 := by omega
  exact Int.dvd_iff_emod_eq_zero.mpr (by
    rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])

private lemma ratio_lt_of_bucket_le {R : ℝ} (hR : 1 < R) {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    {t : ℤ} (hle : logBucket R x - logBucket R y ≤ t) :
    (x : ℝ) < R ^ ((t + 1 : ℤ) : ℝ) * (y : ℝ) := by
  have hR0 : 0 < R := by linarith
  have hx_lt := lt_rpow_logBucket_add_one hR hx
  have hy_le := rpow_logBucket_le hR hy
  have hexp : (logBucket R x : ℝ) + 1 ≤ ((t + 1 : ℤ) : ℝ) + (logBucket R y : ℝ) := by
    have : logBucket R x + 1 ≤ t + 1 + logBucket R y := by omega
    exact_mod_cast this
  calc (x : ℝ) < R ^ ((logBucket R x : ℝ) + 1) := hx_lt
    _ ≤ R ^ (((t + 1 : ℤ) : ℝ) + (logBucket R y : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hR.le hexp
    _ = R ^ ((t + 1 : ℤ) : ℝ) * R ^ (logBucket R y : ℝ) := Real.rpow_add hR0 _ _
    _ ≤ R ^ ((t + 1 : ℤ) : ℝ) * (y : ℝ) := by gcongr

private lemma ratio_gt_of_bucket_ge {R : ℝ} (hR : 1 < R) {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    {t : ℤ} (hge : t ≤ logBucket R x - logBucket R y) :
    R ^ ((t - 1 : ℤ) : ℝ) * (y : ℝ) < (x : ℝ) := by
  have hR0 : 0 < R := by linarith
  have hx_le := rpow_logBucket_le hR hx
  have hy_lt := lt_rpow_logBucket_add_one hR hy
  have hexp : ((t - 1 : ℤ) : ℝ) + ((logBucket R y : ℝ) + 1) ≤ (logBucket R x : ℝ) := by
    have : t - 1 + (logBucket R y + 1) ≤ logBucket R x := by omega
    exact_mod_cast this
  calc R ^ ((t - 1 : ℤ) : ℝ) * (y : ℝ)
      < R ^ ((t - 1 : ℤ) : ℝ) * R ^ ((logBucket R y : ℝ) + 1) := by gcongr
    _ = R ^ (((t - 1 : ℤ) : ℝ) + ((logBucket R y : ℝ) + 1)) := (Real.rpow_add hR0 _ _).symm
    _ ≤ R ^ (logBucket R x : ℝ) := Real.rpow_le_rpow_of_exponent_le hR.le hexp
    _ ≤ (x : ℝ) := hx_le

private lemma bucket_sub_ge_of_gt {R : ℝ} (hR : 1 < R) {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hcol : logCol16 R x = logCol16 R y) {k : ℤ}
    (hgt : R ^ ((16 * k + 1 : ℤ) : ℝ) * (y : ℝ) < (x : ℝ)) :
    16 * (k + 1) ≤ logBucket R x - logBucket R y := by
  obtain ⟨q, hq⟩ := dvd_logBucket_sub hcol
  have hnot : ¬ (logBucket R x - logBucket R y ≤ 16 * k) := by
    intro hle
    have hlt := ratio_lt_of_bucket_le hR hx hy hle
    linarith
  omega

private lemma lt_mul_inv_rpow_of_bucket_ge {R : ℝ} (hR : 1 < R) {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    {t : ℤ} (hge : t ≤ logBucket R x - logBucket R y) :
    (y : ℝ) < R ^ ((1 - t : ℤ) : ℝ) * (x : ℝ) := by
  have hR0 : 0 < R := by linarith
  have hgt := ratio_gt_of_bucket_ge hR hx hy hge
  have hpos : 0 < R ^ ((1 - t : ℤ) : ℝ) := Real.rpow_pos_of_pos hR0 _
  have hmul : R ^ ((1 - t : ℤ) : ℝ) * (R ^ ((t - 1 : ℤ) : ℝ) * (y : ℝ)) <
      R ^ ((1 - t : ℤ) : ℝ) * (x : ℝ) := by gcongr
  have hcancel : R ^ ((1 - t : ℤ) : ℝ) * R ^ ((t - 1 : ℤ) : ℝ) = 1 := by
    rw [← Real.rpow_add hR0]
    have h0 : ((1 - t : ℤ) : ℝ) + ((t - 1 : ℤ) : ℝ) = 0 := by push_cast; ring
    rw [h0, Real.rpow_zero]
  rw [← mul_assoc, hcancel, one_mul] at hmul
  exact hmul

/-! ## Reusable overlapping-interval covering lemma and rational `rpow` bounds -/

/-- If `1 < R₁ ≤ R₂`, `R₁ ^ (s₀ + 16) ≤ R₂ ^ s₀`, and `R₁ ^ s₀ < B`, then there exists `j : ℕ`
such that `R₁ ^ (s₀ + 16 * j) ≤ B ≤ R₂ ^ (s₀ + 16 * j)`. -/
private lemma exists_covering_step {R₁ R₂ B : ℝ} {s₀ : ℕ}
    (hR₁ : 1 < R₁) (hR₁₂ : R₁ ≤ R₂)
    (hoverlap : R₁ ^ (s₀ + 16) ≤ R₂ ^ s₀) (hB : R₁ ^ s₀ < B) :
    ∃ j : ℕ, R₁ ^ (s₀ + 16 * j) ≤ B ∧ B ≤ R₂ ^ (s₀ + 16 * j) := by
  classical
  have hR₂ : 1 < R₂ := lt_of_lt_of_le hR₁ hR₁₂
  have hex : ∃ j : ℕ, B ≤ R₂ ^ (s₀ + 16 * j) := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < B⁻¹ by
      have : 0 < R₁ ^ s₀ := pow_pos (by linarith) s₀
      exact inv_pos.mpr (lt_trans this hB)) (inv_lt_one_of_one_lt₀ hR₂)
    refine ⟨n, ?_⟩
    have hinv : B ≤ R₂ ^ n := by
      have hpos_r : 0 < R₂ ^ n := pow_pos (by linarith) n
      have hpos_b : 0 < B := lt_trans (pow_pos (by linarith) s₀) hB
      rw [inv_pow] at hn
      have h1 := (inv_lt_inv₀ hpos_r hpos_b).mp hn
      linarith
    exact le_trans hinv (pow_le_pow_right₀ hR₂.le (by omega))
  let j := Nat.find hex
  have hj_hi : B ≤ R₂ ^ (s₀ + 16 * j) := Nat.find_spec hex
  refine ⟨j, ?_, hj_hi⟩
  cases hj : j with
  | zero => simpa using hB.le
  | succ j' =>
    have hj'_lt : R₂ ^ (s₀ + 16 * j') < B :=
      lt_of_not_ge (Nat.find_min hex (show j' < j by omega))
    have hpow : (R₁ ^ 16) ^ j' ≤ (R₂ ^ 16) ^ j' :=
      pow_le_pow_left₀ (pow_nonneg (by linarith) 16) (pow_le_pow_left₀ (by linarith) hR₁₂ 16) j'
    have hstep : R₁ ^ (s₀ + 16 * (j' + 1)) ≤ R₂ ^ (s₀ + 16 * j') := by
      calc R₁ ^ (s₀ + 16 * (j' + 1))
          = R₁ ^ (s₀ + 16) * (R₁ ^ 16) ^ j' := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
        _ ≤ R₂ ^ s₀ * (R₂ ^ 16) ^ j' :=
            mul_le_mul hoverlap hpow (by positivity) (by positivity)
        _ = R₂ ^ (s₀ + 16 * j') := by
            rw [← pow_mul, ← pow_add]
    exact le_trans hstep hj'_lt.le

private lemma inv_rpow_lt_of_one_lt (x u : ℝ) (p q : ℕ)
    (hx : 0 < x) (hu : 0 < u) (hq : 0 < q) (h : 1 < u ^ q * x ^ p) :
    x ^ (-(p : ℝ) / (q : ℝ)) < u := by
  have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpow_pos : 0 < x ^ ((p : ℝ) / (q : ℝ)) := Real.rpow_pos_of_pos hx _
  have hrpow_q : (x ^ ((p : ℝ) / (q : ℝ))) ^ q = x ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, div_mul_cancel₀ _ (ne_of_gt hq'),
      Real.rpow_natCast]
  have hprod_q : (1 : ℝ) ^ q < (u * x ^ ((p : ℝ) / (q : ℝ))) ^ q := by
    rw [one_pow, mul_pow, hrpow_q]; exact h
  have hprod : 1 < u * x ^ ((p : ℝ) / (q : ℝ)) := by
    by_contra hle
    push Not at hle
    have : (u * x ^ ((p : ℝ) / (q : ℝ))) ^ q ≤ 1 ^ q :=
      pow_le_pow_left₀ (by positivity) hle q
    linarith
  rw [neg_div, Real.rpow_neg hx.le]
  exact (inv_lt_iff_one_lt_mul₀ hpow_pos).mpr (by linarith)

private lemma rpow_neg_nat_eq_inv_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ (-(n : ℝ)) = (x ^ n)⁻¹ := by
  rw [Real.rpow_neg hx, Real.rpow_natCast]

/-! ## One positive and two negative coefficients (`a₁ x₁ = a₂ x₂ + a₃ x₃`) -/

private lemma avoidsThree_one_pos_two_neg_of_params {a₁ a₂ a₃ : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    {R : ℝ} {k : ℕ} (hR : 1 < R) (hk : 1 ≤ k)
    (hRA : R ≤ (a₂ : ℝ) / (a₁ : ℝ))
    (hRB : R ^ (16 * (k - 1) + 1) ≤ (a₃ : ℝ) / (a₁ : ℝ))
    (hsum : ((a₂ : ℝ) / (a₁ : ℝ)) * R ^ (-15 : ℝ) +
      ((a₃ : ℝ) / (a₁ : ℝ)) * R ^ ((1 - 16 * (k : ℤ) : ℤ) : ℝ) ≤ 1) :
    AvoidsThree a₁ (-a₂) (-a₃) 16 := by
  refine ⟨logCol16 R, fun x y z hx hy hz hxy hyz heq => ?_⟩
  have ha₁' : (0 : ℝ) < a₁ := Int.cast_pos.mpr ha₁
  have ha₂' : (0 : ℝ) < a₂ := Int.cast_pos.mpr ha₂
  have ha₃' : (0 : ℝ) < a₃ := Int.cast_pos.mpr ha₃
  have hx' : (0 : ℝ) < x := Nat.cast_pos.mpr hx
  have hy' : (0 : ℝ) < y := Nat.cast_pos.mpr hy
  have hz' : (0 : ℝ) < z := Nat.cast_pos.mpr hz
  set A : ℝ := (a₂ : ℝ) / (a₁ : ℝ)
  set B : ℝ := (a₃ : ℝ) / (a₁ : ℝ)
  have hreal : (x : ℝ) = A * (y : ℝ) + B * (z : ℝ) := by
    have h1 : (a₁ : ℝ) * (x : ℝ) = (a₂ : ℝ) * (y : ℝ) + (a₃ : ℝ) * (z : ℝ) := by
      have : a₁ * (x : ℤ) = a₂ * (y : ℤ) + a₃ * (z : ℤ) := by linarith
      exact_mod_cast this
    dsimp only [A, B]
    field_simp [ne_of_gt ha₁']
    linarith
  have hgt_y : R ^ ((16 * (0 : ℤ) + 1 : ℤ) : ℝ) * (y : ℝ) < (x : ℝ) := by
    have h1 : R ^ ((16 * (0 : ℤ) + 1 : ℤ) : ℝ) = R := by norm_num
    rw [h1]
    have hAy : R * (y : ℝ) ≤ A * (y : ℝ) := by gcongr
    have hBz : 0 < B * (z : ℝ) := mul_pos (div_pos ha₃' ha₁') hz'
    linarith
  have hb_y : (16 : ℤ) ≤ logBucket R x - logBucket R y := by
    simpa using bucket_sub_ge_of_gt hR hx hy hxy hgt_y
  have hy_bd : (y : ℝ) < R ^ (-15 : ℝ) * (x : ℝ) := by
    simpa using lt_mul_inv_rpow_of_bucket_ge hR hx hy hb_y
  have hgt_z : R ^ ((16 * ((k - 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) * (z : ℝ) < (x : ℝ) := by
    have h1 : R ^ ((16 * ((k - 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) = R ^ (16 * (k - 1) + 1) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    rw [h1]
    have hBz : R ^ (16 * (k - 1) + 1) * (z : ℝ) ≤ B * (z : ℝ) := by gcongr
    have hAy : 0 < A * (y : ℝ) := mul_pos (div_pos ha₂' ha₁') hy'
    linarith
  have hb_z : 16 * (k : ℤ) ≤ logBucket R x - logBucket R z := by
    have h := bucket_sub_ge_of_gt hR hx hz (hxy.trans hyz) hgt_z
    have hk_eq : ((k - 1 : ℕ) : ℤ) + 1 = (k : ℤ) := by omega
    rwa [hk_eq] at h
  have hz_bd : (z : ℝ) < R ^ ((1 - 16 * (k : ℤ) : ℤ) : ℝ) * (x : ℝ) :=
    lt_mul_inv_rpow_of_bucket_ge hR hx hz hb_z
  have hApos : 0 < A := div_pos ha₂' ha₁'
  have hBpos : 0 < B := div_pos ha₃' ha₁'
  have hlt : (x : ℝ) < (A * R ^ (-15 : ℝ) + B * R ^ ((1 - 16 * (k : ℤ) : ℤ) : ℝ)) * (x : ℝ) := by
    calc (x : ℝ) = A * (y : ℝ) + B * (z : ℝ) := hreal
      _ < A * (R ^ (-15 : ℝ) * (x : ℝ)) +
          B * (R ^ ((1 - 16 * (k : ℤ) : ℤ) : ℝ) * (x : ℝ)) := by gcongr
      _ = (A * R ^ (-15 : ℝ) + B * R ^ ((1 - 16 * (k : ℤ) : ℤ) : ℝ)) * (x : ℝ) := by ring
  have hle : (A * R ^ (-15 : ℝ) + B * R ^ ((1 - 16 * (k : ℤ) : ℤ) : ℝ)) * (x : ℝ) ≤ 1 * (x : ℝ) := by
    gcongr
  linarith

/-- Logarithmic 16-colouring for `a₁ x₁ = a₂ x₂ + a₃ x₃` with `0 < a₁`, `a₂ / a₁ ≥ 11 / 10`, and `a₂ ≤ a₃`. -/
theorem avoidsThree_arch_one_pos_two_neg {a₁ a₂ a₃ : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hA_int : 11 * a₁ ≤ 10 * a₂) (hAB_int : a₂ ≤ a₃) :
    AvoidsThree a₁ (-a₂) (-a₃) 16 := by
  have ha₁' : (0 : ℝ) < a₁ := Int.cast_pos.mpr ha₁
  set A : ℝ := (a₂ : ℝ) / (a₁ : ℝ)
  set B : ℝ := (a₃ : ℝ) / (a₁ : ℝ)
  have hA_ge : (11 / 10 : ℝ) ≤ A := by
    rw [le_div_iff₀ ha₁']
    have hcast : (11 : ℝ) * (a₁ : ℝ) ≤ (10 : ℝ) * (a₂ : ℝ) := by exact_mod_cast hA_int
    linarith
  have hA1 : 1 < A := by linarith
  have hA0 : 0 < A := by linarith
  have hB_ge_A : A ≤ B := by
    apply div_le_div_of_nonneg_right _ ha₁'.le
    exact_mod_cast hAB_int
  set c : ℝ := 1 - A ^ (-14 : ℝ)
  have hc_ge : (73 / 100 : ℝ) ≤ c := by
    have hpow : A ^ (-14 : ℝ) ≤ (11 / 10 : ℝ) ^ (-14 : ℝ) := by
      rw [show (-14 : ℝ) = -((14 : ℕ) : ℝ) by norm_num, rpow_neg_nat_eq_inv_pow hA0.le,
        rpow_neg_nat_eq_inv_pow (by norm_num)]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hA_ge 14)
    have hnum : ((11 / 10 : ℝ) ^ (-14 : ℝ)) ≤ 27 / 100 := by
      rw [show (-14 : ℝ) = -((14 : ℕ) : ℝ) by norm_num, rpow_neg_nat_eq_inv_pow (by norm_num),
        inv_le_comm₀ (by positivity) (by norm_num)]
      norm_num
    linarith
  have hc0 : 0 < c := by linarith
  have hc1 : c < 1 := by
    have : 0 < A ^ (-14 : ℝ) := Real.rpow_pos_of_pos hA0 _
    linarith
  by_cases hB1 : B ≤ c * A ^ (15 : ℕ)
  · refine avoidsThree_one_pos_two_neg_of_params ha₁ ha₂ ha₃ hA1 le_rfl le_rfl (by simpa using hB_ge_A) ?_
    have h1 : A * A ^ (-15 : ℝ) = A ^ (-14 : ℝ) := by
      calc A * A ^ (-15 : ℝ) = A ^ (1 : ℝ) * A ^ (-15 : ℝ) := by rw [Real.rpow_one]
        _ = A ^ (1 + (-15 : ℝ)) := (Real.rpow_add hA0 _ _).symm
        _ = A ^ (-14 : ℝ) := by norm_num
    have h2 : B * A ^ ((1 - 16 * (1 : ℤ) : ℤ) : ℝ) ≤ c := by
      rw [show ((1 - 16 * (1 : ℤ) : ℤ) : ℝ) = -((15 : ℕ) : ℝ) by norm_num,
        rpow_neg_nat_eq_inv_pow hA0.le]
      calc B * (A ^ 15)⁻¹ ≤ (c * A ^ 15) * (A ^ 15)⁻¹ := by gcongr
        _ = c := mul_inv_cancel_right₀ (pow_ne_zero 15 hA0.ne') c
    have hgoal : (a₂ : ℝ) / (a₁ : ℝ) * A ^ (-15 : ℝ) +
        (a₃ : ℝ) / (a₁ : ℝ) * A ^ ((1 - 16 * ((1 : ℕ) : ℤ) : ℤ) : ℝ) =
        A * A ^ (-15 : ℝ) + B * A ^ ((1 - 16 * (1 : ℤ) : ℤ) : ℝ) := by
      simp [A, B]
    rw [hgoal]
    dsimp only [c] at h2
    linarith
  · push Not at hB1
    have hex : ∃ m : ℕ, B ≤ c * A ^ (16 * (m + 2) - 1) := by
      have hA_inv : A⁻¹ < 1 := inv_lt_one_of_one_lt₀ hA1
      have hB0 : 0 < B := lt_of_lt_of_le hA0 hB_ge_A
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hc0 hB0) hA_inv
      refine ⟨n, ?_⟩
      rw [inv_pow] at hn
      have h1 : B ≤ c * A ^ n := by
        have hmul := mul_lt_mul_of_pos_left hn (mul_pos hB0 (pow_pos hA0 n))
        have hL : B * A ^ n * (A ^ n)⁻¹ = B := mul_inv_cancel_right₀ (pow_ne_zero n hA0.ne') B
        have hR : B * A ^ n * (c / B) = c * A ^ n := by field_simp [hB0.ne']
        rw [hL, hR] at hmul
        linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA1.le (by omega)) hc0.le)
    let m := Nat.find hex
    let k := m + 2
    have hk_ge : 2 ≤ k := by omega
    have hB_hi : B ≤ c * A ^ (16 * k - 1) := Nat.find_spec hex
    have hB_lo : c * A ^ (16 * (k - 1) - 1) < B := by
      cases hm : m with
      | zero => simpa [k, hm] using hB1
      | succ m' =>
        have hlt := lt_of_not_ge (Nat.find_min hex (show m' < m by omega))
        simpa [k, hm] using hlt
    set N : ℕ := 16 * (k - 1) + 1
    have hN_ge : 17 ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hB_gt1 : 1 < B := by
      have h1 : (1 : ℝ) < (73 / 100 : ℝ) * (11 / 10 : ℝ) ^ 15 := by norm_num
      have h2 : (73 / 100 : ℝ) * (11 / 10 : ℝ) ^ 15 ≤ c * A ^ 15 :=
        mul_le_mul hc_ge (pow_le_pow_left₀ (by norm_num) hA_ge 15) (by positivity) hc0.le
      linarith
    have hB0 : 0 < B := by linarith
    by_cases hcase : A ^ N ≤ B
    · refine avoidsThree_one_pos_two_neg_of_params ha₁ ha₂ ha₃ hA1 (by omega) le_rfl hcase ?_
      have h1 : A * A ^ (-15 : ℝ) = A ^ (-14 : ℝ) := by
        calc A * A ^ (-15 : ℝ) = A ^ (1 : ℝ) * A ^ (-15 : ℝ) := by rw [Real.rpow_one]
          _ = A ^ (1 + (-15 : ℝ)) := (Real.rpow_add hA0 _ _).symm
          _ = A ^ (-14 : ℝ) := by norm_num
      have h2 : B * A ^ ((1 - 16 * (k : ℤ) : ℤ) : ℝ) ≤ c := by
        rw [show ((1 - 16 * (k : ℤ) : ℤ) : ℝ) = -(((16 * k - 1 : ℕ) : ℝ)) by
            have : (1 : ℤ) - 16 * (k : ℤ) = -((16 * k - 1 : ℕ) : ℤ) := by omega
            exact_mod_cast this,
          rpow_neg_nat_eq_inv_pow hA0.le]
        calc B * (A ^ (16 * k - 1))⁻¹ ≤ (c * A ^ (16 * k - 1)) * (A ^ (16 * k - 1))⁻¹ := by gcongr
          _ = c := mul_inv_cancel_right₀ (pow_ne_zero _ hA0.ne') c
      linarith
    · push Not at hcase
      set R : ℝ := B ^ (1 / (N : ℝ))
      have hR1 : 1 < R := Real.one_lt_rpow hB_gt1 (by positivity)
      have hRB : R ^ N = B := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hB0.le, one_div_mul_cancel hN_pos.ne',
          Real.rpow_one]
      have hR_le_A : R ≤ A := by
        by_contra hgt
        push Not at hgt
        have : A ^ N < R ^ N := pow_lt_pow_left₀ hgt hA0.le (by omega)
        linarith
      refine avoidsThree_one_pos_two_neg_of_params ha₁ ha₂ ha₃ hR1 (by omega) hR_le_A hRB.le ?_
      have hB_lo' : c * A ^ (N - 2) ≤ B := by
        have hsub : 16 * (k - 1) - 1 = N - 2 := by omega
        rw [← hsub]; exact hB_lo.le
      have hB0_pos : 0 < c * A ^ (N - 2) := mul_pos hc0 (pow_pos hA0 _)
      have hN17 : (17 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
      have hc_inv : c ^ (-1 : ℝ) ≤ (73 / 100 : ℝ)⁻¹ := by
        rw [Real.rpow_neg_one]
        exact inv_anti₀ (by norm_num) hc_ge
      have hA_neg12 : A ^ (-(12 : ℕ) : ℝ) ≤ ((11 / 10 : ℝ) ^ 12)⁻¹ := by
        rw [rpow_neg_nat_eq_inv_pow hA0.le]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hA_ge 12)
      -- Bound on A * R ^ (-15)
      have hA_term : A * R ^ (-15 : ℝ) ≤ (73 / 100 : ℝ)⁻¹ * ((11 / 10 : ℝ) ^ 12)⁻¹ := by
        have h1 : R ^ (-15 : ℝ) = B ^ (-(15 : ℝ) / (N : ℝ)) := by
          rw [← Real.rpow_mul hB0.le]; congr 1; ring
        have h2 : B ^ (-(15 : ℝ) / (N : ℝ)) ≤ (c * A ^ (N - 2)) ^ (-(15 : ℝ) / (N : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hB0_pos hB_lo' (div_nonpos_of_nonpos_of_nonneg (by norm_num) hN_pos.le)
        have h3 : (c * A ^ (N - 2)) ^ (-(15 : ℝ) / (N : ℝ)) =
            c ^ (-(15 : ℝ) / (N : ℝ)) * A ^ (-(15 : ℝ) * ((N - 2 : ℕ) : ℝ) / (N : ℝ)) := by
          rw [Real.mul_rpow hc0.le (pow_nonneg hA0.le _), ← Real.rpow_natCast,
            ← Real.rpow_mul hA0.le]
          congr 2; ring
        have h4 : A * A ^ (-(15 : ℝ) * ((N - 2 : ℕ) : ℝ) / (N : ℝ)) =
            A ^ (-14 + 30 / (N : ℝ)) := by
          calc A * A ^ (-(15 : ℝ) * ((N - 2 : ℕ) : ℝ) / (N : ℝ))
              = A ^ (1 : ℝ) * A ^ (-(15 : ℝ) * ((N - 2 : ℕ) : ℝ) / (N : ℝ)) := by rw [Real.rpow_one]
            _ = A ^ (1 + -(15 : ℝ) * ((N - 2 : ℕ) : ℝ) / (N : ℝ)) := (Real.rpow_add hA0 _ _).symm
            _ = A ^ (-14 + 30 / (N : ℝ)) := by
                congr 1
                have hN2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
                  rw [Nat.cast_sub (by omega)]; norm_num
                rw [hN2]; field_simp [hN_pos.ne']; ring
        have hc_b : c ^ (-(15 : ℝ) / (N : ℝ)) ≤ (73 / 100 : ℝ)⁻¹ := by
          refine le_trans (Real.rpow_le_rpow_of_exponent_ge hc0 hc1.le ?_) hc_inv
          rw [neg_div, le_neg, neg_neg, div_le_one hN_pos]; linarith
        have hA_b : A ^ (-14 + 30 / (N : ℝ)) ≤ ((11 / 10 : ℝ) ^ 12)⁻¹ := by
          refine le_trans (Real.rpow_le_rpow_of_exponent_le hA1.le ?_) hA_neg12
          have hdiv : 30 / (N : ℝ) ≤ 30 / 17 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN17
          norm_num; linarith
        calc A * R ^ (-15 : ℝ) = A * B ^ (-(15 : ℝ) / (N : ℝ)) := by rw [h1]
          _ ≤ A * (c * A ^ (N - 2)) ^ (-(15 : ℝ) / (N : ℝ)) := by gcongr
          _ = c ^ (-(15 : ℝ) / (N : ℝ)) * (A * A ^ (-(15 : ℝ) * ((N - 2 : ℕ) : ℝ) / (N : ℝ))) := by
              rw [h3]; ring
          _ = c ^ (-(15 : ℝ) / (N : ℝ)) * A ^ (-14 + 30 / (N : ℝ)) := by rw [h4]
          _ ≤ (73 / 100 : ℝ)⁻¹ * ((11 / 10 : ℝ) ^ 12)⁻¹ :=
              mul_le_mul hc_b hA_b (Real.rpow_nonneg hA0.le _) (by positivity)
      -- Bound on B * R ^ (1 - 16 * k)
      have hB_term : B * R ^ ((1 - 16 * (k : ℤ) : ℤ) : ℝ) ≤
          (73 / 100 : ℝ)⁻¹ * ((11 / 10 : ℝ) ^ 12)⁻¹ := by
        have h1 : B * R ^ ((1 - 16 * (k : ℤ) : ℤ) : ℝ) = B ^ (-(14 : ℝ) / (N : ℝ)) := by
          rw [← Real.rpow_mul hB0.le]
          calc B * B ^ (1 / (N : ℝ) * ((1 - 16 * (k : ℤ) : ℤ) : ℝ))
              = B ^ (1 : ℝ) * B ^ (1 / (N : ℝ) * ((1 - 16 * (k : ℤ) : ℤ) : ℝ)) := by rw [Real.rpow_one]
            _ = B ^ (1 + 1 / (N : ℝ) * ((1 - 16 * (k : ℤ) : ℤ) : ℝ)) := (Real.rpow_add hB0 _ _).symm
            _ = B ^ (-(14 : ℝ) / (N : ℝ)) := by
                congr 1
                have hNk : ((1 - 16 * (k : ℤ) : ℤ) : ℝ) = -((N : ℝ) + 14) := by
                  have : (1 : ℤ) - 16 * (k : ℤ) = -((N : ℤ) + 14) := by omega
                  exact_mod_cast this
                rw [hNk]; field_simp [hN_pos.ne']; ring
        have h2 : B ^ (-(14 : ℝ) / (N : ℝ)) ≤ (c * A ^ (N - 2)) ^ (-(14 : ℝ) / (N : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hB0_pos hB_lo' (div_nonpos_of_nonpos_of_nonneg (by norm_num) hN_pos.le)
        have h3 : (c * A ^ (N - 2)) ^ (-(14 : ℝ) / (N : ℝ)) =
            c ^ (-(14 : ℝ) / (N : ℝ)) * A ^ (-14 + 28 / (N : ℝ)) := by
          rw [Real.mul_rpow hc0.le (pow_nonneg hA0.le _), ← Real.rpow_natCast,
            ← Real.rpow_mul hA0.le]
          congr 2
          have hN2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
            rw [Nat.cast_sub (by omega)]; norm_num
          rw [hN2]; field_simp [hN_pos.ne']; ring
        have hc_b : c ^ (-(14 : ℝ) / (N : ℝ)) ≤ (73 / 100 : ℝ)⁻¹ := by
          refine le_trans (Real.rpow_le_rpow_of_exponent_ge hc0 hc1.le ?_) hc_inv
          rw [neg_div, le_neg, neg_neg, div_le_one hN_pos]; linarith
        have hA_b : A ^ (-14 + 28 / (N : ℝ)) ≤ ((11 / 10 : ℝ) ^ 12)⁻¹ := by
          refine le_trans (Real.rpow_le_rpow_of_exponent_le hA1.le ?_) hA_neg12
          have hdiv : 28 / (N : ℝ) ≤ 28 / 17 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN17
          norm_num; linarith
        calc B * R ^ ((1 - 16 * (k : ℤ) : ℤ) : ℝ) = B ^ (-(14 : ℝ) / (N : ℝ)) := h1
          _ ≤ (c * A ^ (N - 2)) ^ (-(14 : ℝ) / (N : ℝ)) := h2
          _ = c ^ (-(14 : ℝ) / (N : ℝ)) * A ^ (-14 + 28 / (N : ℝ)) := h3
          _ ≤ (73 / 100 : ℝ)⁻¹ * ((11 / 10 : ℝ) ^ 12)⁻¹ :=
              mul_le_mul hc_b hA_b (Real.rpow_nonneg hA0.le _) (by positivity)
      have hnum : (73 / 100 : ℝ)⁻¹ * ((11 / 10 : ℝ) ^ 12)⁻¹ +
          (73 / 100 : ℝ)⁻¹ * ((11 / 10 : ℝ) ^ 12)⁻¹ ≤ 1 := by norm_num
      linarith

/-! ## Two positive coefficients and one large negative coefficient (`a₁ x₁ + a₂ x₂ = c x₃`) -/

private lemma avoidsThree_two_pos_large_neg_of_params {a₁ a₂ c : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hc : 0 < c)
    {R : ℝ} {k : ℕ} (hR : 1 < R)
    (hRD : R ≤ (c : ℝ) / ((a₁ : ℝ) + (a₂ : ℝ)))
    (hRA : (c : ℝ) / (a₂ : ℝ) ≤ R ^ (15 : ℕ))
    (hRB : (c : ℝ) / (a₁ : ℝ) ≤ R ^ (16 * k + 15))
    (hsum : 1 ≤ k → R ^ (16 * k + 1) / ((c : ℝ) / (a₁ : ℝ)) +
      R / ((c : ℝ) / (a₂ : ℝ)) ≤ 1) :
    AvoidsThree a₁ a₂ (-c) 16 := by
  refine ⟨logCol16 R, fun x y z hx hy hz hxy hyz heq => ?_⟩
  have ha₁' : (0 : ℝ) < a₁ := Int.cast_pos.mpr ha₁
  have ha₂' : (0 : ℝ) < a₂ := Int.cast_pos.mpr ha₂
  have hc' : (0 : ℝ) < c := Int.cast_pos.mpr hc
  have hx' : (0 : ℝ) < x := Nat.cast_pos.mpr hx
  have hy' : (0 : ℝ) < y := Nat.cast_pos.mpr hy
  have hz' : (0 : ℝ) < z := Nat.cast_pos.mpr hz
  set A : ℝ := (c : ℝ) / (a₂ : ℝ)
  set B : ℝ := (c : ℝ) / (a₁ : ℝ)
  have hA0 : 0 < A := div_pos hc' ha₂'
  have hB0 : 0 < B := div_pos hc' ha₁'
  have hreal : (z : ℝ) = (x : ℝ) / B + (y : ℝ) / A := by
    have h1 : (a₁ : ℝ) * (x : ℝ) + (a₂ : ℝ) * (y : ℝ) = (c : ℝ) * (z : ℝ) := by
      have : a₁ * (x : ℤ) + a₂ * (y : ℤ) = c * (z : ℤ) := by linarith
      exact_mod_cast this
    dsimp only [A, B]
    field_simp [ne_of_gt ha₁', ne_of_gt ha₂', ne_of_gt hc']
    linarith
  have hby_le : logBucket R y ≤ logBucket R z := by
    by_contra hgt
    obtain ⟨q, hq⟩ := dvd_logBucket_sub hyz
    have hge16 : (16 : ℤ) ≤ logBucket R y - logBucket R z := by omega
    have hy_gt := ratio_gt_of_bucket_ge hR hy hz hge16
    have hr15 : R ^ ((16 - 1 : ℤ) : ℝ) = R ^ (15 : ℕ) := by
      rw [← Real.rpow_natCast]; norm_num
    rw [hr15] at hy_gt
    have hAy : A * (z : ℝ) < (y : ℝ) := lt_of_le_of_lt (by gcongr) hy_gt
    have hlt_z : (y : ℝ) < (z : ℝ) * A := by
      have hxB : 0 < (x : ℝ) / B := div_pos hx' hB0
      exact (div_lt_iff₀ hA0).mp (by linarith)
    linarith
  have hy_lt : (y : ℝ) < R * (z : ℝ) := by
    simpa using ratio_lt_of_bucket_le hR hy hz (show logBucket R y - logBucket R z ≤ 0 by omega)
  have hbx_gt : logBucket R z < logBucket R x := by
    by_contra hle
    have hx_lt : (x : ℝ) < R * (z : ℝ) := by
      simpa using ratio_lt_of_bucket_le hR hx hz (show logBucket R x - logBucket R z ≤ 0 by omega)
    have hlt : (z : ℝ) < (1 / B + 1 / A) * R * (z : ℝ) := by
      calc (z : ℝ) = (x : ℝ) / B + (y : ℝ) / A := hreal
        _ < (R * (z : ℝ)) / B + (R * (z : ℝ)) / A := by gcongr
        _ = (1 / B + 1 / A) * R * (z : ℝ) := by ring
    have h1BA : (1 / B + 1 / A) * R ≤ 1 := by
      have heq_D : 1 / B + 1 / A = ((a₁ : ℝ) + (a₂ : ℝ)) / (c : ℝ) := by
        dsimp only [A, B]
        field_simp [ne_of_gt ha₁', ne_of_gt ha₂', ne_of_gt hc']
      rw [heq_D]
      have hmul : (((a₁ : ℝ) + (a₂ : ℝ)) / (c : ℝ)) * R ≤
          (((a₁ : ℝ) + (a₂ : ℝ)) / (c : ℝ)) * ((c : ℝ) / ((a₁ : ℝ) + (a₂ : ℝ))) := by gcongr
      have hcancel : (((a₁ : ℝ) + (a₂ : ℝ)) / (c : ℝ)) * ((c : ℝ) / ((a₁ : ℝ) + (a₂ : ℝ))) = 1 := by
        field_simp [ne_of_gt hc', ne_of_gt (add_pos ha₁' ha₂')]
      linarith
    have : (1 / B + 1 / A) * R * (z : ℝ) ≤ 1 * (z : ℝ) := by gcongr
    linarith
  obtain ⟨q, hq⟩ := dvd_logBucket_sub (hxy.trans hyz)
  have hq_pos : 1 ≤ q := by omega
  have hq_le : q ≤ (k : ℤ) := by
    by_contra hgt
    have hge : 16 * ((k : ℤ) + 1) ≤ logBucket R x - logBucket R z := by omega
    have hx_gt := ratio_gt_of_bucket_ge hR hx hz hge
    have hrk : R ^ ((16 * ((k : ℤ) + 1) - 1 : ℤ) : ℝ) = R ^ (16 * k + 15) := by
      rw [← Real.rpow_natCast]; congr 1; push_cast; ring
    rw [hrk] at hx_gt
    have hBx : B * (z : ℝ) < (x : ℝ) := lt_of_le_of_lt (by gcongr) hx_gt
    have hlt_z : (x : ℝ) < (z : ℝ) * B := by
      have hyA : 0 < (y : ℝ) / A := div_pos hy' hA0
      exact (div_lt_iff₀ hB0).mp (by linarith)
    linarith
  have hk1 : 1 ≤ k := by omega
  have hx_lt : (x : ℝ) < R ^ (16 * k + 1) * (z : ℝ) := by
    have h := ratio_lt_of_bucket_le hR hx hz (show logBucket R x - logBucket R z ≤ 16 * (k : ℤ) by omega)
    have hrk : R ^ ((16 * (k : ℤ) + 1 : ℤ) : ℝ) = R ^ (16 * k + 1) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    rwa [hrk] at h
  have hlt : (z : ℝ) < (R ^ (16 * k + 1) / B + R / A) * (z : ℝ) := by
    calc (z : ℝ) = (x : ℝ) / B + (y : ℝ) / A := hreal
      _ < (R ^ (16 * k + 1) * (z : ℝ)) / B + (R * (z : ℝ)) / A := by gcongr
      _ = (R ^ (16 * k + 1) / B + R / A) * (z : ℝ) := by ring
  have hle : (R ^ (16 * k + 1) / B + R / A) * (z : ℝ) ≤ 1 * (z : ℝ) := by
    have hs := hsum hk1
    gcongr
  linarith

/-- Logarithmic 16-colouring for `a₁ x₁ + a₂ x₂ = c x₃` with `0 < a₁ ≤ a₂` and `c / (a₁ + a₂) ≥ 7 / 5`. -/
theorem avoidsThree_arch_two_pos_large_neg {a₁ a₂ c : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hc : 0 < c) (h₁₂ : a₁ ≤ a₂)
    (hD_int : 7 * (a₁ + a₂) ≤ 5 * c) :
    AvoidsThree a₁ a₂ (-c) 16 := by
  have ha₁' : (0 : ℝ) < a₁ := Int.cast_pos.mpr ha₁
  have ha₂' : (0 : ℝ) < a₂ := Int.cast_pos.mpr ha₂
  have hc' : (0 : ℝ) < c := Int.cast_pos.mpr hc
  have hsum_pos : (0 : ℝ) < (a₁ : ℝ) + (a₂ : ℝ) := by linarith
  set D : ℝ := (c : ℝ) / ((a₁ : ℝ) + (a₂ : ℝ))
  set A : ℝ := (c : ℝ) / (a₂ : ℝ)
  set B : ℝ := (c : ℝ) / (a₁ : ℝ)
  have hD_ge : (7 / 5 : ℝ) ≤ D := by
    rw [le_div_iff₀ hsum_pos]
    have : (7 : ℝ) * ((a₁ : ℝ) + (a₂ : ℝ)) ≤ (5 : ℝ) * (c : ℝ) := by exact_mod_cast hD_int
    linarith
  have hD1 : 1 < D := by linarith
  have hD0 : 0 < D := by linarith
  have hA_le_2D : A ≤ 2 * D := by
    have h12' : (a₁ : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast h₁₂
    have : (a₁ : ℝ) + (a₂ : ℝ) ≤ 2 * (a₂ : ℝ) := by linarith
    have hmul : (c : ℝ) * ((a₁ : ℝ) + (a₂ : ℝ)) ≤ 2 * (c : ℝ) * (a₂ : ℝ) := by nlinarith
    rw [show 2 * D = (2 * (c : ℝ)) / ((a₁ : ℝ) + (a₂ : ℝ)) by ring,
      div_le_div_iff₀ ha₂' hsum_pos]
    linarith
  have hD_lt_A : D < A := div_lt_div_of_pos_left hc' ha₂' (by linarith)
  by_cases hB0 : B ≤ D ^ (15 : ℕ)
  · refine avoidsThree_two_pos_large_neg_of_params ha₁ ha₂ hc (k := 0) hD1 le_rfl ?_ (by simpa using hB0) (by omega)
    have hD14 : (2 : ℝ) ≤ D ^ (14 : ℕ) :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hD_ge 14)
    have : 2 * D ≤ D ^ (15 : ℕ) := by
      calc 2 * D ≤ D ^ 14 * D := by gcongr
        _ = D ^ 15 := by ring
    linarith
  · push Not at hB0
    set R₁ : ℝ := D ^ ((15 : ℝ) / 31)
    set R₂ : ℝ := D ^ ((3 : ℝ) / 4)
    have hR₁_gt1 : 1 < R₁ := Real.one_lt_rpow hD1 (by norm_num)
    have hR₁_le_R₂ : R₁ ≤ R₂ := Real.rpow_le_rpow_of_exponent_le hD1.le (by norm_num)
    have hR₁_pow31 : R₁ ^ (31 : ℕ) = D ^ (15 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le, ← Real.rpow_natCast]
      congr 1; norm_num
    have hoverlap : R₁ ^ (31 + 16) ≤ R₂ ^ (31 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le, ← Real.rpow_mul hD0.le]
      exact Real.rpow_le_rpow_of_exponent_le hD1.le (by norm_num)
    obtain ⟨j, hj_lo, hj_hi⟩ := exists_covering_step hR₁_gt1 hR₁_le_R₂ hoverlap (by rwa [hR₁_pow31])
    set k : ℕ := j + 1
    set s : ℕ := 16 * k + 15
    have hs_eq : s = 31 + 16 * j := by omega
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hB_pos : 0 < B := div_pos hc' ha₁'
    set R : ℝ := B ^ (1 / (s : ℝ))
    have hRs : R ^ s = B := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le, one_div_mul_cancel hs_pos.ne',
        Real.rpow_one]
    have hR_ge_R₁ : R₁ ≤ R := by
      by_contra hlt; push Not at hlt
      have : R ^ s < R₁ ^ s := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hB_pos.le _) (by omega)
      rw [hRs, hs_eq] at this; linarith
    have hR_le_R₂ : R ≤ R₂ := by
      by_contra hgt; push Not at hgt
      have : R₂ ^ s < R ^ s := pow_lt_pow_left₀ hgt (by linarith) (by omega)
      rw [hRs, hs_eq] at this; linarith
    have hR1 : 1 < R := lt_of_lt_of_le hR₁_gt1 hR_ge_R₁
    have hR0 : 0 < R := by linarith
    have hR₂_le_D : R₂ ≤ D := by
      calc R₂ = D ^ ((3 : ℝ) / 4) := rfl
        _ ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1.le (by norm_num)
        _ = D := Real.rpow_one D
    refine avoidsThree_two_pos_large_neg_of_params ha₁ ha₂ hc (k := k) hR1 (le_trans hR_le_R₂ hR₂_le_D) ?_
      (by rw [hRs]) (fun _ => ?_)
    · -- A ≤ 2 * D ≤ D * D ^ 6 ≤ D ^ (225 / 31) = R₁ ^ 15 ≤ R ^ 15
      have h2D_le : 2 * D ≤ R₁ ^ (15 : ℕ) := by
        have h1 : D ^ (7 : ℕ) ≤ R₁ ^ (15 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le]
          exact Real.rpow_le_rpow_of_exponent_le hD1.le (by norm_num)
        have hD6 : (2 : ℝ) ≤ D ^ (6 : ℕ) :=
          le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hD_ge 6)
        have h2D7 : 2 * D ≤ D ^ (7 : ℕ) := by
          calc 2 * D ≤ D ^ 6 * D := by gcongr
            _ = D ^ 7 := by ring
        exact le_trans h2D7 h1
      exact le_trans (le_trans hA_le_2D h2D_le) (pow_le_pow_left₀ (by linarith) hR_ge_R₁ 15)
    · have hterm1 : R ^ (16 * k + 1) / B = R ^ (-14 : ℝ) := by
        have hRs' : B = R ^ (16 * k + 1) * R ^ (14 : ℕ) := by
          rw [← hRs, show s = (16 * k + 1) + 14 by omega, pow_add]
        rw [hRs', div_mul_eq_div_div, div_self (pow_ne_zero _ hR0.ne'), one_div,
          show (-14 : ℝ) = -((14 : ℕ) : ℝ) by norm_num, rpow_neg_nat_eq_inv_pow hR0.le]
      have hterm2 : R / A ≤ R / D := div_le_div_of_nonneg_left hR0.le hD0 hD_lt_A.le
      rw [hterm1]
      set Rm : ℝ := D ^ ((5 : ℝ) / 8)
      rcases le_total R Rm with hle_m | hge_m
      · have h1 : R ^ (-14 : ℝ) ≤ (7 / 5 : ℝ) ^ (-(20 : ℝ) / 3) := by
          have ha : R ^ (-14 : ℝ) ≤ R₁ ^ (-14 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) hR_ge_R₁ (by norm_num)
          have hb : R₁ ^ (-14 : ℝ) ≤ D ^ (-(20 : ℝ) / 3) := by
            rw [← Real.rpow_mul hD0.le]
            exact Real.rpow_le_rpow_of_exponent_le hD1.le (by norm_num)
          exact le_trans (le_trans ha hb)
            (Real.rpow_le_rpow_of_nonpos (by norm_num) hD_ge (by norm_num))
        have h2 : R / D ≤ (7 / 5 : ℝ) ^ (-(3 : ℝ) / 8) := by
          have ha : R / D ≤ Rm / D := div_le_div_of_nonneg_right hle_m hD0.le
          have hb : Rm / D = D ^ (-(3 : ℝ) / 8) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hD0]; congr 1; norm_num
          exact le_trans (by rwa [hb] at ha)
            (Real.rpow_le_rpow_of_nonpos (by norm_num) hD_ge (by norm_num))
        have hn1 : (7 / 5 : ℝ) ^ (-(20 : ℝ) / 3) < 1 / 9 :=
          inv_rpow_lt_of_one_lt (7 / 5) (1 / 9) 20 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hn2 : (7 / 5 : ℝ) ^ (-(3 : ℝ) / 8) < 8 / 9 :=
          inv_rpow_lt_of_one_lt (7 / 5) (8 / 9) 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        dsimp only [A] at hterm2
        linarith
      · have h1 : R ^ (-14 : ℝ) ≤ (7 / 5 : ℝ) ^ (-(17 : ℝ) / 2) := by
          have ha : R ^ (-14 : ℝ) ≤ Rm ^ (-14 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hD0 _) hge_m (by norm_num)
          have hb : Rm ^ (-14 : ℝ) ≤ D ^ (-(17 : ℝ) / 2) := by
            rw [← Real.rpow_mul hD0.le]
            exact Real.rpow_le_rpow_of_exponent_le hD1.le (by norm_num)
          exact le_trans (le_trans ha hb)
            (Real.rpow_le_rpow_of_nonpos (by norm_num) hD_ge (by norm_num))
        have h2 : R / D ≤ (7 / 5 : ℝ) ^ (-(1 : ℝ) / 4) := by
          have ha : R / D ≤ R₂ / D := div_le_div_of_nonneg_right hR_le_R₂ hD0.le
          have hb : R₂ / D = D ^ (-(1 : ℝ) / 4) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hD0]; congr 1; norm_num
          exact le_trans (by rwa [hb] at ha)
            (Real.rpow_le_rpow_of_nonpos (by norm_num) hD_ge (by norm_num))
        have hn1 : (7 / 5 : ℝ) ^ (-(17 : ℝ) / 2) < 1 / 16 :=
          inv_rpow_lt_of_one_lt (7 / 5) (1 / 16) 17 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hn2 : (7 / 5 : ℝ) ^ (-(1 : ℝ) / 4) < 15 / 16 := by
          simpa using inv_rpow_lt_of_one_lt (7 / 5) (15 / 16) 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        dsimp only [A] at hterm2
        linarith

/-! ## Alternating signs (`a₁ x₁ + a₃ x₃ = a₂ x₂` with `a₂ / a₁ ≥ 7 / 4` and `a₃ / a₂ ≥ 7 / 5`) -/

private lemma avoidsThree_alternating_small_lower_ratio_of_params {a₁ a₂ a₃ : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    {R : ℝ} {k : ℕ} (hR : 1 < R) (hk : 1 ≤ k)
    (hRA : (a₂ : ℝ) / (a₁ : ℝ) ≤ R ^ (15 : ℕ))
    (hRB : R ^ (16 * (k - 1) + 1) ≤ (a₃ : ℝ) / (a₂ : ℝ))
    (hsum : R / ((a₂ : ℝ) / (a₁ : ℝ)) +
      ((a₃ : ℝ) / (a₂ : ℝ)) * R ^ ((1 - 16 * (k : ℤ) : ℤ) : ℝ) ≤ 1) :
    AvoidsThree a₁ (-a₂) a₃ 16 := by
  refine ⟨logCol16 R, fun x y z hx hy hz hxy hyz heq => ?_⟩
  have ha₁' : (0 : ℝ) < a₁ := Int.cast_pos.mpr ha₁
  have ha₂' : (0 : ℝ) < a₂ := Int.cast_pos.mpr ha₂
  have ha₃' : (0 : ℝ) < a₃ := Int.cast_pos.mpr ha₃
  have hx' : (0 : ℝ) < x := Nat.cast_pos.mpr hx
  have hy' : (0 : ℝ) < y := Nat.cast_pos.mpr hy
  have hz' : (0 : ℝ) < z := Nat.cast_pos.mpr hz
  set A : ℝ := (a₂ : ℝ) / (a₁ : ℝ)
  set B : ℝ := (a₃ : ℝ) / (a₂ : ℝ)
  have hA0 : 0 < A := div_pos ha₂' ha₁'
  have hB0 : 0 < B := div_pos ha₃' ha₂'
  have hreal : (y : ℝ) = (x : ℝ) / A + B * (z : ℝ) := by
    have h1 : (a₁ : ℝ) * (x : ℝ) + (a₃ : ℝ) * (z : ℝ) = (a₂ : ℝ) * (y : ℝ) := by
      have : a₁ * (x : ℤ) + a₃ * (z : ℤ) = a₂ * (y : ℤ) := by linarith
      exact_mod_cast this
    dsimp only [A, B]
    field_simp [ne_of_gt ha₁', ne_of_gt ha₂']
    linarith
  have hgt_z : R ^ ((16 * ((k - 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) * (z : ℝ) < (y : ℝ) := by
    have h1 : R ^ ((16 * ((k - 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) = R ^ (16 * (k - 1) + 1) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    rw [h1]
    have hBz : R ^ (16 * (k - 1) + 1) * (z : ℝ) ≤ B * (z : ℝ) := by gcongr
    have hxA : 0 < (x : ℝ) / A := div_pos hx' hA0
    linarith
  have hb_z : 16 * (k : ℤ) ≤ logBucket R y - logBucket R z := by
    have h := bucket_sub_ge_of_gt hR hy hz hyz hgt_z
    have hk_eq : ((k - 1 : ℕ) : ℤ) + 1 = (k : ℤ) := by omega
    rwa [hk_eq] at h
  have hz_bd : (z : ℝ) < R ^ ((1 - 16 * (k : ℤ) : ℤ) : ℝ) * (y : ℝ) :=
    lt_mul_inv_rpow_of_bucket_ge hR hy hz hb_z
  have hbx_le : logBucket R x ≤ logBucket R y := by
    by_contra hgt
    obtain ⟨q, hq⟩ := dvd_logBucket_sub hxy
    have hge16 : (16 : ℤ) ≤ logBucket R x - logBucket R y := by omega
    have hx_gt := ratio_gt_of_bucket_ge hR hx hy hge16
    have hr15 : R ^ ((16 - 1 : ℤ) : ℝ) = R ^ (15 : ℕ) := by
      rw [← Real.rpow_natCast]; norm_num
    rw [hr15] at hx_gt
    have hAx : A * (y : ℝ) < (x : ℝ) := lt_of_le_of_lt (by gcongr) hx_gt
    have hlt_y : (x : ℝ) < (y : ℝ) * A := by
      have hBz : 0 < B * (z : ℝ) := mul_pos hB0 hz'
      exact (div_lt_iff₀ hA0).mp (by linarith)
    linarith
  have hx_lt : (x : ℝ) < R * (y : ℝ) := by
    simpa using ratio_lt_of_bucket_le hR hx hy (show logBucket R x - logBucket R y ≤ 0 by omega)
  have hlt : (y : ℝ) < (R / A + B * R ^ ((1 - 16 * (k : ℤ) : ℤ) : ℝ)) * (y : ℝ) := by
    calc (y : ℝ) = (x : ℝ) / A + B * (z : ℝ) := hreal
      _ < (R * (y : ℝ)) / A + B * (R ^ ((1 - 16 * (k : ℤ) : ℤ) : ℝ) * (y : ℝ)) := by gcongr
      _ = (R / A + B * R ^ ((1 - 16 * (k : ℤ) : ℤ) : ℝ)) * (y : ℝ) := by ring
  have hle : (R / A + B * R ^ ((1 - 16 * (k : ℤ) : ℤ) : ℝ)) * (y : ℝ) ≤ 1 * (y : ℝ) := by gcongr
  linarith

private lemma avoidsThree_alternating_small_upper_ratio_of_params {a₁ a₂ a₃ : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    {R : ℝ} {k : ℕ} (hR : 1 < R)
    (hRB : R ≤ (a₃ : ℝ) / (a₂ : ℝ))
    (hRA : (a₂ : ℝ) / (a₁ : ℝ) ≤ R ^ (16 * k + 15))
    (hsum : R ^ (16 * k + 1) / ((a₂ : ℝ) / (a₁ : ℝ)) +
      ((a₃ : ℝ) / (a₂ : ℝ)) * R ^ (-15 : ℝ) ≤ 1) :
    AvoidsThree a₁ (-a₂) a₃ 16 := by
  refine ⟨logCol16 R, fun x y z hx hy hz hxy hyz heq => ?_⟩
  have ha₁' : (0 : ℝ) < a₁ := Int.cast_pos.mpr ha₁
  have ha₂' : (0 : ℝ) < a₂ := Int.cast_pos.mpr ha₂
  have ha₃' : (0 : ℝ) < a₃ := Int.cast_pos.mpr ha₃
  have hx' : (0 : ℝ) < x := Nat.cast_pos.mpr hx
  have hy' : (0 : ℝ) < y := Nat.cast_pos.mpr hy
  have hz' : (0 : ℝ) < z := Nat.cast_pos.mpr hz
  set A : ℝ := (a₂ : ℝ) / (a₁ : ℝ)
  set B : ℝ := (a₃ : ℝ) / (a₂ : ℝ)
  have hA0 : 0 < A := div_pos ha₂' ha₁'
  have hB0 : 0 < B := div_pos ha₃' ha₂'
  have hreal : (y : ℝ) = (x : ℝ) / A + B * (z : ℝ) := by
    have h1 : (a₁ : ℝ) * (x : ℝ) + (a₃ : ℝ) * (z : ℝ) = (a₂ : ℝ) * (y : ℝ) := by
      have : a₁ * (x : ℤ) + a₃ * (z : ℤ) = a₂ * (y : ℤ) := by linarith
      exact_mod_cast this
    dsimp only [A, B]
    field_simp [ne_of_gt ha₁', ne_of_gt ha₂']
    linarith
  have hgt_z : R ^ ((16 * (0 : ℤ) + 1 : ℤ) : ℝ) * (z : ℝ) < (y : ℝ) := by
    have h1 : R ^ ((16 * (0 : ℤ) + 1 : ℤ) : ℝ) = R := by norm_num
    rw [h1]
    have hBz : R * (z : ℝ) ≤ B * (z : ℝ) := by gcongr
    have hxA : 0 < (x : ℝ) / A := div_pos hx' hA0
    linarith
  have hb_z : (16 : ℤ) ≤ logBucket R y - logBucket R z := by
    simpa using bucket_sub_ge_of_gt hR hy hz hyz hgt_z
  have hz_bd : (z : ℝ) < R ^ (-15 : ℝ) * (y : ℝ) := by
    simpa using lt_mul_inv_rpow_of_bucket_ge hR hy hz hb_z
  have hbx_le : logBucket R x - logBucket R y ≤ 16 * (k : ℤ) := by
    by_contra hgt
    obtain ⟨q, hq⟩ := dvd_logBucket_sub hxy
    have hge : 16 * ((k : ℤ) + 1) ≤ logBucket R x - logBucket R y := by omega
    have hx_gt := ratio_gt_of_bucket_ge hR hx hy hge
    have hrk : R ^ ((16 * ((k : ℤ) + 1) - 1 : ℤ) : ℝ) = R ^ (16 * k + 15) := by
      rw [← Real.rpow_natCast]; congr 1; push_cast; ring
    rw [hrk] at hx_gt
    have hAx : A * (y : ℝ) < (x : ℝ) := lt_of_le_of_lt (by gcongr) hx_gt
    have hlt_y : (x : ℝ) < (y : ℝ) * A := by
      have hBz : 0 < B * (z : ℝ) := mul_pos hB0 hz'
      exact (div_lt_iff₀ hA0).mp (by linarith)
    linarith
  have hx_lt : (x : ℝ) < R ^ (16 * k + 1) * (y : ℝ) := by
    have h := ratio_lt_of_bucket_le hR hx hy hbx_le
    have hrk : R ^ ((16 * (k : ℤ) + 1 : ℤ) : ℝ) = R ^ (16 * k + 1) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    rwa [hrk] at h
  have hlt : (y : ℝ) < (R ^ (16 * k + 1) / A + B * R ^ (-15 : ℝ)) * (y : ℝ) := by
    calc (y : ℝ) = (x : ℝ) / A + B * (z : ℝ) := hreal
      _ < (R ^ (16 * k + 1) * (y : ℝ)) / A + B * (R ^ (-15 : ℝ) * (y : ℝ)) := by gcongr
      _ = (R ^ (16 * k + 1) / A + B * R ^ (-15 : ℝ)) * (y : ℝ) := by ring
  have hle : (R ^ (16 * k + 1) / A + B * R ^ (-15 : ℝ)) * (y : ℝ) ≤ 1 * (y : ℝ) := by gcongr
  linarith

/-- Logarithmic 16-colouring for `a₁ x₁ + a₃ x₃ = a₂ x₂` with `0 < a₁, a₂, a₃`, `a₂ / a₁ ≥ 7 / 4`,
and `a₃ / a₂ ≥ 7 / 5`. -/
theorem avoidsThree_arch_alternating_signs {a₁ a₂ a₃ : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hA_int : 7 * a₁ ≤ 4 * a₂) (hB_int : 7 * a₂ ≤ 5 * a₃) :
    AvoidsThree a₁ (-a₂) a₃ 16 := by
  have ha₁' : (0 : ℝ) < a₁ := Int.cast_pos.mpr ha₁
  have ha₂' : (0 : ℝ) < a₂ := Int.cast_pos.mpr ha₂
  set A : ℝ := (a₂ : ℝ) / (a₁ : ℝ)
  set B : ℝ := (a₃ : ℝ) / (a₂ : ℝ)
  have hA_ge : (7 / 4 : ℝ) ≤ A := by
    rw [le_div_iff₀ ha₁']
    have : (7 : ℝ) * (a₁ : ℝ) ≤ (4 : ℝ) * (a₂ : ℝ) := by exact_mod_cast hA_int
    linarith
  have hB_ge : (7 / 5 : ℝ) ≤ B := by
    rw [le_div_iff₀ ha₂']
    have : (7 : ℝ) * (a₂ : ℝ) ≤ (5 : ℝ) * (a₃ : ℝ) := by exact_mod_cast hB_int
    linarith
  have hA1 : 1 < A := by linarith
  have hA0 : 0 < A := by linarith
  have hB1 : 1 < B := by linarith
  have hB0 : 0 < B := by linarith
  rcases le_total A B with hAB | hBA
  · -- Lower ratio smaller than upper ratio: A ≤ B, with A ≥ 7 / 4
    by_cases hB_small : B ≤ A ^ ((34 : ℝ) / 5)
    · set R : ℝ := A ^ ((4 : ℝ) / 5)
      have hR1 : 1 < R := Real.one_lt_rpow hA1 (by norm_num)
      have hRA : A ≤ R ^ (15 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]
        calc A = A ^ (1 : ℝ) := (Real.rpow_one A).symm
          _ ≤ A ^ ((4 : ℝ) / 5 * (15 : ℕ)) := Real.rpow_le_rpow_of_exponent_le hA1.le (by norm_num)
      have hRB : R ^ (16 * (1 - 1) + 1) ≤ B := by
        calc R ^ (16 * (1 - 1) + 1) = A ^ ((4 : ℝ) / 5) := by simp [R]
          _ ≤ A ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA1.le (by norm_num)
          _ = A := Real.rpow_one A
          _ ≤ B := hAB
      refine avoidsThree_alternating_small_lower_ratio_of_params ha₁ ha₂ ha₃ (k := 1) hR1 le_rfl hRA hRB ?_
      have h1 : R / A = A ^ (-(1 : ℝ) / 5) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hA0]; congr 1; norm_num
      have h2 : B * R ^ ((1 - 16 * (1 : ℤ) : ℤ) : ℝ) ≤ ((7 / 4 : ℝ) ^ 5)⁻¹ := by
        have hR15 : R ^ ((1 - 16 * (1 : ℤ) : ℤ) : ℝ) = A ^ (-12 : ℝ) := by
          rw [← Real.rpow_mul hA0.le]; congr 1; norm_num
        rw [hR15]
        have hle5 : B * A ^ (-12 : ℝ) ≤ A ^ (-(5 : ℕ) : ℝ) := by
          calc B * A ^ (-12 : ℝ) ≤ A ^ ((34 : ℝ) / 5) * A ^ (-12 : ℝ) := by gcongr
            _ = A ^ ((34 : ℝ) / 5 + (-12 : ℝ)) := (Real.rpow_add hA0 _ _).symm
            _ ≤ A ^ (-(5 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hA1.le (by norm_num)
        rw [rpow_neg_nat_eq_inv_pow hA0.le] at hle5
        exact le_trans hle5 (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hA_ge 5))
      have hm1 : A ^ (-(1 : ℝ) / 5) ≤ (7 / 4 : ℝ) ^ (-(1 : ℝ) / 5) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hA_ge (by norm_num)
      have hn1 : (7 / 4 : ℝ) ^ (-(1 : ℝ) / 5) < 9 / 10 := by
        simpa using inv_rpow_lt_of_one_lt (7 / 4) (9 / 10) 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hn2 : ((7 / 4 : ℝ) ^ 5)⁻¹ < 1 / 10 := by norm_num
      dsimp only [A, B] at h1 h2
      norm_num at h2 hn2 ⊢
      linarith
    · push Not at hB_small
      set R₁ : ℝ := A ^ ((2 : ℝ) / 5)
      set R₂ : ℝ := A ^ ((4 : ℝ) / 5)
      have hR₁_gt1 : 1 < R₁ := Real.one_lt_rpow hA1 (by norm_num)
      have hR₁₂ : R₁ ≤ R₂ := Real.rpow_le_rpow_of_exponent_le hA1.le (by norm_num)
      have hR₁_17 : R₁ ^ (17 : ℕ) = A ^ ((34 : ℝ) / 5) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]; congr 1; norm_num
      have hoverlap : R₁ ^ (17 + 16) ≤ R₂ ^ (17 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hA0.le, ← Real.rpow_mul hA0.le]
        exact Real.rpow_le_rpow_of_exponent_le hA1.le (by norm_num)
      obtain ⟨j, hj_lo, hj_hi⟩ := exists_covering_step hR₁_gt1 hR₁₂ hoverlap (by rwa [hR₁_17])
      set k : ℕ := j + 2
      set s : ℕ := 16 * (k - 1) + 1
      have hs_eq : s = 17 + 16 * j := by omega
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      set R : ℝ := B ^ (1 / (s : ℝ))
      have hRs : R ^ s = B := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hB0.le, one_div_mul_cancel hs_pos.ne',
          Real.rpow_one]
      have hR_ge_R₁ : R₁ ≤ R := by
        by_contra hlt; push Not at hlt
        have : R ^ s < R₁ ^ s := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hB0.le _) (by omega)
        rw [hRs, hs_eq] at this; linarith
      have hR_le_R₂ : R ≤ R₂ := by
        by_contra hgt; push Not at hgt
        have : R₂ ^ s < R ^ s := pow_lt_pow_left₀ hgt (by linarith) (by omega)
        rw [hRs, hs_eq] at this; linarith
      have hR1 : 1 < R := lt_of_lt_of_le hR₁_gt1 hR_ge_R₁
      have hR0 : 0 < R := by linarith
      have hRA : A ≤ R ^ (15 : ℕ) := by
        have h1 : A ≤ R₁ ^ (15 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]
          calc A = A ^ (1 : ℝ) := (Real.rpow_one A).symm
            _ ≤ A ^ ((2 : ℝ) / 5 * (15 : ℕ)) := Real.rpow_le_rpow_of_exponent_le hA1.le (by norm_num)
        exact le_trans h1 (pow_le_pow_left₀ (by linarith) hR_ge_R₁ 15)
      refine avoidsThree_alternating_small_lower_ratio_of_params ha₁ ha₂ ha₃ (k := k) hR1 (by omega) hRA
        (by rw [hRs]) ?_
      have hterm2 : B * R ^ ((1 - 16 * (k : ℤ) : ℤ) : ℝ) = R ^ (-14 : ℝ) := by
        rw [← hRs, ← Real.rpow_natCast, ← Real.rpow_add hR0]
        congr 1
        have : (s : ℤ) + (1 - 16 * (k : ℤ)) = -14 := by omega
        exact_mod_cast this
      rw [hterm2]
      have h1 : R / A ≤ (7 / 4 : ℝ) ^ (-(1 : ℝ) / 5) := by
        have ha : R / A ≤ R₂ / A := div_le_div_of_nonneg_right hR_le_R₂ hA0.le
        have hb : R₂ / A = A ^ (-(1 : ℝ) / 5) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hA0]; congr 1; norm_num
        exact le_trans (by rwa [hb] at ha)
          (Real.rpow_le_rpow_of_nonpos (by norm_num) hA_ge (by norm_num))
      have h2 : R ^ (-14 : ℝ) ≤ ((7 / 4 : ℝ) ^ 5)⁻¹ := by
        have ha : R ^ (-14 : ℝ) ≤ R₁ ^ (-14 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hR_ge_R₁ (by norm_num)
        have hb : R₁ ^ (-14 : ℝ) ≤ A ^ (-(5 : ℕ) : ℝ) := by
          rw [← Real.rpow_mul hA0.le]
          exact Real.rpow_le_rpow_of_exponent_le hA1.le (by norm_num)
        rw [rpow_neg_nat_eq_inv_pow hA0.le] at hb
        exact le_trans (le_trans ha hb) (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hA_ge 5))
      have hn1 : (7 / 4 : ℝ) ^ (-(1 : ℝ) / 5) < 9 / 10 := by
        simpa using inv_rpow_lt_of_one_lt (7 / 4) (9 / 10) 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hn2 : ((7 / 4 : ℝ) ^ 5)⁻¹ < 1 / 10 := by norm_num
      dsimp only [A] at h1
      linarith
  · -- Upper ratio smaller than lower ratio: B ≤ A, with B ≥ 7 / 5
    by_cases hA_1 : A ≤ B ^ (2 : ℕ)
    · set R : ℝ := B ^ ((1 : ℝ) / 2)
      have hR1 : 1 < R := Real.one_lt_rpow hB1 (by norm_num)
      have hRB : R ≤ B := by
        calc R = B ^ ((1 : ℝ) / 2) := rfl
          _ ≤ B ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB1.le (by norm_num)
          _ = B := Real.rpow_one B
      have hRA : A ≤ R ^ (16 * 0 + 15) := by
        have h1 : B ^ (2 : ℕ) ≤ R ^ (15 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hB0.le]
          exact Real.rpow_le_rpow_of_exponent_le hB1.le (by norm_num)
        exact le_trans hA_1 (by simpa using h1)
      refine avoidsThree_alternating_small_upper_ratio_of_params ha₁ ha₂ ha₃ (k := 0) hR1 hRB hRA ?_
      have h1 : R ^ (16 * 0 + 1) / A ≤ (7 / 5 : ℝ) ^ (-(1 : ℝ) / 2) := by
        have ha : R ^ (16 * 0 + 1) / A ≤ B ^ (-(1 : ℝ) / 2) := by
          calc R ^ (16 * 0 + 1) / A = R / A := by simp
            _ ≤ R / B := div_le_div_of_nonneg_left (by linarith) hB0 hBA
            _ = B ^ (-(1 : ℝ) / 2) := by
                rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hB0]; congr 1; norm_num
        exact le_trans ha (Real.rpow_le_rpow_of_nonpos (by norm_num) hB_ge (by norm_num))
      have h2 : B * R ^ (-15 : ℝ) ≤ ((7 / 5 : ℝ) ^ 6)⁻¹ := by
        have ha : B * R ^ (-15 : ℝ) ≤ B ^ (-(6 : ℕ) : ℝ) := by
          rw [← Real.rpow_mul hB0.le]
          calc B * B ^ ((1 : ℝ) / 2 * (-15 : ℝ))
              = B ^ (1 : ℝ) * B ^ ((1 : ℝ) / 2 * (-15 : ℝ)) := by rw [Real.rpow_one]
            _ = B ^ (1 + (1 : ℝ) / 2 * (-15 : ℝ)) := (Real.rpow_add hB0 _ _).symm
            _ ≤ B ^ (-(6 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hB1.le (by norm_num)
        rw [rpow_neg_nat_eq_inv_pow hB0.le] at ha
        exact le_trans ha (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hB_ge 6))
      have hn1 : (7 / 5 : ℝ) ^ (-(1 : ℝ) / 2) < 6 / 7 := by
        simpa using inv_rpow_lt_of_one_lt (7 / 5) (6 / 7) 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hn2 : ((7 / 5 : ℝ) ^ 6)⁻¹ < 1 / 7 := by norm_num
      dsimp only [A, B] at h1 h2
      linarith
    · push Not at hA_1
      by_cases hA_2 : A ≤ B ^ ((45 : ℝ) / 4)
      · set R : ℝ := B ^ ((3 : ℝ) / 4)
        have hR1 : 1 < R := Real.one_lt_rpow hB1 (by norm_num)
        have hRB : R ≤ B := by
          calc R = B ^ ((3 : ℝ) / 4) := rfl
            _ ≤ B ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB1.le (by norm_num)
            _ = B := Real.rpow_one B
        have hRA : A ≤ R ^ (16 * 0 + 15) := by
          have h1 : R ^ (15 : ℕ) = B ^ ((45 : ℝ) / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hB0.le]; congr 1; norm_num
          simpa [h1] using hA_2
        refine avoidsThree_alternating_small_upper_ratio_of_params ha₁ ha₂ ha₃ (k := 0) hR1 hRB hRA ?_
        have h1 : R ^ (16 * 0 + 1) / A ≤ (7 / 5 : ℝ) ^ (-(5 : ℝ) / 4) := by
          have ha : R ^ (16 * 0 + 1) / A ≤ B ^ (-(5 : ℝ) / 4) := by
            calc R ^ (16 * 0 + 1) / A = R / A := by simp
              _ ≤ R / B ^ (2 : ℕ) := div_le_div_of_nonneg_left (by linarith) (pow_pos hB0 2) hA_1.le
              _ = B ^ (-(5 : ℝ) / 4) := by
                  rw [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg hB0.le,
                    ← Real.rpow_add hB0]
                  congr 1; norm_num
          exact le_trans ha (Real.rpow_le_rpow_of_nonpos (by norm_num) hB_ge (by norm_num))
        have h2 : B * R ^ (-15 : ℝ) ≤ ((7 / 5 : ℝ) ^ 5)⁻¹ := by
          have ha : B * R ^ (-15 : ℝ) ≤ B ^ (-(5 : ℕ) : ℝ) := by
            rw [← Real.rpow_mul hB0.le]
            calc B * B ^ ((3 : ℝ) / 4 * (-15 : ℝ))
                = B ^ (1 : ℝ) * B ^ ((3 : ℝ) / 4 * (-15 : ℝ)) := by rw [Real.rpow_one]
              _ = B ^ (1 + (3 : ℝ) / 4 * (-15 : ℝ)) := (Real.rpow_add hB0 _ _).symm
              _ ≤ B ^ (-(5 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hB1.le (by norm_num)
          rw [rpow_neg_nat_eq_inv_pow hB0.le] at ha
          exact le_trans ha (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hB_ge 5))
        have hn1 : (7 / 5 : ℝ) ^ (-(5 : ℝ) / 4) < 3 / 4 :=
          inv_rpow_lt_of_one_lt (7 / 5) (3 / 4) 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hn2 : ((7 / 5 : ℝ) ^ 5)⁻¹ < 1 / 4 := by norm_num
        dsimp only [A, B] at h1 h2
        linarith
      · push Not at hA_2
        set R₁ : ℝ := B ^ ((45 : ℝ) / 124)
        set R₂ : ℝ := B ^ ((3 : ℝ) / 4)
        have hR₁_gt1 : 1 < R₁ := Real.one_lt_rpow hB1 (by norm_num)
        have hR₁₂ : R₁ ≤ R₂ := Real.rpow_le_rpow_of_exponent_le hB1.le (by norm_num)
        have hR₁_31 : R₁ ^ (31 : ℕ) = B ^ ((45 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hB0.le]; congr 1; norm_num
        have hoverlap : R₁ ^ (31 + 16) ≤ R₂ ^ (31 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hB0.le,
            ← Real.rpow_mul hB0.le]
          exact Real.rpow_le_rpow_of_exponent_le hB1.le (by norm_num)
        obtain ⟨j, hj_lo, hj_hi⟩ := exists_covering_step hR₁_gt1 hR₁₂ hoverlap (by rwa [hR₁_31])
        set k : ℕ := j + 1
        set s : ℕ := 16 * k + 15
        have hs_eq : s = 31 + 16 * j := by omega
        have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
        set R : ℝ := A ^ (1 / (s : ℝ))
        have hRs : R ^ s = A := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le, one_div_mul_cancel hs_pos.ne',
            Real.rpow_one]
        have hR_ge_R₁ : R₁ ≤ R := by
          by_contra hlt; push Not at hlt
          have : R ^ s < R₁ ^ s := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hA0.le _) (by omega)
          rw [hRs, hs_eq] at this; linarith
        have hR_le_R₂ : R ≤ R₂ := by
          by_contra hgt; push Not at hgt
          have : R₂ ^ s < R ^ s := pow_lt_pow_left₀ hgt (by linarith) (by omega)
          rw [hRs, hs_eq] at this; linarith
        have hR1 : 1 < R := lt_of_lt_of_le hR₁_gt1 hR_ge_R₁
        have hR0 : 0 < R := by linarith
        have hR₂_le_B : R₂ ≤ B := by
          calc R₂ = B ^ ((3 : ℝ) / 4) := rfl
            _ ≤ B ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB1.le (by norm_num)
            _ = B := Real.rpow_one B
        refine avoidsThree_alternating_small_upper_ratio_of_params ha₁ ha₂ ha₃ (k := k) hR1
          (le_trans hR_le_R₂ hR₂_le_B) (by rw [hRs]) ?_
        have hterm1 : R ^ (16 * k + 1) / A = R ^ (-14 : ℝ) := by
          have hRs' : A = R ^ (16 * k + 1) * R ^ (14 : ℕ) := by
            rw [← hRs, show s = (16 * k + 1) + 14 by omega, pow_add]
          rw [hRs', div_mul_eq_div_div, div_self (pow_ne_zero _ hR0.ne'), one_div,
            show (-14 : ℝ) = -((14 : ℕ) : ℝ) by norm_num, rpow_neg_nat_eq_inv_pow hR0.le]
        rw [hterm1]
        have h1 : R ^ (-14 : ℝ) ≤ ((7 / 5 : ℝ) ^ 5)⁻¹ := by
          have ha : R ^ (-14 : ℝ) ≤ R₁ ^ (-14 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) hR_ge_R₁ (by norm_num)
          have hb : R₁ ^ (-14 : ℝ) ≤ B ^ (-(5 : ℕ) : ℝ) := by
            rw [← Real.rpow_mul hB0.le]
            exact Real.rpow_le_rpow_of_exponent_le hB1.le (by norm_num)
          rw [rpow_neg_nat_eq_inv_pow hB0.le] at hb
          exact le_trans (le_trans ha hb) (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hB_ge 5))
        have h2 : B * R ^ (-15 : ℝ) ≤ ((7 / 5 : ℝ) ^ 4)⁻¹ := by
          have ha : R ^ (-15 : ℝ) ≤ R₁ ^ (-15 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) hR_ge_R₁ (by norm_num)
          have hb : B * R₁ ^ (-15 : ℝ) ≤ B ^ (-(4 : ℕ) : ℝ) := by
            rw [← Real.rpow_mul hB0.le]
            calc B * B ^ ((45 : ℝ) / 124 * (-15 : ℝ))
                = B ^ (1 : ℝ) * B ^ ((45 : ℝ) / 124 * (-15 : ℝ)) := by rw [Real.rpow_one]
              _ = B ^ (1 + (45 : ℝ) / 124 * (-15 : ℝ)) := (Real.rpow_add hB0 _ _).symm
              _ ≤ B ^ (-(4 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hB1.le (by norm_num)
          rw [rpow_neg_nat_eq_inv_pow hB0.le] at hb
          have hc_le : B * R ^ (-15 : ℝ) ≤ B * R₁ ^ (-15 : ℝ) := by gcongr
          exact le_trans (le_trans hc_le hb) (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hB_ge 4))
        have hnum : ((7 / 5 : ℝ) ^ 5)⁻¹ + ((7 / 5 : ℝ) ^ 4)⁻¹ ≤ 1 := by norm_num
        linarith

end TruthMines.RadoBoundedness
