module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TruthMines.Results.RadoBoundedness.Defs

/-!
# Two-Base Product and Logarithmic 12-Colouring Lemmas

This module proves the Archimedean 12-colouring lemmas for homogeneous three-variable linear
equations `a₁ x₁ + a₂ x₂ + a₃ x₃ = 0` over positive integers, using two constructions:

1. **Two-base product logarithmic colourings**
   `n ↦ (⌊log_{R₁} n⌋ mod M₁, ⌊log_{R₂} n⌋ mod M₂) ∈ Fin (M₁ * M₂)` with `(M₁, M₂) ∈ {(3, 4), (4, 3)}`.
   These eliminate all large-ratio mixed-sign regimes in closed algebraic form without any
   multi-scale covering loop:
   - `avoidsThree_prod34_one_pos_two_neg` and `avoidsThree_prod43_one_pos_two_neg`
   - `avoidsThree_prod34_two_pos_one_neg`
   - `avoidsThree_prod34_alternating`, `avoidsThree_prod43_alternating`, and
     `avoidsThree_prod34_alternating_swap`
2. **Single-base logarithmic 12-colourings** `n ↦ ⌊log_R n⌋ mod 12` (including a two-sided
   bucket-difference argument at `k = 1`):
   - `avoidsThree_arch12_alternating_box`: handles `a₁ x₁ + a₃ x₃ = a₂ x₂` whenever
     `a₂ / a₁ ≥ 31 / 20` and `a₃ / a₂ ≥ 3 / 2` (using a single constant base `R = 34 / 25` on
     the surviving compact box).
   - `avoidsThree_arch12_two_pos_large_neg`: handles `a₁ x₁ + a₂ x₂ = c x₃` (`0 < a₁ ≤ a₂`)
     whenever `c / (a₁ + a₂) ≥ 5 / 4`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

/-! ## Parametric logarithmic colouring engine -/

/-- The logarithmic bucket index `⌊log_R n⌋` for `n : ℕ`. -/
noncomputable def logBucket (R : ℝ) (n : ℕ) : ℤ :=
  Int.floor (Real.logb R (n : ℝ))

/-- The `M`-colouring `n ↦ ⌊log_R n⌋ mod M` for any `M > 0`. -/
noncomputable def logCol (M : ℕ) (hM : 0 < M) (R : ℝ) (n : ℕ) : Fin M :=
  ⟨(logBucket R n % (M : ℤ)).toNat, by
    have hM' : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
    have hnn : 0 ≤ logBucket R n % (M : ℤ) := Int.emod_nonneg _ (ne_of_gt hM')
    have hlt : logBucket R n % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos _ hM'
    omega⟩

/-- The two-base product `(M₁ * M₂)`-colouring combining `logCol M₁ R₁` and `logCol M₂ R₂`. -/
noncomputable def prodLogCol (M₁ M₂ : ℕ) (h₁ : 0 < M₁) (h₂ : 0 < M₂)
    (R₁ R₂ : ℝ) (n : ℕ) : Fin (M₁ * M₂) :=
  ⟨(logCol M₁ h₁ R₁ n).val * M₂ + (logCol M₂ h₂ R₂ n).val, by
    have hlt₁ := (logCol M₁ h₁ R₁ n).isLt
    have hlt₂ := (logCol M₂ h₂ R₂ n).isLt
    calc (logCol M₁ h₁ R₁ n).val * M₂ + (logCol M₂ h₂ R₂ n).val
        < (logCol M₁ h₁ R₁ n).val * M₂ + M₂ := by omega
      _ = ((logCol M₁ h₁ R₁ n).val + 1) * M₂ := by ring
      _ ≤ M₁ * M₂ := Nat.mul_le_mul_right M₂ hlt₁⟩

private lemma prodLogCol_eq_left {M₁ M₂ : ℕ} {h₁ : 0 < M₁} {h₂ : 0 < M₂}
    {R₁ R₂ : ℝ} {x y : ℕ}
    (h : prodLogCol M₁ M₂ h₁ h₂ R₁ R₂ x = prodLogCol M₁ M₂ h₁ h₂ R₁ R₂ y) :
    logCol M₁ h₁ R₁ x = logCol M₁ h₁ R₁ y := by
  have hval : (logCol M₁ h₁ R₁ x).val * M₂ + (logCol M₂ h₂ R₂ x).val =
      (logCol M₁ h₁ R₁ y).val * M₂ + (logCol M₂ h₂ R₂ y).val := congrArg Fin.val h
  have hdiv : ((logCol M₁ h₁ R₁ x).val * M₂ + (logCol M₂ h₂ R₂ x).val) / M₂ =
      ((logCol M₁ h₁ R₁ y).val * M₂ + (logCol M₂ h₂ R₂ y).val) / M₂ := congrArg (· / M₂) hval
  rw [mul_comm _ M₂, mul_comm _ M₂, Nat.mul_add_div h₂, Nat.mul_add_div h₂,
    Nat.div_eq_of_lt (logCol M₂ h₂ R₂ x).isLt,
    Nat.div_eq_of_lt (logCol M₂ h₂ R₂ y).isLt, add_zero, add_zero] at hdiv
  exact Fin.ext hdiv

private lemma prodLogCol_eq_right {M₁ M₂ : ℕ} {h₁ : 0 < M₁} {h₂ : 0 < M₂}
    {R₁ R₂ : ℝ} {x y : ℕ}
    (h : prodLogCol M₁ M₂ h₁ h₂ R₁ R₂ x = prodLogCol M₁ M₂ h₁ h₂ R₁ R₂ y) :
    logCol M₂ h₂ R₂ x = logCol M₂ h₂ R₂ y := by
  have hval : (logCol M₁ h₁ R₁ x).val * M₂ + (logCol M₂ h₂ R₂ x).val =
      (logCol M₁ h₁ R₁ y).val * M₂ + (logCol M₂ h₂ R₂ y).val := congrArg Fin.val h
  have hmod : ((logCol M₁ h₁ R₁ x).val * M₂ + (logCol M₂ h₂ R₂ x).val) % M₂ =
      ((logCol M₁ h₁ R₁ y).val * M₂ + (logCol M₂ h₂ R₂ y).val) % M₂ := congrArg (· % M₂) hval
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt (logCol M₂ h₂ R₂ x).isLt,
    Nat.mod_eq_of_lt (logCol M₂ h₂ R₂ y).isLt] at hmod
  exact Fin.ext hmod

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

private lemma dvd_logBucket_sub {M : ℕ} {hM : 0 < M} {R : ℝ} {x y : ℕ}
    (hcol : logCol M hM R x = logCol M hM R y) :
    (M : ℤ) ∣ logBucket R x - logBucket R y := by
  have hM' : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
  have hval : (logBucket R x % (M : ℤ)).toNat = (logBucket R y % (M : ℤ)).toNat :=
    congrArg Fin.val hcol
  have hx_nn : 0 ≤ logBucket R x % (M : ℤ) := Int.emod_nonneg _ (ne_of_gt hM')
  have hy_nn : 0 ≤ logBucket R y % (M : ℤ) := Int.emod_nonneg _ (ne_of_gt hM')
  have hmod : logBucket R x % (M : ℤ) = logBucket R y % (M : ℤ) := by omega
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

/-- A monochromatic ratio below the next logarithmic band lies below the base. -/
lemma step_ratio_lt {M : ℕ} {hM : 0 < M} {R : ℝ} (hR : 1 < R)
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hcol : logCol M hM R x = logCol M hM R y)
    (hlt : (x : ℝ) < R ^ (M - 1) * (y : ℝ)) : (x : ℝ) < R * (y : ℝ) := by
  have hle : logBucket R x - logBucket R y ≤ 0 := by
    by_contra hgt
    obtain ⟨q, hq⟩ := dvd_logBucket_sub hcol
    have hgeM : (M : ℤ) ≤ logBucket R x - logBucket R y := by
      have : 1 ≤ q := by nlinarith
      nlinarith
    have hbig := ratio_gt_of_bucket_ge hR hx hy hgeM
    have hpow : R ^ (((M : ℤ) - 1 : ℤ) : ℝ) = R ^ (M - 1) := by
      rw [← Real.rpow_natCast]; congr 1
      have : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by omega
      exact_mod_cast this.symm
    rw [hpow] at hbig
    linarith
  simpa using ratio_lt_of_bucket_le hR hx hy hle

/-- A monochromatic ratio above the base lies above the next logarithmic band. -/
lemma step_ratio_gt {M : ℕ} {hM : 0 < M} {R : ℝ} (hR : 1 < R)
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hcol : logCol M hM R x = logCol M hM R y)
    (hgt : R * (y : ℝ) < (x : ℝ)) : R ^ (M - 1) * (y : ℝ) < (x : ℝ) := by
  have hgeM : (M : ℤ) ≤ logBucket R x - logBucket R y := by
    obtain ⟨q, hq⟩ := dvd_logBucket_sub hcol
    have hnot : ¬ (logBucket R x - logBucket R y ≤ 0) := by
      intro hle
      have hsm := ratio_lt_of_bucket_le hR hx hy hle
      simp at hsm
      linarith
    have : 1 ≤ q := by nlinarith
    nlinarith
  have hbig := ratio_gt_of_bucket_ge hR hx hy hgeM
  have hpow : R ^ (((M : ℤ) - 1 : ℤ) : ℝ) = R ^ (M - 1) := by
    rw [← Real.rpow_natCast]; congr 1
    have : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by omega
    exact_mod_cast this.symm
  rwa [hpow] at hbig

/-! ## Universal two-base product 12-colouring lemmas -/

/-- General two-base product avoidance engine for `c₁ x₁ + c₂ x₂ = c₃ x₃` (`c₁, c₂, c₃ > 0`),
expressed in normalized ratios `B = c₃ / c₁` and `A = c₃ / c₂`.
If `logCol M₁ R₁` forces `x₂ / (A * x₃) < δ` and `logCol M₂ R₂` forbids
`B * (1 - δ) * x₃ < x₁ < B * x₃`, then `prodLogCol M₁ M₂ R₁ R₂` avoids monochromatic solutions. -/
private lemma avoidsThree_prod_engine {c₁ c₂ c₃ : ℤ} {M₁ M₂ : ℕ}
    (h₁ : 0 < M₁) (h₂ : 0 < M₂) (h12 : M₁ * M₂ = 12)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    {R₁ R₂ δ : ℝ}
    (hstep1 : ∀ x₂ x₃ : ℕ, 0 < x₂ → 0 < x₃ →
      logCol M₁ h₁ R₁ x₂ = logCol M₁ h₁ R₁ x₃ →
      (x₂ : ℝ) < ((c₃ : ℝ) / (c₂ : ℝ)) * (x₃ : ℝ) →
      (x₂ : ℝ) / ((c₃ : ℝ) / (c₂ : ℝ)) < δ * (x₃ : ℝ))
    (hstep2 : ∀ x₁ x₃ : ℕ, 0 < x₁ → 0 < x₃ →
      logCol M₂ h₂ R₂ x₁ = logCol M₂ h₂ R₂ x₃ →
      ((c₃ : ℝ) / (c₁ : ℝ)) * (1 - δ) * (x₃ : ℝ) < (x₁ : ℝ) →
      (x₁ : ℝ) < ((c₃ : ℝ) / (c₁ : ℝ)) * (x₃ : ℝ) → False) :
    AvoidsThree c₁ c₂ (-c₃) 12 := by
  refine ⟨fun n => Fin.cast h12 (prodLogCol M₁ M₂ h₁ h₂ R₁ R₂ n),
    fun x₁ x₂ x₃ hx₁ hx₂ hx₃ h12_eq h23_eq heq => ?_⟩
  have h12' : prodLogCol M₁ M₂ h₁ h₂ R₁ R₂ x₁ = prodLogCol M₁ M₂ h₁ h₂ R₁ R₂ x₂ :=
    Fin.ext (by simpa using congrArg Fin.val h12_eq)
  have h23' : prodLogCol M₁ M₂ h₁ h₂ R₁ R₂ x₂ = prodLogCol M₁ M₂ h₁ h₂ R₁ R₂ x₃ :=
    Fin.ext (by simpa using congrArg Fin.val h23_eq)
  have h13' : prodLogCol M₁ M₂ h₁ h₂ R₁ R₂ x₁ = prodLogCol M₁ M₂ h₁ h₂ R₁ R₂ x₃ :=
    h12'.trans h23'
  have hc₁' : (0 : ℝ) < c₁ := Int.cast_pos.mpr hc₁
  have hc₂' : (0 : ℝ) < c₂ := Int.cast_pos.mpr hc₂
  have hc₃' : (0 : ℝ) < c₃ := Int.cast_pos.mpr hc₃
  have hx₁' : (0 : ℝ) < x₁ := Nat.cast_pos.mpr hx₁
  have hx₂' : (0 : ℝ) < x₂ := Nat.cast_pos.mpr hx₂
  set B : ℝ := (c₃ : ℝ) / (c₁ : ℝ)
  set A : ℝ := (c₃ : ℝ) / (c₂ : ℝ)
  have hB0 : 0 < B := div_pos hc₃' hc₁'
  have hA0 : 0 < A := div_pos hc₃' hc₂'
  have hreal : (x₃ : ℝ) = (x₁ : ℝ) / B + (x₂ : ℝ) / A := by
    have hlin : (c₁ : ℝ) * (x₁ : ℝ) + (c₂ : ℝ) * (x₂ : ℝ) = (c₃ : ℝ) * (x₃ : ℝ) := by
      have : c₁ * (x₁ : ℤ) + c₂ * (x₂ : ℤ) = c₃ * (x₃ : ℤ) := by linarith
      exact_mod_cast this
    dsimp only [A, B]
    field_simp [hc₁'.ne', hc₂'.ne', hc₃'.ne']
    linarith
  have hx₂_lt : (x₂ : ℝ) < A * (x₃ : ℝ) := by
    have : 0 < (x₁ : ℝ) / B := div_pos hx₁' hB0
    have hlt : (x₂ : ℝ) / A < (x₃ : ℝ) := by linarith
    linarith [(div_lt_iff₀ hA0).mp hlt]
  have hx₁_lt : (x₁ : ℝ) < B * (x₃ : ℝ) := by
    have : 0 < (x₂ : ℝ) / A := div_pos hx₂' hA0
    have hlt : (x₁ : ℝ) / B < (x₃ : ℝ) := by linarith
    linarith [(div_lt_iff₀ hB0).mp hlt]
  have hδ := hstep1 x₂ x₃ hx₂ hx₃ (prodLogCol_eq_left h23') hx₂_lt
  have hx₁_gt : B * (1 - δ) * (x₃ : ℝ) < (x₁ : ℝ) := by
    have h1 : (1 - δ) * (x₃ : ℝ) < (x₁ : ℝ) / B := by linarith
    have h2 := (lt_div_iff₀ hB0).mp h1
    linarith
  exact hstep2 x₁ x₃ hx₁ hx₃ (prodLogCol_eq_right h13') hx₁_gt hx₁_lt

private lemma step1_of_lt_one {M₁ : ℕ} (h₁ : 2 ≤ M₁) {A : ℝ} (hA0 : 0 < A) (hA1 : A < 1) :
    ∀ x₂ x₃ : ℕ, 0 < x₂ → 0 < x₃ →
      logCol M₁ (by omega) A⁻¹ x₂ = logCol M₁ (by omega) A⁻¹ x₃ →
      (x₂ : ℝ) < A * (x₃ : ℝ) →
      (x₂ : ℝ) / A < A ^ (M₁ - 2) * (x₃ : ℝ) := by
  intro x₂ x₃ hx₂ hx₃ hcol hlt
  have hR : 1 < A⁻¹ := one_lt_inv₀ hA0 |>.mpr hA1
  have hgt : A⁻¹ * (x₂ : ℝ) < (x₃ : ℝ) := by
    have h1 := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hA0)
    rwa [inv_mul_cancel_left₀ hA0.ne'] at h1
  have hbig := step_ratio_gt hR hx₃ hx₂ hcol.symm hgt
  rw [inv_pow] at hbig
  have hpow_pos : 0 < A ^ (M₁ - 1) := pow_pos hA0 _
  have h1 : (x₂ : ℝ) < A ^ (M₁ - 1) * (x₃ : ℝ) := by
    have h2 := mul_lt_mul_of_pos_left hbig hpow_pos
    rwa [← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul] at h2
  have hpow_split : A ^ (M₁ - 1) = A ^ (M₁ - 2) * A := by
    rw [← pow_succ]; congr 1; omega
  rw [hpow_split] at h1
  exact (div_lt_iff₀ hA0).mpr (by linarith)

private lemma step1_sqrt_of_gt_one {A : ℝ} (hA1 : 1 < A) :
    ∀ x₂ x₃ : ℕ, 0 < x₂ → 0 < x₃ →
      logCol 3 (by norm_num) (Real.sqrt A) x₂ = logCol 3 (by norm_num) (Real.sqrt A) x₃ →
      (x₂ : ℝ) < A * (x₃ : ℝ) →
      (x₂ : ℝ) / A < (Real.sqrt A)⁻¹ * (x₃ : ℝ) := by
  intro x₂ x₃ hx₂ hx₃ hcol hlt
  have hA0 : 0 < A := by linarith
  have hR : 1 < Real.sqrt A := (Real.lt_sqrt (by norm_num)).mpr (by simpa using hA1)
  have hsq : (Real.sqrt A) ^ (3 - 1) = A := by simpa using Real.sq_sqrt hA0.le
  have hsm := step_ratio_lt hR hx₂ hx₃ hcol (by rwa [hsq])
  have hdiv : Real.sqrt A / A = (Real.sqrt A)⁻¹ := by
    have hs : 0 < Real.sqrt A := by linarith
    rw [div_eq_mul_inv]
    apply mul_left_cancel₀ hs.ne'
    rw [← mul_assoc, Real.mul_self_sqrt hA0.le, mul_inv_cancel₀ hA0.ne', mul_inv_cancel₀ hs.ne']
  rw [div_lt_iff₀ hA0]
  calc (x₂ : ℝ) < Real.sqrt A * (x₃ : ℝ) := hsm
    _ = (Real.sqrt A)⁻¹ * (x₃ : ℝ) * A := by
        rw [← hdiv]; field_simp [hA0.ne']

private lemma step2_of_gt_one {M₂ : ℕ} (h₂ : 2 ≤ M₂) {L U : ℝ}
    (hL1 : 1 < L) (hU : U ≤ L ^ (M₂ - 1)) :
    ∀ x₁ x₃ : ℕ, 0 < x₁ → 0 < x₃ →
      logCol M₂ (by omega) L x₁ = logCol M₂ (by omega) L x₃ →
      L * (x₃ : ℝ) < (x₁ : ℝ) → (x₁ : ℝ) < U * (x₃ : ℝ) → False := by
  intro x₁ x₃ hx₁ hx₃ hcol hlo hhi
  have hbig := step_ratio_gt hL1 hx₁ hx₃ hcol hlo
  have hle : U * (x₃ : ℝ) ≤ L ^ (M₂ - 1) * (x₃ : ℝ) := by gcongr
  linarith

private lemma step2_of_lt_one {M₂ : ℕ} (h₂ : 2 ≤ M₂) {L U : ℝ}
    (hU0 : 0 < U) (hU1 : U < 1) (hLU : U ^ (M₂ - 1) ≤ L) :
    ∀ x₁ x₃ : ℕ, 0 < x₁ → 0 < x₃ →
      logCol M₂ (by omega) U⁻¹ x₁ = logCol M₂ (by omega) U⁻¹ x₃ →
      L * (x₃ : ℝ) < (x₁ : ℝ) → (x₁ : ℝ) < U * (x₃ : ℝ) → False := by
  intro x₁ x₃ hx₁ hx₃ hcol hlo hhi
  have hR : 1 < U⁻¹ := one_lt_inv₀ hU0 |>.mpr hU1
  have hgt : U⁻¹ * (x₁ : ℝ) < (x₃ : ℝ) := by
    have h1 := mul_lt_mul_of_pos_left hhi (inv_pos.mpr hU0)
    rwa [inv_mul_cancel_left₀ hU0.ne'] at h1
  have hbig := step_ratio_gt hR hx₃ hx₁ hcol.symm hgt
  rw [inv_pow] at hbig
  have hpow_pos : 0 < U ^ (M₂ - 1) := pow_pos hU0 _
  have h1 : (x₁ : ℝ) < U ^ (M₂ - 1) * (x₃ : ℝ) := by
    have h2 := mul_lt_mul_of_pos_left hbig hpow_pos
    rwa [← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul] at h2
  have hle : U ^ (M₂ - 1) * (x₃ : ℝ) ≤ L * (x₃ : ℝ) := by gcongr
  linarith

/-! ## Six closed-form product 12-colouring corollaries -/

/-- `(3 × 4)` product 12-colouring for `a₁ x₁ = a₂ x₂ + a₃ x₃` when `a₁² a₃ + a₁ a₂² ≤ a₂² a₃`. -/
theorem avoidsThree_prod34_one_pos_two_neg {a₁ a₂ a₃ : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (h₁₂ : a₁ < a₂) (h₁₃ : a₁ < a₃)
    (hineq : a₁ ^ 2 * a₃ + a₁ * a₂ ^ 2 ≤ a₂ ^ 2 * a₃) :
    AvoidsThree a₁ (-a₂) (-a₃) 12 := by
  apply avoidsThree_neg
  rw [show -(-a₂) = a₂ by ring, show -(-a₃) = a₃ by ring]
  apply avoidsThree_swap₁₃
  apply avoidsThree_swap₁₂
  -- Now goal is AvoidsThree a₂ a₃ (-a₁) 12 (i.e. a₂ x₁ + a₃ x₂ = a₁ x₃, B = a₁/a₂, A = a₁/a₃)
  have ha₁' : (0 : ℝ) < a₁ := Int.cast_pos.mpr ha₁
  have ha₂' : (0 : ℝ) < a₂ := Int.cast_pos.mpr ha₂
  have ha₃' : (0 : ℝ) < a₃ := Int.cast_pos.mpr ha₃
  set B : ℝ := (a₁ : ℝ) / (a₂ : ℝ)
  set A : ℝ := (a₁ : ℝ) / (a₃ : ℝ)
  have hA0 : 0 < A := div_pos ha₁' ha₃'
  have hA1 : A < 1 := (div_lt_one ha₃').mpr (by exact_mod_cast h₁₃)
  have hB0 : 0 < B := div_pos ha₁' ha₂'
  have hB1 : B < 1 := (div_lt_one ha₂').mpr (by exact_mod_cast h₁₂)
  have hBA : B ^ 2 + A ≤ 1 := by
    have hc : (a₁ : ℝ) ^ 2 * (a₃ : ℝ) + (a₁ : ℝ) * (a₂ : ℝ) ^ 2 ≤ (a₂ : ℝ) ^ 2 * (a₃ : ℝ) := by
      exact_mod_cast hineq
    dsimp only [A, B]
    have hden : (0 : ℝ) < (a₂ : ℝ) ^ 2 * (a₃ : ℝ) := by positivity
    rw [div_pow, div_add_div _ _ (pow_ne_zero 2 ha₂'.ne') ha₃'.ne', div_le_one hden]
    linarith
  refine avoidsThree_prod_engine (M₁ := 3) (M₂ := 4) (by norm_num) (by norm_num) (by norm_num)
    ha₂ ha₃ ha₁ (R₁ := A⁻¹) (R₂ := B⁻¹) (δ := A ^ (3 - 2))
    (step1_of_lt_one (M₁ := 3) (by norm_num) hA0 hA1)
    (step2_of_lt_one (M₂ := 4) (by norm_num) hB0 hB1 ?_)
  have : B ^ 3 = B * B ^ 2 := by ring
  nlinarith [pow_one A]

/-- `(4 × 3)` product 12-colouring for `a₁ x₁ = a₂ x₂ + a₃ x₃` when `a₁ a₃² + a₁² a₂ ≤ a₂ a₃²`. -/
theorem avoidsThree_prod43_one_pos_two_neg {a₁ a₂ a₃ : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (h₁₂ : a₁ < a₂) (h₁₃ : a₁ < a₃)
    (hineq : a₁ * a₃ ^ 2 + a₁ ^ 2 * a₂ ≤ a₂ * a₃ ^ 2) :
    AvoidsThree a₁ (-a₂) (-a₃) 12 := by
  apply avoidsThree_neg
  rw [show -(-a₂) = a₂ by ring, show -(-a₃) = a₃ by ring]
  apply avoidsThree_swap₁₃
  apply avoidsThree_swap₁₂
  have ha₁' : (0 : ℝ) < a₁ := Int.cast_pos.mpr ha₁
  have ha₂' : (0 : ℝ) < a₂ := Int.cast_pos.mpr ha₂
  have ha₃' : (0 : ℝ) < a₃ := Int.cast_pos.mpr ha₃
  set B : ℝ := (a₁ : ℝ) / (a₂ : ℝ)
  set A : ℝ := (a₁ : ℝ) / (a₃ : ℝ)
  have hA0 : 0 < A := div_pos ha₁' ha₃'
  have hA1 : A < 1 := (div_lt_one ha₃').mpr (by exact_mod_cast h₁₃)
  have hB0 : 0 < B := div_pos ha₁' ha₂'
  have hB1 : B < 1 := (div_lt_one ha₂').mpr (by exact_mod_cast h₁₂)
  have hBA : B + A ^ 2 ≤ 1 := by
    have hc : (a₁ : ℝ) * (a₃ : ℝ) ^ 2 + (a₁ : ℝ) ^ 2 * (a₂ : ℝ) ≤ (a₂ : ℝ) * (a₃ : ℝ) ^ 2 := by
      exact_mod_cast hineq
    dsimp only [A, B]
    have hden : (0 : ℝ) < (a₂ : ℝ) * (a₃ : ℝ) ^ 2 := by positivity
    rw [div_pow, div_add_div _ _ ha₂'.ne' (pow_ne_zero 2 ha₃'.ne'), div_le_one hden]
    linarith
  refine avoidsThree_prod_engine (M₁ := 4) (M₂ := 3) (by norm_num) (by norm_num) (by norm_num)
    ha₂ ha₃ ha₁ (R₁ := A⁻¹) (R₂ := B⁻¹) (δ := A ^ (4 - 2))
    (step1_of_lt_one (M₁ := 4) (by norm_num) hA0 hA1)
    (step2_of_lt_one (M₂ := 3) (by norm_num) hB0 hB1 ?_)
  have : B ^ 2 = B * B := by ring
  nlinarith

/-- `(3 × 4)` product 12-colouring for `a₁ x₁ + a₂ x₂ = c x₃` (`a₁, a₂ < c`) when
`1 ≤ (c / a₁)² * (1 - (√(c / a₂))⁻¹)³`. -/
theorem avoidsThree_prod34_two_pos_one_neg {a₁ a₂ c : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hc : 0 < c)
    (h₁c : a₁ < c) (h₂c : a₂ < c)
    (hineq : 1 ≤ ((c : ℝ) / (a₁ : ℝ)) ^ 2 * (1 - (Real.sqrt ((c : ℝ) / (a₂ : ℝ)))⁻¹) ^ 3) :
    AvoidsThree a₁ a₂ (-c) 12 := by
  have ha₁' : (0 : ℝ) < a₁ := Int.cast_pos.mpr ha₁
  have ha₂' : (0 : ℝ) < a₂ := Int.cast_pos.mpr ha₂
  have hc' : (0 : ℝ) < c := Int.cast_pos.mpr hc
  set B : ℝ := (c : ℝ) / (a₁ : ℝ)
  set A : ℝ := (c : ℝ) / (a₂ : ℝ)
  have hB1 : 1 < B := (one_lt_div ha₁').mpr (by exact_mod_cast h₁c)
  have hA1 : 1 < A := (one_lt_div ha₂').mpr (by exact_mod_cast h₂c)
  have hs1 : 1 < Real.sqrt A := (Real.lt_sqrt (by norm_num)).mpr (by simpa using hA1)
  set δ : ℝ := (Real.sqrt A)⁻¹
  have hδ0 : 0 < δ := inv_pos.mpr (by linarith)
  have hδ1 : δ < 1 := inv_lt_one_of_one_lt₀ hs1
  have hL_gt1 : 1 < B * (1 - δ) := by
    have hpos : 0 < 1 - δ := by linarith
    have h1 : (1 - δ) ^ 3 < (1 - δ) ^ 2 := by
      have hsq : 0 < (1 - δ) ^ 2 := by positivity
      calc (1 - δ) ^ 3 = (1 - δ) ^ 2 * (1 - δ) := by ring
        _ < (1 - δ) ^ 2 * 1 := by gcongr; linarith
        _ = (1 - δ) ^ 2 := mul_one _
    have hsq : 1 < (B * (1 - δ)) ^ 2 := by
      have : (B * (1 - δ)) ^ 2 = B ^ 2 * (1 - δ) ^ 2 := by ring
      have hB2 : 0 < B ^ 2 := by positivity
      nlinarith
    by_contra hle
    push Not at hle
    have hnn : 0 ≤ B * (1 - δ) := by positivity
    nlinarith
  refine avoidsThree_prod_engine (M₁ := 3) (M₂ := 4) (by norm_num) (by norm_num) (by norm_num)
    ha₁ ha₂ hc (R₁ := Real.sqrt A) (R₂ := B * (1 - δ)) (δ := δ)
    (step1_sqrt_of_gt_one hA1)
    (step2_of_gt_one (M₂ := 4) (by norm_num) hL_gt1 ?_)
  have hB0 : 0 < B := by linarith
  have hmul : B ≤ B * (B ^ 2 * (1 - δ) ^ 3) := by nlinarith
  have hpow : (B * (1 - δ)) ^ (4 - 1) = B * (B ^ 2 * (1 - δ) ^ 3) := by ring
  linarith

/-- `(3 × 4)` product 12-colouring for `a₁ x₁ + a₃ x₃ = a₂ x₂` (`0 < a₁ < a₂ < a₃`) when
`a₁² a₃³ ≤ a₂² (a₃ - a₂)³`. -/
theorem avoidsThree_prod34_alternating {a₁ a₂ a₃ : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃)
    (hineq : a₁ ^ 2 * a₃ ^ 3 ≤ a₂ ^ 2 * (a₃ - a₂) ^ 3) :
    AvoidsThree a₁ (-a₂) a₃ 12 := by
  apply avoidsThree_swap₂₃
  -- Goal: AvoidsThree a₁ a₃ (-a₂) 12, B = a₂/a₁ > 1, A = a₂/a₃ < 1
  have ha₁' : (0 : ℝ) < a₁ := Int.cast_pos.mpr ha₁
  have ha₂' : (0 : ℝ) < a₂ := Int.cast_pos.mpr ha₂
  have ha₃' : (0 : ℝ) < a₃ := Int.cast_pos.mpr ha₃
  set B : ℝ := (a₂ : ℝ) / (a₁ : ℝ)
  set A : ℝ := (a₂ : ℝ) / (a₃ : ℝ)
  have hA0 : 0 < A := div_pos ha₂' ha₃'
  have hA1 : A < 1 := (div_lt_one ha₃').mpr (by exact_mod_cast h₂₃)
  have hB1 : 1 < B := (one_lt_div ha₁').mpr (by exact_mod_cast h₁₂)
  have hcond : 1 ≤ B ^ 2 * (1 - A) ^ 3 := by
    have hc : (a₁ : ℝ) ^ 2 * (a₃ : ℝ) ^ 3 ≤ (a₂ : ℝ) ^ 2 * ((a₃ : ℝ) - (a₂ : ℝ)) ^ 3 := by
      exact_mod_cast hineq
    have h1A : 1 - A = ((a₃ : ℝ) - (a₂ : ℝ)) / (a₃ : ℝ) := by
      dsimp only [A]; field_simp [ha₃'.ne']
    rw [h1A]
    dsimp only [B]
    have hden : (0 : ℝ) < (a₁ : ℝ) ^ 2 * (a₃ : ℝ) ^ 3 := by positivity
    rw [div_pow, div_pow, div_mul_div_comm, one_le_div hden]
    exact hc
  have hL_gt1 : 1 < B * (1 - A) := by
    have hpos : 0 < 1 - A := by linarith
    have h1 : (1 - A) ^ 3 < (1 - A) ^ 2 := by
      have hsq : 0 < (1 - A) ^ 2 := by positivity
      calc (1 - A) ^ 3 = (1 - A) ^ 2 * (1 - A) := by ring
        _ < (1 - A) ^ 2 * 1 := by gcongr; linarith
        _ = (1 - A) ^ 2 := mul_one _
    have hB2 : 0 < B ^ 2 := by positivity
    have hsq : 1 < (B * (1 - A)) ^ 2 := by nlinarith
    by_contra hle; push Not at hle
    have hnn : 0 ≤ B * (1 - A) := by positivity
    nlinarith
  refine avoidsThree_prod_engine (M₁ := 3) (M₂ := 4) (by norm_num) (by norm_num) (by norm_num)
    ha₁ ha₃ ha₂ (R₁ := A⁻¹) (R₂ := B * (1 - A)) (δ := A ^ (3 - 2))
    (step1_of_lt_one (M₁ := 3) (by norm_num) hA0 hA1)
    (by
      have hsub : A ^ (3 - 2) = A := by norm_num
      rw [hsub]
      refine step2_of_gt_one (M₂ := 4) (by norm_num) hL_gt1 ?_
      have hB0 : 0 < B := by linarith
      have hpow : (B * (1 - A)) ^ (4 - 1) = B * (B ^ 2 * (1 - A) ^ 3) := by ring
      nlinarith)

/-- `(4 × 3)` product 12-colouring for `a₁ x₁ + a₃ x₃ = a₂ x₂` (`0 < a₁ < a₂ < a₃`) when
`a₁ a₃⁴ ≤ a₂ (a₃² - a₂²)²`. -/
theorem avoidsThree_prod43_alternating {a₁ a₂ a₃ : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃)
    (hineq : a₁ * a₃ ^ 4 ≤ a₂ * (a₃ ^ 2 - a₂ ^ 2) ^ 2) :
    AvoidsThree a₁ (-a₂) a₃ 12 := by
  apply avoidsThree_swap₂₃
  have ha₁' : (0 : ℝ) < a₁ := Int.cast_pos.mpr ha₁
  have ha₂' : (0 : ℝ) < a₂ := Int.cast_pos.mpr ha₂
  have ha₃' : (0 : ℝ) < a₃ := Int.cast_pos.mpr ha₃
  set B : ℝ := (a₂ : ℝ) / (a₁ : ℝ)
  set A : ℝ := (a₂ : ℝ) / (a₃ : ℝ)
  have hA0 : 0 < A := div_pos ha₂' ha₃'
  have hA1 : A < 1 := (div_lt_one ha₃').mpr (by exact_mod_cast h₂₃)
  have hB1 : 1 < B := (one_lt_div ha₁').mpr (by exact_mod_cast h₁₂)
  have hcond : 1 ≤ B * (1 - A ^ 2) ^ 2 := by
    have hc : (a₁ : ℝ) * (a₃ : ℝ) ^ 4 ≤ (a₂ : ℝ) * ((a₃ : ℝ) ^ 2 - (a₂ : ℝ) ^ 2) ^ 2 := by
      exact_mod_cast hineq
    have h1A : 1 - A ^ 2 = ((a₃ : ℝ) ^ 2 - (a₂ : ℝ) ^ 2) / (a₃ : ℝ) ^ 2 := by
      dsimp only [A]; field_simp [ha₃'.ne']
    rw [h1A]
    dsimp only [B]
    have hden : (0 : ℝ) < (a₁ : ℝ) * (a₃ : ℝ) ^ 4 := by positivity
    rw [div_pow, show ((a₃ : ℝ) ^ 2) ^ 2 = (a₃ : ℝ) ^ 4 by ring,
      div_mul_div_comm, one_le_div hden]
    exact hc
  have hL_gt1 : 1 < B * (1 - A ^ 2) := by
    have hpos : 0 < 1 - A ^ 2 := by nlinarith
    have hlt1 : 1 - A ^ 2 < 1 := by nlinarith
    have hB0 : 0 < B := by linarith
    nlinarith
  refine avoidsThree_prod_engine (M₁ := 4) (M₂ := 3) (by norm_num) (by norm_num) (by norm_num)
    ha₁ ha₃ ha₂ (R₁ := A⁻¹) (R₂ := B * (1 - A ^ 2)) (δ := A ^ (4 - 2))
    (step1_of_lt_one (M₁ := 4) (by norm_num) hA0 hA1)
    (by
      have hsub : A ^ (4 - 2) = A ^ 2 := by norm_num
      rw [hsub]
      refine step2_of_gt_one (M₂ := 3) (by norm_num) hL_gt1 ?_
      have hB0 : 0 < B := by linarith
      have hpow : (B * (1 - A ^ 2)) ^ (3 - 1) = B * (B * (1 - A ^ 2) ^ 2) := by ring
      nlinarith)

/-- Swapped `(3 × 4)` product 12-colouring for `a₁ x₁ + a₃ x₃ = a₂ x₂` (`0 < a₁ < a₂ < a₃`) when
`(a₂ / a₃)² + (√(a₂ / a₁))⁻¹ ≤ 1`. -/
theorem avoidsThree_prod34_alternating_swap {a₁ a₂ a₃ : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃)
    (hineq : ((a₂ : ℝ) / (a₃ : ℝ)) ^ 2 + (Real.sqrt ((a₂ : ℝ) / (a₁ : ℝ)))⁻¹ ≤ 1) :
    AvoidsThree a₁ (-a₂) a₃ 12 := by
  apply avoidsThree_swap₂₃
  apply avoidsThree_swap₁₂
  -- Goal: AvoidsThree a₃ a₁ (-a₂) 12, B = a₂/a₃ < 1, A = a₂/a₁ > 1
  have ha₁' : (0 : ℝ) < a₁ := Int.cast_pos.mpr ha₁
  have ha₂' : (0 : ℝ) < a₂ := Int.cast_pos.mpr ha₂
  have ha₃' : (0 : ℝ) < a₃ := Int.cast_pos.mpr ha₃
  set B : ℝ := (a₂ : ℝ) / (a₃ : ℝ)
  set A : ℝ := (a₂ : ℝ) / (a₁ : ℝ)
  have hB0 : 0 < B := div_pos ha₂' ha₃'
  have hB1 : B < 1 := (div_lt_one ha₃').mpr (by exact_mod_cast h₂₃)
  have hA1 : 1 < A := (one_lt_div ha₁').mpr (by exact_mod_cast h₁₂)
  refine avoidsThree_prod_engine (M₁ := 3) (M₂ := 4) (by norm_num) (by norm_num) (by norm_num)
    ha₃ ha₁ ha₂ (R₁ := Real.sqrt A) (R₂ := B⁻¹) (δ := (Real.sqrt A)⁻¹)
    (step1_sqrt_of_gt_one hA1)
    (step2_of_lt_one (M₂ := 4) (by norm_num) hB0 hB1 ?_)
  have : B ^ 3 = B * B ^ 2 := by ring
  nlinarith

/-! ## Single-base logarithmic 12-colouring lemmas (alternating box & large negative) -/

/-- Single-base `logCol 12 R` avoidance for `a₁ x₁ + a₃ x₃ = a₂ x₂` (`0 < a₁, a₂, a₃`) at `k = 0`. -/
private lemma avoidsThree_log12_alternating_k0 {a₁ a₂ a₃ : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    {R : ℝ} (hR : 1 < R)
    (hRB : R ≤ (a₃ : ℝ) / (a₂ : ℝ))
    (hRA : (a₂ : ℝ) / (a₁ : ℝ) ≤ R ^ (11 : ℕ))
    (hsum : R / ((a₂ : ℝ) / (a₁ : ℝ)) + ((a₃ : ℝ) / (a₂ : ℝ)) * (R ^ (11 : ℕ))⁻¹ ≤ 1) :
    AvoidsThree a₁ (-a₂) a₃ 12 := by
  refine ⟨logCol 12 (by norm_num) R, fun x y z hx hy hz hxy hyz heq => ?_⟩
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
    field_simp [ha₁'.ne', ha₂'.ne']
    linarith
  have hy_gt_Rz : R * (z : ℝ) < (y : ℝ) := by
    have h1 : R * (z : ℝ) ≤ B * (z : ℝ) := by gcongr
    have h2 : 0 < (x : ℝ) / A := div_pos hx' hA0
    linarith
  have hz_big : R ^ (11 : ℕ) * (z : ℝ) < (y : ℝ) :=
    step_ratio_gt hR hy hz hyz hy_gt_Rz
  have hz_lt : (z : ℝ) < (R ^ (11 : ℕ))⁻¹ * (y : ℝ) := by
    have hp : 0 < R ^ (11 : ℕ) := by positivity
    have h1 := mul_lt_mul_of_pos_left hz_big (inv_pos.mpr hp)
    rwa [inv_mul_cancel_left₀ hp.ne'] at h1
  have hx_lt_R11 : (x : ℝ) < R ^ (11 : ℕ) * (y : ℝ) := by
    have h1 : (x : ℝ) / A < (y : ℝ) := by
      have : 0 < B * (z : ℝ) := mul_pos hB0 hz'
      linarith
    have h2 : (x : ℝ) < A * (y : ℝ) := by linarith [(div_lt_iff₀ hA0).mp h1]
    have h3 : A * (y : ℝ) ≤ R ^ (11 : ℕ) * (y : ℝ) := by gcongr
    linarith
  have hx_lt : (x : ℝ) < R * (y : ℝ) :=
    step_ratio_lt hR hx hy hxy hx_lt_R11
  have hlt : (y : ℝ) < (R / A + B * (R ^ (11 : ℕ))⁻¹) * (y : ℝ) := by
    calc (y : ℝ) = (x : ℝ) / A + B * (z : ℝ) := hreal
      _ < (R * (y : ℝ)) / A + B * ((R ^ (11 : ℕ))⁻¹ * (y : ℝ)) := by gcongr
      _ = (R / A + B * (R ^ (11 : ℕ))⁻¹) * (y : ℝ) := by ring
  have hle : (R / A + B * (R ^ (11 : ℕ))⁻¹) * (y : ℝ) ≤ 1 * (y : ℝ) := by gcongr
  linarith

/-- Alternating-sign box theorem: `a₁ x₁ + a₃ x₃ = a₂ x₂` admits a 12-colouring whenever
`a₂ / a₁ ≥ 31 / 20` and `a₃ / a₂ ≥ 3 / 2`. Combines `(4 × 3)` and swapped `(3 × 4)` product
colourings with the single constant-base logarithmic 12-colouring `R = 34 / 25`. -/
theorem avoidsThree_arch12_alternating_box {a₁ a₂ a₃ : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hA_int : 31 * a₁ ≤ 20 * a₂) (hB_int : 3 * a₂ ≤ 2 * a₃) :
    AvoidsThree a₁ (-a₂) a₃ 12 := by
  have h₁₂ : a₁ < a₂ := by omega
  have h₂₃ : a₂ < a₃ := by omega
  by_cases hP2 : a₁ * a₃ ^ 4 ≤ a₂ * (a₃ ^ 2 - a₂ ^ 2) ^ 2
  · exact avoidsThree_prod43_alternating ha₁ ha₂ ha₃ h₁₂ h₂₃ hP2
  · push Not at hP2
    have ha₁' : (0 : ℝ) < a₁ := Int.cast_pos.mpr ha₁
    have ha₂' : (0 : ℝ) < a₂ := Int.cast_pos.mpr ha₂
    have ha₃' : (0 : ℝ) < a₃ := Int.cast_pos.mpr ha₃
    set A : ℝ := (a₂ : ℝ) / (a₁ : ℝ)
    set B : ℝ := (a₃ : ℝ) / (a₂ : ℝ)
    have hA_ge : (31 / 20 : ℝ) ≤ A := by
      rw [le_div_iff₀ ha₁']
      have : (31 : ℝ) * (a₁ : ℝ) ≤ (20 : ℝ) * (a₂ : ℝ) := by exact_mod_cast hA_int
      linarith
    have hB_ge : (3 / 2 : ℝ) ≤ B := by
      rw [le_div_iff₀ ha₂']
      have : (3 : ℝ) * (a₂ : ℝ) ≤ (2 : ℝ) * (a₃ : ℝ) := by exact_mod_cast hB_int
      linarith
    by_cases hP3 : ((a₂ : ℝ) / (a₃ : ℝ)) ^ 2 + (Real.sqrt ((a₂ : ℝ) / (a₁ : ℝ)))⁻¹ ≤ 1
    · exact avoidsThree_prod34_alternating_swap ha₁ ha₂ ha₃ h₁₂ h₂₃ hP3
    · push Not at hP3
      -- From ¬hP2 and B ≥ 3/2: A < 81/25
      have hA_le : A ≤ 81 / 25 := by
        have hP2' : (a₂ : ℝ) * ((a₃ : ℝ) ^ 2 - (a₂ : ℝ) ^ 2) ^ 2 < (a₁ : ℝ) * (a₃ : ℝ) ^ 4 := by
          exact_mod_cast hP2
        have h1 : (5 / 9 : ℝ) * (a₃ : ℝ) ^ 2 ≤ (a₃ : ℝ) ^ 2 - (a₂ : ℝ) ^ 2 := by
          have h23' : (3 : ℝ) * (a₂ : ℝ) ≤ (2 : ℝ) * (a₃ : ℝ) := by exact_mod_cast hB_int
          nlinarith
        have h2 : (25 / 81 : ℝ) * (a₃ : ℝ) ^ 4 ≤ ((a₃ : ℝ) ^ 2 - (a₂ : ℝ) ^ 2) ^ 2 := by
          nlinarith
        have h3 : (25 / 81 : ℝ) * (a₂ : ℝ) * (a₃ : ℝ) ^ 4 < (a₁ : ℝ) * (a₃ : ℝ) ^ 4 := by
          nlinarith
        have h4 : (25 / 81 : ℝ) * (a₂ : ℝ) < (a₁ : ℝ) := by
          have ha34 : (0 : ℝ) < (a₃ : ℝ) ^ 4 := by positivity
          nlinarith
        dsimp only [A]
        rw [div_le_iff₀ ha₁']
        linarith
      -- From ¬hP3 and A ≥ 31/20: B < 23/10
      have hB_le : B ≤ 23 / 10 := by
        have hs_ge : (200 / 161 : ℝ) ≤ Real.sqrt A := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]
          linarith [show ((200 / 161 : ℝ) ^ 2) ≤ 31 / 20 by norm_num]
        have hinv_le : (Real.sqrt A)⁻¹ ≤ 161 / 200 := by
          have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 200 / 161) hs_ge
          linarith [show (200 / 161 : ℝ)⁻¹ = 161 / 200 by norm_num]
        have hBinv_gt : (39 / 200 : ℝ) < B⁻¹ ^ 2 := by
          have heq : (a₂ : ℝ) / (a₃ : ℝ) = B⁻¹ := by dsimp only [B]; rw [inv_div]
          rw [heq] at hP3
          linarith
        have hB2_lt : B ^ 2 < 200 / 39 := by
          have hB0 : 0 < B := by linarith
          have hB2_pos : 0 < B ^ 2 := by positivity
          rw [inv_pow] at hBinv_gt
          have h1 := mul_lt_mul_of_pos_left hBinv_gt hB2_pos
          rw [mul_inv_cancel₀ hB2_pos.ne'] at h1
          linarith
        by_contra hgt; push Not at hgt
        nlinarith [show ((23 / 10 : ℝ) ^ 2) > 200 / 39 by norm_num]
      -- Constant base R = 34 / 25 closes the entire box!
      refine avoidsThree_log12_alternating_k0 ha₁ ha₂ ha₃ (R := 34 / 25) (by norm_num)
        (by linarith) (le_trans hA_le (by norm_num)) ?_
      have h1 : (34 / 25 : ℝ) / A ≤ (34 / 25 : ℝ) / (31 / 20 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA_ge
      have h2 : B * ((34 / 25 : ℝ) ^ (11 : ℕ))⁻¹ ≤ (23 / 10 : ℝ) * ((34 / 25 : ℝ) ^ (11 : ℕ))⁻¹ := by
        gcongr
      have hnum : (34 / 25 : ℝ) / (31 / 20 : ℝ) +
          (23 / 10 : ℝ) * ((34 / 25 : ℝ) ^ (11 : ℕ))⁻¹ ≤ 1 := by norm_num
      dsimp only [A, B] at h1 h2
      linarith

/-- Single-base `logCol 12 R` avoidance for `a₁ x₁ + a₂ x₂ = c x₃` at `k = 0`. -/
private lemma avoidsThree_log12_two_pos_k0 {a₁ a₂ c : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hc : 0 < c)
    {R : ℝ} (hR : 1 < R)
    (hRD : R ≤ (c : ℝ) / ((a₁ : ℝ) + (a₂ : ℝ)))
    (hRA : (c : ℝ) / (a₂ : ℝ) ≤ R ^ (11 : ℕ))
    (hRB : (c : ℝ) / (a₁ : ℝ) ≤ R ^ (11 : ℕ)) :
    AvoidsThree a₁ a₂ (-c) 12 := by
  refine ⟨logCol 12 (by norm_num) R, fun x y z hx hy hz hxy hyz heq => ?_⟩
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
    field_simp [ha₁'.ne', ha₂'.ne', hc'.ne']
    linarith
  have hy_lt : (y : ℝ) < R * (z : ℝ) := by
    apply step_ratio_lt hR hy hz hyz
    have hdiv : (y : ℝ) / A < (z : ℝ) := by
      have : 0 < (x : ℝ) / B := div_pos hx' hB0
      linarith
    have h1 : (y : ℝ) < A * (z : ℝ) := by linarith [(div_lt_iff₀ hA0).mp hdiv]
    have h2 : A * (z : ℝ) ≤ R ^ (11 : ℕ) * (z : ℝ) := by gcongr
    rw [show (12 - 1 : ℕ) = 11 by norm_num]
    linarith
  have hx_lt : (x : ℝ) < R * (z : ℝ) := by
    apply step_ratio_lt hR hx hz (hxy.trans hyz)
    have hdiv : (x : ℝ) / B < (z : ℝ) := by
      have : 0 < (y : ℝ) / A := div_pos hy' hA0
      linarith
    have h1 : (x : ℝ) < B * (z : ℝ) := by linarith [(div_lt_iff₀ hB0).mp hdiv]
    have h2 : B * (z : ℝ) ≤ R ^ (11 : ℕ) * (z : ℝ) := by gcongr
    rw [show (12 - 1 : ℕ) = 11 by norm_num]
    linarith
  have hsum_le : (1 / B + 1 / A) * R ≤ 1 := by
    have heq_D : 1 / B + 1 / A = ((a₁ : ℝ) + (a₂ : ℝ)) / (c : ℝ) := by
      dsimp only [A, B]; field_simp [ha₁'.ne', ha₂'.ne', hc'.ne']
    rw [heq_D]
    have hsum_pos : (0 : ℝ) < (a₁ : ℝ) + (a₂ : ℝ) := by linarith
    have hmul : (((a₁ : ℝ) + (a₂ : ℝ)) / (c : ℝ)) * R ≤
        (((a₁ : ℝ) + (a₂ : ℝ)) / (c : ℝ)) * ((c : ℝ) / ((a₁ : ℝ) + (a₂ : ℝ))) := by gcongr
    have hcancel : (((a₁ : ℝ) + (a₂ : ℝ)) / (c : ℝ)) * ((c : ℝ) / ((a₁ : ℝ) + (a₂ : ℝ))) = 1 := by
      field_simp [hc'.ne', hsum_pos.ne']
    linarith
  have hlt : (z : ℝ) < (1 / B + 1 / A) * R * (z : ℝ) := by
    calc (z : ℝ) = (x : ℝ) / B + (y : ℝ) / A := hreal
      _ < (R * (z : ℝ)) / B + (R * (z : ℝ)) / A := by gcongr
      _ = (1 / B + 1 / A) * R * (z : ℝ) := by ring
  have hle : (1 / B + 1 / A) * R * (z : ℝ) ≤ 1 * (z : ℝ) := by gcongr
  linarith

/-- Two-sided single-base `logCol 12 R` avoidance for `a₁ x₁ + a₂ x₂ = c x₃` at `k = 1`:
writing `logBucket R x - logBucket R z = 12 * p` and `logBucket R y - logBucket R z = 12 * q`,
eliminates `(p, q) = (1, 0)` from below (`R¹¹ / B + (R A)⁻¹ ≥ 1`) and `(p, q) = (1, ≤ -1)`
from above (`R¹³ / B + (R¹¹ A)⁻¹ ≤ 1`). -/
private lemma avoidsThree_log12_two_pos_twosided_k1 {a₁ a₂ c : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hc : 0 < c)
    {R : ℝ} (hR : 1 < R)
    (hRD : R ≤ (c : ℝ) / ((a₁ : ℝ) + (a₂ : ℝ)))
    (hRA : (c : ℝ) / (a₂ : ℝ) ≤ R ^ (11 : ℕ))
    (hRB : (c : ℝ) / (a₁ : ℝ) ≤ R ^ (23 : ℕ))
    (hlo : 1 ≤ R ^ (11 : ℕ) / ((c : ℝ) / (a₁ : ℝ)) + (R * ((c : ℝ) / (a₂ : ℝ)))⁻¹)
    (hhi : R ^ (13 : ℕ) / ((c : ℝ) / (a₁ : ℝ)) + (R ^ (11 : ℕ) * ((c : ℝ) / (a₂ : ℝ)))⁻¹ ≤ 1) :
    AvoidsThree a₁ a₂ (-c) 12 := by
  refine ⟨logCol 12 (by norm_num) R, fun x y z hx hy hz hxy hyz heq => ?_⟩
  have ha₁' : (0 : ℝ) < a₁ := Int.cast_pos.mpr ha₁
  have ha₂' : (0 : ℝ) < a₂ := Int.cast_pos.mpr ha₂
  have hc' : (0 : ℝ) < c := Int.cast_pos.mpr hc
  have hx' : (0 : ℝ) < x := Nat.cast_pos.mpr hx
  have hy' : (0 : ℝ) < y := Nat.cast_pos.mpr hy
  have hz' : (0 : ℝ) < z := Nat.cast_pos.mpr hz
  have hR0 : 0 < R := by linarith
  set A : ℝ := (c : ℝ) / (a₂ : ℝ)
  set B : ℝ := (c : ℝ) / (a₁ : ℝ)
  have hA0 : 0 < A := div_pos hc' ha₂'
  have hB0 : 0 < B := div_pos hc' ha₁'
  have hreal : (z : ℝ) = (x : ℝ) / B + (y : ℝ) / A := by
    have h1 : (a₁ : ℝ) * (x : ℝ) + (a₂ : ℝ) * (y : ℝ) = (c : ℝ) * (z : ℝ) := by
      have : a₁ * (x : ℤ) + a₂ * (y : ℤ) = c * (z : ℤ) := by linarith
      exact_mod_cast this
    dsimp only [A, B]
    field_simp [ha₁'.ne', ha₂'.ne', hc'.ne']
    linarith
  obtain ⟨p, hp⟩ := dvd_logBucket_sub (hxy.trans hyz)
  obtain ⟨q, hq⟩ := dvd_logBucket_sub hyz
  -- q ≤ 0 since y < A z ≤ R^11 z
  have hq_le0 : q ≤ 0 := by
    by_contra hgt
    have hge12 : (12 : ℤ) ≤ logBucket R y - logBucket R z := by omega
    have hy_big := ratio_gt_of_bucket_ge hR hy hz hge12
    have hr11 : R ^ ((12 - 1 : ℤ) : ℝ) = R ^ (11 : ℕ) := by
      rw [← Real.rpow_natCast]; norm_num
    rw [hr11] at hy_big
    have hdiv : (y : ℝ) / A < (z : ℝ) := by
      have : 0 < (x : ℝ) / B := div_pos hx' hB0
      linarith
    have h1 : (y : ℝ) < A * (z : ℝ) := by linarith [(div_lt_iff₀ hA0).mp hdiv]
    have h2 : A * (z : ℝ) ≤ R ^ (11 : ℕ) * (z : ℝ) := by gcongr
    linarith
  -- p ≤ 1 since x < B z ≤ R^23 z
  have hp_le1 : p ≤ 1 := by
    by_contra hgt
    have hge24 : (24 : ℤ) ≤ logBucket R x - logBucket R z := by omega
    have hx_big := ratio_gt_of_bucket_ge hR hx hz hge24
    have hr23 : R ^ ((24 - 1 : ℤ) : ℝ) = R ^ (23 : ℕ) := by
      rw [← Real.rpow_natCast]; norm_num
    rw [hr23] at hx_big
    have hdiv : (x : ℝ) / B < (z : ℝ) := by
      have : 0 < (y : ℝ) / A := div_pos hy' hA0
      linarith
    have h1 : (x : ℝ) < B * (z : ℝ) := by linarith [(div_lt_iff₀ hB0).mp hdiv]
    have h2 : B * (z : ℝ) ≤ R ^ (23 : ℕ) * (z : ℝ) := by gcongr
    linarith
  -- p ≥ 1 since p ≤ 0 and q ≤ 0 violates R ≤ D
  have hp_ge1 : 1 ≤ p := by
    by_contra hlt
    have hx_lt : (x : ℝ) < R * (z : ℝ) := by
      simpa using ratio_lt_of_bucket_le hR hx hz (show logBucket R x - logBucket R z ≤ 0 by omega)
    have hy_lt : (y : ℝ) < R * (z : ℝ) := by
      simpa using ratio_lt_of_bucket_le hR hy hz (show logBucket R y - logBucket R z ≤ 0 by omega)
    have hsum_le : (1 / B + 1 / A) * R ≤ 1 := by
      have heq_D : 1 / B + 1 / A = ((a₁ : ℝ) + (a₂ : ℝ)) / (c : ℝ) := by
        dsimp only [A, B]; field_simp [ha₁'.ne', ha₂'.ne', hc'.ne']
      rw [heq_D]
      have hsum_pos : (0 : ℝ) < (a₁ : ℝ) + (a₂ : ℝ) := by linarith
      have hmul : (((a₁ : ℝ) + (a₂ : ℝ)) / (c : ℝ)) * R ≤
          (((a₁ : ℝ) + (a₂ : ℝ)) / (c : ℝ)) * ((c : ℝ) / ((a₁ : ℝ) + (a₂ : ℝ))) := by gcongr
      have hcancel : (((a₁ : ℝ) + (a₂ : ℝ)) / (c : ℝ)) * ((c : ℝ) / ((a₁ : ℝ) + (a₂ : ℝ))) = 1 := by
        field_simp [hc'.ne', hsum_pos.ne']
      linarith
    have hlt' : (z : ℝ) < (1 / B + 1 / A) * R * (z : ℝ) := by
      calc (z : ℝ) = (x : ℝ) / B + (y : ℝ) / A := hreal
        _ < (R * (z : ℝ)) / B + (R * (z : ℝ)) / A := by gcongr
        _ = (1 / B + 1 / A) * R * (z : ℝ) := by ring
    have hle' : (1 / B + 1 / A) * R * (z : ℝ) ≤ 1 * (z : ℝ) := by gcongr
    linarith
  have hp1 : p = 1 := by omega
  -- Split on q = 0 vs q ≤ -1
  by_cases hq0 : q = 0
  · -- (p, q) = (1, 0): x > R^11 z and y > R^(-1) z, contradicting hlo
    have hx_gt : R ^ (11 : ℕ) * (z : ℝ) < (x : ℝ) := by
      have h := ratio_gt_of_bucket_ge hR hx hz (show (12 : ℤ) ≤ logBucket R x - logBucket R z by omega)
      have hr11 : R ^ ((12 - 1 : ℤ) : ℝ) = R ^ (11 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
      rwa [hr11] at h
    have hy_gt : R⁻¹ * (z : ℝ) < (y : ℝ) := by
      have h := ratio_gt_of_bucket_ge hR hy hz (show (0 : ℤ) ≤ logBucket R y - logBucket R z by omega)
      have hr : R ^ ((0 - 1 : ℤ) : ℝ) = R⁻¹ := by rw [show ((0 - 1 : ℤ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      rwa [hr] at h
    have hgt : (R ^ (11 : ℕ) / B + (R * A)⁻¹) * (z : ℝ) < (z : ℝ) := by
      calc (R ^ (11 : ℕ) / B + (R * A)⁻¹) * (z : ℝ)
          = (R ^ (11 : ℕ) * (z : ℝ)) / B + (R⁻¹ * (z : ℝ)) / A := by
              rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
        _ < (x : ℝ) / B + (y : ℝ) / A := by gcongr
        _ = (z : ℝ) := hreal.symm
    have hge : 1 * (z : ℝ) ≤ (R ^ (11 : ℕ) / B + (R * A)⁻¹) * (z : ℝ) := by gcongr
    linarith
  · -- (p, q) = (1, ≤ -1): x < R^13 z and y < R^(-11) z, contradicting hhi
    have hx_lt : (x : ℝ) < R ^ (13 : ℕ) * (z : ℝ) := by
      have h := ratio_lt_of_bucket_le hR hx hz (show logBucket R x - logBucket R z ≤ 12 by omega)
      have hr13 : R ^ ((12 + 1 : ℤ) : ℝ) = R ^ (13 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
      rwa [hr13] at h
    have hy_lt : (y : ℝ) < (R ^ (11 : ℕ))⁻¹ * (z : ℝ) := by
      have h := ratio_lt_of_bucket_le hR hy hz (show logBucket R y - logBucket R z ≤ -12 by omega)
      have hr : R ^ ((-12 + 1 : ℤ) : ℝ) = (R ^ (11 : ℕ))⁻¹ := by
        rw [show ((-12 + 1 : ℤ) : ℝ) = -((11 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg hR0.le, Real.rpow_natCast]
      rwa [hr] at h
    have hlt : (z : ℝ) < (R ^ (13 : ℕ) / B + (R ^ (11 : ℕ) * A)⁻¹) * (z : ℝ) := by
      calc (z : ℝ) = (x : ℝ) / B + (y : ℝ) / A := hreal
        _ < (R ^ (13 : ℕ) * (z : ℝ)) / B + ((R ^ (11 : ℕ))⁻¹ * (z : ℝ)) / A := by gcongr
        _ = (R ^ (13 : ℕ) / B + (R ^ (11 : ℕ) * A)⁻¹) * (z : ℝ) := by
            rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
    have hle : (R ^ (13 : ℕ) / B + (R ^ (11 : ℕ) * A)⁻¹) * (z : ℝ) ≤ 1 * (z : ℝ) := by gcongr
    linarith

/-- Pure real-arithmetic core for `avoidsThree_two_pos_interval`: given `(D, A, B)` in the box
failing the `(3 × 4)` product condition, exhibits a two-sided `k = 1` base `R ∈ (1, D]` for
`logCol 12`. Keeping `D, A, B` abstract prevents `isDefEq` from unfolding quotients under high powers. -/
private lemma two_pos_interval_exists_R {D A B d_lo d_hi q_lo b_hi r_lo r_hi : ℝ}
    (hd_lo1 : 1 < d_lo) (hD_lo : d_lo ≤ D) (hD_hi : D ≤ d_hi)
    (hA_gt_D : D < A) (hA_le_2D : A ≤ 2 * D) (hB_gt : D ^ (11 : ℕ) < B)
    (hinv_AB : 1 / A = 1 / D - 1 / B)
    (hP : B ^ 2 * (1 - (Real.sqrt A)⁻¹) ^ 3 < 1)
    (hq0 : 0 < q_lo) (hq1 : q_lo < 1)
    (hq_bd : 1 ≤ (1 - q_lo) ^ 2 * d_lo)
    (hb_pos : 0 < b_hi) (hb_bd : 1 ≤ b_hi ^ 2 * q_lo ^ 3)
    (hr_lo1 : 1 < r_lo) (hr_lo_le : r_lo ≤ d_lo)
    (hr_lo_pow : r_lo ^ (13 : ℕ) ≤ (4 / 5 : ℝ) * d_lo ^ (11 : ℕ))
    (hr_hi_pow : (4 / 5 : ℝ) * b_hi ≤ r_hi ^ (13 : ℕ))
    (hpoly : b_hi ≤ d_lo * (d_lo ^ 10 + d_lo ^ 8 + d_lo ^ 6 + d_lo ^ 4 + d_lo ^ 2 + 1))
    (hhi1 : (4 / 5 : ℝ) + (d_lo ^ (12 : ℕ))⁻¹ ≤ 1)
    (hlo2 : 1 ≤ (4 / 5 : ℝ) / r_hi ^ 2 + (r_hi * d_hi)⁻¹ - (r_lo * d_lo ^ (11 : ℕ))⁻¹)
    (hhi2 : (4 / 5 : ℝ) + (r_lo ^ (11 : ℕ) * d_lo)⁻¹ ≤ 1)
    (hA_rlo : 2 * d_hi ≤ r_lo ^ (11 : ℕ))
    (hB_rlo : b_hi ≤ r_lo ^ (23 : ℕ)) :
    ∃ R : ℝ, 1 < R ∧ R ≤ D ∧ A ≤ R ^ (11 : ℕ) ∧ B ≤ R ^ (23 : ℕ) ∧
      1 ≤ R ^ (11 : ℕ) / B + (R * A)⁻¹ ∧ R ^ (13 : ℕ) / B + (R ^ (11 : ℕ) * A)⁻¹ ≤ 1 := by
  have hd_lo0 : 0 < d_lo := lt_trans zero_lt_one hd_lo1
  have hr_lo0 : 0 < r_lo := lt_trans zero_lt_one hr_lo1
  have hD1 : 1 < D := lt_of_lt_of_le hd_lo1 hD_lo
  have hD0 : 0 < D := lt_trans zero_lt_one hD1
  have hA1 : 1 < A := lt_trans hD1 hA_gt_D
  have hA0 : 0 < A := lt_trans zero_lt_one hA1
  have hB1 : 1 < B := lt_trans (one_lt_pow₀ hD1 (by norm_num : 11 ≠ 0)) hB_gt
  have hB0 : 0 < B := lt_trans zero_lt_one hB1
  -- Derive B < b_hi from hP and A > D ≥ d_lo
  have h1q_pos : 0 < 1 - q_lo := sub_pos.mpr hq1
  have hs_ge : (1 - q_lo)⁻¹ ≤ Real.sqrt A := by
    rw [Real.le_sqrt (inv_nonneg.mpr h1q_pos.le) hA0.le]
    rw [inv_pow, inv_le_iff_one_le_mul₀ (pow_pos h1q_pos 2)]
    have hmul : (1 - q_lo) ^ 2 * d_lo ≤ (1 - q_lo) ^ 2 * A :=
      mul_le_mul_of_nonneg_left (le_trans hD_lo hA_gt_D.le) (sq_nonneg _)
    linarith only [hq_bd, hmul]
  have hinv_le : (Real.sqrt A)⁻¹ ≤ 1 - q_lo := by
    have h1 := inv_anti₀ (inv_pos.mpr h1q_pos) hs_ge
    rwa [inv_inv] at h1
  have hq_le : q_lo ≤ 1 - (Real.sqrt A)⁻¹ := by linarith only [hinv_le]
  have hB_lt : B < b_hi := by
    by_contra hge; push Not at hge
    have h1 : b_hi ^ 2 * q_lo ^ 3 ≤ B ^ 2 * (1 - (Real.sqrt A)⁻¹) ^ 3 := by gcongr
    linarith only [hb_bd, h1, hP]
  have hA_le_rlo : A ≤ r_lo ^ (11 : ℕ) := by
    have h2 : 2 * D ≤ 2 * d_hi := by linarith only [hD_hi]
    exact le_trans hA_le_2D (le_trans h2 hA_rlo)
  have hB_le_rlo : B ≤ r_lo ^ (23 : ℕ) := le_trans hB_lt.le hB_rlo
  -- Split on D^13 ≤ (4/5) * B vs (4/5) * B < D^13
  by_cases hRD13 : D ^ (13 : ℕ) ≤ (4 / 5 : ℝ) * B
  · -- R = D
    have hr_lo_le_D : r_lo ≤ D := le_trans hr_lo_le hD_lo
    refine ⟨D, hD1, le_rfl,
      le_trans hA_le_rlo (pow_le_pow_left₀ hr_lo0.le hr_lo_le_D 11),
      le_trans hB_le_rlo (pow_le_pow_left₀ hr_lo0.le hr_lo_le_D 23), ?_, ?_⟩
    · -- Lower bound: 1 ≤ D^11 / B + (D * A)⁻¹ = (D^13 - D + B) / (B * D^2)
      have hD_poly : b_hi ≤ D * (D ^ 10 + D ^ 8 + D ^ 6 + D ^ 4 + D ^ 2 + 1) := by
        have hp2 : d_lo ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hd_lo0.le hD_lo 2
        have hp4 : d_lo ^ 4 ≤ D ^ 4 := pow_le_pow_left₀ hd_lo0.le hD_lo 4
        have hp6 : d_lo ^ 6 ≤ D ^ 6 := pow_le_pow_left₀ hd_lo0.le hD_lo 6
        have hp8 : d_lo ^ 8 ≤ D ^ 8 := pow_le_pow_left₀ hd_lo0.le hD_lo 8
        have hp10 : d_lo ^ 10 ≤ D ^ 10 := pow_le_pow_left₀ hd_lo0.le hD_lo 10
        have hsum_le : d_lo ^ 10 + d_lo ^ 8 + d_lo ^ 6 + d_lo ^ 4 + d_lo ^ 2 + 1 ≤
            D ^ 10 + D ^ 8 + D ^ 6 + D ^ 4 + D ^ 2 + 1 := by
          linarith only [hp2, hp4, hp6, hp8, hp10]
        have hnn : 0 ≤ d_lo ^ 10 + d_lo ^ 8 + d_lo ^ 6 + d_lo ^ 4 + d_lo ^ 2 + 1 := by positivity
        exact le_trans hpoly (mul_le_mul hD_lo hsum_le hnn hD0.le)
      have hD2_pos : 0 < D ^ 2 - 1 := by nlinarith only [hD1]
      have hident : D ^ (13 : ℕ) - D =
          (D ^ 2 - 1) * (D * (D ^ 10 + D ^ 8 + D ^ 6 + D ^ 4 + D ^ 2 + 1)) := by ring
      have hBD : B * (D ^ 2 - 1) ≤ D ^ (13 : ℕ) - D := by
        rw [hident, mul_comm (D ^ 2 - 1)]
        exact mul_le_mul_of_nonneg_right (le_trans hB_lt.le hD_poly) hD2_pos.le
      have hrw : D ^ (11 : ℕ) / B + (D * A)⁻¹ = (D ^ (13 : ℕ) - D + B) / (B * D ^ 2) := by
        have h1 : (D * A)⁻¹ = D⁻¹ * (1 / A) := by rw [mul_inv, one_div]
        rw [h1, hinv_AB]
        field_simp [hD0.ne', hB0.ne']
        ring
      rw [hrw, one_le_div (mul_pos hB0 (sq_pos_of_pos hD0))]
      linarith only [hBD]
    · -- Upper bound: D^13 / B + (D^11 * A)⁻¹ ≤ 4/5 + d_lo^(-12) ≤ 1
      have h1 : D ^ (13 : ℕ) / B ≤ 4 / 5 := (div_le_iff₀ hB0).mpr hRD13
      have h2 : (D ^ (11 : ℕ) * A)⁻¹ ≤ (d_lo ^ (12 : ℕ))⁻¹ := by
        apply inv_anti₀ (pow_pos hd_lo0 12)
        have h11 : d_lo ^ (11 : ℕ) ≤ D ^ (11 : ℕ) := pow_le_pow_left₀ hd_lo0.le hD_lo 11
        have hDA : d_lo ≤ A := le_trans hD_lo hA_gt_D.le
        calc d_lo ^ (12 : ℕ) = d_lo ^ (11 : ℕ) * d_lo := by ring
          _ ≤ D ^ (11 : ℕ) * A := mul_le_mul h11 hDA hd_lo0.le (pow_nonneg hD0.le 11)
      linarith only [h1, h2, hhi1]
  · -- R = ((4/5) * B)^(1/13) < D
    push Not at hRD13
    set R : ℝ := ((4 / 5 : ℝ) * B) ^ ((1 : ℝ) / 13)
    have h45B_pos : 0 < (4 / 5 : ℝ) * B := by positivity
    have hR13 : R ^ (13 : ℕ) = (4 / 5 : ℝ) * B := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h45B_pos.le]
      norm_num
    have hRnn : 0 ≤ R := Real.rpow_nonneg h45B_pos.le _
    have hR_ge : r_lo ≤ R := by
      by_contra hlt; push Not at hlt
      have h1 : R ^ (13 : ℕ) < r_lo ^ (13 : ℕ) := pow_lt_pow_left₀ hlt hRnn (by norm_num)
      have h2 : d_lo ^ (11 : ℕ) ≤ D ^ (11 : ℕ) := pow_le_pow_left₀ hd_lo0.le hD_lo 11
      linarith only [h1, hR13, hr_lo_pow, h2, hB_gt]
    have hR_lt_D : R < D := by
      by_contra hge; push Not at hge
      have h1 : D ^ (13 : ℕ) ≤ R ^ (13 : ℕ) := pow_le_pow_left₀ hD0.le hge 13
      linarith only [h1, hR13, hRD13]
    have hr_hi_nn : 0 ≤ r_hi := by
      by_contra hneg; push Not at hneg
      have hpow : r_hi ^ (13 : ℕ) ≤ 0 := by
        have : r_hi ^ (13 : ℕ) = (r_hi ^ 6) ^ 2 * r_hi := by ring
        rw [this]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg.le
      linarith only [hr_hi_pow, hb_pos, hpow]
    have hR_le_rhi : R ≤ r_hi := by
      by_contra hgt; push Not at hgt
      have h1 : r_hi ^ (13 : ℕ) < R ^ (13 : ℕ) := pow_lt_pow_left₀ hgt hr_hi_nn (by norm_num)
      linarith only [h1, hR13, hr_hi_pow, hB_lt]
    have hR1 : 1 < R := lt_of_lt_of_le hr_lo1 hR_ge
    have hR0 : 0 < R := lt_trans zero_lt_one hR1
    refine ⟨R, hR1, hR_lt_D.le,
      le_trans hA_le_rlo (pow_le_pow_left₀ hr_lo0.le hR_ge 11),
      le_trans hB_le_rlo (pow_le_pow_left₀ hr_lo0.le hR_ge 23), ?_, ?_⟩
    · -- Lower bound: R^11 / B + (R * A)⁻¹ = (4/5)/R^2 + (R * D)⁻¹ - (R * B)⁻¹
      have hrw : R ^ (11 : ℕ) / B + (R * A)⁻¹ =
          (4 / 5 : ℝ) / R ^ 2 + (R * D)⁻¹ - (R * B)⁻¹ := by
        have h1 : (R * A)⁻¹ = R⁻¹ * (1 / A) := by rw [mul_inv, one_div]
        have h2 : R ^ (11 : ℕ) / B = (4 / 5 : ℝ) / R ^ 2 := by
          have hR13' : R ^ (11 : ℕ) * R ^ 2 = (4 / 5 : ℝ) * B := by
            calc R ^ (11 : ℕ) * R ^ 2 = R ^ (13 : ℕ) := by ring
              _ = (4 / 5 : ℝ) * B := hR13
          field_simp [hB0.ne', hR0.ne']
          linarith only [hR13']
        rw [h2, h1, hinv_AB]
        field_simp [hR0.ne', hD0.ne', hB0.ne']
        ring
      rw [hrw]
      have hr_hi_pos : 0 < r_hi := lt_of_lt_of_le hR0 hR_le_rhi
      have ht1 : (4 / 5 : ℝ) / r_hi ^ 2 ≤ (4 / 5 : ℝ) / R ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hR0)
          (pow_le_pow_left₀ hR0.le hR_le_rhi 2)
      have ht2 : (r_hi * d_hi)⁻¹ ≤ (R * D)⁻¹ :=
        inv_anti₀ (mul_pos hR0 hD0) (mul_le_mul hR_le_rhi hD_hi hD0.le hr_hi_pos.le)
      have ht3 : (R * B)⁻¹ ≤ (r_lo * d_lo ^ (11 : ℕ))⁻¹ := by
        apply inv_anti₀ (mul_pos hr_lo0 (pow_pos hd_lo0 11))
        have h1 : d_lo ^ (11 : ℕ) ≤ B :=
          le_trans (pow_le_pow_left₀ hd_lo0.le hD_lo 11) hB_gt.le
        exact mul_le_mul hR_ge h1 (pow_nonneg hd_lo0.le 11) hR0.le
      linarith only [hlo2, ht1, ht2, ht3]
    · -- Upper bound: R^13 / B + (R^11 * A)⁻¹ = 4/5 + (R^11 * A)⁻¹ ≤ 4/5 + (r_lo^11 * d_lo)⁻¹ ≤ 1
      have h1 : R ^ (13 : ℕ) / B = 4 / 5 := by rw [hR13]; field_simp [hB0.ne']
      have h2 : (R ^ (11 : ℕ) * A)⁻¹ ≤ (r_lo ^ (11 : ℕ) * d_lo)⁻¹ := by
        apply inv_anti₀ (mul_pos (pow_pos hr_lo0 11) hd_lo0)
        have h11 : r_lo ^ (11 : ℕ) ≤ R ^ (11 : ℕ) := pow_le_pow_left₀ hr_lo0.le hR_ge 11
        exact mul_le_mul h11 (le_trans hD_lo hA_gt_D.le) hd_lo0.le (pow_nonneg hR0.le 11)
      linarith only [h1, h2, hhi2]

/-- Reusable interval helper for `avoidsThree_arch12_two_pos_large_neg` on `D ∈ [d_lo, d_hi]`. -/
private lemma avoidsThree_two_pos_interval {a₁ a₂ c : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hc : 0 < c) (h₁₂ : a₁ ≤ a₂)
    {d_lo d_hi q_lo b_hi r_lo r_hi : ℝ}
    (hd_lo1 : 1 < d_lo) (hD_lo : d_lo ≤ (c : ℝ) / ((a₁ : ℝ) + (a₂ : ℝ)))
    (hD_hi : (c : ℝ) / ((a₁ : ℝ) + (a₂ : ℝ)) ≤ d_hi)
    (hB_gt : ((c : ℝ) / ((a₁ : ℝ) + (a₂ : ℝ))) ^ (11 : ℕ) < (c : ℝ) / (a₁ : ℝ))
    (hq0 : 0 < q_lo) (hq1 : q_lo < 1)
    (hq_bd : 1 ≤ (1 - q_lo) ^ 2 * d_lo)
    (hb_pos : 0 < b_hi) (hb_bd : 1 ≤ b_hi ^ 2 * q_lo ^ 3)
    (hr_lo1 : 1 < r_lo) (hr_lo_le : r_lo ≤ d_lo)
    (hr_lo_pow : r_lo ^ (13 : ℕ) ≤ (4 / 5 : ℝ) * d_lo ^ (11 : ℕ))
    (hr_hi_pow : (4 / 5 : ℝ) * b_hi ≤ r_hi ^ (13 : ℕ))
    (hpoly : b_hi ≤ d_lo * (d_lo ^ 10 + d_lo ^ 8 + d_lo ^ 6 + d_lo ^ 4 + d_lo ^ 2 + 1))
    (hhi1 : (4 / 5 : ℝ) + (d_lo ^ (12 : ℕ))⁻¹ ≤ 1)
    (hlo2 : 1 ≤ (4 / 5 : ℝ) / r_hi ^ 2 + (r_hi * d_hi)⁻¹ - (r_lo * d_lo ^ (11 : ℕ))⁻¹)
    (hhi2 : (4 / 5 : ℝ) + (r_lo ^ (11 : ℕ) * d_lo)⁻¹ ≤ 1)
    (hA_rlo : 2 * d_hi ≤ r_lo ^ (11 : ℕ))
    (hB_rlo : b_hi ≤ r_lo ^ (23 : ℕ)) :
    AvoidsThree a₁ a₂ (-c) 12 := by
  have ha₁' : (0 : ℝ) < a₁ := Int.cast_pos.mpr ha₁
  have ha₂' : (0 : ℝ) < a₂ := Int.cast_pos.mpr ha₂
  have hc' : (0 : ℝ) < c := Int.cast_pos.mpr hc
  have hsum_pos : (0 : ℝ) < (a₁ : ℝ) + (a₂ : ℝ) := by linarith only [ha₁', ha₂']
  have hD1 : 1 < (c : ℝ) / ((a₁ : ℝ) + (a₂ : ℝ)) := lt_of_lt_of_le hd_lo1 hD_lo
  have hA_gt_D : (c : ℝ) / ((a₁ : ℝ) + (a₂ : ℝ)) < (c : ℝ) / (a₂ : ℝ) :=
    div_lt_div_of_pos_left hc' ha₂' (by linarith only [ha₁'])
  have h₁c : a₁ < c := by
    have h1 : (a₁ : ℝ) + (a₂ : ℝ) < (c : ℝ) := (one_lt_div hsum_pos).mp hD1
    have : (a₁ : ℝ) < (c : ℝ) := by linarith only [h1, ha₂']
    exact_mod_cast this
  have h₂c : a₂ < c := by
    have h1 : (a₁ : ℝ) + (a₂ : ℝ) < (c : ℝ) := (one_lt_div hsum_pos).mp hD1
    have : (a₂ : ℝ) < (c : ℝ) := by linarith only [h1, ha₁']
    exact_mod_cast this
  by_cases hP : 1 ≤ ((c : ℝ) / (a₁ : ℝ)) ^ 2 * (1 - (Real.sqrt ((c : ℝ) / (a₂ : ℝ)))⁻¹) ^ 3
  · exact avoidsThree_prod34_two_pos_one_neg ha₁ ha₂ hc h₁c h₂c hP
  · push Not at hP
    have hA_le_2D : (c : ℝ) / (a₂ : ℝ) ≤ 2 * ((c : ℝ) / ((a₁ : ℝ) + (a₂ : ℝ))) := by
      have h12' : (a₁ : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast h₁₂
      have hmul : (c : ℝ) * ((a₁ : ℝ) + (a₂ : ℝ)) ≤ 2 * (c : ℝ) * (a₂ : ℝ) := by
        nlinarith only [hc', h12']
      rw [show 2 * ((c : ℝ) / ((a₁ : ℝ) + (a₂ : ℝ))) = (2 * (c : ℝ)) / ((a₁ : ℝ) + (a₂ : ℝ)) by ring,
        div_le_div_iff₀ ha₂' hsum_pos]
      linarith only [hmul]
    have hinv_AB : 1 / ((c : ℝ) / (a₂ : ℝ)) =
        1 / ((c : ℝ) / ((a₁ : ℝ) + (a₂ : ℝ))) - 1 / ((c : ℝ) / (a₁ : ℝ)) := by
      field_simp [ha₁'.ne', ha₂'.ne', hc'.ne', hsum_pos.ne']
      ring
    obtain ⟨R, hR1, hRD, hAR, hBR, hlb, hub⟩ :=
      two_pos_interval_exists_R hd_lo1 hD_lo hD_hi hA_gt_D hA_le_2D hB_gt hinv_AB hP
        hq0 hq1 hq_bd hb_pos hb_bd hr_lo1 hr_lo_le hr_lo_pow hr_hi_pow hpoly
        hhi1 hlo2 hhi2 hA_rlo hB_rlo
    exact avoidsThree_log12_two_pos_twosided_k1 ha₁ ha₂ hc hR1 hRD hAR hBR hlb hub

/-- Archimedean 12-colouring for `a₁ x₁ + a₂ x₂ = c x₃` (`0 < a₁ ≤ a₂`) whenever
`c / (a₁ + a₂) ≥ 5 / 4`. Combines `(3 × 4)` product colourings with `k = 0` and two-sided `k = 1`
logarithmic 12-colourings (no infinite covering loop). -/
theorem avoidsThree_arch12_two_pos_large_neg {a₁ a₂ c : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hc : 0 < c) (h₁₂ : a₁ ≤ a₂)
    (hD_int : 5 * (a₁ + a₂) ≤ 4 * c) :
    AvoidsThree a₁ a₂ (-c) 12 := by
  have ha₁' : (0 : ℝ) < a₁ := Int.cast_pos.mpr ha₁
  have ha₂' : (0 : ℝ) < a₂ := Int.cast_pos.mpr ha₂
  have hc' : (0 : ℝ) < c := Int.cast_pos.mpr hc
  have hsum_pos : (0 : ℝ) < (a₁ : ℝ) + (a₂ : ℝ) := by linarith only [ha₁', ha₂']
  set D : ℝ := (c : ℝ) / ((a₁ : ℝ) + (a₂ : ℝ))
  set A : ℝ := (c : ℝ) / (a₂ : ℝ)
  set B : ℝ := (c : ℝ) / (a₁ : ℝ)
  have hD_ge : (5 / 4 : ℝ) ≤ D := by
    rw [le_div_iff₀ hsum_pos]
    have : (5 : ℝ) * ((a₁ : ℝ) + (a₂ : ℝ)) ≤ (4 : ℝ) * (c : ℝ) := by exact_mod_cast hD_int
    linarith only [this]
  have hD1 : 1 < D := by linarith only [hD_ge]
  have hA_le_2D : A ≤ 2 * D := by
    have h12' : (a₁ : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast h₁₂
    have hmul : (c : ℝ) * ((a₁ : ℝ) + (a₂ : ℝ)) ≤ 2 * (c : ℝ) * (a₂ : ℝ) := by
      nlinarith only [hc', h12']
    rw [show 2 * D = (2 * (c : ℝ)) / ((a₁ : ℝ) + (a₂ : ℝ)) by ring,
      div_le_div_iff₀ ha₂' hsum_pos]
    linarith only [hmul]
  by_cases hB0 : B ≤ D ^ (11 : ℕ)
  · refine avoidsThree_log12_two_pos_k0 ha₁ ha₂ hc hD1 le_rfl ?_ hB0
    have hD10 : (2 : ℝ) ≤ D ^ (10 : ℕ) :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hD_ge 10)
    calc A ≤ 2 * D := hA_le_2D
      _ ≤ D ^ (10 : ℕ) * D := by gcongr
      _ = D ^ (11 : ℕ) := by ring
  · push Not at hB0
    by_cases hD13 : D ≤ 13 / 10
    · exact avoidsThree_two_pos_interval ha₁ ha₂ hc h₁₂
        (d_lo := 5 / 4) (d_hi := 13 / 10) (q_lo := 21 / 200) (b_hi := 30)
        (r_lo := 59 / 50) (r_hi := 32 / 25)
        (by norm_num) hD_ge hD13 hB0 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · push Not at hD13
      by_cases hD75 : D ≤ 7 / 5
      · exact avoidsThree_two_pos_interval ha₁ ha₂ hc h₁₂
          (d_lo := 13 / 10) (d_hi := 7 / 5) (q_lo := 61 / 500) (b_hi := 24)
          (r_lo := 61 / 50) (r_hi := 63 / 50)
          (by norm_num) hD13.le hD75 hB0 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · -- D > 7/5 and B > D^11: immediately killed by prod(3, 4)!
        push Not at hD75
        have h₁c : a₁ < c := by
          have h1 : (a₁ : ℝ) + (a₂ : ℝ) < (c : ℝ) := (one_lt_div hsum_pos).mp hD1
          have : (a₁ : ℝ) < (c : ℝ) := by linarith
          exact_mod_cast this
        have h₂c : a₂ < c := by
          have h1 : (a₁ : ℝ) + (a₂ : ℝ) < (c : ℝ) := (one_lt_div hsum_pos).mp hD1
          have : (a₂ : ℝ) < (c : ℝ) := by linarith
          exact_mod_cast this
        refine avoidsThree_prod34_two_pos_one_neg ha₁ ha₂ hc h₁c h₂c ?_
        have hA_gt : (7 / 5 : ℝ) < A := lt_trans hD75 (div_lt_div_of_pos_left hc' ha₂' (by linarith))
        have hs_ge : (1000 / 846 : ℝ) ≤ Real.sqrt A := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]
          linarith [show ((1000 / 846 : ℝ) ^ 2) ≤ 7 / 5 by norm_num]
        have hinv_le : (Real.sqrt A)⁻¹ ≤ 846 / 1000 := by
          have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 1000 / 846) hs_ge
          linarith [show (1000 / 846 : ℝ)⁻¹ = 846 / 1000 by norm_num]
        have hB_ge : (7 / 5 : ℝ) ^ (11 : ℕ) ≤ B :=
          le_trans (pow_le_pow_left₀ (by norm_num) hD75.le 11) hB0.le
        have hq_le : (154 / 1000 : ℝ) ≤ 1 - (Real.sqrt A)⁻¹ := by linarith
        have hprod_le : ((7 / 5 : ℝ) ^ (11 : ℕ)) ^ 2 * (154 / 1000 : ℝ) ^ 3 ≤
            B ^ 2 * (1 - (Real.sqrt A)⁻¹) ^ 3 := by gcongr
        have hnum : (1 : ℝ) ≤ ((7 / 5 : ℝ) ^ (11 : ℕ)) ^ 2 * (154 / 1000 : ℝ) ^ 3 := by norm_num
        dsimp only [A, B] at hprod_le
        linarith

end TruthMines.RadoBoundedness
