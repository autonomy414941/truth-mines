/-
Adapted from Danil Pokulevskii, E160Upper/CentreBounds.lean (Apache-2.0).
Source revision and changes are documented in NOTICE.md.
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

/-!
# Aggregate numerical bounds for the probabilistic thin-shell construction

The main centre lemma uses a union bound over the finite grid. This module
verifies the error terms for an explicit family count and multiplicity cap.
-/

@[expose] public section

namespace TruthMines.Results.ProgressionColors

open Real

theorem log_four_bounds : (1:ℝ) ≤ log 4 ∧ log 4 ≤ 2 := by
  rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
  push_cast
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]

theorem family_exp_bounds (m : ℕ) :
    exp m ≤ ((4:ℝ)^m) ∧ (4:ℝ)^m ≤ exp (2*m) := by
  obtain ⟨hl,hu⟩ := log_four_bounds
  rw [← exp_log (by norm_num : (0:ℝ) < 4), ← exp_nat_mul]
  constructor <;> apply exp_le_exp.mpr <;> nlinarith [Nat.cast_nonneg (α:=ℝ) m]

theorem grid_exponential_bound {q k D : ℕ} (hk : 1 ≤ k)
    (hq : q ≤ 7 * 4^k) :
    (q:ℝ)^D ≤ exp (6*(k:ℝ)*D) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hb : (q:ℝ) ≤ 7*4^k := by exact_mod_cast hq
  have h7 : (7:ℝ) ≤ exp 3 := by
    have h := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 3 by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  calc
    _ ≤ (7*4^k : ℝ)^D := pow_le_pow_left₀ (Nat.cast_nonneg _) hb _
    _ ≤ (exp 3 * exp (2*k))^D := by
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul h7 (family_exp_bounds k).2 (by positivity) (by positivity)) _
    _ = exp ((D:ℝ)*(3+2*k)) := by rw [← exp_add, exp_nat_mul]
    _ ≤ _ := exp_le_exp.mpr (by
      have hh : (3:ℝ)+2*k ≤ 6*k := by linarith
      have hh' := mul_le_mul_of_nonneg_left hh (show (0:ℝ)≤D by positivity)
      nlinarith only [hh'])

theorem multiplicity_bit_budget {k : ℕ} (_hk : 1 ≤ k) :
    exp ((10:ℝ)^10 * k) ≤ (2:ℝ)^((10^11)*k) := by
  rw [← exp_log (by norm_num : (0:ℝ)<2), ← exp_nat_mul]
  apply exp_le_exp.mpr
  push_cast
  have hh : (1/10:ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr hh)]

theorem multiplicity_far_above_grid {k m D : ℕ}
    (hk : 1024 ≤ k) (hm : (m:ℝ) ≤ D) (hD : (D:ℝ) ≤ 10^8*(k:ℝ)^4) :
    6*(k:ℝ)*D+3*m+2 ≤ (2:ℝ)^((10^11)*k)/2 := by
  have pk : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hk' : (1024:ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ k := by linarith
  have hbound : (6*(k:ℝ)*D+3*m+2) ≤ 12*10^8*(k:ℝ)^5 := by
    have h1 := mul_le_mul_of_nonneg_left hD (show 0 ≤ 6*(k:ℝ) by positivity)
    have h2 : (k:ℝ)^4 ≤ (k:ℝ)^5 := by
      exact pow_le_pow_right₀ hk1 (by decide)
    have h3 : (1:ℝ) ≤ (k:ℝ)^5 := one_le_pow₀ hk1
    nlinarith only [h1,h2,h3,hm,hD]
  have h := pow_div_factorial_le_exp ((10:ℝ)^10*k) (show (0:ℝ) ≤ (10:ℝ)^10*k by positivity) 5
  norm_num [mul_pow, Nat.factorial] at h
  have hm' := multiplicity_bit_budget (by omega : 1 ≤ k)
  norm_num at hm'
  nlinarith only [h,hm',hbound,show (0:ℝ) ≤ (k:ℝ)^5 by positivity]

theorem centre_global_error {q k m D : ℕ} (hk : 1024 ≤ k)
    (hm1 : (1:ℝ) ≤ m) (hp : 6*(k:ℝ)*D+2 ≤ exp ((m:ℝ)/2)) (hm : (m:ℝ) ≤ D)
    (hD : (D:ℝ) ≤ 10^8*(k:ℝ)^4) (hq : q ≤ 7 * 4^k) :
    (q:ℝ)^D * (exp (-exp ((m:ℝ)/2)) +
      exp (-(10:ℝ)*m*(k*D:ℕ)) +
      (4:ℝ)^m*(m:ℝ)*exp (-((2:ℝ)^((10^11)*k))/2)) < 1 := by
  have X := grid_exponential_bound (by omega : 1 ≤ k) (D:=D) hq
  have hB := multiplicity_far_above_grid hk hm hD
  have hL := (family_exp_bounds m).2
  have hM : (m:ℝ) ≤ exp m := by linarith [add_one_le_exp (m:ℝ)]
  have he2 : exp (-2) ≤ (1/4:ℝ) := by
    have h4 : 4 ≤ exp (2:ℝ) := by
      have h' := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 2 by norm_num) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at h'
      linarith
    rw [exp_neg]
    simpa only [one_div] using (inv_le_inv₀ (exp_pos _) (by norm_num : (0:ℝ)<4)).mpr h4
  have h₁ : (q:ℝ)^D * exp (-exp ((m:ℝ)/2)) ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_right X (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact (exp_le_exp.mpr (by linarith)).trans he2
  have h₂ : (q:ℝ)^D * exp (-(10:ℝ)*m*(k*D:ℕ)) ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_right X (exp_pos _).le).trans ?_
    rw [← exp_add]
    apply (exp_le_exp.mpr ?_).trans he2
    push_cast
    have hD1 : (1:ℝ) ≤ D := hm1.trans hm
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1≤k by omega)
    have hprod : (1:ℝ) ≤ k*D := one_le_mul_of_one_le_of_one_le hk1 hD1
    nlinarith [mul_nonneg (sub_nonneg.mpr hm1) (show (0:ℝ)≤k*D by positivity)]
  have h₃ : (q:ℝ)^D * ((4:ℝ)^m*(m:ℝ)*exp (-((2:ℝ)^((10^11)*k))/2)) ≤ 1/4 := by
    calc
      _ ≤ exp (6*(k:ℝ)*D) * (exp (2*m)*exp m*exp (-((2:ℝ)^((10^11)*k))/2)) := by
        gcongr
      _ ≤ _ := by
        rw [← exp_add, ← exp_add, ← exp_add]
        exact (exp_le_exp.mpr (by linarith)).trans he2
  linarith only [h₁,h₂,h₃]

/-- These are the normalized radial parameters for one coordinate block. -/
theorem centre_radius_parameters {k n : ℕ} (hk : 1 ≤ k)
    (hn : (n:ℝ) = 10^8*(k:ℝ)^2) :
    let δ : ℝ := (1/10000) * (1/(k:ℝ)^2)
    let rd := √((1-δ)*(n:ℝ))
    let ri := √((1-δ/2)*(n:ℝ))
    let r := √(n:ℝ)
    let R := r + 3*√(512*(1/(k:ℝ)^2)*(n:ℝ))
    0 < δ ∧ δ < 1 ∧ rd ≤ ri ∧ 0 < ri ∧ ri ≤ r ∧ r ≤ R ∧
      (ri/r)^n ≤ exp (-2500) ∧
      1001*(R/r)^n ≤ ((2:ℝ)^((10^11)*k))/8 := by
  let δ : ℝ := (1/10000)*(1/(k:ℝ)^2)
  let r := √(n:ℝ)
  let ri := √((1-δ/2)*(n:ℝ))
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hnp : (0:ℝ) < n := by rw [hn]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ < 1 := by
    have hh : (1:ℝ) / (k:ℝ)^2 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ hk1)
    dsimp [δ]
    linarith
  have hhalf : 0 < 1-δ/2 := by linarith
  have hri : 0 < ri := sqrt_pos.2 (mul_pos hhalf hnp)
  have hrp : 0 < r := sqrt_pos.2 hnp
  have hri' : ri ≤ r := by
    apply sqrt_le_sqrt
    nlinarith [mul_pos hδ hnp]
  have hδn : δ * (n:ℝ) = 10000 := by
    rw [hn,show δ = (1/10000)*(1/(k:ℝ)^2) from rfl]
    field_simp
    norm_num
  have hsq : (ri/r)^2 = 1-δ/2 := by
    have he : ri^2 = (1-δ/2)*(n:ℝ) := sq_sqrt (by positivity)
    have he' : r^2 = n := sq_sqrt hnp.le
    rw [div_pow, he, he',mul_div_cancel_right₀ _ hnp.ne']
  have hl : log (ri/r) ≤ -δ/4 := by
    have hl := log_le_sub_one_of_pos hhalf
    rw [← hsq, log_pow] at hl
    push_cast at hl
    linarith
  have hrsmall : (ri/r)^n ≤ exp (-2500) := by
    have ht : 0 < ri/r := div_pos hri hrp
    apply (log_le_log_iff (pow_pos ht _) (exp_pos _)).1
    rw [log_exp, log_pow]
    nlinarith [mul_le_mul_of_nonneg_left hl hnp.le]
  have hRr :
      (r + 3*√(512*(1/(k:ℝ)^2)*(n:ℝ)))/r ≤ 1+70/(k:ℝ) := by
    have hfact : √(512*(1/(k:ℝ)^2)*(n:ℝ)) = √(512:ℝ)/(k:ℝ)*r := by
      rw [sqrt_mul (by positivity : 0 ≤ (512:ℝ)*(1/(k:ℝ)^2)),
        sqrt_mul (by norm_num : 0 ≤ (512:ℝ)), sqrt_div (by norm_num : 0 ≤ (1:ℝ)),
        sqrt_one,sqrt_sq hk0.le,div_eq_mul_inv (√(512:ℝ)) (k:ℝ)]
      simp [r]
    rw [hfact, add_div, div_self hrp.ne', ← mul_assoc, mul_div_cancel_right₀ _ hrp.ne']
    have hv : √(512:ℝ) ≤ 70/3 := by
      apply (sqrt_le_left (by norm_num : (0:ℝ)≤70/3)).2
      norm_num
    have hve := div_le_div_of_nonneg_right hv hk0.le
    rw [div_div] at hve
    have heq : (70:ℝ)/(3*k)=(70:(ℝ))/(k:ℝ)/3 := by field_simp
    rw [heq] at hve
    linarith
  have hcount :
      1001*((r + 3*√(512*(1/(k:ℝ)^2)*n))/r)^n ≤ ((2:ℝ)^((10^11)*k))/8 := by
    have hRat : 0 ≤ (r + 3*√(512*(1/(k:ℝ)^2)*n))/r := by positivity
    have hpow : ((r + 3*√(512*(1/(k:ℝ)^2)*n))/r)^n ≤ exp (70*(n:ℝ)/(k:ℝ)) := by
      have hb₁ := pow_le_pow_left₀ hRat hRr n
      have hb₂ := pow_le_pow_left₀ (show 0≤1+70/(k:ℝ) by positivity)
        (by simpa only [add_comm] using add_one_le_exp (70/(k:ℝ))) n
      rw [← exp_nat_mul] at hb₂
      rw [← mul_div_assoc, mul_comm (n:ℝ) 70] at hb₂
      exact hb₁.trans hb₂
    have hconst : (8*1001:ℝ) ≤ exp 16 := by
      have ht : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) ht 16
      rw [← exp_nat_mul] at hh
      norm_num at hh
      linarith
    have hf : 16+70*(n:ℝ)/(k:ℝ) ≤ 10^10*(k:ℝ) := by
      rw [hn, show (70:ℝ)*(10^8*(k:ℝ)^2)/(k:ℝ)=70*10^8*(k:ℝ) by field_simp]
      linarith
    have hb := multiplicity_bit_budget hk
    have hh := calc
      (8*1001:ℝ)*((r+3*√(512*(1/(k:ℝ)^2)*n))/r)^n
          ≤ exp 16*exp (70*(n:ℝ)/(k:ℝ)) :=
        mul_le_mul hconst hpow (pow_nonneg hRat _) (exp_pos _).le
      _ = exp (16+70*(n:ℝ)/(k:ℝ)) := (exp_add _ _).symm
      _ ≤ ((2:ℝ)^((10^11)*k)) := (exp_le_exp.mpr hf).trans hb
    linarith only [hh]
  exact ⟨hδ,hδ',sqrt_le_sqrt (by
    change (1-δ)*(n:ℝ) ≤ (1-δ/2)*n
    nlinarith [mul_pos hδ hnp]),hri,hri',
    le_add_of_nonneg_right (by positivity),hrsmall,hcount⟩

end TruthMines.Results.ProgressionColors
