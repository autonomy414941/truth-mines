module

public import TruthMines.Results.SubWeyl.Statement
public import TruthMines.Results.SubWeyl.Uniform

/-!
# Absolute powers and the two infinite parameters of a Hecke series

Real logarithms agree with the logarithm of the absolute value. All the
differentiations in the spatial variable take place off the origin.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Real
open scoped ContDiff

/-- A summand on the unit strip. At a nonsquare radicand neither
embedding is zero there. -/
def stripTerm (d u : ℝ) (j : ℤ) (s : ℂ) (z : ℤ × ℤ) : ℂ :=
  let x := (z.1 : ℝ) + d*z.2
  let y := (z.1 : ℝ) - d*z.2
  if u⁻¹ ≤ |x| ∧ |x| < 1 then
    absPower (beta u j-s) x * absPower (-beta u j-s) y
  else 0

variable {x y u : ℝ} {j : ℤ}

theorem split_power (ρ σ : ℂ) (x : ℝ) :
    absPower (ρ+σ) x = absPower ρ x * absPower σ x := by
  rw [absPower,add_mul,Complex.exp_add]; rfl

theorem absPower_ne (ρ : ℂ) (x : ℝ) : absPower ρ x ≠ 0 := Complex.exp_ne_zero _

theorem absPower_mul (ρ : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    absPower ρ (x*y) = absPower ρ x * absPower ρ y := by
  simp only [absPower,Real.log_abs,Real.log_mul hx hy,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem absPower_div (ρ : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    absPower ρ (x/y) = absPower ρ x / absPower ρ y := by
  simp only [absPower,Real.log_abs,Real.log_div hx hy,Complex.ofReal_sub,mul_sub,Complex.exp_sub]

theorem absPower_inv (ρ : ℂ) (x : ℝ) : absPower ρ x⁻¹ = (absPower ρ x)⁻¹ := by
  simp [absPower,Real.log_inv,Complex.exp_neg]

theorem absPower_pow (ρ : ℂ) (x : ℝ) (k : ℕ) :
    absPower ρ (x^k) = (absPower ρ x)^k := by
  simp only [absPower,Real.log_abs,Real.log_pow,Complex.ofReal_mul,Complex.ofReal_natCast,
    mul_left_comm ρ (k:ℂ),Complex.exp_nat_mul]

theorem absPower_congr (ρ : ℂ) (e : |x| = |y|) :
    absPower ρ x = absPower ρ y := by rw [absPower,e,absPower]

theorem norm_absPower (ρ : ℂ) (hx : x ≠ 0) :
    ‖absPower ρ x‖ = |x| ^ ρ.re := by
  rw [absPower,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,Real.rpow_def_of_pos (abs_pos.mpr hx),mul_comm]

theorem pow_smooth_off (ρ : ℂ) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (absPower ρ) x := by
  unfold absPower
  simp only [Real.log_abs]
  exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x
    (contDiffAt_id.log hx))).cexp

theorem pow_deriv_off (ρ : ℂ) (hx : x ≠ 0) :
    HasDerivAt (absPower ρ) (absPower ρ x * (ρ * ↑(x⁻¹))) x := by
  unfold absPower
  simp only [Real.log_abs]
  exact ((Real.hasDerivAt_log hx).ofReal_comp.const_mul ρ).cexp

theorem weighted_deriv (ρ : ℂ) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => (t:ℂ) * absPower ρ t) ((1+ρ)*absPower ρ x) x := by
  have ht : (x:ℂ) ≠ 0 := by exact_mod_cast hx
  convert (hasDerivAt_id' x).ofReal_comp.mul (pow_deriv_off ρ hx) using 1
  push_cast
  field_simp

@[simp] theorem beta_re (u : ℝ) (j : ℤ) : (beta u j).re = 0 := by simp [beta]

theorem beta_nonzero (hu : 1 < u) (hj : j ≠ 0) : beta u j ≠ 0 := by
  have hl := Real.log_pos hu
  unfold beta angleFreq
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (div_ne_zero (mul_ne_zero pi_pos.ne' (by exact_mod_cast hj)) hl.ne')) Complex.I_ne_zero

theorem period (hu : 1 < u) (j : ℤ) : absPower (2*beta u j) u = 1 := by
  have hl : ((Real.log u : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (log_pos hu).ne'
  rw [absPower,Real.log_abs,Complex.exp_eq_one_iff]
  refine ⟨j,?_⟩
  unfold beta angleFreq
  push_cast
  field_simp

def first (u : ℝ) (j : ℤ) (s : ℂ) := beta u j-s
def second (u : ℝ) (j : ℤ) (s : ℂ) := -beta u j-s
def vertical (t : ℝ) := (1:ℂ)/2 + t*Complex.I

@[simp] theorem first_re (u : ℝ) (j : ℤ) (s : ℂ) :
    (first u j s).re = -s.re := by simp [first]

@[simp] theorem second_re (u : ℝ) (j : ℤ) (s : ℂ) :
    (second u j s).re = -s.re := by simp [second]

@[simp] theorem vertical_re (t : ℝ) : (vertical t).re = (1:ℝ)/2 := by
  simp [vertical]

theorem same_ratio (hu : 1 < u) (j : ℤ) (s : ℂ) :
    absPower (first u j s) u = absPower (second u j s) u := by
  have h : first u j s = 2*beta u j + second u j s := by unfold first second; ring
  rw [h,split_power,period hu,one_mul]

theorem shift_one (ρ : ℂ) (hx : 0 < x) :
    absPower (1+ρ) x = (x:ℂ) * absPower ρ x := by
  rw [split_power,show absPower 1 x = (x:ℂ) from by
    rw [absPower,one_mul,← Complex.ofReal_exp,Real.log_abs,exp_log hx]]

def verticalFreq (c t : ℝ) := (c-t)/(2*π)

theorem vertical_factor (c t x : ℝ) :
    absPower (c*Complex.I-vertical t) x =
      absPower (-(1:ℂ)/2) x * wave (verticalFreq c t * log x) := by
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  simp only [absPower,Real.log_abs,wave,vertical,verticalFreq,← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

theorem vertical_cond (u : ℝ) (j : ℤ) (t : ℝ) :
    conductor (verticalFreq (angleFreq u j) t) (verticalFreq (-angleFreq u j) t)
      ≤ height u j t := by
  have h : ∀ c : ℝ, |verticalFreq c t| ≤ |c-t| := by
    intro c
    rw [verticalFreq,abs_div,abs_of_pos (show 0 < 2*π by positivity),
      div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [Real.two_le_pi])
  unfold conductor height
  exact mul_le_mul (add_le_add_right (h _) _) (add_le_add_right (h _) _) (by positivity)
    (by positivity)

end TruthMines.Results.SubWeyl
