module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Finite Fourier grids

Angles are measured in turns. Only the grid identities below are needed for inversion.
-/

@[expose] public section

noncomputable section

namespace TruthMines.TorusShaping

open Finset Complex

open scoped ComplexConjugate

def wave (t : ℝ) : ℂ := exp (((2 * Real.pi * t : ℝ) : ℂ) * I)

def root (p : ℕ) : ℂ := exp (2 * (Real.pi : ℂ) * I / p)

def pt (p a : ℕ) : ℂ := root p ^ a

lemma root_primitive {p : ℕ} (hp : 0 < p) : IsPrimitiveRoot (root p) p :=
  isPrimitiveRoot_exp _ hp.ne'

lemma pt_wave (p a : ℕ) : pt p a = wave ((a : ℝ) / p) := by
  unfold pt root wave
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

@[simp] lemma norm_wave (t : ℝ) : ‖wave t‖ = 1 := norm_exp_ofReal_mul_I _

@[simp] lemma norm_pt (p a : ℕ) : ‖pt p a‖ = 1 := by rw [pt_wave, norm_wave]

@[simp] lemma norm_root (p : ℕ) : ‖root p‖ = 1 := by
  simpa only [pt, pow_one] using norm_pt p 1

lemma wave_lip (s t : ℝ) : ‖wave s - wave t‖ ≤ 8 * |s - t| := by
  have h : wave s - wave t = (exp (I * ((2 * Real.pi * (s - t) : ℝ) : ℂ)) - 1) * wave t := by
    unfold wave
    rw [sub_mul, one_mul, ← exp_add]
    push_cast
    congr 2
    ring
  rw [h, norm_mul, norm_wave, mul_one, norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
      abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  apply le_trans (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num : (0:ℝ) ≤ 2))
  rw [abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num), abs_mul,
    abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg (s - t))]

lemma near_pt {p : ℕ} (hp : 0 < p) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ a : ℕ, ‖z - pt p a‖ ≤ 8 / (p : ℝ) := by
  let t := z.arg / (2 * Real.pi) + 1
  have ht : 0 ≤ t := by
    have hh : -1 ≤ z.arg / (2 * Real.pi) := by
      apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
      linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
    unfold t
    linarith
  have hzt : z = wave t := by
    have ha := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, ofReal_one, one_mul] at ha
    unfold wave t
    rw [show 2 * Real.pi * (z.arg / (2 * Real.pi) + 1) = z.arg + 2 * Real.pi by
      field_simp, ofReal_add, add_mul, exp_add, ha]
    simp [Complex.exp_two_pi_mul_I]
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp
  let a := ⌊t * (p : ℝ)⌋₊
  have hal : (a : ℝ) ≤ t * p := Nat.floor_le (by positivity)
  have hau : t * p < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨a,?_⟩
  rw [pt_wave, hzt]
  refine (wave_lip _ _).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hpr).mpr hal)),
    le_div_iff₀ hpr]
  field_simp
  linarith

lemma conj_cancel_pow {z : ℂ} (hz : ‖z‖ = 1) (t : ℕ) : z ^ t * conj z ^ t = 1 := by
  rw [← mul_pow, Complex.mul_conj', hz]
  simp

lemma grid_cancel {N k : ℕ} (hk : 0 < k) (h : k < N) :
    ∑ j ∈ range N, pt N j ^ k = 0 := by
  have pr := root_primitive (hk.trans h)
  simp_rw [pt, ← pow_mul, Nat.mul_comm _ k, pow_mul]
  rw [geom_sum_eq (pr.pow_ne_one_of_pos_of_lt hk.ne' h), ← pow_mul, Nat.mul_comm k N,
    pow_mul, pr.pow_eq_one, one_pow, sub_self, zero_div]

lemma grid_orth {N a b : ℕ} (ha : a < N) (hb : b < N) :
    ∑ j ∈ range N, pt N j ^ a * conj (pt N j) ^ b = if a = b then (N : ℂ) else 0 := by
  have step {s t : ℕ} (hst : t < s) (hs : s < N) :
      ∑ j ∈ range N, pt N j ^ s * conj (pt N j) ^ t = 0 := by
    refine Eq.trans ?_ (grid_cancel (Nat.sub_pos_of_lt hst) ((Nat.sub_le s t).trans_lt hs))
    apply sum_congr rfl
    intro j _
    calc
      _ = pt N j ^ (s - t + t) * conj (pt N j) ^ t := by rw [Nat.sub_add_cancel hst.le]
      _ = _ := by rw [pow_add, mul_assoc, conj_cancel_pow (norm_pt _ _), mul_one]
  split
  next h =>
    subst b
    simp [conj_cancel_pow (norm_pt _ _)]
  next h =>
    rcases lt_or_gt_of_ne h with hlt|hlt
    · have hh := congrArg (starRingEnd ℂ) (step hlt hb)
      simpa only [map_sum, map_mul, map_pow, starRingEnd_self_apply, map_zero, mul_comm] using hh
    · exact step hlt ha

end TruthMines.TorusShaping

end
