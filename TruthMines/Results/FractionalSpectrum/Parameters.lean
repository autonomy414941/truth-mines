module

public import TruthMines.Results.FractionalSpectrum.TokenBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choosing the tilt. The product of the first two rates has
no linear term in u−1. Taking a high root of d/β leaves the strict
saving from the third rate intact. -/

@[expose] public noncomputable section

open scoped Classical Matrix
open Finset Matrix
open TruthMines.Core.LinearAlgebra.PSDProducts TruthMines.Core.Combinatorics.Pentagon TruthMines.Core.Combinatorics.PentagonKernel
namespace TruthMines.Results.FractionalSpectrum

variable {d q m : ℕ} {u r : ℝ}

def inRate (d : ℕ) (u : ℝ) := width d * rowWeight (beta*u)
def outRate (d : ℕ) (u : ℝ) := width d * rowWeight (beta/u)
def tokenRate (d : ℕ) := 99/100 * rate d

theorem inRate_pos (hd : 0 < d) (hu : 0 < u) : 0 < inRate d u :=
  mul_pos (Nat.cast_pos.mpr (width_pos hd)) (rowWeight_pos (mul_pos beta_pos hu).le)

theorem outRate_pos (hd : 0 < d) (hu : 0 < u) : 0 < outRate d u :=
  mul_pos (Nat.cast_pos.mpr (width_pos hd)) (rowWeight_pos (div_pos beta_pos hu).le)

theorem tokenRate_pos (hd : 0 < d) : 0 < tokenRate d :=
  mul_pos (by norm_num) (rate_pos hd)

structure Choice (d m : ℕ) (u r : ℝ) : Prop where
  lower : 1 ≤ u
  upper : u ≤ 2*beta
  power : u^m = d / beta
  pos : 0 < r
  lt : r < 1
  bound : (inRate d u * outRate d u)^m * tokenRate d ≤ (r * rate d)^(2*m+1)

theorem Choice.u_pos (h : Choice d m u r) : 0 < u := zero_lt_one.trans_le h.lower

theorem Choice.output_low (h : Choice d m u r) : 1/2 ≤ beta/u :=
  (le_div_iff₀ h.u_pos).mpr (by linarith [h.upper])

theorem Choice.output_high (h : Choice d m u r) : beta/u ≤ beta :=
  div_le_self beta_pos.le h.lower

private theorem product_rates (d : ℕ) (hu : 1 ≤ u) :
    inRate d u * outRate d u ≤ (rate d)^2 * (1+(u-1)^2) := by
  have h : 0 < u := by linarith
  have he : rowWeight (beta*u)*rowWeight (beta/u) = (rowWeight beta)^2 + (2*beta/u)*(u-1)^2 := by
    unfold rowWeight
    field_simp
    ring
  have h₁ : 2*beta/u ≤ (rowWeight beta)^2 := by
    refine le_trans (div_le_self (by linarith [beta_pos]) hu) ?_
    unfold rowWeight
    nlinarith [beta_pos]
  have h₂ : rowWeight (beta*u)*rowWeight (beta/u) ≤ (rowWeight beta)^2 * (1+(u-1)^2) := by
    rw [he,mul_add,mul_one]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))
  unfold inRate outRate rate
  convert mul_le_mul_of_nonneg_left h₂ (sq_nonneg (width d : ℝ)) using 1 <;> ring

private theorem small_power {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hm : m*x ≤ 1/200) :
    (1+x)^m ≤ 200/199 := by
  have h := one_add_mul_le_pow (by linarith : -2 ≤ -x) m
  have h₁ : (199/200 : ℝ) ≤ (1-x)^m := by
    rw [sub_eq_add_neg]
    linarith
  have h₂ : ((1-x)*(1+x))^m ≤ 1 :=
    pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg x])
  rw [mul_pow] at h₂
  linarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (1+x)^m by positivity)]

private theorem small_root {D : ℝ} (hD : 1 ≤ D) :
    ∃ (m : ℕ) (u : ℝ), 1 ≤ u ∧ u ≤ 2*beta ∧ u^m = D ∧
      (1+(u-1)^2)^m ≤ 200/199 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (200 * D^2)
  have he : (200 : ℝ) ≤ m := by nlinarith
  have hp : (0 : ℝ) < m := by linarith
  have hn := (Nat.cast_pos.mp hp).ne'
  let u := D ^ (m : ℝ)⁻¹
  have hu : 1 ≤ u := Real.one_le_rpow hD (by positivity)
  have hu' : u^m = D := Real.rpow_inv_natCast_pow (by linarith) hn
  have h₁ := one_add_mul_le_pow (show -2 ≤ u-1 by linarith) m
  rw [show 1+(u-1) = u by ring, hu'] at h₁
  have h₂ : (m : ℝ) * (u-1)^2 ≤ 1/200 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    have e : ((m : ℝ)*(u-1))^2 ≤ D^2 := by
      exact pow_le_pow_left₀ (by nlinarith) (by linarith) _
    nlinarith
  have h₃ : (u-1)^2 ≤ 1/200 := by
    exact (le_mul_of_one_le_left (sq_nonneg _) (by linarith : (1 : ℝ) ≤ m)).trans h₂
  exact ⟨m,u,hu,by nlinarith [beta_lb],hu',small_power (sq_nonneg _) (by linarith) h₂⟩

theorem choose (hd : 0 < d) : ∃ (m : ℕ) (u r : ℝ), Choice d m u r := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : 1 ≤ (d : ℝ)/beta := (le_div_iff₀ beta_pos).mpr (by linarith [beta_ub])
  obtain ⟨m,u,hu,hu',hp,hm⟩ := small_root hD
  obtain ⟨r,hr,h₁,h₂⟩ := exists_pow_btwn (show 2*m+1 ≠ 0 by omega)
    (by norm_num : (200/199 : ℝ)*(99/100) < 1) zero_lt_one
  have hlt : r < 1 := lt_of_pow_lt_pow_left₀ (2*m+1) zero_le_one (by simpa using h₂)
  refine ⟨m,u,r,hu,hu',hp,hr,hlt,?_⟩
  have h₃ := rate_pos hd
  have hp' : 0 < u := by linarith
  have h₄ := pow_le_pow_left₀ (mul_pos (inRate_pos hd hp') (outRate_pos hd hp')).le
    (product_rates d hu) m
  rw [mul_pow (rate d ^ 2)] at h₄
  have h₅ := h₄.trans (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (rate d ^ 2)^m))
  refine (mul_le_mul_of_nonneg_right h₅ (tokenRate_pos hd).le).trans ?_
  rw [mul_pow r]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₁.le
    (by positivity : 0 ≤ rate d ^ (2*m+1)))
  rw [tokenRate,pow_succ (rate d) (2*m),pow_mul]
  ring

theorem exists_large : ∃ d q, Large d q := by
  have h : ∃ q : ℕ, (5 : ℝ) ≤ (101/100)^q := by
    refine ⟨400,?_⟩
    have e := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1/100) 400
    rw [show (1 : ℝ)+1/100 = 101/100 by norm_num] at e
    exact le_trans (by norm_num) e
  obtain ⟨q,hq⟩ := h
  obtain ⟨d,hd⟩ := exists_nat_gt (100+8*(100 : ℝ)^(2*(q+1)))
  have he : (100 : ℝ) ≤ d := by
    exact le_trans (le_add_of_nonneg_right (by positivity)) hd.le
  have hd' : 100 ≤ d := by exact_mod_cast he
  refine ⟨d,q,hd',?_,hq⟩
  rw [width,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ 2*d)]
  push_cast
  linarith

end TruthMines.Results.FractionalSpectrum
