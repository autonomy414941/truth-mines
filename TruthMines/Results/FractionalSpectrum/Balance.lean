module

public import TruthMines.Results.FractionalSpectrum.Parameters
public import TruthMines.Results.FractionalSpectrum.Boxes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cancellation of the three weights. The third term uses the
input distance in place of the output distance. Taking powers
m, m, 1 exactly recovers the (2m+1)-st power of the original entry. -/

@[expose] public noncomputable section

open scoped Classical Matrix
open Finset Matrix
open TruthMines.Core.LinearAlgebra.PSDProducts TruthMines.Core.Combinatorics.Pentagon TruthMines.Core.Combinatorics.PentagonKernel
namespace TruthMines.Results.FractionalSpectrum

variable {d n a b m : ℕ} {u r : ℝ} {f : Input d a n → Output d b n}

def sites (x : Output d b n) : Word Site n := fun i => (x.2 i).1

theorem sample_on {x y : Input d a n} (h : Compatible (f x) (f y)) (z : ℝ) :
    sample f z x y = tilt (z/d) (sites (f x)) (sites (f y)) := by
  rw [sample_apply,ite_eq_left h.1,tilt]
  apply prod_congr rfl
  intro i _
  unfold sites
  rcases h.2 i with e|e
  · rw [e,kernel_diag,ite_eq_left rfl]
  · rw [kernel_near z e,ite_eq_right (near_ne _ _ e)]

theorem balance (hd : 0 < d) (h : Choice d m u r) (f : Input d a n → Output d b n)
    (x y : Input d a n) :
    (sample f beta x y)^(2*m+1) =
      (inputTerm f u x y * sample f (beta/u) x y)^m * tokenTerm f x y := by
  by_cases hc : Compatible (f x) (f y)
  · have hb := beta_pos
    have hu := h.u_pos
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have e : tilt u (outer x) (outer y)^m * tilt (beta/d) (outer x) (outer y) = 1 := by
      rw [← tilt_pow,← tilt_mul,h.power, show (d : ℝ)/beta*(beta/d) = 1 by field_simp,tilt_one]
    have k : sample f (beta/u) x y ^ m = sample f beta x y ^m * sample f beta x y := by
      have t : ((beta/u)/d)^m = (beta/d)^m*(beta/d) := by
        rw [show (beta/u)/d = beta/d/u by ring,div_pow,h.power]
        field_simp
      rw [sample_on hc, sample_on hc, ← tilt_pow, t, tilt_mul, tilt_pow]
    simp only [tokenTerm,of_apply,ite_eq_left hc,inputTerm,mul_pow,k]
    conv_lhs => rw [← mul_one ((sample f beta x y)^(2*m+1)), ← e]
    ring
  · have e : sample f beta x y = 0 := by_contra fun he => hc (sample_support he)
    simp [e, tokenTerm, hc]

private theorem combine {T X Y Z A B C D : ℝ}
    (ht : 0 ≤ T) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D)
    (h : T^(2*m+1) = (X*Y)^m * Z) (p : (A*B)^m*C ≤ D^(2*m+1)) (n : ℕ) :
    T ≤ D^n * (X/A^n + Y/B^n + Z/C^n) := by
  let W := X/A^n + Y/B^n + Z/C^n
  have x : 0 ≤ X/A^n := by positivity
  have y : 0 ≤ Y/B^n := by positivity
  have z : 0 ≤ Z/C^n := by positivity
  have w : 0 ≤ W := by unfold W; positivity
  have x' : X ≤ W * A^n := (div_le_iff₀ (by positivity)).mp (by unfold W; linarith)
  have y' : Y ≤ W * B^n := (div_le_iff₀ (by positivity)).mp (by unfold W; linarith)
  have z' : Z ≤ W * C^n := (div_le_iff₀ (by positivity)).mp (by unfold W; linarith)
  change T ≤ D^n * W
  rw [← pow_le_pow_iff_left₀ ht (show 0 ≤ D^n*W by positivity)
    (show 2*m+1 ≠ 0 by omega),h]
  have h₁ := mul_le_mul_of_nonneg x' y' hx (by positivity)
  have h₂ := pow_le_pow_left₀ (mul_nonneg hx hy) h₁ m
  have h₃ := mul_le_mul_of_nonneg h₂ z' (by positivity) (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) p n)
    (show 0 ≤ W^(2*m+1) by positivity)
  calc
    _ ≤ (W * A^n * (W * B^n))^m * (W * C^n) := h₃
    _ = W^(2*m+1) * ((A*B)^m*C)^n := by ring_nf
    _ ≤ W^(2*m+1) * (D^(2*m+1))^n := h₄
    _ = _ := by ring_nf

theorem entry_bound (hd : 0 < d) (h : Choice d m u r)
    (f : Input d a n → Output d b n) (x y : Input d a n) :
    sample f beta x y ≤ (r*rate d)^n * (inputTerm f u x y / inRate d u ^ n +
      sample f (beta/u) x y / outRate d u ^ n + tokenTerm f x y / tokenRate d ^ n) := by
  have p := sample_nonneg beta_pos.le f x y
  exact combine p (mul_nonneg p (tilt_pos h.u_pos _ _).le)
    (sample_nonneg (div_nonneg beta_pos.le h.u_pos.le) f x y) (token_nonneg f x y)
    (inRate_pos hd h.u_pos) (outRate_pos hd h.u_pos) (tokenRate_pos hd)
    (mul_pos h.pos (rate_pos hd)) (balance hd h f x y) h.bound n

theorem combined_bound (hd : 0 < d) (h : Choice d m u r)
    (f : Input d a n → Output d b n) :
    total (sample f beta) ≤ (r*rate d)^n * (total (inputTerm f u) / inRate d u ^ n +
      total (sample f (beta/u)) / outRate d u ^ n + total (tokenTerm f) / tokenRate d ^ n) := by
  unfold total
  simp only [sum_div,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => entry_bound hd h f x y

end TruthMines.Results.FractionalSpectrum
