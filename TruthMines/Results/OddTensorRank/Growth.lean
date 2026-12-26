module

public import TruthMines.Results.OddTensorRank.Triangular
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Discrete growth forced by the two block decompositions

When the mean wire distance is positive, exponentiate the logarithmic
price in units of that distance. The entropy inequality gives discrete
concavity. Tripling then gives a lower bound for the first difference.
This is the scalar part of the polynomial argument of Zhou,
[arXiv:2610.34273](https://arxiv.org/abs/2610.34273).
-/

@[expose] public noncomputable section

namespace TruthMines.OddTensorRank.Growth

variable {d a b c : ℝ}

def mass (d a : ℝ) : ℝ := (2 : ℝ) ^ (a / d)

theorem pos (d a : ℝ) : 0 < mass d a := Real.rpow_pos_of_pos (by norm_num) _

theorem recover (hd : 0 < d) (a : ℝ) : d * Real.logb 2 (mass d a) = a := by
  rw [mass, Real.logb_rpow (by norm_num) (by norm_num)]
  field_simp

private theorem scale (hd : 0 < d) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x ≤ y ↔ d * Real.logb 2 x ≤ d * Real.logb 2 y := by
  rw [mul_le_mul_iff_right₀ hd, Real.logb_le_logb (by norm_num) hx hy]

theorem concave (hd : 0 < d)
    (h : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      d * entropy (fun j : Bool => if j then 1 - θ else θ) +
        (θ * a + (1 - θ) * b) ≤ c + d) :
    mass d a + mass d b ≤ 2 * mass d c := by
  let x := mass d a
  let y := mass d b
  have hx : 0 < x := pos _ _
  have hy : 0 < y := pos _ _
  have hz : 0 < x + y := by positivity
  have e : 1 - x / (x + y) = y / (x + y) := by field_simp; ring
  have u := h (x/(x+y)) (by positivity) ((div_le_iff₀ hz).mpr (by linarith))
  simp only [entropy, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, e,
    Real.logb_div hx.ne' hz.ne', Real.logb_div hy.ne' hz.ne'] at u
  rw [scale hd hz (mul_pos (by norm_num) (pos d c)), Real.logb_mul (by norm_num) (pos d c).ne',
    Real.logb_self_eq_one (by norm_num), mul_add, recover hd c, mul_one]
  rw [← show d * Real.logb 2 x = a from recover hd a,
    ← show d * Real.logb 2 y = b from recover hd b] at u
  field_simp at u ⊢
  apply (mul_le_mul_iff_right₀ hz).mp
  linarith only [u]

theorem triple (hd : 0 < d) (h : d * Real.logb 2 3 + a ≤ b) :
    3 * mass d a ≤ mass d b := by
  rwa [scale hd (mul_pos (by norm_num) (pos d a)) (pos d b),
    Real.logb_mul (by norm_num) (pos d a).ne', mul_add, recover hd a, recover hd b]

private theorem slope (f : ℕ → ℝ)
    (h : ∀ n : ℕ, 0 < n → f (n+2) + f n ≤ 2 * f (n+1)) {r : ℕ} (hr : 0 < r)
    (k : ℕ) : f (r+k) ≤ f r + k * (f (r+1) - f r) := by
  have s (n : ℕ) (hn : r ≤ n) : f (n+1) - f n ≤ f (r+1) - f r := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => linarith only [ih,h n (by omega)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← Nat.add_assoc]
    linarith only [ih, s (r+k) (by omega)]

theorem increment {k r s : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hs : 2*r + s ≤ (k+1)*r) (hd : 0 < d) (H : ℕ → ℝ)
    (h : ∀ n : ℕ, 0 < n → mass d (H (n+2)) + mass d (H n) ≤ 2 * mass d (H (n+1)))
    (t : 3 * mass d (H r) ≤ mass d (H (3*r+s))) :
    2*d / (k+1) * (Real.logb 2 (r+1) - Real.logb 2 r) ≤ H (r+1) - H r := by
  let f (n : ℕ) := mass d (H n)
  have bound : 2 * f r ≤ ((2*r+s : ℕ) : ℝ) * (f (r+1) - f r) := by
    have z := slope f h hr (2*r+s)
    rw [show r+(2*r+s) = 3*r+s by omega] at z
    change 3 * f r ≤ f (3*r+s) at t
    linarith only [t,z]
  have hfr : 0 < f r := pos _ _
  have hdiff : 0 ≤ f (r+1) - f r := by
    exact nonneg_of_mul_nonneg_right (by linarith only [hfr,bound] :
      0 ≤ ((2*r+s : ℕ) : ℝ) * (f (r+1) - f r)) (by positivity)
  have u : 2 * f r ≤ ((k:ℝ)+1) * r * (f (r+1) - f r) :=
    bound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hdiff)
  let L := ((k : ℝ)+1)/2
  have hL : 1 ≤ L := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    unfold L
    linarith
  have hL' : 0 < L := by linarith
  have hrr : (0:ℝ) < r := by positivity
  have ub : 1 / (L * r) ≤ f (r+1) / f r - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hfr]
    field_simp
    unfold L
    linarith only [u]
  have l : ((r:ℝ)+1) / r ≤ (f (r+1) / f r) ^ L := by
    have hpos : 0 < 1 / (L * r) := by positivity
    have v := one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ 1 / (L*r)) hL
    have e : ((r:ℝ)+1) / r = 1 + L * (1 / (L*r)) := by field_simp
    rw [e]
    exact v.trans (Real.rpow_le_rpow (by positivity) (by linarith only [ub]) hL'.le)
  have hfn : 0 < f (r+1) := pos _ _
  have w := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) l
  rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
    Real.logb_div (by positivity) hrr.ne', Real.logb_div hfn.ne' hfr.ne'] at w
  have g : d * (Real.logb 2 (r+1) - Real.logb 2 r) ≤ L * (H (r+1) - H r) := by
    refine (mul_le_mul_of_nonneg_left w hd.le).trans_eq ?_
    rw [mul_left_comm, mul_sub d, show d * Real.logb 2 (f (r+1)) = H (r+1) from recover hd _,
      show d * Real.logb 2 (f r) = H r from recover hd _]
  unfold L at g
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [g]

end TruthMines.OddTensorRank.Growth
