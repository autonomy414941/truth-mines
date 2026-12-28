module

public import TruthMines.Results.PowerMoment.SimplePrimes

/-! # Angular separation supplied by the discriminant -/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace PowerMoment

def rate (n : ℕ) := (√(n:ℝ) * good n)^(-(1/3:ℝ))

lemma rate_pos {n : ℕ} (h : 0 < n) : 0 < rate n := by
  have := good_pos n
  unfold rate
  positivity

lemma rate_cube {n : ℕ} (h : 0 < n) : (rate n)^3 * (√(n:ℝ) * good n) = 1 := by
  have := good_pos n
  unfold rate
  rw [← rpow_mul_natCast (by positivity)]
  rw [show -(1/3:ℝ) * ((3:ℕ):ℝ) = -1 by norm_num,rpow_neg_one,inv_mul_cancel₀ (by positivity)]

lemma close_arc {L u v : ℝ} (hl : 0 < L) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ⌊L*u⌋₊ = ⌊L*v⌋₊) : |u-v| * L ≤ 1 := by
  rw [← abs_of_pos hl,← abs_mul,abs_le]
  have h₁ := Nat.floor_le (mul_nonneg hl.le hu)
  have h₂ := Nat.floor_le (mul_nonneg hl.le hv)
  have h₃ := Nat.lt_floor_add_one (L*u)
  have h₄ := Nat.lt_floor_add_one (L*v)
  rw [h] at h₁ h₃
  constructor <;> linarith

lemma spacing {n : ℕ} (hn : 0 < n) {H d u v w i j k : ℝ}
    (hH : 0 < H) (hd : √(n:ℝ) * good n ≤ 4 * |u-v| * |v-w| * |u-w| * i * j * k)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (h₁ : i ≤ H) (h₂ : j ≤ H) (h₃ : k ≤ H)
    (h : d = 2 * H * rate n)
    (e : ⌊d*u⌋₊ = ⌊d*v⌋₊) (f : ⌊d*u⌋₊ = ⌊d*w⌋₊)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) : False := by
  have hr := rate_pos hn
  have hp : 0 < d := by rw [h]; positivity
  have he := close_arc hp hu hv e
  have hf := close_arc hp hu hw f
  have hg := close_arc hp hv hw (e.symm.trans f)
  have hh : 8*H^3 ≤ 4*H^3 := by
    calc
      _ = (√(n:ℝ)*good n) * d^3 := by
        rw [h]
        linear_combination -8 * H^3 * rate_cube hn
      _ ≤ 4 * |u-v| * |v-w| * |u-w| * i * j * k * d^3 :=
        mul_le_mul_of_nonneg_right hd (by positivity)
      _ = 4 * (|u-v| * d) * (|v-w| * d) * (|u-w| * d) * i * j * k := by ring
      _ ≤ 4 * 1 * 1 * 1 * H * H * H := by gcongr
      _ = _ := by ring
  linarith [show 0 < H^3 by positivity]

end PowerMoment
