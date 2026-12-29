module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Fixed-point integer affine arithmetic for certified 1D bounds

Provides a lightweight, kernel-checkable fixed-point affine arithmetic type
`IAff` scaled by `S = 10^9` on the normalized interval `t ∈ [0, 1]`.
An element `a : IAff` represents any real number `x` satisfying
`|x - (a.c0 + a.c1 * t) / S| ≤ a.e / S`.
-/

@[expose] public section

namespace TruthMines.Results.AdderFourth

open Real

/-- Fixed-point scale `S = 10^9`. -/
def iaffScale : ℤ := 1000000000

/-- Ceiling integer division for `d > 0`. -/
def cdiv (n d : ℤ) : ℤ := (n + d - 1) / d

/-- Fixed-point affine enclosure on `t ∈ [0, 1]`:
`x ≈ (c0 + c1 * t) / iaffScale` with error at most `e / iaffScale`. -/
structure IAff where
  c0 : ℤ
  c1 : ℤ
  e : ℤ
  deriving DecidableEq, Repr

namespace IAff

def lo (a : IAff) : ℤ := min a.c0 (a.c0 + a.c1) - a.e
def hi (a : IAff) : ℤ := max a.c0 (a.c0 + a.c1) + a.e
def m (a : IAff) : ℤ := max |a.c0| |a.c0 + a.c1|

def const (c : ℤ) : IAff := ⟨c * iaffScale, 0, 0⟩

def add (a b : IAff) : IAff := ⟨a.c0 + b.c0, a.c1 + b.c1, a.e + b.e⟩
def sub (a b : IAff) : IAff := ⟨a.c0 - b.c0, a.c1 - b.c1, a.e + b.e⟩
def neg (a : IAff) : IAff := ⟨-a.c0, -a.c1, a.e⟩

def scale (a : IAff) (num : ℤ) (den : ℤ := 1) : IAff :=
  ⟨(a.c0 * num) / den, (a.c1 * num) / den, cdiv (a.e * |num|) den + 2⟩

def mul (a b : IAff) : IAff :=
  let S := iaffScale
  let c0 := (8 * a.c0 * b.c0 - a.c1 * b.c1) / (8 * S)
  let c1 := (a.c0 * b.c1 + a.c1 * b.c0 + a.c1 * b.c1) / S
  let e := cdiv |a.c1 * b.c1| (8 * S) + cdiv (a.e * b.m + b.e * a.m + a.e * b.e) S + 2
  ⟨c0, c1, e⟩

def sq (a : IAff) : IAff := a.mul a

def inv (a : IAff) : IAff :=
  let S := iaffScale
  let L := a.lo
  if L ≤ 0 then ⟨0, 0, S * S⟩
  else
    let x0_2 := 2 * a.c0 + a.c1
    let x0_2_sq := x0_2 * x0_2
    let c0 := (2 * S * S * (x0_2 + a.c1)) / x0_2_sq
    let c1 := (-4 * S * S * a.c1) / x0_2_sq
    let R2 := |a.c1| + 2 * a.e
    let e := cdiv (4 * S * S * a.e) x0_2_sq + cdiv (S * S * R2 * R2) (x0_2_sq * L) + 2
    ⟨c0, c1, e⟩

def div (a b : IAff) : IAff := a.mul b.inv

/-- Iterative fixed-point enclosure `[vL, vR]` for `r^k` given `a_step / S ≤ r ≤ b_step / S`. -/
def powBounds (a_step b_step : ℤ) : ℕ → ℤ × ℤ
  | 0 => (iaffScale, iaffScale)
  | k + 1 =>
    let (vL, vR) := powBounds a_step b_step k
    ((vL * a_step) / iaffScale, cdiv (vR * b_step) iaffScale)

/-- Affine enclosure for `base^((k + t) / D)` on `t ∈ [0, 1]`. -/
def rpowStep (a_step b_step ln_lo D : ℤ) (k : ℕ) : IAff :=
  let S := iaffScale
  let (vL, vR) := powBounds a_step b_step k
  let s_lo := ln_lo / D
  let s_hi := b_step - S
  let c1 := (s_lo + s_hi) / 2
  let e_step := (s_hi - s_lo + 1) / 2 + 1
  let base_k : IAff := ⟨(vL + vR) / 2, 0, (vR - vL + 1) / 2⟩
  let base_u : IAff := ⟨S, c1, e_step⟩
  base_k.mul base_u

/-! ### Soundness semantics in `ℝ` -/

/-- `a.Mem t x` means `x` lies in the affine enclosure `a` at normalized coordinate `t`. -/
def Mem (a : IAff) (t x : ℝ) : Prop :=
  |x - ((a.c0 : ℝ) + (a.c1 : ℝ) * t) / (iaffScale : ℝ)| ≤ (a.e : ℝ) / (iaffScale : ℝ)

private theorem S_pos : (0 : ℝ) < (iaffScale : ℝ) := by
  unfold iaffScale; norm_num

private theorem ediv_real_bound (n d : ℤ) (hd : 0 < d) :
    ((n / d : ℤ) : ℝ) ≤ (n : ℝ) / (d : ℝ) ∧
    (n : ℝ) / (d : ℝ) - ((n / d : ℤ) : ℝ) ≤ 1 := by
  have hdR : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  have h1 : d * (n / d) ≤ n := by
    have := Int.emod_add_mul_ediv n d
    have hmod : 0 ≤ n % d := Int.emod_nonneg n hd.ne'
    omega
  have h2 : n ≤ d * (n / d) + d := by
    have := Int.emod_add_mul_ediv n d
    have hmod : n % d < d := Int.emod_lt_of_pos n hd
    omega
  have h1R : (d : ℝ) * ((n / d : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
  have h2R : (n : ℝ) ≤ (d : ℝ) * ((n / d : ℤ) : ℝ) + (d : ℝ) := by exact_mod_cast h2
  constructor
  · exact (le_div_iff₀ hdR).mpr (by linarith)
  · rw [sub_le_iff_le_add, div_le_iff₀ hdR]
    linarith

private theorem cdiv_real_ge (n d : ℤ) (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) ≤ ((cdiv n d : ℤ) : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  have h : n ≤ d * cdiv n d := by
    unfold cdiv
    have h1 := Int.emod_add_mul_ediv (n + d - 1) d
    have hmod : (n + d - 1) % d < d := Int.emod_lt_of_pos (n + d - 1) hd
    omega
  have hR : (n : ℝ) ≤ (d : ℝ) * ((cdiv n d : ℤ) : ℝ) := by exact_mod_cast h
  exact (div_le_iff₀ hdR).mpr (by linarith)

private theorem abs_ediv_sub (n d : ℤ) (hd : 0 < d) :
    |((n / d : ℤ) : ℝ) - (n : ℝ) / (d : ℝ)| ≤ 1 := by
  have ⟨h1, h2⟩ := ediv_real_bound n d hd
  rw [abs_le]
  constructor <;> linarith

private theorem linear_bounds {a : IAff} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((min a.c0 (a.c0 + a.c1) : ℤ) : ℝ) ≤ (a.c0 : ℝ) + (a.c1 : ℝ) * t ∧
    (a.c0 : ℝ) + (a.c1 : ℝ) * t ≤ ((max a.c0 (a.c0 + a.c1) : ℤ) : ℝ) := by
  have heq : (a.c0 : ℝ) + (a.c1 : ℝ) * t = (1 - t) * (a.c0 : ℝ) + t * ((a.c0 : ℝ) + (a.c1 : ℝ)) := by
    ring
  rw [heq, Int.cast_min, Int.cast_max, Int.cast_add]
  constructor
  · nlinarith [min_le_left (a.c0 : ℝ) ((a.c0 : ℝ) + (a.c1 : ℝ)),
      min_le_right (a.c0 : ℝ) ((a.c0 : ℝ) + (a.c1 : ℝ))]
  · nlinarith [le_max_left (a.c0 : ℝ) ((a.c0 : ℝ) + (a.c1 : ℝ)),
      le_max_right (a.c0 : ℝ) ((a.c0 : ℝ) + (a.c1 : ℝ))]

private theorem abs_linear_le_m {a : IAff} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |(a.c0 : ℝ) + (a.c1 : ℝ) * t| ≤ (a.m : ℝ) := by
  unfold m
  have heq : (a.c0 : ℝ) + (a.c1 : ℝ) * t = (1 - t) * (a.c0 : ℝ) + t * ((a.c0 : ℝ) + (a.c1 : ℝ)) := by
    ring
  rw [heq, Int.cast_max, Int.cast_abs, Int.cast_abs, Int.cast_add]
  have h1 := le_max_left |(a.c0 : ℝ)| |(a.c0 : ℝ) + (a.c1 : ℝ)|
  have h2 := le_max_right |(a.c0 : ℝ)| |(a.c0 : ℝ) + (a.c1 : ℝ)|
  have htri := abs_add_le ((1 - t) * (a.c0 : ℝ)) (t * ((a.c0 : ℝ) + (a.c1 : ℝ)))
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0] at htri
  nlinarith

theorem lo_le {a : IAff} {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : a.Mem t x) :
    (a.lo : ℝ) / (iaffScale : ℝ) ≤ x := by
  have hS := S_pos
  have h1 := (linear_bounds (a := a) ht0 ht1).1
  have h2 := (abs_le.mp ha).1
  unfold lo
  push_cast
  rw [sub_div]
  have h1' : ((min a.c0 (a.c0 + a.c1) : ℤ) : ℝ) / (iaffScale : ℝ) ≤
      ((a.c0 : ℝ) + (a.c1 : ℝ) * t) / (iaffScale : ℝ) :=
    div_le_div_of_nonneg_right h1 hS.le
  rw [Int.cast_min, Int.cast_add] at h1'
  linarith

theorem lo_pos {a : IAff} {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : a.Mem t x)
    (hlo : 0 < a.lo) : 0 < x := by
  have h1 := lo_le ht0 ht1 ha
  have h2 : (0 : ℝ) < (a.lo : ℝ) / (iaffScale : ℝ) := div_pos (Int.cast_pos.mpr hlo) S_pos
  linarith

theorem mem_const (c : ℤ) (t : ℝ) : (const c).Mem t (c : ℝ) := by
  unfold Mem const
  have hS := S_pos
  simp only [Int.cast_mul, Int.cast_zero, zero_mul, add_zero, zero_div]
  rw [mul_div_cancel_right₀ _ hS.ne', sub_self, abs_zero]

theorem mem_add {a b : IAff} {t x y : ℝ} (ha : a.Mem t x) (hb : b.Mem t y) :
    (a.add b).Mem t (x + y) := by
  unfold Mem add at *
  push_cast
  have h : x + y - ((a.c0 : ℝ) + (b.c0 : ℝ) + ((a.c1 : ℝ) + (b.c1 : ℝ)) * t) / (iaffScale : ℝ) =
      (x - ((a.c0 : ℝ) + (a.c1 : ℝ) * t) / (iaffScale : ℝ)) +
      (y - ((b.c0 : ℝ) + (b.c1 : ℝ) * t) / (iaffScale : ℝ)) := by ring
  rw [h]
  exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (add_div _ _ _).symm)

theorem mem_sub {a b : IAff} {t x y : ℝ} (ha : a.Mem t x) (hb : b.Mem t y) :
    (a.sub b).Mem t (x - y) := by
  unfold Mem sub at *
  push_cast
  have h : x - y - ((a.c0 : ℝ) - (b.c0 : ℝ) + ((a.c1 : ℝ) - (b.c1 : ℝ)) * t) / (iaffScale : ℝ) =
      (x - ((a.c0 : ℝ) + (a.c1 : ℝ) * t) / (iaffScale : ℝ)) -
      (y - ((b.c0 : ℝ) + (b.c1 : ℝ) * t) / (iaffScale : ℝ)) := by ring
  rw [h]
  exact (abs_sub _ _).trans ((add_le_add ha hb).trans_eq (add_div _ _ _).symm)

theorem mem_neg {a : IAff} {t x : ℝ} (ha : a.Mem t x) :
    a.neg.Mem t (-x) := by
  unfold Mem neg at *
  push_cast
  have h : -x - (-(a.c0 : ℝ) + -(a.c1 : ℝ) * t) / (iaffScale : ℝ) =
      -(x - ((a.c0 : ℝ) + (a.c1 : ℝ) * t) / (iaffScale : ℝ)) := by ring
  rw [h, abs_neg]
  exact ha

theorem mem_scale {a : IAff} {t x : ℝ} {num den : ℤ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hden : 0 < den) (ha : a.Mem t x) :
    (a.scale num den).Mem t (x * ((num : ℝ) / (den : ℝ))) := by
  unfold Mem scale at *
  have hS := S_pos
  have hdenR : (0 : ℝ) < (den : ℝ) := Int.cast_pos.mpr hden
  set S : ℝ := (iaffScale : ℝ)
  have h0 := abs_ediv_sub (a.c0 * num) den hden
  have h1 := abs_ediv_sub (a.c1 * num) den hden
  have h2 := cdiv_real_ge (a.e * |num|) den hden
  have hsplit :
      x * ((num : ℝ) / (den : ℝ)) -
        (((a.c0 * num / den : ℤ) : ℝ) + ((a.c1 * num / den : ℤ) : ℝ) * t) / S =
      (x - ((a.c0 : ℝ) + (a.c1 : ℝ) * t) / S) * ((num : ℝ) / (den : ℝ)) -
        (((a.c0 * num / den : ℤ) : ℝ) - ((a.c0 * num : ℤ) : ℝ) / (den : ℝ)) / S -
        (((a.c1 * num / den : ℤ) : ℝ) - ((a.c1 * num : ℤ) : ℝ) / (den : ℝ)) * t / S := by
    push_cast; field_simp [S_pos.ne', hdenR.ne']; ring
  rw [hsplit]
  have hA : |(x - ((a.c0 : ℝ) + (a.c1 : ℝ) * t) / S) * ((num : ℝ) / (den : ℝ))| ≤
      ((a.e * |num| : ℤ) : ℝ) / (den : ℝ) / S := by
    rw [abs_mul, abs_div, abs_of_pos hdenR]
    have hmul := mul_le_mul_of_nonneg_right ha (div_nonneg (abs_nonneg (num : ℝ)) hdenR.le)
    refine hmul.trans_eq ?_
    push_cast; ring
  have hB : |(((a.c0 * num / den : ℤ) : ℝ) - ((a.c0 * num : ℤ) : ℝ) / (den : ℝ)) / S| ≤ 1 / S := by
    rw [abs_div, abs_of_pos hS]
    exact div_le_div_of_nonneg_right h0 hS.le
  have hC : |(((a.c1 * num / den : ℤ) : ℝ) - ((a.c1 * num : ℤ) : ℝ) / (den : ℝ)) * t / S| ≤ 1 / S := by
    rw [abs_div, abs_mul, abs_of_pos hS, abs_of_nonneg ht0]
    refine div_le_div_of_nonneg_right ?_ hS.le
    nlinarith [abs_nonneg (((a.c1 * num / den : ℤ) : ℝ) - ((a.c1 * num : ℤ) : ℝ) / (den : ℝ))]
  have htri : ∀ p q r : ℝ, |p - q - r| ≤ |p| + |q| + |r| := fun p q r ↦ by
    linarith [abs_sub (p - q) r, abs_sub p q]
  have hle := (htri _ _ _).trans (add_le_add (add_le_add hA hB) hC)
  refine hle.trans ?_
  push_cast
  rw [add_div]
  have h2' : ((a.e * |num| : ℤ) : ℝ) / (den : ℝ) / S ≤ ((cdiv (a.e * |num|) den : ℤ) : ℝ) / S :=
    div_le_div_of_nonneg_right h2 hS.le
  have h11 : 1 / S + 1 / S = 2 / S := by ring
  push_cast at h2' ⊢
  linarith

theorem mem_mul {a b : IAff} {t x y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : a.Mem t x) (hb : b.Mem t y) :
    (a.mul b).Mem t (x * y) := by
  unfold Mem mul at *
  set S : ℝ := (iaffScale : ℝ)
  have hS : 0 < S := S_pos
  have hS_int : (0 : ℤ) < iaffScale := by unfold iaffScale; norm_num
  have h8S_int : (0 : ℤ) < 8 * iaffScale := by unfold iaffScale; norm_num
  set Ax : ℝ := ((a.c0 : ℝ) + (a.c1 : ℝ) * t) / S
  set By : ℝ := ((b.c0 : ℝ) + (b.c1 : ℝ) * t) / S
  set dx : ℝ := x - Ax
  set dy : ℝ := y - By
  have hdx : |dx| ≤ (a.e : ℝ) / S := ha
  have hdy : |dy| ≤ (b.e : ℝ) / S := hb
  have he1 : 0 ≤ (a.e : ℝ) := by
    have h0 : 0 ≤ (a.e : ℝ) / S := (abs_nonneg dx).trans hdx
    exact (div_nonneg_iff.mp h0).elim (fun h ↦ h.1) (fun h ↦ by linarith)
  have he2 : 0 ≤ (b.e : ℝ) := by
    have h0 : 0 ≤ (b.e : ℝ) / S := (abs_nonneg dy).trans hdy
    exact (div_nonneg_iff.mp h0).elim (fun h ↦ h.1) (fun h ↦ by linarith)
  have hAx : |Ax| ≤ (a.m : ℝ) / S := by
    rw [abs_div, abs_of_pos hS]
    exact div_le_div_of_nonneg_right (abs_linear_le_m ht0 ht1) hS.le
  have hBy : |By| ≤ (b.m : ℝ) / S := by
    rw [abs_div, abs_of_pos hS]
    exact div_le_div_of_nonneg_right (abs_linear_le_m ht0 ht1) hS.le
  set n0 : ℤ := 8 * a.c0 * b.c0 - a.c1 * b.c1
  set n1 : ℤ := a.c0 * b.c1 + a.c1 * b.c0 + a.c1 * b.c1
  have h0 := abs_ediv_sub n0 (8 * iaffScale) h8S_int
  have h1 := abs_ediv_sub n1 iaffScale hS_int
  have hquad : |t ^ 2 - t + 1 / 8| ≤ 1 / 8 := by
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (t - 1 / 2)]
    · nlinarith
  have hsplit :
      x * y - (((n0 / (8 * iaffScale) : ℤ) : ℝ) + ((n1 / iaffScale : ℤ) : ℝ) * t) / S =
      (dx * By + dy * Ax + dx * dy) +
      ((a.c1 : ℝ) * (b.c1 : ℝ) / S ^ 2) * (t ^ 2 - t + 1 / 8) -
      (((n0 / (8 * iaffScale) : ℤ) : ℝ) - (n0 : ℝ) / ((8 * iaffScale : ℤ) : ℝ)) / S -
      (((n1 / iaffScale : ℤ) : ℝ) - (n1 : ℝ) / (iaffScale : ℝ)) * t / S := by
    have hx : x = Ax + dx := by simp only [dx]; ring
    have hy : y = By + dy := by simp only [dy]; ring
    rw [hx, hy]
    simp only [Ax, By, n0, n1]
    push_cast
    field_simp [hS.ne']
    ring
  rw [hsplit]
  have hD : |dx * By + dy * Ax + dx * dy| ≤
      ((a.e : ℝ) * (b.m : ℝ) + (b.e : ℝ) * (a.m : ℝ) + (a.e : ℝ) * (b.e : ℝ)) / S ^ 2 := by
    have htri : |dx * By + dy * Ax + dx * dy| ≤ |dx| * |By| + |dy| * |Ax| + |dx| * |dy| := by
      have h1 := abs_add_le (dx * By + dy * Ax) (dx * dy)
      have h2 := abs_add_le (dx * By) (dy * Ax)
      simp only [abs_mul] at h1 h2
      linarith
    have hm1 : |dx| * |By| ≤ ((a.e : ℝ) / S) * ((b.m : ℝ) / S) :=
      mul_le_mul hdx hBy (abs_nonneg _) (div_nonneg he1 hS.le)
    have hm2 : |dy| * |Ax| ≤ ((b.e : ℝ) / S) * ((a.m : ℝ) / S) :=
      mul_le_mul hdy hAx (abs_nonneg _) (div_nonneg he2 hS.le)
    have hm3 : |dx| * |dy| ≤ ((a.e : ℝ) / S) * ((b.e : ℝ) / S) :=
      mul_le_mul hdx hdy (abs_nonneg _) (div_nonneg he1 hS.le)
    linarith [show ((a.e : ℝ) / S) * ((b.m : ℝ) / S) + ((b.e : ℝ) / S) * ((a.m : ℝ) / S) +
        ((a.e : ℝ) / S) * ((b.e : ℝ) / S) =
        ((a.e : ℝ) * (b.m : ℝ) + (b.e : ℝ) * (a.m : ℝ) + (a.e : ℝ) * (b.e : ℝ)) / S ^ 2 by ring]
  have hQ : |((a.c1 : ℝ) * (b.c1 : ℝ) / S ^ 2) * (t ^ 2 - t + 1 / 8)| ≤
      |(a.c1 : ℝ) * (b.c1 : ℝ)| / (8 * S ^ 2) := by
    rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hS)]
    have := mul_le_mul_of_nonneg_left hquad
      (div_nonneg (abs_nonneg ((a.c1 : ℝ) * (b.c1 : ℝ))) (sq_nonneg S))
    refine this.trans_eq ?_; ring
  have hB : |(((n0 / (8 * iaffScale) : ℤ) : ℝ) - (n0 : ℝ) / ((8 * iaffScale : ℤ) : ℝ)) / S| ≤ 1 / S := by
    rw [abs_div, abs_of_pos hS]
    exact div_le_div_of_nonneg_right h0 hS.le
  have hC : |(((n1 / iaffScale : ℤ) : ℝ) - (n1 : ℝ) / (iaffScale : ℝ)) * t / S| ≤ 1 / S := by
    rw [abs_div, abs_mul, abs_of_pos hS, abs_of_nonneg ht0]
    refine div_le_div_of_nonneg_right ?_ hS.le
    nlinarith [abs_nonneg (((n1 / iaffScale : ℤ) : ℝ) - (n1 : ℝ) / (iaffScale : ℝ))]
  have htri4 : ∀ p q r s : ℝ, |p + q - r - s| ≤ |p| + |q| + |r| + |s| := fun p q r s ↦ by
    linarith [abs_sub (p + q - r) s, abs_sub (p + q) r, abs_add_le p q]
  have hle := (htri4 _ _ _ _).trans (add_le_add (add_le_add (add_le_add hD hQ) hB) hC)
  have hcQ := cdiv_real_ge |a.c1 * b.c1| (8 * iaffScale) h8S_int
  have hcD := cdiv_real_ge (a.e * b.m + b.e * a.m + a.e * b.e) iaffScale hS_int
  have hcQ' : |(a.c1 : ℝ) * (b.c1 : ℝ)| / (8 * S ^ 2) ≤ ((cdiv |a.c1 * b.c1| (8 * iaffScale) : ℤ) : ℝ) / S := by
    have := div_le_div_of_nonneg_right hcQ hS.le
    refine le_trans ?_ this
    push_cast; field_simp [hS.ne']; rfl
  have hcD' : ((a.e : ℝ) * (b.m : ℝ) + (b.e : ℝ) * (a.m : ℝ) + (a.e : ℝ) * (b.e : ℝ)) / S ^ 2 ≤
      ((cdiv (a.e * b.m + b.e * a.m + a.e * b.e) iaffScale : ℤ) : ℝ) / S := by
    have := div_le_div_of_nonneg_right hcD hS.le
    refine le_trans ?_ this
    push_cast; field_simp [hS.ne']; rfl
  refine hle.trans ?_
  have h11 : 1 / S + 1 / S = 2 / S := by ring
  have hdiv3 : (((cdiv |a.c1 * b.c1| (8 * iaffScale) +
      cdiv (a.e * b.m + b.e * a.m + a.e * b.e) iaffScale + 2 : ℤ) : ℝ)) / S =
      ((cdiv |a.c1 * b.c1| (8 * iaffScale) : ℤ) : ℝ) / S +
      ((cdiv (a.e * b.m + b.e * a.m + a.e * b.e) iaffScale : ℤ) : ℝ) / S + 2 / S := by
    push_cast; ring
  rw [hdiv3]
  linarith [hcQ', hcD', h11]

theorem mem_sq {a : IAff} {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : a.Mem t x) :
    a.sq.Mem t (x ^ 2) := by
  rw [_root_.sq]
  exact mem_mul ht0 ht1 ha ha

theorem mem_inv {a : IAff} {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : a.Mem t x)
    (hlo : 0 < a.lo) : a.inv.Mem t x⁻¹ := by
  unfold inv
  simp only [show ¬ a.lo ≤ 0 by omega, ↓reduceIte]
  unfold Mem at *
  set S : ℝ := (iaffScale : ℝ)
  have hS : 0 < S := S_pos
  have hx_ge : (a.lo : ℝ) / S ≤ x := lo_le ht0 ht1 ha
  have hloR : (0 : ℝ) < (a.lo : ℝ) := Int.cast_pos.mpr hlo
  have hx_pos : 0 < x := lt_of_lt_of_le (div_pos hloR hS) hx_ge
  have he : 0 ≤ (a.e : ℝ) := by
    have h0 : 0 ≤ (a.e : ℝ) / S := (abs_nonneg _).trans ha
    exact (div_nonneg_iff.mp h0).elim (fun h ↦ h.1) (fun h ↦ by linarith)
  have hx0_2_int : 0 < 2 * a.c0 + a.c1 := by
    have he_int : 0 ≤ a.e := by exact_mod_cast he
    unfold lo at hlo
    omega
  set x0_2 : ℤ := 2 * a.c0 + a.c1
  set x0_2_sq : ℤ := x0_2 * x0_2
  have hx0_2_sq_pos : 0 < x0_2_sq := mul_pos hx0_2_int hx0_2_int
  have hx0_2_sq_L_pos : 0 < x0_2_sq * a.lo := mul_pos hx0_2_sq_pos hlo
  set x0 : ℝ := (x0_2 : ℝ) / (2 * S)
  have hx0_pos : 0 < x0 := div_pos (Int.cast_pos.mpr hx0_2_int) (by positivity)
  set dx : ℝ := x - ((a.c0 : ℝ) + (a.c1 : ℝ) * t) / S
  have hdx : |dx| ≤ (a.e : ℝ) / S := ha
  have hxx0 : x - x0 = ((a.c1 : ℝ) / S) * (t - 1 / 2) + dx := by
    simp only [x0, dx, x0_2]; push_cast; field_simp [hS.ne']; ring
  set R2 : ℤ := |a.c1| + 2 * a.e
  have hxx0_abs : |x - x0| ≤ (R2 : ℝ) / (2 * S) := by
    rw [hxx0]
    have ht_half : |t - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    have h1 : |((a.c1 : ℝ) / S) * (t - 1 / 2)| ≤ |(a.c1 : ℝ)| / (2 * S) := by
      rw [abs_mul, abs_div, abs_of_pos hS]
      have := mul_le_mul_of_nonneg_left ht_half (div_nonneg (abs_nonneg (a.c1 : ℝ)) hS.le)
      refine this.trans_eq ?_; ring
    refine (abs_add_le _ _).trans ?_
    simp only [R2]; push_cast
    linarith [show (|(a.c1 : ℝ)| + 2 * (a.e : ℝ)) / (2 * S) = |(a.c1 : ℝ)| / (2 * S) + (a.e : ℝ) / S by ring]
  set n0 : ℤ := 2 * iaffScale * iaffScale * (x0_2 + a.c1)
  set n1 : ℤ := -4 * iaffScale * iaffScale * a.c1
  have h0 := abs_ediv_sub n0 x0_2_sq hx0_2_sq_pos
  have h1 := abs_ediv_sub n1 x0_2_sq hx0_2_sq_pos
  have hsplit :
      x⁻¹ - (((n0 / x0_2_sq : ℤ) : ℝ) + ((n1 / x0_2_sq : ℤ) : ℝ) * t) / S =
      (x - x0) ^ 2 / (x0 ^ 2 * x) - dx / x0 ^ 2 -
      (((n0 / x0_2_sq : ℤ) : ℝ) - (n0 : ℝ) / (x0_2_sq : ℝ)) / S -
      (((n1 / x0_2_sq : ℤ) : ℝ) - (n1 : ℝ) / (x0_2_sq : ℝ)) * t / S := by
    have hmain : x⁻¹ - (x0⁻¹ - (x - x0) / x0 ^ 2) = (x - x0) ^ 2 / (x0 ^ 2 * x) := by
      field_simp [hx_pos.ne', hx0_pos.ne']; ring
    have hlin : x0⁻¹ - (x - x0) / x0 ^ 2 =
        ((n0 : ℝ) / (x0_2_sq : ℝ) + ((n1 : ℝ) / (x0_2_sq : ℝ)) * t) / S - dx / x0 ^ 2 := by
      rw [hxx0]
      simp only [x0, n0, n1, x0_2_sq]
      push_cast
      have hx0_2R : (x0_2 : ℝ) ≠ 0 := (Int.cast_pos.mpr hx0_2_int).ne'
      field_simp [hS.ne', hx0_2R]
      ring
    have hsub_lin :
        ((n0 : ℝ) / (x0_2_sq : ℝ) + ((n1 : ℝ) / (x0_2_sq : ℝ)) * t) / S -
        (((n0 / x0_2_sq : ℤ) : ℝ) + ((n1 / x0_2_sq : ℤ) : ℝ) * t) / S =
        -(((n0 / x0_2_sq : ℤ) : ℝ) - (n0 : ℝ) / (x0_2_sq : ℝ)) / S -
        (((n1 / x0_2_sq : ℤ) : ℝ) - (n1 : ℝ) / (x0_2_sq : ℝ)) * t / S := by ring
    linear_combination hmain + hlin + hsub_lin
  rw [hsplit]
  have hR_bound : |(x - x0) ^ 2 / (x0 ^ 2 * x)| ≤
      S * (R2 : ℝ) ^ 2 / ((x0_2_sq : ℝ) * (a.lo : ℝ)) := by
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hx_pos.le))]
    have hnum : (x - x0) ^ 2 ≤ ((R2 : ℝ) / (2 * S)) ^ 2 := by
      rw [← sq_abs (x - x0)]
      exact pow_le_pow_left₀ (abs_nonneg _) hxx0_abs 2
    have hden : x0 ^ 2 * ((a.lo : ℝ) / S) ≤ x0 ^ 2 * x :=
      mul_le_mul_of_nonneg_left hx_ge (sq_nonneg _)
    have hden_pos : 0 < x0 ^ 2 * ((a.lo : ℝ) / S) := mul_pos (sq_pos_of_pos hx0_pos) (div_pos hloR hS)
    refine (div_le_div₀ (sq_nonneg _) hnum hden_pos hden).trans_eq ?_
    simp only [x0, x0_2_sq]; push_cast
    have hx0_2R : (x0_2 : ℝ) ≠ 0 := (Int.cast_pos.mpr hx0_2_int).ne'
    field_simp [hS.ne', hx0_2R, hloR.ne']
  have hdx_bound : |dx / x0 ^ 2| ≤ 4 * S * (a.e : ℝ) / (x0_2_sq : ℝ) := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hx0_pos)]
    refine (div_le_div_of_nonneg_right hdx (sq_nonneg _)).trans_eq ?_
    simp only [x0, x0_2_sq]; push_cast
    have hx0_2R : (x0_2 : ℝ) ≠ 0 := (Int.cast_pos.mpr hx0_2_int).ne'
    field_simp [hS.ne', hx0_2R]
    ring
  have hB : |(((n0 / x0_2_sq : ℤ) : ℝ) - (n0 : ℝ) / (x0_2_sq : ℝ)) / S| ≤ 1 / S := by
    rw [abs_div, abs_of_pos hS]
    exact div_le_div_of_nonneg_right h0 hS.le
  have hC : |(((n1 / x0_2_sq : ℤ) : ℝ) - (n1 : ℝ) / (x0_2_sq : ℝ)) * t / S| ≤ 1 / S := by
    rw [abs_div, abs_mul, abs_of_pos hS, abs_of_nonneg ht0]
    refine div_le_div_of_nonneg_right ?_ hS.le
    nlinarith [abs_nonneg (((n1 / x0_2_sq : ℤ) : ℝ) - (n1 : ℝ) / (x0_2_sq : ℝ))]
  have htri4 : ∀ p q r s : ℝ, |p - q - r - s| ≤ |p| + |q| + |r| + |s| := fun p q r s ↦ by
    linarith [abs_sub (p - q - r) s, abs_sub (p - q) r, abs_sub p q]
  have hle := (htri4 _ _ _ _).trans (add_le_add (add_le_add (add_le_add hR_bound hdx_bound) hB) hC)
  have hc1 := cdiv_real_ge (4 * iaffScale * iaffScale * a.e) x0_2_sq hx0_2_sq_pos
  have hc2 := cdiv_real_ge (iaffScale * iaffScale * R2 * R2) (x0_2_sq * a.lo) hx0_2_sq_L_pos
  have hc1' : 4 * S * (a.e : ℝ) / (x0_2_sq : ℝ) ≤
      ((cdiv (4 * iaffScale * iaffScale * a.e) x0_2_sq : ℤ) : ℝ) / S := by
    have := div_le_div_of_nonneg_right hc1 hS.le
    refine le_trans ?_ this
    push_cast; field_simp [hS.ne']; exact le_of_eq (by ring)
  have hc2' : S * (R2 : ℝ) ^ 2 / ((x0_2_sq : ℝ) * (a.lo : ℝ)) ≤
      ((cdiv (iaffScale * iaffScale * R2 * R2) (x0_2_sq * a.lo) : ℤ) : ℝ) / S := by
    have := div_le_div_of_nonneg_right hc2 hS.le
    refine le_trans ?_ this
    push_cast; field_simp [hS.ne']; exact le_of_eq (by ring)
  refine hle.trans ?_
  have h11 : 1 / S + 1 / S = 2 / S := by ring
  push_cast
  rw [add_div, add_div]
  linarith

theorem mem_div {a b : IAff} {t x y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : a.Mem t x) (hb : b.Mem t y) (hlo : 0 < b.lo) :
    (a.div b).Mem t (x / y) := by
  rw [div_eq_mul_inv]
  exact mem_mul ht0 ht1 ha (mem_inv ht0 ht1 hb hlo)

/-! ### Exponential step enclosures -/

theorem powBounds_sound {r : ℝ} {a_step b_step : ℤ}
    (ha0 : 0 ≤ a_step) (hrL : (a_step : ℝ) / (iaffScale : ℝ) ≤ r)
    (hrR : r ≤ (b_step : ℝ) / (iaffScale : ℝ)) (k : ℕ) :
    ((powBounds a_step b_step k).1 : ℝ) / (iaffScale : ℝ) ≤ r ^ k ∧
    r ^ k ≤ ((powBounds a_step b_step k).2 : ℝ) / (iaffScale : ℝ) ∧
    0 ≤ (powBounds a_step b_step k).1 := by
  have hS : (0 : ℝ) < (iaffScale : ℝ) := S_pos
  have hS_int : (0 : ℤ) < iaffScale := by unfold iaffScale; norm_num
  have ha0R : (0 : ℝ) ≤ (a_step : ℝ) := by exact_mod_cast ha0
  have hr0 : 0 ≤ r := le_trans (div_nonneg ha0R hS.le) hrL
  induction k with
  | zero =>
    simp only [powBounds, pow_zero, div_self hS.ne']
    exact ⟨le_rfl, le_rfl, hS_int.le⟩
  | succ k ih =>
    rcases ih with ⟨hL, hR, hvL0⟩
    simp only [powBounds]
    have hvR0 : 0 ≤ ((powBounds a_step b_step k).2 : ℝ) / (iaffScale : ℝ) :=
      le_trans (pow_nonneg hr0 k) hR
    have hb0 : 0 ≤ (b_step : ℝ) / (iaffScale : ℝ) := le_trans hr0 hrR
    refine ⟨?_, ?_, Int.ediv_nonneg (mul_nonneg hvL0 ha0) hS_int.le⟩
    · have h1 := (ediv_real_bound ((powBounds a_step b_step k).1 * a_step) iaffScale hS_int).1
      have h2 := mul_le_mul hL hrL (div_nonneg ha0R hS.le) (pow_nonneg hr0 k)
      rw [pow_succ]
      have h1' : (((powBounds a_step b_step k).1 * a_step / iaffScale : ℤ) : ℝ) / (iaffScale : ℝ) ≤
          (((powBounds a_step b_step k).1 : ℝ) / (iaffScale : ℝ)) * ((a_step : ℝ) / (iaffScale : ℝ)) := by
        have := div_le_div_of_nonneg_right h1 hS.le
        refine this.trans_eq ?_; push_cast; ring
      exact h1'.trans h2
    · have h1 := cdiv_real_ge ((powBounds a_step b_step k).2 * b_step) iaffScale hS_int
      have h2 := mul_le_mul hR hrR hr0 hvR0
      rw [pow_succ]
      have h1' : (((powBounds a_step b_step k).2 : ℝ) / (iaffScale : ℝ)) * ((b_step : ℝ) / (iaffScale : ℝ)) ≤
          ((cdiv ((powBounds a_step b_step k).2 * b_step) iaffScale : ℤ) : ℝ) / (iaffScale : ℝ) := by
        have := div_le_div_of_nonneg_right h1 hS.le
        refine le_trans ?_ this; push_cast; ring_nf; rfl
      exact h2.trans h1'

theorem mem_rpowStep {base t : ℝ} {a_step b_step ln_lo D : ℤ} {k : ℕ}
    (hbase : 1 ≤ base) (hD : 0 < D) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha0 : 0 ≤ a_step)
    (hrL : (a_step : ℝ) / (iaffScale : ℝ) ≤ base ^ (1 / (D : ℝ)))
    (hrR : base ^ (1 / (D : ℝ)) ≤ (b_step : ℝ) / (iaffScale : ℝ))
    (hln : (ln_lo : ℝ) / (iaffScale : ℝ) ≤ Real.log base) :
    (rpowStep a_step b_step ln_lo D k).Mem t (base ^ (((k : ℝ) + t) / (D : ℝ))) := by
  have hS : (0 : ℝ) < (iaffScale : ℝ) := S_pos
  have hbase_pos : 0 < base := by linarith
  have hDR : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD
  have hsplit : base ^ (((k : ℝ) + t) / (D : ℝ)) =
      (base ^ (1 / (D : ℝ))) ^ k * base ^ (t / (D : ℝ)) := by
    rw [← rpow_natCast, ← rpow_mul hbase_pos.le, ← rpow_add hbase_pos]
    congr 1; ring
  rw [hsplit]
  unfold rpowStep
  refine mem_mul ht0 ht1 ?_ ?_
  · -- Enclosure for (base^(1/D))^k
    have ⟨hL, hR, _⟩ := powBounds_sound ha0 hrL hrR k
    set vL := (powBounds a_step b_step k).1
    set vR := (powBounds a_step b_step k).2
    unfold Mem
    simp only [Int.cast_zero, zero_mul, add_zero]
    rw [abs_le]
    have hmid1 : (vL + vR) / 2 - (vR - vL + 1) / 2 ≤ vL := by omega
    have hmid2 : vR ≤ (vL + vR) / 2 + (vR - vL + 1) / 2 := by omega
    have hmid1R : (((vL + vR) / 2 : ℤ) : ℝ) - (((vR - vL + 1) / 2 : ℤ) : ℝ) ≤ (vL : ℝ) := by
      exact_mod_cast hmid1
    have hmid2R : (vR : ℝ) ≤ (((vL + vR) / 2 : ℤ) : ℝ) + (((vR - vL + 1) / 2 : ℤ) : ℝ) := by
      exact_mod_cast hmid2
    constructor
    · have : ((((vL + vR) / 2 : ℤ) : ℝ) - (((vR - vL + 1) / 2 : ℤ) : ℝ)) / (iaffScale : ℝ) ≤
          (vL : ℝ) / (iaffScale : ℝ) := div_le_div_of_nonneg_right hmid1R hS.le
      rw [sub_div] at this; linarith
    · have : (vR : ℝ) / (iaffScale : ℝ) ≤
          ((((vL + vR) / 2 : ℤ) : ℝ) + (((vR - vL + 1) / 2 : ℤ) : ℝ)) / (iaffScale : ℝ) :=
        div_le_div_of_nonneg_right hmid2R hS.le
      rw [add_div] at this; linarith
  · -- Enclosure for base^(t/D) on t ∈ [0, 1]
    have hlo_t : 1 + ((ln_lo / D : ℤ) : ℝ) / (iaffScale : ℝ) * t ≤ base ^ (t / (D : ℝ)) := by
      have hexp : 1 + Real.log base * (t / (D : ℝ)) ≤ base ^ (t / (D : ℝ)) := by
        rw [rpow_def_of_pos hbase_pos]
        linarith [Real.add_one_le_exp (Real.log base * (t / (D : ℝ)))]
      have hdiv := (ediv_real_bound ln_lo D hD).1
      have h1 : ((ln_lo / D : ℤ) : ℝ) / (iaffScale : ℝ) ≤ Real.log base / (D : ℝ) := by
        have := div_le_div_of_nonneg_right hdiv hS.le
        have hln' : (ln_lo : ℝ) / (iaffScale : ℝ) / (D : ℝ) ≤ Real.log base / (D : ℝ) :=
          div_le_div_of_nonneg_right hln hDR.le
        linarith [show (ln_lo : ℝ) / (D : ℝ) / (iaffScale : ℝ) = (ln_lo : ℝ) / (iaffScale : ℝ) / (D : ℝ) by ring]
      have hmul : ((ln_lo / D : ℤ) : ℝ) / (iaffScale : ℝ) * t ≤ Real.log base * (t / (D : ℝ)) := by
        calc ((ln_lo / D : ℤ) : ℝ) / (iaffScale : ℝ) * t
            ≤ (Real.log base / (D : ℝ)) * t := mul_le_mul_of_nonneg_right h1 ht0
        _ = Real.log base * (t / (D : ℝ)) := by ring
      linarith
    have hhi_t : base ^ (t / (D : ℝ)) ≤ 1 + ((b_step - iaffScale : ℤ) : ℝ) / (iaffScale : ℝ) * t := by
      have hconv : ConvexOn ℝ Set.univ (fun z : ℝ ↦ base ^ z) := by
        have h1 : (fun z : ℝ ↦ base ^ z) = (fun z : ℝ ↦ Real.exp (Real.log base * z)) := by
          ext z; rw [rpow_def_of_pos hbase_pos]
        rw [h1]
        have h2 : ConvexOn ℝ Set.univ Real.exp := convexOn_exp
        exact h2.comp_linearMap (LinearMap.mulLeft ℝ (Real.log base))
      have hsec := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 / (D : ℝ)))
        (sub_nonneg.mpr ht1) ht0 (by ring : (1 - t) + t = 1)
      simp only [smul_eq_mul, mul_zero, zero_add, rpow_zero, mul_one] at hsec
      have htd : t * (1 / (D : ℝ)) = t / (D : ℝ) := by ring
      rw [htd] at hsec
      have hstep : 1 - t + t * base ^ (1 / (D : ℝ)) ≤
          1 - t + t * ((b_step : ℝ) / (iaffScale : ℝ)) := by
        nlinarith
      refine (hsec.trans hstep).trans_eq ?_
      push_cast; field_simp [hS.ne']; ring
    set s_lo : ℤ := ln_lo / D
    set s_hi : ℤ := b_step - iaffScale
    have he_nn : (0 : ℝ) ≤ ((((s_hi - s_lo + 1) / 2 + 1 : ℤ) : ℝ)) := by
      have hlo1 : 1 + (s_lo : ℝ) / (iaffScale : ℝ) ≤ base ^ (1 / (D : ℝ)) := by
        have hexp : 1 + Real.log base * (1 / (D : ℝ)) ≤ base ^ (1 / (D : ℝ)) := by
          rw [rpow_def_of_pos hbase_pos]
          linarith [Real.add_one_le_exp (Real.log base * (1 / (D : ℝ)))]
        have hdiv := (ediv_real_bound ln_lo D hD).1
        have h1'' : (s_lo : ℝ) / (iaffScale : ℝ) ≤ Real.log base / (D : ℝ) := by
          have := div_le_div_of_nonneg_right hdiv hS.le
          have hln' : (ln_lo : ℝ) / (iaffScale : ℝ) / (D : ℝ) ≤ Real.log base / (D : ℝ) :=
            div_le_div_of_nonneg_right hln hDR.le
          linarith [show (ln_lo : ℝ) / (D : ℝ) / (iaffScale : ℝ) = (ln_lo : ℝ) / (iaffScale : ℝ) / (D : ℝ) by ring]
        linarith [show Real.log base * (1 / (D : ℝ)) = Real.log base / (D : ℝ) by ring]
      have hhi1 : base ^ (1 / (D : ℝ)) ≤ 1 + (s_hi : ℝ) / (iaffScale : ℝ) := by
        have : 1 + (s_hi : ℝ) / (iaffScale : ℝ) = (b_step : ℝ) / (iaffScale : ℝ) := by
          simp only [s_hi]; push_cast; field_simp [hS.ne']; ring
        linarith
      have hlo_le_hi : s_lo ≤ s_hi := by
        have : (s_lo : ℝ) ≤ (s_hi : ℝ) := (div_le_div_iff_of_pos_right hS).mp (by linarith)
        exact_mod_cast this
      exact_mod_cast (show (0 : ℤ) ≤ (s_hi - s_lo + 1) / 2 + 1 by omega)
    unfold Mem
    rw [abs_le]
    have h1 : (s_lo + s_hi) / 2 - ((s_hi - s_lo + 1) / 2 + 1) ≤ s_lo := by omega
    have h2 : s_hi ≤ (s_lo + s_hi) / 2 + ((s_hi - s_lo + 1) / 2 + 1) := by omega
    have h1R : (((s_lo + s_hi) / 2 : ℤ) : ℝ) - ((((s_hi - s_lo + 1) / 2 + 1 : ℤ) : ℝ)) ≤ (s_lo : ℝ) := by
      exact_mod_cast h1
    have h2R : (s_hi : ℝ) ≤ (((s_lo + s_hi) / 2 : ℤ) : ℝ) + ((((s_hi - s_lo + 1) / 2 + 1 : ℤ) : ℝ)) := by
      exact_mod_cast h2
    have hle_lo : (((s_lo + s_hi) / 2 : ℤ) : ℝ) * t - ((((s_hi - s_lo + 1) / 2 + 1 : ℤ) : ℝ)) ≤
        (s_lo : ℝ) * t := by nlinarith
    have hle_hi : (s_hi : ℝ) * t ≤
        (((s_lo + s_hi) / 2 : ℤ) : ℝ) * t + ((((s_hi - s_lo + 1) / 2 + 1 : ℤ) : ℝ)) := by nlinarith
    constructor
    · have := div_le_div_of_nonneg_right hle_lo hS.le
      rw [sub_div] at this
      have h1' : 1 + (s_lo : ℝ) / (iaffScale : ℝ) * t =
          ((iaffScale : ℝ) + (s_lo : ℝ) * t) / (iaffScale : ℝ) := by
        field_simp [hS.ne']
      rw [h1'] at hlo_t
      have h2' : ((iaffScale : ℝ) + (((s_lo + s_hi) / 2 : ℤ) : ℝ) * t) / (iaffScale : ℝ) -
          ((((s_hi - s_lo + 1) / 2 + 1 : ℤ) : ℝ)) / (iaffScale : ℝ) ≤
          ((iaffScale : ℝ) + (s_lo : ℝ) * t) / (iaffScale : ℝ) := by
        rw [add_div, add_div]; linarith
      linarith
    · have := div_le_div_of_nonneg_right hle_hi hS.le
      rw [add_div] at this
      have h1' : 1 + (s_hi : ℝ) / (iaffScale : ℝ) * t =
          ((iaffScale : ℝ) + (s_hi : ℝ) * t) / (iaffScale : ℝ) := by
        field_simp [hS.ne']
      rw [h1'] at hhi_t
      have h2' : ((iaffScale : ℝ) + (s_hi : ℝ) * t) / (iaffScale : ℝ) ≤
          ((iaffScale : ℝ) + (((s_lo + s_hi) / 2 : ℤ) : ℝ) * t) / (iaffScale : ℝ) +
          ((((s_hi - s_lo + 1) / 2 + 1 : ℤ) : ℝ)) / (iaffScale : ℝ) := by
        rw [add_div, add_div]; linarith
      linarith

end IAff

end TruthMines.Results.AdderFourth
