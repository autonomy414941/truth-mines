module

public import TruthMines.Results.AdderFourth.Regime1Compact
public import TruthMines.Results.AdderFourth.Regime3Base

/-!
# Certified 4D-Affine & Rational-Stereographic Checker for Regime 3 (`a ∈ [17/10, 2]`)

Implements strict WHNF fixed-point 1D (`IAff`) and 4D (`IAff4`) affine evaluators (`S = 10^9`)
together with single-chart rational stereographic Taylor enclosures (`stereoF`, `stereoG`) and
proves `checkRegime3Step_sound`, certifying `(κ6 v).Bounded v.a v.C ∧ (κ6 v).Attains v.a v.C`
on each parameter interval `b ∈ [kb / Db, (kb + 1) / Db] ∩ [7/10, 1)`.
-/

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime3

open Finset Function Real
open Core.InformationTheory Core.InformationTheory.BinaryAdder Core.Analysis.ReverseMinkowski ManyAdder
open TruthMines.Results.AdderFourth.Regime1

/-! ### 1. 1D `IAff` enclosure `expm1DivNonnegA` for `(exp z - 1) / z` on `(0, 1]` -/

def expm1DivNonnegA (u : IAff) : Option IAff :=
  bindA u fun u =>
  if u.hi > S then none
  else
    bindZ (max 0 u.hi) fun u_hi =>
    bindA (sqA u) fun u2 =>
    bindA (mulA u2 u) fun u3 =>
    bindA (sqA u2) fun u4 =>
    bindA (addA (IAff.const 1)
      (addA (scaleA u 1 2)
        (addA (scaleA u2 1 6)
          (addA (scaleA u3 1 24) (scaleA u4 1 120))))) fun poly =>
    bindZ (cdiv (u_hi * u_hi) S) fun uh2 =>
    bindZ (cdiv (cdiv (uh2 * uh2) S * u_hi) S) fun uh5 =>
    bindZ (cdiv uh5 600) fun rem =>
    some ⟨poly.c0, poly.c1, poly.e + rem⟩

theorem mem_expm1DivNonnegA {u res : IAff} {t z : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz0 : 0 < z)
    (hu : u.Mem t z) (hres : expm1DivNonnegA u = some res) :
    res.Mem t ((Real.exp z - 1) / z) := by
  unfold expm1DivNonnegA at hres
  simp only [bindA_eq, bindZ_eq] at hres
  have hS := S_real_pos
  have hSi := S_int_pos
  split_ifs at hres with hgt
  injection hres with hres_eq; subst hres_eq
  have huhi_le_S : u.hi ≤ S := not_lt.mp hgt
  set u_hi : ℤ := max 0 u.hi
  have hz_hi : z ≤ (u_hi : ℝ) / (S : ℝ) := by
    refine (ia_hi_ge ht0 ht1 hu).trans ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_right 0 u.hi) hS.le
  have huhi_S : u_hi ≤ S := max_le hSi.le huhi_le_S
  have hz1 : z ≤ 1 := hz_hi.trans ((div_le_one hS).mpr (by exact_mod_cast huhi_S))
  obtain ⟨htL, htR⟩ := exp_taylor7_bounds hz0.le hz1
  set poly_val : ℝ := 1 + (z * (1 / 2) + (z ^ 2 * (1 / 6) + (z ^ 3 * (1 / 24) + z ^ 4 * (1 / 120))))
  have hrem_z : |(Real.exp z - 1) / z - poly_val| ≤ z ^ 5 / 600 := by
    have hqL : poly_val ≤ (Real.exp z - 1) / z := by
      rw [le_div_iff₀ hz0]; dsimp only [poly_val]; nlinarith [pow_nonneg hz0.le 6]
    have hqR : (Real.exp z - 1) / z ≤ poly_val + z ^ 5 / 720 + z ^ 6 / 4410 := by
      rw [div_le_iff₀ hz0]; dsimp only [poly_val]; linarith
    have hz6 : z ^ 6 ≤ z ^ 5 := by
      calc z ^ 6 = z ^ 5 * z := by ring
        _ ≤ z ^ 5 * 1 := mul_le_mul_of_nonneg_left hz1 (by positivity)
        _ = z ^ 5 := mul_one _
    rw [abs_le]; constructor <;> linarith [pow_nonneg hz0.le 5]
  have hu2 : (sqA u).Mem t (z ^ 2) := mem_sqA ht0 ht1 hu
  have hu3 : (mulA (sqA u) u).Mem t (z ^ 3) := by
    simpa [show z ^ 2 * z = z ^ 3 by ring] using mem_mulA ht0 ht1 hu2 hu
  have hu4 : (sqA (sqA u)).Mem t (z ^ 4) := by
    simpa [show (z ^ 2) ^ 2 = z ^ 4 by ring] using mem_sqA ht0 ht1 hu2
  have h1 : (scaleA u 1 2).Mem t (z * (1 / 2)) := by
    convert mem_scaleA (num := 1) (den := 2) ht0 ht1 (by norm_num) hu using 1; norm_num
  have h2 : (scaleA (sqA u) 1 6).Mem t (z ^ 2 * (1 / 6)) := by
    convert mem_scaleA (num := 1) (den := 6) ht0 ht1 (by norm_num) hu2 using 1; norm_num
  have h3 : (scaleA (mulA (sqA u) u) 1 24).Mem t (z ^ 3 * (1 / 24)) := by
    convert mem_scaleA (num := 1) (den := 24) ht0 ht1 (by norm_num) hu3 using 1; norm_num
  have h4 : (scaleA (sqA (sqA u)) 1 120).Mem t (z ^ 4 * (1 / 120)) := by
    convert mem_scaleA (num := 1) (den := 120) ht0 ht1 (by norm_num) hu4 using 1; norm_num
  have h1_const : (IAff.const 1).Mem t 1 := by simpa using IAff.mem_const 1 t
  have hpoly_mem :
      (addA (IAff.const 1)
        (addA (scaleA u 1 2)
          (addA (scaleA (sqA u) 1 6)
            (addA (scaleA (mulA (sqA u) u) 1 24) (scaleA (sqA (sqA u)) 1 120))))).Mem t poly_val :=
    mem_addA h1_const (mem_addA h1 (mem_addA h2 (mem_addA h3 h4)))
  set uh2 := cdiv (u_hi * u_hi) S
  set uh5 := cdiv (cdiv (uh2 * uh2) S * u_hi) S
  set rem := cdiv uh5 600
  have hceil_mul : ∀ {x y : ℝ} {X Y : ℤ}, 0 ≤ x → 0 ≤ y → x ≤ (X : ℝ) / S → y ≤ (Y : ℝ) / S →
      x * y ≤ ((cdiv (X * Y) S : ℤ) : ℝ) / S := by
    intro x y X Y hx0 hy0 hx hy
    have hmul := mul_le_mul hx hy hy0 (hx0.trans hx)
    have hc := div_le_div_of_nonneg_right (le_cdiv (X * Y) S hSi) hS.le
    refine hmul.trans (le_trans (le_of_eq ?_) hc)
    push_cast; ring
  have hz2_hi : z ^ 2 ≤ (uh2 : ℝ) / S := by
    rw [_root_.sq]; exact hceil_mul hz0.le hz0.le hz_hi hz_hi
  have hz4_hi : z ^ 4 ≤ ((cdiv (uh2 * uh2) S : ℤ) : ℝ) / S := by
    rw [show z ^ 4 = z ^ 2 * z ^ 2 by ring]; exact hceil_mul (sq_nonneg z) (sq_nonneg z) hz2_hi hz2_hi
  have hz5_hi : z ^ 5 ≤ (uh5 : ℝ) / S := by
    rw [show z ^ 5 = z ^ 4 * z by ring]; exact hceil_mul (by positivity) hz0.le hz4_hi hz_hi
  have hrem_hi : z ^ 5 / 600 ≤ (rem : ℝ) / S := by
    have h1 : z ^ 5 / 600 ≤ ((uh5 : ℝ) / (600 : ℝ)) / S := by
      have := div_le_div_of_nonneg_right hz5_hi (by norm_num : (0 : ℝ) ≤ 600)
      refine this.trans_eq ?_; ring
    exact h1.trans (div_le_div_of_nonneg_right (by simpa using le_cdiv uh5 600 (by norm_num)) hS.le)
  generalize addA (IAff.const 1)
    (addA (scaleA u 1 2)
      (addA (scaleA (sqA u) 1 6)
        (addA (scaleA (mulA (sqA u) u) 1 24) (scaleA (sqA (sqA u)) 1 120)))) = pA at hpoly_mem ⊢
  unfold IAff.Mem at hpoly_mem ⊢
  dsimp only
  have hsplit : (Real.exp z - 1) / z - ((pA.c0 : ℝ) + (pA.c1 : ℝ) * t) / (iaffScale : ℝ) =
      ((Real.exp z - 1) / z - poly_val) + (poly_val - ((pA.c0 : ℝ) + (pA.c1 : ℝ) * t) / (iaffScale : ℝ)) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have herr : ((pA.e + rem : ℤ) : ℝ) / (iaffScale : ℝ) =
      (pA.e : ℝ) / (iaffScale : ℝ) + (rem : ℝ) / (S : ℝ) := by
    unfold S; push_cast; ring
  rw [herr]
  have hrz := hrem_z.trans hrem_hi
  linarith only [hrz, hpoly_mem]

/-! ### 2. Strict 4D Fixed-Point Affine Arithmetic `IAff4` on `[-1, 1]^4` -/

structure IAff4 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  e : ℤ
  deriving DecidableEq, Repr

def bindA4 {α : Type} (a : IAff4) (k : IAff4 → α) : α :=
  bindZ a.c0 fun c0 => bindZ a.c1 fun c1 => bindZ a.c2 fun c2 =>
  bindZ a.c3 fun c3 => bindZ a.c4 fun c4 => bindZ a.e fun e =>
  k ⟨c0, c1, c2, c3, c4, e⟩

@[simp] theorem bindA4_eq {α : Type} (a : IAff4) (k : IAff4 → α) : bindA4 a k = k a := by
  rcases a with ⟨_ | _, _ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> rfl

def Cube4 (ξ1 ξ2 ξ3 ξ4 : ℝ) : Prop :=
  |ξ1| ≤ 1 ∧ |ξ2| ≤ 1 ∧ |ξ3| ≤ 1 ∧ |ξ4| ≤ 1

noncomputable def IAff4.lin (a : IAff4) (ξ1 ξ2 ξ3 ξ4 : ℝ) : ℝ :=
  ((a.c0 : ℝ) + (a.c1 : ℝ) * ξ1 + (a.c2 : ℝ) * ξ2 + (a.c3 : ℝ) * ξ3 + (a.c4 : ℝ) * ξ4) / (S : ℝ)

def IAff4.Mem (a : IAff4) (ξ1 ξ2 ξ3 ξ4 x : ℝ) : Prop :=
  |x - a.lin ξ1 ξ2 ξ3 ξ4| ≤ (a.e : ℝ) / (S : ℝ)

def a4Lo (a : IAff4) : ℤ :=
  a.c0 - iabs a.c1 - iabs a.c2 - iabs a.c3 - iabs a.c4 - a.e

def a4Hi (a : IAff4) : ℤ :=
  a.c0 + iabs a.c1 + iabs a.c2 + iabs a.c3 + iabs a.c4 + a.e

def a4M (a : IAff4) : ℤ :=
  iabs a.c0 + iabs a.c1 + iabs a.c2 + iabs a.c3 + iabs a.c4

def a4Const (c : ℤ) : IAff4 :=
  bindZ (c * S) fun c0 => ⟨c0, 0, 0, 0, 0, 0⟩

def a4Iv (lo hi : ℤ) : IAff4 :=
  bindZ ((lo + hi) / 2) fun c0 =>
  bindZ (max (c0 - lo) (hi - c0)) fun e =>
  ⟨c0, 0, 0, 0, 0, e⟩

def liftB (a : IAff) : IAff4 :=
  bindA a fun a =>
  bindZ (a.c1 / 2) fun h1 =>
  bindZ (iabs (a.c1 - 2 * h1)) fun rem =>
  bindZ (a.c0 + h1) fun c0 =>
  bindZ (a.e + rem) fun e =>
  ⟨c0, 0, 0, 0, h1, e⟩

def a4Add (a b : IAff4) : IAff4 :=
  bindA4 a fun a => bindA4 b fun b =>
  bindA4 ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.e + b.e⟩ id

def a4Sub (a b : IAff4) : IAff4 :=
  bindA4 a fun a => bindA4 b fun b =>
  bindA4 ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3, a.c4 - b.c4, a.e + b.e⟩ id

def a4Neg (a : IAff4) : IAff4 :=
  bindA4 a fun a =>
  bindA4 ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4, a.e⟩ id

def a4Scale (a : IAff4) (num : ℤ) (den : ℤ := 1) : IAff4 :=
  bindA4 a fun a =>
  bindA4 ⟨(a.c0 * num) / den, (a.c1 * num) / den, (a.c2 * num) / den,
    (a.c3 * num) / den, (a.c4 * num) / den, cdiv (a.e * iabs num) den + 5⟩ id

def a4Mul (a b : IAff4) : IAff4 :=
  bindA4 a fun a => bindA4 b fun b =>
  bindZ ((2 * a.c0 * b.c0 + a.c1 * b.c1 + a.c2 * b.c2 + a.c3 * b.c3 + a.c4 * b.c4) / (2 * S)) fun c0 =>
  bindZ ((a.c0 * b.c1 + a.c1 * b.c0) / S) fun c1 =>
  bindZ ((a.c0 * b.c2 + a.c2 * b.c0) / S) fun c2 =>
  bindZ ((a.c0 * b.c3 + a.c3 * b.c0) / S) fun c3 =>
  bindZ ((a.c0 * b.c4 + a.c4 * b.c0) / S) fun c4 =>
  bindZ (iabs (a.c1 * b.c1) + iabs (a.c2 * b.c2) + iabs (a.c3 * b.c3) + iabs (a.c4 * b.c4)) fun diag =>
  bindZ (iabs (a.c1 * b.c2 + a.c2 * b.c1) + iabs (a.c1 * b.c3 + a.c3 * b.c1) +
    iabs (a.c1 * b.c4 + a.c4 * b.c1) + iabs (a.c2 * b.c3 + a.c3 * b.c2) +
    iabs (a.c2 * b.c4 + a.c4 * b.c2) + iabs (a.c3 * b.c4 + a.c4 * b.c3)) fun cross =>
  bindZ (cdiv (diag + 2 * cross) (2 * S) +
    cdiv (a.e * a4M b + b.e * a4M a + a.e * b.e) S + 5) fun e =>
  ⟨c0, c1, c2, c3, c4, e⟩

def a4Sq (a : IAff4) : IAff4 := a4Mul a a

def a4AbsHi (a : IAff4) : IAff4 :=
  bindA4 a fun a =>
  bindZ (a4Lo a) fun lo =>
  bindZ (a4Hi a) fun hi =>
  if 0 ≤ lo then a
  else if hi ≤ 0 then a4Neg a
  else
    bindZ ((max (-lo) hi + 1) / 2) fun c0 =>
    ⟨c0, 0, 0, 0, 0, c0⟩

/-! #### Soundness of `IAff4` operations -/

private theorem abs_ediv_le_one (n d : ℤ) (hd : 0 < d) :
    |((n / d : ℤ) : ℝ) - (n : ℝ) / (d : ℝ)| ≤ 1 := by
  have h1 := fdiv_le n d hd
  have h2 := fdiv_sub_le n d hd
  unfold fdiv at h1 h2
  rw [abs_le]; constructor <;> linarith

private theorem mul_xi_bounds {c : ℤ} {ξ : ℝ} (hξ : |ξ| ≤ 1) :
    -(|(c : ℝ)|) ≤ (c : ℝ) * ξ ∧ (c : ℝ) * ξ ≤ |(c : ℝ)| := by
  have h : |(c : ℝ) * ξ| ≤ |(c : ℝ)| := by
    rw [abs_mul]
    calc |(c : ℝ)| * |ξ| ≤ |(c : ℝ)| * 1 := mul_le_mul_of_nonneg_left hξ (abs_nonneg _)
      _ = |(c : ℝ)| := mul_one _
  exact abs_le.mp h

theorem a4_lin_bounds {a : IAff4} {ξ1 ξ2 ξ3 ξ4 : ℝ} (hξ : Cube4 ξ1 ξ2 ξ3 ξ4) :
    ((a.c0 - iabs a.c1 - iabs a.c2 - iabs a.c3 - iabs a.c4 : ℤ) : ℝ) / (S : ℝ) ≤ a.lin ξ1 ξ2 ξ3 ξ4 ∧
    a.lin ξ1 ξ2 ξ3 ξ4 ≤ ((a.c0 + iabs a.c1 + iabs a.c2 + iabs a.c3 + iabs a.c4 : ℤ) : ℝ) / (S : ℝ) ∧
    |a.lin ξ1 ξ2 ξ3 ξ4| ≤ (a4M a : ℝ) / (S : ℝ) := by
  have hS := S_real_pos
  obtain ⟨b1L, b1R⟩ := mul_xi_bounds (c := a.c1) hξ.1
  obtain ⟨b2L, b2R⟩ := mul_xi_bounds (c := a.c2) hξ.2.1
  obtain ⟨b3L, b3R⟩ := mul_xi_bounds (c := a.c3) hξ.2.2.1
  obtain ⟨b4L, b4R⟩ := mul_xi_bounds (c := a.c4) hξ.2.2.2
  have hc0L := neg_abs_le (a.c0 : ℝ)
  have hc0R := le_abs_self (a.c0 : ℝ)
  unfold IAff4.lin a4M
  simp only [iabs_eq]; push_cast
  refine ⟨div_le_div_of_nonneg_right (by linarith) hS.le,
    div_le_div_of_nonneg_right (by linarith) hS.le, ?_⟩
  rw [abs_div, abs_of_pos hS]
  refine div_le_div_of_nonneg_right ?_ hS.le
  rw [abs_le]; constructor <;> linarith

theorem a4Lo_le {a : IAff4} {ξ1 ξ2 ξ3 ξ4 x : ℝ} (hξ : Cube4 ξ1 ξ2 ξ3 ξ4)
    (ha : a.Mem ξ1 ξ2 ξ3 ξ4 x) : (a4Lo a : ℝ) / (S : ℝ) ≤ x := by
  have h1 := (a4_lin_bounds (a := a) hξ).1
  have h2 := (abs_le.mp ha).1
  simp only [iabs_eq] at h1; push_cast at h1
  unfold a4Lo; simp only [iabs_eq]; push_cast
  have hsplit : (((a.c0 : ℝ) - |(a.c1 : ℝ)| - |(a.c2 : ℝ)| - |(a.c3 : ℝ)| - |(a.c4 : ℝ)| - (a.e : ℝ)) / (S : ℝ)) =
      (((a.c0 : ℝ) - |(a.c1 : ℝ)| - |(a.c2 : ℝ)| - |(a.c3 : ℝ)| - |(a.c4 : ℝ)|) / (S : ℝ)) - (a.e : ℝ) / (S : ℝ) := by ring
  rw [hsplit]
  linarith only [h1, h2]

theorem a4Hi_ge {a : IAff4} {ξ1 ξ2 ξ3 ξ4 x : ℝ} (hξ : Cube4 ξ1 ξ2 ξ3 ξ4)
    (ha : a.Mem ξ1 ξ2 ξ3 ξ4 x) : x ≤ (a4Hi a : ℝ) / (S : ℝ) := by
  have h1 := (a4_lin_bounds (a := a) hξ).2.1
  have h2 := (abs_le.mp ha).2
  simp only [iabs_eq] at h1; push_cast at h1
  unfold a4Hi; simp only [iabs_eq]; push_cast
  have hsplit : (((a.c0 : ℝ) + |(a.c1 : ℝ)| + |(a.c2 : ℝ)| + |(a.c3 : ℝ)| + |(a.c4 : ℝ)| + (a.e : ℝ)) / (S : ℝ)) =
      (((a.c0 : ℝ) + |(a.c1 : ℝ)| + |(a.c2 : ℝ)| + |(a.c3 : ℝ)| + |(a.c4 : ℝ)|) / (S : ℝ)) + (a.e : ℝ) / (S : ℝ) := by ring
  rw [hsplit]
  linarith only [h1, h2]

theorem a4Lo_pos {a : IAff4} {ξ1 ξ2 ξ3 ξ4 x : ℝ} (hξ : Cube4 ξ1 ξ2 ξ3 ξ4)
    (ha : a.Mem ξ1 ξ2 ξ3 ξ4 x) (hpos : 0 < a4Lo a) : 0 < x :=
  lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hpos) S_real_pos) (a4Lo_le hξ ha)

theorem mem_a4Const (c : ℤ) (ξ1 ξ2 ξ3 ξ4 : ℝ) :
    (a4Const c).Mem ξ1 ξ2 ξ3 ξ4 (c : ℝ) := by
  unfold a4Const IAff4.Mem IAff4.lin; simp only [bindZ_eq]
  have hS := S_real_pos
  push_cast; simp only [zero_mul, add_zero, zero_div]
  rw [mul_div_cancel_right₀ _ hS.ne', sub_self, abs_zero]

theorem mem_a4Iv {lo hi : ℤ} {x : ℝ} (hx : IvMem (lo, hi) x) (ξ1 ξ2 ξ3 ξ4 : ℝ) :
    (a4Iv lo hi).Mem ξ1 ξ2 ξ3 ξ4 x := by
  unfold a4Iv IAff4.Mem IAff4.lin IvMem at *; simp only [bindZ_eq]
  have hS := S_real_pos
  set c0 := (lo + hi) / 2
  set e := max (c0 - lo) (hi - c0)
  push_cast; simp only [zero_mul, add_zero]
  have h1 : (c0 : ℝ) - (e : ℝ) ≤ (lo : ℝ) := by
    simp only [e, Int.cast_max, Int.cast_sub]
    linarith [le_max_left ((c0 : ℝ) - lo) ((hi : ℝ) - c0)]
  have h2 : (hi : ℝ) ≤ (c0 : ℝ) + (e : ℝ) := by
    simp only [e, Int.cast_max, Int.cast_sub]
    linarith [le_max_right ((c0 : ℝ) - lo) ((hi : ℝ) - c0)]
  rw [abs_le]
  constructor
  · have := div_le_div_of_nonneg_right h1 hS.le
    rw [sub_div] at this; linarith only [this, hx.1]
  · have := div_le_div_of_nonneg_right h2 hS.le
    rw [add_div] at this; linarith only [this, hx.2]

theorem mem_liftB {a : IAff} {tb x : ℝ} (ht0 : 0 ≤ tb) (ht1 : tb ≤ 1)
    (ha : a.Mem tb x) (ξ1 ξ2 ξ3 : ℝ) :
    (liftB a).Mem ξ1 ξ2 ξ3 (2 * tb - 1) x := by
  unfold liftB IAff4.Mem IAff4.lin; simp only [bindA_eq, bindZ_eq]
  unfold IAff.Mem at ha
  have hS := S_real_pos
  set h1 : ℤ := a.c1 / 2
  set r : ℤ := a.c1 - 2 * h1
  have hr_eq : (a.c1 : ℝ) = 2 * (h1 : ℝ) + (r : ℝ) := by simp only [r]; push_cast; ring
  push_cast; simp only [zero_mul, add_zero]
  have hsplit : x - ((a.c0 : ℝ) + (h1 : ℝ) + (h1 : ℝ) * (2 * tb - 1)) / (S : ℝ) =
      (x - ((a.c0 : ℝ) + (a.c1 : ℝ) * tb) / (iaffScale : ℝ)) + ((r : ℝ) * tb) / (S : ℝ) := by
    unfold S; rw [hr_eq]; field_simp [hS.ne']; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have hr_tb : |((r : ℝ) * tb) / (S : ℝ)| ≤ (iabs r : ℝ) / (S : ℝ) := by
    rw [iabs_eq, Int.cast_abs, abs_div, abs_mul, abs_of_pos hS, abs_of_nonneg ht0]
    refine div_le_div_of_nonneg_right ?_ hS.le
    calc |(r : ℝ)| * tb ≤ |(r : ℝ)| * 1 := mul_le_mul_of_nonneg_left ht1 (abs_nonneg _)
      _ = |(r : ℝ)| := mul_one _
  have herr : ((a.e : ℝ) + (iabs r : ℝ)) / (S : ℝ) = (a.e : ℝ) / (iaffScale : ℝ) + (iabs r : ℝ) / (S : ℝ) := by
    unfold S; ring
  rw [herr]
  linarith only [ha, hr_tb]

theorem mem_a4Add {a b : IAff4} {ξ1 ξ2 ξ3 ξ4 x y : ℝ}
    (ha : a.Mem ξ1 ξ2 ξ3 ξ4 x) (hb : b.Mem ξ1 ξ2 ξ3 ξ4 y) :
    (a4Add a b).Mem ξ1 ξ2 ξ3 ξ4 (x + y) := by
  unfold a4Add IAff4.Mem IAff4.lin at *; simp only [bindA4_eq, id_eq]; push_cast
  have h : x + y - ((a.c0 : ℝ) + (b.c0 : ℝ) + ((a.c1 : ℝ) + (b.c1 : ℝ)) * ξ1 +
      ((a.c2 : ℝ) + (b.c2 : ℝ)) * ξ2 + ((a.c3 : ℝ) + (b.c3 : ℝ)) * ξ3 +
      ((a.c4 : ℝ) + (b.c4 : ℝ)) * ξ4) / (S : ℝ) =
      (x - ((a.c0 : ℝ) + (a.c1 : ℝ) * ξ1 + (a.c2 : ℝ) * ξ2 + (a.c3 : ℝ) * ξ3 + (a.c4 : ℝ) * ξ4) / (S : ℝ)) +
      (y - ((b.c0 : ℝ) + (b.c1 : ℝ) * ξ1 + (b.c2 : ℝ) * ξ2 + (b.c3 : ℝ) * ξ3 + (b.c4 : ℝ) * ξ4) / (S : ℝ)) := by ring
  rw [h]
  exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (add_div _ _ _).symm)

theorem mem_a4Sub {a b : IAff4} {ξ1 ξ2 ξ3 ξ4 x y : ℝ}
    (ha : a.Mem ξ1 ξ2 ξ3 ξ4 x) (hb : b.Mem ξ1 ξ2 ξ3 ξ4 y) :
    (a4Sub a b).Mem ξ1 ξ2 ξ3 ξ4 (x - y) := by
  unfold a4Sub IAff4.Mem IAff4.lin at *; simp only [bindA4_eq, id_eq]; push_cast
  have h : x - y - ((a.c0 : ℝ) - (b.c0 : ℝ) + ((a.c1 : ℝ) - (b.c1 : ℝ)) * ξ1 +
      ((a.c2 : ℝ) - (b.c2 : ℝ)) * ξ2 + ((a.c3 : ℝ) - (b.c3 : ℝ)) * ξ3 +
      ((a.c4 : ℝ) - (b.c4 : ℝ)) * ξ4) / (S : ℝ) =
      (x - ((a.c0 : ℝ) + (a.c1 : ℝ) * ξ1 + (a.c2 : ℝ) * ξ2 + (a.c3 : ℝ) * ξ3 + (a.c4 : ℝ) * ξ4) / (S : ℝ)) -
      (y - ((b.c0 : ℝ) + (b.c1 : ℝ) * ξ1 + (b.c2 : ℝ) * ξ2 + (b.c3 : ℝ) * ξ3 + (b.c4 : ℝ) * ξ4) / (S : ℝ)) := by ring
  rw [h]
  exact (abs_sub _ _).trans ((add_le_add ha hb).trans_eq (add_div _ _ _).symm)

theorem mem_a4Neg {a : IAff4} {ξ1 ξ2 ξ3 ξ4 x : ℝ}
    (ha : a.Mem ξ1 ξ2 ξ3 ξ4 x) :
    (a4Neg a).Mem ξ1 ξ2 ξ3 ξ4 (-x) := by
  unfold a4Neg IAff4.Mem IAff4.lin at *; simp only [bindA4_eq, id_eq]; push_cast
  have h : -x - (-(a.c0 : ℝ) + -(a.c1 : ℝ) * ξ1 + -(a.c2 : ℝ) * ξ2 + -(a.c3 : ℝ) * ξ3 + -(a.c4 : ℝ) * ξ4) / (S : ℝ) =
      -(x - ((a.c0 : ℝ) + (a.c1 : ℝ) * ξ1 + (a.c2 : ℝ) * ξ2 + (a.c3 : ℝ) * ξ3 + (a.c4 : ℝ) * ξ4) / (S : ℝ)) := by ring
  rw [h, abs_neg]; exact ha

theorem mem_a4Scale {a : IAff4} {ξ1 ξ2 ξ3 ξ4 x : ℝ} {num den : ℤ}
    (hξ : Cube4 ξ1 ξ2 ξ3 ξ4) (hden : 0 < den) (ha : a.Mem ξ1 ξ2 ξ3 ξ4 x) :
    (a4Scale a num den).Mem ξ1 ξ2 ξ3 ξ4 (x * ((num : ℝ) / (den : ℝ))) := by
  unfold a4Scale IAff4.Mem IAff4.lin at *; simp only [bindA4_eq, id_eq]
  have hS := S_real_pos
  have hdR : (0 : ℝ) < (den : ℝ) := Int.cast_pos.mpr hden
  set q0 := (a.c0 * num) / den
  set q1 := (a.c1 * num) / den
  set q2 := (a.c2 * num) / den
  set q3 := (a.c3 * num) / den
  set q4 := (a.c4 * num) / den
  have e0 : |(q0 : ℝ) - ((a.c0 * num : ℤ) : ℝ) / (den : ℝ)| ≤ 1 := abs_ediv_le_one _ _ hden
  have e1 : |(q1 : ℝ) - ((a.c1 * num : ℤ) : ℝ) / (den : ℝ)| ≤ 1 := abs_ediv_le_one _ _ hden
  have e2 : |(q2 : ℝ) - ((a.c2 * num : ℤ) : ℝ) / (den : ℝ)| ≤ 1 := abs_ediv_le_one _ _ hden
  have e3 : |(q3 : ℝ) - ((a.c3 * num : ℤ) : ℝ) / (den : ℝ)| ≤ 1 := abs_ediv_le_one _ _ hden
  have e4 : |(q4 : ℝ) - ((a.c4 * num : ℤ) : ℝ) / (den : ℝ)| ≤ 1 := abs_ediv_le_one _ _ hden
  have hdecomp :
      x * ((num : ℝ) / (den : ℝ)) - ((q0 : ℝ) + (q1 : ℝ) * ξ1 + (q2 : ℝ) * ξ2 + (q3 : ℝ) * ξ3 + (q4 : ℝ) * ξ4) / (S : ℝ) =
      (x - ((a.c0 : ℝ) + (a.c1 : ℝ) * ξ1 + (a.c2 : ℝ) * ξ2 + (a.c3 : ℝ) * ξ3 + (a.c4 : ℝ) * ξ4) / (S : ℝ)) *
        ((num : ℝ) / (den : ℝ)) -
      (((q0 : ℝ) - ((a.c0 * num : ℤ) : ℝ) / (den : ℝ)) +
       ((q1 : ℝ) - ((a.c1 * num : ℤ) : ℝ) / (den : ℝ)) * ξ1 +
       ((q2 : ℝ) - ((a.c2 * num : ℤ) : ℝ) / (den : ℝ)) * ξ2 +
       ((q3 : ℝ) - ((a.c3 * num : ℤ) : ℝ) / (den : ℝ)) * ξ3 +
       ((q4 : ℝ) - ((a.c4 * num : ℤ) : ℝ) / (den : ℝ)) * ξ4) / (S : ℝ) := by
    push_cast; field_simp [hS.ne', hdR.ne']; ring
  rw [hdecomp]
  have hpart1 : |(x - ((a.c0 : ℝ) + (a.c1 : ℝ) * ξ1 + (a.c2 : ℝ) * ξ2 + (a.c3 : ℝ) * ξ3 + (a.c4 : ℝ) * ξ4) / (S : ℝ)) *
      ((num : ℝ) / (den : ℝ))| ≤ ((cdiv (a.e * iabs num) den : ℤ) : ℝ) / (S : ℝ) := by
    rw [abs_mul, abs_div, abs_of_pos hdR]
    have h1 := mul_le_mul_of_nonneg_right ha (div_nonneg (abs_nonneg (num : ℝ)) hdR.le)
    have h2 : ((a.e : ℝ) / (S : ℝ)) * (|(num : ℝ)| / (den : ℝ)) =
        (((a.e * iabs num : ℤ) : ℝ) / (den : ℝ)) / (S : ℝ) := by
      rw [iabs_eq]; push_cast; ring
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_right (le_cdiv _ _ hden) hS.le)
  have hmul1 : ∀ {u ξ : ℝ}, |u| ≤ 1 → |ξ| ≤ 1 → |u * ξ| ≤ 1 := fun hu hxi ↦ by
    rw [abs_mul]; calc _ ≤ 1 * 1 := mul_le_mul hu hxi (abs_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hpart2 : |(((q0 : ℝ) - ((a.c0 * num : ℤ) : ℝ) / (den : ℝ)) +
      ((q1 : ℝ) - ((a.c1 * num : ℤ) : ℝ) / (den : ℝ)) * ξ1 +
      ((q2 : ℝ) - ((a.c2 * num : ℤ) : ℝ) / (den : ℝ)) * ξ2 +
      ((q3 : ℝ) - ((a.c3 * num : ℤ) : ℝ) / (den : ℝ)) * ξ3 +
      ((q4 : ℝ) - ((a.c4 * num : ℤ) : ℝ) / (den : ℝ)) * ξ4) / (S : ℝ)| ≤ 5 / (S : ℝ) := by
    rw [abs_div, abs_of_pos hS]
    refine div_le_div_of_nonneg_right ?_ hS.le
    have m1 := hmul1 e1 hξ.1
    have m2 := hmul1 e2 hξ.2.1
    have m3 := hmul1 e3 hξ.2.2.1
    have m4 := hmul1 e4 hξ.2.2.2
    have t1 := abs_add_le (((q0 : ℝ) - ((a.c0 * num : ℤ) : ℝ) / (den : ℝ)) +
        ((q1 : ℝ) - ((a.c1 * num : ℤ) : ℝ) / (den : ℝ)) * ξ1 +
        ((q2 : ℝ) - ((a.c2 * num : ℤ) : ℝ) / (den : ℝ)) * ξ2 +
        ((q3 : ℝ) - ((a.c3 * num : ℤ) : ℝ) / (den : ℝ)) * ξ3)
      (((q4 : ℝ) - ((a.c4 * num : ℤ) : ℝ) / (den : ℝ)) * ξ4)
    have t2 := abs_add_le (((q0 : ℝ) - ((a.c0 * num : ℤ) : ℝ) / (den : ℝ)) +
        ((q1 : ℝ) - ((a.c1 * num : ℤ) : ℝ) / (den : ℝ)) * ξ1 +
        ((q2 : ℝ) - ((a.c2 * num : ℤ) : ℝ) / (den : ℝ)) * ξ2)
      (((q3 : ℝ) - ((a.c3 * num : ℤ) : ℝ) / (den : ℝ)) * ξ3)
    have t3 := abs_add_le (((q0 : ℝ) - ((a.c0 * num : ℤ) : ℝ) / (den : ℝ)) +
        ((q1 : ℝ) - ((a.c1 * num : ℤ) : ℝ) / (den : ℝ)) * ξ1)
      (((q2 : ℝ) - ((a.c2 * num : ℤ) : ℝ) / (den : ℝ)) * ξ2)
    have t4 := abs_add_le ((q0 : ℝ) - ((a.c0 * num : ℤ) : ℝ) / (den : ℝ))
      (((q1 : ℝ) - ((a.c1 * num : ℤ) : ℝ) / (den : ℝ)) * ξ1)
    linarith only [e0, m1, m2, m3, m4, t1, t2, t3, t4]
  refine (abs_sub _ _).trans ?_
  have herr : (((cdiv (a.e * iabs num) den + 5 : ℤ) : ℝ)) / (S : ℝ) =
      ((cdiv (a.e * iabs num) den : ℤ) : ℝ) / (S : ℝ) + 5 / (S : ℝ) := by push_cast; ring
  change _ ≤ (((cdiv (a.e * iabs num) den + 5 : ℤ) : ℝ)) / (S : ℝ)
  rw [herr]
  linarith only [hpart1, hpart2]

private theorem abs_two_sq_sub_one {ξ : ℝ} (hξ : |ξ| ≤ 1) : |2 * ξ ^ 2 - 1| ≤ 1 := by
  have h1 : 0 ≤ ξ ^ 2 := sq_nonneg ξ
  have h2 : ξ ^ 2 ≤ 1 := by nlinarith [sq_abs ξ, abs_nonneg ξ]
  rw [abs_le]; constructor <;> linarith

private theorem abs_sum5 {x0 x1 x2 x3 x4 : ℝ} :
    |x0 + x1 + x2 + x3 + x4| ≤ |x0| + |x1| + |x2| + |x3| + |x4| := by
  have t1 := abs_add_le (x0 + x1 + x2 + x3) x4
  have t2 := abs_add_le (x0 + x1 + x2) x3
  have t3 := abs_add_le (x0 + x1) x2
  have t4 := abs_add_le x0 x1
  linarith only [t1, t2, t3, t4]

theorem mem_a4Mul {a b : IAff4} {ξ1 ξ2 ξ3 ξ4 x y : ℝ}
    (hξ : Cube4 ξ1 ξ2 ξ3 ξ4) (ha : a.Mem ξ1 ξ2 ξ3 ξ4 x) (hb : b.Mem ξ1 ξ2 ξ3 ξ4 y) :
    (a4Mul a b).Mem ξ1 ξ2 ξ3 ξ4 (x * y) := by
  have hS := S_real_pos
  have hSi := S_int_pos
  have hLa_le := (a4_lin_bounds (a := a) hξ).2.2
  have hLb_le := (a4_lin_bounds (a := b) hξ).2.2
  set La := a.lin ξ1 ξ2 ξ3 ξ4
  set Lb := b.lin ξ1 ξ2 ξ3 ξ4
  set da := x - La
  set db := y - Lb
  have hda : |da| ≤ (a.e : ℝ) / (S : ℝ) := ha
  have hdb : |db| ≤ (b.e : ℝ) / (S : ℝ) := hb
  have hae0 : 0 ≤ (a.e : ℝ) := by
    have := mul_nonneg ((abs_nonneg da).trans hda) hS.le
    rwa [div_mul_cancel₀ _ hS.ne'] at this
  have hbe0 : 0 ≤ (b.e : ℝ) := by
    have := mul_nonneg ((abs_nonneg db).trans hdb) hS.le
    rwa [div_mul_cancel₀ _ hS.ne'] at this
  have hxy_sub : |x * y - La * Lb| ≤
      ((cdiv (a.e * a4M b + b.e * a4M a + a.e * b.e) S : ℤ) : ℝ) / (S : ℝ) := by
    have hid : x * y - La * Lb = da * Lb + db * La + da * db := by simp only [da, db]; ring
    rw [hid]
    have t1 : |da * Lb| ≤ ((a.e : ℝ) / S) * ((a4M b : ℝ) / S) := by
      rw [abs_mul]; exact mul_le_mul hda hLb_le (abs_nonneg _) (div_nonneg hae0 hS.le)
    have t2 : |db * La| ≤ ((b.e : ℝ) / S) * ((a4M a : ℝ) / S) := by
      rw [abs_mul]; exact mul_le_mul hdb hLa_le (abs_nonneg _) (div_nonneg hbe0 hS.le)
    have t3 : |da * db| ≤ ((a.e : ℝ) / S) * ((b.e : ℝ) / S) := by
      rw [abs_mul]; exact mul_le_mul hda hdb (abs_nonneg _) (div_nonneg hae0 hS.le)
    have htri : |da * Lb + db * La + da * db| ≤ |da * Lb| + |db * La| + |da * db| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hsum : ((a.e : ℝ) / S) * ((a4M b : ℝ) / S) + ((b.e : ℝ) / S) * ((a4M a : ℝ) / S) +
        ((a.e : ℝ) / S) * ((b.e : ℝ) / S) =
        (((a.e * a4M b + b.e * a4M a + a.e * b.e : ℤ) : ℝ) / S) / S := by push_cast; ring
    have hc := div_le_div_of_nonneg_right (le_cdiv (a.e * a4M b + b.e * a4M a + a.e * b.e) S hSi) hS.le
    linarith only [htri, t1, t2, t3, hsum, hc]
  unfold a4Mul; simp only [bindA4_eq, bindZ_eq]
  set n0 : ℤ := 2 * a.c0 * b.c0 + a.c1 * b.c1 + a.c2 * b.c2 + a.c3 * b.c3 + a.c4 * b.c4
  set c0 : ℤ := n0 / (2 * S)
  set c1 : ℤ := (a.c0 * b.c1 + a.c1 * b.c0) / S
  set c2 : ℤ := (a.c0 * b.c2 + a.c2 * b.c0) / S
  set c3 : ℤ := (a.c0 * b.c3 + a.c3 * b.c0) / S
  set c4 : ℤ := (a.c0 * b.c4 + a.c4 * b.c0) / S
  set L_exact : ℝ :=
    ((n0 : ℝ) / (2 * (S : ℝ)) +
     ((a.c0 * b.c1 + a.c1 * b.c0 : ℤ) : ℝ) / (S : ℝ) * ξ1 +
     ((a.c0 * b.c2 + a.c2 * b.c0 : ℤ) : ℝ) / (S : ℝ) * ξ2 +
     ((a.c0 * b.c3 + a.c3 * b.c0 : ℤ) : ℝ) / (S : ℝ) * ξ3 +
     ((a.c0 * b.c4 + a.c4 * b.c0 : ℤ) : ℝ) / (S : ℝ) * ξ4) / (S : ℝ)
  set diag : ℤ := iabs (a.c1 * b.c1) + iabs (a.c2 * b.c2) + iabs (a.c3 * b.c3) + iabs (a.c4 * b.c4)
  set cross : ℤ := iabs (a.c1 * b.c2 + a.c2 * b.c1) + iabs (a.c1 * b.c3 + a.c3 * b.c1) +
    iabs (a.c1 * b.c4 + a.c4 * b.c1) + iabs (a.c2 * b.c3 + a.c3 * b.c2) +
    iabs (a.c2 * b.c4 + a.c4 * b.c2) + iabs (a.c3 * b.c4 + a.c4 * b.c3)
  have hquad : |La * Lb - L_exact| ≤ ((cdiv (diag + 2 * cross) (2 * S) : ℤ) : ℝ) / (S : ℝ) := by
    have hpoly : La * Lb - L_exact =
        (((a.c1 * b.c1 : ℤ) : ℝ) * (2 * ξ1 ^ 2 - 1) +
         ((a.c2 * b.c2 : ℤ) : ℝ) * (2 * ξ2 ^ 2 - 1) +
         ((a.c3 * b.c3 : ℤ) : ℝ) * (2 * ξ3 ^ 2 - 1) +
         ((a.c4 * b.c4 : ℤ) : ℝ) * (2 * ξ4 ^ 2 - 1) +
         2 * (((a.c1 * b.c2 + a.c2 * b.c1 : ℤ) : ℝ) * (ξ1 * ξ2) +
              ((a.c1 * b.c3 + a.c3 * b.c1 : ℤ) : ℝ) * (ξ1 * ξ3) +
              ((a.c1 * b.c4 + a.c4 * b.c1 : ℤ) : ℝ) * (ξ1 * ξ4) +
              ((a.c2 * b.c3 + a.c3 * b.c2 : ℤ) : ℝ) * (ξ2 * ξ3) +
              ((a.c2 * b.c4 + a.c4 * b.c2 : ℤ) : ℝ) * (ξ2 * ξ4) +
              ((a.c3 * b.c4 + a.c4 * b.c3 : ℤ) : ℝ) * (ξ3 * ξ4))) / (2 * (S : ℝ) ^ 2) := by
      simp only [La, Lb, IAff4.lin, L_exact, n0]; push_cast; field_simp [hS.ne']; ring
    rw [hpoly, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (S : ℝ) ^ 2)]
    have hbound1 : ∀ (k : ℤ) {u : ℝ}, |u| ≤ 1 → |(k : ℝ) * u| ≤ (iabs k : ℝ) := fun k {u} hu ↦ by
      rw [iabs_eq, Int.cast_abs, abs_mul]
      calc |(k : ℝ)| * |u| ≤ |(k : ℝ)| * 1 := mul_le_mul_of_nonneg_left hu (abs_nonneg _)
        _ = |(k : ℝ)| := mul_one _
    have hpr : ∀ {u v : ℝ}, |u| ≤ 1 → |v| ≤ 1 → |u * v| ≤ 1 := fun hu hv ↦ by
      rw [abs_mul]; calc _ ≤ 1 * 1 := mul_le_mul hu hv (abs_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    have d1 := hbound1 (a.c1 * b.c1) (abs_two_sq_sub_one hξ.1)
    have d2 := hbound1 (a.c2 * b.c2) (abs_two_sq_sub_one hξ.2.1)
    have d3 := hbound1 (a.c3 * b.c3) (abs_two_sq_sub_one hξ.2.2.1)
    have d4 := hbound1 (a.c4 * b.c4) (abs_two_sq_sub_one hξ.2.2.2)
    have r12 := hbound1 (a.c1 * b.c2 + a.c2 * b.c1) (hpr hξ.1 hξ.2.1)
    have r13 := hbound1 (a.c1 * b.c3 + a.c3 * b.c1) (hpr hξ.1 hξ.2.2.1)
    have r14 := hbound1 (a.c1 * b.c4 + a.c4 * b.c1) (hpr hξ.1 hξ.2.2.2)
    have r23 := hbound1 (a.c2 * b.c3 + a.c3 * b.c2) (hpr hξ.2.1 hξ.2.2.1)
    have r24 := hbound1 (a.c2 * b.c4 + a.c4 * b.c2) (hpr hξ.2.1 hξ.2.2.2)
    have r34 := hbound1 (a.c3 * b.c4 + a.c4 * b.c3) (hpr hξ.2.2.1 hξ.2.2.2)
    have hnum_le :
        |((a.c1 * b.c1 : ℤ) : ℝ) * (2 * ξ1 ^ 2 - 1) +
         ((a.c2 * b.c2 : ℤ) : ℝ) * (2 * ξ2 ^ 2 - 1) +
         ((a.c3 * b.c3 : ℤ) : ℝ) * (2 * ξ3 ^ 2 - 1) +
         ((a.c4 * b.c4 : ℤ) : ℝ) * (2 * ξ4 ^ 2 - 1) +
         2 * (((a.c1 * b.c2 + a.c2 * b.c1 : ℤ) : ℝ) * (ξ1 * ξ2) +
              ((a.c1 * b.c3 + a.c3 * b.c1 : ℤ) : ℝ) * (ξ1 * ξ3) +
              ((a.c1 * b.c4 + a.c4 * b.c1 : ℤ) : ℝ) * (ξ1 * ξ4) +
              ((a.c2 * b.c3 + a.c3 * b.c2 : ℤ) : ℝ) * (ξ2 * ξ3) +
              ((a.c2 * b.c4 + a.c4 * b.c2 : ℤ) : ℝ) * (ξ2 * ξ4) +
              ((a.c3 * b.c4 + a.c4 * b.c3 : ℤ) : ℝ) * (ξ3 * ξ4))| ≤ ((diag + 2 * cross : ℤ) : ℝ) := by
      have htA := abs_sum5
        (x0 := ((a.c1 * b.c1 : ℤ) : ℝ) * (2 * ξ1 ^ 2 - 1))
        (x1 := ((a.c2 * b.c2 : ℤ) : ℝ) * (2 * ξ2 ^ 2 - 1))
        (x2 := ((a.c3 * b.c3 : ℤ) : ℝ) * (2 * ξ3 ^ 2 - 1))
        (x3 := ((a.c4 * b.c4 : ℤ) : ℝ) * (2 * ξ4 ^ 2 - 1))
        (x4 := 2 * (((a.c1 * b.c2 + a.c2 * b.c1 : ℤ) : ℝ) * (ξ1 * ξ2) +
              ((a.c1 * b.c3 + a.c3 * b.c1 : ℤ) : ℝ) * (ξ1 * ξ3) +
              ((a.c1 * b.c4 + a.c4 * b.c1 : ℤ) : ℝ) * (ξ1 * ξ4) +
              ((a.c2 * b.c3 + a.c3 * b.c2 : ℤ) : ℝ) * (ξ2 * ξ3) +
              ((a.c2 * b.c4 + a.c4 * b.c2 : ℤ) : ℝ) * (ξ2 * ξ4) +
              ((a.c3 * b.c4 + a.c4 * b.c3 : ℤ) : ℝ) * (ξ3 * ξ4)))
      have htB1 := abs_add_le
        (((a.c1 * b.c2 + a.c2 * b.c1 : ℤ) : ℝ) * (ξ1 * ξ2) +
         ((a.c1 * b.c3 + a.c3 * b.c1 : ℤ) : ℝ) * (ξ1 * ξ3) +
         ((a.c1 * b.c4 + a.c4 * b.c1 : ℤ) : ℝ) * (ξ1 * ξ4) +
         ((a.c2 * b.c3 + a.c3 * b.c2 : ℤ) : ℝ) * (ξ2 * ξ3) +
         ((a.c2 * b.c4 + a.c4 * b.c2 : ℤ) : ℝ) * (ξ2 * ξ4))
        (((a.c3 * b.c4 + a.c4 * b.c3 : ℤ) : ℝ) * (ξ3 * ξ4))
      have htB2 := abs_sum5
        (x0 := ((a.c1 * b.c2 + a.c2 * b.c1 : ℤ) : ℝ) * (ξ1 * ξ2))
        (x1 := ((a.c1 * b.c3 + a.c3 * b.c1 : ℤ) : ℝ) * (ξ1 * ξ3))
        (x2 := ((a.c1 * b.c4 + a.c4 * b.c1 : ℤ) : ℝ) * (ξ1 * ξ4))
        (x3 := ((a.c2 * b.c3 + a.c3 * b.c2 : ℤ) : ℝ) * (ξ2 * ξ3))
        (x4 := ((a.c2 * b.c4 + a.c4 * b.c2 : ℤ) : ℝ) * (ξ2 * ξ4))
      rw [abs_mul (2 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htA
      have hcast : ((diag + 2 * cross : ℤ) : ℝ) =
          (iabs (a.c1 * b.c1) : ℝ) + (iabs (a.c2 * b.c2) : ℝ) +
          (iabs (a.c3 * b.c3) : ℝ) + (iabs (a.c4 * b.c4) : ℝ) +
          2 * ((iabs (a.c1 * b.c2 + a.c2 * b.c1) : ℝ) + (iabs (a.c1 * b.c3 + a.c3 * b.c1) : ℝ) +
               (iabs (a.c1 * b.c4 + a.c4 * b.c1) : ℝ) + (iabs (a.c2 * b.c3 + a.c3 * b.c2) : ℝ) +
               (iabs (a.c2 * b.c4 + a.c4 * b.c2) : ℝ) + (iabs (a.c3 * b.c4 + a.c4 * b.c3) : ℝ)) := by
        simp only [diag, cross]; push_cast; ring
      rw [hcast]
      linarith only [htA, htB1, htB2, d1, d2, d3, d4, r12, r13, r14, r23, r24, r34]
    have h1 := div_le_div_of_nonneg_right hnum_le (by positivity : (0 : ℝ) ≤ 2 * (S : ℝ) ^ 2)
    have h2 : ((diag + 2 * cross : ℤ) : ℝ) / (2 * (S : ℝ) ^ 2) =
        (((diag + 2 * cross : ℤ) : ℝ) / ((2 * S : ℤ) : ℝ)) / (S : ℝ) := by push_cast; ring
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_right (le_cdiv _ _ (by linarith)) hS.le)
  have htrunc : |L_exact - ((c0 : ℝ) + (c1 : ℝ) * ξ1 + (c2 : ℝ) * ξ2 + (c3 : ℝ) * ξ3 + (c4 : ℝ) * ξ4) / (S : ℝ)| ≤
      5 / (S : ℝ) := by
    have e0 : |(c0 : ℝ) - (n0 : ℝ) / (2 * (S : ℝ))| ≤ 1 := by
      simpa [show ((2 * S : ℤ) : ℝ) = 2 * (S : ℝ) by push_cast; ring] using abs_ediv_le_one n0 (2 * S) (by linarith)
    have e1 : |(c1 : ℝ) - ((a.c0 * b.c1 + a.c1 * b.c0 : ℤ) : ℝ) / (S : ℝ)| ≤ 1 := abs_ediv_le_one _ _ hSi
    have e2 : |(c2 : ℝ) - ((a.c0 * b.c2 + a.c2 * b.c0 : ℤ) : ℝ) / (S : ℝ)| ≤ 1 := abs_ediv_le_one _ _ hSi
    have e3 : |(c3 : ℝ) - ((a.c0 * b.c3 + a.c3 * b.c0 : ℤ) : ℝ) / (S : ℝ)| ≤ 1 := abs_ediv_le_one _ _ hSi
    have e4 : |(c4 : ℝ) - ((a.c0 * b.c4 + a.c4 * b.c0 : ℤ) : ℝ) / (S : ℝ)| ≤ 1 := abs_ediv_le_one _ _ hSi
    have hm : ∀ {u ξ : ℝ}, |u| ≤ 1 → |ξ| ≤ 1 → |u * ξ| ≤ 1 := fun hu hx ↦ by
      rw [abs_mul]; calc _ ≤ 1 * 1 := mul_le_mul hu hx (abs_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    have m1 := hm e1 hξ.1; have m2 := hm e2 hξ.2.1; have m3 := hm e3 hξ.2.2.1; have m4 := hm e4 hξ.2.2.2
    have hdiff : L_exact - ((c0 : ℝ) + (c1 : ℝ) * ξ1 + (c2 : ℝ) * ξ2 + (c3 : ℝ) * ξ3 + (c4 : ℝ) * ξ4) / (S : ℝ) =
        -(((c0 : ℝ) - (n0 : ℝ) / (2 * (S : ℝ))) +
          ((c1 : ℝ) - ((a.c0 * b.c1 + a.c1 * b.c0 : ℤ) : ℝ) / (S : ℝ)) * ξ1 +
          ((c2 : ℝ) - ((a.c0 * b.c2 + a.c2 * b.c0 : ℤ) : ℝ) / (S : ℝ)) * ξ2 +
          ((c3 : ℝ) - ((a.c0 * b.c3 + a.c3 * b.c0 : ℤ) : ℝ) / (S : ℝ)) * ξ3 +
          ((c4 : ℝ) - ((a.c0 * b.c4 + a.c4 * b.c0 : ℤ) : ℝ) / (S : ℝ)) * ξ4) / (S : ℝ) := by
      simp only [L_exact]; ring
    rw [hdiff, neg_div, abs_neg, abs_div, abs_of_pos hS]
    refine div_le_div_of_nonneg_right ?_ hS.le
    have h5 := abs_sum5
      (x0 := (c0 : ℝ) - (n0 : ℝ) / (2 * (S : ℝ)))
      (x1 := ((c1 : ℝ) - ((a.c0 * b.c1 + a.c1 * b.c0 : ℤ) : ℝ) / (S : ℝ)) * ξ1)
      (x2 := ((c2 : ℝ) - ((a.c0 * b.c2 + a.c2 * b.c0 : ℤ) : ℝ) / (S : ℝ)) * ξ2)
      (x3 := ((c3 : ℝ) - ((a.c0 * b.c3 + a.c3 * b.c0 : ℤ) : ℝ) / (S : ℝ)) * ξ3)
      (x4 := ((c4 : ℝ) - ((a.c0 * b.c4 + a.c4 * b.c0 : ℤ) : ℝ) / (S : ℝ)) * ξ4)
    linarith only [h5, e0, m1, m2, m3, m4]
  unfold IAff4.Mem IAff4.lin; dsimp only
  have hsplit : x * y - ((c0 : ℝ) + (c1 : ℝ) * ξ1 + (c2 : ℝ) * ξ2 + (c3 : ℝ) * ξ3 + (c4 : ℝ) * ξ4) / (S : ℝ) =
      (x * y - La * Lb) + (La * Lb - L_exact) +
      (L_exact - ((c0 : ℝ) + (c1 : ℝ) * ξ1 + (c2 : ℝ) * ξ2 + (c3 : ℝ) * ξ3 + (c4 : ℝ) * ξ4) / (S : ℝ)) := by ring
  rw [hsplit]
  have htri3 : ∀ p q r : ℝ, |p + q + r| ≤ |p| + |q| + |r| := fun p q r ↦
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  refine (htri3 _ _ _).trans ?_
  have herr : (((cdiv (diag + 2 * cross) (2 * S) + cdiv (a.e * a4M b + b.e * a4M a + a.e * b.e) S + 5 : ℤ) : ℝ)) / (S : ℝ) =
      ((cdiv (diag + 2 * cross) (2 * S) : ℤ) : ℝ) / (S : ℝ) +
      ((cdiv (a.e * a4M b + b.e * a4M a + a.e * b.e) S : ℤ) : ℝ) / (S : ℝ) + 5 / (S : ℝ) := by
    push_cast; ring
  rw [herr]
  linarith only [hxy_sub, hquad, htrunc]

theorem mem_a4Sq {a : IAff4} {ξ1 ξ2 ξ3 ξ4 x : ℝ}
    (hξ : Cube4 ξ1 ξ2 ξ3 ξ4) (ha : a.Mem ξ1 ξ2 ξ3 ξ4 x) :
    (a4Sq a).Mem ξ1 ξ2 ξ3 ξ4 (x ^ 2) := by
  rw [_root_.sq]; exact mem_a4Mul hξ ha ha

theorem mem_a4AbsHi {a : IAff4} {ξ1 ξ2 ξ3 ξ4 x : ℝ}
    (hξ : Cube4 ξ1 ξ2 ξ3 ξ4) (ha : a.Mem ξ1 ξ2 ξ3 ξ4 x) :
    (a4AbsHi a).Mem ξ1 ξ2 ξ3 ξ4 |x| := by
  have hlo := a4Lo_le hξ ha
  have hhi := a4Hi_ge hξ ha
  have hS := S_real_pos
  unfold a4AbsHi; simp only [bindA4_eq, bindZ_eq]
  split_ifs with h1 h2
  · have hx0 : 0 ≤ x := le_trans (div_nonneg (by exact_mod_cast h1) hS.le) hlo
    rwa [abs_of_nonneg hx0]
  · have hx0 : x ≤ 0 := le_trans hhi (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h2) hS.le)
    rw [abs_of_nonpos hx0]; exact mem_a4Neg ha
  · set M : ℤ := max (-a4Lo a) (a4Hi a)
    set c0 : ℤ := (M + 1) / 2
    have h2c0 : M ≤ 2 * c0 := by dsimp only [c0]; omega
    have hx_abs : |x| ≤ (2 * (c0 : ℝ)) / (S : ℝ) := by
      have hxM : |x| ≤ (M : ℝ) / (S : ℝ) := by
        rw [abs_le]
        simp only [M, Int.cast_max, Int.cast_neg]
        constructor
        · have : -(max (-(a4Lo a : ℝ)) (a4Hi a : ℝ) / (S : ℝ)) ≤ (a4Lo a : ℝ) / (S : ℝ) := by
            rw [← neg_div]
            exact div_le_div_of_nonneg_right (by linarith [le_max_left (-(a4Lo a : ℝ)) (a4Hi a : ℝ)]) hS.le
          exact this.trans hlo
        · exact hhi.trans (div_le_div_of_nonneg_right (le_max_right _ _) hS.le)
      exact hxM.trans (div_le_div_of_nonneg_right (by exact_mod_cast h2c0) hS.le)
    unfold IAff4.Mem IAff4.lin; dsimp only
    simp only [Int.cast_zero, zero_mul, add_zero]
    rw [abs_le]
    have hx0 := abs_nonneg x
    constructor
    · linarith only [hx0]
    · have hsplit : (2 * (c0 : ℝ)) / (S : ℝ) = (c0 : ℝ) / (S : ℝ) + (c0 : ℝ) / (S : ℝ) := by ring
      linarith only [hx_abs, hsplit]

/-! ### 3. Single-chart rational stereographic Taylor enclosure (`stereoFgA4`) -/

def stereoFgA4 (p r D : ℤ) (axis : Nat) : IAff4 × IAff4 :=
  bindZ (D * D) fun D2 =>
  bindZ (p * p) fun p2 =>
  bindZ (D2 + p2) fun den =>
  bindZ (den * den) fun den2 =>
  bindZ ((2 * p * D * S) / den) fun fc0 =>
  bindZ (((D2 - p2) * S) / den) fun gc0 =>
  bindZ ((2 * D * (D2 - p2) * r * S) / den2) fun fc_ax =>
  bindZ ((-4 * p * D2 * r * S) / den2) fun gc_ax =>
  bindZ (cdiv (2 * (D2 + 2 * iabs p * D - p2) * r * r * S) den2 + 2) fun rem =>
  if axis == 1 then (⟨fc0, fc_ax, 0, 0, 0, rem⟩, ⟨gc0, gc_ax, 0, 0, 0, rem⟩)
  else if axis == 2 then (⟨fc0, 0, fc_ax, 0, 0, rem⟩, ⟨gc0, 0, gc_ax, 0, 0, rem⟩)
  else (⟨fc0, 0, 0, fc_ax, 0, rem⟩, ⟨gc0, 0, 0, gc_ax, 0, rem⟩)

private theorem stereo_taylor_scalar {p r D : ℤ} {u ξ : ℝ}
    (hD : 0 < D) (hr : 0 ≤ r) (hpD : |p| + r ≤ D)
    (hξ : |ξ| ≤ 1) (hu : u = ((p : ℝ) + (r : ℝ) * ξ) / (D : ℝ)) :
    let D2 := D * D
    let p2 := p * p
    let den := D2 + p2
    let den2 := den * den
    let fc0 := (2 * p * D * S) / den
    let gc0 := ((D2 - p2) * S) / den
    let fc_ax := (2 * D * (D2 - p2) * r * S) / den2
    let gc_ax := (-4 * p * D2 * r * S) / den2
    let rem := cdiv (2 * (D2 + 2 * iabs p * D - p2) * r * r * S) den2 + 2
    |stereoF u - ((fc0 : ℝ) + (fc_ax : ℝ) * ξ) / (S : ℝ)| ≤ (rem : ℝ) / (S : ℝ) ∧
    |stereoG u - ((gc0 : ℝ) + (gc_ax : ℝ) * ξ) / (S : ℝ)| ≤ (rem : ℝ) / (S : ℝ) := by
  dsimp only
  have hS := S_real_pos
  have hDR : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD
  have hrR : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hp_le_D : |(p : ℝ)| ≤ (D : ℝ) := by
    have : |p| ≤ D := by linarith
    exact_mod_cast this
  have hu_abs : |u| ≤ 1 := by
    rw [hu, abs_div, abs_of_pos hDR, div_le_one hDR]
    have hpDR : |(p : ℝ)| + (r : ℝ) ≤ (D : ℝ) := by exact_mod_cast hpD
    have htri := abs_add_le (p : ℝ) ((r : ℝ) * ξ)
    rw [abs_mul, abs_of_nonneg hrR] at htri
    have hrξ : (r : ℝ) * |ξ| ≤ (r : ℝ) * 1 := mul_le_mul_of_nonneg_left hξ hrR
    linarith only [htri, hrξ, hpDR]
  set den : ℤ := D * D + p * p
  set den2 : ℤ := den * den
  have hden : 0 < den := by dsimp only [den]; nlinarith [mul_self_nonneg p]
  have hden2 : 0 < den2 := mul_pos hden hden
  have hdenR : (0 : ℝ) < (den : ℝ) := Int.cast_pos.mpr hden
  have hden2R : (0 : ℝ) < (den2 : ℝ) := Int.cast_pos.mpr hden2
  have h1u2 : 1 ≤ 1 + u ^ 2 := by linarith [sq_nonneg u]
  have h1u2_pos : 0 < 1 + u ^ 2 := by linarith
  have hp2_le_D2 : (p : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by
    rw [← sq_abs (p : ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) hp_le_D 2
  have hrem_common : (0 : ℝ) ≤ ((D : ℝ) ^ 2 - (p : ℝ) ^ 2) := by linarith only [hp2_le_D2]
  set B : ℝ := 2 * ((D : ℝ) ^ 2 + 2 * |(p : ℝ)| * (D : ℝ) - (p : ℝ) ^ 2) * (r : ℝ) ^ 2 / (den2 : ℝ)
  have hB_le : B ≤ ((cdiv (2 * (D * D + 2 * iabs p * D - p * p) * r * r * S) den2 : ℤ) : ℝ) / (S : ℝ) := by
    have h1 : B = (((2 * (D * D + 2 * iabs p * D - p * p) * r * r * S : ℤ) : ℝ) / (den2 : ℝ)) / (S : ℝ) := by
      simp only [B, iabs_eq]; push_cast; field_simp [hS.ne', hden2R.ne']
    rw [h1]
    exact div_le_div_of_nonneg_right (le_cdiv _ _ hden2) hS.le
  -- Remainder for stereoF:
  have hf_id : stereoF u - (2 * (p : ℝ) * (D : ℝ) / (den : ℝ) +
      2 * (D : ℝ) * ((D : ℝ) ^ 2 - (p : ℝ) ^ 2) * (r : ℝ) / (den2 : ℝ) * ξ) =
      2 * (r : ℝ) ^ 2 * ξ ^ 2 * (u * ((p : ℝ) ^ 2 - (D : ℝ) ^ 2) - 2 * (p : ℝ) * (D : ℝ)) /
        ((1 + u ^ 2) * (den2 : ℝ)) := by
    unfold stereoF
    have hd_cast : (den : ℝ) = (D : ℝ) ^ 2 + (p : ℝ) ^ 2 := by simp only [den]; push_cast; ring
    have hd2_cast : (den2 : ℝ) = ((D : ℝ) ^ 2 + (p : ℝ) ^ 2) ^ 2 := by simp only [den2, den]; push_cast; ring
    have hden_p : (D : ℝ) ^ 2 + (p : ℝ) ^ 2 ≠ 0 := by positivity
    have h1u2_ne : 1 + (((p : ℝ) + (r : ℝ) * ξ) / (D : ℝ)) ^ 2 ≠ 0 := by positivity
    rw [hd_cast, hd2_cast, hu]
    field_simp [hDR.ne', hden_p, h1u2_ne]
    ring
  have hf_rem : |stereoF u - (2 * (p : ℝ) * (D : ℝ) / (den : ℝ) +
      2 * (D : ℝ) * ((D : ℝ) ^ 2 - (p : ℝ) ^ 2) * (r : ℝ) / (den2 : ℝ) * ξ)| ≤ B := by
    rw [hf_id, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (sq_nonneg (r : ℝ)), abs_of_nonneg (sq_nonneg ξ),
      abs_of_pos (mul_pos h1u2_pos hden2R)]
    have hξ2 : ξ ^ 2 ≤ 1 := by nlinarith [sq_abs ξ, abs_nonneg ξ]
    have hnumF : |u * ((p : ℝ) ^ 2 - (D : ℝ) ^ 2) - 2 * (p : ℝ) * (D : ℝ)| ≤
        (D : ℝ) ^ 2 + 2 * |(p : ℝ)| * (D : ℝ) - (p : ℝ) ^ 2 := by
      have htri := abs_sub (u * ((p : ℝ) ^ 2 - (D : ℝ) ^ 2)) (2 * (p : ℝ) * (D : ℝ))
      rw [abs_mul, abs_sub_comm ((p : ℝ) ^ 2) ((D : ℝ) ^ 2), abs_of_nonneg hrem_common,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hDR] at htri
      have hu_mul : |u| * ((D : ℝ) ^ 2 - (p : ℝ) ^ 2) ≤ 1 * ((D : ℝ) ^ 2 - (p : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hu_abs hrem_common
      linarith only [htri, hu_mul]
    have hnum_all : 2 * (r : ℝ) ^ 2 * ξ ^ 2 * |u * ((p : ℝ) ^ 2 - (D : ℝ) ^ 2) - 2 * (p : ℝ) * (D : ℝ)| ≤
        2 * ((D : ℝ) ^ 2 + 2 * |(p : ℝ)| * (D : ℝ) - (p : ℝ) ^ 2) * (r : ℝ) ^ 2 := by
      have h1 : ξ ^ 2 * |u * ((p : ℝ) ^ 2 - (D : ℝ) ^ 2) - 2 * (p : ℝ) * (D : ℝ)| ≤
          1 * ((D : ℝ) ^ 2 + 2 * |(p : ℝ)| * (D : ℝ) - (p : ℝ) ^ 2) :=
        mul_le_mul hξ2 hnumF (abs_nonneg _) zero_le_one
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ) ^ 2)
      linarith
    have hden_ge : (den2 : ℝ) ≤ (1 + u ^ 2) * (den2 : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right h1u2 hden2R.le
    exact (div_le_div_of_nonneg_right hnum_all (by positivity)).trans
      (div_le_div_of_nonneg_left (le_trans (by positivity) hnum_all) hden2R hden_ge)
  -- Remainder for stereoG:
  have hg_id : stereoG u - (((D : ℝ) ^ 2 - (p : ℝ) ^ 2) / (den : ℝ) +
      (-4 * (p : ℝ) * (D : ℝ) ^ 2 * (r : ℝ)) / (den2 : ℝ) * ξ) =
      2 * (r : ℝ) ^ 2 * ξ ^ 2 * (2 * (p : ℝ) * (D : ℝ) * u + ((p : ℝ) ^ 2 - (D : ℝ) ^ 2)) /
        ((1 + u ^ 2) * (den2 : ℝ)) := by
    unfold stereoG
    have hd_cast : (den : ℝ) = (D : ℝ) ^ 2 + (p : ℝ) ^ 2 := by simp only [den]; push_cast; ring
    have hd2_cast : (den2 : ℝ) = ((D : ℝ) ^ 2 + (p : ℝ) ^ 2) ^ 2 := by simp only [den2, den]; push_cast; ring
    have hden_p : (D : ℝ) ^ 2 + (p : ℝ) ^ 2 ≠ 0 := by positivity
    have h1u2_ne : 1 + (((p : ℝ) + (r : ℝ) * ξ) / (D : ℝ)) ^ 2 ≠ 0 := by positivity
    rw [hd_cast, hd2_cast, hu]
    field_simp [hDR.ne', hden_p, h1u2_ne]
    ring
  have hg_rem : |stereoG u - (((D : ℝ) ^ 2 - (p : ℝ) ^ 2) / (den : ℝ) +
      (-4 * (p : ℝ) * (D : ℝ) ^ 2 * (r : ℝ)) / (den2 : ℝ) * ξ)| ≤ B := by
    rw [hg_id, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (sq_nonneg (r : ℝ)), abs_of_nonneg (sq_nonneg ξ),
      abs_of_pos (mul_pos h1u2_pos hden2R)]
    have hξ2 : ξ ^ 2 ≤ 1 := by nlinarith [sq_abs ξ, abs_nonneg ξ]
    have hnumG : |2 * (p : ℝ) * (D : ℝ) * u + ((p : ℝ) ^ 2 - (D : ℝ) ^ 2)| ≤
        (D : ℝ) ^ 2 + 2 * |(p : ℝ)| * (D : ℝ) - (p : ℝ) ^ 2 := by
      have htri := abs_add_le (2 * (p : ℝ) * (D : ℝ) * u) ((p : ℝ) ^ 2 - (D : ℝ) ^ 2)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hDR,
        abs_sub_comm ((p : ℝ) ^ 2) ((D : ℝ) ^ 2), abs_of_nonneg hrem_common] at htri
      have hu_mul : 2 * |(p : ℝ)| * (D : ℝ) * |u| ≤ 2 * |(p : ℝ)| * (D : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hu_abs (by positivity)
      linarith only [htri, hu_mul]
    have hnum_all : 2 * (r : ℝ) ^ 2 * ξ ^ 2 * |2 * (p : ℝ) * (D : ℝ) * u + ((p : ℝ) ^ 2 - (D : ℝ) ^ 2)| ≤
        2 * ((D : ℝ) ^ 2 + 2 * |(p : ℝ)| * (D : ℝ) - (p : ℝ) ^ 2) * (r : ℝ) ^ 2 := by
      have h1 : ξ ^ 2 * |2 * (p : ℝ) * (D : ℝ) * u + ((p : ℝ) ^ 2 - (D : ℝ) ^ 2)| ≤
          1 * ((D : ℝ) ^ 2 + 2 * |(p : ℝ)| * (D : ℝ) - (p : ℝ) ^ 2) :=
        mul_le_mul hξ2 hnumG (abs_nonneg _) zero_le_one
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ) ^ 2)
      linarith
    have hden_ge : (den2 : ℝ) ≤ (1 + u ^ 2) * (den2 : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right h1u2 hden2R.le
    exact (div_le_div_of_nonneg_right hnum_all (by positivity)).trans
      (div_le_div_of_nonneg_left (le_trans (by positivity) hnum_all) hden2R hden_ge)
  -- Floor truncation bounds (2 / S):
  set fc0 : ℤ := (2 * p * D * S) / den
  set gc0 : ℤ := ((D * D - p * p) * S) / den
  set fc_ax : ℤ := (2 * D * (D * D - p * p) * r * S) / den2
  set gc_ax : ℤ := (-4 * p * (D * D) * r * S) / den2
  have e_fc0 : |(fc0 : ℝ) - ((2 * p * D * S : ℤ) : ℝ) / (den : ℝ)| ≤ 1 := abs_ediv_le_one _ _ hden
  have e_gc0 : |(gc0 : ℝ) - (((D * D - p * p) * S : ℤ) : ℝ) / (den : ℝ)| ≤ 1 := abs_ediv_le_one _ _ hden
  have e_fc1 : |(fc_ax : ℝ) - ((2 * D * (D * D - p * p) * r * S : ℤ) : ℝ) / (den2 : ℝ)| ≤ 1 := abs_ediv_le_one _ _ hden2
  have e_gc1 : |(gc_ax : ℝ) - ((-4 * p * (D * D) * r * S : ℤ) : ℝ) / (den2 : ℝ)| ≤ 1 := abs_ediv_le_one _ _ hden2
  have hcombine : ∀ {val l0 l1 : ℝ} {q0 q1 : ℤ},
      |val - (l0 + l1 * ξ)| ≤ B →
      |(q0 : ℝ) - l0 * (S : ℝ)| ≤ 1 →
      |(q1 : ℝ) - l1 * (S : ℝ)| ≤ 1 →
      |val - ((q0 : ℝ) + (q1 : ℝ) * ξ) / (S : ℝ)| ≤
        (((cdiv (2 * (D * D + 2 * iabs p * D - p * p) * r * r * S) den2 + 2 : ℤ) : ℝ)) / (S : ℝ) := by
    intro val l0 l1 q0 q1 hv hq0 hq1
    have hsplit : val - ((q0 : ℝ) + (q1 : ℝ) * ξ) / (S : ℝ) =
        (val - (l0 + l1 * ξ)) - (((q0 : ℝ) - l0 * (S : ℝ)) + ((q1 : ℝ) - l1 * (S : ℝ)) * ξ) / (S : ℝ) := by
      field_simp [hS.ne']; ring
    rw [hsplit]
    have hm1 : |((q1 : ℝ) - l1 * (S : ℝ)) * ξ| ≤ 1 := by
      rw [abs_mul]; calc _ ≤ 1 * 1 := mul_le_mul hq1 hξ (abs_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    have h2s : |(((q0 : ℝ) - l0 * (S : ℝ)) + ((q1 : ℝ) - l1 * (S : ℝ)) * ξ) / (S : ℝ)| ≤ 2 / (S : ℝ) := by
      rw [abs_div, abs_of_pos hS]
      exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (by linarith only [hq0, hm1])) hS.le
    have herr : (((cdiv (2 * (D * D + 2 * iabs p * D - p * p) * r * r * S) den2 + 2 : ℤ) : ℝ)) / (S : ℝ) =
        ((cdiv (2 * (D * D + 2 * iabs p * D - p * p) * r * r * S) den2 : ℤ) : ℝ) / (S : ℝ) + 2 / (S : ℝ) := by
      push_cast; ring
    rw [herr]
    have htri := abs_sub (val - (l0 + l1 * ξ))
      ((((q0 : ℝ) - l0 * (S : ℝ)) + ((q1 : ℝ) - l1 * (S : ℝ)) * ξ) / (S : ℝ))
    linarith only [htri, hv, hB_le, h2s]
  constructor
  · refine hcombine hf_rem ?_ ?_
    · convert e_fc0 using 2; push_cast; ring
    · convert e_fc1 using 2; push_cast; ring
  · refine hcombine hg_rem ?_ ?_
    · convert e_gc0 using 2; push_cast; ring
    · convert e_gc1 using 2; push_cast; ring

theorem exists_box_coord {p r D : ℤ} {u : ℝ}
    (hD : 0 < D) (hr : 0 ≤ r)
    (hL : ((p - r : ℤ) : ℝ) / (D : ℝ) ≤ u) (hR : u ≤ ((p + r : ℤ) : ℝ) / (D : ℝ)) :
    ∃ ξ : ℝ, |ξ| ≤ 1 ∧ u = ((p : ℝ) + (r : ℝ) * ξ) / (D : ℝ) := by
  have hDR : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD
  by_cases hr0 : r = 0
  · subst hr0; simp at hL hR
    exact ⟨0, by norm_num, by simp [le_antisymm hR hL]⟩
  · have hrp : (0 : ℝ) < (r : ℝ) := Int.cast_pos.mpr (lt_of_le_of_ne hr (Ne.symm hr0))
    refine ⟨((D : ℝ) * u - (p : ℝ)) / (r : ℝ), ?_, ?_⟩
    · rw [abs_div, abs_of_pos hrp, div_le_one hrp, abs_le]
      have h1 := (div_le_iff₀ hDR).mp hL
      have h2 := (le_div_iff₀ hDR).mp hR
      push_cast at h1 h2
      constructor <;> linarith
    · field_simp [hDR.ne', hrp.ne']; ring

theorem mem_stereoFgA4_1 {p r D : ℤ} {u ξ1 ξ2 ξ3 ξ4 : ℝ}
    (hD : 0 < D) (hr : 0 ≤ r) (hpD : |p| + r ≤ D) (hξ : |ξ1| ≤ 1)
    (hu : u = ((p : ℝ) + (r : ℝ) * ξ1) / (D : ℝ)) :
    (stereoFgA4 p r D 1).1.Mem ξ1 ξ2 ξ3 ξ4 (stereoF u) ∧
    (stereoFgA4 p r D 1).2.Mem ξ1 ξ2 ξ3 ξ4 (stereoG u) := by
  have ⟨hf, hg⟩ := stereo_taylor_scalar hD hr hpD hξ hu
  simp only [stereoFgA4, bindZ_eq, beq_self_eq_true, ↓reduceIte, IAff4.Mem, IAff4.lin,
    Int.cast_zero, zero_mul, add_zero]
  exact ⟨hf, hg⟩

theorem mem_stereoFgA4_2 {p r D : ℤ} {u ξ1 ξ2 ξ3 ξ4 : ℝ}
    (hD : 0 < D) (hr : 0 ≤ r) (hpD : |p| + r ≤ D) (hξ : |ξ2| ≤ 1)
    (hu : u = ((p : ℝ) + (r : ℝ) * ξ2) / (D : ℝ)) :
    (stereoFgA4 p r D 2).1.Mem ξ1 ξ2 ξ3 ξ4 (stereoF u) ∧
    (stereoFgA4 p r D 2).2.Mem ξ1 ξ2 ξ3 ξ4 (stereoG u) := by
  have ⟨hf, hg⟩ := stereo_taylor_scalar hD hr hpD hξ hu
  have h21 : ((2 : Nat) == 1) = false := rfl
  have h22 : ((2 : Nat) == 2) = true := rfl
  simp only [stereoFgA4, bindZ_eq, h21, h22, Bool.false_eq_true, ↓reduceIte, IAff4.Mem, IAff4.lin,
    Int.cast_zero, zero_mul, add_zero]
  exact ⟨hf, hg⟩

theorem mem_stereoFgA4_3 {p r D : ℤ} {u ξ1 ξ2 ξ3 ξ4 : ℝ}
    (hD : 0 < D) (hr : 0 ≤ r) (hpD : |p| + r ≤ D) (hξ : |ξ3| ≤ 1)
    (hu : u = ((p : ℝ) + (r : ℝ) * ξ3) / (D : ℝ)) :
    (stereoFgA4 p r D 3).1.Mem ξ1 ξ2 ξ3 ξ4 (stereoF u) ∧
    (stereoFgA4 p r D 3).2.Mem ξ1 ξ2 ξ3 ξ4 (stereoG u) := by
  have ⟨hf, hg⟩ := stereo_taylor_scalar hD hr hpD hξ hu
  have h31 : ((3 : Nat) == 1) = false := rfl
  have h32 : ((3 : Nat) == 2) = false := rfl
  simp only [stereoFgA4, bindZ_eq, h31, h32, Bool.false_eq_true, ↓reduceIte, IAff4.Mem, IAff4.lin,
    Int.cast_zero, zero_mul, add_zero]
  exact ⟨hf, hg⟩

/-! ### 4. Step context `R3Ctx`, balanced tangent lookup tree `TangTree`, and `mkR3Ctx_sound` -/

structure Vec5 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α
  deriving DecidableEq, Repr

def Vec5.get {α : Type} (v : Vec5 α) (k : Count 4) : α :=
  match k with
  | ⟨0, _⟩ => v.v0
  | ⟨1, _⟩ => v.v1
  | ⟨2, _⟩ => v.v2
  | ⟨3, _⟩ => v.v3
  | ⟨4, _⟩ => v.v4

def Vec5.map {α β : Type} (f : α → β) (v : Vec5 α) : Vec5 β :=
  ⟨f v.v0, f v.v1, f v.v2, f v.v3, f v.v4⟩

def bindVec5A {α : Type} (v : Vec5 IAff) (k : Vec5 IAff → α) : α :=
  bindA v.v0 fun a0 => bindA v.v1 fun a1 => bindA v.v2 fun a2 =>
  bindA v.v3 fun a3 => bindA v.v4 fun a4 => k ⟨a0, a1, a2, a3, a4⟩

@[simp] theorem bindVec5A_eq {α : Type} (v : Vec5 IAff) (k : Vec5 IAff → α) :
    bindVec5A v k = k v := by
  rcases v with ⟨a0, a1, a2, a3, a4⟩; simp [bindVec5A]

def bindVec5A4 {α : Type} (v : Vec5 IAff4) (k : Vec5 IAff4 → α) : α :=
  bindA4 v.v0 fun a0 => bindA4 v.v1 fun a1 => bindA4 v.v2 fun a2 =>
  bindA4 v.v3 fun a3 => bindA4 v.v4 fun a4 => k ⟨a0, a1, a2, a3, a4⟩

@[simp] theorem bindVec5A4_eq {α : Type} (v : Vec5 IAff4) (k : Vec5 IAff4 → α) :
    bindVec5A4 v k = k v := by
  rcases v with ⟨a0, a1, a2, a3, a4⟩; simp [bindVec5A4]

def liftVec5B (v : Vec5 IAff) : Vec5 IAff4 :=
  bindVec5A4 ⟨liftB v.v0, liftB v.v1, liftB v.v2, liftB v.v3, liftB v.v4⟩ id

def toIvA (a : IAff) : ℤ × ℤ :=
  bindIv (a.lo, a.hi) id

theorem toIvA_mem {a : IAff} {tb x : ℝ} (ht0 : 0 ≤ tb) (ht1 : tb ≤ 1) (ha : a.Mem tb x) :
    IvMem (toIvA a) x := by
  unfold toIvA IvMem; simp only [bindIv_eq, id_eq]
  exact ⟨IAff.lo_le ht0 ht1 ha, ia_hi_ge ht0 ht1 ha⟩

structure TangEntry where
  m : ℤ
  tbIv : ℤ × ℤ
  dabIv : ℤ × ℤ
  tb4 : IAff4
  dab4 : IAff4
  deriving DecidableEq, Repr

def TangEntry.Valid (v : Param) (ξ4 : ℝ) (e : TangEntry) : Prop :=
  let s := (1 - v.b) / v.b
  let tb := (1 + s) / 2 * Real.exp ((e.m : ℝ) * (s - 2) / 40)
  let dab := (1 + s) * (((Real.exp ((e.m : ℝ) * s / 40) - 1) / s) * (1 - s / 2) +
    (Real.exp ((e.m : ℝ) * (s - 2) / 40) - 1) / 2)
  IvMem e.tbIv tb ∧ IvMem e.dabIv dab ∧
  (∀ ξ1 ξ2 ξ3 : ℝ, e.tb4.Mem ξ1 ξ2 ξ3 ξ4 tb) ∧
  (∀ ξ1 ξ2 ξ3 : ℝ, e.dab4.Mem ξ1 ξ2 ξ3 ξ4 dab)

inductive TangTree where
  | leaf (e : TangEntry)
  | node (split : ℤ) (left right : TangTree)
  deriving DecidableEq, Repr

def TangTree.AllValid (v : Param) (ξ4 : ℝ) : TangTree → Prop
  | .leaf e => e.Valid v ξ4
  | .node _ l r => l.AllValid v ξ4 ∧ r.AllValid v ξ4

def TangTree.lookup : TangTree → ℤ → TangEntry
  | .leaf e, _ => e
  | .node sp l r, m => if m ≤ sp then l.lookup m else r.lookup m

theorem TangTree.lookup_valid {v : Param} {ξ4 : ℝ} {tr : TangTree}
    (h : tr.AllValid v ξ4) (m : ℤ) : (tr.lookup m).Valid v ξ4 := by
  induction tr with
  | leaf e => exact h
  | node sp l r ihl ihr =>
    unfold TangTree.lookup
    split_ifs <;> [exact ihl h.1; exact ihr h.2]

def mkTangEntry (sA one_plus_s one_minus_hs : IAff) (m : ℤ) : Option TangEntry :=
  bindZ m fun m =>
  bindA (scaleA sA m 40) fun arg_s2 =>
  bindA (scaleA (subA sA (IAff.const 2)) m 40) fun arg_sm1 =>
  match expA arg_sm1 with
  | none => none
  | some rsm1 =>
    bindA (scaleA (mulA one_plus_s rsm1) 1 2) fun tbA =>
    let rs2_opt : Option IAff :=
      if m == 0 then some (IAff.const 0)
      else if 0 < m then
        match expm1DivNonnegA arg_s2 with
        | none => none
        | some q => some (scaleA q m 40)
      else
        bindA (scaleA sA (-m) 40) fun pos_arg =>
        match expA arg_s2, expm1DivNonnegA pos_arg with
        | some es, some q => some (negA (mulA es (scaleA q (-m) 40)))
        | _, _ => none
    match rs2_opt with
    | none => none
    | some rs2m1_s =>
      bindA (mulA one_plus_s
        (addA (mulA rs2m1_s one_minus_hs)
          (scaleA (subA rsm1 (IAff.const 1)) 1 2))) fun dabA =>
      bindIv (toIvA tbA) fun tbIv =>
      bindIv (toIvA dabA) fun dabIv =>
      bindA4 (liftB tbA) fun tb4 =>
      bindA4 (liftB dabA) fun dab4 =>
      some ⟨m, tbIv, dabIv, tb4, dab4⟩

theorem mkTangEntry_sound {sA one_plus_s one_minus_hs : IAff} {m : ℤ} {e : TangEntry}
    {v : Param} {tb : ℝ} (hb_lt : v.b < 1) (ht0 : 0 ≤ tb) (ht1 : tb ≤ 1)
    (hsA : sA.Mem tb ((1 - v.b) / v.b))
    (hops : one_plus_s.Mem tb (1 + (1 - v.b) / v.b))
    (homh : one_minus_hs.Mem tb (1 - ((1 - v.b) / v.b) * (1 / 2)))
    (hok : mkTangEntry sA one_plus_s one_minus_hs m = some e) :
    e.Valid v (2 * tb - 1) := by
  set s := (1 - v.b) / v.b
  have hs0 : 0 < s := div_pos (by linarith) v.hb0
  unfold mkTangEntry at hok
  simp only [bindZ_eq, bindA_eq, bindIv_eq, bindA4_eq] at hok
  set arg_s2 := scaleA sA m 40
  set arg_sm1 := scaleA (subA sA (IAff.const 2)) m 40
  have harg_s2 : arg_s2.Mem tb (s * ((m : ℝ) / 40)) := by
    simpa [arg_s2] using mem_scaleA ht0 ht1 (by norm_num : (0 : ℤ) < 40) hsA
  have harg_sm1 : arg_sm1.Mem tb ((s - 2) * ((m : ℝ) / 40)) := by
    simpa [arg_sm1] using mem_scaleA ht0 ht1 (by norm_num : (0 : ℤ) < 40)
      (mem_subA hsA (IAff.mem_const 2 tb))
  cases hexp_sm1 : expA arg_sm1 with
  | none => simp [hexp_sm1] at hok
  | some rsm1 =>
    simp only [hexp_sm1] at hok
    have hrsm1 : rsm1.Mem tb (Real.exp ((m : ℝ) * (s - 2) / 40)) := by
      have := mem_expA ht0 ht1 harg_sm1 hexp_sm1
      simpa [show (s - 2) * ((m : ℝ) / 40) = (m : ℝ) * (s - 2) / 40 by ring] using this
    set tbA := scaleA (mulA one_plus_s rsm1) 1 2
    have htbA : tbA.Mem tb ((1 + s) / 2 * Real.exp ((m : ℝ) * (s - 2) / 40)) := by
      dsimp only [tbA]
      convert mem_scaleA (num := 1) (den := 2) ht0 ht1 (by norm_num) (mem_mulA ht0 ht1 hops hrsm1) using 1
      norm_num; ring
    have hrs2_sound : ∃ rs2m1_s : IAff,
        rs2m1_s.Mem tb ((Real.exp ((m : ℝ) * s / 40) - 1) / s) ∧
        (let dabA := mulA one_plus_s
            (addA (mulA rs2m1_s one_minus_hs) (scaleA (subA rsm1 (IAff.const 1)) 1 2))
         some (TangEntry.mk m (toIvA tbA) (toIvA dabA) (liftB tbA) (liftB dabA)) = some e) := by
      by_cases hm0 : m = 0
      · subst hm0; simp at hok
        refine ⟨IAff.const 0, ?_, by simp [hok]⟩
        simpa using IAff.mem_const 0 tb
      · have hm_beq : (m == 0) = false := beq_false_of_ne hm0
        simp only [hm_beq, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases hmp : 0 < m
        · simp only [hmp, ↓reduceIte] at hok
          cases hq : expm1DivNonnegA arg_s2 with
          | none => rw [hq] at hok; nomatch hok
          | some q =>
            rw [hq] at hok
            have hmR : (0 : ℝ) < (m : ℝ) := Int.cast_pos.mpr hmp
            have hz0 : 0 < s * ((m : ℝ) / 40) := by positivity
            have hq_mem := mem_expm1DivNonnegA ht0 ht1 hz0 harg_s2 hq
            have hsc := mem_scaleA (num := m) (den := 40) ht0 ht1 (by norm_num) hq_mem
            refine ⟨scaleA q m 40, ?_, hok⟩
            convert hsc using 1
            have hne : (m : ℝ) ≠ 0 := hmR.ne'
            field_simp [hs0.ne', hne]; ring
        · simp only [hmp, ↓reduceIte] at hok
          have hmn : 0 < -m := by omega
          have hmnR : (0 : ℝ) < ((-m : ℤ) : ℝ) := Int.cast_pos.mpr hmn
          set pos_arg := scaleA sA (-m) 40
          have hpos_arg : pos_arg.Mem tb (s * (((-m : ℤ) : ℝ) / 40)) :=
            mem_scaleA (num := -m) (den := 40) ht0 ht1 (by norm_num) hsA
          cases hes : expA arg_s2 with
          | none => rw [hes] at hok; nomatch hok
          | some es =>
            cases hq : expm1DivNonnegA pos_arg with
            | none => rw [hes, hq] at hok; nomatch hok
            | some q =>
              rw [hes, hq] at hok
              have hes_mem := mem_expA ht0 ht1 harg_s2 hes
              have hz0 : 0 < s * (((-m : ℤ) : ℝ) / 40) := by positivity
              have hq_mem := mem_expm1DivNonnegA ht0 ht1 hz0 hpos_arg hq
              have hsc := mem_scaleA (num := -m) (den := 40) ht0 ht1 (by norm_num) hq_mem
              have hneg_mem := mem_negA (mem_mulA ht0 ht1 hes_mem hsc)
              refine ⟨negA (mulA es (scaleA q (-m) 40)), ?_, hok⟩
              convert hneg_mem using 1
              push_cast at *
              have he1 : s * ((m : ℝ) / 40) = (m : ℝ) * s / 40 := by ring
              have he2 : s * (-(m : ℝ) / 40) = -((m : ℝ) * s / 40) := by ring
              rw [he1, he2]
              have hexp_inv : Real.exp ((m : ℝ) * s / 40) * Real.exp (-((m : ℝ) * s / 40)) = 1 := by
                rw [← Real.exp_add]; simp
              have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
              field_simp [hs0.ne', hm_ne]
              linear_combination hexp_inv
    rcases hrs2_sound with ⟨rs2m1_s, hrs2_mem, he_eq⟩
    injection he_eq with he_eq'; subst he_eq'
    set dabA := mulA one_plus_s
      (addA (mulA rs2m1_s one_minus_hs) (scaleA (subA rsm1 (IAff.const 1)) 1 2))
    have hdabA : dabA.Mem tb
        ((1 + s) * (((Real.exp ((m : ℝ) * s / 40) - 1) / s) * (1 - s / 2) +
          (Real.exp ((m : ℝ) * (s - 2) / 40) - 1) / 2)) := by
      have homh' : one_minus_hs.Mem tb (1 - s / 2) := by
        convert homh using 2; dsimp only [s]; ring
      have hr_sub : (scaleA (subA rsm1 (IAff.const 1)) 1 2).Mem tb
          ((Real.exp ((m : ℝ) * (s - 2) / 40) - 1) / 2) := by
        have h1c : (IAff.const 1).Mem tb 1 := by simpa using IAff.mem_const 1 tb
        convert mem_scaleA (num := 1) (den := 2) ht0 ht1 (by norm_num) (mem_subA hrsm1 h1c) using 1
        norm_num; ring
      exact mem_mulA ht0 ht1 hops (mem_addA (mem_mulA ht0 ht1 hrs2_mem homh') hr_sub)
    unfold TangEntry.Valid; dsimp only
    exact ⟨toIvA_mem ht0 ht1 htbA, toIvA_mem ht0 ht1 hdabA,
      fun ξ1 ξ2 ξ3 ↦ mem_liftB ht0 ht1 htbA ξ1 ξ2 ξ3,
      fun ξ1 ξ2 ξ3 ↦ mem_liftB ht0 ht1 hdabA ξ1 ξ2 ξ3⟩

def buildTangTree (sA one_plus_s one_minus_hs : IAff) : Nat → ℤ → Nat → Option TangTree
  | 0, mL, _ =>
    match mkTangEntry sA one_plus_s one_minus_hs mL with
    | some e => some (.leaf e)
    | none => none
  | fuel + 1, mL, count =>
    if count ≤ 1 then
      match mkTangEntry sA one_plus_s one_minus_hs mL with
      | some e => some (.leaf e)
      | none => none
    else
      let half := count / 2
      bindZ (mL + (half : ℤ) - 1) fun sp =>
      match buildTangTree sA one_plus_s one_minus_hs fuel mL half,
            buildTangTree sA one_plus_s one_minus_hs fuel (mL + (half : ℤ)) (count - half) with
      | some l, some r => some (.node sp l r)
      | _, _ => none

theorem buildTangTree_sound {sA one_plus_s one_minus_hs : IAff}
    {fuel : Nat} {mL : ℤ} {count : Nat} {tr : TangTree}
    {v : Param} {tb : ℝ} (hb_lt : v.b < 1) (ht0 : 0 ≤ tb) (ht1 : tb ≤ 1)
    (hsA : sA.Mem tb ((1 - v.b) / v.b))
    (hops : one_plus_s.Mem tb (1 + (1 - v.b) / v.b))
    (homh : one_minus_hs.Mem tb (1 - ((1 - v.b) / v.b) * (1 / 2)))
    (hok : buildTangTree sA one_plus_s one_minus_hs fuel mL count = some tr) :
    tr.AllValid v (2 * tb - 1) := by
  induction fuel generalizing mL count tr with
  | zero =>
    unfold buildTangTree at hok
    cases h : mkTangEntry sA one_plus_s one_minus_hs mL with
    | none => simp [h] at hok
    | some e =>
      simp only [h] at hok; injection hok with htr; subst htr
      exact mkTangEntry_sound hb_lt ht0 ht1 hsA hops homh h
  | succ fuel ih =>
    unfold buildTangTree at hok
    split_ifs at hok with hc1
    · cases h : mkTangEntry sA one_plus_s one_minus_hs mL with
      | none => simp [h] at hok
      | some e =>
        simp only [h] at hok; injection hok with htr; subst htr
        exact mkTangEntry_sound hb_lt ht0 ht1 hsA hops homh h
    · rw [bindZ_eq] at hok
      let half := count / 2
      cases hl : buildTangTree sA one_plus_s one_minus_hs fuel mL half with
      | none => rw [hl] at hok; nomatch hok
      | some l =>
        cases hr : buildTangTree sA one_plus_s one_minus_hs fuel (mL + (half : ℤ)) (count - half) with
        | none => rw [hl, hr] at hok; nomatch hok
        | some r =>
          rw [hl, hr] at hok; injection hok with htr; subst htr
          exact ⟨ih hl, ih hr⟩

/-- Untrusted integer threshold binary tree for `m = round(20 * ln(arg² / S)) ∈ [-45..60]`. -/
inductive ThreshTree where
  | leaf (m : ℤ)
  | node (thresh : ℤ) (left right : ThreshTree)
  deriving DecidableEq, Repr

def buildThreshTree : Nat → ℤ → Nat → ThreshTree
  | 0, mL, _ => .leaf mL
  | fuel + 1, mL, count =>
    if count ≤ 1 then .leaf mL
    else
      let half := count / 2
      bindZ (mL + (half : ℤ) - 1) fun sp =>
      bindZ (expIvScalar (((2 * sp + 1) * S) / 40)).1 fun th =>
      .node th (buildThreshTree fuel mL half)
        (buildThreshTree fuel (mL + (half : ℤ)) (count - half))

def ThreshTree.lookup : ThreshTree → ℤ → ℤ
  | .leaf m, _ => m
  | .node th l r, x => if x ≤ th then l.lookup x else r.lookup x

def pickM (tr : ThreshTree) (arg2 loM : ℤ) : ℤ :=
  max loM (tr.lookup arg2)

structure R3Ctx where
  N00_lo : ℤ
  N00_4 : IAff4
  N01_4 : IAff4
  N11_4 : IAff4
  N22_4 : IAff4
  N23_4 : IAff4
  N33_4 : IAff4
  wt4 : Vec5 IAff4
  wh1_4 : Vec5 IAff4
  h1_4 : Vec5 IAff4
  h2_4 : Vec5 IAff4
  h3_4 : Vec5 IAff4
  h4_4 : Vec5 IAff4
  inv_g4 : Vec5 IAff4
  inv_g2_4 : Vec5 IAff4
  sig1_4 : IAff4
  sig1_2_4 : IAff4
  sig1_3_4 : IAff4
  sig1_4_4 : IAff4
  tang : TangTree
  thresh : ThreshTree
  N01_iv : ℤ × ℤ
  G00_iv : ℤ × ℤ
  G01_iv : ℤ × ℤ
  sig1_iv : ℤ × ℤ
  wt_hi : Vec5 ℤ
  inv_g_hi : Vec5 ℤ
  h2_iv : Vec5 (ℤ × ℤ)
  h3_iv : Vec5 (ℤ × ℤ)
  h4_iv : Vec5 (ℤ × ℤ)

def R3Ctx.Valid (v : Param) (ξ4 : ℝ) (ctx : R3Ctx) : Prop :=
  0 ≤ ctx.N00_lo ∧
  (ctx.N00_lo : ℝ) / (S : ℝ) ≤ N00 v ∧
  (∀ ξ1 ξ2 ξ3 : ℝ, ctx.N00_4.Mem ξ1 ξ2 ξ3 ξ4 ((ctx.N00_lo : ℝ) / (S : ℝ))) ∧
  (∀ ξ1 ξ2 ξ3 : ℝ, ctx.N01_4.Mem ξ1 ξ2 ξ3 ξ4 (N01 v)) ∧
  (∀ ξ1 ξ2 ξ3 : ℝ, ctx.N11_4.Mem ξ1 ξ2 ξ3 ξ4 (N11 v)) ∧
  (∀ ξ1 ξ2 ξ3 : ℝ, ctx.N22_4.Mem ξ1 ξ2 ξ3 ξ4 (N22 v)) ∧
  (∀ ξ1 ξ2 ξ3 : ℝ, ctx.N23_4.Mem ξ1 ξ2 ξ3 ξ4 (N23 v)) ∧
  (∀ ξ1 ξ2 ξ3 : ℝ, ctx.N33_4.Mem ξ1 ξ2 ξ3 ξ4 (N33 v)) ∧
  (∀ (k : Count 4) (ξ1 ξ2 ξ3 : ℝ), (ctx.wt4.get k).Mem ξ1 ξ2 ξ3 ξ4 (wtR3 v k)) ∧
  (∀ (k : Count 4) (ξ1 ξ2 ξ3 : ℝ), (ctx.wh1_4.get k).Mem ξ1 ξ2 ξ3 ξ4 (wtR3 v k * h1 v k)) ∧
  (∀ (k : Count 4) (ξ1 ξ2 ξ3 : ℝ), (ctx.h1_4.get k).Mem ξ1 ξ2 ξ3 ξ4 (h1 v k)) ∧
  (∀ (k : Count 4) (ξ1 ξ2 ξ3 : ℝ), (ctx.h2_4.get k).Mem ξ1 ξ2 ξ3 ξ4 (h2 v k)) ∧
  (∀ (k : Count 4) (ξ1 ξ2 ξ3 : ℝ), (ctx.h3_4.get k).Mem ξ1 ξ2 ξ3 ξ4 (h3 v k)) ∧
  (∀ (k : Count 4) (ξ1 ξ2 ξ3 : ℝ), (ctx.h4_4.get k).Mem ξ1 ξ2 ξ3 ξ4 (h4 v k)) ∧
  (∀ (k : Count 4) (ξ1 ξ2 ξ3 : ℝ), (ctx.inv_g4.get k).Mem ξ1 ξ2 ξ3 ξ4 ((v.g k)⁻¹)) ∧
  (∀ (k : Count 4) (ξ1 ξ2 ξ3 : ℝ), (ctx.inv_g2_4.get k).Mem ξ1 ξ2 ξ3 ξ4 (((v.g k)⁻¹) ^ 2)) ∧
  (∀ ξ1 ξ2 ξ3 : ℝ, ctx.sig1_4.Mem ξ1 ξ2 ξ3 ξ4 (sig1 v)) ∧
  (∀ ξ1 ξ2 ξ3 : ℝ, ctx.sig1_2_4.Mem ξ1 ξ2 ξ3 ξ4 (sig1 v ^ 2)) ∧
  (∀ ξ1 ξ2 ξ3 : ℝ, ctx.sig1_3_4.Mem ξ1 ξ2 ξ3 ξ4 (sig1 v ^ 3)) ∧
  (∀ ξ1 ξ2 ξ3 : ℝ, ctx.sig1_4_4.Mem ξ1 ξ2 ξ3 ξ4 (sig1 v ^ 4)) ∧
  ctx.tang.AllValid v ξ4 ∧
  IvMem ctx.N01_iv (N01 v) ∧
  IvMem ctx.G00_iv (Gmat v (h1 v) (h1 v)) ∧
  IvMem ctx.G01_iv (Gmat v (h1 v) (h2 v)) ∧
  IvMem ctx.sig1_iv (sig1 v) ∧
  (∀ k : Count 4, wtR3 v k ≤ ((ctx.wt_hi.get k : ℤ) : ℝ) / (S : ℝ)) ∧
  (∀ k : Count 4, (v.g k)⁻¹ ≤ ((ctx.inv_g_hi.get k : ℤ) : ℝ) / (S : ℝ)) ∧
  (∀ k : Count 4, IvMem (ctx.h2_iv.get k) (h2 v k)) ∧
  (∀ k : Count 4, IvMem (ctx.h3_iv.get k) (h3 v k)) ∧
  (∀ k : Count 4, IvMem (ctx.h4_iv.get k) (h4 v k))

def dotWtA (wt u w : Vec5 IAff) : IAff :=
  addA (mulA wt.v0 (mulA u.v0 w.v0))
    (addA (mulA wt.v1 (mulA u.v1 w.v1))
      (addA (mulA wt.v2 (mulA u.v2 w.v2))
        (addA (mulA wt.v3 (mulA u.v3 w.v3))
              (mulA wt.v4 (mulA u.v4 w.v4)))))

theorem mem_dotWtA {wt u w : Vec5 IAff} {tb : ℝ} {f1 f2 : Count 4 → ℝ} {v : Param}
    (ht0 : 0 ≤ tb) (ht1 : tb ≤ 1)
    (hwt : ∀ k : Count 4, (wt.get k).Mem tb (wtR3 v k))
    (hu : ∀ k : Count 4, (u.get k).Mem tb (f1 k))
    (hw : ∀ k : Count 4, (w.get k).Mem tb (f2 k)) :
    (dotWtA wt u w).Mem tb (Gmat v f1 f2) := by
  have hm (k : Count 4) : (mulA (wt.get k) (mulA (u.get k) (w.get k))).Mem tb (wtR3 v k * f1 k * f2 k) := by
    simpa [mul_assoc] using mem_mulA ht0 ht1 (hwt k) (mem_mulA ht0 ht1 (hu k) (hw k))
  have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3; have h4 := hm 4
  dsimp only [Vec5.get] at h0 h1 h2 h3 h4
  have hsum := mem_addA h0 (mem_addA h1 (mem_addA h2 (mem_addA h3 h4)))
  unfold dotWtA Gmat
  rw [Fin.sum_univ_five]
  convert hsum using 1
  ring

def mkR3Ctx (kb Db : ℤ) : Option R3Ctx :=
  if Db ≤ 0 || S % Db != 0 || kb ≤ 0 || Db ≤ kb then none
  else
    bindA ⟨(kb * S) / Db, S / Db, 0⟩ fun bA =>
    bindA ⟨((Db - kb) * S) / Db, -(S / Db), 0⟩ fun epsA =>
    if bA.lo ≤ 0 then none
    else
      bindA (divA epsA bA) fun sA =>
      bindA (iaIv LN4_L LN4_R) fun ln4A =>
      bindA (iaIv LN6_L LN6_R) fun ln6A =>
      match expA (mulA bA ln4A), expA (mulA bA ln6A),
            expm1DivNonnegA (mulA epsA ln4A), expm1DivNonnegA (mulA epsA ln6A) with
      | some t1A, some t2A, some q4, some q6 =>
        bindA (mulA (mulA t1A ln4A) q4) fun d1A =>
        bindA (mulA (mulA t2A ln6A) q6) fun d2A =>
        bindA (addA (IAff.const 2) (addA (scaleA t1A 8) (scaleA t2A 6))) fun ZA =>
        if ZA.lo ≤ 0 then none
        else
          bindA (scaleA (invA ZA) 16) fun cA =>
          bindVec5A ⟨cA, mulA cA t1A, mulA cA t2A, mulA cA t1A, cA⟩ fun gA =>
          if gA.v0.lo ≤ 0 || gA.v1.lo ≤ 0 || gA.v2.lo ≤ 0 || gA.v3.lo ≤ 0 || gA.v4.lo ≤ 0 then none
          else
            bindVec5A ⟨invA gA.v0, invA gA.v1, invA gA.v2, invA gA.v3, invA gA.v4⟩ fun inv_gA =>
            bindVec5A ⟨sqA inv_gA.v0, sqA inv_gA.v1, sqA inv_gA.v2, sqA inv_gA.v3, sqA inv_gA.v4⟩ fun inv_g2A =>
            bindVec5A ⟨scaleA inv_gA.v0 1 16, scaleA inv_gA.v1 4 16, scaleA inv_gA.v2 6 16,
              scaleA inv_gA.v3 4 16, scaleA inv_gA.v4 1 16⟩ fun wtA =>
            bindA (scaleA (mulA cA (addA (IAff.const 2) t2A)) 1 3) fun p0A =>
            bindA (scaleA (mulA cA (subA t1A (IAff.const 1))) 16 9) fun p1A =>
            bindA (scaleA (mulA cA (addA (IAff.const 1) (subA (scaleA t2A 2) (scaleA t1A 3)))) 16 3) fun p2A =>
            bindA (sqA t1A) fun t1_2 =>
            bindA (sqA t2A) fun t2_2 =>
            bindA (addA t2_2 t2A) fun t22_t2 =>
            bindA (subA t22_t2 (scaleA t1_2 2)) fun DpolyA =>
            if p0A.lo ≤ 0 || p1A.lo ≤ 0 || p2A.lo ≤ 0 || DpolyA.lo ≤ 0 then none
            else
              bindA (scaleA (mulA (sqA cA) DpolyA) 128 9) fun DA =>
              if DA.lo ≤ 0 then none
              else
                bindA (mulA p0A (mulA p1A p2A)) fun p012A =>
                bindA (sqrtA (divA p012A DA)) fun sig1A =>
                bindA (sqrtA (scaleA DpolyA 2)) fun s2DpA =>
                bindA (sqrtA (scaleA (IAff.const 3) 1 4)) fun sq3_2 =>
                bindA (sqrtA p1A) fun sp1_raw =>
                bindA (sqrtA p2A) fun sp2_raw =>
                bindA (sqrtA p012A) fun sp012 =>
                if sig1A.lo ≤ 0 || s2DpA.lo ≤ 0 || sq3_2.lo ≤ 0 ||
                    sp1_raw.lo ≤ 0 || sp2_raw.lo ≤ 0 || sp012.lo ≤ 0 then none
                else
                  bindVec5A ⟨sig1A, negA sig1A, sig1A, negA sig1A, sig1A⟩ fun h1A =>
                  bindA (divA (scaleA cA 1 6) s2DpA) fun h2_sc =>
                  bindA (subA (subA (scaleA t22_t2 9) (scaleA t1_2 16)) (IAff.const 2)) fun h2_0 =>
                  bindA (addA (subA (scaleA t22_t2 9) (scaleA t1_2 20)) (IAff.const 2)) fun h2_1 =>
                  bindA (subA (subA (scaleA t1_2 32) (scaleA t22_t2 15)) (IAff.const 2)) fun h2_2 =>
                  bindVec5A ⟨mulA h2_sc h2_0, mulA h2_sc h2_1, mulA h2_sc h2_2,
                    mulA h2_sc h2_1, mulA h2_sc h2_0⟩ fun h2A =>
                  bindA (mulA sp1_raw sq3_2) fun sp1 =>
                  bindA (mulA sp2_raw sq3_2) fun sp2 =>
                  bindA (IAff.const 0) fun z0 =>
                  bindVec5A ⟨negA sp1, negA sp1, z0, sp1, sp1⟩ fun h3A =>
                  bindVec5A ⟨sp2, negA sp2, z0, sp2, negA sp2⟩ fun h4A =>
                  bindA (mulA (sqA sig1A)
                    (addA wtA.v0 (addA wtA.v1 (addA wtA.v2 (addA wtA.v3 wtA.v4))))) fun G00 =>
                  bindA (dotWtA wtA h1A h2A) fun G01 =>
                  bindA (dotWtA wtA h2A h2A) fun G11 =>
                  bindA (dotWtA wtA h3A h3A) fun G22 =>
                  bindA (dotWtA wtA h3A h4A) fun G23 =>
                  bindA (dotWtA wtA h4A h4A) fun G33 =>
                  if G00.hi ≥ S then none
                  else
                    bindZ (max 1 sA.hi) fun s_hi =>
                    bindZ (fdiv ((S - G00.hi) * S) s_hi - G00.hi) fun N00_lo =>
                    bindA (scaleA t1A 6) fun t1_6 =>
                    bindA (scaleA t1A 2) fun t1_2d =>
                    bindA (mulA (scaleA (subA t1A (IAff.const 1)) 3)
                      (addA (IAff.const 1) (subA (scaleA t2A 2) (scaleA t1A 3)))) fun rad34 =>
                    bindA (sqrtA rad34) fun srad34 =>
                    bindA (mulA t1A t2A) fun t1t2 =>
                    bindA (mulA t1t2 DpolyA) fun t1t2D =>
                    bindA (scaleA t1t2D 72) fun den22 =>
                    bindA (scaleA t1t2D 2048) fun den12 =>
                    if N00_lo < 0 || t1_6.lo ≤ 0 || t1_2d.lo ≤ 0 || srad34.lo ≤ 0 ||
                        den22.lo ≤ 0 || den12.lo ≤ 0 then none
                    else
                      bindA (divA (mulA bA (mulA d1A (addA t1A (IAff.const 1)))) t1_6) fun M33_s =>
                      bindA (divA (mulA bA (subA (scaleA (mulA d2A (addA t1A (IAff.const 4))) 2)
                        (mulA d1A (addA (scaleA t1A 3) (IAff.const 13))))) t1_2d) fun M44_s =>
                      bindA (negA (divA (mulA bA (mulA d1A srad34)) t1_6)) fun M34_s =>
                      bindA (mulA t2_2 t2A) fun t2_3 =>
                      bindA (addA (scaleA (mulA t1_2 t2A) 16)
                        (addA (scaleA t1_2 192)
                          (subA (subA (scaleA t1A 672) (scaleA (mulA t1A t2_2) 24))
                            (scaleA t1t2 96)))) fun Q22_1a =>
                      bindA (addA Q22_1a
                        (addA (scaleA t2_3 9)
                          (subA (subA (IAff.const 2700) (scaleA t2_2 129)) (scaleA t2A 400)))) fun Q22_1 =>
                      bindA (scaleA (subA (subA (scaleA t2_2 2) t2A) (IAff.const 50)) 36) fun Q22_2 =>
                      bindA (addA (scaleA t1A 4) (addA (scaleA t2A 3) (IAff.const 1))) fun lin431 =>
                      bindA (divA (mulA bA (mulA lin431 (addA (mulA d1A Q22_1) (mulA d2A Q22_2)))) den22) fun M22_s =>
                      bindA (subA (scaleA (mulA d1A (mulA (addA t2A (IAff.const 2)) (subA t2A (IAff.const 1)))) 3)
                        (scaleA (mulA d2A (subA t1_2 (IAff.const 1))) 4)) fun M12_num =>
                      bindA (divA (mulA bA (mulA sp012 (mulA (sqA lin431) M12_num))) den12) fun M12_s =>
                      bindA (subA M12_s G01) fun N01 =>
                      bindA (subA M22_s G11) fun N11 =>
                      bindA (subA M33_s G22) fun N22 =>
                      bindA (subA M34_s G23) fun N23 =>
                      bindA (subA M44_s G33) fun N33 =>
                      bindA (subA (mulA N22 N33) (sqA N23)) fun det34 =>
                      if N11.lo ≤ 0 || N22.lo ≤ 0 || det34.lo ≤ 0 then none
                      else
                        bindA (addA (IAff.const 1) sA) fun one_plus_s =>
                        bindA (subA (IAff.const 1) (scaleA sA 1 2)) fun one_minus_hs =>
                        (buildTangTree sA one_plus_s one_minus_hs 8 (-45) 106).bind fun tang =>
                          bindVec5A ⟨mulA wtA.v0 h1A.v0, mulA wtA.v1 h1A.v1, mulA wtA.v2 h1A.v2,
                            mulA wtA.v3 h1A.v3, mulA wtA.v4 h1A.v4⟩ fun wh1A =>
                          bindA (sqA sig1A) fun sig1_2A =>
                          bindA (mulA sig1_2A sig1A) fun sig1_3A =>
                          bindA (sqA sig1_2A) fun sig1_4A =>
                          some {
                            N00_lo := N00_lo
                            N00_4 := ⟨N00_lo, 0, 0, 0, 0, 0⟩
                            N01_4 := liftB N01
                            N11_4 := liftB N11
                            N22_4 := liftB N22
                            N23_4 := liftB N23
                            N33_4 := liftB N33
                            wt4 := liftVec5B wtA
                            wh1_4 := liftVec5B wh1A
                            h1_4 := liftVec5B h1A
                            h2_4 := liftVec5B h2A
                            h3_4 := liftVec5B h3A
                            h4_4 := liftVec5B h4A
                            inv_g4 := liftVec5B inv_gA
                            inv_g2_4 := liftVec5B inv_g2A
                            sig1_4 := liftB sig1A
                            sig1_2_4 := liftB sig1_2A
                            sig1_3_4 := liftB sig1_3A
                            sig1_4_4 := liftB sig1_4A
                            tang := tang
                            thresh := buildThreshTree 8 (-45) 106
                            N01_iv := toIvA N01
                            G00_iv := toIvA G00
                            G01_iv := toIvA G01
                            sig1_iv := toIvA sig1A
                            wt_hi := ⟨wtA.v0.hi, wtA.v1.hi, wtA.v2.hi, wtA.v3.hi, wtA.v4.hi⟩
                            inv_g_hi := ⟨inv_gA.v0.hi, inv_gA.v1.hi, inv_gA.v2.hi, inv_gA.v3.hi, inv_gA.v4.hi⟩
                            h2_iv := Vec5.map toIvA h2A
                            h3_iv := Vec5.map toIvA h3A
                            h4_iv := Vec5.map toIvA h4A
                          }
      | _, _, _, _ => none

private theorem peelBindZOpt {α : Type} {x : ℤ} {k : ℤ → Option α} {r : α}
    (h : bindZ x k = some r) : ∃ y : ℤ, x = y ∧ k y = some r :=
  ⟨x, rfl, by rwa [bindZ_eq] at h⟩

private theorem peelBindVec5AOpt {α : Type} {x : Vec5 IAff} {k : Vec5 IAff → Option α} {r : α}
    (h : bindVec5A x k = some r) : ∃ y : Vec5 IAff, x = y ∧ k y = some r :=
  ⟨x, rfl, by rwa [bindVec5A_eq] at h⟩

set_option maxHeartbeats 1600000 in
theorem mkR3Ctx_sound {kb Db : ℤ} {ctx : R3Ctx} {v : Param}
    (hb_lt : v.b < 1)
    (hbL : (kb : ℝ) / (Db : ℝ) ≤ v.b) (hbR : v.b ≤ ((kb : ℝ) + 1) / (Db : ℝ))
    (hok : mkR3Ctx kb Db = some ctx) :
    let tb := v.b * (Db : ℝ) - (kb : ℝ)
    0 ≤ tb ∧ tb ≤ 1 ∧ |2 * tb - 1| ≤ 1 ∧
    0 < p1R3 v ∧ 0 < p2R3 v ∧ 0 < Dpoly v ∧
    0 ≤ N00 v ∧ 0 < N11 v ∧ 0 < N22 v ∧ 0 < N22 v * N33 v - N23 v ^ 2 ∧
    ctx.Valid v (2 * tb - 1) := by
  have hS := S_real_pos
  have hSi := S_int_pos
  unfold mkR3Ctx at hok
  rcases ite_none_some hok with ⟨hg0, hok⟩
  simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, not_le, ne_eq, not_not] at hg0
  obtain ⟨⟨⟨hDb_pos, hDb_mod⟩, hkb_pos⟩, hkb_lt⟩ := hg0
  have hDbR : (0 : ℝ) < (Db : ℝ) := Int.cast_pos.mpr hDb_pos
  set tb : ℝ := v.b * (Db : ℝ) - (kb : ℝ)
  have ht0 : 0 ≤ tb := by
    have := (div_le_iff₀ hDbR).mp hbL; dsimp only [tb]; linarith
  have ht1 : tb ≤ 1 := by
    have := (le_div_iff₀ hDbR).mp hbR; dsimp only [tb]; linarith
  have hξ4 : |2 * tb - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hqS : Db * (S / Db) = S := by
    have := Int.emod_add_mul_ediv S Db; omega
  rcases peelBindAOpt hok with ⟨bA, hbA_eq, hok⟩
  rcases peelBindAOpt hok with ⟨epsA, hepsA_eq, hok⟩
  rcases ite_none_some hok with ⟨hbA_lo_le, hok⟩
  have hbA_lo : 0 < bA.lo := not_le.mp hbA_lo_le
  have hbA_mem : bA.Mem tb v.b := by
    rw [← hbA_eq]; unfold IAff.Mem; dsimp only
    have hmul_kb : (kb * S) / Db = kb * (S / Db) := by
      conv_lhs => rw [← hqS, show kb * (Db * (S / Db)) = Db * (kb * (S / Db)) by ring]
      exact Int.mul_ediv_cancel_left _ hDb_pos.ne'
    rw [hmul_kb]; push_cast
    have hqR : (Db : ℝ) * (((S / Db : ℤ) : ℝ)) = (iaffScale : ℝ) := by exact_mod_cast hqS
    have hq_ne : ((S / Db : ℤ) : ℝ) ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hqR; exact hS.ne' hqR.symm
    have hlin : ((kb : ℝ) * ((S / Db : ℤ) : ℝ) + ((S / Db : ℤ) : ℝ) * tb) / (iaffScale : ℝ) = v.b := by
      rw [← hqR]; dsimp only [tb]; field_simp [hDbR.ne', hq_ne]; ring
    rw [hlin, sub_self, abs_zero, zero_div]
  have hepsA_mem : epsA.Mem tb (1 - v.b) := by
    rw [← hepsA_eq]; unfold IAff.Mem; dsimp only
    have hmul_ep : ((Db - kb) * S) / Db = (Db - kb) * (S / Db) := by
      conv_lhs => rw [← hqS, show (Db - kb) * (Db * (S / Db)) = Db * ((Db - kb) * (S / Db)) by ring]
      exact Int.mul_ediv_cancel_left _ hDb_pos.ne'
    rw [hmul_ep]; push_cast
    have hqR : (Db : ℝ) * (((S / Db : ℤ) : ℝ)) = (iaffScale : ℝ) := by exact_mod_cast hqS
    have hq_ne : ((S / Db : ℤ) : ℝ) ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hqR; exact hS.ne' hqR.symm
    have hlin : (((Db : ℝ) - (kb : ℝ)) * ((S / Db : ℤ) : ℝ) + -((S / Db : ℤ) : ℝ) * tb) / (iaffScale : ℝ) = 1 - v.b := by
      rw [← hqR]; dsimp only [tb]; field_simp [hDbR.ne', hq_ne]; ring
    rw [hlin, sub_self, abs_zero, zero_div]
  rcases peelBindAOpt hok with ⟨sA, hsA_eq, hok⟩
  have hsA_mem : sA.Mem tb ((1 - v.b) / v.b) := by
    rw [← hsA_eq]; exact mem_divA ht0 ht1 hepsA_mem hbA_mem hbA_lo
  rcases peelBindAOpt hok with ⟨ln4A, hln4_eq, hok⟩
  rcases peelBindAOpt hok with ⟨ln6A, hln6_eq, hok⟩
  have hln4_mem : ln4A.Mem tb (Real.log 4) := by rw [← hln4_eq]; exact mem_iaIv ln4_iv
  have hln6_mem : ln6A.Mem tb (Real.log 6) := by rw [← hln6_eq]; exact mem_iaIv ln6_iv
  cases ht1_opt : expA (mulA bA ln4A) with
  | none => rw [ht1_opt] at hok; nomatch hok
  | some t1A =>
  cases ht2_opt : expA (mulA bA ln6A) with
  | none => rw [ht1_opt, ht2_opt] at hok; nomatch hok
  | some t2A =>
  cases hq4_opt : expm1DivNonnegA (mulA epsA ln4A) with
  | none => rw [ht1_opt, ht2_opt, hq4_opt] at hok; nomatch hok
  | some q4 =>
  cases hq6_opt : expm1DivNonnegA (mulA epsA ln6A) with
  | none => rw [ht1_opt, ht2_opt, hq4_opt, hq6_opt] at hok; nomatch hok
  | some q6 =>
  rw [ht1_opt, ht2_opt, hq4_opt, hq6_opt] at hok
  dsimp only at hok
  have ht1A_mem : t1A.Mem tb v.t1 := by
    have h1 := mem_expA ht0 ht1 (mem_mulA ht0 ht1 hbA_mem hln4_mem) ht1_opt
    have h2 : Real.exp (v.b * Real.log 4) = v.t1 := by
      unfold Param.t1; rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), mul_comm]
    rwa [h2] at h1
  have ht2A_mem : t2A.Mem tb v.t2 := by
    have h1 := mem_expA ht0 ht1 (mem_mulA ht0 ht1 hbA_mem hln6_mem) ht2_opt
    have h2 : Real.exp (v.b * Real.log 6) = v.t2 := by
      unfold Param.t2; rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 6), mul_comm]
    rwa [h2] at h1
  have heps_pos : 0 < 1 - v.b := by linarith
  have hln4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hln6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  rcases peelBindAOpt hok with ⟨d1A, hd1A_eq, hok⟩
  rcases peelBindAOpt hok with ⟨d2A, hd2A_eq, hok⟩
  have hd1A_mem : d1A.Mem tb ((4 - v.t1) / (1 - v.b)) := by
    have hq4_mem := mem_expm1DivNonnegA ht0 ht1 (mul_pos heps_pos hln4_pos)
      (mem_mulA ht0 ht1 hepsA_mem hln4_mem) hq4_opt
    rw [← hd1A_eq]
    convert mem_mulA ht0 ht1 (mem_mulA ht0 ht1 ht1A_mem hln4_mem) hq4_mem using 1
    have ht1_exp : v.t1 * Real.exp ((1 - v.b) * Real.log 4) = 4 := by
      unfold Param.t1
      rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), ← Real.exp_add,
        show Real.log 4 * v.b + (1 - v.b) * Real.log 4 = Real.log 4 by ring,
        Real.exp_log (by norm_num)]
    field_simp [heps_pos.ne', hln4_pos.ne']
    linear_combination -ht1_exp
  have hd2A_mem : d2A.Mem tb ((6 - v.t2) / (1 - v.b)) := by
    have hq6_mem := mem_expm1DivNonnegA ht0 ht1 (mul_pos heps_pos hln6_pos)
      (mem_mulA ht0 ht1 hepsA_mem hln6_mem) hq6_opt
    rw [← hd2A_eq]
    convert mem_mulA ht0 ht1 (mem_mulA ht0 ht1 ht2A_mem hln6_mem) hq6_mem using 1
    have ht2_exp : v.t2 * Real.exp ((1 - v.b) * Real.log 6) = 6 := by
      unfold Param.t2
      rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 6), ← Real.exp_add,
        show Real.log 6 * v.b + (1 - v.b) * Real.log 6 = Real.log 6 by ring,
        Real.exp_log (by norm_num)]
    field_simp [heps_pos.ne', hln6_pos.ne']
    linear_combination -ht2_exp
  rcases peelBindAOpt hok with ⟨ZA, hZA_eq, hok⟩
  rcases ite_none_some hok with ⟨hZA_lo_le, hok⟩
  have hZA_mem : ZA.Mem tb v.Z := by
    rw [← hZA_eq]; unfold Param.Z
    have h2c : (IAff.const 2).Mem tb 2 := by simpa using IAff.mem_const 2 tb
    convert mem_addA h2c
      (mem_addA (mem_scaleA (num := 8) (den := 1) ht0 ht1 zero_lt_one ht1A_mem)
                (mem_scaleA (num := 6) (den := 1) ht0 ht1 zero_lt_one ht2A_mem)) using 1
    norm_num; ring
  rcases peelBindAOpt hok with ⟨cA, hcA_eq, hok⟩
  have hcA_mem : cA.Mem tb v.c := by
    rw [← hcA_eq]; unfold Param.c
    have hinvZ : (invA ZA).Mem tb v.Z⁻¹ := by
      rw [invA_eq]; exact IAff.mem_inv ht0 ht1 hZA_mem (not_le.mp hZA_lo_le)
    convert mem_scaleA (num := 16) (den := 1) ht0 ht1 zero_lt_one hinvZ using 1
    push_cast; ring
  rcases peelBindVec5AOpt hok with ⟨gA, hgA_eq, hok⟩
  rcases ite_none_some hok with ⟨hgA_lo, hok⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hgA_lo
  obtain ⟨⟨⟨⟨hg0_lo, hg1_lo⟩, hg2_lo⟩, hg3_lo⟩, hg4_lo⟩ := hgA_lo
  have hgA_mem (k : Count 4) : (gA.get k).Mem tb (v.g k) := by
    rw [← hgA_eq]
    fin_cases k <;> dsimp [Vec5.get, Param.g]
    · exact hcA_mem
    · exact mem_mulA ht0 ht1 hcA_mem ht1A_mem
    · exact mem_mulA ht0 ht1 hcA_mem ht2A_mem
    · exact mem_mulA ht0 ht1 hcA_mem ht1A_mem
    · exact hcA_mem
  rcases peelBindVec5AOpt hok with ⟨inv_gA, hinv_gA_eq, hok⟩
  have hinv_gA_mem (k : Count 4) : (inv_gA.get k).Mem tb ((v.g k)⁻¹) := by
    rw [← hinv_gA_eq]
    fin_cases k
    · dsimp [Vec5.get]; rw [invA_eq]; exact IAff.mem_inv ht0 ht1 (hgA_mem 0) hg0_lo
    · dsimp [Vec5.get]; rw [invA_eq]; exact IAff.mem_inv ht0 ht1 (hgA_mem 1) hg1_lo
    · dsimp [Vec5.get]; rw [invA_eq]; exact IAff.mem_inv ht0 ht1 (hgA_mem 2) hg2_lo
    · dsimp [Vec5.get]; rw [invA_eq]; exact IAff.mem_inv ht0 ht1 (hgA_mem 3) hg3_lo
    · dsimp [Vec5.get]; rw [invA_eq]; exact IAff.mem_inv ht0 ht1 (hgA_mem 4) hg4_lo
  rcases peelBindVec5AOpt hok with ⟨inv_g2A, hinv_g2A_eq, hok⟩
  have hinv_g2A_mem (k : Count 4) : (inv_g2A.get k).Mem tb (((v.g k)⁻¹) ^ 2) := by
    rw [← hinv_g2A_eq]
    fin_cases k <;> dsimp [Vec5.get] <;> exact mem_sqA ht0 ht1 (hinv_gA_mem _)
  rcases peelBindVec5AOpt hok with ⟨wtA, hwtA_eq, hok⟩
  have hwtA_mem (k : Count 4) : (wtA.get k).Mem tb (wtR3 v k) := by
    rw [← hwtA_eq]
    fin_cases k
    · have h0 : inv_gA.v0.Mem tb (v.g 0)⁻¹ := hinv_gA_mem 0
      dsimp only [Vec5.get]
      convert mem_scaleA (num := 1) (den := 16) ht0 ht1 (by norm_num) h0 using 1
      simp only [wtR3, ways, Fin.isValue, Nat.choose]; push_cast; ring
    · have h1 : inv_gA.v1.Mem tb (v.g 1)⁻¹ := hinv_gA_mem 1
      dsimp only [Vec5.get]
      convert mem_scaleA (num := 4) (den := 16) ht0 ht1 (by norm_num) h1 using 1
      simp only [wtR3, ways, Fin.isValue, Nat.choose]; push_cast; ring
    · have h2 : inv_gA.v2.Mem tb (v.g 2)⁻¹ := hinv_gA_mem 2
      dsimp only [Vec5.get]
      convert mem_scaleA (num := 6) (den := 16) ht0 ht1 (by norm_num) h2 using 1
      simp [wtR3, ways, Nat.choose]; ring
    · have h3 : inv_gA.v3.Mem tb (v.g 3)⁻¹ := hinv_gA_mem 3
      dsimp only [Vec5.get]
      convert mem_scaleA (num := 4) (den := 16) ht0 ht1 (by norm_num) h3 using 1
      simp [wtR3, ways, Nat.choose]; ring
    · have h4 : inv_gA.v4.Mem tb (v.g 4)⁻¹ := hinv_gA_mem 4
      dsimp only [Vec5.get]
      convert mem_scaleA (num := 1) (den := 16) ht0 ht1 (by norm_num) h4 using 1
      simp [wtR3, ways, Nat.choose]
  rcases peelBindAOpt hok with ⟨p0A, hp0A_eq, hok⟩
  rcases peelBindAOpt hok with ⟨p1A, hp1A_eq, hok⟩
  rcases peelBindAOpt hok with ⟨p2A, hp2A_eq, hok⟩
  rcases peelBindAOpt hok with ⟨t1_2, ht1_2_eq, hok⟩
  rcases peelBindAOpt hok with ⟨t2_2, ht2_2_eq, hok⟩
  rcases peelBindAOpt hok with ⟨t22_t2, ht22_t2_eq, hok⟩
  rcases peelBindAOpt hok with ⟨DpolyA, hDpA_eq, hok⟩
  rcases ite_none_some hok with ⟨hp_lo, hok⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hp_lo
  obtain ⟨⟨⟨hp0A_lo, hp1A_lo⟩, hp2A_lo⟩, hDpA_lo⟩ := hp_lo
  have hp0A_mem : p0A.Mem tb (p0R3 v) := by
    rw [← hp0A_eq]; unfold p0R3
    convert mem_scaleA ht0 ht1 (by norm_num : (0 : ℤ) < 3)
      (mem_mulA ht0 ht1 hcA_mem (mem_addA (IAff.mem_const 2 tb) ht2A_mem)) using 1
    push_cast; ring
  have hp1A_mem : p1A.Mem tb (p1R3 v) := by
    rw [← hp1A_eq]; unfold p1R3
    convert mem_scaleA ht0 ht1 (by norm_num : (0 : ℤ) < 9)
      (mem_mulA ht0 ht1 hcA_mem (mem_subA ht1A_mem (IAff.mem_const 1 tb))) using 1
    push_cast; ring
  have hp2A_mem : p2A.Mem tb (p2R3 v) := by
    rw [← hp2A_eq]; unfold p2R3
    convert mem_scaleA ht0 ht1 (by norm_num : (0 : ℤ) < 3)
      (mem_mulA ht0 ht1 hcA_mem
        (mem_addA (IAff.mem_const 1 tb)
          (mem_subA (mem_scaleA ht0 ht1 zero_lt_one ht2A_mem) (mem_scaleA ht0 ht1 zero_lt_one ht1A_mem)))) using 1
    push_cast; ring
  have ht1_2_mem : t1_2.Mem tb (v.t1 ^ 2) := by rw [← ht1_2_eq]; exact mem_sqA ht0 ht1 ht1A_mem
  have ht2_2_mem : t2_2.Mem tb (v.t2 ^ 2) := by rw [← ht2_2_eq]; exact mem_sqA ht0 ht1 ht2A_mem
  have ht22_t2_mem : t22_t2.Mem tb (v.t2 ^ 2 + v.t2) := by
    rw [← ht22_t2_eq]; exact mem_addA ht2_2_mem ht2A_mem
  have hDpA_mem : DpolyA.Mem tb (Dpoly v) := by
    rw [← hDpA_eq]; unfold Dpoly
    convert mem_subA ht22_t2_mem (mem_scaleA ht0 ht1 zero_lt_one ht1_2_mem) using 1
    push_cast; ring
  have hp1_pos : 0 < p1R3 v := IAff.lo_pos ht0 ht1 hp1A_mem hp1A_lo
  have hp2_pos : 0 < p2R3 v := IAff.lo_pos ht0 ht1 hp2A_mem hp2A_lo
  have hDp_pos : 0 < Dpoly v := IAff.lo_pos ht0 ht1 hDpA_mem hDpA_lo
  rcases peelBindAOpt hok with ⟨DA, hDA_eq, hok⟩
  rcases ite_none_some hok with ⟨hDA_lo_le, hok⟩
  have hDA_lo : 0 < DA.lo := not_le.mp hDA_lo_le
  have hDA_mem : DA.Mem tb (DR3 v) := by
    rw [← hDA_eq]; unfold DR3
    convert mem_scaleA ht0 ht1 (by norm_num : (0 : ℤ) < 9)
      (mem_mulA ht0 ht1 (mem_sqA ht0 ht1 hcA_mem) hDpA_mem) using 1
    push_cast; ring
  rcases peelBindAOpt hok with ⟨p012A, hp012_eq, hok⟩
  have hp012_mem : p012A.Mem tb (p0R3 v * p1R3 v * p2R3 v) := by
    rw [← hp012_eq]
    simpa [mul_assoc] using mem_mulA ht0 ht1 hp0A_mem (mem_mulA ht0 ht1 hp1A_mem hp2A_mem)
  rcases peelBindAOpt hok with ⟨sig1A, hsig1_eq, hok⟩
  rcases peelBindAOpt hok with ⟨s2DpA, hs2Dp_eq, hok⟩
  rcases peelBindAOpt hok with ⟨sq3_2, hsq3_2_eq, hok⟩
  rcases peelBindAOpt hok with ⟨sp1_raw, hsp1r_eq, hok⟩
  rcases peelBindAOpt hok with ⟨sp2_raw, hsp2r_eq, hok⟩
  rcases peelBindAOpt hok with ⟨sp012, hsp012_eq, hok⟩
  rcases ite_none_some hok with ⟨hsq_lo, hok⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hsq_lo
  obtain ⟨⟨⟨⟨⟨hsig1_lo, hs2Dp_lo⟩, hsq3_2_lo⟩, hsp1r_lo⟩, hsp2r_lo⟩, hsp012_lo⟩ := hsq_lo
  have hsig1_mem : sig1A.Mem tb (sig1 v) := by
    rw [← hsig1_eq] at hsig1_lo ⊢; unfold sig1
    exact mem_sqrtA ht0 ht1 (mem_divA ht0 ht1 hp012_mem hDA_mem hDA_lo) hsig1_lo
  have hs2Dp_mem : s2DpA.Mem tb (Real.sqrt (2 * Dpoly v)) := by
    rw [← hs2Dp_eq] at hs2Dp_lo ⊢
    have h2 : (scaleA DpolyA 2).Mem tb (2 * Dpoly v) := by
      convert mem_scaleA ht0 ht1 zero_lt_one hDpA_mem using 1; push_cast; ring
    exact mem_sqrtA ht0 ht1 h2 hs2Dp_lo
  have hsq3_2_mem : sq3_2.Mem tb (Real.sqrt 3 / 2) := by
    rw [← hsq3_2_eq] at hsq3_2_lo ⊢
    have h34 : (scaleA (IAff.const 3) 1 4).Mem tb (3 / 4 : ℝ) := by
      convert mem_scaleA ht0 ht1 (by norm_num : (0 : ℤ) < 4) (IAff.mem_const 3 tb) using 1
      push_cast; ring
    have hs := mem_sqrtA ht0 ht1 h34 hsq3_2_lo
    have heq : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
      rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    rwa [heq] at hs
  have hsp1r_mem : sp1_raw.Mem tb (Real.sqrt (p1R3 v)) := by
    rw [← hsp1r_eq] at hsp1r_lo ⊢; exact mem_sqrtA ht0 ht1 hp1A_mem hsp1r_lo
  have hsp2r_mem : sp2_raw.Mem tb (Real.sqrt (p2R3 v)) := by
    rw [← hsp2r_eq] at hsp2r_lo ⊢; exact mem_sqrtA ht0 ht1 hp2A_mem hsp2r_lo
  have hsp012_mem : sp012.Mem tb (Real.sqrt (p0R3 v * p1R3 v * p2R3 v)) := by
    rw [← hsp012_eq] at hsp012_lo ⊢; exact mem_sqrtA ht0 ht1 hp012_mem hsp012_lo
  rcases peelBindVec5AOpt hok with ⟨h1A, hh1A_eq, hok⟩
  have hh1A_mem (k : Count 4) : (h1A.get k).Mem tb (h1 v k) := by
    rw [← hh1A_eq]
    fin_cases k <;> dsimp [Vec5.get, h1]
    · exact hsig1_mem
    · exact mem_negA hsig1_mem
    · exact hsig1_mem
    · exact mem_negA hsig1_mem
    · exact hsig1_mem
  rcases peelBindAOpt hok with ⟨h2_sc, hh2_sc_eq, hok⟩
  rcases peelBindAOpt hok with ⟨h2_0, hh2_0_eq, hok⟩
  rcases peelBindAOpt hok with ⟨h2_1, hh2_1_eq, hok⟩
  rcases peelBindAOpt hok with ⟨h2_2, hh2_2_eq, hok⟩
  rcases peelBindVec5AOpt hok with ⟨h2A, hh2A_eq, hok⟩
  have hh2_sc_mem : h2_sc.Mem tb (v.c / (6 * Real.sqrt (2 * Dpoly v))) := by
    rw [← hh2_sc_eq]
    convert mem_divA ht0 ht1 (mem_scaleA ht0 ht1 (by norm_num : (0 : ℤ) < 6) hcA_mem) hs2Dp_mem hs2Dp_lo using 1
    push_cast; ring
  have hh2_0_mem : h2_0.Mem tb (h2Poly v 0) := by
    rw [← hh2_0_eq]; dsimp [h2Poly]
    convert mem_subA (mem_subA (mem_scaleA ht0 ht1 zero_lt_one ht22_t2_mem)
      (mem_scaleA ht0 ht1 zero_lt_one ht1_2_mem)) (IAff.mem_const 2 tb) using 1
    push_cast; ring
  have hh2_1_mem : h2_1.Mem tb (h2Poly v 1) := by
    rw [← hh2_1_eq]; dsimp [h2Poly]
    convert mem_addA (mem_subA (mem_scaleA ht0 ht1 zero_lt_one ht22_t2_mem)
      (mem_scaleA ht0 ht1 zero_lt_one ht1_2_mem)) (IAff.mem_const 2 tb) using 1
    push_cast; ring
  have hh2_2_mem : h2_2.Mem tb (h2Poly v 2) := by
    rw [← hh2_2_eq]; dsimp [h2Poly]
    convert mem_subA (mem_subA (mem_scaleA ht0 ht1 zero_lt_one ht1_2_mem)
      (mem_scaleA ht0 ht1 zero_lt_one ht22_t2_mem)) (IAff.mem_const 2 tb) using 1
    push_cast; ring
  have hh2A_mem (k : Count 4) : (h2A.get k).Mem tb (h2 v k) := by
    rw [← hh2A_eq]
    fin_cases k <;> dsimp [Vec5.get, h2]
    · exact mem_mulA ht0 ht1 hh2_sc_mem hh2_0_mem
    · exact mem_mulA ht0 ht1 hh2_sc_mem hh2_1_mem
    · exact mem_mulA ht0 ht1 hh2_sc_mem hh2_2_mem
    · exact mem_mulA ht0 ht1 hh2_sc_mem hh2_1_mem
    · exact mem_mulA ht0 ht1 hh2_sc_mem hh2_0_mem
  rcases peelBindAOpt hok with ⟨sp1, hsp1_eq, hok⟩
  rcases peelBindAOpt hok with ⟨sp2, hsp2_eq, hok⟩
  rcases peelBindAOpt hok with ⟨z0, hz0_eq, hok⟩
  rcases peelBindVec5AOpt hok with ⟨h3A, hh3A_eq, hok⟩
  rcases peelBindVec5AOpt hok with ⟨h4A, hh4A_eq, hok⟩
  have hsp1_mem : sp1.Mem tb (Real.sqrt (p1R3 v) * (Real.sqrt 3 / 2)) := by
    rw [← hsp1_eq]; exact mem_mulA ht0 ht1 hsp1r_mem hsq3_2_mem
  have hsp2_mem : sp2.Mem tb (Real.sqrt (p2R3 v) * (Real.sqrt 3 / 2)) := by
    rw [← hsp2_eq]; exact mem_mulA ht0 ht1 hsp2r_mem hsq3_2_mem
  have hz0_mem : z0.Mem tb 0 := by rw [← hz0_eq]; simpa using IAff.mem_const 0 tb
  have hh3A_mem (k : Count 4) : (h3A.get k).Mem tb (h3 v k) := by
    rw [← hh3A_eq]
    fin_cases k <;> dsimp [Vec5.get, h3, rowI1]
    · simpa [mul_neg] using mem_negA hsp1_mem
    · simpa [mul_neg] using mem_negA hsp1_mem
    · simpa using hz0_mem
    · exact hsp1_mem
    · exact hsp1_mem
  have hh4A_mem (k : Count 4) : (h4A.get k).Mem tb (h4 v k) := by
    rw [← hh4A_eq]
    fin_cases k <;> dsimp [Vec5.get, h4, rowI2]
    · exact hsp2_mem
    · simpa [mul_neg] using mem_negA hsp2_mem
    · simpa using hz0_mem
    · exact hsp2_mem
    · simpa [mul_neg] using mem_negA hsp2_mem
  rcases peelBindAOpt hok with ⟨G00, hG00_eq, hok⟩
  rcases peelBindAOpt hok with ⟨G01, hG01_eq, hok⟩
  rcases peelBindAOpt hok with ⟨G11, hG11_eq, hok⟩
  rcases peelBindAOpt hok with ⟨G22, hG22_eq, hok⟩
  rcases peelBindAOpt hok with ⟨G23, hG23_eq, hok⟩
  rcases peelBindAOpt hok with ⟨G33, hG33_eq, hok⟩
  have hG00_mem : G00.Mem tb (Gmat v (h1 v) (h1 v)) := by
    rw [← hG00_eq]
    have hsum_wt := mem_addA (hwtA_mem 0) (mem_addA (hwtA_mem 1)
      (mem_addA (hwtA_mem 2) (mem_addA (hwtA_mem 3) (hwtA_mem 4))))
    dsimp only [Vec5.get] at hsum_wt
    convert mem_mulA ht0 ht1 (mem_sqA ht0 ht1 hsig1_mem) hsum_wt using 1
    unfold Gmat; rw [Fin.sum_univ_five]
    simp only [h1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hG01_mem : G01.Mem tb (Gmat v (h1 v) (h2 v)) := by
    rw [← hG01_eq]; exact mem_dotWtA ht0 ht1 hwtA_mem hh1A_mem hh2A_mem
  have hG11_mem : G11.Mem tb (Gmat v (h2 v) (h2 v)) := by
    rw [← hG11_eq]; exact mem_dotWtA ht0 ht1 hwtA_mem hh2A_mem hh2A_mem
  have hG22_mem : G22.Mem tb (Gmat v (h3 v) (h3 v)) := by
    rw [← hG22_eq]; exact mem_dotWtA ht0 ht1 hwtA_mem hh3A_mem hh3A_mem
  have hG23_mem : G23.Mem tb (Gmat v (h3 v) (h4 v)) := by
    rw [← hG23_eq]; exact mem_dotWtA ht0 ht1 hwtA_mem hh3A_mem hh4A_mem
  have hG33_mem : G33.Mem tb (Gmat v (h4 v) (h4 v)) := by
    rw [← hG33_eq]; exact mem_dotWtA ht0 ht1 hwtA_mem hh4A_mem hh4A_mem
  rcases ite_none_some hok with ⟨hG00_ge, hok⟩
  have hG00_lt_S : G00.hi < S := not_le.mp hG00_ge
  rcases peelBindZOpt hok with ⟨s_hi, hs_hi_eq, hok⟩
  rcases peelBindZOpt hok with ⟨N00_lo, hN00_lo_eq, hok⟩
  rcases peelBindAOpt hok with ⟨t1_6, ht1_6_eq, hok⟩
  rcases peelBindAOpt hok with ⟨t1_2d, ht1_2d_eq, hok⟩
  rcases peelBindAOpt hok with ⟨rad34, hrad34_eq, hok⟩
  rcases peelBindAOpt hok with ⟨srad34, hsrad34_eq, hok⟩
  rcases peelBindAOpt hok with ⟨t1t2, ht1t2_eq, hok⟩
  rcases peelBindAOpt hok with ⟨t1t2D, ht1t2D_eq, hok⟩
  rcases peelBindAOpt hok with ⟨den22, hden22_eq, hok⟩
  rcases peelBindAOpt hok with ⟨den12, hden12_eq, hok⟩
  rcases ite_none_some hok with ⟨hden_lo, hok⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hden_lo
  obtain ⟨⟨⟨⟨⟨hN00_lo_nn, ht1_6_lo⟩, ht1_2d_lo⟩, hsrad34_lo⟩, hden22_lo⟩, hden12_lo⟩ := hden_lo
  have hN00_bound : (N00_lo : ℝ) / (S : ℝ) ≤ N00 v := by
    have hs_pos : 0 < (1 - v.b) / v.b := div_pos heps_pos v.hb0
    have hs_le : (1 - v.b) / v.b ≤ (s_hi : ℝ) / (S : ℝ) := by
      refine (ia_hi_ge ht0 ht1 hsA_mem).trans ?_
      rw [← hs_hi_eq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_right 1 sA.hi) hS.le
    have hs_hi_pos : 0 < s_hi := by rw [← hs_hi_eq]; exact lt_of_lt_of_le zero_lt_one (le_max_left 1 sA.hi)
    have hG00_le : Gmat v (h1 v) (h1 v) ≤ (G00.hi : ℝ) / (S : ℝ) := ia_hi_ge ht0 ht1 hG00_mem
    have h1mG_pos : 0 < 1 - (G00.hi : ℝ) / (S : ℝ) := by
      rw [sub_pos, div_lt_one hS]; exact_mod_cast hG00_lt_S
    have hdiv_ge : ((S - G00.hi : ℤ) : ℝ) / (s_hi : ℝ) ≤ (1 - Gmat v (h1 v) (h1 v)) / ((1 - v.b) / v.b) := by
      have h1 : (1 - (G00.hi : ℝ) / (S : ℝ)) / ((s_hi : ℝ) / (S : ℝ)) ≤
          (1 - Gmat v (h1 v) (h1 v)) / ((1 - v.b) / v.b) :=
        div_le_div₀ (by linarith) (by linarith) hs_pos hs_le
      refine (le_of_eq ?_).trans h1
      push_cast; field_simp [hS.ne', (Int.cast_pos.mpr hs_hi_pos : (0 : ℝ) < (s_hi : ℝ)).ne']
    have hf := div_le_div_of_nonneg_right (fdiv_le ((S - G00.hi) * S) s_hi hs_hi_pos) hS.le
    have hf_eq : (((S - G00.hi) * S : ℤ) : ℝ) / (s_hi : ℝ) / (S : ℝ) = ((S - G00.hi : ℤ) : ℝ) / (s_hi : ℝ) := by
      push_cast; field_simp [hS.ne', (Int.cast_pos.mpr hs_hi_pos : (0 : ℝ) < (s_hi : ℝ)).ne']
    rw [hf_eq] at hf
    rw [← hN00_lo_eq]; unfold N00
    push_cast; rw [sub_div]
    linarith only [hf, hdiv_ge, hG00_le]
  have hN00_nn : 0 ≤ N00 v := le_trans (div_nonneg (by exact_mod_cast hN00_lo_nn) hS.le) hN00_bound
  -- Shifted matrix formulas:
  obtain ⟨hf33, hf44, hf34, hf22, hf12⟩ :=
    shifted_matrix_formulas v hb_lt hp1_pos hp2_pos hDp_pos
  have ht1_6_mem : t1_6.Mem tb (6 * v.t1) := by
    rw [← ht1_6_eq]; convert mem_scaleA ht0 ht1 zero_lt_one ht1A_mem using 1; push_cast; ring
  have ht1_2d_mem : t1_2d.Mem tb (2 * v.t1) := by
    rw [← ht1_2d_eq]; convert mem_scaleA ht0 ht1 zero_lt_one ht1A_mem using 1; push_cast; ring
  have hrad34_mem : rad34.Mem tb (3 * (v.t1 - 1) * (1 - 3 * v.t1 + 2 * v.t2)) := by
    rw [← hrad34_eq]
    convert mem_mulA ht0 ht1
      (mem_scaleA ht0 ht1 zero_lt_one (mem_subA ht1A_mem (IAff.mem_const 1 tb)))
      (mem_addA (IAff.mem_const 1 tb)
        (mem_subA (mem_scaleA ht0 ht1 zero_lt_one ht2A_mem) (mem_scaleA ht0 ht1 zero_lt_one ht1A_mem))) using 1
    push_cast; ring
  have hsrad34_mem : srad34.Mem tb (Real.sqrt (3 * (v.t1 - 1) * (1 - 3 * v.t1 + 2 * v.t2))) := by
    rw [← hsrad34_eq] at hsrad34_lo ⊢; exact mem_sqrtA ht0 ht1 hrad34_mem hsrad34_lo
  have ht1t2_mem : t1t2.Mem tb (v.t1 * v.t2) := by
    rw [← ht1t2_eq]; exact mem_mulA ht0 ht1 ht1A_mem ht2A_mem
  have ht1t2D_mem : t1t2D.Mem tb (v.t1 * v.t2 * Dpoly v) := by
    rw [← ht1t2D_eq]; exact mem_mulA ht0 ht1 ht1t2_mem hDpA_mem
  have hden22_mem : den22.Mem tb (72 * v.t1 * v.t2 * Dpoly v) := by
    rw [← hden22_eq]; convert mem_scaleA ht0 ht1 zero_lt_one ht1t2D_mem using 1; push_cast; ring
  have hden12_mem : den12.Mem tb (2048 * v.t1 * v.t2 * Dpoly v) := by
    rw [← hden12_eq]; convert mem_scaleA ht0 ht1 zero_lt_one ht1t2D_mem using 1; push_cast; ring
  rcases peelBindAOpt hok with ⟨M33_s, hM33_eq, hok⟩
  rcases peelBindAOpt hok with ⟨M44_s, hM44_eq, hok⟩
  rcases peelBindAOpt hok with ⟨M34_s, hM34_eq, hok⟩
  rcases peelBindAOpt hok with ⟨t2_3, ht2_3_eq, hok⟩
  rcases peelBindAOpt hok with ⟨Q22_1a, hQ22_1a_eq, hok⟩
  rcases peelBindAOpt hok with ⟨Q22_1, hQ22_1_eq, hok⟩
  rcases peelBindAOpt hok with ⟨Q22_2, hQ22_2_eq, hok⟩
  rcases peelBindAOpt hok with ⟨lin431, hlin431_eq, hok⟩
  rcases peelBindAOpt hok with ⟨M22_s, hM22_eq, hok⟩
  rcases peelBindAOpt hok with ⟨M12_num, hM12n_eq, hok⟩
  rcases peelBindAOpt hok with ⟨M12_s, hM12_eq, hok⟩
  have hM33_mem : M33_s.Mem tb ((1 - Gmat v (h3 v) (h3 v)) / ((1 - v.b) / v.b)) := by
    rw [hf33, ← hM33_eq]
    convert mem_divA ht0 ht1
      (mem_mulA ht0 ht1 hbA_mem (mem_mulA ht0 ht1 hd1A_mem (mem_addA ht1A_mem (IAff.mem_const 1 tb))))
      ht1_6_mem ht1_6_lo using 1
    ring
  have hM44_mem : M44_s.Mem tb ((1 - Gmat v (h4 v) (h4 v)) / ((1 - v.b) / v.b)) := by
    rw [hf44, ← hM44_eq]
    convert mem_divA ht0 ht1
      (mem_mulA ht0 ht1 hbA_mem
        (mem_subA
          (mem_scaleA ht0 ht1 zero_lt_one (mem_mulA ht0 ht1 hd2A_mem (mem_addA ht1A_mem (IAff.mem_const 4 tb))))
          (mem_mulA ht0 ht1 hd1A_mem (mem_addA (mem_scaleA ht0 ht1 zero_lt_one ht1A_mem) (IAff.mem_const 13 tb)))))
      ht1_2d_mem ht1_2d_lo using 1
    push_cast; ring
  have hM34_mem : M34_s.Mem tb ((-Gmat v (h3 v) (h4 v)) / ((1 - v.b) / v.b)) := by
    rw [hf34, ← hM34_eq]
    convert mem_negA (mem_divA ht0 ht1
      (mem_mulA ht0 ht1 hbA_mem (mem_mulA ht0 ht1 hd1A_mem hsrad34_mem))
      ht1_6_mem ht1_6_lo) using 1
    ring
  have ht2_3_mem : t2_3.Mem tb (v.t2 ^ 3) := by
    rw [← ht2_3_eq]; simpa [show v.t2 ^ 2 * v.t2 = v.t2 ^ 3 by ring] using mem_mulA ht0 ht1 ht2_2_mem ht2A_mem
  have hQ22_1_mem : Q22_1.Mem tb
      (16 * v.t1 ^ 2 * v.t2 + 192 * v.t1 ^ 2 - 24 * v.t1 * v.t2 ^ 2 -
        96 * v.t1 * v.t2 + 672 * v.t1 + 9 * v.t2 ^ 3 - 129 * v.t2 ^ 2 - 400 * v.t2 + 2700) := by
    have h1a : Q22_1a.Mem tb (16 * v.t1 ^ 2 * v.t2 + 192 * v.t1 ^ 2 - 24 * v.t1 * v.t2 ^ 2 -
        96 * v.t1 * v.t2 + 672 * v.t1) := by
      rw [← hQ22_1a_eq]
      convert mem_addA (mem_scaleA ht0 ht1 zero_lt_one (mem_mulA ht0 ht1 ht1_2_mem ht2A_mem))
        (mem_addA (mem_scaleA ht0 ht1 zero_lt_one ht1_2_mem)
          (mem_subA
            (mem_subA (mem_scaleA ht0 ht1 zero_lt_one ht1A_mem)
              (mem_scaleA ht0 ht1 zero_lt_one (mem_mulA ht0 ht1 ht1A_mem ht2_2_mem)))
            (mem_scaleA ht0 ht1 zero_lt_one ht1t2_mem))) using 1
      push_cast; ring
    rw [← hQ22_1_eq]
    convert mem_addA h1a
      (mem_addA (mem_scaleA ht0 ht1 zero_lt_one ht2_3_mem)
        (mem_subA (mem_subA (IAff.mem_const 2700 tb) (mem_scaleA ht0 ht1 zero_lt_one ht2_2_mem))
          (mem_scaleA ht0 ht1 zero_lt_one ht2A_mem))) using 1
    push_cast; ring
  have hQ22_2_mem : Q22_2.Mem tb (36 * (2 * v.t2 ^ 2 - v.t2 - 50)) := by
    rw [← hQ22_2_eq]
    convert mem_scaleA ht0 ht1 zero_lt_one
      (mem_subA (mem_subA (mem_scaleA ht0 ht1 zero_lt_one ht2_2_mem) ht2A_mem) (IAff.mem_const 50 tb)) using 1
    push_cast; ring
  have hlin431_mem : lin431.Mem tb (4 * v.t1 + 3 * v.t2 + 1) := by
    rw [← hlin431_eq]
    convert mem_addA (mem_scaleA ht0 ht1 zero_lt_one ht1A_mem)
      (mem_addA (mem_scaleA ht0 ht1 zero_lt_one ht2A_mem) (IAff.mem_const 1 tb)) using 1
    push_cast; ring
  have hM22_mem : M22_s.Mem tb ((1 - Gmat v (h2 v) (h2 v)) / ((1 - v.b) / v.b)) := by
    rw [hf22, ← hM22_eq]
    convert mem_divA ht0 ht1
      (mem_mulA ht0 ht1 hbA_mem
        (mem_mulA ht0 ht1 hlin431_mem
          (mem_addA (mem_mulA ht0 ht1 hd1A_mem hQ22_1_mem) (mem_mulA ht0 ht1 hd2A_mem hQ22_2_mem))))
      hden22_mem hden22_lo using 1
    ring
  have hM12n_mem : M12_num.Mem tb
      (3 * ((4 - v.t1) / (1 - v.b)) * (v.t2 + 2) * (v.t2 - 1) -
        4 * ((6 - v.t2) / (1 - v.b)) * (v.t1 ^ 2 - 1)) := by
    rw [← hM12n_eq]
    convert mem_subA
      (mem_scaleA ht0 ht1 zero_lt_one
        (mem_mulA ht0 ht1 hd1A_mem
          (mem_mulA ht0 ht1 (mem_addA ht2A_mem (IAff.mem_const 2 tb)) (mem_subA ht2A_mem (IAff.mem_const 1 tb)))))
      (mem_scaleA ht0 ht1 zero_lt_one
        (mem_mulA ht0 ht1 hd2A_mem (mem_subA ht1_2_mem (IAff.mem_const 1 tb)))) using 1
    push_cast; ring
  have hM12_mem : M12_s.Mem tb ((-Gmat v (h1 v) (h2 v)) / ((1 - v.b) / v.b)) := by
    rw [hf12, ← hM12_eq]
    convert mem_divA ht0 ht1
      (mem_mulA ht0 ht1 hbA_mem
        (mem_mulA ht0 ht1 hsp012_mem (mem_mulA ht0 ht1 (mem_sqA ht0 ht1 hlin431_mem) hM12n_mem)))
      hden12_mem hden12_lo using 1
    ring
  rcases peelBindAOpt hok with ⟨N01_A, hN01_eq, hok⟩
  rcases peelBindAOpt hok with ⟨N11_A, hN11_eq, hok⟩
  rcases peelBindAOpt hok with ⟨N22_A, hN22_eq, hok⟩
  rcases peelBindAOpt hok with ⟨N23_A, hN23_eq, hok⟩
  rcases peelBindAOpt hok with ⟨N33_A, hN33_eq, hok⟩
  rcases peelBindAOpt hok with ⟨det34, hdet_eq, hok⟩
  rcases ite_none_some hok with ⟨hN_lo, hok⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hN_lo
  obtain ⟨⟨hN11_lo, hN22_lo⟩, hdet_lo⟩ := hN_lo
  have hN01_mem : N01_A.Mem tb (N01 v) := by rw [← hN01_eq]; exact mem_subA hM12_mem hG01_mem
  have hN11_mem : N11_A.Mem tb (N11 v) := by rw [← hN11_eq]; exact mem_subA hM22_mem hG11_mem
  have hN22_mem : N22_A.Mem tb (N22 v) := by rw [← hN22_eq]; exact mem_subA hM33_mem hG22_mem
  have hN23_mem : N23_A.Mem tb (N23 v) := by rw [← hN23_eq]; exact mem_subA hM34_mem hG23_mem
  have hN33_mem : N33_A.Mem tb (N33 v) := by rw [← hN33_eq]; exact mem_subA hM44_mem hG33_mem
  have hdet_mem : det34.Mem tb (N22 v * N33 v - N23 v ^ 2) := by
    rw [← hdet_eq]; exact mem_subA (mem_mulA ht0 ht1 hN22_mem hN33_mem) (mem_sqA ht0 ht1 hN23_mem)
  have hN11_pos : 0 < N11 v := IAff.lo_pos ht0 ht1 hN11_mem hN11_lo
  have hN22_pos : 0 < N22 v := IAff.lo_pos ht0 ht1 hN22_mem hN22_lo
  have hdet_pos : 0 < N22 v * N33 v - N23 v ^ 2 := IAff.lo_pos ht0 ht1 hdet_mem hdet_lo
  rcases peelBindAOpt hok with ⟨one_plus_s, hops_eq, hok⟩
  rcases peelBindAOpt hok with ⟨one_minus_hs, homh_eq, hok⟩
  have hops_mem : one_plus_s.Mem tb (1 + (1 - v.b) / v.b) := by
    rw [← hops_eq]
    have h1c : (IAff.const 1).Mem tb 1 := by simpa using IAff.mem_const 1 tb
    exact mem_addA h1c hsA_mem
  have homh_mem : one_minus_hs.Mem tb (1 - ((1 - v.b) / v.b) * (1 / 2)) := by
    rw [← homh_eq]
    have h1c : (IAff.const 1).Mem tb 1 := by simpa using IAff.mem_const 1 tb
    convert mem_subA h1c (mem_scaleA (num := 1) (den := 2) ht0 ht1 (by norm_num : (0 : ℤ) < 2) hsA_mem) using 1
    push_cast; ring
  rcases Option.bind_eq_some_iff.mp hok with ⟨tang, htang_opt, hok⟩
  have htang_valid := buildTangTree_sound hb_lt ht0 ht1 hsA_mem hops_mem homh_mem htang_opt
  rcases peelBindVec5AOpt hok with ⟨wh1A, hwh1_eq, hok⟩
  rcases peelBindAOpt hok with ⟨sig1_2A, hsig1_2_eq, hok⟩
  rcases peelBindAOpt hok with ⟨sig1_3A, hsig1_3_eq, hok⟩
  rcases peelBindAOpt hok with ⟨sig1_4A, hsig1_4_eq, hok⟩
  injection hok with hctx_eq
  have hwh1_mem (k : Count 4) : (wh1A.get k).Mem tb (wtR3 v k * h1 v k) := by
    rw [← hwh1_eq]
    fin_cases k <;> dsimp only [Vec5.get] <;> exact mem_mulA ht0 ht1 (hwtA_mem _) (hh1A_mem _)
  have hsig1_2_mem : sig1_2A.Mem tb (sig1 v ^ 2) := by rw [← hsig1_2_eq]; exact mem_sqA ht0 ht1 hsig1_mem
  have hsig1_3_mem : sig1_3A.Mem tb (sig1 v ^ 3) := by
    rw [← hsig1_3_eq]; simpa [show sig1 v ^ 2 * sig1 v = sig1 v ^ 3 by ring] using mem_mulA ht0 ht1 hsig1_2_mem hsig1_mem
  have hsig1_4_mem : sig1_4A.Mem tb (sig1 v ^ 4) := by
    rw [← hsig1_4_eq]; simpa [show (sig1 v ^ 2) ^ 2 = sig1 v ^ 4 by ring] using mem_sqA ht0 ht1 hsig1_2_mem
  have hliftVec (u : Vec5 IAff) (f : Count 4 → ℝ) (hm : ∀ k, (u.get k).Mem tb (f k)) :
      ∀ (k : Count 4) (ξ1 ξ2 ξ3 : ℝ), ((liftVec5B u).get k).Mem ξ1 ξ2 ξ3 (2 * tb - 1) (f k) := by
    intro k ξ1 ξ2 ξ3; unfold liftVec5B; simp only [bindVec5A4_eq, id_eq]
    fin_cases k <;> dsimp only [Vec5.get] <;> exact mem_liftB ht0 ht1 (hm _) ξ1 ξ2 ξ3
  refine ⟨ht0, ht1, hξ4, hp1_pos, hp2_pos, hDp_pos, hN00_nn, hN11_pos, hN22_pos, hdet_pos, ?_⟩
  rw [← hctx_eq]
  unfold R3Ctx.Valid; dsimp only
  refine ⟨hN00_lo_nn, hN00_bound, ?_,
    fun ξ1 ξ2 ξ3 ↦ mem_liftB ht0 ht1 hN01_mem ξ1 ξ2 ξ3,
    fun ξ1 ξ2 ξ3 ↦ mem_liftB ht0 ht1 hN11_mem ξ1 ξ2 ξ3,
    fun ξ1 ξ2 ξ3 ↦ mem_liftB ht0 ht1 hN22_mem ξ1 ξ2 ξ3,
    fun ξ1 ξ2 ξ3 ↦ mem_liftB ht0 ht1 hN23_mem ξ1 ξ2 ξ3,
    fun ξ1 ξ2 ξ3 ↦ mem_liftB ht0 ht1 hN33_mem ξ1 ξ2 ξ3,
    hliftVec wtA (wtR3 v) hwtA_mem,
    hliftVec wh1A (fun k ↦ wtR3 v k * h1 v k) hwh1_mem,
    hliftVec h1A (h1 v) hh1A_mem,
    hliftVec h2A (h2 v) hh2A_mem,
    hliftVec h3A (h3 v) hh3A_mem,
    hliftVec h4A (h4 v) hh4A_mem,
    hliftVec inv_gA (fun k ↦ (v.g k)⁻¹) hinv_gA_mem,
    hliftVec inv_g2A (fun k ↦ ((v.g k)⁻¹) ^ 2) hinv_g2A_mem,
    fun ξ1 ξ2 ξ3 ↦ mem_liftB ht0 ht1 hsig1_mem ξ1 ξ2 ξ3,
    fun ξ1 ξ2 ξ3 ↦ mem_liftB ht0 ht1 hsig1_2_mem ξ1 ξ2 ξ3,
    fun ξ1 ξ2 ξ3 ↦ mem_liftB ht0 ht1 hsig1_3_mem ξ1 ξ2 ξ3,
    fun ξ1 ξ2 ξ3 ↦ mem_liftB ht0 ht1 hsig1_4_mem ξ1 ξ2 ξ3,
    htang_valid,
    toIvA_mem ht0 ht1 hN01_mem,
    toIvA_mem ht0 ht1 hG00_mem,
    toIvA_mem ht0 ht1 hG01_mem,
    toIvA_mem ht0 ht1 hsig1_mem, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ1 ξ2 ξ3; unfold IAff4.Mem IAff4.lin; simp
  · intro k; fin_cases k <;> dsimp only [Vec5.get, Vec5.map]
    · exact ia_hi_ge ht0 ht1 (hwtA_mem 0)
    · exact ia_hi_ge ht0 ht1 (hwtA_mem 1)
    · exact ia_hi_ge ht0 ht1 (hwtA_mem 2)
    · exact ia_hi_ge ht0 ht1 (hwtA_mem 3)
    · exact ia_hi_ge ht0 ht1 (hwtA_mem 4)
  · intro k; fin_cases k <;> dsimp only [Vec5.get, Vec5.map]
    · exact ia_hi_ge ht0 ht1 (hinv_gA_mem 0)
    · exact ia_hi_ge ht0 ht1 (hinv_gA_mem 1)
    · exact ia_hi_ge ht0 ht1 (hinv_gA_mem 2)
    · exact ia_hi_ge ht0 ht1 (hinv_gA_mem 3)
    · exact ia_hi_ge ht0 ht1 (hinv_gA_mem 4)
  · intro k; fin_cases k <;> dsimp only [Vec5.get, Vec5.map]
    · exact toIvA_mem ht0 ht1 (hh2A_mem 0)
    · exact toIvA_mem ht0 ht1 (hh2A_mem 1)
    · exact toIvA_mem ht0 ht1 (hh2A_mem 2)
    · exact toIvA_mem ht0 ht1 (hh2A_mem 3)
    · exact toIvA_mem ht0 ht1 (hh2A_mem 4)
  · intro k; fin_cases k <;> dsimp only [Vec5.get, Vec5.map]
    · exact toIvA_mem ht0 ht1 (hh3A_mem 0)
    · exact toIvA_mem ht0 ht1 (hh3A_mem 1)
    · exact toIvA_mem ht0 ht1 (hh3A_mem 2)
    · exact toIvA_mem ht0 ht1 (hh3A_mem 3)
    · exact toIvA_mem ht0 ht1 (hh3A_mem 4)
  · intro k; fin_cases k <;> dsimp only [Vec5.get, Vec5.map]
    · exact toIvA_mem ht0 ht1 (hh4A_mem 0)
    · exact toIvA_mem ht0 ht1 (hh4A_mem 1)
    · exact toIvA_mem ht0 ht1 (hh4A_mem 2)
    · exact toIvA_mem ht0 ht1 (hh4A_mem 3)
    · exact toIvA_mem ht0 ht1 (hh4A_mem 4)

/-! ### 5. Band A (`|u1| ≥ 20/29`), Band B (`8/17 ≤ |u1| ≤ 20/29`), Band C (`|u1| ≤ 8/17`), and 3D Tree Verifier -/

/-! #### 5A. Band A (`20/29 ≤ |u1|`): 1D 32-slice checker on `t ∈ [0, 1]` -/

def ivMaxAbs (iv : ℤ × ℤ) : ℤ :=
  max (iabs iv.1) (iabs iv.2)

theorem abs_le_ivMaxAbs {iv : ℤ × ℤ} {x : ℝ} (hm : IvMem iv x) :
    |x| ≤ (ivMaxAbs iv : ℝ) / (S : ℝ) := by
  have hS := S_real_pos
  unfold ivMaxAbs IvMem at *; simp only [iabs_eq, Int.cast_max, Int.cast_abs]
  rw [abs_le]
  constructor
  · have : -(max |(iv.1 : ℝ)| |(iv.2 : ℝ)| / (S : ℝ)) ≤ (iv.1 : ℝ) / (S : ℝ) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith [le_max_left |(iv.1 : ℝ)| |(iv.2 : ℝ)|, neg_le_abs (iv.1 : ℝ)]) hS.le
    exact this.trans hm.1
  · exact hm.2.trans (div_le_div_of_nonneg_right ((le_abs_self _).trans (le_max_right _ _)) hS.le)

def dmaxHiOf (ctx : R3Ctx) (k : Count 4) : ℤ :=
  bindZ (ivMaxAbs (ctx.h2_iv.get k)) fun h2m =>
  bindZ (ivMaxAbs (ctx.h3_iv.get k)) fun h3m =>
  bindZ (ivMaxAbs (ctx.h4_iv.get k)) fun h4m =>
  bindZ (cdiv (h2m * h2m + h3m * h3m + h4m * h4m) S) fun sq_hi =>
  bindZ (isqrtHi sq_hi) fun r =>
  ctx.sig1_iv.2 + cdiv (21 * r) 29

theorem dmaxHiOf_sound {ctx : R3Ctx} {v : Param} {ξ4 : ℝ} (hctx : ctx.Valid v ξ4) (k : Count 4) :
    0 ≤ dmaxHiOf ctx k ∧
    sig1 v + (21 / 29 : ℝ) * Real.sqrt (h2 v k ^ 2 + h3 v k ^ 2 + h4 v k ^ 2) ≤
      (dmaxHiOf ctx k : ℝ) / (S : ℝ) := by
  have hS := S_real_pos
  have hSi := S_int_pos
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, hsig_iv, _, _, hh2_iv, hh3_iv, hh4_iv⟩ := hctx
  unfold dmaxHiOf; simp only [bindZ_eq]
  set h2m := ivMaxAbs (ctx.h2_iv.get k)
  set h3m := ivMaxAbs (ctx.h3_iv.get k)
  set h4m := ivMaxAbs (ctx.h4_iv.get k)
  set sq_hi := cdiv (h2m * h2m + h3m * h3m + h4m * h4m) S
  have hm2 := abs_le_ivMaxAbs (hh2_iv k)
  have hm3 := abs_le_ivMaxAbs (hh3_iv k)
  have hm4 := abs_le_ivMaxAbs (hh4_iv k)
  have hsq_nn : 0 ≤ sq_hi := by
    unfold sq_hi cdiv
    have : 0 ≤ h2m * h2m + h3m * h3m + h4m * h4m :=
      add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
    exact Int.ediv_nonneg (by omega) hSi.le
  have hsum_sq : h2 v k ^ 2 + h3 v k ^ 2 + h4 v k ^ 2 ≤ (sq_hi : ℝ) / (S : ℝ) := by
    have q2 : h2 v k ^ 2 ≤ ((h2m : ℝ) / S) ^ 2 := by
      rw [← sq_abs (h2 v k)]; exact pow_le_pow_left₀ (abs_nonneg _) hm2 2
    have q3 : h3 v k ^ 2 ≤ ((h3m : ℝ) / S) ^ 2 := by
      rw [← sq_abs (h3 v k)]; exact pow_le_pow_left₀ (abs_nonneg _) hm3 2
    have q4 : h4 v k ^ 2 ≤ ((h4m : ℝ) / S) ^ 2 := by
      rw [← sq_abs (h4 v k)]; exact pow_le_pow_left₀ (abs_nonneg _) hm4 2
    have h1 : ((h2m : ℝ) / S) ^ 2 + ((h3m : ℝ) / S) ^ 2 + ((h4m : ℝ) / S) ^ 2 =
        (((h2m * h2m + h3m * h3m + h4m * h4m : ℤ) : ℝ) / S) / S := by push_cast; ring
    have hc := div_le_div_of_nonneg_right (le_cdiv (h2m * h2m + h3m * h3m + h4m * h4m) S hSi) hS.le
    linarith only [q2, q3, q4, h1, hc]
  have hsr := isqrtHi_sound hsq_nn hsum_sq
  have hsig_hi : sig1 v ≤ (ctx.sig1_iv.2 : ℝ) / (S : ℝ) := hsig_iv.2
  have hsig_nn : 0 ≤ ctx.sig1_iv.2 := by
    have := mul_nonneg ((Real.sqrt_nonneg _).trans hsig_hi) hS.le
    rw [div_mul_cancel₀ _ hS.ne'] at this
    exact_mod_cast this
  have hr_nn : 0 ≤ isqrtHi sq_hi := isqrtHi_nonneg sq_hi
  have hc21_nn : 0 ≤ cdiv (21 * isqrtHi sq_hi) 29 := by
    unfold cdiv; exact Int.ediv_nonneg (by omega) (by norm_num)
  refine ⟨by omega, ?_⟩
  have h21 : (21 / 29 : ℝ) * Real.sqrt (h2 v k ^ 2 + h3 v k ^ 2 + h4 v k ^ 2) ≤
      ((cdiv (21 * isqrtHi sq_hi) 29 : ℤ) : ℝ) / (S : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hsr (by norm_num : (0 : ℝ) ≤ 21 / 29)
    have h2 : (21 / 29 : ℝ) * ((isqrtHi sq_hi : ℝ) / S) =
        (((21 * isqrtHi sq_hi : ℤ) : ℝ) / (29 : ℝ)) / S := by push_cast; ring
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_right (by simpa using le_cdiv (21 * isqrtHi sq_hi) 29 (by norm_num)) hS.le)
  have hadd : ((ctx.sig1_iv.2 + cdiv (21 * isqrtHi sq_hi) 29 : ℤ) : ℝ) / (S : ℝ) =
      (ctx.sig1_iv.2 : ℝ) / S + ((cdiv (21 * isqrtHi sq_hi) 29 : ℤ) : ℝ) / S := by push_cast; ring
  rw [hadd]
  linarith only [hsig_hi, h21]

def hiPerk (ctx : R3Ctx) (x_hi y_hi dmax_k : ℤ) (k : Count 4) : ℤ × ℤ :=
  bindZ (cdiv (cdiv (y_hi * dmax_k) S * ctx.inv_g_hi.get k) S) fun ydg_hi =>
  bindZ (x_hi + ydg_hi) fun arg_hi =>
  bindZ (cdiv (arg_hi * arg_hi) S) fun arg2_hi =>
  let te := ctx.tang.lookup (pickM ctx.thresh arg2_hi (-30))
  bindZ (arg2_hi - S) fun diff =>
  bindZ (if 0 ≤ diff then cdiv (te.tbIv.2 * diff) S else cdiv (te.tbIv.1 * diff) S) fun term =>
  bindZ (max 0 (te.dabIv.2 + term)) fun p_ub =>
  bindZ (cdiv (dmax_k * dmax_k) S) fun d2_hi =>
  bindZ (cdiv (cdiv (ctx.wt_hi.get k * d2_hi) S * p_ub) S) fun pen_k =>
  (p_ub, pen_k)

theorem hiPerk_sound {ctx : R3Ctx} {v : Param} {ξ4 x y dk : ℝ}
    (hb_lt : v.b < 1) (hctx : ctx.Valid v ξ4)
    {x_hi y_hi dmax_k : ℤ} (k : Count 4)
    (hx0 : 0 ≤ x) (hx_hi : x ≤ (x_hi : ℝ) / (S : ℝ))
    (hy0 : 0 ≤ y) (hy_hi : y ≤ (y_hi : ℝ) / (S : ℝ))
    (_hdmax0 : 0 ≤ dmax_k) (hdk : |dk| ≤ (dmax_k : ℝ) / (S : ℝ)) :
    let res := hiPerk ctx x_hi y_hi dmax_k k
    ∃ mk : ℤ,
      let s := (1 - v.b) / v.b
      let tb := (1 + s) / 2 * Real.exp ((mk : ℝ) * (s - 2) / 40)
      let dab := (1 + s) * (((Real.exp ((mk : ℝ) * s / 40) - 1) / s) * (1 - s / 2) +
        (Real.exp ((mk : ℝ) * (s - 2) / 40) - 1) / 2)
      0 ≤ res.1 ∧
      dab + tb * ((x + y * (dk / v.g k)) ^ 2 - 1) ≤ (res.1 : ℝ) / (S : ℝ) ∧
      wtR3 v k * dk ^ 2 * (dab + tb * ((x + y * (dk / v.g k)) ^ 2 - 1)) ≤ (res.2 : ℝ) / (S : ℝ) := by
  have hS := S_real_pos
  have hSi := S_int_pos
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    htang, _, _, _, _, hwt_hi, hinvg_hi, _, _, _⟩ := hctx
  unfold hiPerk; simp only [bindZ_eq]
  set ydg_hi := cdiv (cdiv (y_hi * dmax_k) S * ctx.inv_g_hi.get k) S
  set arg_hi := x_hi + ydg_hi
  set arg2_hi := cdiv (arg_hi * arg_hi) S
  set te := ctx.tang.lookup (pickM ctx.thresh arg2_hi (-30))
  have hte : te.Valid v ξ4 := TangTree.lookup_valid htang _
  refine ⟨te.m, le_max_left 0 _, ?_⟩
  set s := (1 - v.b) / v.b
  have hs0 : 0 < s := div_pos (by linarith) v.hb0
  set tb := (1 + s) / 2 * Real.exp ((te.m : ℝ) * (s - 2) / 40)
  set dab := (1 + s) * (((Real.exp ((te.m : ℝ) * s / 40) - 1) / s) * (1 - s / 2) +
    (Real.exp ((te.m : ℝ) * (s - 2) / 40) - 1) / 2)
  have htb_pos : 0 < tb := by dsimp only [tb]; positivity
  have hgk_pos : 0 < v.g k := v.g_pos k
  have hceil_mul : ∀ {a b : ℝ} {A B : ℤ}, 0 ≤ a → 0 ≤ b → a ≤ (A : ℝ) / S → b ≤ (B : ℝ) / S →
      a * b ≤ ((cdiv (A * B) S : ℤ) : ℝ) / S := by
    intro a b A B ha0 hb0 ha hb
    have hm := mul_le_mul ha hb hb0 (ha0.trans ha)
    have hc := div_le_div_of_nonneg_right (le_cdiv (A * B) S hSi) hS.le
    refine hm.trans (le_trans (le_of_eq ?_) hc); push_cast; ring
  have hydg : y * (|dk| / v.g k) ≤ (ydg_hi : ℝ) / (S : ℝ) := by
    rw [div_eq_mul_inv, ← mul_assoc]
    have h1 := hceil_mul hy0 (abs_nonneg dk) hy_hi hdk
    exact hceil_mul (mul_nonneg hy0 (abs_nonneg dk)) (inv_pos.mpr hgk_pos).le h1 (hinvg_hi k)
  have harg_abs : |x + y * (dk / v.g k)| ≤ (arg_hi : ℝ) / (S : ℝ) := by
    have htri := abs_add_le x (y * (dk / v.g k))
    rw [abs_of_nonneg hx0, abs_mul, abs_of_nonneg hy0, abs_div, abs_of_pos hgk_pos] at htri
    have hsum : (x_hi : ℝ) / S + (ydg_hi : ℝ) / S = (arg_hi : ℝ) / S := by
      simp only [arg_hi]; push_cast; ring
    linarith only [htri, hx_hi, hydg, hsum]
  have harg2 : (x + y * (dk / v.g k)) ^ 2 ≤ (arg2_hi : ℝ) / (S : ℝ) := by
    rw [← sq_abs (x + y * (dk / v.g k)), _root_.sq]
    exact hceil_mul (abs_nonneg _) (abs_nonneg _) harg_abs harg_abs
  set diff := arg2_hi - S
  set term := if 0 ≤ diff then cdiv (te.tbIv.2 * diff) S else cdiv (te.tbIv.1 * diff) S
  have htb_iv : IvMem te.tbIv tb := hte.1
  have hdab_iv : IvMem te.dabIv dab := hte.2.1
  have hP_le : dab + tb * ((x + y * (dk / v.g k)) ^ 2 - 1) ≤ ((max 0 (te.dabIv.2 + term) : ℤ) : ℝ) / (S : ℝ) := by
    have hmono : tb * ((x + y * (dk / v.g k)) ^ 2 - 1) ≤ tb * ((arg2_hi : ℝ) / S - 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [harg2]) htb_pos.le
    have hdiff_eq : (arg2_hi : ℝ) / S - 1 = (diff : ℝ) / S := by
      simp only [diff]; push_cast; field_simp [hS.ne']
    rw [hdiff_eq] at hmono
    have hterm_le : tb * ((diff : ℝ) / S) ≤ (term : ℝ) / S := by
      dsimp only [term]
      split_ifs with hd0
      · have hdR : 0 ≤ (diff : ℝ) / S := div_nonneg (by exact_mod_cast hd0) hS.le
        exact hceil_mul htb_pos.le hdR htb_iv.2 le_rfl
      · have hdR : (diff : ℝ) / S ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : diff ≤ 0)) hS.le
        have h1 : tb * ((diff : ℝ) / S) ≤ ((te.tbIv.1 : ℝ) / S) * ((diff : ℝ) / S) :=
          mul_le_mul_of_nonpos_right htb_iv.1 hdR
        have hc := div_le_div_of_nonneg_right (le_cdiv (te.tbIv.1 * diff) S hSi) hS.le
        refine h1.trans (le_trans (le_of_eq ?_) hc); push_cast; ring
    have h1 : dab + tb * ((x + y * (dk / v.g k)) ^ 2 - 1) ≤ ((te.dabIv.2 + term : ℤ) : ℝ) / S := by
      have hadd : ((te.dabIv.2 + term : ℤ) : ℝ) / S = (te.dabIv.2 : ℝ) / S + (term : ℝ) / S := by push_cast; ring
      rw [hadd]; linarith only [hdab_iv.2, hmono, hterm_le]
    exact h1.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right 0 (te.dabIv.2 + term)) hS.le)
  refine ⟨hP_le, ?_⟩
  set p_ub := max 0 (te.dabIv.2 + term)
  set d2_hi := cdiv (dmax_k * dmax_k) S
  have hd2_le : dk ^ 2 ≤ (d2_hi : ℝ) / S := by
    rw [← sq_abs dk, _root_.sq]; exact hceil_mul (abs_nonneg _) (abs_nonneg _) hdk hdk
  have hwtd2_nn : 0 ≤ wtR3 v k * dk ^ 2 := mul_nonneg (wtR3_pos v k).le (sq_nonneg _)
  have hwtd2_le : wtR3 v k * dk ^ 2 ≤ ((cdiv (ctx.wt_hi.get k * d2_hi) S : ℤ) : ℝ) / S :=
    hceil_mul (wtR3_pos v k).le (sq_nonneg _) (hwt_hi k) hd2_le
  have hpub_nn : 0 ≤ (p_ub : ℝ) / S := div_nonneg (by exact_mod_cast le_max_left 0 _) hS.le
  calc wtR3 v k * dk ^ 2 * (dab + tb * ((x + y * (dk / v.g k)) ^ 2 - 1))
      ≤ (wtR3 v k * dk ^ 2) * ((p_ub : ℝ) / S) := mul_le_mul_of_nonneg_left hP_le hwtd2_nn
    _ ≤ ((cdiv (cdiv (ctx.wt_hi.get k * d2_hi) S * p_ub) S : ℤ) : ℝ) / S := by
        have hm := mul_le_mul_of_nonneg_right hwtd2_le hpub_nn
        have hc := div_le_div_of_nonneg_right (le_cdiv (cdiv (ctx.wt_hi.get k * d2_hi) S * p_ub) S hSi) hS.le
        refine hm.trans (le_trans (le_of_eq ?_) hc); push_cast; ring

def checkHiSlice (ctx : R3Ctx) (uNu_lb S0_ub : ℤ) (dmax : Vec5 ℤ) (kt : ℤ) : Bool :=
  bindZ (cdiv ((1024 - kt * kt) * S) (1024 + kt * kt)) fun x_hi =>
  bindZ (fdiv (64 * kt * S) (1024 + kt * kt)) fun y_lo =>
  bindZ (cdiv (64 * (kt + 1) * S) (1024 + (kt + 1) * (kt + 1))) fun y_hi =>
  bindZ (fdiv (y_lo * y_lo) S) fun y2_lo =>
  bindIv (hiPerk ctx x_hi y_hi dmax.v0 0) fun r0 =>
  bindIv (hiPerk ctx x_hi y_hi dmax.v1 1) fun r1 =>
  bindIv (hiPerk ctx x_hi y_hi dmax.v2 2) fun r2 =>
  bindIv (hiPerk ctx x_hi y_hi dmax.v3 3) fun r3 =>
  bindIv (hiPerk ctx x_hi y_hi dmax.v4 4) fun r4 =>
  bindZ (max r0.1 (max r1.1 (max r2.1 (max r3.1 r4.1)))) fun max_p =>
  bindZ (r0.2 + r1.2 + r2.2 + r3.2 + r4.2) fun pen_sum =>
  bindZ (min pen_sum (cdiv (S0_ub * max_p) S)) fun pen =>
  decide (0 < y2_lo + uNu_lb - pen)

def checkHiSlices (ctx : R3Ctx) (uNu_lb S0_ub : ℤ) (dmax : Vec5 ℤ) : Nat → Bool
  | 0 => true
  | k + 1 => checkHiSlice ctx uNu_lb S0_ub dmax (k : ℤ) && checkHiSlices ctx uNu_lb S0_ub dmax k

private theorem checkHiSlices_get {ctx : R3Ctx} {uNu_lb S0_ub : ℤ} {dmax : Vec5 ℤ} {n j : Nat}
    (h : checkHiSlices ctx uNu_lb S0_ub dmax n = true) (hj : j < n) :
    checkHiSlice ctx uNu_lb S0_ub dmax (j : ℤ) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkHiSlices, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
    · exact h.1
    · exact ih h.2 hlt

def checkHiU1 (ctx : R3Ctx) : Bool :=
  bindZ (fdiv (400 * ctx.N00_lo) 841 - ivMaxAbs ctx.N01_iv) fun uNu_lb =>
  bindZ (cdiv (441 * S + 400 * ctx.G00_iv.2) 841 + ivMaxAbs ctx.G01_iv) fun S0_ub =>
  bindZ (dmaxHiOf ctx 0) fun dm0 =>
  bindZ (dmaxHiOf ctx 1) fun dm1 =>
  bindZ (dmaxHiOf ctx 2) fun dm2 =>
  bindZ (dmaxHiOf ctx 3) fun dm3 =>
  bindZ (dmaxHiOf ctx 4) fun dm4 =>
  checkHiSlices ctx uNu_lb S0_ub ⟨dm0, dm1, dm2, dm3, dm4⟩ 32

private theorem stereoF_mono_01 {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    stereoF a ≤ stereoF b := by
  unfold stereoF
  have ha2 : 0 < 1 + a ^ 2 := by positivity
  have hb2 : 0 < 1 + b ^ 2 := by positivity
  rw [div_le_div_iff₀ ha2 hb2]
  have : 2 * a * (1 + b ^ 2) ≤ 2 * b * (1 + a ^ 2) := by
    have : 0 ≤ 2 * (b - a) * (1 - a * b) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  exact this

private theorem stereoG_anti_01 {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) :
    stereoG b ≤ stereoG a := by
  unfold stereoG
  have ha2 : 0 < 1 + a ^ 2 := by positivity
  have hb2 : 0 < 1 + b ^ 2 := by positivity
  rw [div_le_div_iff₀ hb2 ha2]
  have : 0 ≤ 2 * (b - a) * (b + a) := mul_nonneg (by linarith) (by linarith)
  nlinarith

private theorem peelBindZBool {x : ℤ} {k : ℤ → Bool} (h : bindZ x k = true) :
    ∃ y : ℤ, x = y ∧ k y = true :=
  ⟨x, rfl, by rwa [bindZ_eq] at h⟩

private theorem peelBindIvBool {x : ℤ × ℤ} {k : ℤ × ℤ → Bool} (h : bindIv x k = true) :
    ∃ y : ℤ × ℤ, x = y ∧ k y = true :=
  ⟨x, rfl, by rwa [bindIv_eq] at h⟩

set_option maxHeartbeats 800000 in
theorem checkHiU1_sound {ctx : R3Ctx} {v : Param} {ξ4 : ℝ}
    (hb7 : 7 / 10 ≤ v.b) (hb_lt : v.b < 1)
    (hN00 : 0 ≤ N00 v) (hN11 : 0 < N11 v) (hN22 : 0 < N22 v)
    (hdet : 0 < N22 v * N33 v - N23 v ^ 2)
    (hctx : ctx.Valid v ξ4) (hok : checkHiU1 ctx = true)
    {u1 ρ v2 v3 v4 t : ℝ} (hu : u1 ^ 2 + ρ ^ 2 = 1) (hρ0 : 0 ≤ ρ)
    (hv : v2 ^ 2 + v3 ^ 2 + v4 ^ 2 = 1)
    (hu1_ge : (20 / 29 : ℝ) ≤ |u1|) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let s := (1 - v.b) / v.b
    let x := stereoG t
    let y := stereoF t
    let d (k : Count 4) := u1 * h1 v k + ρ * (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k)
    (1 + s) * ∑ k : Count 4, wtR3 v k * d k ^ 2 * |x + y * (d k / v.g k)| ^ s ≤
      1 + s * y ^ 2 := by
  have hS := S_real_pos
  have hSi := S_int_pos
  unfold checkHiU1 at hok; simp only [bindZ_eq] at hok
  set uNu_lb := fdiv (400 * ctx.N00_lo) 841 - ivMaxAbs ctx.N01_iv
  set S0_ub := cdiv (441 * S + 400 * ctx.G00_iv.2) 841 + ivMaxAbs ctx.G01_iv
  set dmax : Vec5 ℤ := ⟨dmaxHiOf ctx 0, dmaxHiOf ctx 1, dmaxHiOf ctx 2, dmaxHiOf ctx 3, dmaxHiOf ctx 4⟩
  obtain ⟨huNu_real, hd_abs_real, hS0_real⟩ :=
    band_hi_u1_bounds v hb_lt hu hρ0 hv hu1_ge hN00 hN11 hN22 hdet
  have huNu_le : (uNu_lb : ℝ) / (S : ℝ) ≤
      N00 v * u1 ^ 2 + 2 * N01 v * u1 * ρ * v2 +
        ρ ^ 2 * (N11 v * v2 ^ 2 + N22 v * v3 ^ 2 + 2 * N23 v * v3 * v4 + N33 v * v4 ^ 2) := by
    have h1 : ((fdiv (400 * ctx.N00_lo) 841 : ℤ) : ℝ) / S ≤ (400 / 841 : ℝ) * N00 v := by
      have hf := div_le_div_of_nonneg_right (fdiv_le (400 * ctx.N00_lo) 841 (by norm_num)) hS.le
      have heq : (((400 * ctx.N00_lo : ℤ) : ℝ) / ((841 : ℤ) : ℝ)) / S = (400 / 841 : ℝ) * ((ctx.N00_lo : ℝ) / S) := by
        push_cast; ring
      exact (hf.trans_eq heq).trans (mul_le_mul_of_nonneg_left hctx.2.1 (by norm_num))
    have h2 : |N01 v| ≤ (ivMaxAbs ctx.N01_iv : ℝ) / S :=
      abs_le_ivMaxAbs hctx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hsub : (uNu_lb : ℝ) / S = ((fdiv (400 * ctx.N00_lo) 841 : ℤ) : ℝ) / S - (ivMaxAbs ctx.N01_iv : ℝ) / S := by
      dsimp only [uNu_lb]; push_cast; ring
    rw [hsub]; linarith only [h1, h2, huNu_real]
  set d : Count 4 → ℝ := fun k ↦ u1 * h1 v k + ρ * (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k)
  have hS0_le : (∑ k : Count 4, wtR3 v k * d k ^ 2) ≤ (S0_ub : ℝ) / (S : ℝ) := by
    have hG00_hi := hctx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
    have hG01_abs := abs_le_ivMaxAbs hctx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h1 : (441 / 841 : ℝ) + (400 / 841 : ℝ) * Gmat v (h1 v) (h1 v) ≤
        ((cdiv (441 * S + 400 * ctx.G00_iv.2) 841 : ℤ) : ℝ) / S := by
      have hm : (441 / 841 : ℝ) + (400 / 841 : ℝ) * Gmat v (h1 v) (h1 v) ≤
          (((441 * S + 400 * ctx.G00_iv.2 : ℤ) : ℝ) / 841) / S := by
        have hlin : (((441 * S + 400 * ctx.G00_iv.2 : ℤ) : ℝ) / 841) / S =
            (441 / 841 : ℝ) + (400 / 841 : ℝ) * ((ctx.G00_iv.2 : ℝ) / S) := by
          push_cast; field_simp [hS.ne']
        have hmul400 := mul_le_mul_of_nonneg_left hG00_hi (by norm_num : (0 : ℝ) ≤ 400 / 841)
        linarith only [hlin, hmul400]
      exact hm.trans (div_le_div_of_nonneg_right (by simpa using le_cdiv (441 * S + 400 * ctx.G00_iv.2) 841 (by norm_num)) hS.le)
    have hadd : (S0_ub : ℝ) / S = ((cdiv (441 * S + 400 * ctx.G00_iv.2) 841 : ℤ) : ℝ) / S + (ivMaxAbs ctx.G01_iv : ℝ) / S := by
      dsimp only [S0_ub]; push_cast; ring
    rw [hadd]; linarith only [hS0_real, h1, hG01_abs]
  -- Pick slice j ∈ {0, ..., 31} containing t ∈ [0, 1]:
  obtain ⟨j, hj_lt, htL, htR⟩ : ∃ j : Nat, j < 32 ∧ (j : ℝ) / 32 ≤ t ∧ t ≤ ((j : ℝ) + 1) / 32 := by
    by_cases htop : t = 1
    · refine ⟨31, by omega, ?_, ?_⟩ <;> rw [htop] <;> norm_num
    · have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 htop
      let j := ⌊t * 32⌋₊
      have hj32 : j < 32 := (Nat.floor_lt (by positivity)).mpr (by norm_num; linarith only [ht_lt1])
      refine ⟨j, hj32, ?_, ?_⟩
      · exact (div_le_iff₀ (by norm_num)).mpr (Nat.floor_le (by positivity))
      · exact (le_div_iff₀ (by norm_num)).mpr (Nat.lt_floor_add_one (t * 32)).le
  have hslice := checkHiSlices_get hok hj_lt
  unfold checkHiSlice at hslice
  set kt : ℤ := (j : ℤ)
  have hkt0 : 0 ≤ kt := Int.natCast_nonneg j
  have hkt0R : (0 : ℝ) ≤ (kt : ℝ) := by exact_mod_cast hkt0
  have hkt31 : kt ≤ 31 := by dsimp only [kt]; omega
  have hden_kt : 0 < 1024 + kt * kt := by positivity
  have hden_kt1 : 0 < 1024 + (kt + 1) * (kt + 1) := by positivity
  rcases peelBindZBool hslice with ⟨x_hi, hx_hi_eq, hslice⟩
  rcases peelBindZBool hslice with ⟨y_lo, hy_lo_eq, hslice⟩
  rcases peelBindZBool hslice with ⟨y_hi, hy_hi_eq, hslice⟩
  rcases peelBindZBool hslice with ⟨y2_lo, hy2_lo_eq, hslice⟩
  rcases peelBindIvBool hslice with ⟨r0, hr0_eq, hslice⟩
  rcases peelBindIvBool hslice with ⟨r1, hr1_eq, hslice⟩
  rcases peelBindIvBool hslice with ⟨r2, hr2_eq, hslice⟩
  rcases peelBindIvBool hslice with ⟨r3, hr3_eq, hslice⟩
  rcases peelBindIvBool hslice with ⟨r4, hr4_eq, hslice⟩
  rcases peelBindZBool hslice with ⟨max_p, hmax_p_eq, hslice⟩
  rcases peelBindZBool hslice with ⟨pen_sum, hpen_sum_eq, hslice⟩
  rcases peelBindZBool hslice with ⟨pen, hpen_eq, hslice⟩
  set x := stereoG t
  set y := stereoF t
  have hx0 : 0 ≤ x := by
    dsimp only [x]; unfold stereoG
    exact div_nonneg (by nlinarith only [ht0, ht1]) (by positivity)
  have hy0 : 0 ≤ y := by
    dsimp only [y]; unfold stereoF
    exact div_nonneg (by linarith only [ht0]) (by positivity)
  have hx_le : x ≤ (x_hi : ℝ) / S := by
    have h1 : x ≤ stereoG ((kt : ℝ) / 32) :=
      stereoG_anti_01 (div_nonneg hkt0R (by norm_num)) (by simpa [kt] using htL)
    have h2 : stereoG ((kt : ℝ) / 32) = (((1024 - kt * kt) * S : ℤ) : ℝ) / ((1024 + kt * kt : ℤ) : ℝ) / S := by
      unfold stereoG; push_cast
      have hd1 : 1 + ((kt : ℝ) / 32) ^ 2 ≠ 0 := by positivity
      have hd2 : (1024 : ℝ) + (kt : ℝ) * (kt : ℝ) ≠ 0 := by positivity
      field_simp [hS.ne', hd1, hd2]; ring
    rw [h2] at h1; rw [← hx_hi_eq]
    exact h1.trans (div_le_div_of_nonneg_right (le_cdiv _ _ hden_kt) hS.le)
  have hy_ge : (y_lo : ℝ) / S ≤ y := by
    have h1 : stereoF ((kt : ℝ) / 32) ≤ y :=
      stereoF_mono_01 (div_nonneg hkt0R (by norm_num)) (by simpa [kt] using htL) ht1
    have h2 : stereoF ((kt : ℝ) / 32) = (((64 * kt * S : ℤ) : ℝ) / ((1024 + kt * kt : ℤ) : ℝ)) / S := by
      unfold stereoF; push_cast
      have hd1 : 1 + ((kt : ℝ) / 32) ^ 2 ≠ 0 := by positivity
      have hd2 : (1024 : ℝ) + (kt : ℝ) * (kt : ℝ) ≠ 0 := by positivity
      field_simp [hS.ne', hd1, hd2]; ring
    rw [← hy_lo_eq]
    exact ((div_le_div_of_nonneg_right (fdiv_le _ _ hden_kt) hS.le).trans_eq h2.symm).trans h1
  have hy_le : y ≤ (y_hi : ℝ) / S := by
    have hj31 : (kt : ℝ) ≤ 31 := by exact_mod_cast hkt31
    have h1 : y ≤ stereoF (((kt : ℝ) + 1) / 32) :=
      stereoF_mono_01 ht0 (by simpa [kt] using htR) (by rw [div_le_one (by norm_num)]; linarith only [hj31])
    have h2 : stereoF (((kt : ℝ) + 1) / 32) = (((64 * (kt + 1) * S : ℤ) : ℝ) / ((1024 + (kt + 1) * (kt + 1) : ℤ) : ℝ)) / S := by
      unfold stereoF; push_cast
      have hd1 : 1 + (((kt : ℝ) + 1) / 32) ^ 2 ≠ 0 := by positivity
      have hd2 : (1024 : ℝ) + ((kt : ℝ) + 1) * ((kt : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hS.ne', hd1, hd2]; ring
    rw [h2] at h1; rw [← hy_hi_eq]
    exact h1.trans (div_le_div_of_nonneg_right (le_cdiv _ _ hden_kt1) hS.le)
  have hy2_ge : (y2_lo : ℝ) / S ≤ y ^ 2 := by
    have hylo0 : 0 ≤ y_lo := by
      rw [← hy_lo_eq]
      exact Int.ediv_nonneg (mul_nonneg (mul_nonneg (by norm_num) hkt0) hSi.le) hden_kt.le
    have h1 := div_le_div_of_nonneg_right (fdiv_le (y_lo * y_lo) S hSi) hS.le
    have h2 : ((y_lo : ℝ) / S) ^ 2 ≤ y ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (by exact_mod_cast hylo0) hS.le) hy_ge 2
    rw [← hy2_lo_eq]
    refine (h1.trans_eq ?_).trans h2
    push_cast; field_simp [hS.ne']
  obtain ⟨hdm0_0, hdm0_le⟩ := dmaxHiOf_sound hctx 0
  obtain ⟨hdm1_0, hdm1_le⟩ := dmaxHiOf_sound hctx 1
  obtain ⟨hdm2_0, hdm2_le⟩ := dmaxHiOf_sound hctx 2
  obtain ⟨hdm3_0, hdm3_le⟩ := dmaxHiOf_sound hctx 3
  obtain ⟨hdm4_0, hdm4_le⟩ := dmaxHiOf_sound hctx 4
  obtain ⟨m0, hp0_0, hP0, hpen0⟩ := hiPerk_sound hb_lt hctx 0 hx0 hx_le hy0 hy_le hdm0_0 ((hd_abs_real 0).trans hdm0_le)
  obtain ⟨m1, hp0_1, hP1, hpen1⟩ := hiPerk_sound hb_lt hctx 1 hx0 hx_le hy0 hy_le hdm1_0 ((hd_abs_real 1).trans hdm1_le)
  obtain ⟨m2, hp0_2, hP2, hpen2⟩ := hiPerk_sound hb_lt hctx 2 hx0 hx_le hy0 hy_le hdm2_0 ((hd_abs_real 2).trans hdm2_le)
  obtain ⟨m3, hp0_3, hP3, hpen3⟩ := hiPerk_sound hb_lt hctx 3 hx0 hx_le hy0 hy_le hdm3_0 ((hd_abs_real 3).trans hdm3_le)
  obtain ⟨m4, hp0_4, hP4, hpen4⟩ := hiPerk_sound hb_lt hctx 4 hx0 hx_le hy0 hy_le hdm4_0 ((hd_abs_real 4).trans hdm4_le)
  let mVec : Count 4 → ℤ := ![m0, m1, m2, m3, m4]
  refine stereo_of_tangent_gap_nonneg v hb7 hb_lt hu hv mVec ?_
  dsimp only at hP0 hpen0 hP1 hpen1 hP2 hpen2 hP3 hpen3 hP4 hpen4 ⊢
  rw [show hiPerk ctx x_hi y_hi (dmaxHiOf ctx 0) 0 = r0 from hr0_eq] at hp0_0 hP0 hpen0
  rw [show hiPerk ctx x_hi y_hi (dmaxHiOf ctx 1) 1 = r1 from hr1_eq] at hp0_1 hP1 hpen1
  rw [show hiPerk ctx x_hi y_hi (dmaxHiOf ctx 2) 2 = r2 from hr2_eq] at hp0_2 hP2 hpen2
  rw [show hiPerk ctx x_hi y_hi (dmaxHiOf ctx 3) 3 = r3 from hr3_eq] at hp0_3 hP3 hpen3
  rw [show hiPerk ctx x_hi y_hi (dmaxHiOf ctx 4) 4 = r4 from hr4_eq] at hp0_4 hP4 hpen4
  set s := (1 - v.b) / v.b
  let Pk (k : Count 4) : ℝ :=
    (1 + s) * (((Real.exp ((mVec k : ℝ) * s / 40) - 1) / s) * (1 - s / 2) +
      (Real.exp ((mVec k : ℝ) * (s - 2) / 40) - 1) / 2) +
    (1 + s) / 2 * Real.exp ((mVec k : ℝ) * (s - 2) / 40) * ((x + y * (d k / v.g k)) ^ 2 - 1)
  have hsum_pen1 : (∑ k : Count 4, wtR3 v k * d k ^ 2 * Pk k) ≤ (pen_sum : ℝ) / S := by
    rw [Fin.sum_univ_five]
    dsimp only [Pk, mVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hcast : (pen_sum : ℝ) / S = (r0.2 : ℝ) / S + (r1.2 : ℝ) / S + (r2.2 : ℝ) / S + (r3.2 : ℝ) / S + (r4.2 : ℝ) / S := by
      rw [← hpen_sum_eq]; push_cast; ring
    rw [hcast]
    linarith only [hpen0, hpen1, hpen2, hpen3, hpen4]
  have hsum_pen2 : (∑ k : Count 4, wtR3 v k * d k ^ 2 * Pk k) ≤ ((cdiv (S0_ub * max_p) S : ℤ) : ℝ) / S := by
    have hm0 : r0.1 ≤ max_p := by rw [← hmax_p_eq]; exact le_max_left _ _
    have hm1 : r1.1 ≤ max_p := by rw [← hmax_p_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
    have hm2 : r2.1 ≤ max_p := by rw [← hmax_p_eq]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hm3 : r3.1 ≤ max_p := by rw [← hmax_p_eq]; exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hm4 : r4.1 ≤ max_p := by rw [← hmax_p_eq]; exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have q0 := mul_le_mul_of_nonneg_left (hP0.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hm0 : (r0.1 : ℝ) ≤ (max_p : ℝ)) hS.le)) (mul_nonneg (wtR3_pos v 0).le (sq_nonneg (d 0)))
    have q1 := mul_le_mul_of_nonneg_left (hP1.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hm1 : (r1.1 : ℝ) ≤ (max_p : ℝ)) hS.le)) (mul_nonneg (wtR3_pos v 1).le (sq_nonneg (d 1)))
    have q2 := mul_le_mul_of_nonneg_left (hP2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hm2 : (r2.1 : ℝ) ≤ (max_p : ℝ)) hS.le)) (mul_nonneg (wtR3_pos v 2).le (sq_nonneg (d 2)))
    have q3 := mul_le_mul_of_nonneg_left (hP3.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hm3 : (r3.1 : ℝ) ≤ (max_p : ℝ)) hS.le)) (mul_nonneg (wtR3_pos v 3).le (sq_nonneg (d 3)))
    have q4 := mul_le_mul_of_nonneg_left (hP4.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hm4 : (r4.1 : ℝ) ≤ (max_p : ℝ)) hS.le)) (mul_nonneg (wtR3_pos v 4).le (sq_nonneg (d 4)))
    have h1 : (∑ k : Count 4, wtR3 v k * d k ^ 2 * Pk k) ≤ (∑ k : Count 4, wtR3 v k * d k ^ 2) * ((max_p : ℝ) / S) := by
      rw [Fin.sum_univ_five, Fin.sum_univ_five]
      dsimp only [Pk, mVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith only [q0, q1, q2, q3, q4]
    have hmax_nn : 0 ≤ (max_p : ℝ) / S :=
      div_nonneg (by exact_mod_cast (hp0_0.trans hm0)) hS.le
    have h2 := mul_le_mul_of_nonneg_right hS0_le hmax_nn
    have hc := div_le_div_of_nonneg_right (le_cdiv (S0_ub * max_p) S hSi) hS.le
    have h3 : ((S0_ub : ℝ) / S) * ((max_p : ℝ) / S) = (((S0_ub * max_p : ℤ) : ℝ) / S) / S := by
      rw [Int.cast_mul]; ring
    linarith only [h1, h2, h3, hc]
  have hsum_pen : (∑ k : Count 4, wtR3 v k * d k ^ 2 * Pk k) ≤ (pen : ℝ) / S := by
    have : (pen : ℝ) / S = min ((pen_sum : ℝ) / S) (((cdiv (S0_ub * max_p) S : ℤ) : ℝ) / S) := by
      rw [← hpen_eq, Int.cast_min, min_div_div_right hS.le]
    rw [this]; exact le_min hsum_pen1 hsum_pen2
  have hpos_gap : (0 : ℝ) < ((y2_lo + uNu_lb - pen : ℤ) : ℝ) / S := by
    rw [decide_eq_true_eq] at hslice
    exact div_pos (Int.cast_pos.mpr hslice) hS
  have hcast_gap : ((y2_lo + uNu_lb - pen : ℤ) : ℝ) / S = (y2_lo : ℝ) / S + (uNu_lb : ℝ) / S - (pen : ℝ) / S := by
    rw [Int.cast_sub, Int.cast_add]; ring
  change 0 ≤ y ^ 2 + _ - ∑ k : Count 4, wtR3 v k * d k ^ 2 * Pk k
  linarith only [hpos_gap, hcast_gap, hy2_ge, huNu_le, hsum_pen]

/-! #### 5B. Generic 3D Box-Subdivision Tree & Initial Grid Combinators -/

def checkTree3D (leafFn : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool) :
    Nat → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool
  | 0, pw, rw, Dw, pz, rz, Dz, pt, rt, Dt =>
    leafFn pw rw Dw pz rz Dz pt rt Dt
  | fuel + 1, pw, rw, Dw, pz, rz, Dz, pt, rt, Dt =>
    if leafFn pw rw Dw pz rz Dz pt rt Dt then true
    else if rw * Dz ≥ rz * Dw && rw * Dt ≥ 2 * rt * Dw then
      bindZ (2 * pw - rw) fun pwL => bindZ (2 * pw + rw) fun pwR => bindZ (2 * Dw) fun Dw2 =>
      checkTree3D leafFn fuel pwL rw Dw2 pz rz Dz pt rt Dt &&
      checkTree3D leafFn fuel pwR rw Dw2 pz rz Dz pt rt Dt
    else if rz * Dt ≥ 2 * rt * Dz then
      bindZ (2 * pz - rz) fun pzL => bindZ (2 * pz + rz) fun pzR => bindZ (2 * Dz) fun Dz2 =>
      checkTree3D leafFn fuel pw rw Dw pzL rz Dz2 pt rt Dt &&
      checkTree3D leafFn fuel pw rw Dw pzR rz Dz2 pt rt Dt
    else
      bindZ (2 * pt - rt) fun ptL => bindZ (2 * pt + rt) fun ptR => bindZ (2 * Dt) fun Dt2 =>
      checkTree3D leafFn fuel pw rw Dw pz rz Dz ptL rt Dt2 &&
      checkTree3D leafFn fuel pw rw Dw pz rz Dz ptR rt Dt2

private theorem split_box_inv {p r D : ℤ} (hD : 0 < D) (hr : 0 ≤ r) (hpD : |p| + r ≤ D) :
    0 < 2 * D ∧ |2 * p - r| + r ≤ 2 * D ∧ |2 * p + r| + r ≤ 2 * D := by
  have hpD' : |p| ≤ D - r := by omega
  rw [abs_le] at hpD'
  refine ⟨by omega, ?_, ?_⟩
  · have : |2 * p - r| ≤ 2 * D - r := by rw [abs_le]; omega
    omega
  · have : |2 * p + r| ≤ 2 * D - r := by rw [abs_le]; omega
    omega

private theorem split_box_cover {p r D : ℤ} {u : ℝ} (hD : 0 < D)
    (hL : ((p - r : ℤ) : ℝ) / (D : ℝ) ≤ u) (hR : u ≤ ((p + r : ℤ) : ℝ) / (D : ℝ)) :
    ((((2 * p - r) - r : ℤ) : ℝ) / ((2 * D : ℤ) : ℝ) ≤ u ∧
     u ≤ (((2 * p - r) + r : ℤ) : ℝ) / ((2 * D : ℤ) : ℝ)) ∨
    ((((2 * p + r) - r : ℤ) : ℝ) / ((2 * D : ℤ) : ℝ) ≤ u ∧
     u ≤ (((2 * p + r) + r : ℤ) : ℝ) / ((2 * D : ℤ) : ℝ)) := by
  have hDR : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD
  push_cast at hL hR ⊢
  have eLL : (2 * (p : ℝ) - (r : ℝ) - (r : ℝ)) / (2 * (D : ℝ)) = ((p : ℝ) - (r : ℝ)) / (D : ℝ) := by
    field_simp [hDR.ne']; ring
  have eLR : (2 * (p : ℝ) - (r : ℝ) + (r : ℝ)) / (2 * (D : ℝ)) = (p : ℝ) / (D : ℝ) := by
    field_simp [hDR.ne']; ring
  have eRL : (2 * (p : ℝ) + (r : ℝ) - (r : ℝ)) / (2 * (D : ℝ)) = (p : ℝ) / (D : ℝ) := by
    field_simp [hDR.ne']; ring
  have eRR : (2 * (p : ℝ) + (r : ℝ) + (r : ℝ)) / (2 * (D : ℝ)) = ((p : ℝ) + (r : ℝ)) / (D : ℝ) := by
    field_simp [hDR.ne']; ring
  rw [eLL, eLR, eRL, eRR]
  rcases le_total u ((p : ℝ) / (D : ℝ)) with hu | hu
  · exact Or.inl ⟨hL, hu⟩
  · exact Or.inr ⟨hu, hR⟩

theorem checkTree3D_sound
    {leafFn : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool}
    {P : ℝ → ℝ → ℝ → Prop}
    (hleaf : ∀ pw rw Dw pz rz Dz pt rt Dt : ℤ,
      0 < Dw → 0 ≤ rw → |pw| + rw ≤ Dw →
      0 < Dz → 0 ≤ rz → |pz| + rz ≤ Dz →
      0 < Dt → 0 ≤ rt → |pt| + rt ≤ Dt →
      leafFn pw rw Dw pz rz Dz pt rt Dt = true →
      ∀ w z t : ℝ,
        ((pw - rw : ℤ) : ℝ) / (Dw : ℝ) ≤ w → w ≤ ((pw + rw : ℤ) : ℝ) / (Dw : ℝ) →
        ((pz - rz : ℤ) : ℝ) / (Dz : ℝ) ≤ z → z ≤ ((pz + rz : ℤ) : ℝ) / (Dz : ℝ) →
        ((pt - rt : ℤ) : ℝ) / (Dt : ℝ) ≤ t → t ≤ ((pt + rt : ℤ) : ℝ) / (Dt : ℝ) →
        P w z t)
    (fuel : Nat) {pw rw Dw pz rz Dz pt rt Dt : ℤ}
    (hDw : 0 < Dw) (hrw : 0 ≤ rw) (hpwD : |pw| + rw ≤ Dw)
    (hDz : 0 < Dz) (hrz : 0 ≤ rz) (hpzD : |pz| + rz ≤ Dz)
    (hDt : 0 < Dt) (hrt : 0 ≤ rt) (hptD : |pt| + rt ≤ Dt)
    (hok : checkTree3D leafFn fuel pw rw Dw pz rz Dz pt rt Dt = true)
    {w z t : ℝ}
    (hwL : ((pw - rw : ℤ) : ℝ) / (Dw : ℝ) ≤ w) (hwR : w ≤ ((pw + rw : ℤ) : ℝ) / (Dw : ℝ))
    (hzL : ((pz - rz : ℤ) : ℝ) / (Dz : ℝ) ≤ z) (hzR : z ≤ ((pz + rz : ℤ) : ℝ) / (Dz : ℝ))
    (htL : ((pt - rt : ℤ) : ℝ) / (Dt : ℝ) ≤ t) (htR : t ≤ ((pt + rt : ℤ) : ℝ) / (Dt : ℝ)) :
    P w z t := by
  induction fuel generalizing pw rw Dw pz rz Dz pt rt Dt with
  | zero =>
    exact hleaf pw rw Dw pz rz Dz pt rt Dt hDw hrw hpwD hDz hrz hpzD hDt hrt hptD hok w z t hwL hwR hzL hzR htL htR
  | succ fuel ih =>
    unfold checkTree3D at hok
    by_cases hl : leafFn pw rw Dw pz rz Dz pt rt Dt = true
    · exact hleaf pw rw Dw pz rz Dz pt rt Dt hDw hrw hpwD hDz hrz hpzD hDt hrt hptD hl w z t hwL hwR hzL hzR htL htR
    · simp only [hl, Bool.false_eq_true, ↓reduceIte, bindZ_eq] at hok
      split_ifs at hok with hsplitW hsplitZ
      · simp only [Bool.and_eq_true] at hok
        obtain ⟨hDw2, hpwL, hpwR⟩ := split_box_inv hDw hrw hpwD
        rcases split_box_cover hDw hwL hwR with ⟨hL, hR⟩ | ⟨hL, hR⟩
        · exact ih hDw2 hrw hpwL hDz hrz hpzD hDt hrt hptD hok.1 hL hR hzL hzR htL htR
        · exact ih hDw2 hrw hpwR hDz hrz hpzD hDt hrt hptD hok.2 hL hR hzL hzR htL htR
      · simp only [Bool.and_eq_true] at hok
        obtain ⟨hDz2, hpzL, hpzR⟩ := split_box_inv hDz hrz hpzD
        rcases split_box_cover hDz hzL hzR with ⟨hL, hR⟩ | ⟨hL, hR⟩
        · exact ih hDw hrw hpwD hDz2 hrz hpzL hDt hrt hptD hok.1 hwL hwR hL hR htL htR
        · exact ih hDw hrw hpwD hDz2 hrz hpzR hDt hrt hptD hok.2 hwL hwR hL hR htL htR
      · simp only [Bool.and_eq_true] at hok
        obtain ⟨hDt2, hptL, hptR⟩ := split_box_inv hDt hrt hptD
        rcases split_box_cover hDt htL htR with ⟨hL, hR⟩ | ⟨hL, hR⟩
        · exact ih hDw hrw hpwD hDz hrz hpzD hDt2 hrt hptL hok.1 hwL hwR hzL hzR hL hR
        · exact ih hDw hrw hpwD hDz hrz hpzD hDt2 hrt hptR hok.2 hwL hwR hzL hzR hL hR

def checkGrid2x2x2 (leafFn : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool) (fuel : Nat) : Bool :=
  let go (iw iz it : ℤ) :=
    checkTree3D leafFn fuel (2 * iw - 1) 1 2 (2 * iz - 1) 1 2 (2 * it + 1) 1 4
  go 0 0 0 && go 0 0 1 && go 0 1 0 && go 0 1 1 &&
  go 1 0 0 && go 1 0 1 && go 1 1 0 && go 1 1 1

theorem checkGrid2x2x2_sound
    {leafFn : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool}
    {P : ℝ → ℝ → ℝ → Prop}
    (hleaf : ∀ pw rw Dw pz rz Dz pt rt Dt : ℤ,
      0 < Dw → 0 ≤ rw → |pw| + rw ≤ Dw →
      0 < Dz → 0 ≤ rz → |pz| + rz ≤ Dz →
      0 < Dt → 0 ≤ rt → |pt| + rt ≤ Dt →
      leafFn pw rw Dw pz rz Dz pt rt Dt = true →
      ∀ w z t : ℝ,
        ((pw - rw : ℤ) : ℝ) / (Dw : ℝ) ≤ w → w ≤ ((pw + rw : ℤ) : ℝ) / (Dw : ℝ) →
        ((pz - rz : ℤ) : ℝ) / (Dz : ℝ) ≤ z → z ≤ ((pz + rz : ℤ) : ℝ) / (Dz : ℝ) →
        ((pt - rt : ℤ) : ℝ) / (Dt : ℝ) ≤ t → t ≤ ((pt + rt : ℤ) : ℝ) / (Dt : ℝ) →
        P w z t)
    (fuel : Nat) (hok : checkGrid2x2x2 leafFn fuel = true)
    {w z t : ℝ} (hwL : -1 ≤ w) (hwR : w ≤ 1) (hzL : -1 ≤ z) (hzR : z ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : P w z t := by
  unfold checkGrid2x2x2 at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨g000, g001⟩, g010⟩, g011⟩, g100⟩, g101⟩, g110⟩, g111⟩ := hok
  rcases le_total w 0 with hw0 | hw0 <;> rcases le_total z 0 with hz0 | hz0 <;> rcases le_total t (1 / 2 : ℝ) with ht2 | ht2
  · exact checkTree3D_sound hleaf fuel (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) g000 (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  · exact checkTree3D_sound hleaf fuel (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) g001 (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  · exact checkTree3D_sound hleaf fuel (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) g010 (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  · exact checkTree3D_sound hleaf fuel (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) g011 (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  · exact checkTree3D_sound hleaf fuel (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) g100 (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  · exact checkTree3D_sound hleaf fuel (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) g101 (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  · exact checkTree3D_sound hleaf fuel (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) g110 (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  · exact checkTree3D_sound hleaf fuel (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) g111 (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)

def checkGridRowT4 (leafFn : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool) (fuel : Nat) (iw iz : ℤ) : Bool :=
  let go (it : ℤ) := checkTree3D leafFn fuel (2 * iw - 3) 1 4 (2 * iz - 3) 1 4 (2 * it + 1) 1 8
  go 0 && go 1 && go 2 && go 3

def checkGridRowZ4 (leafFn : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool) (fuel : Nat) (iw : ℤ) : Bool :=
  checkGridRowT4 leafFn fuel iw 0 && checkGridRowT4 leafFn fuel iw 1 &&
  checkGridRowT4 leafFn fuel iw 2 && checkGridRowT4 leafFn fuel iw 3

def checkGrid4x4x4 (leafFn : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool) (fuel : Nat) : Bool :=
  checkGridRowZ4 leafFn fuel 0 && checkGridRowZ4 leafFn fuel 1 &&
  checkGridRowZ4 leafFn fuel 2 && checkGridRowZ4 leafFn fuel 3

private theorem checkGridRowT4_sound
    {leafFn : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool}
    {P : ℝ → ℝ → ℝ → Prop}
    (hleaf : ∀ pw rw Dw pz rz Dz pt rt Dt : ℤ,
      0 < Dw → 0 ≤ rw → |pw| + rw ≤ Dw →
      0 < Dz → 0 ≤ rz → |pz| + rz ≤ Dz →
      0 < Dt → 0 ≤ rt → |pt| + rt ≤ Dt →
      leafFn pw rw Dw pz rz Dz pt rt Dt = true →
      ∀ w z t : ℝ,
        ((pw - rw : ℤ) : ℝ) / (Dw : ℝ) ≤ w → w ≤ ((pw + rw : ℤ) : ℝ) / (Dw : ℝ) →
        ((pz - rz : ℤ) : ℝ) / (Dz : ℝ) ≤ z → z ≤ ((pz + rz : ℤ) : ℝ) / (Dz : ℝ) →
        ((pt - rt : ℤ) : ℝ) / (Dt : ℝ) ≤ t → t ≤ ((pt + rt : ℤ) : ℝ) / (Dt : ℝ) →
        P w z t)
    {fuel : Nat} {iw iz : ℤ}
    (hiw : |2 * iw - 3| + 1 ≤ 4) (hiz : |2 * iz - 3| + 1 ≤ 4)
    (hok : checkGridRowT4 leafFn fuel iw iz = true)
    {w z t : ℝ}
    (hwL : (((2 * iw - 3) - 1 : ℤ) : ℝ) / 4 ≤ w) (hwR : w ≤ (((2 * iw - 3) + 1 : ℤ) : ℝ) / 4)
    (hzL : (((2 * iz - 3) - 1 : ℤ) : ℝ) / 4 ≤ z) (hzR : z ≤ (((2 * iz - 3) + 1 : ℤ) : ℝ) / 4)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : P w z t := by
  unfold checkGridRowT4 at hok; simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨g0, g1⟩, g2⟩, g3⟩ := hok
  rcases le_total t (1 / 2 : ℝ) with ht2 | ht2
  · rcases le_total t (1 / 4 : ℝ) with ht4 | ht4
    · exact checkTree3D_sound hleaf fuel (by decide) (by decide) hiw (by decide) (by decide) hiz (by decide) (by decide) (by decide) g0 hwL hwR hzL hzR (by norm_num; linarith) (by norm_num; linarith)
    · exact checkTree3D_sound hleaf fuel (by decide) (by decide) hiw (by decide) (by decide) hiz (by decide) (by decide) (by decide) g1 hwL hwR hzL hzR (by norm_num; linarith) (by norm_num; linarith)
  · rcases le_total t (3 / 4 : ℝ) with ht4 | ht4
    · exact checkTree3D_sound hleaf fuel (by decide) (by decide) hiw (by decide) (by decide) hiz (by decide) (by decide) (by decide) g2 hwL hwR hzL hzR (by norm_num; linarith) (by norm_num; linarith)
    · exact checkTree3D_sound hleaf fuel (by decide) (by decide) hiw (by decide) (by decide) hiz (by decide) (by decide) (by decide) g3 hwL hwR hzL hzR (by norm_num; linarith) (by norm_num; linarith)

private theorem checkGridRowZ4_sound
    {leafFn : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool}
    {P : ℝ → ℝ → ℝ → Prop}
    (hleaf : ∀ pw rw Dw pz rz Dz pt rt Dt : ℤ,
      0 < Dw → 0 ≤ rw → |pw| + rw ≤ Dw →
      0 < Dz → 0 ≤ rz → |pz| + rz ≤ Dz →
      0 < Dt → 0 ≤ rt → |pt| + rt ≤ Dt →
      leafFn pw rw Dw pz rz Dz pt rt Dt = true →
      ∀ w z t : ℝ,
        ((pw - rw : ℤ) : ℝ) / (Dw : ℝ) ≤ w → w ≤ ((pw + rw : ℤ) : ℝ) / (Dw : ℝ) →
        ((pz - rz : ℤ) : ℝ) / (Dz : ℝ) ≤ z → z ≤ ((pz + rz : ℤ) : ℝ) / (Dz : ℝ) →
        ((pt - rt : ℤ) : ℝ) / (Dt : ℝ) ≤ t → t ≤ ((pt + rt : ℤ) : ℝ) / (Dt : ℝ) →
        P w z t)
    {fuel : Nat} {iw : ℤ} (hiw : |2 * iw - 3| + 1 ≤ 4)
    (hok : checkGridRowZ4 leafFn fuel iw = true)
    {w z t : ℝ}
    (hwL : (((2 * iw - 3) - 1 : ℤ) : ℝ) / 4 ≤ w) (hwR : w ≤ (((2 * iw - 3) + 1 : ℤ) : ℝ) / 4)
    (hzL : -1 ≤ z) (hzR : z ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : P w z t := by
  unfold checkGridRowZ4 at hok; simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨g0, g1⟩, g2⟩, g3⟩ := hok
  rcases le_total z 0 with hz0 | hz0
  · rcases le_total z (-1 / 2 : ℝ) with hz2 | hz2
    · exact checkGridRowT4_sound hleaf hiw (by decide) g0 hwL hwR (by norm_num; linarith) (by norm_num; linarith) ht0 ht1
    · exact checkGridRowT4_sound hleaf hiw (by decide) g1 hwL hwR (by norm_num; linarith) (by norm_num; linarith) ht0 ht1
  · rcases le_total z (1 / 2 : ℝ) with hz2 | hz2
    · exact checkGridRowT4_sound hleaf hiw (by decide) g2 hwL hwR (by norm_num; linarith) (by norm_num; linarith) ht0 ht1
    · exact checkGridRowT4_sound hleaf hiw (by decide) g3 hwL hwR (by norm_num; linarith) (by norm_num; linarith) ht0 ht1

theorem checkGrid4x4x4_sound
    {leafFn : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool}
    {P : ℝ → ℝ → ℝ → Prop}
    (hleaf : ∀ pw rw Dw pz rz Dz pt rt Dt : ℤ,
      0 < Dw → 0 ≤ rw → |pw| + rw ≤ Dw →
      0 < Dz → 0 ≤ rz → |pz| + rz ≤ Dz →
      0 < Dt → 0 ≤ rt → |pt| + rt ≤ Dt →
      leafFn pw rw Dw pz rz Dz pt rt Dt = true →
      ∀ w z t : ℝ,
        ((pw - rw : ℤ) : ℝ) / (Dw : ℝ) ≤ w → w ≤ ((pw + rw : ℤ) : ℝ) / (Dw : ℝ) →
        ((pz - rz : ℤ) : ℝ) / (Dz : ℝ) ≤ z → z ≤ ((pz + rz : ℤ) : ℝ) / (Dz : ℝ) →
        ((pt - rt : ℤ) : ℝ) / (Dt : ℝ) ≤ t → t ≤ ((pt + rt : ℤ) : ℝ) / (Dt : ℝ) →
        P w z t)
    (fuel : Nat) (hok : checkGrid4x4x4 leafFn fuel = true)
    {w z t : ℝ} (hwL : -1 ≤ w) (hwR : w ≤ 1) (hzL : -1 ≤ z) (hzR : z ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : P w z t := by
  unfold checkGrid4x4x4 at hok; simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨g0, g1⟩, g2⟩, g3⟩ := hok
  rcases le_total w 0 with hw0 | hw0
  · rcases le_total w (-1 / 2 : ℝ) with hw2 | hw2
    · exact checkGridRowZ4_sound hleaf (by decide) g0 (by norm_num; linarith) (by norm_num; linarith) hzL hzR ht0 ht1
    · exact checkGridRowZ4_sound hleaf (by decide) g1 (by norm_num; linarith) (by norm_num; linarith) hzL hzR ht0 ht1
  · rcases le_total w (1 / 2 : ℝ) with hw2 | hw2
    · exact checkGridRowZ4_sound hleaf (by decide) g2 (by norm_num; linarith) (by norm_num; linarith) hzL hzR ht0 ht1
    · exact checkGridRowZ4_sound hleaf (by decide) g3 (by norm_num; linarith) (by norm_num; linarith) hzL hzR ht0 ht1

/-! #### 5C. Band B (`8/17 ≤ |u1| ≤ 20/29`) and Band C (`|u1| ≤ 8/17`) 4D-Affine Evaluators -/

def midPerk (ctx : R3Ctx) (u1_4 rho_4 xA yA v2 v3 v4 : IAff4) (k : Count 4) : IAff4 :=
  bindA4 (a4Add (a4Mul (ctx.h2_4.get k) v2)
    (a4Add (a4Mul (ctx.h3_4.get k) v3) (a4Mul (ctx.h4_4.get k) v4))) fun dp =>
  bindA4 (a4Add (a4Mul u1_4 (ctx.h1_4.get k)) (a4Mul rho_4 dp)) fun dk =>
  bindA4 (a4Add xA (a4Mul (ctx.inv_g4.get k) (a4Mul yA dk))) fun arg =>
  bindA4 (a4Sq arg) fun arg2 =>
  let te := ctx.tang.lookup (pickM ctx.thresh ((arg.c0 * arg.c0) / S) (-45))
  bindA4 (a4Add te.dab4 (a4Mul te.tb4 (a4Sub arg2 (a4Const 1)))) fun Pk =>
  a4Mul (ctx.wt4.get k) (a4Mul (a4Sq dk) Pk)

theorem midPerk_sound {ctx : R3Ctx} {v : Param} {ξ1 ξ2 ξ3 ξ4 : ℝ}
    {u1 ρ x y v2r v3r v4r : ℝ}
    (hξ : Cube4 ξ1 ξ2 ξ3 ξ4) (hctx : ctx.Valid v ξ4)
    {u1_4 rho_4 xA yA v2 v3 v4 : IAff4}
    (hu1 : u1_4.Mem ξ1 ξ2 ξ3 ξ4 u1) (hρ : rho_4.Mem ξ1 ξ2 ξ3 ξ4 ρ)
    (hx : xA.Mem ξ1 ξ2 ξ3 ξ4 x) (hy : yA.Mem ξ1 ξ2 ξ3 ξ4 y)
    (hv2 : v2.Mem ξ1 ξ2 ξ3 ξ4 v2r) (hv3 : v3.Mem ξ1 ξ2 ξ3 ξ4 v3r) (hv4 : v4.Mem ξ1 ξ2 ξ3 ξ4 v4r)
    (k : Count 4) :
    ∃ mk : ℤ,
      let s := (1 - v.b) / v.b
      let dk := u1 * h1 v k + ρ * (v2r * h2 v k + v3r * h3 v k + v4r * h4 v k)
      let tb := (1 + s) / 2 * Real.exp ((mk : ℝ) * (s - 2) / 40)
      let dab := (1 + s) * (((Real.exp ((mk : ℝ) * s / 40) - 1) / s) * (1 - s / 2) +
        (Real.exp ((mk : ℝ) * (s - 2) / 40) - 1) / 2)
      (midPerk ctx u1_4 rho_4 xA yA v2 v3 v4 k).Mem ξ1 ξ2 ξ3 ξ4
        (wtR3 v k * dk ^ 2 * (dab + tb * ((x + y * (dk / v.g k)) ^ 2 - 1))) := by
  obtain ⟨_, _, _, _, _, _, _, _, hwt4, _, hh1_4, hh2_4, hh3_4, hh4_4, hinv_g4, _, _, _, _, _,
    htang, _, _, _, _, _, _, _, _, _⟩ := hctx
  unfold midPerk; simp only [bindA4_eq]
  set dp := a4Add (a4Mul (ctx.h2_4.get k) v2)
    (a4Add (a4Mul (ctx.h3_4.get k) v3) (a4Mul (ctx.h4_4.get k) v4))
  set dkA := a4Add (a4Mul u1_4 (ctx.h1_4.get k)) (a4Mul rho_4 dp)
  set arg := a4Add xA (a4Mul (ctx.inv_g4.get k) (a4Mul yA dkA))
  set arg2 := a4Sq arg
  set te := ctx.tang.lookup (pickM ctx.thresh ((arg.c0 * arg.c0) / S) (-45))
  have hte : te.Valid v ξ4 := TangTree.lookup_valid htang _
  refine ⟨te.m, ?_⟩
  have hdp : dp.Mem ξ1 ξ2 ξ3 ξ4 (v2r * h2 v k + v3r * h3 v k + v4r * h4 v k) := by
    convert mem_a4Add (mem_a4Mul hξ (hh2_4 k ξ1 ξ2 ξ3) hv2)
      (mem_a4Add (mem_a4Mul hξ (hh3_4 k ξ1 ξ2 ξ3) hv3) (mem_a4Mul hξ (hh4_4 k ξ1 ξ2 ξ3) hv4)) using 1
    ring
  have hdk : dkA.Mem ξ1 ξ2 ξ3 ξ4 (u1 * h1 v k + ρ * (v2r * h2 v k + v3r * h3 v k + v4r * h4 v k)) :=
    mem_a4Add (mem_a4Mul hξ hu1 (hh1_4 k ξ1 ξ2 ξ3)) (mem_a4Mul hξ hρ hdp)
  set dk := u1 * h1 v k + ρ * (v2r * h2 v k + v3r * h3 v k + v4r * h4 v k)
  have harg : arg.Mem ξ1 ξ2 ξ3 ξ4 (x + y * (dk / v.g k)) := by
    convert mem_a4Add hx (mem_a4Mul hξ (hinv_g4 k ξ1 ξ2 ξ3) (mem_a4Mul hξ hy hdk)) using 1
    rw [div_eq_mul_inv]; ring
  have harg2 : arg2.Mem ξ1 ξ2 ξ3 ξ4 ((x + y * (dk / v.g k)) ^ 2) := mem_a4Sq hξ harg
  have h1c : (a4Const 1).Mem ξ1 ξ2 ξ3 ξ4 1 := by simpa using mem_a4Const 1 ξ1 ξ2 ξ3 ξ4
  have hPk := mem_a4Add (hte.2.2.2 ξ1 ξ2 ξ3)
    (mem_a4Mul hξ (hte.2.2.1 ξ1 ξ2 ξ3) (mem_a4Sub harg2 h1c))
  convert mem_a4Mul hξ (hwt4 k ξ1 ξ2 ξ3) (mem_a4Mul hξ (mem_a4Sq hξ hdk) hPk) using 1
  ring

def pythBandParams (bandIdx : Nat) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  if bandIdx == 0 then (8, 17, 3, 5, 4, 5, 15, 17)
  else (3, 5, 20, 29, 21, 29, 4, 5)

def evalMid4 (ctx : R3Ctx) (bandIdx : Nat) (sgn : ℤ)
    (pw rw Dw pz rz Dz pt rt Dt : ℤ) : Bool :=
  let (uL_n, uL_d, uR_n, uR_d, rL_n, rL_d, rR_n, rR_d) := pythBandParams bandIdx
  bindA4 (if 0 < sgn then a4Iv (fdiv (uL_n * S) uL_d) (cdiv (uR_n * S) uR_d)
          else a4Iv (-cdiv (uR_n * S) uR_d) (-fdiv (uL_n * S) uL_d)) fun u1_4 =>
  bindA4 (if 0 < sgn then a4Iv (fdiv (uL_n * rL_n * S) (uL_d * rL_d)) (cdiv (uR_n * rR_n * S) (uR_d * rR_d))
          else a4Iv (-cdiv (uR_n * rR_n * S) (uR_d * rR_d)) (-fdiv (uL_n * rL_n * S) (uL_d * rL_d))) fun ur_4 =>
  bindZ (fdiv (uL_n * uL_n * S) (uL_d * uL_d)) fun u1_sq_lo =>
  bindA4 (a4Iv (fdiv (rL_n * S) rL_d) (cdiv (rR_n * S) rR_d)) fun rho_4 =>
  bindA4 (a4Iv (fdiv (rL_n * rL_n * S) (rL_d * rL_d)) (cdiv (rR_n * rR_n * S) (rR_d * rR_d))) fun rho2_4 =>
  let (v2, rhow) := stereoFgA4 pw rw Dw 1
  let (sz, cz) := stereoFgA4 pz rz Dz 2
  let (yA, xA) := stereoFgA4 pt rt Dt 3
  bindA4 v2 fun v2 => bindA4 rhow fun rhow =>
  bindA4 sz fun sz => bindA4 cz fun cz =>
  bindA4 yA fun yA => bindA4 xA fun xA =>
  bindA4 (a4Mul rhow cz) fun v3 =>
  bindA4 (a4Mul rhow sz) fun v4 =>
  bindA4 (a4Sq yA) fun y2A =>
  bindA4 (a4Add (a4Mul ctx.N11_4 (a4Sq v2))
    (a4Add (a4Mul ctx.N22_4 (a4Sq v3))
      (a4Add (a4Scale (a4Mul ctx.N23_4 (a4Mul v3 v4)) 2 1)
             (a4Mul ctx.N33_4 (a4Sq v4))))) fun Nperp =>
  bindZ (fdiv (u1_sq_lo * ctx.N00_lo) S) fun u1_2_N00 =>
  bindA4 (a4Add y2A (a4Add ⟨u1_2_N00, 0, 0, 0, 0, 0⟩
    (a4Add (a4Scale (a4Mul ur_4 (a4Mul ctx.N01_4 v2)) 2 1)
           (a4Mul rho2_4 Nperp)))) fun gap0 =>
  bindA4 (a4Sub gap0 (midPerk ctx u1_4 rho_4 xA yA v2 v3 v4 0)) fun gap1 =>
  bindA4 (a4Sub gap1 (midPerk ctx u1_4 rho_4 xA yA v2 v3 v4 1)) fun gap2 =>
  bindA4 (a4Sub gap2 (midPerk ctx u1_4 rho_4 xA yA v2 v3 v4 2)) fun gap3 =>
  bindA4 (a4Sub gap3 (midPerk ctx u1_4 rho_4 xA yA v2 v3 v4 3)) fun gap4 =>
  bindA4 (a4Sub gap4 (midPerk ctx u1_4 rho_4 xA yA v2 v3 v4 4)) fun gap5 =>
  decide (0 < a4Lo gap5)

private theorem pyth_band_u1_rho_mem {bandIdx : Nat} {sgn : ℤ} {u1 ρ : ℝ}
    (hband : bandIdx = 0 ∨ bandIdx = 1) (hsgn : sgn = 1 ∨ sgn = -1)
    (hu : u1 ^ 2 + ρ ^ 2 = 1) (hρ0 : 0 ≤ ρ)
    (hu1_range :
      let (uL_n, uL_d, uR_n, uR_d, _, _, _, _) := pythBandParams bandIdx
      if 0 < sgn then (uL_n : ℝ) / (uL_d : ℝ) ≤ u1 ∧ u1 ≤ (uR_n : ℝ) / (uR_d : ℝ)
      else -((uR_n : ℝ) / (uR_d : ℝ)) ≤ u1 ∧ u1 ≤ -((uL_n : ℝ) / (uL_d : ℝ))) :
    let (uL_n, uL_d, uR_n, uR_d, rL_n, rL_d, rR_n, rR_d) := pythBandParams bandIdx
    ((fdiv (uL_n * uL_n * S) (uL_d * uL_d) : ℤ) : ℝ) / (S : ℝ) ≤ u1 ^ 2 ∧
    IvMem (if 0 < sgn then (fdiv (uL_n * S) uL_d, cdiv (uR_n * S) uR_d)
           else (-cdiv (uR_n * S) uR_d, -fdiv (uL_n * S) uL_d)) u1 ∧
    IvMem (if 0 < sgn then (fdiv (uL_n * rL_n * S) (uL_d * rL_d), cdiv (uR_n * rR_n * S) (uR_d * rR_d))
           else (-cdiv (uR_n * rR_n * S) (uR_d * rR_d), -fdiv (uL_n * rL_n * S) (uL_d * rL_d))) (u1 * ρ) ∧
    IvMem (fdiv (rL_n * S) rL_d, cdiv (rR_n * S) rR_d) ρ ∧
    IvMem (fdiv (rL_n * rL_n * S) (rL_d * rL_d), cdiv (rR_n * rR_n * S) (rR_d * rR_d)) (ρ ^ 2) := by
  have hS := S_real_pos
  have hf_le : ∀ (n d : ℤ), 0 < d → ((fdiv (n * S) d : ℤ) : ℝ) / S ≤ (n : ℝ) / (d : ℝ) :=
    fun n d hd ↦ (ivMem_const_rat n d hd).1
  have hc_ge : ∀ (n d : ℤ), 0 < d → (n : ℝ) / (d : ℝ) ≤ ((cdiv (n * S) d : ℤ) : ℝ) / S :=
    fun n d hd ↦ (ivMem_const_rat n d hd).2
  rcases hband with rfl | rfl <;> rcases hsgn with rfl | rfl <;>
    (dsimp only [pythBandParams] at hu1_range ⊢; norm_num at hu1_range ⊢)
  -- Case 1: band 0, sgn = 1 (u1 ∈ [8/17, 3/5], ρ ∈ [4/5, 15/17])
  · have hu1_2 : (64 / 289 : ℝ) ≤ u1 ^ 2 ∧ u1 ^ 2 ≤ 9 / 25 := ⟨by nlinarith, by nlinarith⟩
    have hρ2 : (16 / 25 : ℝ) ≤ ρ ^ 2 ∧ ρ ^ 2 ≤ 225 / 289 := ⟨by linarith, by linarith⟩
    have hρ : (4 / 5 : ℝ) ≤ ρ ∧ ρ ≤ 15 / 17 := ⟨by nlinarith, by nlinarith⟩
    have hur : (32 / 85 : ℝ) ≤ u1 * ρ ∧ u1 * ρ ≤ 45 / 85 :=
      ⟨by nlinarith [mul_le_mul hu1_range.1 hρ.1 (by norm_num) (by linarith)],
       by nlinarith [mul_le_mul hu1_range.2 hρ.2 hρ0 (by norm_num)]⟩
    refine ⟨(hf_le 64 289 (by norm_num)).trans (by norm_num; exact hu1_2.1),
      ⟨(hf_le 8 17 (by norm_num)).trans (by norm_num; exact hu1_range.1),
       hu1_range.2.trans (by simpa using hc_ge 3 5 (by norm_num))⟩,
      ⟨(hf_le 32 85 (by norm_num)).trans (by norm_num; exact hur.1),
       hur.2.trans (by simpa using hc_ge 45 85 (by norm_num))⟩,
      ⟨(hf_le 4 5 (by norm_num)).trans (by norm_num; exact hρ.1),
       hρ.2.trans (by simpa using hc_ge 15 17 (by norm_num))⟩,
      ⟨(hf_le 16 25 (by norm_num)).trans (by norm_num; exact hρ2.1),
       hρ2.2.trans (by simpa using hc_ge 225 289 (by norm_num))⟩⟩
  -- Case 2: band 0, sgn = -1 (u1 ∈ [-3/5, -8/17], ρ ∈ [4/5, 15/17])
  · have hu1_2 : (64 / 289 : ℝ) ≤ u1 ^ 2 ∧ u1 ^ 2 ≤ 9 / 25 := ⟨by nlinarith, by nlinarith⟩
    have hρ2 : (16 / 25 : ℝ) ≤ ρ ^ 2 ∧ ρ ^ 2 ≤ 225 / 289 := ⟨by linarith, by linarith⟩
    have hρ : (4 / 5 : ℝ) ≤ ρ ∧ ρ ≤ 15 / 17 := ⟨by nlinarith, by nlinarith⟩
    have hnu : (8 / 17 : ℝ) ≤ -u1 ∧ -u1 ≤ 3 / 5 := ⟨by linarith, by linarith⟩
    have hur : -(45 / 85 : ℝ) ≤ u1 * ρ ∧ u1 * ρ ≤ -(32 / 85 : ℝ) :=
      ⟨by nlinarith [mul_le_mul hnu.2 hρ.2 hρ0 (by norm_num)],
       by nlinarith [mul_le_mul hnu.1 hρ.1 (by norm_num) (by linarith)]⟩
    refine ⟨(hf_le 64 289 (by norm_num)).trans (by norm_num; exact hu1_2.1),
      ⟨by rw [Int.cast_neg, neg_div]; linarith [hc_ge 3 5 (by norm_num), hu1_range.1],
       by rw [Int.cast_neg, neg_div]; linarith [hf_le 8 17 (by norm_num), hu1_range.2]⟩,
      ⟨by rw [Int.cast_neg, neg_div]; linarith [hc_ge 45 85 (by norm_num), hur.1],
       by rw [Int.cast_neg, neg_div]; linarith [hf_le 32 85 (by norm_num), hur.2]⟩,
      ⟨(hf_le 4 5 (by norm_num)).trans (by norm_num; exact hρ.1),
       hρ.2.trans (by simpa using hc_ge 15 17 (by norm_num))⟩,
      ⟨(hf_le 16 25 (by norm_num)).trans (by norm_num; exact hρ2.1),
       hρ2.2.trans (by simpa using hc_ge 225 289 (by norm_num))⟩⟩
  -- Case 3: band 1, sgn = 1 (u1 ∈ [3/5, 20/29], ρ ∈ [21/29, 4/5])
  · have hu1_2 : (9 / 25 : ℝ) ≤ u1 ^ 2 ∧ u1 ^ 2 ≤ 400 / 841 := ⟨by nlinarith, by nlinarith⟩
    have hρ2 : (441 / 841 : ℝ) ≤ ρ ^ 2 ∧ ρ ^ 2 ≤ 16 / 25 := ⟨by linarith, by linarith⟩
    have hρ : (21 / 29 : ℝ) ≤ ρ ∧ ρ ≤ 4 / 5 := ⟨by nlinarith, by nlinarith⟩
    have hur : (63 / 145 : ℝ) ≤ u1 * ρ ∧ u1 * ρ ≤ 80 / 145 :=
      ⟨by nlinarith [mul_le_mul hu1_range.1 hρ.1 (by norm_num) (by linarith)],
       by nlinarith [mul_le_mul hu1_range.2 hρ.2 hρ0 (by norm_num)]⟩
    refine ⟨(hf_le 9 25 (by norm_num)).trans (by norm_num; exact hu1_2.1),
      ⟨(hf_le 3 5 (by norm_num)).trans (by norm_num; exact hu1_range.1),
       hu1_range.2.trans (by simpa using hc_ge 20 29 (by norm_num))⟩,
      ⟨(hf_le 63 145 (by norm_num)).trans (by norm_num; exact hur.1),
       hur.2.trans (by simpa using hc_ge 80 145 (by norm_num))⟩,
      ⟨(hf_le 21 29 (by norm_num)).trans (by norm_num; exact hρ.1),
       hρ.2.trans (by simpa using hc_ge 4 5 (by norm_num))⟩,
      ⟨(hf_le 441 841 (by norm_num)).trans (by norm_num; exact hρ2.1),
       hρ2.2.trans (by simpa using hc_ge 16 25 (by norm_num))⟩⟩
  -- Case 4: band 1, sgn = -1 (u1 ∈ [-20/29, -3/5], ρ ∈ [21/29, 4/5])
  · have hu1_2 : (9 / 25 : ℝ) ≤ u1 ^ 2 ∧ u1 ^ 2 ≤ 400 / 841 := ⟨by nlinarith, by nlinarith⟩
    have hρ2 : (441 / 841 : ℝ) ≤ ρ ^ 2 ∧ ρ ^ 2 ≤ 16 / 25 := ⟨by linarith, by linarith⟩
    have hρ : (21 / 29 : ℝ) ≤ ρ ∧ ρ ≤ 4 / 5 := ⟨by nlinarith, by nlinarith⟩
    have hnu : (3 / 5 : ℝ) ≤ -u1 ∧ -u1 ≤ 20 / 29 := ⟨by linarith, by linarith⟩
    have hur : -(80 / 145 : ℝ) ≤ u1 * ρ ∧ u1 * ρ ≤ -(63 / 145 : ℝ) :=
      ⟨by nlinarith [mul_le_mul hnu.2 hρ.2 hρ0 (by norm_num)],
       by nlinarith [mul_le_mul hnu.1 hρ.1 (by norm_num) (by linarith)]⟩
    refine ⟨(hf_le 9 25 (by norm_num)).trans (by norm_num; exact hu1_2.1),
      ⟨by rw [Int.cast_neg, neg_div]; linarith [hc_ge 20 29 (by norm_num), hu1_range.1],
       by rw [Int.cast_neg, neg_div]; linarith [hf_le 3 5 (by norm_num), hu1_range.2]⟩,
      ⟨by rw [Int.cast_neg, neg_div]; linarith [hc_ge 80 145 (by norm_num), hur.1],
       by rw [Int.cast_neg, neg_div]; linarith [hf_le 63 145 (by norm_num), hur.2]⟩,
      ⟨(hf_le 21 29 (by norm_num)).trans (by norm_num; exact hρ.1),
       hρ.2.trans (by simpa using hc_ge 4 5 (by norm_num))⟩,
      ⟨(hf_le 441 841 (by norm_num)).trans (by norm_num; exact hρ2.1),
       hρ2.2.trans (by simpa using hc_ge 16 25 (by norm_num))⟩⟩

private theorem peelBindA4 {x : IAff4} {k : IAff4 → Bool} (h : bindA4 x k = true) :
    ∃ y : IAff4, x = y ∧ k y = true :=
  ⟨x, rfl, by rwa [bindA4_eq] at h⟩

private theorem peelBindZ {x : ℤ} {k : ℤ → Bool} (h : bindZ x k = true) :
    ∃ y : ℤ, x = y ∧ k y = true :=
  ⟨x, rfl, by rwa [bindZ_eq] at h⟩

theorem evalMid4_sound {ctx : R3Ctx} {v : Param} {ξ4 : ℝ}
    (hb7 : 7 / 10 ≤ v.b) (hb_lt : v.b < 1)
    (hξ4 : |ξ4| ≤ 1) (hctx : ctx.Valid v ξ4)
    {bandIdx : Nat} {sgn : ℤ}
    (hband : bandIdx = 0 ∨ bandIdx = 1) (hsgn : sgn = 1 ∨ sgn = -1)
    (pw rw Dw pz rz Dz pt rt Dt : ℤ)
    (hDw : 0 < Dw) (hrw : 0 ≤ rw) (hpwD : |pw| + rw ≤ Dw)
    (hDz : 0 < Dz) (hrz : 0 ≤ rz) (hpzD : |pz| + rz ≤ Dz)
    (hDt : 0 < Dt) (hrt : 0 ≤ rt) (hptD : |pt| + rt ≤ Dt)
    (hok : evalMid4 ctx bandIdx sgn pw rw Dw pz rz Dz pt rt Dt = true)
    (w z t : ℝ)
    (hwL : ((pw - rw : ℤ) : ℝ) / (Dw : ℝ) ≤ w) (hwR : w ≤ ((pw + rw : ℤ) : ℝ) / (Dw : ℝ))
    (hzL : ((pz - rz : ℤ) : ℝ) / (Dz : ℝ) ≤ z) (hzR : z ≤ ((pz + rz : ℤ) : ℝ) / (Dz : ℝ))
    (htL : ((pt - rt : ℤ) : ℝ) / (Dt : ℝ) ≤ t) (htR : t ≤ ((pt + rt : ℤ) : ℝ) / (Dt : ℝ))
    {u1 ρ : ℝ} (hu : u1 ^ 2 + ρ ^ 2 = 1) (hρ0 : 0 ≤ ρ)
    (hu1_range :
      let (uL_n, uL_d, uR_n, uR_d, _, _, _, _) := pythBandParams bandIdx
      if 0 < sgn then (uL_n : ℝ) / (uL_d : ℝ) ≤ u1 ∧ u1 ≤ (uR_n : ℝ) / (uR_d : ℝ)
      else -((uR_n : ℝ) / (uR_d : ℝ)) ≤ u1 ∧ u1 ≤ -((uL_n : ℝ) / (uL_d : ℝ))) :
    let s := (1 - v.b) / v.b
    let v2 := stereoF w
    let v3 := stereoG w * stereoG z
    let v4 := stereoG w * stereoF z
    let x := stereoG t
    let y := stereoF t
    let d (k : Count 4) := u1 * h1 v k + ρ * (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k)
    (1 + s) * ∑ k : Count 4, wtR3 v k * d k ^ 2 * |x + y * (d k / v.g k)| ^ s ≤
      1 + s * y ^ 2 := by
  have hS := S_real_pos
  have hSi := S_int_pos
  obtain ⟨ξ1, hξ1, hw_eq⟩ := exists_box_coord hDw hrw hwL hwR
  obtain ⟨ξ2, hξ2, hz_eq⟩ := exists_box_coord hDz hrz hzL hzR
  obtain ⟨ξ3, hξ3, ht_eq⟩ := exists_box_coord hDt hrt htL htR
  have hξ : Cube4 ξ1 ξ2 ξ3 ξ4 := ⟨hξ1, hξ2, hξ3, hξ4⟩
  have hbp := pyth_band_u1_rho_mem hband hsgn hu hρ0 hu1_range
  unfold evalMid4 at hok
  rcases hpeq : pythBandParams bandIdx with ⟨uL_n, uL_d, uR_n, uR_d, rL_n, rL_d, rR_n, rR_d⟩
  rw [hpeq] at hok hbp
  dsimp only at hok hbp
  obtain ⟨hu1_sq_iv, hu1_iv, hur_iv, hρ_iv, hρ2_iv⟩ := hbp
  rcases peelBindA4 hok with ⟨u1_4, hu1_4_eq, hok⟩
  rcases peelBindA4 hok with ⟨ur_4, hur_4_eq, hok⟩
  rcases peelBindZ hok with ⟨u1_sq_lo, hu1_sq_eq, hok⟩
  rcases peelBindA4 hok with ⟨rho_4, hρ_4_eq, hok⟩
  rcases peelBindA4 hok with ⟨rho2_4, hρ2_4_eq, hok⟩
  rcases peelBindA4 hok with ⟨v2A, hv2_eq, hok⟩
  rcases peelBindA4 hok with ⟨rhowA, hrhow_eq, hok⟩
  rcases peelBindA4 hok with ⟨szA, hsz_eq, hok⟩
  rcases peelBindA4 hok with ⟨czA, hcz_eq, hok⟩
  rcases peelBindA4 hok with ⟨yA, hy_eq, hok⟩
  rcases peelBindA4 hok with ⟨xA, hx_eq, hok⟩
  rcases peelBindA4 hok with ⟨v3A, hv3_eq, hok⟩
  rcases peelBindA4 hok with ⟨v4A, hv4_eq, hok⟩
  rcases peelBindA4 hok with ⟨y2A, hy2_eq, hok⟩
  rcases peelBindA4 hok with ⟨NperpA, hNp_eq, hok⟩
  rcases peelBindZ hok with ⟨u1_2_N00, hu12N_eq, hok⟩
  rcases peelBindA4 hok with ⟨gap0, hgap0_eq, hok⟩
  rcases peelBindA4 hok with ⟨gap1, hgap1_eq, hok⟩
  rcases peelBindA4 hok with ⟨gap2, hgap2_eq, hok⟩
  rcases peelBindA4 hok with ⟨gap3, hgap3_eq, hok⟩
  rcases peelBindA4 hok with ⟨gap4, hgap4_eq, hok⟩
  rcases peelBindA4 hok with ⟨gap5, hgap5_eq, hok⟩
  simp only [decide_eq_true_eq] at hok
  have hu1_4_mem : u1_4.Mem ξ1 ξ2 ξ3 ξ4 u1 := by
    rw [← hu1_4_eq]; split_ifs with h <;> (simp only [h, ↓reduceIte] at hu1_iv; exact mem_a4Iv hu1_iv _ _ _ _)
  have hur_4_mem : ur_4.Mem ξ1 ξ2 ξ3 ξ4 (u1 * ρ) := by
    rw [← hur_4_eq]; split_ifs with h <;> (simp only [h, ↓reduceIte] at hur_iv; exact mem_a4Iv hur_iv _ _ _ _)
  have hρ_4_mem : rho_4.Mem ξ1 ξ2 ξ3 ξ4 ρ := by rw [← hρ_4_eq]; exact mem_a4Iv hρ_iv _ _ _ _
  have hρ2_4_mem : rho2_4.Mem ξ1 ξ2 ξ3 ξ4 (ρ ^ 2) := by rw [← hρ2_4_eq]; exact mem_a4Iv hρ2_iv _ _ _ _
  obtain ⟨hv2_m', hrhow_m'⟩ := mem_stereoFgA4_1 (ξ2 := ξ2) (ξ3 := ξ3) (ξ4 := ξ4) hDw hrw hpwD hξ1 hw_eq
  obtain ⟨hsz_m', hcz_m'⟩ := mem_stereoFgA4_2 (ξ1 := ξ1) (ξ3 := ξ3) (ξ4 := ξ4) hDz hrz hpzD hξ2 hz_eq
  obtain ⟨hy_m', hx_m'⟩ := mem_stereoFgA4_3 (ξ1 := ξ1) (ξ2 := ξ2) (ξ4 := ξ4) hDt hrt hptD hξ3 ht_eq
  have hv2_m : v2A.Mem ξ1 ξ2 ξ3 ξ4 (stereoF w) := by rwa [← hv2_eq]
  have hrhow_m : rhowA.Mem ξ1 ξ2 ξ3 ξ4 (stereoG w) := by rwa [← hrhow_eq]
  have hsz_m : szA.Mem ξ1 ξ2 ξ3 ξ4 (stereoF z) := by rwa [← hsz_eq]
  have hcz_m : czA.Mem ξ1 ξ2 ξ3 ξ4 (stereoG z) := by rwa [← hcz_eq]
  have hy_m : yA.Mem ξ1 ξ2 ξ3 ξ4 (stereoF t) := by rwa [← hy_eq]
  have hx_m : xA.Mem ξ1 ξ2 ξ3 ξ4 (stereoG t) := by rwa [← hx_eq]
  have hv3_m : v3A.Mem ξ1 ξ2 ξ3 ξ4 (stereoG w * stereoG z) := by rw [← hv3_eq]; exact mem_a4Mul hξ hrhow_m hcz_m
  have hv4_m : v4A.Mem ξ1 ξ2 ξ3 ξ4 (stereoG w * stereoF z) := by rw [← hv4_eq]; exact mem_a4Mul hξ hrhow_m hsz_m
  have hy2_m : y2A.Mem ξ1 ξ2 ξ3 ξ4 ((stereoF t) ^ 2) := by rw [← hy2_eq]; exact mem_a4Sq hξ hy_m
  set v2r := stereoF w; set v3r := stereoG w * stereoG z; set v4r := stereoG w * stereoF z
  set xr := stereoG t; set yr := stereoF t
  have hv_unit : v2r ^ 2 + v3r ^ 2 + v4r ^ 2 = 1 := by
    dsimp only [v2r, v3r, v4r]
    calc stereoF w ^ 2 + (stereoG w * stereoG z) ^ 2 + (stereoG w * stereoF z) ^ 2
        = stereoF w ^ 2 + stereoG w ^ 2 * (stereoF z ^ 2 + stereoG z ^ 2) := by ring
      _ = 1 := by rw [stereo_sq_sum z, mul_one, stereo_sq_sum w]
  have ⟨hN00_lo0, hN00_le, _, hN01_m, hN11_m, hN22_m, hN23_m, hN33_m, _⟩ := hctx
  have hNperp_m : NperpA.Mem ξ1 ξ2 ξ3 ξ4
      (N11 v * v2r ^ 2 + N22 v * v3r ^ 2 + 2 * N23 v * v3r * v4r + N33 v * v4r ^ 2) := by
    rw [← hNp_eq]
    have h23 : (a4Scale (a4Mul ctx.N23_4 (a4Mul v3A v4A)) 2 1).Mem ξ1 ξ2 ξ3 ξ4 (2 * N23 v * v3r * v4r) := by
      convert mem_a4Scale hξ zero_lt_one (mem_a4Mul hξ (hN23_m ξ1 ξ2 ξ3) (mem_a4Mul hξ hv3_m hv4_m)) using 1
      push_cast; ring
    convert mem_a4Add (mem_a4Mul hξ (hN11_m ξ1 ξ2 ξ3) (mem_a4Sq hξ hv2_m))
      (mem_a4Add (mem_a4Mul hξ (hN22_m ξ1 ξ2 ξ3) (mem_a4Sq hξ hv3_m))
        (mem_a4Add h23 (mem_a4Mul hξ (hN33_m ξ1 ξ2 ξ3) (mem_a4Sq hξ hv4_m)))) using 1
    ring
  have hu1_2_N00_le : (u1_2_N00 : ℝ) / S ≤ N00 v * u1 ^ 2 := by
    rw [← hu12N_eq]
    have hu1_sq_nn : 0 ≤ (u1_sq_lo : ℝ) / S := by
      have : 0 ≤ u1_sq_lo := by
        rw [← hu1_sq_eq]
        rcases hband with rfl | rfl <;> (simp [pythBandParams] at hpeq; rcases hpeq with ⟨rfl, rfl, _⟩; exact Int.ediv_nonneg (by positivity) (by norm_num))
      exact div_nonneg (by exact_mod_cast this) hS.le
    rw [← hu1_sq_eq] at hu1_sq_nn
    have hu1_sq_iv' : (u1_sq_lo : ℝ) / S ≤ u1 ^ 2 := by rwa [← hu1_sq_eq]
    have h1 := div_le_div_of_nonneg_right (fdiv_le (u1_sq_lo * ctx.N00_lo) S hSi) hS.le
    have h2 : (((u1_sq_lo * ctx.N00_lo : ℤ) : ℝ) / S) / S = ((u1_sq_lo : ℝ) / S) * ((ctx.N00_lo : ℝ) / S) := by
      push_cast; ring
    rw [h2] at h1
    have h3 : ((u1_sq_lo : ℝ) / S) * ((ctx.N00_lo : ℝ) / S) ≤ u1 ^ 2 * N00 v :=
      mul_le_mul hu1_sq_iv' hN00_le (div_nonneg (by exact_mod_cast hN00_lo0) hS.le) (sq_nonneg u1)
    linarith only [h1, h3]
  have hu1_2_c : (⟨u1_2_N00, 0, 0, 0, 0, 0⟩ : IAff4).Mem ξ1 ξ2 ξ3 ξ4 ((u1_2_N00 : ℝ) / S) := by
    unfold IAff4.Mem IAff4.lin; simp
  have hcross_m : (a4Scale (a4Mul ur_4 (a4Mul ctx.N01_4 v2A)) 2 1).Mem ξ1 ξ2 ξ3 ξ4 (2 * N01 v * u1 * ρ * v2r) := by
    convert mem_a4Scale hξ zero_lt_one (mem_a4Mul hξ hur_4_mem (mem_a4Mul hξ (hN01_m ξ1 ξ2 ξ3) hv2_m)) using 1
    push_cast; ring
  have hgap0_m : gap0.Mem ξ1 ξ2 ξ3 ξ4
      (yr ^ 2 + ((u1_2_N00 : ℝ) / S +
        (2 * N01 v * u1 * ρ * v2r +
         ρ ^ 2 * (N11 v * v2r ^ 2 + N22 v * v3r ^ 2 + 2 * N23 v * v3r * v4r + N33 v * v4r ^ 2)))) := by
    rw [← hgap0_eq]
    exact mem_a4Add hy2_m (mem_a4Add hu1_2_c (mem_a4Add hcross_m (mem_a4Mul hξ hρ2_4_mem hNperp_m)))
  obtain ⟨m0, hm0⟩ := midPerk_sound hξ hctx hu1_4_mem hρ_4_mem hx_m hy_m hv2_m hv3_m hv4_m 0
  obtain ⟨m1, hm1⟩ := midPerk_sound hξ hctx hu1_4_mem hρ_4_mem hx_m hy_m hv2_m hv3_m hv4_m 1
  obtain ⟨m2, hm2⟩ := midPerk_sound hξ hctx hu1_4_mem hρ_4_mem hx_m hy_m hv2_m hv3_m hv4_m 2
  obtain ⟨m3, hm3⟩ := midPerk_sound hξ hctx hu1_4_mem hρ_4_mem hx_m hy_m hv2_m hv3_m hv4_m 3
  obtain ⟨m4, hm4⟩ := midPerk_sound hξ hctx hu1_4_mem hρ_4_mem hx_m hy_m hv2_m hv3_m hv4_m 4
  let mVec : Count 4 → ℤ := ![m0, m1, m2, m3, m4]
  have hgap1_m := hgap1_eq ▸ mem_a4Sub hgap0_m hm0
  have hgap2_m := hgap2_eq ▸ mem_a4Sub hgap1_m hm1
  have hgap3_m := hgap3_eq ▸ mem_a4Sub hgap2_m hm2
  have hgap4_m := hgap4_eq ▸ mem_a4Sub hgap3_m hm3
  have hgap5_m := hgap5_eq ▸ mem_a4Sub hgap4_m hm4
  have hgap5_pos := a4Lo_pos hξ hgap5_m hok
  refine stereo_of_tangent_gap_nonneg v hb7 hb_lt hu hv_unit mVec ?_
  dsimp only at hm0 hm1 hm2 hm3 hm4 hgap5_pos ⊢
  rw [Fin.sum_univ_five]
  dsimp only [mVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith only [hgap5_pos, hu1_2_N00_le]

def lowPerk (ctx : R3Ctx) (xA yA xyA y2A v2 v3 v4 : IAff4) (k : Count 4) :
    IAff4 × IAff4 × IAff4 :=
  bindA4 (a4Add (a4Mul (ctx.h2_4.get k) v2)
    (a4Add (a4Mul (ctx.h3_4.get k) v3) (a4Mul (ctx.h4_4.get k) v4))) fun dp =>
  bindZ (xA.c0 + ((yA.c0 * dp.c0) / S * (ctx.inv_g4.get k).c0) / S) fun arg_c0 =>
  let te := ctx.tang.lookup (pickM ctx.thresh ((arg_c0 * arg_c0) / S) (-25))
  bindA4 (a4Sub te.dab4 (a4Mul te.tb4 y2A)) fun gam =>
  bindA4 (a4Scale (a4Mul (a4Mul te.tb4 (ctx.inv_g4.get k)) xyA) 2 1) fun mu =>
  bindA4 (a4Mul (a4Mul te.tb4 (ctx.inv_g2_4.get k)) y2A) fun nu =>
  bindA4 (a4Sq dp) fun dp2 =>
  bindA4 (a4Mul dp2 dp) fun dp3 =>
  bindA4 (a4Sq dp2) fun dp4 =>
  bindA4 (a4AbsHi dp) fun adp =>
  bindA4 (a4Mul dp2 adp) fun adp3 =>
  bindA4 (ctx.wt4.get k) fun wt4 =>
  bindA4 (a4Mul wt4 (a4Add (a4Mul gam dp2) (a4Add (a4Mul mu dp3) (a4Mul nu dp4)))) fun termA0 =>
  bindA4 (a4Mul (ctx.wh1_4.get k)
    (a4Add (a4Scale (a4Mul gam dp) 2 1)
      (a4Add (a4Scale (a4Mul mu dp2) 3 1) (a4Scale (a4Mul nu dp3) 4 1)))) fun termL1 =>
  bindA4 (a4AbsHi gam) fun agam =>
  bindA4 (a4Sub (a4Mul gam (a4Sub dp2 ctx.sig1_2_4))
    (a4Scale (a4Mul ctx.sig1_4 (a4Mul agam adp)) 1 2)) fun c_deg2 =>
  bindA4 (a4Sub (a4Scale dp3 1585 1088)
    (a4Add (a4Scale adp3 47 1088)
      (a4Add (a4Scale (a4Mul ctx.sig1_4 dp2) 24 17)
        (a4Add (a4Scale (a4Mul ctx.sig1_2_4 adp) 3 1)
               (a4Scale ctx.sig1_3_4 8 17))))) fun c_deg3 =>
  bindA4 (a4Sub (a4Scale dp4 514 289)
    (a4Add (a4Scale (a4Mul ctx.sig1_4 adp3) 48 17)
      (a4Add (a4Scale (a4Mul ctx.sig1_2_4 dp2) 6 1)
        (a4Add (a4Scale (a4Mul ctx.sig1_3_4 adp) 32 17)
               (a4Scale ctx.sig1_4_4 64 289))))) fun c_deg4 =>
  bindA4 (a4Mul wt4 (a4Add c_deg2 (a4Add (a4Mul mu c_deg3) (a4Mul nu c_deg4)))) fun termCu1 =>
  (termA0, termL1, termCu1)

theorem lowPerk_sound {ctx : R3Ctx} {v : Param} {ξ1 ξ2 ξ3 ξ4 : ℝ}
    {x y v2r v3r v4r : ℝ}
    (hξ : Cube4 ξ1 ξ2 ξ3 ξ4) (hctx : ctx.Valid v ξ4)
    {xA yA xyA y2A v2 v3 v4 : IAff4}
    (hxy_m : xyA.Mem ξ1 ξ2 ξ3 ξ4 (x * y)) (hy2_m : y2A.Mem ξ1 ξ2 ξ3 ξ4 (y ^ 2))
    (hv2 : v2.Mem ξ1 ξ2 ξ3 ξ4 v2r) (hv3 : v3.Mem ξ1 ξ2 ξ3 ξ4 v3r) (hv4 : v4.Mem ξ1 ξ2 ξ3 ξ4 v4r)
    (k : Count 4) :
    let res := lowPerk ctx xA yA xyA y2A v2 v3 v4 k
    ∃ mk : ℤ,
      let s := (1 - v.b) / v.b
      let dpr := v2r * h2 v k + v3r * h3 v k + v4r * h4 v k
      let tb := (1 + s) / 2 * Real.exp ((mk : ℝ) * (s - 2) / 40)
      let dab := (1 + s) * (((Real.exp ((mk : ℝ) * s / 40) - 1) / s) * (1 - s / 2) +
        (Real.exp ((mk : ℝ) * (s - 2) / 40) - 1) / 2)
      let gam := dab - tb * y ^ 2
      let mu := 2 * (tb / v.g k) * (x * y)
      let nu := (tb / v.g k ^ 2) * y ^ 2
      res.1.Mem ξ1 ξ2 ξ3 ξ4 (wtR3 v k * (gam * dpr ^ 2 + mu * dpr ^ 3 + nu * dpr ^ 4)) ∧
      res.2.1.Mem ξ1 ξ2 ξ3 ξ4 (wtR3 v k * h1 v k * (2 * gam * dpr + 3 * mu * dpr ^ 2 + 4 * nu * dpr ^ 3)) ∧
      res.2.2.Mem ξ1 ξ2 ξ3 ξ4 (wtR3 v k * (
        (gam * (dpr ^ 2 - sig1 v ^ 2) - (1 / 2 : ℝ) * sig1 v * |gam| * |dpr|) +
        mu * ((1585 / 1088 : ℝ) * dpr ^ 3 - (47 / 1088 : ℝ) * |dpr| ^ 3 -
          (24 / 17 : ℝ) * sig1 v * dpr ^ 2 - 3 * sig1 v ^ 2 * |dpr| - (8 / 17 : ℝ) * sig1 v ^ 3) +
        nu * ((514 / 289 : ℝ) * dpr ^ 4 - (48 / 17 : ℝ) * sig1 v * |dpr| ^ 3 -
          6 * sig1 v ^ 2 * dpr ^ 2 - (32 / 17 : ℝ) * sig1 v ^ 3 * |dpr| - (64 / 289 : ℝ) * sig1 v ^ 4))) := by
  obtain ⟨_, _, _, _, _, _, _, _, hwt4, hwh1_4, _, hh2_4, hh3_4, hh4_4, hinv_g4, hinv_g2_4,
    hs1, hs2, hs3, hs4, htang, _, _, _, _, _, _, _, _, _⟩ := hctx
  unfold lowPerk; simp only [bindA4_eq, bindZ_eq]
  set dpA := a4Add (a4Mul (ctx.h2_4.get k) v2)
    (a4Add (a4Mul (ctx.h3_4.get k) v3) (a4Mul (ctx.h4_4.get k) v4))
  set arg_c0 := xA.c0 + ((yA.c0 * dpA.c0) / S * (ctx.inv_g4.get k).c0) / S
  set te := ctx.tang.lookup (pickM ctx.thresh ((arg_c0 * arg_c0) / S) (-25))
  have hte : te.Valid v ξ4 := TangTree.lookup_valid htang _
  refine ⟨te.m, ?_⟩
  set s := (1 - v.b) / v.b
  set dpr := v2r * h2 v k + v3r * h3 v k + v4r * h4 v k
  set tb := (1 + s) / 2 * Real.exp ((te.m : ℝ) * (s - 2) / 40)
  set dab := (1 + s) * (((Real.exp ((te.m : ℝ) * s / 40) - 1) / s) * (1 - s / 2) +
    (Real.exp ((te.m : ℝ) * (s - 2) / 40) - 1) / 2)
  set gamr := dab - tb * y ^ 2
  set mur := 2 * (tb / v.g k) * (x * y)
  set nur := (tb / v.g k ^ 2) * y ^ 2
  have hdp : dpA.Mem ξ1 ξ2 ξ3 ξ4 dpr := by
    dsimp only [dpr]
    convert mem_a4Add (mem_a4Mul hξ (hh2_4 k ξ1 ξ2 ξ3) hv2)
      (mem_a4Add (mem_a4Mul hξ (hh3_4 k ξ1 ξ2 ξ3) hv3) (mem_a4Mul hξ (hh4_4 k ξ1 ξ2 ξ3) hv4)) using 1
    ring
  have hgam : (a4Sub te.dab4 (a4Mul te.tb4 y2A)).Mem ξ1 ξ2 ξ3 ξ4 gamr :=
    mem_a4Sub (hte.2.2.2 ξ1 ξ2 ξ3) (mem_a4Mul hξ (hte.2.2.1 ξ1 ξ2 ξ3) hy2_m)
  have hmu : (a4Scale (a4Mul (a4Mul te.tb4 (ctx.inv_g4.get k)) xyA) 2 1).Mem ξ1 ξ2 ξ3 ξ4 mur := by
    dsimp only [mur]
    convert mem_a4Scale hξ zero_lt_one
      (mem_a4Mul hξ (mem_a4Mul hξ (hte.2.2.1 ξ1 ξ2 ξ3) (hinv_g4 k ξ1 ξ2 ξ3)) hxy_m) using 1
    push_cast; rw [div_eq_mul_inv]; ring
  have hnu : (a4Mul (a4Mul te.tb4 (ctx.inv_g2_4.get k)) y2A).Mem ξ1 ξ2 ξ3 ξ4 nur := by
    dsimp only [nur]
    convert mem_a4Mul hξ (mem_a4Mul hξ (hte.2.2.1 ξ1 ξ2 ξ3) (hinv_g2_4 k ξ1 ξ2 ξ3)) hy2_m using 1
    rw [div_eq_mul_inv, inv_pow]
  have hdp2 : (a4Sq dpA).Mem ξ1 ξ2 ξ3 ξ4 (dpr ^ 2) := mem_a4Sq hξ hdp
  have hdp3 : (a4Mul (a4Sq dpA) dpA).Mem ξ1 ξ2 ξ3 ξ4 (dpr ^ 3) := by
    simpa [show dpr ^ 2 * dpr = dpr ^ 3 by ring] using mem_a4Mul hξ hdp2 hdp
  have hdp4 : (a4Sq (a4Sq dpA)).Mem ξ1 ξ2 ξ3 ξ4 (dpr ^ 4) := by
    simpa [show (dpr ^ 2) ^ 2 = dpr ^ 4 by ring] using mem_a4Sq hξ hdp2
  have hadp : (a4AbsHi dpA).Mem ξ1 ξ2 ξ3 ξ4 |dpr| := mem_a4AbsHi hξ hdp
  have hadp3 : (a4Mul (a4Sq dpA) (a4AbsHi dpA)).Mem ξ1 ξ2 ξ3 ξ4 (|dpr| ^ 3) := by
    have heq : dpr ^ 2 * |dpr| = |dpr| ^ 3 := by
      calc dpr ^ 2 * |dpr| = |dpr| ^ 2 * |dpr| := by rw [sq_abs]
        _ = |dpr| ^ 3 := by ring
    simpa [heq] using mem_a4Mul hξ hdp2 hadp
  have hagam : (a4AbsHi (a4Sub te.dab4 (a4Mul te.tb4 y2A))).Mem ξ1 ξ2 ξ3 ξ4 |gamr| :=
    mem_a4AbsHi hξ hgam
  refine ⟨?_, ?_, ?_⟩
  · convert mem_a4Mul hξ (hwt4 k ξ1 ξ2 ξ3)
      (mem_a4Add (mem_a4Mul hξ hgam hdp2)
        (mem_a4Add (mem_a4Mul hξ hmu hdp3) (mem_a4Mul hξ hnu hdp4))) using 1
    ring
  · have h2g : (a4Scale (a4Mul (a4Sub te.dab4 (a4Mul te.tb4 y2A)) dpA) 2 1).Mem ξ1 ξ2 ξ3 ξ4 (2 * gamr * dpr) := by
      convert mem_a4Scale hξ zero_lt_one (mem_a4Mul hξ hgam hdp) using 1; push_cast; ring
    have h3m : (a4Scale (a4Mul (a4Scale (a4Mul (a4Mul te.tb4 (ctx.inv_g4.get k)) xyA) 2 1) (a4Sq dpA)) 3 1).Mem ξ1 ξ2 ξ3 ξ4 (3 * mur * dpr ^ 2) := by
      convert mem_a4Scale hξ zero_lt_one (mem_a4Mul hξ hmu hdp2) using 1; push_cast; ring
    have h4n : (a4Scale (a4Mul (a4Mul (a4Mul te.tb4 (ctx.inv_g2_4.get k)) y2A) (a4Mul (a4Sq dpA) dpA)) 4 1).Mem ξ1 ξ2 ξ3 ξ4 (4 * nur * dpr ^ 3) := by
      convert mem_a4Scale hξ zero_lt_one (mem_a4Mul hξ hnu hdp3) using 1; push_cast; ring
    convert mem_a4Mul hξ (hwh1_4 k ξ1 ξ2 ξ3) (mem_a4Add h2g (mem_a4Add h3m h4n)) using 1
    ring
  · have hc2 : (a4Sub (a4Mul (a4Sub te.dab4 (a4Mul te.tb4 y2A)) (a4Sub (a4Sq dpA) ctx.sig1_2_4))
        (a4Scale (a4Mul ctx.sig1_4 (a4Mul (a4AbsHi (a4Sub te.dab4 (a4Mul te.tb4 y2A))) (a4AbsHi dpA))) 1 2)).Mem ξ1 ξ2 ξ3 ξ4
        (gamr * (dpr ^ 2 - sig1 v ^ 2) - (1 / 2 : ℝ) * sig1 v * |gamr| * |dpr|) := by
      have hh : (a4Scale (a4Mul ctx.sig1_4 (a4Mul (a4AbsHi (a4Sub te.dab4 (a4Mul te.tb4 y2A))) (a4AbsHi dpA))) 1 2).Mem ξ1 ξ2 ξ3 ξ4
          ((1 / 2 : ℝ) * sig1 v * |gamr| * |dpr|) := by
        convert mem_a4Scale (num := 1) (den := 2) hξ (by norm_num : (0 : ℤ) < 2)
          (mem_a4Mul hξ (hs1 ξ1 ξ2 ξ3) (mem_a4Mul hξ hagam hadp)) using 1
        push_cast; ring
      exact mem_a4Sub (mem_a4Mul hξ hgam (mem_a4Sub hdp2 (hs2 ξ1 ξ2 ξ3))) hh
    have hc3 : (a4Sub (a4Scale (a4Mul (a4Sq dpA) dpA) 1585 1088)
        (a4Add (a4Scale (a4Mul (a4Sq dpA) (a4AbsHi dpA)) 47 1088)
          (a4Add (a4Scale (a4Mul ctx.sig1_4 (a4Sq dpA)) 24 17)
            (a4Add (a4Scale (a4Mul ctx.sig1_2_4 (a4AbsHi dpA)) 3 1)
                   (a4Scale ctx.sig1_3_4 8 17))))).Mem ξ1 ξ2 ξ3 ξ4
        ((1585 / 1088 : ℝ) * dpr ^ 3 - (47 / 1088 : ℝ) * |dpr| ^ 3 -
          (24 / 17 : ℝ) * sig1 v * dpr ^ 2 - 3 * sig1 v ^ 2 * |dpr| - (8 / 17 : ℝ) * sig1 v ^ 3) := by
      have t1 := mem_a4Scale (num := 1585) (den := 1088) hξ (by norm_num : (0 : ℤ) < 1088) hdp3
      have t2 := mem_a4Scale (num := 47) (den := 1088) hξ (by norm_num : (0 : ℤ) < 1088) hadp3
      have t3 := mem_a4Scale (num := 24) (den := 17) hξ (by norm_num : (0 : ℤ) < 17) (mem_a4Mul hξ (hs1 ξ1 ξ2 ξ3) hdp2)
      have t4 := mem_a4Scale (num := 3) (den := 1) hξ zero_lt_one (mem_a4Mul hξ (hs2 ξ1 ξ2 ξ3) hadp)
      have t5 := mem_a4Scale (num := 8) (den := 17) hξ (by norm_num : (0 : ℤ) < 17) (hs3 ξ1 ξ2 ξ3)
      convert mem_a4Sub t1 (mem_a4Add t2 (mem_a4Add t3 (mem_a4Add t4 t5))) using 1
      push_cast; ring
    have hc4 : (a4Sub (a4Scale (a4Sq (a4Sq dpA)) 514 289)
        (a4Add (a4Scale (a4Mul ctx.sig1_4 (a4Mul (a4Sq dpA) (a4AbsHi dpA))) 48 17)
          (a4Add (a4Scale (a4Mul ctx.sig1_2_4 (a4Sq dpA)) 6 1)
            (a4Add (a4Scale (a4Mul ctx.sig1_3_4 (a4AbsHi dpA)) 32 17)
                   (a4Scale ctx.sig1_4_4 64 289))))).Mem ξ1 ξ2 ξ3 ξ4
        ((514 / 289 : ℝ) * dpr ^ 4 - (48 / 17 : ℝ) * sig1 v * |dpr| ^ 3 -
          6 * sig1 v ^ 2 * dpr ^ 2 - (32 / 17 : ℝ) * sig1 v ^ 3 * |dpr| - (64 / 289 : ℝ) * sig1 v ^ 4) := by
      have t1 := mem_a4Scale (num := 514) (den := 289) hξ (by norm_num : (0 : ℤ) < 289) hdp4
      have t2 := mem_a4Scale (num := 48) (den := 17) hξ (by norm_num : (0 : ℤ) < 17) (mem_a4Mul hξ (hs1 ξ1 ξ2 ξ3) hadp3)
      have t3 := mem_a4Scale (num := 6) (den := 1) hξ zero_lt_one (mem_a4Mul hξ (hs2 ξ1 ξ2 ξ3) hdp2)
      have t4 := mem_a4Scale (num := 32) (den := 17) hξ (by norm_num : (0 : ℤ) < 17) (mem_a4Mul hξ (hs3 ξ1 ξ2 ξ3) hadp)
      have t5 := mem_a4Scale (num := 64) (den := 289) hξ (by norm_num : (0 : ℤ) < 289) (hs4 ξ1 ξ2 ξ3)
      convert mem_a4Sub t1 (mem_a4Add t2 (mem_a4Add t3 (mem_a4Add t4 t5))) using 1
      push_cast; ring
    convert mem_a4Mul hξ (hwt4 k ξ1 ξ2 ξ3)
      (mem_a4Add hc2 (mem_a4Add (mem_a4Mul hξ hmu hc3) (mem_a4Mul hξ hnu hc4))) using 1
    ring

def evalLow4 (ctx : R3Ctx) (pw rw Dw pz rz Dz pt rt Dt : ℤ) : Bool :=
  let (v2, rhow) := stereoFgA4 pw rw Dw 1
  let (sz, cz) := stereoFgA4 pz rz Dz 2
  let (yA, xA) := stereoFgA4 pt rt Dt 3
  bindA4 v2 fun v2 => bindA4 rhow fun rhow =>
  bindA4 sz fun sz => bindA4 cz fun cz =>
  bindA4 yA fun yA => bindA4 xA fun xA =>
  bindA4 (a4Mul rhow cz) fun v3 =>
  bindA4 (a4Mul rhow sz) fun v4 =>
  bindA4 (a4Mul xA yA) fun xyA =>
  bindA4 (a4Sq yA) fun y2A =>
  bindA4 (a4Add (a4Mul ctx.N11_4 (a4Sq v2))
    (a4Add (a4Mul ctx.N22_4 (a4Sq v3))
      (a4Add (a4Scale (a4Mul ctx.N23_4 (a4Mul v3 v4)) 2 1)
             (a4Mul ctx.N33_4 (a4Sq v4))))) fun Nperp =>
  bindA4 (a4Add y2A Nperp) fun A0_0 =>
  bindA4 (a4Scale (a4Mul ctx.N01_4 v2) 2 1) fun L1_0 =>
  bindA4 (a4Sub (a4Sub ctx.N00_4 Nperp)
    (a4Scale (a4Mul (a4AbsHi ctx.N01_4) (a4AbsHi v2)) 1 2)) fun Cu1_0 =>
  let p0 := lowPerk ctx xA yA xyA y2A v2 v3 v4 0
  let p1 := lowPerk ctx xA yA xyA y2A v2 v3 v4 1
  let p2 := lowPerk ctx xA yA xyA y2A v2 v3 v4 2
  let p3 := lowPerk ctx xA yA xyA y2A v2 v3 v4 3
  let p4 := lowPerk ctx xA yA xyA y2A v2 v3 v4 4
  bindA4 (a4Sub (a4Sub (a4Sub (a4Sub (a4Sub A0_0 p0.1) p1.1) p2.1) p3.1) p4.1) fun A0 =>
  bindA4 (a4Sub (a4Sub (a4Sub (a4Sub (a4Sub L1_0 p0.2.1) p1.2.1) p2.2.1) p3.2.1) p4.2.1) fun L1 =>
  bindA4 (a4Add (a4Add (a4Add (a4Add (a4Add Cu1_0 p0.2.2) p1.2.2) p2.2.2) p3.2.2) p4.2.2) fun Cu1 =>
  bindA4 (a4AbsHi L1) fun aL1 =>
  bindA4 (a4Sub (a4Add A0 (a4Scale Cu1 64 289)) (a4Scale aL1 8 17)) fun endpt =>
  if a4Lo endpt ≤ 0 then false
  else if a4Hi Cu1 ≤ 0 then true
  else if 0 < a4Lo (a4Sub A0 (a4Scale aL1 8 17)) then true
  else
    bindZ (a4Lo A0) fun A0_lo =>
    bindZ (a4Lo Cu1) fun Cu1_lo =>
    bindZ (max (iabs (a4Lo L1)) (iabs (a4Hi L1))) fun L1_max =>
    if 0 < A0_lo && 0 < Cu1_lo && L1_max * L1_max < 4 * Cu1_lo * A0_lo then true
    else if 0 < Cu1_lo && 0 < a4Lo (a4Sub (a4Scale (a4Mul Cu1 A0) 4 1) (a4Sq L1)) then true
    else false

private theorem evalLow4_quad_branch {ξ1 ξ2 ξ3 ξ4 a0r l1r cur : ℝ}
    {A0_4 L1_4 Cu1_4 aL1 : IAff4}
    (hξ : Cube4 ξ1 ξ2 ξ3 ξ4)
    (hA0_m : A0_4.Mem ξ1 ξ2 ξ3 ξ4 a0r)
    (hL1_m : L1_4.Mem ξ1 ξ2 ξ3 ξ4 l1r)
    (hCu1_m : Cu1_4.Mem ξ1 ξ2 ξ3 ξ4 cur)
    (haL1_m : aL1.Mem ξ1 ξ2 ξ3 ξ4 |l1r|)
    (hok : (if a4Hi Cu1_4 ≤ 0 then true
      else if 0 < a4Lo (a4Sub A0_4 (a4Scale aL1 8 17)) then true
      else
        bindZ (a4Lo A0_4) fun A0_lo =>
        bindZ (a4Lo Cu1_4) fun Cu1_lo =>
        bindZ (max (iabs (a4Lo L1_4)) (iabs (a4Hi L1_4))) fun L1_max =>
        if 0 < A0_lo && 0 < Cu1_lo && L1_max * L1_max < 4 * Cu1_lo * A0_lo then true
        else if 0 < Cu1_lo && 0 < a4Lo (a4Sub (a4Scale (a4Mul Cu1_4 A0_4) 4 1) (a4Sq L1_4)) then true
        else false) = true) :
    cur ≤ 0 ∨ 0 ≤ a0r - (8 / 17 : ℝ) * |l1r| ∨
      (0 < cur ∧ 0 ≤ 4 * cur * a0r - l1r ^ 2) := by
  have hS := S_real_pos
  by_cases hc1 : a4Hi Cu1_4 ≤ 0
  · exact Or.inl ((a4Hi_ge hξ hCu1_m).trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hc1) hS.le))
  rw [ite_eq_right_iff.mpr (fun h => False.elim (hc1 h))] at hok
  by_cases hc2 : 0 < a4Lo (a4Sub A0_4 (a4Scale aL1 8 17))
  · refine Or.inr (Or.inl ?_)
    have hm : (a4Sub A0_4 (a4Scale aL1 8 17)).Mem ξ1 ξ2 ξ3 ξ4 (a0r - (8 / 17 : ℝ) * |l1r|) := by
      convert mem_a4Sub hA0_m (mem_a4Scale (num := 8) (den := 17) hξ (by norm_num : (0 : ℤ) < 17) haL1_m) using 1
      push_cast; ring
    exact (a4Lo_pos hξ hm hc2).le
  rw [ite_eq_right_iff.mpr (fun h => False.elim (hc2 h))] at hok
  rcases peelBindZ hok with ⟨A0_lo, hA0_lo_eq, hok⟩
  rcases peelBindZ hok with ⟨Cu1_lo, hCu1_lo_eq, hok⟩
  rcases peelBindZ hok with ⟨L1_max, hL1_max_eq, hok⟩
  by_cases hc3 : (0 < A0_lo && 0 < Cu1_lo && L1_max * L1_max < 4 * Cu1_lo * A0_lo) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc3
    obtain ⟨⟨hA0_p, hCu_p⟩, hdisc_int⟩ := hc3
    have hCu_pos_real : 0 < cur := a4Lo_pos hξ hCu1_m (by rwa [hCu1_lo_eq])
    refine Or.inr (Or.inr ⟨hCu_pos_real, ?_⟩)
    have hA0_ge : (A0_lo : ℝ) / S ≤ a0r := by rw [← hA0_lo_eq]; exact a4Lo_le hξ hA0_m
    have hCu_ge : (Cu1_lo : ℝ) / S ≤ cur := by rw [← hCu1_lo_eq]; exact a4Lo_le hξ hCu1_m
    have hL1_abs : |l1r| ≤ (L1_max : ℝ) / S := by
      rw [← hL1_max_eq]
      exact abs_le_ivMaxAbs (iv := (a4Lo L1_4, a4Hi L1_4)) ⟨a4Lo_le hξ hL1_m, a4Hi_ge hξ hL1_m⟩
    have hL1_sq : l1r ^ 2 ≤ ((L1_max : ℝ) / S) ^ 2 := by
      rw [← sq_abs l1r]; exact pow_le_pow_left₀ (abs_nonneg _) hL1_abs 2
    have h4_ge : 4 * ((Cu1_lo : ℝ) / S) * ((A0_lo : ℝ) / S) ≤ 4 * cur * a0r := by
      have hA0_pR : (0 : ℝ) ≤ (A0_lo : ℝ) := by exact_mod_cast hA0_p.le
      have h1 : ((Cu1_lo : ℝ) / S) * ((A0_lo : ℝ) / S) ≤ cur * a0r :=
        mul_le_mul hCu_ge hA0_ge (div_nonneg hA0_pR hS.le) hCu_pos_real.le
      linarith only [h1]
    have hint_R : ((L1_max : ℝ) / S) ^ 2 ≤ 4 * ((Cu1_lo : ℝ) / S) * ((A0_lo : ℝ) / S) := by
      have hcast : (L1_max : ℝ) * (L1_max : ℝ) ≤ 4 * (Cu1_lo : ℝ) * (A0_lo : ℝ) := by exact_mod_cast hdisc_int.le
      have hS2 : (0 : ℝ) < (S : ℝ) ^ 2 := sq_pos_of_pos hS
      have := div_le_div_of_nonneg_right hcast hS2.le
      convert this using 1 <;> ring
    linarith only [hL1_sq, hint_R, h4_ge]
  rw [ite_eq_right_iff.mpr (fun h => False.elim (hc3 h))] at hok
  have hc4 : (0 < Cu1_lo && 0 < a4Lo (a4Sub (a4Scale (a4Mul Cu1_4 A0_4) 4 1) (a4Sq L1_4))) = true := by
    split_ifs at hok with h; exact h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc4
  refine Or.inr (Or.inr ⟨a4Lo_pos hξ hCu1_m (by rw [hCu1_lo_eq]; exact hc4.1), ?_⟩)
  have hdisc_m : (a4Sub (a4Scale (a4Mul Cu1_4 A0_4) 4 1) (a4Sq L1_4)).Mem ξ1 ξ2 ξ3 ξ4
      (4 * cur * a0r - l1r ^ 2) := by
    convert mem_a4Sub (mem_a4Scale (num := 4) (den := 1) hξ zero_lt_one (mem_a4Mul hξ hCu1_m hA0_m)) (mem_a4Sq hξ hL1_m) using 1
    push_cast; ring
  exact (a4Lo_pos hξ hdisc_m hc4.2).le

theorem evalLow4_sound {ctx : R3Ctx} {v : Param} {ξ4 : ℝ}
    (hb7 : 7 / 10 ≤ v.b) (hb_lt : v.b < 1)
    (hξ4 : |ξ4| ≤ 1) (hctx : ctx.Valid v ξ4)
    (pw rw Dw pz rz Dz pt rt Dt : ℤ)
    (hDw : 0 < Dw) (hrw : 0 ≤ rw) (hpwD : |pw| + rw ≤ Dw)
    (hDz : 0 < Dz) (hrz : 0 ≤ rz) (hpzD : |pz| + rz ≤ Dz)
    (hDt : 0 < Dt) (hrt : 0 ≤ rt) (hptD : |pt| + rt ≤ Dt)
    (hok : evalLow4 ctx pw rw Dw pz rz Dz pt rt Dt = true)
    (w z t : ℝ)
    (hwL : ((pw - rw : ℤ) : ℝ) / (Dw : ℝ) ≤ w) (hwR : w ≤ ((pw + rw : ℤ) : ℝ) / (Dw : ℝ))
    (hzL : ((pz - rz : ℤ) : ℝ) / (Dz : ℝ) ≤ z) (hzR : z ≤ ((pz + rz : ℤ) : ℝ) / (Dz : ℝ))
    (htL : ((pt - rt : ℤ) : ℝ) / (Dt : ℝ) ≤ t) (htR : t ≤ ((pt + rt : ℤ) : ℝ) / (Dt : ℝ))
    (ht0_1 : 0 ≤ t ∧ t ≤ 1)
    {u1 ρ : ℝ} (hu : u1 ^ 2 + ρ ^ 2 = 1) (hρ0 : 0 ≤ ρ) (hu1 : |u1| ≤ 8 / 17) :
    let s := (1 - v.b) / v.b
    let v2 := stereoF w
    let v3 := stereoG w * stereoG z
    let v4 := stereoG w * stereoF z
    let x := stereoG t
    let y := stereoF t
    let d (k : Count 4) := u1 * h1 v k + ρ * (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k)
    (1 + s) * ∑ k : Count 4, wtR3 v k * d k ^ 2 * |x + y * (d k / v.g k)| ^ s ≤
      1 + s * y ^ 2 := by
  have hS := S_real_pos
  obtain ⟨ξ1, hξ1, hw_eq⟩ := exists_box_coord hDw hrw hwL hwR
  obtain ⟨ξ2, hξ2, hz_eq⟩ := exists_box_coord hDz hrz hzL hzR
  obtain ⟨ξ3, hξ3, ht_eq⟩ := exists_box_coord hDt hrt htL htR
  have hξ : Cube4 ξ1 ξ2 ξ3 ξ4 := ⟨hξ1, hξ2, hξ3, hξ4⟩
  obtain ⟨hv2_m', hrhow_m'⟩ := mem_stereoFgA4_1 (ξ2 := ξ2) (ξ3 := ξ3) (ξ4 := ξ4) hDw hrw hpwD hξ1 hw_eq
  obtain ⟨hsz_m', hcz_m'⟩ := mem_stereoFgA4_2 (ξ1 := ξ1) (ξ3 := ξ3) (ξ4 := ξ4) hDz hrz hpzD hξ2 hz_eq
  obtain ⟨hy_m', hx_m'⟩ := mem_stereoFgA4_3 (ξ1 := ξ1) (ξ2 := ξ2) (ξ4 := ξ4) hDt hrt hptD hξ3 ht_eq
  unfold evalLow4 at hok
  rcases peelBindA4 hok with ⟨v2A, hv2_eq, hok⟩
  rcases peelBindA4 hok with ⟨rhowA, hrhow_eq, hok⟩
  rcases peelBindA4 hok with ⟨szA, hsz_eq, hok⟩
  rcases peelBindA4 hok with ⟨czA, hcz_eq, hok⟩
  rcases peelBindA4 hok with ⟨yA, hy_eq, hok⟩
  rcases peelBindA4 hok with ⟨xA, hx_eq, hok⟩
  rcases peelBindA4 hok with ⟨v3A, hv3_eq, hok⟩
  rcases peelBindA4 hok with ⟨v4A, hv4_eq, hok⟩
  rcases peelBindA4 hok with ⟨xyA, hxy_eq, hok⟩
  rcases peelBindA4 hok with ⟨y2A, hy2_eq, hok⟩
  rcases peelBindA4 hok with ⟨NperpA, hNp_eq, hok⟩
  rcases peelBindA4 hok with ⟨A0_0, hA0_0_eq, hok⟩
  rcases peelBindA4 hok with ⟨L1_0, hL1_0_eq, hok⟩
  rcases peelBindA4 hok with ⟨Cu1_0, hCu1_0_eq, hok⟩
  rcases peelBindA4 hok with ⟨A0_4, hA0_4_eq, hok⟩
  rcases peelBindA4 hok with ⟨L1_4, hL1_4_eq, hok⟩
  rcases peelBindA4 hok with ⟨Cu1_4, hCu1_4_eq, hok⟩
  rcases peelBindA4 hok with ⟨aL1, haL1_eq, hok⟩
  rcases peelBindA4 hok with ⟨endpt, hendpt_eq, hok⟩
  set v2r := stereoF w; set v3r := stereoG w * stereoG z; set v4r := stereoG w * stereoF z
  set xr := stereoG t; set yr := stereoF t
  have hv2_m : v2A.Mem ξ1 ξ2 ξ3 ξ4 v2r := by rwa [← hv2_eq]
  have hrhow_m : rhowA.Mem ξ1 ξ2 ξ3 ξ4 (stereoG w) := by rwa [← hrhow_eq]
  have hsz_m : szA.Mem ξ1 ξ2 ξ3 ξ4 (stereoF z) := by rwa [← hsz_eq]
  have hcz_m : czA.Mem ξ1 ξ2 ξ3 ξ4 (stereoG z) := by rwa [← hcz_eq]
  have hy_m : yA.Mem ξ1 ξ2 ξ3 ξ4 yr := by rwa [← hy_eq]
  have hx_m : xA.Mem ξ1 ξ2 ξ3 ξ4 xr := by rwa [← hx_eq]
  have hv3_m : v3A.Mem ξ1 ξ2 ξ3 ξ4 v3r := by rw [← hv3_eq]; exact mem_a4Mul hξ hrhow_m hcz_m
  have hv4_m : v4A.Mem ξ1 ξ2 ξ3 ξ4 v4r := by rw [← hv4_eq]; exact mem_a4Mul hξ hrhow_m hsz_m
  have hxy_m : xyA.Mem ξ1 ξ2 ξ3 ξ4 (xr * yr) := by rw [← hxy_eq]; exact mem_a4Mul hξ hx_m hy_m
  have hy2_m : y2A.Mem ξ1 ξ2 ξ3 ξ4 (yr ^ 2) := by rw [← hy2_eq]; exact mem_a4Sq hξ hy_m
  have hv_unit : v2r ^ 2 + v3r ^ 2 + v4r ^ 2 = 1 := by
    dsimp only [v2r, v3r, v4r]
    calc stereoF w ^ 2 + (stereoG w * stereoG z) ^ 2 + (stereoG w * stereoF z) ^ 2
        = stereoF w ^ 2 + stereoG w ^ 2 * (stereoF z ^ 2 + stereoG z ^ 2) := by ring
      _ = 1 := by rw [stereo_sq_sum z, mul_one, stereo_sq_sum w]
  have hxy_unit : xr ^ 2 + yr ^ 2 = 1 := by
    dsimp only [xr, yr]; rw [add_comm]; exact stereo_sq_sum t
  have hxr0 : 0 ≤ xr := by
    dsimp only [xr]; unfold stereoG; exact div_nonneg (by nlinarith [ht0_1.1, ht0_1.2]) (by positivity)
  have hyr0 : 0 ≤ yr := by
    dsimp only [yr]; unfold stereoF; exact div_nonneg (by linarith [ht0_1.1]) (by positivity)
  have ⟨_, hN00_le, hN00_4m, hN01_m, hN11_m, hN22_m, hN23_m, hN33_m, _⟩ := hctx
  set Nperpr := N11 v * v2r ^ 2 + N22 v * v3r ^ 2 + 2 * N23 v * v3r * v4r + N33 v * v4r ^ 2
  have hNperp_m : NperpA.Mem ξ1 ξ2 ξ3 ξ4 Nperpr := by
    rw [← hNp_eq]
    have h23 : (a4Scale (a4Mul ctx.N23_4 (a4Mul v3A v4A)) 2 1).Mem ξ1 ξ2 ξ3 ξ4 (2 * N23 v * v3r * v4r) := by
      convert mem_a4Scale hξ zero_lt_one (mem_a4Mul hξ (hN23_m ξ1 ξ2 ξ3) (mem_a4Mul hξ hv3_m hv4_m)) using 1
      push_cast; ring
    convert mem_a4Add (mem_a4Mul hξ (hN11_m ξ1 ξ2 ξ3) (mem_a4Sq hξ hv2_m))
      (mem_a4Add (mem_a4Mul hξ (hN22_m ξ1 ξ2 ξ3) (mem_a4Sq hξ hv3_m))
        (mem_a4Add h23 (mem_a4Mul hξ (hN33_m ξ1 ξ2 ξ3) (mem_a4Sq hξ hv4_m)))) using 1
    dsimp only [Nperpr]; ring
  have hA0_0m : A0_0.Mem ξ1 ξ2 ξ3 ξ4 (yr ^ 2 + Nperpr) := by rw [← hA0_0_eq]; exact mem_a4Add hy2_m hNperp_m
  have hL1_0m : L1_0.Mem ξ1 ξ2 ξ3 ξ4 (2 * N01 v * v2r) := by
    rw [← hL1_0_eq]
    convert mem_a4Scale hξ zero_lt_one (mem_a4Mul hξ (hN01_m ξ1 ξ2 ξ3) hv2_m) using 1
    push_cast; ring
  have hCu1_0m : Cu1_0.Mem ξ1 ξ2 ξ3 ξ4
      ((ctx.N00_lo : ℝ) / S - Nperpr - (1 / 2 : ℝ) * |N01 v| * |v2r|) := by
    rw [← hCu1_0_eq]
    have hh : (a4Scale (a4Mul (a4AbsHi ctx.N01_4) (a4AbsHi v2A)) 1 2).Mem ξ1 ξ2 ξ3 ξ4
        ((1 / 2 : ℝ) * |N01 v| * |v2r|) := by
      convert mem_a4Scale hξ (by norm_num : (0 : ℤ) < 2)
        (mem_a4Mul hξ (mem_a4AbsHi hξ (hN01_m ξ1 ξ2 ξ3)) (mem_a4AbsHi hξ hv2_m)) using 1
      push_cast; ring
    exact mem_a4Sub (mem_a4Sub (hN00_4m ξ1 ξ2 ξ3) hNperp_m) hh
  obtain ⟨m0, hA0_p0, hL1_p0, hCu_p0⟩ := lowPerk_sound hξ hctx hxy_m hy2_m hv2_m hv3_m hv4_m 0
  obtain ⟨m1, hA0_p1, hL1_p1, hCu_p1⟩ := lowPerk_sound hξ hctx hxy_m hy2_m hv2_m hv3_m hv4_m 1
  obtain ⟨m2, hA0_p2, hL1_p2, hCu_p2⟩ := lowPerk_sound hξ hctx hxy_m hy2_m hv2_m hv3_m hv4_m 2
  obtain ⟨m3, hA0_p3, hL1_p3, hCu_p3⟩ := lowPerk_sound hξ hctx hxy_m hy2_m hv2_m hv3_m hv4_m 3
  obtain ⟨m4, hA0_p4, hL1_p4, hCu_p4⟩ := lowPerk_sound hξ hctx hxy_m hy2_m hv2_m hv3_m hv4_m 4
  let mVec : Count 4 → ℤ := ![m0, m1, m2, m3, m4]
  -- Define exact real A0, L1, Cu1_flat:
  set s := (1 - v.b) / v.b
  let dpr (k : Count 4) := v2r * h2 v k + v3r * h3 v k + v4r * h4 v k
  let tbr (k : Count 4) := (1 + s) / 2 * Real.exp ((mVec k : ℝ) * (s - 2) / 40)
  let dabr (k : Count 4) := (1 + s) * (((Real.exp ((mVec k : ℝ) * s / 40) - 1) / s) * (1 - s / 2) +
    (Real.exp ((mVec k : ℝ) * (s - 2) / 40) - 1) / 2)
  let gamr (k : Count 4) := dabr k - tbr k * yr ^ 2
  let mur (k : Count 4) := 2 * (tbr k / v.g k) * (xr * yr)
  let nur (k : Count 4) := (tbr k / v.g k ^ 2) * yr ^ 2
  set A0r := yr ^ 2 + Nperpr - ∑ k : Count 4, wtR3 v k * (gamr k * dpr k ^ 2 + mur k * dpr k ^ 3 + nur k * dpr k ^ 4)
  set L1r := 2 * N01 v * v2r - ∑ k : Count 4, wtR3 v k * h1 v k * (2 * gamr k * dpr k + 3 * mur k * dpr k ^ 2 + 4 * nur k * dpr k ^ 3)
  let cTerm (k : Count 4) := wtR3 v k * (
    (gamr k * (dpr k ^ 2 - sig1 v ^ 2) - (1 / 2 : ℝ) * sig1 v * |gamr k| * |dpr k|) +
    mur k * ((1585 / 1088 : ℝ) * dpr k ^ 3 - (47 / 1088 : ℝ) * |dpr k| ^ 3 -
      (24 / 17 : ℝ) * sig1 v * dpr k ^ 2 - 3 * sig1 v ^ 2 * |dpr k| - (8 / 17 : ℝ) * sig1 v ^ 3) +
    nur k * ((514 / 289 : ℝ) * dpr k ^ 4 - (48 / 17 : ℝ) * sig1 v * |dpr k| ^ 3 -
      6 * sig1 v ^ 2 * dpr k ^ 2 - (32 / 17 : ℝ) * sig1 v ^ 3 * |dpr k| - (64 / 289 : ℝ) * sig1 v ^ 4))
  set Cu1_flat := (ctx.N00_lo : ℝ) / S - Nperpr - (1 / 2 : ℝ) * |N01 v| * |v2r| + ∑ k : Count 4, cTerm k
  have hA0_m : A0_4.Mem ξ1 ξ2 ξ3 ξ4 A0r := by
    rw [← hA0_4_eq]
    have h := mem_a4Sub (mem_a4Sub (mem_a4Sub (mem_a4Sub (mem_a4Sub hA0_0m hA0_p0) hA0_p1) hA0_p2) hA0_p3) hA0_p4
    convert h using 1
    dsimp only [A0r, gamr, mur, nur, tbr, dabr, mVec]; rw [Fin.sum_univ_five]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hL1_m : L1_4.Mem ξ1 ξ2 ξ3 ξ4 L1r := by
    rw [← hL1_4_eq]
    have h := mem_a4Sub (mem_a4Sub (mem_a4Sub (mem_a4Sub (mem_a4Sub hL1_0m hL1_p0) hL1_p1) hL1_p2) hL1_p3) hL1_p4
    convert h using 1
    dsimp only [L1r, gamr, mur, nur, tbr, dabr, mVec]; rw [Fin.sum_univ_five]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hCu1_m : Cu1_4.Mem ξ1 ξ2 ξ3 ξ4 Cu1_flat := by
    rw [← hCu1_4_eq]
    have h := mem_a4Add (mem_a4Add (mem_a4Add (mem_a4Add (mem_a4Add hCu1_0m hCu_p0) hCu_p1) hCu_p2) hCu_p3) hCu_p4
    convert h using 1
    dsimp only [Cu1_flat, cTerm, gamr, mur, nur, tbr, dabr, mVec]; rw [Fin.sum_univ_five]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have haL1_m : aL1.Mem ξ1 ξ2 ξ3 ξ4 |L1r| := by rw [← haL1_eq]; exact mem_a4AbsHi hξ hL1_m
  have hendpt_m : endpt.Mem ξ1 ξ2 ξ3 ξ4 (A0r + (64 / 289 : ℝ) * Cu1_flat - (8 / 17 : ℝ) * |L1r|) := by
    rw [← hendpt_eq]
    have t1 := mem_a4Scale (num := 64) (den := 289) hξ (by norm_num : (0 : ℤ) < 289) hCu1_m
    have t2 := mem_a4Scale (num := 8) (den := 17) hξ (by norm_num : (0 : ℤ) < 17) haL1_m
    convert mem_a4Sub (mem_a4Add hA0_m t1) t2 using 1
    push_cast; ring
  rcases ite_false_true hok with ⟨hend_not_le, hok⟩
  have hend_pos : 0 < A0r + (64 / 289 : ℝ) * Cu1_flat - (8 / 17 : ℝ) * |L1r| :=
    a4Lo_pos hξ hendpt_m (not_le.mp hend_not_le)
  have hint := evalLow4_quad_branch hξ hA0_m hL1_m hCu1_m haL1_m hok
  have hquad_flat := quad_nonneg_on_low_u1 hu1 hend_pos.le hint
  set Cu1_true := N00 v - Nperpr - (1 / 2 : ℝ) * |N01 v| * |v2r| + ∑ k : Count 4, cTerm k
  have hCu_diff : 0 ≤ (Cu1_true - Cu1_flat) * u1 ^ 2 := by
    have : Cu1_true - Cu1_flat = N00 v - (ctx.N00_lo : ℝ) / S := by
      dsimp only [Cu1_true, Cu1_flat]; ring
    rw [this]; exact mul_nonneg (by linarith only [hN00_le]) (sq_nonneg u1)
  have hquad_true : 0 ≤ A0r + L1r * u1 + Cu1_true * u1 ^ 2 := by
    have : A0r + L1r * u1 + Cu1_true * u1 ^ 2 =
        (A0r + L1r * u1 + Cu1_flat * u1 ^ 2) + (Cu1_true - Cu1_flat) * u1 ^ 2 := by ring
    linarith only [hquad_flat, hCu_diff, this]
  have hlow_le := band_low_u1_quad_le (v2 := v2r) (v3 := v3r) (v4 := v4r) v hu hρ0 hu1 hxy_unit hxr0 hyr0 mVec
  refine stereo_of_tangent_gap_nonneg v hb7 hb_lt hu hv_unit mVec ?_
  exact hquad_true.trans hlow_le

/-! #### 5D. Top-Level Step Checker `checkRegime3Step` & `checkRegime3Step_sound` -/

def checkRegime3Step (kb Db : ℤ) : Bool :=
  match mkR3Ctx kb Db with
  | none => false
  | some ctx =>
    checkHiU1 ctx &&
    checkGrid2x2x2 (evalMid4 ctx 0 1) 18 &&
    checkGrid2x2x2 (evalMid4 ctx 0 (-1)) 18 &&
    checkGrid2x2x2 (evalMid4 ctx 1 1) 18 &&
    checkGrid2x2x2 (evalMid4 ctx 1 (-1)) 18 &&
    checkGrid4x4x4 (evalLow4 ctx) 18

theorem checkRegime3Step_sound {kb Db : ℤ} (v : Param)
    (hb7 : 7 / 10 ≤ v.b) (hb_lt : v.b < 1)
    (hbL : (kb : ℝ) / (Db : ℝ) ≤ v.b) (hbR : v.b ≤ ((kb : ℝ) + 1) / (Db : ℝ))
    (hok : checkRegime3Step kb Db = true) :
    (κ6 v).Bounded v.a v.C ∧ (κ6 v).Attains v.a v.C := by
  unfold checkRegime3Step at hok
  cases hctx_opt : mkR3Ctx kb Db with
  | none => simp [hctx_opt] at hok
  | some ctx =>
    simp only [hctx_opt, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨h_hi, h_m0p⟩, h_m0n⟩, h_m1p⟩, h_m1n⟩, h_low⟩ := hok
    obtain ⟨_, _, hξ4, hp1, hp2, hDp, hN00, hN11, hN22, hdet, hctx⟩ :=
      mkR3Ctx_sound hb_lt hbL hbR hctx_opt
    refine ⟨?_, κ6_attains v hp1.le hp2.le⟩
    refine bounded_of_κ6_stereo v hb_lt hp1 hp2 hDp ?_
    intro u1 ρ w z t hu hρ0 hwL hwR hzL hzR ht0 ht1
    -- Split `u1` into Band A (`20/29 ≤ |u1|`), Band C (`|u1| ≤ 8/17`), or Band B (`8/17 ≤ |u1| ≤ 20/29`):
    rcases le_or_gt (20 / 29 : ℝ) |u1| with hBandA | hlt20
    · have hv_unit : (stereoF w) ^ 2 + (stereoG w * stereoG z) ^ 2 + (stereoG w * stereoF z) ^ 2 = 1 := by
        calc stereoF w ^ 2 + (stereoG w * stereoG z) ^ 2 + (stereoG w * stereoF z) ^ 2
            = stereoF w ^ 2 + stereoG w ^ 2 * (stereoF z ^ 2 + stereoG z ^ 2) := by ring
          _ = 1 := by rw [stereo_sq_sum z, mul_one, stereo_sq_sum w]
      exact checkHiU1_sound hb7 hb_lt hN00 hN11 hN22 hdet hctx h_hi hu hρ0 hv_unit hBandA ht0 ht1
    rcases le_or_gt |u1| (8 / 17 : ℝ) with hBandC | hgt8
    · let P_low (w' z' t' : ℝ) : Prop :=
        (0 ≤ t' ∧ t' ≤ 1) →
        let s := (1 - v.b) / v.b
        let v2 := stereoF w'; let v3 := stereoG w' * stereoG z'; let v4 := stereoG w' * stereoF z'
        let x := stereoG t'; let y := stereoF t'
        let d (k : Count 4) := u1 * h1 v k + ρ * (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k)
        (1 + s) * ∑ k : Count 4, wtR3 v k * d k ^ 2 * |x + y * (d k / v.g k)| ^ s ≤ 1 + s * y ^ 2
      have hgrid := checkGrid4x4x4_sound (P := P_low)
        (fun pw rw Dw pz rz Dz pt rt Dt hDw hrw hpwD hDz hrz hpzD hDt hrt hptD hl w' z' t' hw1 hw2 hz1 hz2 ht1' ht2' ht01 ↦
          evalLow4_sound hb7 hb_lt hξ4 hctx pw rw Dw pz rz Dz pt rt Dt
            hDw hrw hpwD hDz hrz hpzD hDt hrt hptD hl w' z' t' hw1 hw2 hz1 hz2 ht1' ht2' ht01 hu hρ0 hBandC)
        18 h_low hwL hwR hzL hzR ht0 ht1
      exact hgrid ⟨ht0, ht1⟩
    -- Band B: `8/17 < |u1| < 20/29`, split at `|u1| ≤ 3/5` and sign of `u1`:
    let P_mid (w' z' t' : ℝ) : Prop :=
      let s := (1 - v.b) / v.b
      let v2 := stereoF w'; let v3 := stereoG w' * stereoG z'; let v4 := stereoG w' * stereoF z'
      let x := stereoG t'; let y := stereoF t'
      let d (k : Count 4) := u1 * h1 v k + ρ * (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k)
      (1 + s) * ∑ k : Count 4, wtR3 v k * d k ^ 2 * |x + y * (d k / v.g k)| ^ s ≤ 1 + s * y ^ 2
    rcases le_total |u1| (3 / 5 : ℝ) with hle35 | hge35
    · rcases le_total 0 u1 with hu1_nn | hu1_np
      · have hu1_r : (8 : ℝ) / 17 ≤ u1 ∧ u1 ≤ (3 : ℝ) / 5 := by
          rw [abs_of_nonneg hu1_nn] at hgt8 hle35; exact ⟨hgt8.le, hle35⟩
        exact checkGrid2x2x2_sound (P := P_mid)
          (fun pw rw Dw pz rz Dz pt rt Dt hDw hrw hpwD hDz hrz hpzD hDt hrt hptD hl w' z' t' hw1 hw2 hz1 hz2 ht1' ht2' ↦
            evalMid4_sound hb7 hb_lt hξ4 hctx (.inl rfl) (.inl rfl) pw rw Dw pz rz Dz pt rt Dt
              hDw hrw hpwD hDz hrz hpzD hDt hrt hptD hl w' z' t' hw1 hw2 hz1 hz2 ht1' ht2' hu hρ0
              (by dsimp [pythBandParams]; exact hu1_r))
          18 h_m0p hwL hwR hzL hzR ht0 ht1
      · have hu1_r : -((3 : ℝ) / 5) ≤ u1 ∧ u1 ≤ -((8 : ℝ) / 17) := by
          rw [abs_of_nonpos hu1_np] at hgt8 hle35; constructor <;> linarith
        exact checkGrid2x2x2_sound (P := P_mid)
          (fun pw rw Dw pz rz Dz pt rt Dt hDw hrw hpwD hDz hrz hpzD hDt hrt hptD hl w' z' t' hw1 hw2 hz1 hz2 ht1' ht2' ↦
            evalMid4_sound hb7 hb_lt hξ4 hctx (.inl rfl) (.inr rfl) pw rw Dw pz rz Dz pt rt Dt
              hDw hrw hpwD hDz hrz hpzD hDt hrt hptD hl w' z' t' hw1 hw2 hz1 hz2 ht1' ht2' hu hρ0
              (by dsimp [pythBandParams]; exact hu1_r))
          18 h_m0n hwL hwR hzL hzR ht0 ht1
    · rcases le_total 0 u1 with hu1_nn | hu1_np
      · have hu1_r : (3 : ℝ) / 5 ≤ u1 ∧ u1 ≤ (20 : ℝ) / 29 := by
          rw [abs_of_nonneg hu1_nn] at hlt20 hge35; exact ⟨hge35, hlt20.le⟩
        exact checkGrid2x2x2_sound (P := P_mid)
          (fun pw rw Dw pz rz Dz pt rt Dt hDw hrw hpwD hDz hrz hpzD hDt hrt hptD hl w' z' t' hw1 hw2 hz1 hz2 ht1' ht2' ↦
            evalMid4_sound hb7 hb_lt hξ4 hctx (.inr rfl) (.inl rfl) pw rw Dw pz rz Dz pt rt Dt
              hDw hrw hpwD hDz hrz hpzD hDt hrt hptD hl w' z' t' hw1 hw2 hz1 hz2 ht1' ht2' hu hρ0
              (by dsimp [pythBandParams]; exact hu1_r))
          18 h_m1p hwL hwR hzL hzR ht0 ht1
      · have hu1_r : -((20 : ℝ) / 29) ≤ u1 ∧ u1 ≤ -((3 : ℝ) / 5) := by
          rw [abs_of_nonpos hu1_np] at hlt20 hge35; constructor <;> linarith
        exact checkGrid2x2x2_sound (P := P_mid)
          (fun pw rw Dw pz rz Dz pt rt Dt hDw hrw hpwD hDz hrz hpzD hDt hrt hptD hl w' z' t' hw1 hw2 hz1 hz2 ht1' ht2' ↦
            evalMid4_sound hb7 hb_lt hξ4 hctx (.inr rfl) (.inr rfl) pw rw Dw pz rz Dz pt rt Dt
              hDw hrw hpwD hDz hrz hpzD hDt hrt hptD hl w' z' t' hw1 hw2 hz1 hz2 ht1' ht2' hu hρ0
              (by dsimp [pythBandParams]; exact hu1_r))
          18 h_m1n hwL hwR hzL hzR ht0 ht1

end TruthMines.Results.AdderFourth.Regime3
