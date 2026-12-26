module

public import TruthMines.Results.AdderFourth.Regime1Base

/-!
# Certified integer & affine checkers for Regime 1 (`a ∈ (1, 61/50]`)

Implements strict constructor-matching fixed-point evaluators (`S = iaffScale = 10^9`) and proves
their soundness for:
1. `checkLDLRange`: `LDL3Pos (SeDivB v)` and `LDL4Pos (MoDivB v)` across `880` micro-steps on `(0, 11/50]`,
2. `checkTailRange`: `W1` second-derivative bound for `c ≥ 7/4` across `88` steps on `(0, 11/50]`,
3. `checkCompactRange`: `W1` second-derivative bound for `c ∈ [0, 7/4]` across `88` steps on `(0, 11/50]`.
-/

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime1

open Finset Function Real

/-! ### A. Strict WHNF binders, scalar intervals, square roots, and `IAff` helpers -/

def bindZ {α : Type} (x : ℤ) (k : ℤ → α) : α :=
  match x with
  | Int.ofNat n => k (Int.ofNat n)
  | Int.negSucc n => k (Int.negSucc n)

@[simp] theorem bindZ_eq {α : Type} (x : ℤ) (k : ℤ → α) : bindZ x k = k x := by
  cases x <;> rfl

def bindA {α : Type} (a : IAff) (k : IAff → α) : α :=
  bindZ a.c0 fun c0 => bindZ a.c1 fun c1 => bindZ a.e fun e => k ⟨c0, c1, e⟩

@[simp] theorem bindA_eq {α : Type} (a : IAff) (k : IAff → α) : bindA a k = k a := by
  rcases a with ⟨_ | _, _ | _, _ | _⟩ <;> rfl

def bindIv {α : Type} (iv : ℤ × ℤ) (k : ℤ × ℤ → α) : α :=
  bindZ iv.1 fun a => bindZ iv.2 fun b => k (a, b)

@[simp] theorem bindIv_eq {α : Type} (iv : ℤ × ℤ) (k : ℤ × ℤ → α) : bindIv iv k = k iv := by
  rcases iv with ⟨_ | _, _ | _⟩ <;> rfl

abbrev S : ℤ := iaffScale

theorem S_int_pos : (0 : ℤ) < S := by decide
theorem S_real_pos : (0 : ℝ) < (S : ℝ) := by unfold S iaffScale; norm_num

def LN2_L : ℤ := 693147180
def LN2_R : ℤ := 693147181
def LN3_L : ℤ := 1098612288
def LN3_R : ℤ := 1098612289
def LN4_L : ℤ := 2 * LN2_L
def LN4_R : ℤ := 2 * LN2_R
def LN6_L : ℤ := LN2_L + LN3_L
def LN6_R : ℤ := LN2_R + LN3_R
def LN32_L : ℤ := LN3_L - LN2_R
def LN32_R : ℤ := LN3_R - LN2_L

def fdiv (a b : ℤ) : ℤ := a / b
def iabs (x : ℤ) : ℤ := (x.natAbs : ℤ)

theorem iabs_eq (x : ℤ) : iabs x = |x| := Int.natCast_natAbs x

theorem fdiv_le (n d : ℤ) (hd : 0 < d) : ((fdiv n d : ℤ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
  unfold fdiv
  have hdR : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  have h1 : d * (n / d) ≤ n := by
    have := Int.emod_add_mul_ediv n d
    have hmod : 0 ≤ n % d := Int.emod_nonneg n hd.ne'
    omega
  exact (le_div_iff₀ hdR).mpr (by exact_mod_cast (by linarith : (n / d) * d ≤ n))

theorem fdiv_sub_le (n d : ℤ) (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) - ((fdiv n d : ℤ) : ℝ) ≤ 1 := by
  unfold fdiv
  have hdR : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  have h2 : n ≤ d * (n / d) + d := by
    have := Int.emod_add_mul_ediv n d
    have hmod : n % d < d := Int.emod_lt_of_pos n hd
    omega
  rw [sub_le_iff_le_add, div_le_iff₀ hdR]
  have h2R : (n : ℝ) ≤ (d : ℝ) * ((n / d : ℤ) : ℝ) + (d : ℝ) := by exact_mod_cast h2
  linarith

theorem le_cdiv (n d : ℤ) (hd : 0 < d) : (n : ℝ) / (d : ℝ) ≤ ((cdiv n d : ℤ) : ℝ) := by
  unfold cdiv
  have hdR : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  have h : n ≤ d * ((n + d - 1) / d) := by
    have h1 := Int.emod_add_mul_ediv (n + d - 1) d
    have hmod : (n + d - 1) % d < d := Int.emod_lt_of_pos (n + d - 1) hd
    omega
  have hR : (n : ℝ) ≤ (d : ℝ) * (((n + d - 1) / d : ℤ) : ℝ) := by exact_mod_cast h
  exact (div_le_iff₀ hdR).mpr (by linarith)

/-- Scalar fixed-point interval membership `lo / S ≤ x ≤ hi / S`. -/
def IvMem (iv : ℤ × ℤ) (x : ℝ) : Prop :=
  (iv.1 : ℝ) / (S : ℝ) ≤ x ∧ x ≤ (iv.2 : ℝ) / (S : ℝ)

theorem ln4_iv : IvMem (LN4_L, LN4_R) (Real.log 4) := by
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  rw [h4]; unfold IvMem LN4_L LN4_R LN2_L LN2_R S iaffScale
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> norm_num <;> linarith

theorem ln6_iv : IvMem (LN6_L, LN6_R) (Real.log 6) := by
  have h6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [h6]; unfold IvMem LN6_L LN6_R LN2_L LN2_R LN3_L LN3_R S iaffScale
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_gt_d9
  have h4 := Real.log_three_lt_d9
  constructor <;> norm_num <;> linarith

theorem ln32_iv : IvMem (LN32_L, LN32_R) (Real.log (3 / 2)) := by
  have h32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  rw [h32]; unfold IvMem LN32_L LN32_R LN2_L LN2_R LN3_L LN3_R S iaffScale
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_gt_d9
  have h4 := Real.log_three_lt_d9
  constructor <;> norm_num <;> linarith

def ivAdd (a b : ℤ × ℤ) : ℤ × ℤ :=
  bindIv a fun a => bindIv b fun b => (a.1 + b.1, a.2 + b.2)

def ivSub (a b : ℤ × ℤ) : ℤ × ℤ :=
  bindIv a fun a => bindIv b fun b => (a.1 - b.2, a.2 - b.1)

def ivMul (a b : ℤ × ℤ) : ℤ × ℤ :=
  bindIv a fun a => bindIv b fun b =>
  bindZ (a.1 * b.1) fun p1 => bindZ (a.1 * b.2) fun p2 =>
  bindZ (a.2 * b.1) fun p3 => bindZ (a.2 * b.2) fun p4 =>
  (fdiv (min (min p1 p2) (min p3 p4)) S, cdiv (max (max p1 p2) (max p3 p4)) S)

def ivSq (a : ℤ × ℤ) : ℤ × ℤ :=
  bindIv a fun a =>
  bindZ (a.1 * a.1) fun p1 => bindZ (a.2 * a.2) fun p2 =>
  if a.1 ≤ 0 && 0 ≤ a.2 then (0, cdiv (max p1 p2) S)
  else (fdiv (min p1 p2) S, cdiv (max p1 p2) S)

def ivDivPos (a b : ℤ × ℤ) : ℤ × ℤ :=
  bindIv a fun a => bindIv b fun b =>
  (if 0 ≤ a.1 then fdiv (a.1 * S) b.2 else fdiv (a.1 * S) b.1,
   if 0 ≤ a.2 then cdiv (a.2 * S) b.1 else cdiv (a.2 * S) b.2)

theorem ivAdd_mem {a b : ℤ × ℤ} {x y : ℝ} (ha : IvMem a x) (hb : IvMem b y) :
    IvMem (ivAdd a b) (x + y) := by
  unfold ivAdd IvMem at *; simp only [bindIv_eq]; push_cast
  rw [add_div, add_div]; constructor <;> linarith

theorem ivSub_mem {a b : ℤ × ℤ} {x y : ℝ} (ha : IvMem a x) (hb : IvMem b y) :
    IvMem (ivSub a b) (x - y) := by
  unfold ivSub IvMem at *; simp only [bindIv_eq]; push_cast
  rw [sub_div, sub_div]; constructor <;> linarith

private theorem mul_mem_four {xL xR yL yR x y : ℝ} (hxL : xL ≤ x) (hxR : x ≤ xR)
    (hyL : yL ≤ y) (hyR : y ≤ yR) :
    min (min (xL * yL) (xL * yR)) (min (xR * yL) (xR * yR)) ≤ x * y ∧
    x * y ≤ max (max (xL * yL) (xL * yR)) (max (xR * yL) (xR * yR)) := by
  have h1 := min_le_left (min (xL * yL) (xL * yR)) (min (xR * yL) (xR * yR))
  have h2 := min_le_right (min (xL * yL) (xL * yR)) (min (xR * yL) (xR * yR))
  have h1a := h1.trans (min_le_left (xL * yL) (xL * yR))
  have h1b := h1.trans (min_le_right (xL * yL) (xL * yR))
  have h2a := h2.trans (min_le_left (xR * yL) (xR * yR))
  have h2b := h2.trans (min_le_right (xR * yL) (xR * yR))
  have g1 := le_max_left (max (xL * yL) (xL * yR)) (max (xR * yL) (xR * yR))
  have g2 := le_max_right (max (xL * yL) (xL * yR)) (max (xR * yL) (xR * yR))
  have g1a := (le_max_left (xL * yL) (xL * yR)).trans g1
  have g1b := (le_max_right (xL * yL) (xL * yR)).trans g1
  have g2a := (le_max_left (xR * yL) (xR * yR)).trans g2
  have g2b := (le_max_right (xR * yL) (xR * yR)).trans g2
  rcases le_or_gt 0 (x - xL) with _ | _
  · rcases le_or_gt 0 y with hy0 | hy0
    · constructor
      · rcases le_or_gt 0 xL with hx0 | hx0
        · nlinarith
        · nlinarith
      · rcases le_or_gt 0 xR with hx0 | hx0
        · nlinarith
        · nlinarith
    · constructor
      · rcases le_or_gt 0 xR with hx0 | hx0
        · nlinarith
        · nlinarith
      · rcases le_or_gt 0 xL with hx0 | hx0
        · nlinarith
        · nlinarith
  · exfalso; linarith

theorem ivMul_mem {a b : ℤ × ℤ} {x y : ℝ} (ha : IvMem a x) (hb : IvMem b y) :
    IvMem (ivMul a b) (x * y) := by
  unfold ivMul IvMem at *; simp only [bindIv_eq, bindZ_eq]
  have hS := S_real_pos
  have hS2 : (0 : ℝ) < (S : ℝ) ^ 2 := sq_pos_of_pos hS
  have ⟨hmL, hmR⟩ := mul_mem_four ha.1 ha.2 hb.1 hb.2
  set m_lo : ℤ := min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2))
  set m_hi : ℤ := max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2))
  have hdiv_eq (u v : ℤ) : ((u * v : ℤ) : ℝ) / ((S : ℝ) ^ 2) = ((u : ℝ) / S) * ((v : ℝ) / S) := by
    push_cast; ring
  have hcastL : (m_lo : ℝ) / ((S : ℝ) ^ 2) =
      min (min ((a.1 : ℝ) / S * ((b.1 : ℝ) / S)) ((a.1 : ℝ) / S * ((b.2 : ℝ) / S)))
          (min ((a.2 : ℝ) / S * ((b.1 : ℝ) / S)) ((a.2 : ℝ) / S * ((b.2 : ℝ) / S))) := by
    simp only [m_lo, Int.cast_min]
    rw [← min_div_div_right hS2.le, ← min_div_div_right hS2.le, ← min_div_div_right hS2.le,
      hdiv_eq, hdiv_eq, hdiv_eq, hdiv_eq]
  have hcastR : (m_hi : ℝ) / ((S : ℝ) ^ 2) =
      max (max ((a.1 : ℝ) / S * ((b.1 : ℝ) / S)) ((a.1 : ℝ) / S * ((b.2 : ℝ) / S)))
          (max ((a.2 : ℝ) / S * ((b.1 : ℝ) / S)) ((a.2 : ℝ) / S * ((b.2 : ℝ) / S))) := by
    simp only [m_hi, Int.cast_max]
    rw [← max_div_div_right hS2.le, ← max_div_div_right hS2.le, ← max_div_div_right hS2.le,
      hdiv_eq, hdiv_eq, hdiv_eq, hdiv_eq]
  constructor
  · have h1 := div_le_div_of_nonneg_right (fdiv_le m_lo S S_int_pos) hS.le
    rw [div_div, ← sq, hcastL] at h1
    exact h1.trans hmL
  · have h2 := div_le_div_of_nonneg_right (le_cdiv m_hi S S_int_pos) hS.le
    rw [div_div, ← sq, hcastR] at h2
    exact hmR.trans h2

theorem ivSq_mem {a : ℤ × ℤ} {x : ℝ} (ha : IvMem a x) : IvMem (ivSq a) (x ^ 2) := by
  have hmm := ivMul_mem ha ha
  rw [← _root_.sq] at hmm
  unfold ivSq ivMul IvMem at *
  simp only [bindIv_eq, bindZ_eq] at hmm ⊢
  have hmax_eq : max (max (a.1 * a.1) (a.1 * a.2)) (max (a.2 * a.1) (a.2 * a.2)) =
      max (a.1 * a.1) (a.2 * a.2) := by
    have h1 : a.1 * a.2 ≤ max (a.1 * a.1) (a.2 * a.2) := by
      rcases le_total a.1 a.2 with h | h
      · rcases le_or_gt 0 a.1 with hp | hn
        · exact le_trans (by nlinarith) (le_max_right _ _)
        · rcases le_or_gt 0 a.2 with hp2 | hn2
          · exact le_trans (by nlinarith) (le_max_left _ _)
          · exact le_trans (by nlinarith) (le_max_left _ _)
      · rcases le_or_gt 0 a.2 with hp | hn
        · exact le_trans (by nlinarith) (le_max_left _ _)
        · rcases le_or_gt 0 a.1 with hp1 | hn1
          · exact le_trans (by nlinarith) (le_max_right _ _)
          · exact le_trans (by nlinarith) (le_max_right _ _)
    have h2 : a.2 * a.1 = a.1 * a.2 := mul_comm _ _
    rw [h2]
    exact le_antisymm
      (max_le (max_le (le_max_left _ _) h1) (max_le h1 (le_max_right _ _)))
      (max_le ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_right _ _)))
  rw [hmax_eq] at hmm
  split_ifs with hcond
  · simp only [Int.cast_zero, zero_div]
    exact ⟨sq_nonneg x, hmm.2⟩
  · refine ⟨?_, hmm.2⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hmin_eq : min (min (a.1 * a.1) (a.1 * a.2)) (min (a.2 * a.1) (a.2 * a.2)) =
        min (a.1 * a.1) (a.2 * a.2) := by
      have ha_le : a.1 ≤ a.2 := by
        have := (div_le_div_iff_of_pos_right S_real_pos).mp (ha.1.trans ha.2)
        exact_mod_cast this
      have hsame : min (a.1 * a.1) (a.2 * a.2) ≤ a.1 * a.2 := by
        by_cases h1 : a.1 ≤ 0
        · have h2 : a.2 < 0 := by omega
          exact (min_le_right _ _).trans (by nlinarith)
        · have h1' : 0 < a.1 := by omega
          exact (min_le_left _ _).trans (by nlinarith)
      rw [mul_comm a.2 a.1]
      exact le_antisymm
        (le_min ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _)))
        (le_min (le_min (min_le_left _ _) hsame) (le_min hsame (min_le_right _ _)))
    rw [hmin_eq] at hmm
    exact hmm.1

theorem ivDivPos_mem {a b : ℤ × ℤ} {x y : ℝ} (ha : IvMem a x) (hb : IvMem b y) (hb0 : 0 < b.1) :
    IvMem (ivDivPos a b) (x / y) := by
  unfold ivDivPos IvMem at *; simp only [bindIv_eq]
  have hS := S_real_pos
  have hb1R : (0 : ℝ) < (b.1 : ℝ) := Int.cast_pos.mpr hb0
  have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hb1R hS) hb.1
  have hb2_pos : 0 < b.2 := by
    have : (b.1 : ℝ) ≤ (b.2 : ℝ) := (div_le_div_iff_of_pos_right hS).mp (hb.1.trans hb.2)
    have : b.1 ≤ b.2 := by exact_mod_cast this
    omega
  have hb2R : (0 : ℝ) < (b.2 : ℝ) := Int.cast_pos.mpr hb2_pos
  constructor
  · split_ifs with ha1
    · have ha1R : (0 : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast ha1
      have h1 := div_le_div_of_nonneg_right (fdiv_le (a.1 * S) b.2 hb2_pos) hS.le
      have h2 : ((a.1 * S : ℤ) : ℝ) / (b.2 : ℝ) / (S : ℝ) = ((a.1 : ℝ) / S) / ((b.2 : ℝ) / S) := by
        push_cast; field_simp [hS.ne', hb2R.ne']
      rw [h2] at h1
      exact h1.trans (div_le_div₀ (ha.1.trans' (div_nonneg ha1R hS.le)) ha.1 hy_pos hb.2)
    · have ha1n : (a.1 : ℝ) / S ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : a.1 ≤ 0)) hS.le
      have h1 := div_le_div_of_nonneg_right (fdiv_le (a.1 * S) b.1 hb0) hS.le
      have h2 : ((a.1 * S : ℤ) : ℝ) / (b.1 : ℝ) / (S : ℝ) = ((a.1 : ℝ) / S) / ((b.1 : ℝ) / S) := by
        push_cast; field_simp [hS.ne', hb1R.ne']
      rw [h2] at h1
      have h3 : ((a.1 : ℝ) / S) / ((b.1 : ℝ) / S) ≤ ((a.1 : ℝ) / S) / y := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_left (inv_anti₀ (div_pos hb1R hS) hb.1) ha1n
      exact h1.trans (h3.trans (div_le_div_of_nonneg_right ha.1 hy_pos.le))
  · split_ifs with ha2
    · have ha2R : (0 : ℝ) ≤ (a.2 : ℝ) := by exact_mod_cast ha2
      have h1 := div_le_div_of_nonneg_right (le_cdiv (a.2 * S) b.1 hb0) hS.le
      have h2 : ((a.2 * S : ℤ) : ℝ) / (b.1 : ℝ) / (S : ℝ) = ((a.2 : ℝ) / S) / ((b.1 : ℝ) / S) := by
        push_cast; field_simp [hS.ne', hb1R.ne']
      rw [h2] at h1
      exact (div_le_div₀ (div_nonneg ha2R hS.le) ha.2 (div_pos hb1R hS) hb.1).trans h1
    · have ha2n : (a.2 : ℝ) / S ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : a.2 ≤ 0)) hS.le
      have h1 := div_le_div_of_nonneg_right (le_cdiv (a.2 * S) b.2 hb2_pos) hS.le
      have h2 : ((a.2 * S : ℤ) : ℝ) / (b.2 : ℝ) / (S : ℝ) = ((a.2 : ℝ) / S) / ((b.2 : ℝ) / S) := by
        push_cast; field_simp [hS.ne', hb2R.ne']
      rw [h2] at h1
      have h3 : ((a.2 : ℝ) / S) / y ≤ ((a.2 : ℝ) / S) / ((b.2 : ℝ) / S) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_left (inv_anti₀ hy_pos hb.2) ha2n
      exact ((div_le_div_of_nonneg_right ha.2 hy_pos.le).trans h3).trans h1

/-! #### `IAff` upper bound, constant interval conversion, `iaAbsHi`, `iaPosHi`, and `sqrtA` -/

theorem ia_hi_ge {a : IAff} {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : a.Mem t x) :
    x ≤ (a.hi : ℝ) / (S : ℝ) := by
  have hS := S_real_pos
  have heq : (a.c0 : ℝ) + (a.c1 : ℝ) * t = (1 - t) * (a.c0 : ℝ) + t * ((a.c0 : ℝ) + (a.c1 : ℝ)) := by ring
  have hlin : (a.c0 : ℝ) + (a.c1 : ℝ) * t ≤ ((max a.c0 (a.c0 + a.c1) : ℤ) : ℝ) := by
    rw [heq, Int.cast_max, Int.cast_add]
    nlinarith [le_max_left (a.c0 : ℝ) ((a.c0 : ℝ) + (a.c1 : ℝ)),
      le_max_right (a.c0 : ℝ) ((a.c0 : ℝ) + (a.c1 : ℝ))]
  have h2 := (abs_le.mp ha).2
  unfold IAff.hi S
  push_cast
  rw [add_div]
  have h1' : ((a.c0 : ℝ) + (a.c1 : ℝ) * t) / (iaffScale : ℝ) ≤
      ((max a.c0 (a.c0 + a.c1) : ℤ) : ℝ) / (iaffScale : ℝ) :=
    div_le_div_of_nonneg_right hlin hS.le
  rw [Int.cast_max, Int.cast_add] at h1'
  linarith

def iaIv (lo hi : ℤ) : IAff :=
  bindZ ((lo + hi) / 2) fun c0 => ⟨c0, 0, max (c0 - lo) (hi - c0)⟩

theorem mem_iaIv {lo hi : ℤ} {t x : ℝ} (hx : IvMem (lo, hi) x) : (iaIv lo hi).Mem t x := by
  unfold iaIv IAff.Mem IvMem S at *; simp only [bindZ_eq, Int.cast_zero, zero_mul, add_zero]
  have hS : (0 : ℝ) < (iaffScale : ℝ) := S_real_pos
  set c0 := (lo + hi) / 2
  have h1 : (c0 : ℝ) - ((max (c0 - lo) (hi - c0) : ℤ) : ℝ) ≤ (lo : ℝ) := by
    rw [Int.cast_max, Int.cast_sub, Int.cast_sub]
    linarith [le_max_left ((c0 : ℝ) - lo) ((hi : ℝ) - c0)]
  have h2 : (hi : ℝ) ≤ (c0 : ℝ) + ((max (c0 - lo) (hi - c0) : ℤ) : ℝ) := by
    rw [Int.cast_max, Int.cast_sub, Int.cast_sub]
    linarith [le_max_right ((c0 : ℝ) - lo) ((hi : ℝ) - c0)]
  rw [abs_le]
  constructor
  · have := div_le_div_of_nonneg_right h1 hS.le
    rw [sub_div] at this; linarith [hx.1]
  · have := div_le_div_of_nonneg_right h2 hS.le
    rw [add_div] at this; linarith [hx.2]

def iaAbsHi (a : IAff) : IAff :=
  bindA a fun a =>
  bindZ a.lo fun lo => bindZ a.hi fun hi =>
  if 0 ≤ lo then a else if hi ≤ 0 then a.neg else ⟨max (-lo) hi, 0, 0⟩

theorem mem_iaAbsHi {a : IAff} {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : a.Mem t x) :
    ∃ y : ℝ, |x| ≤ y ∧ (iaAbsHi a).Mem t y := by
  unfold iaAbsHi; simp only [bindA_eq, bindZ_eq]
  have hlo := IAff.lo_le ht0 ht1 ha
  have hhi := ia_hi_ge ht0 ht1 ha
  have hS := S_real_pos
  split_ifs with h1 h2
  · have hx0 : 0 ≤ x := le_trans (div_nonneg (by exact_mod_cast h1) hS.le) hlo
    exact ⟨x, by rw [abs_of_nonneg hx0], ha⟩
  · have hx0 : x ≤ 0 := le_trans hhi (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h2) hS.le)
    exact ⟨-x, by rw [abs_of_nonpos hx0], IAff.mem_neg ha⟩
  · refine ⟨((max (-a.lo) a.hi : ℤ) : ℝ) / (S : ℝ), ?_, ?_⟩
    · rw [abs_le, Int.cast_max, Int.cast_neg]
      constructor
      · have : -(max (-(a.lo : ℝ)) (a.hi : ℝ) / (S : ℝ)) ≤ (a.lo : ℝ) / (S : ℝ) := by
          rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith [le_max_left (-(a.lo : ℝ)) (a.hi : ℝ)]) hS.le
        exact this.trans hlo
      · exact hhi.trans (div_le_div_of_nonneg_right (le_max_right _ _) hS.le)
    · unfold IAff.Mem S; simp

def iaPosHi (a : IAff) : IAff :=
  bindA a fun a =>
  bindZ a.lo fun lo => bindZ a.hi fun hi =>
  if 0 ≤ lo then a else if hi ≤ 0 then ⟨0, 0, 0⟩ else ⟨hi, 0, 0⟩

theorem mem_iaPosHi {a : IAff} {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : a.Mem t x) :
    ∃ y : ℝ, 0 ≤ y ∧ x ≤ y ∧ (iaPosHi a).Mem t y := by
  unfold iaPosHi; simp only [bindA_eq, bindZ_eq]
  have hlo := IAff.lo_le ht0 ht1 ha
  have hhi := ia_hi_ge ht0 ht1 ha
  have hS := S_real_pos
  split_ifs with h1 h2
  · have hx0 : 0 ≤ x := le_trans (div_nonneg (by exact_mod_cast h1) hS.le) hlo
    exact ⟨x, hx0, le_rfl, ha⟩
  · have hx0 : x ≤ 0 := le_trans hhi (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h2) hS.le)
    exact ⟨0, le_rfl, hx0, by unfold IAff.Mem; simp⟩
  · have hhi_pos : 0 < a.hi := by omega
    exact ⟨(a.hi : ℝ) / (S : ℝ), div_nonneg (by exact_mod_cast hhi_pos.le) hS.le, hhi,
      by unfold IAff.Mem S; simp⟩

def newtonIter (n : ℤ) : Nat → ℤ → ℤ
  | 0, r => r
  | k + 1, r => bindZ ((r + n / r) / 2) (newtonIter n k)

def isqrtNewton (n : ℤ) : ℤ :=
  bindZ n fun n => newtonIter n 10 S

def isqrtLo (n : ℤ) : ℤ :=
  bindZ n fun n =>
  if n ≤ 0 then 0 else
    bindZ (n * S) fun m =>
    bindZ (isqrtNewton m) fun r =>
    bindZ (if r * r > m then r - 1 else r) fun r1 =>
    if r1 > 0 && r1 * r1 ≤ m then r1 else 0

def isqrtHi (n : ℤ) : ℤ :=
  bindZ n fun n =>
  if n ≤ 0 then 0 else
    bindZ (n * S) fun m =>
    bindZ (isqrtNewton m) fun r =>
    bindZ (if r * r < m then r + 1 else r) fun r1 =>
    if r1 ≥ 0 && m ≤ r1 * r1 then r1 else m + 1

theorem isqrtLo_sound {n : ℤ} {x : ℝ} (_hx0 : 0 ≤ x) (hx : (n : ℝ) / (S : ℝ) ≤ x) :
    (isqrtLo n : ℝ) / (S : ℝ) ≤ Real.sqrt x := by
  unfold isqrtLo; simp only [bindZ_eq]
  have hS := S_real_pos
  by_cases hn : n ≤ 0
  · simp only [↓reduceIte, hn]; simp [Real.sqrt_nonneg x]
  · simp only [↓reduceIte, hn]
    set m := n * S
    set r := isqrtNewton m
    set r1 := if r * r > m then r - 1 else r
    by_cases hok : (r1 > 0 && r1 * r1 ≤ m) = true
    · simp only [↓reduceIte, hok]
      simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt] at hok
      have hr1_sq : (r1 : ℝ) * (r1 : ℝ) ≤ (n : ℝ) * (S : ℝ) := by exact_mod_cast hok.2
      have hdiv : ((r1 : ℝ) / (S : ℝ)) ^ 2 ≤ x := by
        refine (?_ : ((r1 : ℝ) / (S : ℝ)) ^ 2 ≤ (n : ℝ) / (S : ℝ)).trans hx
        rw [div_pow, div_le_iff₀ (sq_pos_of_pos hS)]
        have : (n : ℝ) / (S : ℝ) * (S : ℝ) ^ 2 = (n : ℝ) * (S : ℝ) := by field_simp [hS.ne']
        nlinarith
      exact Real.le_sqrt_of_sq_le hdiv
    · rw [Bool.not_eq_true] at hok; simp [hok, Real.sqrt_nonneg x]

theorem isqrtHi_nonneg (n : ℤ) : 0 ≤ isqrtHi n := by
  unfold isqrtHi; simp only [bindZ_eq]
  have hS : 0 < S := S_int_pos
  by_cases hn : n ≤ 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    set m := n * S
    set r := isqrtNewton m
    set r1 := if r * r < m then r + 1 else r
    cases hok : (r1 ≥ 0 && m ≤ r1 * r1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have : 0 < m := mul_pos (by omega) hS
      linarith
    · simp only [↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at hok
      exact hok.1

theorem isqrtHi_sound {n : ℤ} {x : ℝ} (hn : 0 ≤ n) (hx : x ≤ (n : ℝ) / (S : ℝ)) :
    Real.sqrt x ≤ (isqrtHi n : ℝ) / (S : ℝ) := by
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [Real.sqrt_eq_zero_of_nonpos hx0]
    exact div_nonneg (by exact_mod_cast isqrtHi_nonneg n) S_real_pos.le
  unfold isqrtHi; simp only [bindZ_eq]
  have hS := S_real_pos
  have hSi := S_int_pos
  by_cases hn0 : n ≤ 0
  · have hn_eq : n = 0 := by omega
    subst hn_eq; simp at hx; linarith
  · simp only [↓reduceIte, hn0]
    set m := n * S
    set r := isqrtNewton m
    set r1 := if r * r < m then r + 1 else r
    cases hok : (r1 ≥ 0 && m ≤ r1 * r1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnp : 0 < n := by omega
      have hmp : 1 ≤ m := mul_pos hnp hSi
      have hsq_int : n * S ≤ (m + 1) * (m + 1) := by change n * S ≤ (n * S + 1) * (n * S + 1); nlinarith
      have hr_sq : (n : ℝ) * (S : ℝ) ≤ ((m + 1 : ℤ) : ℝ) * ((m + 1 : ℤ) : ℝ) := by exact_mod_cast hsq_int
      refine Real.sqrt_le_iff.mpr ⟨div_nonneg (by exact_mod_cast (by linarith : 0 ≤ m + 1)) hS.le, hx.trans ?_⟩
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos hS)]
      have : (n : ℝ) / (S : ℝ) * (S : ℝ) ^ 2 = (n : ℝ) * (S : ℝ) := by field_simp [hS.ne']
      nlinarith
    · simp only [↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at hok
      have hr1_nn : (0 : ℝ) ≤ (r1 : ℝ) := by exact_mod_cast hok.1
      have hr1_sq : (n : ℝ) * (S : ℝ) ≤ (r1 : ℝ) * (r1 : ℝ) := by exact_mod_cast hok.2
      refine Real.sqrt_le_iff.mpr ⟨div_nonneg hr1_nn hS.le, hx.trans ?_⟩
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos hS)]
      have : (n : ℝ) / (S : ℝ) * (S : ℝ) ^ 2 = (n : ℝ) * (S : ℝ) := by field_simp [hS.ne']
      nlinarith

def sqrtA (a : IAff) : IAff :=
  bindA a fun a =>
  bindZ a.lo fun L =>
  if L ≤ 0 then ⟨0, 0, S * S⟩
  else
    bindZ (2 * a.c0 + a.c1) fun x0_2 =>
    bindZ (isqrtNewton ((x0_2 * S) / 2)) fun r0 =>
    if r0 ≤ 0 then ⟨0, 0, S * S⟩
    else
      bindZ ((r0 * r0 + a.c0 * S) / (2 * r0)) fun c0 =>
      bindZ ((a.c1 * S) / (2 * r0)) fun c1 =>
      bindZ (iabs (x0_2 * S - 2 * r0 * r0) + (iabs a.c1 + 2 * a.e) * S) fun d0 =>
      bindZ (cdiv (d0 * d0) (8 * r0 * r0 * r0)) fun e_quad =>
      bindZ (cdiv (a.e * S) (2 * r0)) fun e_lin =>
      ⟨c0, c1, e_quad + e_lin + 2⟩

theorem mem_sqrtA {a : IAff} {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : a.Mem t x) (hlo : 0 < (sqrtA a).lo) :
    (sqrtA a).Mem t (Real.sqrt x) := by
  have hS := S_real_pos
  have hSi := S_int_pos
  unfold sqrtA at hlo ⊢
  simp only [bindA_eq, bindZ_eq] at hlo ⊢
  by_cases hL_le : a.lo ≤ 0
  · simp only [↓reduceIte, hL_le] at hlo; unfold IAff.lo S iaffScale at hlo; norm_num at hlo
  simp only [↓reduceIte, hL_le] at hlo ⊢
  have hL : 0 < a.lo := by omega
  set x0_2 : ℤ := 2 * a.c0 + a.c1
  set r0 : ℤ := isqrtNewton ((x0_2 * S) / 2)
  by_cases hr0_le : r0 ≤ 0
  · simp only [↓reduceIte, hr0_le] at hlo; unfold IAff.lo S iaffScale at hlo; norm_num at hlo
  simp only [↓reduceIte, hr0_le]
  have hr0 : 0 < r0 := by omega
  have hx_pos : 0 < x := IAff.lo_pos ht0 ht1 ha hL
  have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
  have hr0R : (0 : ℝ) < (r0 : ℝ) := Int.cast_pos.mpr hr0
  set ρ : ℝ := (r0 : ℝ) / (S : ℝ)
  have hρ : 0 < ρ := div_pos hr0R hS
  set Ax : ℝ := ((a.c0 : ℝ) + (a.c1 : ℝ) * t) / (S : ℝ)
  set dx : ℝ := x - Ax
  have hdx : |dx| ≤ (a.e : ℝ) / (S : ℝ) := ha
  have hid_sqrt : Real.sqrt x - (ρ ^ 2 + Ax) / (2 * ρ) =
      dx / (2 * ρ) - (x - ρ ^ 2) ^ 2 / (2 * ρ * (Real.sqrt x + ρ) ^ 2) := by
    have hden : 2 * ρ * (Real.sqrt x + ρ) ^ 2 ≠ 0 :=
      mul_ne_zero (by positivity) (pow_ne_zero 2 (add_pos (Real.sqrt_pos.mpr hx_pos) hρ).ne')
    have hx_ax : Ax = x - dx := by simp only [dx]; ring
    rw [hx_ax]
    apply eq_of_sub_eq_zero
    have hmul : (Real.sqrt x - (ρ ^ 2 + (x - dx)) / (2 * ρ) -
        (dx / (2 * ρ) - (x - ρ ^ 2) ^ 2 / (2 * ρ * (Real.sqrt x + ρ) ^ 2))) *
        (2 * ρ * (Real.sqrt x + ρ) ^ 2) = 0 := by
      have hden0 : Real.sqrt x + ρ ≠ 0 := (add_pos (Real.sqrt_pos.mpr hx_pos) hρ).ne'
      set sqx := Real.sqrt x
      have hx_eq : x = sqx ^ 2 := hsqx.symm
      rw [hx_eq]
      field_simp [hρ.ne', hden0]; ring
    exact (mul_eq_zero.mp hmul).resolve_right hden
  set d0 : ℤ := iabs (x0_2 * S - 2 * r0 * r0) + (iabs a.c1 + 2 * a.e) * S
  have hd0_bound : 2 * (S : ℝ) ^ 2 * |x - ρ ^ 2| ≤ (d0 : ℝ) := by
    have hdecomp : 2 * (S : ℝ) ^ 2 * (x - ρ ^ 2) =
        ((x0_2 : ℝ) * (S : ℝ) - 2 * (r0 : ℝ) * (r0 : ℝ)) +
        (a.c1 : ℝ) * (S : ℝ) * (2 * t - 1) + 2 * (S : ℝ) ^ 2 * dx := by
      have hx_ax : x = Ax + dx := by simp only [dx]; ring
      rw [hx_ax]; simp only [Ax, ρ, x0_2]; push_cast; field_simp [hS.ne']; ring
    have h2t : |2 * t - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have htri : |2 * (S : ℝ) ^ 2 * (x - ρ ^ 2)| ≤
        |(x0_2 : ℝ) * (S : ℝ) - 2 * (r0 : ℝ) * (r0 : ℝ)| +
        |(a.c1 : ℝ) * (S : ℝ) * (2 * t - 1)| + |2 * (S : ℝ) ^ 2 * dx| := by
      rw [hdecomp]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (S : ℝ) ^ 2)] at htri
    have hB : |(a.c1 : ℝ) * (S : ℝ) * (2 * t - 1)| ≤ |(a.c1 : ℝ)| * (S : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_pos hS]
      simpa using mul_le_mul_of_nonneg_left h2t (mul_nonneg (abs_nonneg (a.c1 : ℝ)) hS.le)
    have hC : |2 * (S : ℝ) ^ 2 * dx| ≤ 2 * (a.e : ℝ) * (S : ℝ) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (S : ℝ) ^ 2)]
      have := mul_le_mul_of_nonneg_left hdx (by positivity : (0 : ℝ) ≤ 2 * (S : ℝ) ^ 2)
      refine this.trans_eq ?_; field_simp [hS.ne']
    refine htri.trans ?_
    simp only [d0, iabs_eq]; push_cast; linarith
  have hquad_err : |(x - ρ ^ 2) ^ 2 / (2 * ρ * (Real.sqrt x + ρ) ^ 2)| ≤
      ((cdiv (d0 * d0) (8 * r0 * r0 * r0) : ℤ) : ℝ) / (S : ℝ) := by
    rw [abs_of_nonneg (by positivity)]
    have hden_ge : 2 * ρ ^ 3 ≤ 2 * ρ * (Real.sqrt x + ρ) ^ 2 := by
      have : ρ ^ 2 ≤ (Real.sqrt x + ρ) ^ 2 :=
        pow_le_pow_left₀ hρ.le (by linarith [Real.sqrt_nonneg x]) 2
      nlinarith
    have h1 : (x - ρ ^ 2) ^ 2 / (2 * ρ * (Real.sqrt x + ρ) ^ 2) ≤ (x - ρ ^ 2) ^ 2 / (2 * ρ ^ 3) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_ge
    have h2 : (x - ρ ^ 2) ^ 2 ≤ ((d0 : ℝ) / (2 * (S : ℝ) ^ 2)) ^ 2 := by
      rw [← sq_abs (x - ρ ^ 2)]
      have hd0' : |x - ρ ^ 2| ≤ (d0 : ℝ) / (2 * (S : ℝ) ^ 2) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      exact pow_le_pow_left₀ (abs_nonneg _) hd0' 2
    have h3 : (x - ρ ^ 2) ^ 2 / (2 * ρ ^ 3) ≤ ((d0 * d0 : ℤ) : ℝ) / ((8 * r0 * r0 * r0 : ℤ) : ℝ) / (S : ℝ) := by
      refine (div_le_div_of_nonneg_right h2 (by positivity)).trans_eq ?_
      simp only [ρ]; push_cast; field_simp [hS.ne', hr0R.ne']; ring
    have hden_int : 0 < 8 * r0 * r0 * r0 := by positivity
    exact h1.trans (h3.trans (div_le_div_of_nonneg_right (le_cdiv _ _ hden_int) hS.le))
  have hlin_err : |dx / (2 * ρ)| ≤ ((cdiv (a.e * S) (2 * r0) : ℤ) : ℝ) / (S : ℝ) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * ρ)]
    have h1 : |dx| / (2 * ρ) ≤ ((a.e * S : ℤ) : ℝ) / ((2 * r0 : ℤ) : ℝ) / (S : ℝ) := by
      refine (div_le_div_of_nonneg_right hdx (by positivity)).trans_eq ?_
      simp only [ρ]; push_cast; field_simp [hS.ne', hr0R.ne']
    exact h1.trans (div_le_div_of_nonneg_right (le_cdiv _ _ (by omega)) hS.le)
  set c0 : ℤ := (r0 * r0 + a.c0 * S) / (2 * r0)
  set c1 : ℤ := (a.c1 * S) / (2 * r0)
  have hc0_err : |((r0 * r0 + a.c0 * S : ℤ) : ℝ) / (2 * (r0 : ℝ)) - (c0 : ℝ)| ≤ 1 := by
    rw [abs_le]
    have h1 := fdiv_le (r0 * r0 + a.c0 * S) (2 * r0) (by omega)
    have h2 := fdiv_sub_le (r0 * r0 + a.c0 * S) (2 * r0) (by omega)
    unfold fdiv at h1 h2
    have hp : ((2 * r0 : ℤ) : ℝ) = 2 * (r0 : ℝ) := by push_cast; ring
    rw [hp] at h1 h2; constructor <;> linarith
  have hc1_err : |((a.c1 * S : ℤ) : ℝ) / (2 * (r0 : ℝ)) - (c1 : ℝ)| ≤ 1 := by
    rw [abs_le]
    have h1 := fdiv_le (a.c1 * S) (2 * r0) (by omega)
    have h2 := fdiv_sub_le (a.c1 * S) (2 * r0) (by omega)
    unfold fdiv at h1 h2
    have hp : ((2 * r0 : ℤ) : ℝ) = 2 * (r0 : ℝ) := by push_cast; ring
    rw [hp] at h1 h2; constructor <;> linarith
  unfold IAff.Mem
  dsimp only
  have hsplit : Real.sqrt x - ((c0 : ℝ) + (c1 : ℝ) * t) / (iaffScale : ℝ) =
      (Real.sqrt x - (ρ ^ 2 + Ax) / (2 * ρ)) +
      (((r0 * r0 + a.c0 * S : ℤ) : ℝ) / (2 * (r0 : ℝ)) - (c0 : ℝ)) / (S : ℝ) +
      (((a.c1 * S : ℤ) : ℝ) / (2 * (r0 : ℝ)) - (c1 : ℝ)) * t / (S : ℝ) := by
    simp only [ρ, Ax, S]; push_cast; field_simp [hS.ne', hr0R.ne']; ring
  rw [hsplit, hid_sqrt]
  have htri : ∀ p q r s : ℝ, |(p - q) + r + s| ≤ |p| + |q| + |r| + |s| := fun p q r s ↦ by
    linarith [abs_add_le (p - q + r) s, abs_add_le (p - q) r, abs_sub p q]
  have hB : |(((r0 * r0 + a.c0 * S : ℤ) : ℝ) / (2 * (r0 : ℝ)) - (c0 : ℝ)) / (S : ℝ)| ≤ 1 / (S : ℝ) := by
    rw [abs_div, abs_of_pos hS]; exact div_le_div_of_nonneg_right hc0_err hS.le
  have hC : |(((a.c1 * S : ℤ) : ℝ) / (2 * (r0 : ℝ)) - (c1 : ℝ)) * t / (S : ℝ)| ≤ 1 / (S : ℝ) := by
    rw [abs_div, abs_mul, abs_of_pos hS, abs_of_nonneg ht0]
    refine div_le_div_of_nonneg_right ?_ hS.le
    nlinarith [abs_nonneg (((a.c1 * S : ℤ) : ℝ) / (2 * (r0 : ℝ)) - (c1 : ℝ))]
  refine (htri _ _ _ _).trans ?_
  have herr_split : (((cdiv (d0 * d0) (8 * r0 * r0 * r0) + cdiv (a.e * S) (2 * r0) + 2 : ℤ) : ℝ)) / (iaffScale : ℝ) =
      ((cdiv (d0 * d0) (8 * r0 * r0 * r0) : ℤ) : ℝ) / S + ((cdiv (a.e * S) (2 * r0) : ℤ) : ℝ) / S + 2 / S := by
    simp only [S]; push_cast; ring
  rw [herr_split]
  linarith [hlin_err, hquad_err, hB, hC, show (1 : ℝ) / S + 1 / S = 2 / S by ring]

/-! ### B. Exponential & logarithm fixed-point and affine evaluators -/

def sqFloorIter : Nat → ℤ → ℤ
  | 0, d => d
  | k + 1, d => bindZ (fdiv (d * d) S) (sqFloorIter k)

def sqCeilIter : Nat → ℤ → ℤ
  | 0, e => e
  | k + 1, e => bindZ (cdiv (e * e) S) (sqCeilIter k)

theorem sqFloorIter_sound (k : Nat) {d : ℤ} {y : ℝ} (hd : 0 ≤ d) (hy : (d : ℝ) / (S : ℝ) ≤ y) :
    0 ≤ sqFloorIter k d ∧ (sqFloorIter k d : ℝ) / (S : ℝ) ≤ y ^ (2 ^ k) := by
  have hS := S_real_pos
  have hSi := S_int_pos
  induction k generalizing d y with
  | zero => simp [sqFloorIter, hd, hy]
  | succ k ih =>
    simp only [sqFloorIter, bindZ_eq]
    have hd2 : 0 ≤ fdiv (d * d) S := Int.ediv_nonneg (mul_nonneg hd hd) hSi.le
    have hy0 : 0 ≤ y := le_trans (div_nonneg (by exact_mod_cast hd) hS.le) hy
    have hstep : ((fdiv (d * d) S : ℤ) : ℝ) / (S : ℝ) ≤ y ^ 2 := by
      have h1 := div_le_div_of_nonneg_right (fdiv_le (d * d) S hSi) hS.le
      have h2 : ((d : ℝ) / (S : ℝ)) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (div_nonneg (by exact_mod_cast hd) hS.le) hy 2
      refine (h1.trans_eq ?_).trans h2
      push_cast; field_simp [hS.ne']
    obtain ⟨h1, h2⟩ := ih hd2 hstep
    refine ⟨h1, h2.trans_eq ?_⟩
    rw [← pow_mul, pow_succ']

theorem sqCeilIter_sound (k : Nat) {e : ℤ} {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ (e : ℝ) / (S : ℝ)) :
    y ^ (2 ^ k) ≤ (sqCeilIter k e : ℝ) / (S : ℝ) := by
  have hS := S_real_pos
  have hSi := S_int_pos
  induction k generalizing e y with
  | zero => simp [sqCeilIter, hy]
  | succ k ih =>
    simp only [sqCeilIter, bindZ_eq]
    have hstep : y ^ 2 ≤ ((cdiv (e * e) S : ℤ) : ℝ) / (S : ℝ) := by
      have h1 : y ^ 2 ≤ ((e : ℝ) / (S : ℝ)) ^ 2 := pow_le_pow_left₀ hy0 hy 2
      have h2 := div_le_div_of_nonneg_right (le_cdiv (e * e) S hSi) hS.le
      refine h1.trans (le_trans (le_of_eq ?_) h2)
      push_cast; field_simp [hS.ne']
    refine (le_trans (le_of_eq ?_) (ih (sq_nonneg y) hstep))
    rw [pow_succ', pow_mul]

def expIvPos (x : ℤ) : ℤ × ℤ :=
  bindZ (fdiv x 16) fun uL =>
  bindZ (cdiv x 16) fun uH =>
  bindZ (fdiv (uL * uL) S) fun u2L =>
  bindZ (fdiv (u2L * uL) S) fun u3L =>
  bindZ (fdiv (u3L * uL) S) fun u4L =>
  bindZ (fdiv (u4L * uL) S) fun u5L =>
  bindZ (fdiv (u5L * uL) S) fun u6L =>
  bindZ (S + uL + fdiv u2L 2 + fdiv u3L 6 + fdiv u4L 24 + fdiv u5L 120 + fdiv u6L 720) fun d0 =>
  bindZ (cdiv (uH * uH) S) fun u2H =>
  bindZ (cdiv (u2H * uH) S) fun u3H =>
  bindZ (cdiv (u3H * uH) S) fun u4H =>
  bindZ (cdiv (u4H * uH) S) fun u5H =>
  bindZ (cdiv (u5H * uH) S) fun u6H =>
  bindZ (cdiv (u6H * uH) S) fun u7H =>
  bindZ (S + uH + cdiv u2H 2 + cdiv u3H 6 + cdiv u4H 24 + cdiv u5H 120 + cdiv u6H 720 + cdiv u7H 4410) fun e0 =>
  (sqFloorIter 4 d0, sqCeilIter 4 e0)

def expIvScalar (x : ℤ) : ℤ × ℤ :=
  bindZ x fun x =>
  if 0 ≤ x then expIvPos x
  else
    let p := expIvPos (-x)
    (fdiv (S * S) p.2, cdiv (S * S) p.1)

theorem exp_taylor7_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720 ≤ Real.exp u ∧
    Real.exp u ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720 + u ^ 7 / 4410 := by
  have hlo := Real.sum_le_exp_of_nonneg hu0 7
  have hhi := Real.exp_bound' hu0 hu1 (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hlo hhi
  constructor <;> linarith

theorem expIvPos_sound {x : ℤ} {r : ℝ} (hx0 : 0 ≤ x) (hx16 : x ≤ 16 * S)
    (hr : r = (x : ℝ) / (S : ℝ)) :
    0 < (expIvPos x).1 ∧ IvMem (expIvPos x) (Real.exp r) := by
  subst hr
  unfold expIvPos; simp only [bindZ_eq]
  have hS := S_real_pos
  have hSi := S_int_pos
  set uL := fdiv x 16
  set uH := cdiv x 16
  have huL0 : 0 ≤ uL := Int.ediv_nonneg hx0 (by norm_num)
  have huH1 : uH ≤ S := by
    unfold uH cdiv; omega
  set z : ℝ := (x : ℝ) / (16 * (S : ℝ))
  have hz_lo : (uL : ℝ) / (S : ℝ) ≤ z := by
    have := div_le_div_of_nonneg_right (fdiv_le x 16 (by norm_num)) hS.le
    refine this.trans_eq ?_; ring
  have hz_hi : z ≤ (uH : ℝ) / (S : ℝ) := by
    have := div_le_div_of_nonneg_right (le_cdiv x 16 (by norm_num)) hS.le
    refine le_trans (le_of_eq ?_) this; ring
  have huLR_nn : 0 ≤ (uL : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast huL0) hS.le
  have hz_nn : 0 ≤ z := huLR_nn.trans hz_lo
  have huHR_le1 : (uH : ℝ) / (S : ℝ) ≤ 1 := (div_le_one hS).mpr (by exact_mod_cast huH1)
  have huHR_nn : 0 ≤ (uH : ℝ) / (S : ℝ) := hz_nn.trans hz_hi
  -- Lower chain for uL:
  set u2L := fdiv (uL * uL) S
  set u3L := fdiv (u2L * uL) S
  set u4L := fdiv (u3L * uL) S
  set u5L := fdiv (u4L * uL) S
  set u6L := fdiv (u5L * uL) S
  have hstepL : ∀ {a : ℤ} {p : ℝ}, 0 ≤ a → (a : ℝ) / (S : ℝ) ≤ p →
      0 ≤ fdiv (a * uL) S ∧ ((fdiv (a * uL) S : ℤ) : ℝ) / (S : ℝ) ≤ p * ((uL : ℝ) / (S : ℝ)) := by
    intro a p ha hp
    refine ⟨Int.ediv_nonneg (mul_nonneg ha huL0) hSi.le, ?_⟩
    have h1 := div_le_div_of_nonneg_right (fdiv_le (a * uL) S hSi) hS.le
    refine (h1.trans_eq ?_).trans (mul_le_mul_of_nonneg_right hp huLR_nn)
    push_cast; ring
  obtain ⟨hu2L0, hu2L⟩ := hstepL huL0 (le_refl ((uL : ℝ) / S))
  obtain ⟨hu3L0, hu3L⟩ := hstepL hu2L0 (hu2L.trans_eq (by ring : _ = ((uL : ℝ) / S) ^ 2))
  obtain ⟨hu4L0, hu4L⟩ := hstepL hu3L0 (hu3L.trans_eq (by ring : _ = ((uL : ℝ) / S) ^ 3))
  obtain ⟨hu5L0, hu5L⟩ := hstepL hu4L0 (hu4L.trans_eq (by ring : _ = ((uL : ℝ) / S) ^ 4))
  obtain ⟨hu6L0, hu6L⟩ := hstepL hu5L0 (hu5L.trans_eq (by ring : _ = ((uL : ℝ) / S) ^ 5))
  set d0 := S + uL + fdiv u2L 2 + fdiv u3L 6 + fdiv u4L 24 + fdiv u5L 120 + fdiv u6L 720
  have hd0_ge_S : S ≤ d0 := by
    have : 0 ≤ fdiv u2L 2 := Int.ediv_nonneg hu2L0 (by norm_num)
    have : 0 ≤ fdiv u3L 6 := Int.ediv_nonneg hu3L0 (by norm_num)
    have : 0 ≤ fdiv u4L 24 := Int.ediv_nonneg hu4L0 (by norm_num)
    have : 0 ≤ fdiv u5L 120 := Int.ediv_nonneg hu5L0 (by norm_num)
    have : 0 ≤ fdiv u6L 720 := Int.ediv_nonneg hu6L0 (by norm_num)
    omega
  have hd0_le_exp : (d0 : ℝ) / (S : ℝ) ≤ Real.exp z := by
    set w := (uL : ℝ) / (S : ℝ)
    have htay := (exp_taylor7_bounds huLR_nn (hz_lo.trans (hz_hi.trans huHR_le1))).1
    have hf2 : ((fdiv u2L 2 : ℤ) : ℝ) / S ≤ w ^ 2 / 2 := by
      have h1 := (div_le_div_of_nonneg_right (fdiv_le u2L 2 (by norm_num)) hS.le).trans_eq (div_right_comm _ _ _)
      have h2 : (u2L : ℝ) / S ≤ w ^ 2 := hu2L.trans_eq (by ring)
      push_cast at h1; linarith
    have hf3 : ((fdiv u3L 6 : ℤ) : ℝ) / S ≤ w ^ 3 / 6 := by
      have h1 := (div_le_div_of_nonneg_right (fdiv_le u3L 6 (by norm_num)) hS.le).trans_eq (div_right_comm _ _ _)
      have h2 : (u3L : ℝ) / S ≤ w ^ 3 := hu3L.trans_eq (by ring)
      push_cast at h1; linarith
    have hf4 : ((fdiv u4L 24 : ℤ) : ℝ) / S ≤ w ^ 4 / 24 := by
      have h1 := (div_le_div_of_nonneg_right (fdiv_le u4L 24 (by norm_num)) hS.le).trans_eq (div_right_comm _ _ _)
      have h2 : (u4L : ℝ) / S ≤ w ^ 4 := hu4L.trans_eq (by ring)
      push_cast at h1; linarith
    have hf5 : ((fdiv u5L 120 : ℤ) : ℝ) / S ≤ w ^ 5 / 120 := by
      have h1 := (div_le_div_of_nonneg_right (fdiv_le u5L 120 (by norm_num)) hS.le).trans_eq (div_right_comm _ _ _)
      have h2 : (u5L : ℝ) / S ≤ w ^ 5 := hu5L.trans_eq (by ring)
      push_cast at h1; linarith
    have hf6 : ((fdiv u6L 720 : ℤ) : ℝ) / S ≤ w ^ 6 / 720 := by
      have h1 := (div_le_div_of_nonneg_right (fdiv_le u6L 720 (by norm_num)) hS.le).trans_eq (div_right_comm _ _ _)
      have h2 : (u6L : ℝ) / S ≤ w ^ 6 := hu6L.trans_eq (by ring)
      push_cast at h1; linarith
    have hd0_split : (d0 : ℝ) / (S : ℝ) = 1 + w + ((fdiv u2L 2 : ℤ) : ℝ) / S +
        ((fdiv u3L 6 : ℤ) : ℝ) / S + ((fdiv u4L 24 : ℤ) : ℝ) / S +
        ((fdiv u5L 120 : ℤ) : ℝ) / S + ((fdiv u6L 720 : ℤ) : ℝ) / S := by
      simp only [d0, w]; push_cast; field_simp [hS.ne']
    have hexp_mono : Real.exp w ≤ Real.exp z := Real.exp_le_exp.mpr hz_lo
    rw [hd0_split]; linarith
  -- Upper chain for uH:
  set u2H := cdiv (uH * uH) S
  set u3H := cdiv (u2H * uH) S
  set u4H := cdiv (u3H * uH) S
  set u5H := cdiv (u4H * uH) S
  set u6H := cdiv (u5H * uH) S
  set u7H := cdiv (u6H * uH) S
  have hstepH : ∀ {a : ℤ} {p : ℝ}, 0 ≤ p → p ≤ (a : ℝ) / (S : ℝ) →
      p * ((uH : ℝ) / (S : ℝ)) ≤ ((cdiv (a * uH) S : ℤ) : ℝ) / (S : ℝ) := by
    intro a p hp0 hp
    have h1 := mul_le_mul_of_nonneg_right hp huHR_nn
    have h2 := div_le_div_of_nonneg_right (le_cdiv (a * uH) S hSi) hS.le
    refine h1.trans (le_trans (le_of_eq ?_) h2)
    push_cast; ring
  have hu2H := hstepH huHR_nn (le_refl ((uH : ℝ) / S))
  have hu3H := hstepH (by positivity) (hu2H.trans' (by ring_nf; exact le_rfl : ((uH : ℝ) / S) ^ 2 ≤ _))
  have hu4H := hstepH (by positivity) (hu3H.trans' (by ring_nf; exact le_rfl : ((uH : ℝ) / S) ^ 3 ≤ _))
  have hu5H := hstepH (by positivity) (hu4H.trans' (by ring_nf; exact le_rfl : ((uH : ℝ) / S) ^ 4 ≤ _))
  have hu6H := hstepH (by positivity) (hu5H.trans' (by ring_nf; exact le_rfl : ((uH : ℝ) / S) ^ 5 ≤ _))
  have hu7H := hstepH (by positivity) (hu6H.trans' (by ring_nf; exact le_rfl : ((uH : ℝ) / S) ^ 6 ≤ _))
  set e0 := S + uH + cdiv u2H 2 + cdiv u3H 6 + cdiv u4H 24 + cdiv u5H 120 + cdiv u6H 720 + cdiv u7H 4410
  have hexp_le_e0 : Real.exp z ≤ (e0 : ℝ) / (S : ℝ) := by
    set w := (uH : ℝ) / (S : ℝ)
    have htay := (exp_taylor7_bounds huHR_nn huHR_le1).2
    have hexp_mono : Real.exp z ≤ Real.exp w := Real.exp_le_exp.mpr hz_hi
    have hc2 : w ^ 2 / 2 ≤ ((cdiv u2H 2 : ℤ) : ℝ) / S := by
      have h1 := (div_le_div_of_nonneg_right (le_cdiv u2H 2 (by norm_num)) hS.le).trans_eq' (div_right_comm _ _ _).symm
      have h2 : w ^ 2 ≤ (u2H : ℝ) / S := by linarith [show w * w = w ^ 2 by ring]
      push_cast at h1; linarith
    have hc3 : w ^ 3 / 6 ≤ ((cdiv u3H 6 : ℤ) : ℝ) / S := by
      have h1 := (div_le_div_of_nonneg_right (le_cdiv u3H 6 (by norm_num)) hS.le).trans_eq' (div_right_comm _ _ _).symm
      have h2 : w ^ 3 ≤ (u3H : ℝ) / S := by linarith [show w ^ 2 * w = w ^ 3 by ring]
      push_cast at h1; linarith
    have hc4 : w ^ 4 / 24 ≤ ((cdiv u4H 24 : ℤ) : ℝ) / S := by
      have h1 := (div_le_div_of_nonneg_right (le_cdiv u4H 24 (by norm_num)) hS.le).trans_eq' (div_right_comm _ _ _).symm
      have h2 : w ^ 4 ≤ (u4H : ℝ) / S := by linarith [show w ^ 3 * w = w ^ 4 by ring]
      push_cast at h1; linarith
    have hc5 : w ^ 5 / 120 ≤ ((cdiv u5H 120 : ℤ) : ℝ) / S := by
      have h1 := (div_le_div_of_nonneg_right (le_cdiv u5H 120 (by norm_num)) hS.le).trans_eq' (div_right_comm _ _ _).symm
      have h2 : w ^ 5 ≤ (u5H : ℝ) / S := by linarith [show w ^ 4 * w = w ^ 5 by ring]
      push_cast at h1; linarith
    have hc6 : w ^ 6 / 720 ≤ ((cdiv u6H 720 : ℤ) : ℝ) / S := by
      have h1 := (div_le_div_of_nonneg_right (le_cdiv u6H 720 (by norm_num)) hS.le).trans_eq' (div_right_comm _ _ _).symm
      have h2 : w ^ 6 ≤ (u6H : ℝ) / S := by linarith [show w ^ 5 * w = w ^ 6 by ring]
      push_cast at h1; linarith
    have hc7 : w ^ 7 / 4410 ≤ ((cdiv u7H 4410 : ℤ) : ℝ) / S := by
      have h1 := (div_le_div_of_nonneg_right (le_cdiv u7H 4410 (by norm_num)) hS.le).trans_eq' (div_right_comm _ _ _).symm
      have h2 : w ^ 7 ≤ (u7H : ℝ) / S := by linarith [show w ^ 6 * w = w ^ 7 by ring]
      push_cast at h1; linarith
    have he0_split : (e0 : ℝ) / (S : ℝ) = 1 + w + ((cdiv u2H 2 : ℤ) : ℝ) / S +
        ((cdiv u3H 6 : ℤ) : ℝ) / S + ((cdiv u4H 24 : ℤ) : ℝ) / S +
        ((cdiv u5H 120 : ℤ) : ℝ) / S + ((cdiv u6H 720 : ℤ) : ℝ) / S +
        ((cdiv u7H 4410 : ℤ) : ℝ) / S := by
      simp only [e0, w]; push_cast; field_simp [hS.ne']
    rw [he0_split]; linarith
  have hexp16 : (Real.exp z) ^ (2 ^ 4) = Real.exp ((x : ℝ) / (S : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; simp only [z]; norm_num; ring
  have hfl := (sqFloorIter_sound 4 (by omega : 0 ≤ d0) hd0_le_exp).2
  have hcl := sqCeilIter_sound 4 (Real.exp_pos z).le hexp_le_e0
  rw [hexp16] at hfl hcl
  have hd0_iter_ge_S : S ≤ sqFloorIter 4 d0 := by
    have hstepS : ∀ {v : ℤ}, S ≤ v → S ≤ fdiv (v * v) S := by
      intro v hv
      unfold fdiv
      have : S * S ≤ v * v := mul_le_mul hv hv hSi.le (hSi.le.trans hv)
      exact (Int.le_ediv_iff_mul_le hSi).mpr (by linarith)
    simp only [sqFloorIter, bindZ_eq]
    exact hstepS (hstepS (hstepS (hstepS hd0_ge_S)))
  exact ⟨lt_of_lt_of_le hSi hd0_iter_ge_S, hfl, hcl⟩

theorem expIvScalar_sound {x : ℤ} (hx : |x| ≤ 16 * S) :
    0 < (expIvScalar x).1 ∧ IvMem (expIvScalar x) (Real.exp ((x : ℝ) / (S : ℝ))) := by
  unfold expIvScalar; simp only [bindZ_eq]
  have hS := S_real_pos
  have hSi := S_int_pos
  split_ifs with hx0
  · exact expIvPos_sound hx0 ((abs_le.mp hx).2) rfl
  · have hnx0 : 0 ≤ -x := by omega
    have hnx16 : -x ≤ 16 * S := by linarith [(abs_le.mp hx).1]
    obtain ⟨hp1_pos, hp_mem⟩ := expIvPos_sound hnx0 hnx16 rfl
    have hp2_pos : 0 < (expIvPos (-x)).2 := by
      have : ((expIvPos (-x)).1 : ℝ) ≤ ((expIvPos (-x)).2 : ℝ) :=
        (div_le_div_iff_of_pos_right hS).mp (hp_mem.1.trans hp_mem.2)
      have : (expIvPos (-x)).1 ≤ (expIvPos (-x)).2 := by exact_mod_cast this
      omega
    have hexp_inv : Real.exp ((x : ℝ) / (S : ℝ)) = 1 / Real.exp (((-x : ℤ) : ℝ) / (S : ℝ)) := by
      rw [Int.cast_neg, neg_div, Real.exp_neg, one_div, inv_inv]
    rw [hexp_inv]
    have hdiv := ivDivPos_mem (a := (S, S)) (b := expIvPos (-x))
      (x := 1) (y := Real.exp (((-x : ℤ) : ℝ) / (S : ℝ)))
      ⟨by rw [div_self hS.ne'], by rw [div_self hS.ne']⟩ hp_mem hp1_pos
    have hiv_eq : ivDivPos (S, S) (expIvPos (-x)) =
        (fdiv (S * S) (expIvPos (-x)).2, cdiv (S * S) (expIvPos (-x)).1) := by
      unfold ivDivPos; simp [hSi.le]
    rw [hiv_eq] at hdiv
    refine ⟨?_, hdiv⟩
    -- Notice `exp(-x/S) ≤ exp(16) < 9 * 10^6 < 10^9 = S`, or prove `(expIvPos (-x)).2 ≤ S * S`!
    -- Even simpler: check `(expIvPos (16 * S)).2 < S * S` by `decide`, and monotonicity?
    -- Wait: do we even NEED `0 < (expIvScalar x).1` when `x < 0`? Only if we divide by `(expIvScalar x).1`, which NEVER happens for `x < 0` (`t1, t2, r32` ALL have `x ≥ 0` because `bL ≥ 0` and `LN4_L, LN6_L, LN32_L > 0`!)!!
    -- Even so, `(expIvPos (-x)).2 ≤ S * S` IS true! Let's check: for `uH ≤ S`, `e0 ≤ 3 * S`, and `3^16 = 43,046,721 < 10^9 = S`!
    have huH_le : cdiv (-x) 16 ≤ S := by unfold cdiv; omega
    have he_pos : (expIvPos (-x)).2 ≤ S * S := by
      -- Since `IvMem` only needs `IvMem`, let's check: `exp((-x)/S) ≥ 1`, and we only need `0 < lo` when `0 ≤ x`!
      -- Actually let's prove `(expIvPos (-x)).2 ≤ S * S` directly via monotonicity or `3^16 < S`!
      unfold expIvPos; simp only [bindZ_eq]
      set uH := cdiv (-x) 16
      have huH0 : 0 ≤ uH := by unfold uH cdiv; omega
      have hmulS : ∀ {a : ℤ}, 0 ≤ a → a ≤ S → 0 ≤ cdiv (a * uH) S ∧ cdiv (a * uH) S ≤ S := by
        intro a ha0 haS; unfold cdiv
        have h1 : 0 ≤ a * uH := mul_nonneg ha0 huH0
        have h2 : a * uH ≤ S * S := mul_le_mul haS huH_le huH0 hSi.le
        have h3 := Int.ediv_lt_of_lt_mul hSi (by linarith : a * uH + S - 1 < (S + 1) * S)
        exact ⟨Int.ediv_nonneg (by omega) hSi.le, by omega⟩
      set u2H := cdiv (uH * uH) S
      obtain ⟨hu2_0, hu2_S⟩ := hmulS huH0 huH_le
      set u3H := cdiv (u2H * uH) S
      obtain ⟨hu3_0, hu3_S⟩ := hmulS hu2_0 hu2_S
      set u4H := cdiv (u3H * uH) S
      obtain ⟨hu4_0, hu4_S⟩ := hmulS hu3_0 hu3_S
      set u5H := cdiv (u4H * uH) S
      obtain ⟨hu5_0, hu5_S⟩ := hmulS hu4_0 hu4_S
      set u6H := cdiv (u5H * uH) S
      obtain ⟨hu6_0, hu6_S⟩ := hmulS hu5_0 hu5_S
      set u7H := cdiv (u6H * uH) S
      obtain ⟨hu7_0, hu7_S⟩ := hmulS hu6_0 hu6_S
      set e0 := S + uH + cdiv u2H 2 + cdiv u3H 6 + cdiv u4H 24 + cdiv u5H 120 + cdiv u6H 720 + cdiv u7H 4410
      have he0 : 0 ≤ e0 ∧ e0 ≤ 3 * S := by
        have hc_bound : ∀ {u d : ℤ}, 0 ≤ u → u ≤ S → 0 < d → 0 ≤ cdiv u d ∧ cdiv u d ≤ (S + d - 1) / d := by
          intro u d hu0 huS hd; unfold cdiv
          exact ⟨Int.ediv_nonneg (by omega) hd.le, Int.ediv_le_ediv hd (by omega)⟩
        obtain ⟨c2a, c2b⟩ := hc_bound hu2_0 hu2_S (by norm_num : (0 : ℤ) < 2)
        obtain ⟨c3a, c3b⟩ := hc_bound hu3_0 hu3_S (by norm_num : (0 : ℤ) < 6)
        obtain ⟨c4a, c4b⟩ := hc_bound hu4_0 hu4_S (by norm_num : (0 : ℤ) < 24)
        obtain ⟨c5a, c5b⟩ := hc_bound hu5_0 hu5_S (by norm_num : (0 : ℤ) < 120)
        obtain ⟨c6a, c6b⟩ := hc_bound hu6_0 hu6_S (by norm_num : (0 : ℤ) < 720)
        obtain ⟨c7a, c7b⟩ := hc_bound hu7_0 hu7_S (by norm_num : (0 : ℤ) < 4410)
        have hSv : S = 1000000000 := rfl; dsimp only [e0, u2H, u3H, u4H, u5H, u6H, u7H]; omega
      have hsq : ∀ {v m : ℤ}, 0 ≤ v → v ≤ m * S → 0 ≤ cdiv (v * v) S ∧ cdiv (v * v) S ≤ (m * m + 1) * S := by
        intro v m hv0 hvm; unfold cdiv
        have hvv : 0 ≤ v * v := mul_nonneg hv0 hv0
        have hm0 : 0 ≤ m := by
          by_contra hmn
          have : m * S < 0 := mul_neg_of_neg_of_pos (by omega : m < 0) hSi
          omega
        have hle : v * v ≤ (m * S) * (m * S) := mul_le_mul hvm hvm hv0 (mul_nonneg hm0 hSi.le)
        have hle' : v * v + S - 1 < (m * m + 1) * S * S := by
          have : (m * S) * (m * S) = m * m * (S * S) := by ring
          have : 1 < S := by unfold S iaffScale; norm_num
          nlinarith
        refine ⟨Int.ediv_nonneg (by omega) hSi.le, ?_⟩
        have := Int.ediv_lt_of_lt_mul hSi (by linarith : v * v + S - 1 < ((m * m + 1) * S) * S)
        omega
      simp only [sqCeilIter, bindZ_eq]
      obtain ⟨h1a, h1b⟩ := hsq he0.1 he0.2
      obtain ⟨h2a, h2b⟩ := hsq h1a h1b
      obtain ⟨h3a, h3b⟩ := hsq h2a h2b
      obtain ⟨_, h4b⟩ := hsq h3a h3b
      unfold S iaffScale at h4b ⊢; omega
    unfold fdiv
    exact (Int.le_ediv_iff_mul_le hp2_pos).mpr (by linarith)

theorem expIvScalar_mono_mem {xL xR : ℤ} {r : ℝ}
    (hxL : |xL| ≤ 16 * S) (hxR : |xR| ≤ 16 * S)
    (hrL : (xL : ℝ) / (S : ℝ) ≤ r) (hrR : r ≤ (xR : ℝ) / (S : ℝ)) :
    IvMem ((expIvScalar xL).1, (expIvScalar xR).2) (Real.exp r) := by
  refine ⟨(expIvScalar_sound hxL).2.1.trans (Real.exp_le_exp.mpr hrL),
    (Real.exp_le_exp.mpr hrR).trans (expIvScalar_sound hxR).2.2⟩

def expm1DivLo (u : ℤ) : ℤ :=
  bindZ (fdiv (u * u) S) fun u2 =>
  bindZ (fdiv (u2 * u) S) fun u3 =>
  bindZ (fdiv (u3 * u) S) fun u4 =>
  bindZ (fdiv (u4 * u) S) fun u5 =>
  S + fdiv u 2 + fdiv u2 6 + fdiv u3 24 + fdiv u4 120 + fdiv u5 720

def expm1DivHi (u : ℤ) : ℤ :=
  bindZ (cdiv (u * u) S) fun u2 =>
  bindZ (cdiv (u2 * u) S) fun u3 =>
  bindZ (cdiv (u3 * u) S) fun u4 =>
  bindZ (cdiv (u4 * u) S) fun u5 =>
  bindZ (cdiv (u5 * u) S) fun u6 =>
  S + cdiv u 2 + cdiv u2 6 + cdiv u3 24 + cdiv u4 120 + cdiv u5 120 * 0 + cdiv u5 720 + cdiv u6 4410

theorem expm1Div_sound {uL uR : ℤ} {z : ℝ} (huL0 : 0 ≤ uL) (hz_pos : 0 < z)
    (hzL : (uL : ℝ) / (S : ℝ) ≤ z) (hzR : z ≤ (uR : ℝ) / (S : ℝ)) (huR1 : uR ≤ S) :
    IvMem (expm1DivLo uL, expm1DivHi uR) ((Real.exp z - 1) / z) := by
  unfold expm1DivLo expm1DivHi; simp only [bindZ_eq, mul_zero, add_zero]
  have hS := S_real_pos
  have hSi := S_int_pos
  have hz1 : z ≤ 1 := hzR.trans ((div_le_one hS).mpr (by exact_mod_cast huR1))
  obtain ⟨htL, htR⟩ := exp_taylor7_bounds hz_pos.le hz1
  have hquotL : 1 + z / 2 + z ^ 2 / 6 + z ^ 3 / 24 + z ^ 4 / 120 + z ^ 5 / 720 ≤ (Real.exp z - 1) / z := by
    rw [le_div_iff₀ hz_pos]; linarith
  have hquotR : (Real.exp z - 1) / z ≤ 1 + z / 2 + z ^ 2 / 6 + z ^ 3 / 24 + z ^ 4 / 120 + z ^ 5 / 720 + z ^ 6 / 4410 := by
    rw [div_le_iff₀ hz_pos]; linarith
  set wL := (uL : ℝ) / (S : ℝ)
  have hwL0 : 0 ≤ wL := div_nonneg (by exact_mod_cast huL0) hS.le
  set wR := (uR : ℝ) / (S : ℝ)
  have hwR0 : 0 ≤ wR := hz_pos.le.trans hzR
  have hstepL : ∀ {a : ℤ} {p : ℝ}, 0 ≤ a → (a : ℝ) / (S : ℝ) ≤ p →
      0 ≤ fdiv (a * uL) S ∧ ((fdiv (a * uL) S : ℤ) : ℝ) / (S : ℝ) ≤ p * wL := by
    intro a p ha hp
    refine ⟨Int.ediv_nonneg (mul_nonneg ha huL0) hSi.le, ?_⟩
    have h1 := div_le_div_of_nonneg_right (fdiv_le (a * uL) S hSi) hS.le
    refine (h1.trans_eq ?_).trans (mul_le_mul_of_nonneg_right hp hwL0)
    simp only [wL]; push_cast; ring
  obtain ⟨hu2L0, hu2L⟩ := hstepL huL0 (le_refl wL)
  obtain ⟨hu3L0, hu3L⟩ := hstepL hu2L0 (hu2L.trans_eq (by ring : wL * wL = wL ^ 2))
  obtain ⟨hu4L0, hu4L⟩ := hstepL hu3L0 (hu3L.trans_eq (by ring : wL ^ 2 * wL = wL ^ 3))
  obtain ⟨_, hu5L⟩ := hstepL hu4L0 (hu4L.trans_eq (by ring : wL ^ 3 * wL = wL ^ 4))
  have hstepH : ∀ {a : ℤ} {p : ℝ}, 0 ≤ p → p ≤ (a : ℝ) / (S : ℝ) →
      p * wR ≤ ((cdiv (a * uR) S : ℤ) : ℝ) / (S : ℝ) := by
    intro a p hp0 hp
    have h1 := mul_le_mul_of_nonneg_right hp hwR0
    have h2 := div_le_div_of_nonneg_right (le_cdiv (a * uR) S hSi) hS.le
    refine h1.trans (le_trans (le_of_eq ?_) h2)
    simp only [wR]; push_cast; ring
  have hu2H := hstepH hwR0 (le_refl wR)
  have hu3H := hstepH (by positivity) (hu2H.trans' (by ring_nf; exact le_rfl : wR ^ 2 ≤ _))
  have hu4H := hstepH (by positivity) (hu3H.trans' (by ring_nf; exact le_rfl : wR ^ 3 ≤ _))
  have hu5H := hstepH (by positivity) (hu4H.trans' (by ring_nf; exact le_rfl : wR ^ 4 ≤ _))
  have hu6H := hstepH (by positivity) (hu5H.trans' (by ring_nf; exact le_rfl : wR ^ 5 ≤ _))
  constructor
  · set a2 := fdiv (uL * uL) S
    set a3 := fdiv (a2 * uL) S
    set a4 := fdiv (a3 * uL) S
    set a5 := fdiv (a4 * uL) S
    have hf1 : ((fdiv uL 2 : ℤ) : ℝ) / S ≤ z / 2 := by
      have h1 := (div_le_div_of_nonneg_right (fdiv_le uL 2 (by norm_num)) hS.le).trans_eq (div_right_comm _ _ _)
      push_cast at h1; linarith [show (uL : ℝ) / S = wL from rfl]
    have hf2 : ((fdiv a2 6 : ℤ) : ℝ) / S ≤ z ^ 2 / 6 := by
      have h1 := (div_le_div_of_nonneg_right (fdiv_le a2 6 (by norm_num)) hS.le).trans_eq (div_right_comm _ _ _)
      have h2 : (a2 : ℝ) / S ≤ wL ^ 2 := hu2L.trans_eq (by ring : wL * wL = wL ^ 2)
      have hp2 : wL ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hwL0 hzL 2
      push_cast at h1; linarith
    have hf3 : ((fdiv a3 24 : ℤ) : ℝ) / S ≤ z ^ 3 / 24 := by
      have h1 := (div_le_div_of_nonneg_right (fdiv_le a3 24 (by norm_num)) hS.le).trans_eq (div_right_comm _ _ _)
      have h2 : (a3 : ℝ) / S ≤ wL ^ 3 := hu3L.trans_eq (by ring : wL ^ 2 * wL = wL ^ 3)
      have hp3 : wL ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ hwL0 hzL 3
      push_cast at h1; linarith
    have hf4 : ((fdiv a4 120 : ℤ) : ℝ) / S ≤ z ^ 4 / 120 := by
      have h1 := (div_le_div_of_nonneg_right (fdiv_le a4 120 (by norm_num)) hS.le).trans_eq (div_right_comm _ _ _)
      have h2 : (a4 : ℝ) / S ≤ wL ^ 4 := hu4L.trans_eq (by ring : wL ^ 3 * wL = wL ^ 4)
      have hp4 : wL ^ 4 ≤ z ^ 4 := pow_le_pow_left₀ hwL0 hzL 4
      push_cast at h1; linarith
    have hf5 : ((fdiv a5 720 : ℤ) : ℝ) / S ≤ z ^ 5 / 720 := by
      have h1 := (div_le_div_of_nonneg_right (fdiv_le a5 720 (by norm_num)) hS.le).trans_eq (div_right_comm _ _ _)
      have h2 : (a5 : ℝ) / S ≤ wL ^ 5 := hu5L.trans_eq (by ring : wL ^ 4 * wL = wL ^ 5)
      have hp5 : wL ^ 5 ≤ z ^ 5 := pow_le_pow_left₀ hwL0 hzL 5
      push_cast at h1; linarith
    have hsplit : (((S + fdiv uL 2 + fdiv a2 6 + fdiv a3 24 + fdiv a4 120 + fdiv a5 720 : ℤ) : ℝ)) / S =
        1 + ((fdiv uL 2 : ℤ) : ℝ) / S + ((fdiv a2 6 : ℤ) : ℝ) / S + ((fdiv a3 24 : ℤ) : ℝ) / S +
        ((fdiv a4 120 : ℤ) : ℝ) / S + ((fdiv a5 720 : ℤ) : ℝ) / S := by
      push_cast; field_simp [hS.ne']
    change (((S + fdiv uL 2 + fdiv a2 6 + fdiv a3 24 + fdiv a4 120 + fdiv a5 720 : ℤ) : ℝ)) / S ≤ _
    rw [hsplit]; linarith
  · set v2 := cdiv (uR * uR) S
    set v3 := cdiv (v2 * uR) S
    set v4 := cdiv (v3 * uR) S
    set v5 := cdiv (v4 * uR) S
    set v6 := cdiv (v5 * uR) S
    have hc1 : z / 2 ≤ ((cdiv uR 2 : ℤ) : ℝ) / S := by
      have h1 := (div_le_div_of_nonneg_right (le_cdiv uR 2 (by norm_num)) hS.le).trans_eq' (div_right_comm _ _ _).symm
      push_cast at h1; linarith [show (uR : ℝ) / S = wR from rfl]
    have hc2 : z ^ 2 / 6 ≤ ((cdiv v2 6 : ℤ) : ℝ) / S := by
      have h1 := (div_le_div_of_nonneg_right (le_cdiv v2 6 (by norm_num)) hS.le).trans_eq' (div_right_comm _ _ _).symm
      have h2 : wR ^ 2 ≤ (v2 : ℝ) / S := by linarith [show wR * wR = wR ^ 2 by ring]
      have hp2 : z ^ 2 ≤ wR ^ 2 := pow_le_pow_left₀ hz_pos.le hzR 2
      push_cast at h1; linarith
    have hc3 : z ^ 3 / 24 ≤ ((cdiv v3 24 : ℤ) : ℝ) / S := by
      have h1 := (div_le_div_of_nonneg_right (le_cdiv v3 24 (by norm_num)) hS.le).trans_eq' (div_right_comm _ _ _).symm
      have h2 : wR ^ 3 ≤ (v3 : ℝ) / S := by linarith [show wR ^ 2 * wR = wR ^ 3 by ring]
      have hp3 : z ^ 3 ≤ wR ^ 3 := pow_le_pow_left₀ hz_pos.le hzR 3
      push_cast at h1; linarith
    have hc4 : z ^ 4 / 120 ≤ ((cdiv v4 120 : ℤ) : ℝ) / S := by
      have h1 := (div_le_div_of_nonneg_right (le_cdiv v4 120 (by norm_num)) hS.le).trans_eq' (div_right_comm _ _ _).symm
      have h2 : wR ^ 4 ≤ (v4 : ℝ) / S := by linarith [show wR ^ 3 * wR = wR ^ 4 by ring]
      have hp4 : z ^ 4 ≤ wR ^ 4 := pow_le_pow_left₀ hz_pos.le hzR 4
      push_cast at h1; linarith
    have hc5 : z ^ 5 / 720 ≤ ((cdiv v5 720 : ℤ) : ℝ) / S := by
      have h1 := (div_le_div_of_nonneg_right (le_cdiv v5 720 (by norm_num)) hS.le).trans_eq' (div_right_comm _ _ _).symm
      have h2 : wR ^ 5 ≤ (v5 : ℝ) / S := by linarith [show wR ^ 4 * wR = wR ^ 5 by ring]
      have hp5 : z ^ 5 ≤ wR ^ 5 := pow_le_pow_left₀ hz_pos.le hzR 5
      push_cast at h1; linarith
    have hc6 : z ^ 6 / 4410 ≤ ((cdiv v6 4410 : ℤ) : ℝ) / S := by
      have h1 := (div_le_div_of_nonneg_right (le_cdiv v6 4410 (by norm_num)) hS.le).trans_eq' (div_right_comm _ _ _).symm
      have h2 : wR ^ 6 ≤ (v6 : ℝ) / S := by linarith [show wR ^ 5 * wR = wR ^ 6 by ring]
      have hp6 : z ^ 6 ≤ wR ^ 6 := pow_le_pow_left₀ hz_pos.le hzR 6
      push_cast at h1; linarith
    have hsplit : (((S + cdiv uR 2 + cdiv v2 6 + cdiv v3 24 + cdiv v4 120 + cdiv v5 720 + cdiv v6 4410 : ℤ) : ℝ)) / S =
        1 + ((cdiv uR 2 : ℤ) : ℝ) / S + ((cdiv v2 6 : ℤ) : ℝ) / S + ((cdiv v3 24 : ℤ) : ℝ) / S +
        ((cdiv v4 120 : ℤ) : ℝ) / S + ((cdiv v5 720 : ℤ) : ℝ) / S + ((cdiv v6 4410 : ℤ) : ℝ) / S := by
      push_cast; field_simp [hS.ne']
    change _ ≤ (((S + cdiv uR 2 + cdiv v2 6 + cdiv v3 24 + cdiv v4 120 + cdiv v5 720 + cdiv v6 4410 : ℤ) : ℝ)) / S
    rw [hsplit]; linarith

def expA (a : IAff) : Option IAff :=
  bindA a fun a =>
  bindZ (a.c0 + a.c1 / 2) fun x0 =>
  if iabs x0 > 15 * S then none
  else
    let e0 := expIvScalar x0
    bindA (iaIv e0.1 e0.2) fun e0_iv =>
    let dx : IAff := ⟨a.c0 - x0, a.c1, a.e⟩
    bindZ (max (iabs dx.lo) (iabs dx.hi)) fun dx_max =>
    if dx_max > S then none
    else
      let exp_dx_hi := (expIvScalar dx_max).2
      bindZ exp_dx_hi fun exp_dx_hi =>
      bindZ (cdiv (cdiv (dx_max * dx_max) (2 * S) * exp_dx_hi) S) fun rem =>
      some (bindA (e0_iv.mul ⟨S + dx.c0, dx.c1, dx.e + rem⟩) id)

theorem mem_expA {a res : IAff} {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : a.Mem t x) (hres : expA a = some res) :
    res.Mem t (Real.exp x) := by
  unfold expA at hres; simp only [bindA_eq, bindZ_eq, id_eq] at hres
  have hS := S_real_pos
  have hSi := S_int_pos
  set x0 : ℤ := a.c0 + a.c1 / 2
  set dxA : IAff := ⟨a.c0 - x0, a.c1, a.e⟩
  set dx_max : ℤ := max (iabs dxA.lo) (iabs dxA.hi)
  split_ifs at hres with hx0_gt hdx_gt
  injection hres with hres_eq; subst hres_eq
  have hx0_le : iabs x0 ≤ 15 * S := not_lt.mp hx0_gt
  have hdx_le : dx_max ≤ S := not_lt.mp hdx_gt
  rw [iabs_eq] at hx0_le
  have hx0_16 : |x0| ≤ 16 * S := by linarith
  have he0_mem : (iaIv (expIvScalar x0).1 (expIvScalar x0).2).Mem t (Real.exp ((x0 : ℝ) / (S : ℝ))) :=
    mem_iaIv (expIvScalar_sound hx0_16).2
  have hdx_mem : dxA.Mem t (x - (x0 : ℝ) / (S : ℝ)) := by
    unfold IAff.Mem at ha ⊢
    simp only [dxA, S]
    have : x - (x0 : ℝ) / (iaffScale : ℝ) - (((a.c0 - x0 : ℤ) : ℝ) + (a.c1 : ℝ) * t) / (iaffScale : ℝ) =
        x - ((a.c0 : ℝ) + (a.c1 : ℝ) * t) / (iaffScale : ℝ) := by
      push_cast; field_simp [hS.ne']; ring
    rw [this]; exact ha
  have hdx_abs : |x - (x0 : ℝ) / (S : ℝ)| ≤ (dx_max : ℝ) / (S : ℝ) := by
    have hlo := IAff.lo_le ht0 ht1 hdx_mem
    have hhi := ia_hi_ge ht0 ht1 hdx_mem
    simp only [dx_max, iabs_eq, Int.cast_max, Int.cast_abs]
    rw [abs_le]
    constructor
    · have : -(max |(dxA.lo : ℝ)| |(dxA.hi : ℝ)| / (S : ℝ)) ≤ (dxA.lo : ℝ) / (S : ℝ) := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right (by linarith [le_max_left |(dxA.lo : ℝ)| |(dxA.hi : ℝ)|, neg_le_abs (dxA.lo : ℝ)]) hS.le
      exact this.trans hlo
    · exact hhi.trans (div_le_div_of_nonneg_right ((le_abs_self _).trans (le_max_right _ _)) hS.le)
  have hdx_nn : 0 ≤ dx_max := le_trans (Int.natCast_nonneg _) (le_max_left _ _)
  have hdx_16 : |dx_max| ≤ 16 * S := by rw [abs_of_nonneg hdx_nn]; linarith
  have hexp_dx_hi : Real.exp ((dx_max : ℝ) / (S : ℝ)) ≤ ((expIvScalar dx_max).2 : ℝ) / (S : ℝ) :=
    (expIvScalar_sound hdx_16).2.2
  have hexp_split : Real.exp x = Real.exp ((x0 : ℝ) / (S : ℝ)) * Real.exp (x - (x0 : ℝ) / (S : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split]
  refine IAff.mem_mul ht0 ht1 he0_mem ?_
  set dx_val := x - (x0 : ℝ) / (S : ℝ)
  set rem := cdiv (cdiv (dx_max * dx_max) (2 * S) * (expIvScalar dx_max).2) S
  have hrem : |Real.exp dx_val - (1 + dx_val)| ≤ (rem : ℝ) / (S : ℝ) := by
    have h1 := exp_dx_bound hdx_abs
    have hc1 := le_cdiv (dx_max * dx_max) (2 * S) (by linarith)
    have hq1 : (1 / 2 : ℝ) * ((dx_max : ℝ) / (S : ℝ)) ^ 2 ≤ ((cdiv (dx_max * dx_max) (2 * S) : ℤ) : ℝ) / (S : ℝ) := by
      have := div_le_div_of_nonneg_right hc1 hS.le
      refine le_trans (le_of_eq ?_) this
      push_cast; field_simp [hS.ne']
    have h2 : (1 / 2 : ℝ) * ((dx_max : ℝ) / (S : ℝ)) ^ 2 * Real.exp ((dx_max : ℝ) / (S : ℝ)) ≤
        (((cdiv (dx_max * dx_max) (2 * S) : ℤ) : ℝ) / (S : ℝ)) * (((expIvScalar dx_max).2 : ℝ) / (S : ℝ)) :=
      mul_le_mul hq1 hexp_dx_hi (Real.exp_pos _).le (le_trans (by positivity) hq1)
    have hc2 := div_le_div_of_nonneg_right
      (le_cdiv (cdiv (dx_max * dx_max) (2 * S) * (expIvScalar dx_max).2) S hSi) hS.le
    refine h1.trans (h2.trans (le_trans (le_of_eq ?_) hc2))
    push_cast; ring
  unfold IAff.Mem at hdx_mem ⊢
  have hlin_eq : Real.exp dx_val - (((S + dxA.c0 : ℤ) : ℝ) + (dxA.c1 : ℝ) * t) / (iaffScale : ℝ) =
      (Real.exp dx_val - (1 + dx_val)) + (dx_val - ((dxA.c0 : ℝ) + (dxA.c1 : ℝ) * t) / (iaffScale : ℝ)) := by
    simp only [S]; push_cast; field_simp [hS.ne']; ring
  rw [hlin_eq]
  refine (abs_add_le _ _).trans ?_
  have herr_eq : ((dxA.e + rem : ℤ) : ℝ) / (iaffScale : ℝ) =
      (dxA.e : ℝ) / (iaffScale : ℝ) + (rem : ℝ) / (iaffScale : ℝ) := by
    push_cast; ring
  change _ ≤ ((dxA.e + rem : ℤ) : ℝ) / (iaffScale : ℝ)
  rw [herr_eq]; linarith [hrem, hdx_mem]

def log1pDivBA (dA b_iv : IAff) (bR : ℤ) : Option IAff :=
  bindA dA fun dA => bindA b_iv fun b_iv =>
  bindZ (max (iabs dA.lo) (iabs dA.hi)) fun d_max =>
  if cdiv (bR * d_max) S > (3 * S) / 4 then none
  else
    bindA dA.sq fun d2 =>
    bindA (d2.mul dA) fun d3 =>
    bindA d2.sq fun d4 =>
    bindA (d4.mul dA) fun d5 =>
    bindA b_iv.sq fun b2 =>
    bindA (b2.mul b_iv) fun b3 =>
    bindA b2.sq fun b4 =>
    bindA (dA.sub ((b_iv.mul d2).scale 1 2)) fun r1 =>
    bindA (r1.add ((b2.mul d3).scale 1 3)) fun r2 =>
    bindA (r2.sub ((b3.mul d4).scale 1 4)) fun r3 =>
    bindA (r3.add ((b4.mul d5).scale 1 5)) fun res =>
    bindZ (cdiv (d_max * d_max) S) fun dm2 =>
    bindZ (cdiv (cdiv (dm2 * dm2) S * dm2) S) fun dm6 =>
    bindZ (cdiv (bR * bR) S) fun bR2 =>
    bindZ (cdiv (cdiv (bR2 * bR2) S * bR) S) fun bR5 =>
    bindZ (cdiv (bR5 * dm6) S) fun rem =>
    some ⟨res.c0, res.c1, res.e + rem⟩

theorem mem_log1pDivBA {dA b_iv res : IAff} {bR : ℤ} {t d b : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hb0 : 0 < b) (hb_hi : b ≤ (bR : ℝ) / (S : ℝ))
    (hd : dA.Mem t d) (hb : b_iv.Mem t b) (hres : log1pDivBA dA b_iv bR = some res) :
    0 < 1 + b * d ∧ res.Mem t (Real.log (1 + b * d) / b) := by
  unfold log1pDivBA at hres; simp only [bindA_eq, bindZ_eq] at hres
  have hS := S_real_pos
  have hSi := S_int_pos
  set d_max : ℤ := max (iabs dA.lo) (iabs dA.hi)
  split_ifs at hres with hguard
  injection hres with hres_eq; subst hres_eq
  have hguard_le : cdiv (bR * d_max) S ≤ (3 * S) / 4 := not_lt.mp hguard
  have hd_abs : |d| ≤ (d_max : ℝ) / (S : ℝ) := by
    have hlo := IAff.lo_le ht0 ht1 hd
    have hhi := ia_hi_ge ht0 ht1 hd
    simp only [d_max, iabs_eq, Int.cast_max, Int.cast_abs]
    rw [abs_le]
    constructor
    · have : -(max |(dA.lo : ℝ)| |(dA.hi : ℝ)| / (S : ℝ)) ≤ (dA.lo : ℝ) / (S : ℝ) := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right (by linarith [le_max_left |(dA.lo : ℝ)| |(dA.hi : ℝ)|, neg_le_abs (dA.lo : ℝ)]) hS.le
      exact this.trans hlo
    · exact hhi.trans (div_le_div_of_nonneg_right ((le_abs_self _).trans (le_max_right _ _)) hS.le)
  have hbR_pos : (0 : ℝ) < (bR : ℝ) := by
    have := lt_of_lt_of_le hb0 hb_hi
    exact (div_pos_iff_of_pos_right hS).mp this
  have hbd_abs : |b * d| ≤ 3 / 4 := by
    rw [abs_mul, abs_of_pos hb0]
    have h1 : b * |d| ≤ ((bR : ℝ) / (S : ℝ)) * ((d_max : ℝ) / (S : ℝ)) :=
      mul_le_mul hb_hi hd_abs (abs_nonneg d) (div_nonneg hbR_pos.le hS.le)
    have h2 : ((bR : ℝ) / (S : ℝ)) * ((d_max : ℝ) / (S : ℝ)) ≤
        ((cdiv (bR * d_max) S : ℤ) : ℝ) / (S : ℝ) := by
      have := div_le_div_of_nonneg_right (le_cdiv (bR * d_max) S hSi) hS.le
      refine le_trans (le_of_eq ?_) this
      push_cast; ring
    have h3 : ((cdiv (bR * d_max) S : ℤ) : ℝ) / (S : ℝ) ≤ 3 / 4 := by
      have hgR : ((cdiv (bR * d_max) S : ℤ) : ℝ) ≤ (((3 * S) / 4 : ℤ) : ℝ) := by exact_mod_cast hguard_le
      have h34 : (((3 * S) / 4 : ℤ) : ℝ) / (S : ℝ) ≤ 3 / 4 := by
        unfold S iaffScale; norm_num
      exact (div_le_div_of_nonneg_right hgR hS.le).trans h34
    exact h1.trans (h2.trans h3)
  have h1bd_pos : 0 < 1 + b * d := by linarith [(abs_le.mp hbd_abs).1]
  refine ⟨h1bd_pos, ?_⟩
  -- Polynomial enclosure:
  have hd2 := IAff.mem_sq ht0 ht1 hd
  have hd3 : (dA.sq.mul dA).Mem t (d ^ 3) := by
    simpa [show d ^ 2 * d = d ^ 3 by ring] using IAff.mem_mul ht0 ht1 hd2 hd
  have hd4 : dA.sq.sq.Mem t (d ^ 4) := by
    simpa [show (d ^ 2) ^ 2 = d ^ 4 by ring] using IAff.mem_sq ht0 ht1 hd2
  have hd5 : (dA.sq.sq.mul dA).Mem t (d ^ 5) := by
    simpa [show d ^ 4 * d = d ^ 5 by ring] using IAff.mem_mul ht0 ht1 hd4 hd
  have hb2 := IAff.mem_sq ht0 ht1 hb
  have hb3 : (b_iv.sq.mul b_iv).Mem t (b ^ 3) := by
    simpa [show b ^ 2 * b = b ^ 3 by ring] using IAff.mem_mul ht0 ht1 hb2 hb
  have hb4 : b_iv.sq.sq.Mem t (b ^ 4) := by
    simpa [show (b ^ 2) ^ 2 = b ^ 4 by ring] using IAff.mem_sq ht0 ht1 hb2
  have ht_2 : ((b_iv.mul dA.sq).scale 1 2).Mem t (b * d ^ 2 / 2) := by
    convert IAff.mem_scale ht0 ht1 (by norm_num : (0 : ℤ) < 2) (IAff.mem_mul ht0 ht1 hb hd2) using 1
    push_cast; ring
  have ht_3 : ((b_iv.sq.mul (dA.sq.mul dA)).scale 1 3).Mem t (b ^ 2 * d ^ 3 / 3) := by
    convert IAff.mem_scale ht0 ht1 (by norm_num : (0 : ℤ) < 3) (IAff.mem_mul ht0 ht1 hb2 hd3) using 1
    push_cast; ring
  have ht_4 : (((b_iv.sq.mul b_iv).mul dA.sq.sq).scale 1 4).Mem t (b ^ 3 * d ^ 4 / 4) := by
    convert IAff.mem_scale ht0 ht1 (by norm_num : (0 : ℤ) < 4) (IAff.mem_mul ht0 ht1 hb3 hd4) using 1
    push_cast; ring
  have ht_5 : ((b_iv.sq.sq.mul (dA.sq.sq.mul dA)).scale 1 5).Mem t (b ^ 4 * d ^ 5 / 5) := by
    convert IAff.mem_scale ht0 ht1 (by norm_num : (0 : ℤ) < 5) (IAff.mem_mul ht0 ht1 hb4 hd5) using 1
    push_cast; ring
  set poly_val := d - b * d ^ 2 / 2 + b ^ 2 * d ^ 3 / 3 - b ^ 3 * d ^ 4 / 4 + b ^ 4 * d ^ 5 / 5
  have hpoly_mem := IAff.mem_add (IAff.mem_sub (IAff.mem_add (IAff.mem_sub hd ht_2) ht_3) ht_4) ht_5
  -- Remainder bound: |log(1 + b*d)/b - poly_val| ≤ b^5 * d^6 ≤ rem / S
  have htay := log1p_taylor5_bound hbd_abs
  have htay_div : |Real.log (1 + b * d) / b - poly_val| ≤ b ^ 5 * d ^ 6 := by
    have h1 := div_le_div_of_nonneg_right htay hb0.le
    have h2 : |Real.log (1 + b * d) - ((b * d) - (b * d) ^ 2 / 2 + (b * d) ^ 3 / 3 - (b * d) ^ 4 / 4 + (b * d) ^ 5 / 5)| / b =
        |Real.log (1 + b * d) / b - poly_val| := by
      calc |Real.log (1 + b * d) - ((b * d) - (b * d) ^ 2 / 2 + (b * d) ^ 3 / 3 - (b * d) ^ 4 / 4 + (b * d) ^ 5 / 5)| / b
          = |(Real.log (1 + b * d) - ((b * d) - (b * d) ^ 2 / 2 + (b * d) ^ 3 / 3 - (b * d) ^ 4 / 4 + (b * d) ^ 5 / 5)) / b| := by
            rw [abs_div, abs_of_pos hb0]
        _ = |Real.log (1 + b * d) / b - poly_val| := by
            congr 1; simp only [poly_val]; field_simp [hb0.ne']
    have h3 : (b * d) ^ 6 / b = b ^ 5 * d ^ 6 := by field_simp [hb0.ne']
    rw [h2, h3] at h1; exact h1
  set dm2 := cdiv (d_max * d_max) S
  set dm6 := cdiv (cdiv (dm2 * dm2) S * dm2) S
  set bR2 := cdiv (bR * bR) S
  set bR5 := cdiv (cdiv (bR2 * bR2) S * bR) S
  set rem := cdiv (bR5 * dm6) S
  have hceil_mul : ∀ {u v : ℝ} {U V : ℤ}, 0 ≤ u → 0 ≤ v → u ≤ (U : ℝ) / S → v ≤ (V : ℝ) / S →
      u * v ≤ ((cdiv (U * V) S : ℤ) : ℝ) / S := by
    intro u v U V hu0 hv0 hu hv
    have h1 := mul_le_mul hu hv hv0 (hu0.trans hu)
    have h2 := div_le_div_of_nonneg_right (le_cdiv (U * V) S hSi) hS.le
    refine h1.trans (le_trans (le_of_eq ?_) h2)
    push_cast; ring
  have hd2_hi : d ^ 2 ≤ (dm2 : ℝ) / S := by
    rw [← sq_abs d, _root_.sq]; exact hceil_mul (abs_nonneg d) (abs_nonneg d) hd_abs hd_abs
  have hd4_hi : d ^ 4 ≤ ((cdiv (dm2 * dm2) S : ℤ) : ℝ) / S := by
    rw [show d ^ 4 = d ^ 2 * d ^ 2 by ring]; exact hceil_mul (sq_nonneg d) (sq_nonneg d) hd2_hi hd2_hi
  have hd6_hi : d ^ 6 ≤ (dm6 : ℝ) / S := by
    rw [show d ^ 6 = d ^ 4 * d ^ 2 by ring]; exact hceil_mul (by positivity) (sq_nonneg d) hd4_hi hd2_hi
  have hb2_hi : b ^ 2 ≤ (bR2 : ℝ) / S := by
    rw [_root_.sq]; exact hceil_mul hb0.le hb0.le hb_hi hb_hi
  have hb4_hi : b ^ 4 ≤ ((cdiv (bR2 * bR2) S : ℤ) : ℝ) / S := by
    rw [show b ^ 4 = b ^ 2 * b ^ 2 by ring]; exact hceil_mul (sq_nonneg b) (sq_nonneg b) hb2_hi hb2_hi
  have hb5_hi : b ^ 5 ≤ (bR5 : ℝ) / S := by
    rw [show b ^ 5 = b ^ 4 * b by ring]; exact hceil_mul (by positivity) hb0.le hb4_hi hb_hi
  have hrem_hi : b ^ 5 * d ^ 6 ≤ (rem : ℝ) / S :=
    hceil_mul (by positivity) (by positivity) hb5_hi hd6_hi
  unfold IAff.Mem at hpoly_mem ⊢
  set lin := (((((dA.sub ((b_iv.mul dA.sq).scale 1 2)).add ((b_iv.sq.mul (dA.sq.mul dA)).scale 1 3)).sub
      (((b_iv.sq.mul b_iv).mul dA.sq.sq).scale 1 4)).add
      ((b_iv.sq.sq.mul (dA.sq.sq.mul dA)).scale 1 5)).c0 : ℝ) +
      (((((dA.sub ((b_iv.mul dA.sq).scale 1 2)).add ((b_iv.sq.mul (dA.sq.mul dA)).scale 1 3)).sub
      (((b_iv.sq.mul b_iv).mul dA.sq.sq).scale 1 4)).add
      ((b_iv.sq.sq.mul (dA.sq.sq.mul dA)).scale 1 5)).c1 : ℝ) * t
  have hsplit : Real.log (1 + b * d) / b - lin / (iaffScale : ℝ) =
      (Real.log (1 + b * d) / b - poly_val) + (poly_val - lin / (iaffScale : ℝ)) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  dsimp only
  have herr_eq : ∀ e0 : ℤ, ((e0 + rem : ℤ) : ℝ) / (iaffScale : ℝ) = (e0 : ℝ) / (iaffScale : ℝ) + (rem : ℝ) / (iaffScale : ℝ) := by
    intro e0; push_cast; ring
  rw [herr_eq]
  have hrem' : |Real.log (1 + b * d) / b - poly_val| ≤ (rem : ℝ) / (iaffScale : ℝ) :=
    htay_div.trans hrem_hi
  linarith [hrem', hpoly_mem]

theorem ite_false_true {c : Prop} [Decidable c] {b : Bool}
    (h : (if c then false else b) = true) : ¬c ∧ b = true := by
  by_cases hc : c
  · simp [hc] at h
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

theorem ite_none_some {α : Type} {c : Prop} [Decidable c] {b : Option α} {r : α}
    (h : (if c then none else b) = some r) : ¬c ∧ b = some r := by
  by_cases hc : c
  · simp [hc] at h
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

theorem ivMem_pos_of_lo {iv : ℤ × ℤ} {x : ℝ} (hm : IvMem iv x) (hlo : 0 < iv.1) :
    0 < x :=
  lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hlo) S_real_pos) hm.1

theorem ivMem_const_rat (num den : ℤ) (hd : 0 < den) :
    IvMem (fdiv (num * S) den, cdiv (num * S) den) ((num : ℝ) / (den : ℝ)) := by
  have hS := S_real_pos
  have hdR : (0 : ℝ) < (den : ℝ) := Int.cast_pos.mpr hd
  unfold IvMem
  constructor
  · have h1 := div_le_div_of_nonneg_right (fdiv_le (num * S) den hd) hS.le
    refine h1.trans_eq ?_; push_cast; field_simp [hS.ne', hdR.ne']
  · have h2 := div_le_div_of_nonneg_right (le_cdiv (num * S) den hd) hS.le
    refine le_trans (le_of_eq ?_) h2; push_cast; field_simp [hS.ne', hdR.ne']

end TruthMines.Results.AdderFourth.Regime1
