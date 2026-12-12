import TruthMines.UnitDistanceDensityThirteenDim.BesselDualBarrierBase

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensityThirteenDim

noncomputable section

abbrev ZInt := ℤ × ℤ

def zScale : ℤ := 1000000000000000000

lemma zScale_pos : (0 : ℤ) < zScale := by decide
lemma zScale_real_pos : (0 : ℝ) < (zScale : ℝ) := by exact_mod_cast zScale_pos

private def zIn (x : ℝ) (I : ZInt) : Prop :=
  (I.1 : ℝ) ≤ x * (zScale : ℝ) ∧ x * (zScale : ℝ) ≤ (I.2 : ℝ)

private def zMin (a b : ℤ) : ℤ := if a ≤ b then a else b
private def zMax (a b : ℤ) : ℤ := if a ≤ b then b else a

private lemma zMin_cast (a b : ℤ) : ((zMin a b : ℤ) : ℝ) = min (a : ℝ) (b : ℝ) := by
  unfold zMin; split_ifs with h
  · have hr : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
    simp [min_eq_left hr]
  · have hr : (b : ℝ) < (a : ℝ) := by exact_mod_cast lt_of_not_ge h
    simp [min_eq_right hr.le]

private lemma zMax_cast (a b : ℤ) : ((zMax a b : ℤ) : ℝ) = max (a : ℝ) (b : ℝ) := by
  unfold zMax; split_ifs with h
  · have hr : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
    simp [max_eq_right hr]
  · have hr : (b : ℝ) < (a : ℝ) := by exact_mod_cast lt_of_not_ge h
    simp [max_eq_left hr.le]

private lemma zdiv_floor_le_real {p k : ℤ} {y : ℝ} (hk : 0 < k) (h : (p : ℝ) ≤ y * (k : ℝ)) :
    ((p / k : ℤ) : ℝ) ≤ y := by
  have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : ((p / k) * k : ℤ) ≤ p := Int.ediv_mul_le p hk.ne'
  have h1_r : ((p / k : ℤ) : ℝ) * (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1
  exact le_of_mul_le_mul_right (h1_r.trans h) hk_r

private lemma le_zdiv_ceil_real {p k : ℤ} {y : ℝ} (hk : 0 < k) (h : y * (k : ℝ) ≤ (p : ℝ)) :
    y ≤ ((-((-p) / k) : ℤ) : ℝ) := by
  have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : ((-p) / k) * k ≤ -p := Int.ediv_mul_le (-p) hk.ne'
  have h2 : p ≤ (-((-p) / k)) * k := by linarith
  have h2_r : (p : ℝ) ≤ ((-((-p) / k) : ℤ) : ℝ) * (k : ℝ) := by exact_mod_cast h2
  exact le_of_mul_le_mul_right (h.trans h2_r) hk_r

private def zAdd (A B : ZInt) : ZInt := (A.1 + B.1, A.2 + B.2)
private def zSub (A B : ZInt) : ZInt := (A.1 - B.2, A.2 - B.1)
private def zNeg (A : ZInt) : ZInt := (-A.2, -A.1)
private def zDivInt (A : ZInt) (k : ℤ) : ZInt := (A.1 / k, -((-A.2) / k))
def zConst (n d : ℤ) : ZInt := ((n * zScale) / d, -((-(n * zScale)) / d))

private def zMul (A B : ZInt) : ZInt :=
  let p1 := A.1 * B.1
  let p2 := A.1 * B.2
  let p3 := A.2 * B.1
  let p4 := A.2 * B.2
  let lo := zMin (zMin p1 p2) (zMin p3 p4)
  let hi := zMax (zMax p1 p2) (zMax p3 p4)
  (lo / zScale, -((-hi) / zScale))

private def zPow (A : ZInt) : ℕ → ZInt
  | 0 => (zScale, zScale)
  | n + 1 => zMul A (zPow A n)

private def zDivPos (A B : ZInt) : ZInt :=
  let lo := if 0 ≤ A.1 then (A.1 * zScale) / B.2 else (A.1 * zScale) / B.1
  let hi := if 0 ≤ A.2 then -((-(A.2 * zScale)) / B.1) else -((-(A.2 * zScale)) / B.2)
  (lo, hi)

private lemma mem_zAdd {x y : ℝ} {A B : ZInt} (hx : zIn x A) (hy : zIn y B) :
    zIn (x + y) (zAdd A B) :=
  ⟨by dsimp [zAdd]; push_cast; linarith [hx.1, hy.1],
   by dsimp [zAdd]; push_cast; linarith [hx.2, hy.2]⟩

private lemma mem_zSub {x y : ℝ} {A B : ZInt} (hx : zIn x A) (hy : zIn y B) :
    zIn (x - y) (zSub A B) :=
  ⟨by dsimp [zSub]; push_cast; linarith [hx.1, hy.2],
   by dsimp [zSub]; push_cast; linarith [hx.2, hy.1]⟩

private lemma mem_zNeg {x : ℝ} {A : ZInt} (hx : zIn x A) : zIn (-x) (zNeg A) :=
  ⟨by dsimp [zNeg]; push_cast; linarith [hx.2],
   by dsimp [zNeg]; push_cast; linarith [hx.1]⟩

private lemma mem_zDivInt {x : ℝ} {A : ZInt} (hx : zIn x A) {k : ℤ} (hk : 0 < k) :
    zIn (x / (k : ℝ)) (zDivInt A k) := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have heq : x / (k : ℝ) * (zScale : ℝ) * (k : ℝ) = x * (zScale : ℝ) := by
    field_simp [hk_ne]
  exact ⟨zdiv_floor_le_real hk (by linarith [hx.1, heq]),
         le_zdiv_ceil_real hk (by linarith [hx.2, heq])⟩

lemma mem_zConst (n : ℤ) {d : ℤ} (hd : 0 < d) :
    zIn ((n : ℝ) / (d : ℝ)) (zConst n d) := by
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have heq : (n : ℝ) / (d : ℝ) * (zScale : ℝ) * (d : ℝ) = ((n * zScale : ℤ) : ℝ) := by
    push_cast; field_simp [hd_ne]
  exact ⟨zdiv_floor_le_real hd (by linarith [heq]),
         le_zdiv_ceil_real hd (by linarith [heq])⟩

private lemma mem_zMul {x y : ℝ} {A B : ZInt} (hx : zIn x A) (hy : zIn y B) :
    zIn (x * y) (zMul A B) := by
  let xs := x * (zScale : ℝ)
  let ys := y * (zScale : ℝ)
  have h_pt : ∀ a : ℝ, a * (B.1 : ℝ) ≤ a * ys ∧ a * ys ≤ a * (B.2 : ℝ) ∨
      a * (B.2 : ℝ) ≤ a * ys ∧ a * ys ≤ a * (B.1 : ℝ) := by
    intro a
    rcases le_total 0 a with ha | ha
    · left; exact ⟨mul_le_mul_of_nonneg_left hy.1 ha, mul_le_mul_of_nonneg_left hy.2 ha⟩
    · right; exact ⟨mul_le_mul_of_nonpos_left hy.2 ha, mul_le_mul_of_nonpos_left hy.1 ha⟩
  have h1 : min (min ((A.1 : ℝ) * B.1) (A.1 * B.2)) (min (A.2 * B.1) (A.2 * B.2)) ≤ xs * ys := by
    rcases le_total 0 ys with hy0 | hy0
    · have hxy : (A.1 : ℝ) * ys ≤ xs * ys := mul_le_mul_of_nonneg_right hx.1 hy0
      rcases h_pt A.1 with ⟨h, _⟩ | ⟨h, _⟩
      · exact le_trans (min_le_of_left_le (min_le_left _ _)) (le_trans h hxy)
      · exact le_trans (min_le_of_left_le (min_le_right _ _)) (le_trans h hxy)
    · have hxy : (A.2 : ℝ) * ys ≤ xs * ys := mul_le_mul_of_nonpos_right hx.2 hy0
      rcases h_pt A.2 with ⟨h, _⟩ | ⟨h, _⟩
      · exact le_trans (min_le_of_right_le (min_le_left _ _)) (le_trans h hxy)
      · exact le_trans (min_le_of_right_le (min_le_right _ _)) (le_trans h hxy)
  have h2 : xs * ys ≤ max (max ((A.1 : ℝ) * B.1) (A.1 * B.2)) (max (A.2 * B.1) (A.2 * B.2)) := by
    rcases le_total 0 ys with hy0 | hy0
    · have hxy : xs * ys ≤ (A.2 : ℝ) * ys := mul_le_mul_of_nonneg_right hx.2 hy0
      rcases h_pt A.2 with ⟨_, h⟩ | ⟨_, h⟩
      · exact le_trans (le_trans hxy h) (le_max_of_le_right (le_max_right _ _))
      · exact le_trans (le_trans hxy h) (le_max_of_le_right (le_max_left _ _))
    · have hxy : xs * ys ≤ (A.1 : ℝ) * ys := mul_le_mul_of_nonpos_right hx.1 hy0
      rcases h_pt A.1 with ⟨_, h⟩ | ⟨_, h⟩
      · exact le_trans (le_trans hxy h) (le_max_of_le_left (le_max_right _ _))
      · exact le_trans (le_trans hxy h) (le_max_of_le_left (le_max_left _ _))
  have heq : xs * ys = x * y * (zScale : ℝ) * (zScale : ℝ) := by dsimp [xs, ys]; ring
  refine ⟨zdiv_floor_le_real zScale_pos ?_, le_zdiv_ceil_real zScale_pos ?_⟩
  · rw [zMin_cast, zMin_cast, zMin_cast]; push_cast; linarith [h1, heq]
  · rw [zMax_cast, zMax_cast, zMax_cast]; push_cast; linarith [h2, heq]

private lemma mem_zPow {x : ℝ} {A : ZInt} (hx : zIn x A) (n : ℕ) : zIn (x ^ n) (zPow A n) := by
  induction n with
  | zero => exact ⟨by dsimp [zPow]; linarith, by dsimp [zPow]; linarith⟩
  | succ n ih => simpa [pow_succ', zPow] using mem_zMul hx ih

private lemma mem_zDivPos {x y : ℝ} {A B : ZInt} (hx : zIn x A) (hy : zIn y B) (hB : 0 < B.1) :
    zIn (x / y) (zDivPos A B) := by
  have hS := zScale_real_pos
  have hB1_r : (0 : ℝ) < (B.1 : ℝ) := by exact_mod_cast hB
  have hys_pos : 0 < y * (zScale : ℝ) := hB1_r.trans_le hy.1
  have hy_pos : 0 < y := pos_of_mul_pos_left hys_pos hS.le
  have hB2_r : (0 : ℝ) < (B.2 : ℝ) := hys_pos.trans_le hy.2
  have hB2 : 0 < B.2 := by exact_mod_cast hB2_r
  dsimp only [zIn, zDivPos]
  refine ⟨?_, ?_⟩
  · split_ifs with hA1
    · have hA1_r : (0 : ℝ) ≤ (A.1 : ℝ) := by exact_mod_cast hA1
      refine zdiv_floor_le_real hB2 ?_
      push_cast
      have h1 : (A.1 : ℝ) * (y * (zScale : ℝ)) ≤ (x * (zScale : ℝ)) * (B.2 : ℝ) := by
        nlinarith [hx.1, hy.2, hA1_r, hB2_r]
      have h2 := mul_le_mul_of_nonneg_right h1 hS.le
      have h3 : (x * (zScale : ℝ)) * (B.2 : ℝ) * (zScale : ℝ) =
          ((x / y) * (zScale : ℝ) * (B.2 : ℝ)) * (y * (zScale : ℝ)) := by
        field_simp [hy_pos.ne']
      have h4 : (A.1 : ℝ) * (y * (zScale : ℝ)) * (zScale : ℝ) =
          ((A.1 : ℝ) * (zScale : ℝ)) * (y * (zScale : ℝ)) := by ring
      rw [h4, h3] at h2
      exact le_of_mul_le_mul_right h2 hys_pos
    · have hA1_r : (A.1 : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hA1
      refine zdiv_floor_le_real hB ?_
      push_cast
      have h1 : (A.1 : ℝ) * (y * (zScale : ℝ)) ≤ (x * (zScale : ℝ)) * (B.1 : ℝ) := by
        nlinarith [hx.1, hy.1, hA1_r, hB1_r]
      have h2 := mul_le_mul_of_nonneg_right h1 hS.le
      have h3 : (x * (zScale : ℝ)) * (B.1 : ℝ) * (zScale : ℝ) =
          ((x / y) * (zScale : ℝ) * (B.1 : ℝ)) * (y * (zScale : ℝ)) := by
        field_simp [hy_pos.ne']
      have h4 : (A.1 : ℝ) * (y * (zScale : ℝ)) * (zScale : ℝ) =
          ((A.1 : ℝ) * (zScale : ℝ)) * (y * (zScale : ℝ)) := by ring
      rw [h4, h3] at h2
      exact le_of_mul_le_mul_right h2 hys_pos
  · split_ifs with hA2
    · have hA2_r : (0 : ℝ) ≤ (A.2 : ℝ) := by exact_mod_cast hA2
      refine le_zdiv_ceil_real hB ?_
      push_cast
      have h1 : (x * (zScale : ℝ)) * (B.1 : ℝ) ≤ (A.2 : ℝ) * (y * (zScale : ℝ)) := by
        nlinarith [hx.2, hy.1, hA2_r, hB1_r]
      have h2 := mul_le_mul_of_nonneg_right h1 hS.le
      have h3 : (x * (zScale : ℝ)) * (B.1 : ℝ) * (zScale : ℝ) =
          ((x / y) * (zScale : ℝ) * (B.1 : ℝ)) * (y * (zScale : ℝ)) := by
        field_simp [hy_pos.ne']
      have h4 : (A.2 : ℝ) * (y * (zScale : ℝ)) * (zScale : ℝ) =
          ((A.2 : ℝ) * (zScale : ℝ)) * (y * (zScale : ℝ)) := by ring
      rw [h3, h4] at h2
      exact le_of_mul_le_mul_right h2 hys_pos
    · have hA2_r : (A.2 : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hA2
      refine le_zdiv_ceil_real hB2 ?_
      push_cast
      have h1 : (x * (zScale : ℝ)) * (B.2 : ℝ) ≤ (A.2 : ℝ) * (y * (zScale : ℝ)) := by
        nlinarith [hx.2, hy.2, hA2_r, hB2_r]
      have h2 := mul_le_mul_of_nonneg_right h1 hS.le
      have h3 : (x * (zScale : ℝ)) * (B.2 : ℝ) * (zScale : ℝ) =
          ((x / y) * (zScale : ℝ) * (B.2 : ℝ)) * (y * (zScale : ℝ)) := by
        field_simp [hy_pos.ne']
      have h4 : (A.2 : ℝ) * (y * (zScale : ℝ)) * (zScale : ℝ) =
          ((A.2 : ℝ) * (zScale : ℝ)) * (y * (zScale : ℝ)) := by ring
      rw [h3, h4] at h2
      exact le_of_mul_le_mul_right h2 hys_pos

private def zCosFourteen (U : ZInt) : ZInt :=
  let U2 := zMul U U
  let U4 := zMul U2 U2
  let U6 := zMul U4 U2
  let U8 := zMul U4 U4
  let U10 := zMul U8 U2
  let U12 := zMul U8 U4
  let U14 := zMul U12 U2
  let U16 := zMul U8 U8
  let p := zSub (zAdd (zSub (zAdd (zSub (zAdd (zSub (zScale, zScale)
    (zDivInt U2 2)) (zDivInt U4 24)) (zDivInt U6 720))
    (zDivInt U8 40320)) (zDivInt U10 3628800))
    (zDivInt U12 479001600)) (zDivInt U14 87178291200)
  let err := zDivInt U16 20922789888000
  (p.1, p.2 + zMax 0 err.2)

private lemma mem_zCosFourteen {u : ℝ} {U : ZInt} (hu : zIn u U) :
    zIn (Real.cos u) (zCosFourteen U) := by
  have h1 := cos_ge_degFourteen u
  have h2 := cos_le_degSixteen u
  have h0 : zIn (1 : ℝ) (zScale, zScale) := ⟨by linarith, by linarith⟩
  have hu2 : zIn (u ^ 2) (zMul U U) := by simpa [sq] using mem_zMul hu hu
  have hu4 : zIn (u ^ 4) (zMul (zMul U U) (zMul U U)) := by
    rw [show u ^ 4 = u ^ 2 * u ^ 2 by ring]; exact mem_zMul hu2 hu2
  have hu6 : zIn (u ^ 6) (zMul (zMul (zMul U U) (zMul U U)) (zMul U U)) := by
    rw [show u ^ 6 = u ^ 4 * u ^ 2 by ring]; exact mem_zMul hu4 hu2
  have hu8 : zIn (u ^ 8) (zMul (zMul (zMul U U) (zMul U U)) (zMul (zMul U U) (zMul U U))) := by
    rw [show u ^ 8 = u ^ 4 * u ^ 4 by ring]; exact mem_zMul hu4 hu4
  have hu10 : zIn (u ^ 10) (zMul (zMul (zMul (zMul U U) (zMul U U)) (zMul (zMul U U) (zMul U U))) (zMul U U)) := by
    rw [show u ^ 10 = u ^ 8 * u ^ 2 by ring]; exact mem_zMul hu8 hu2
  have hu12 : zIn (u ^ 12) (zMul (zMul (zMul (zMul U U) (zMul U U)) (zMul (zMul U U) (zMul U U))) (zMul (zMul U U) (zMul U U))) := by
    rw [show u ^ 12 = u ^ 8 * u ^ 4 by ring]; exact mem_zMul hu8 hu4
  have hu14 : zIn (u ^ 14) (zMul (zMul (zMul (zMul (zMul U U) (zMul U U)) (zMul (zMul U U) (zMul U U))) (zMul (zMul U U) (zMul U U))) (zMul U U)) := by
    rw [show u ^ 14 = u ^ 12 * u ^ 2 by ring]; exact mem_zMul hu12 hu2
  have hu16 : zIn (u ^ 16) (zMul (zMul (zMul (zMul U U) (zMul U U)) (zMul (zMul U U) (zMul U U)))
      (zMul (zMul (zMul U U) (zMul U U)) (zMul (zMul U U) (zMul U U)))) := by
    rw [show u ^ 16 = u ^ 8 * u ^ 8 by ring]; exact mem_zMul hu8 hu8
  have hp := mem_zSub (mem_zAdd (mem_zSub (mem_zAdd (mem_zSub (mem_zAdd (mem_zSub h0
    (by simpa using mem_zDivInt hu2 (by decide : (0 : ℤ) < 2)))
    (by simpa using mem_zDivInt hu4 (by decide : (0 : ℤ) < 24)))
    (by simpa using mem_zDivInt hu6 (by decide : (0 : ℤ) < 720)))
    (by simpa using mem_zDivInt hu8 (by decide : (0 : ℤ) < 40320)))
    (by simpa using mem_zDivInt hu10 (by decide : (0 : ℤ) < 3628800)))
    (by simpa using mem_zDivInt hu12 (by decide : (0 : ℤ) < 479001600)))
    (by simpa using mem_zDivInt hu14 (by decide : (0 : ℤ) < 87178291200))
  have he := mem_zDivInt hu16 (by decide : (0 : ℤ) < 20922789888000)
  have hS := zScale_real_pos
  refine ⟨?_, ?_⟩
  · dsimp [zCosFourteen]
    have hle := mul_le_mul_of_nonneg_right h1 hS.le
    linarith [hp.1, hle]
  · dsimp [zCosFourteen]
    rw [Int.cast_add, zMax_cast, Int.cast_zero]
    have hm : ((zDivInt (zMul (zMul (zMul (zMul U U) (zMul U U)) (zMul (zMul U U) (zMul U U)))
        (zMul (zMul (zMul U U) (zMul U U)) (zMul (zMul U U) (zMul U U)))) 20922789888000).2 : ℝ) ≤
        max (0 : ℝ) ((zDivInt (zMul (zMul (zMul (zMul U U) (zMul U U)) (zMul (zMul U U) (zMul U U)))
          (zMul (zMul (zMul U U) (zMul U U)) (zMul (zMul U U) (zMul U U)))) 20922789888000).2 : ℝ) :=
      le_max_right _ _
    have hle := mul_le_mul_of_nonneg_right h2 hS.le
    rw [add_mul] at hle
    have hp2 : _ ≤ _ := hp.2
    have he2 : _ ≤ _ := he.2
    linarith only [hp2, he2, hle, hm]

private def zSinFifteen (U : ZInt) : ZInt :=
  let U2 := zMul U U
  let U3 := zMul U2 U
  let U5 := zMul U3 U2
  let U7 := zMul U5 U2
  let U9 := zMul U7 U2
  let U11 := zMul U9 U2
  let U13 := zMul U11 U2
  let U15 := zMul U13 U2
  let absU := zMax (-U.1) U.2
  let err := (zDivInt (zPow (0, absU) 15) 1307674368000).2
  let p := zSub (zAdd (zSub (zAdd (zSub (zAdd (zSub U
    (zDivInt U3 6)) (zDivInt U5 120)) (zDivInt U7 5040))
    (zDivInt U9 362880)) (zDivInt U11 39916800))
    (zDivInt U13 6227020800)) (zDivInt U15 1307674368000)
  (p.1 - err, p.2 + err)

private lemma mem_zSinFifteen {u : ℝ} {U : ZInt} (hu : zIn u U) :
    zIn (Real.sin u) (zSinFifteen U) := by
  have herr := abs_sin_sub_degFifteen_le u
  have hS := zScale_real_pos
  have hu2 : zIn (u ^ 2) (zMul U U) := by simpa [sq] using mem_zMul hu hu
  have hu3 : zIn (u ^ 3) (zMul (zMul U U) U) := by
    rw [show u ^ 3 = u ^ 2 * u by ring]; exact mem_zMul hu2 hu
  have hu5 : zIn (u ^ 5) (zMul (zMul (zMul U U) U) (zMul U U)) := by
    rw [show u ^ 5 = u ^ 3 * u ^ 2 by ring]; exact mem_zMul hu3 hu2
  have hu7 : zIn (u ^ 7) (zMul (zMul (zMul (zMul U U) U) (zMul U U)) (zMul U U)) := by
    rw [show u ^ 7 = u ^ 5 * u ^ 2 by ring]; exact mem_zMul hu5 hu2
  have hu9 : zIn (u ^ 9) (zMul (zMul (zMul (zMul (zMul U U) U) (zMul U U)) (zMul U U)) (zMul U U)) := by
    rw [show u ^ 9 = u ^ 7 * u ^ 2 by ring]; exact mem_zMul hu7 hu2
  have hu11 : zIn (u ^ 11) (zMul (zMul (zMul (zMul (zMul (zMul U U) U) (zMul U U)) (zMul U U)) (zMul U U)) (zMul U U)) := by
    rw [show u ^ 11 = u ^ 9 * u ^ 2 by ring]; exact mem_zMul hu9 hu2
  have hu13 : zIn (u ^ 13) (zMul (zMul (zMul (zMul (zMul (zMul (zMul U U) U) (zMul U U)) (zMul U U)) (zMul U U)) (zMul U U)) (zMul U U)) := by
    rw [show u ^ 13 = u ^ 11 * u ^ 2 by ring]; exact mem_zMul hu11 hu2
  have hu15 : zIn (u ^ 15) (zMul (zMul (zMul (zMul (zMul (zMul (zMul (zMul U U) U) (zMul U U)) (zMul U U)) (zMul U U)) (zMul U U)) (zMul U U)) (zMul U U)) := by
    rw [show u ^ 15 = u ^ 13 * u ^ 2 by ring]; exact mem_zMul hu13 hu2
  have hp := mem_zSub (mem_zAdd (mem_zSub (mem_zAdd (mem_zSub (mem_zAdd (mem_zSub hu
    (by simpa using mem_zDivInt hu3 (by decide : (0 : ℤ) < 6)))
    (by simpa using mem_zDivInt hu5 (by decide : (0 : ℤ) < 120)))
    (by simpa using mem_zDivInt hu7 (by decide : (0 : ℤ) < 5040)))
    (by simpa using mem_zDivInt hu9 (by decide : (0 : ℤ) < 362880)))
    (by simpa using mem_zDivInt hu11 (by decide : (0 : ℤ) < 39916800)))
    (by simpa using mem_zDivInt hu13 (by decide : (0 : ℤ) < 6227020800)))
    (by simpa using mem_zDivInt hu15 (by decide : (0 : ℤ) < 1307674368000))
  have habs_in : zIn |u| (0, zMax (-U.1) U.2) := by
    refine ⟨by push_cast; positivity, ?_⟩
    rw [zMax_cast, ← abs_of_pos hS, ← abs_mul]
    push_cast
    exact abs_le.mpr ⟨by linarith [hu.1, le_max_left (-(U.1 : ℝ)) (U.2 : ℝ)],
      by linarith [hu.2, le_max_right (-(U.1 : ℝ)) (U.2 : ℝ)]⟩
  have herr_in := mem_zDivInt (mem_zPow habs_in 15) (by decide : (0 : ℤ) < 1307674368000)
  have hcast : ((1307674368000 : ℤ) : ℝ) = 1307674368000 := by norm_num
  rw [hcast] at herr_in
  rw [abs_le] at herr
  have hlo := mul_le_mul_of_nonneg_right herr.1 hS.le
  have hhi := mul_le_mul_of_nonneg_right herr.2 hS.le
  refine ⟨?_, ?_⟩
  · dsimp [zSinFifteen]; push_cast; nlinarith [hp.1, hlo, herr_in.2, hS]
  · dsimp [zSinFifteen]; push_cast; nlinarith [hp.2, hhi, herr_in.2, hS]

private def zDoubleSC (SC : ZInt × ZInt) : ZInt × ZInt :=
  let two := zConst 2 1
  (zMul two (zMul SC.1 SC.2), zSub (zMul two (zMul SC.2 SC.2)) (zScale, zScale))

private lemma mem_zDoubleSC {v : ℝ} {SC : ZInt × ZInt}
    (hs : zIn (Real.sin v) SC.1) (hc : zIn (Real.cos v) SC.2) :
    zIn (Real.sin (2 * v)) (zDoubleSC SC).1 ∧ zIn (Real.cos (2 * v)) (zDoubleSC SC).2 := by
  have h2 : zIn (2 : ℝ) (zConst 2 1) := by simpa using mem_zConst 2 (by decide : (0 : ℤ) < 1)
  have h1 : zIn (1 : ℝ) (zScale, zScale) := ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · rw [Real.sin_two_mul, mul_assoc]
    exact mem_zMul h2 (mem_zMul hs hc)
  · rw [Real.cos_two_mul]
    have hsq : 2 * Real.cos v ^ 2 - 1 = 2 * (Real.cos v * Real.cos v) - 1 := by ring
    rw [hsq]
    exact mem_zSub (mem_zMul h2 (mem_zMul hc hc)) h1

private def zSinCosEight (U : ZInt) : ZInt × ZInt :=
  let U8 := zDivInt U 8
  let sc0 := (zSinFifteen U8, zCosFourteen U8)
  let sc1 := zDoubleSC sc0
  let sc2 := zDoubleSC sc1
  zDoubleSC sc2

private lemma mem_zSinCosEight {u : ℝ} {U : ZInt} (hu : zIn u U) :
    zIn (Real.sin u) (zSinCosEight U).1 ∧ zIn (Real.cos u) (zSinCosEight U).2 := by
  unfold zSinCosEight
  have hu8 : zIn (u / 8) (zDivInt U 8) := by simpa using mem_zDivInt hu (by decide : (0 : ℤ) < 8)
  have h0_s := mem_zSinFifteen hu8
  have h0_c := mem_zCosFourteen hu8
  have h1 := mem_zDoubleSC (SC := (zSinFifteen (zDivInt U 8), zCosFourteen (zDivInt U 8))) h0_s h0_c
  have h2 := mem_zDoubleSC h1.1 h1.2
  have h3 := mem_zDoubleSC h2.1 h2.2
  have heq : 2 * (2 * (2 * (u / 8))) = u := by ring
  rw [heq] at h3
  exact h3

private def zOmegaThirteen (X : ZInt) : ZInt :=
  let X2 := zMul X X
  let X4 := zMul X2 X2
  let X6 := zMul X4 X2
  let X8 := zMul X4 X4
  let X10 := zMul X8 X2
  let X12 := zMul X8 X4
  let X14 := zMul X12 X2
  let X16 := zMul X8 X8
  let lo := zSub (zAdd (zSub (zAdd (zSub (zAdd (zSub (zScale, zScale)
    (zDivInt X2 26)) (zDivInt X4 1560)) (zDivInt X6 159120))
    (zDivInt X8 24186240)) (zDivInt X10 5079110400))
    (zDivInt X12 1401834470400)) (zDivInt X14 490642064640000)
  let hi := zAdd lo (zDivInt X16 211957371924480000)
  (lo.1, hi.2)

private lemma mem_zOmegaThirteen {x : ℝ} {X : ZInt} (hx : zIn x X) :
    zIn (omegaThirteen x) (zOmegaThirteen X) := by
  have h1 := omegaThirteen_ge_degFourteen x
  have h2 := omegaThirteen_le_degSixteen x
  have hS := zScale_real_pos
  have h0 : zIn (1 : ℝ) (zScale, zScale) := ⟨by linarith, by linarith⟩
  have hx2 : zIn (x ^ 2) (zMul X X) := by simpa [sq] using mem_zMul hx hx
  have hx4 : zIn (x ^ 4) (zMul (zMul X X) (zMul X X)) := by
    rw [show x ^ 4 = x ^ 2 * x ^ 2 by ring]; exact mem_zMul hx2 hx2
  have hx6 : zIn (x ^ 6) (zMul (zMul (zMul X X) (zMul X X)) (zMul X X)) := by
    rw [show x ^ 6 = x ^ 4 * x ^ 2 by ring]; exact mem_zMul hx4 hx2
  have hx8 : zIn (x ^ 8) (zMul (zMul (zMul X X) (zMul X X)) (zMul (zMul X X) (zMul X X))) := by
    rw [show x ^ 8 = x ^ 4 * x ^ 4 by ring]; exact mem_zMul hx4 hx4
  have hx10 : zIn (x ^ 10) (zMul (zMul (zMul (zMul X X) (zMul X X)) (zMul (zMul X X) (zMul X X))) (zMul X X)) := by
    rw [show x ^ 10 = x ^ 8 * x ^ 2 by ring]; exact mem_zMul hx8 hx2
  have hx12 : zIn (x ^ 12) (zMul (zMul (zMul (zMul X X) (zMul X X)) (zMul (zMul X X) (zMul X X))) (zMul (zMul X X) (zMul X X))) := by
    rw [show x ^ 12 = x ^ 8 * x ^ 4 by ring]; exact mem_zMul hx8 hx4
  have hx14 : zIn (x ^ 14) (zMul (zMul (zMul (zMul (zMul X X) (zMul X X)) (zMul (zMul X X) (zMul X X))) (zMul (zMul X X) (zMul X X))) (zMul X X)) := by
    rw [show x ^ 14 = x ^ 12 * x ^ 2 by ring]; exact mem_zMul hx12 hx2
  have hx16 : zIn (x ^ 16) (zMul (zMul (zMul (zMul X X) (zMul X X)) (zMul (zMul X X) (zMul X X)))
      (zMul (zMul (zMul X X) (zMul X X)) (zMul (zMul X X) (zMul X X)))) := by
    rw [show x ^ 16 = x ^ 8 * x ^ 8 by ring]; exact mem_zMul hx8 hx8
  have hlo := mem_zSub (mem_zAdd (mem_zSub (mem_zAdd (mem_zSub (mem_zAdd (mem_zSub h0
    (by simpa using mem_zDivInt hx2 (by decide : (0 : ℤ) < 26)))
    (by simpa using mem_zDivInt hx4 (by decide : (0 : ℤ) < 1560)))
    (by simpa using mem_zDivInt hx6 (by decide : (0 : ℤ) < 159120)))
    (by simpa using mem_zDivInt hx8 (by decide : (0 : ℤ) < 24186240)))
    (by simpa using mem_zDivInt hx10 (by decide : (0 : ℤ) < 5079110400)))
    (by simpa using mem_zDivInt hx12 (by decide : (0 : ℤ) < 1401834470400)))
    (by simpa using mem_zDivInt hx14 (by decide : (0 : ℤ) < 490642064640000))
  have hhi := mem_zAdd hlo
    (by simpa using mem_zDivInt hx16 (by decide : (0 : ℤ) < 211957371924480000))
  refine ⟨?_, ?_⟩
  · dsimp [zOmegaThirteen]
    have hle := mul_le_mul_of_nonneg_right h1 hS.le
    linarith [hlo.1, hle]
  · dsimp [zOmegaThirteen]
    have hle := mul_le_mul_of_nonneg_right h2 hS.le
    linarith [hhi.2, hle]

private def zOmegaFifteenLarge (X : ZInt) : ZInt :=
  let X2 := zPow X 2
  let X3 := zPow X 3
  let X4 := zPow X 4
  let X5 := zPow X 5
  let X6 := zPow X 6
  let X13 := zPow X 13
  let P6 := zAdd (zSub (zSub (zMul (zConst 210 1) X4) X6) (zMul (zConst 4725 1) X2)) (zConst 10395 1)
  let Q5 := zSub (zSub (zMul (zConst 1260 1) X3) (zMul (zConst 21 1) X5)) (zMul (zConst 10395 1) X)
  let sc := zSinCosEight X
  let num := zMul (zConst 135135 1) (zAdd (zMul P6 sc.1) (zMul Q5 sc.2))
  zDivPos num X13

private lemma mem_zOmegaFifteenLarge {x : ℝ} {X : ZInt} (hx : zIn x X)
    (hpos : 0 < (zPow X 13).1) :
    zIn (omegaFifteen x) (zOmegaFifteenLarge X) := by
  have hx13 : zIn (x ^ 13) (zPow X 13) := mem_zPow hx 13
  have hS := zScale_real_pos
  have hx13_pos : 0 < x ^ 13 := by
    have h0 : (0 : ℝ) < ((zPow X 13).1 : ℝ) := by exact_mod_cast hpos
    exact pos_of_mul_pos_left (h0.trans_le hx13.1) hS.le
  have hx_ne : x ≠ 0 := fun h => by subst h; norm_num at hx13_pos
  have hc : ∀ n : ℤ, zIn (n : ℝ) (zConst n 1) := fun n => by
    simpa using mem_zConst n (by decide : (0 : ℤ) < 1)
  have hsc := mem_zSinCosEight hx
  have hP6 := mem_zAdd (mem_zSub (mem_zSub (mem_zMul (hc 210) (mem_zPow hx 4)) (mem_zPow hx 6))
    (mem_zMul (hc 4725) (mem_zPow hx 2))) (hc 10395)
  have hQ5 := mem_zSub (mem_zSub (mem_zMul (hc 1260) (mem_zPow hx 3))
    (mem_zMul (hc 21) (mem_zPow hx 5))) (mem_zMul (hc 10395) hx)
  have hnum := mem_zMul (hc 135135) (mem_zAdd (mem_zMul hP6 hsc.1) (mem_zMul hQ5 hsc.2))
  have hdiv := mem_zDivPos hnum hx13 hpos
  have heq : omegaFifteen x =
      ((135135 : ℤ) : ℝ) *
        ((((210 : ℤ) : ℝ) * x ^ 4 - x ^ 6 - ((4725 : ℤ) : ℝ) * x ^ 2 + ((10395 : ℤ) : ℝ)) * Real.sin x +
         (((1260 : ℤ) : ℝ) * x ^ 3 - ((21 : ℤ) : ℝ) * x ^ 5 - ((10395 : ℤ) : ℝ) * x) * Real.cos x) /
        x ^ 13 := by
    rw [omegaFifteen_of_ne_zero hx_ne]; norm_num; ring
  rw [heq]
  exact hdiv

private def zZFirst : ZInt := (105128354080 * 100000000, 105128354081 * 100000000)
private def zZSecond : ZInt := (142073924588 * 100000000, 142073924589 * 100000000)
private def zZFifth : ZInt := (242627680423 * 100000000, 242627680424 * 100000000)
private def zWZero : ZInt := (17808471254 * 10000, 17808471257 * 10000)
private def zWFirst : ZInt := (7062391 * 10000000000, 7062392 * 10000000000)
private def zWSecond : ZInt := (27484821 * 10000000000, 27484822 * 10000000000)
private def zWFifth : ZInt := (42936593 * 10000000000, 42936594 * 10000000000)

private lemma mem_zZFirst : zIn firstBesselRoot zZFirst :=
  ⟨by dsimp [zZFirst, zScale]; push_cast; linarith [firstBesselRoot_gt],
   by dsimp [zZFirst, zScale]; push_cast; linarith [firstBesselRoot_lt]⟩

private lemma mem_zZSecond : zIn secondBesselRoot zZSecond :=
  ⟨by dsimp [zZSecond, zScale]; push_cast; linarith [secondBesselRoot_gt],
   by dsimp [zZSecond, zScale]; push_cast; linarith [secondBesselRoot_lt]⟩

private lemma mem_zZFifth : zIn fifthBesselRoot zZFifth :=
  ⟨by dsimp [zZFifth, zScale]; push_cast; linarith [fifthBesselRoot_gt],
   by dsimp [zZFifth, zScale]; push_cast; linarith [fifthBesselRoot_lt]⟩

private lemma mem_zWZero : zIn wZeroAtom zWZero :=
  ⟨by dsimp [zWZero, zScale, wZeroAtom]; push_cast; linarith [besselDualOpt_gt_tight],
   by dsimp [zWZero, zScale, wZeroAtom]; push_cast; linarith [besselDualOpt_lt_tight]⟩

private lemma mem_zWFirst : zIn wFirstAtom zWFirst :=
  ⟨by dsimp [zWFirst, zScale]; push_cast; linarith [wFirstAtom_bounds.1],
   by dsimp [zWFirst, zScale]; push_cast; linarith [wFirstAtom_bounds.2]⟩

private lemma mem_zWSecond : zIn wSecondAtom zWSecond :=
  ⟨by dsimp [zWSecond, zScale]; push_cast; linarith [wSecondAtom_bounds.1],
   by dsimp [zWSecond, zScale]; push_cast; linarith [wSecondAtom_bounds.2]⟩

private lemma mem_zWFifth : zIn wFifthAtom zWFifth :=
  ⟨by dsimp [zWFifth, zScale]; push_cast; linarith [wFifthAtom_bounds.1],
   by dsimp [zWFifth, zScale]; push_cast; linarith [wFifthAtom_bounds.2]⟩

def zDualSmooth (R : ZInt) : ZInt :=
  zAdd (zAdd (zAdd zWZero
    (zMul zWFirst (zOmegaThirteen (zMul zZFirst R))))
    (zMul zWSecond (zOmegaThirteen (zMul zZSecond R))))
    (zMul zWFifth (zOmegaThirteen (zMul zZFifth R)))

lemma mem_zDualSmooth {r : ℝ} {R : ZInt} (hr : zIn r R) :
    zIn (dualSmoothKernel r) (zDualSmooth R) := by
  unfold dualSmoothKernel zDualSmooth
  exact mem_zAdd (mem_zAdd (mem_zAdd mem_zWZero
    (mem_zMul mem_zWFirst (mem_zOmegaThirteen (mem_zMul mem_zZFirst hr))))
    (mem_zMul mem_zWSecond (mem_zOmegaThirteen (mem_zMul mem_zZSecond hr))))
    (mem_zMul mem_zWFifth (mem_zOmegaThirteen (mem_zMul mem_zZFifth hr)))

/-! ### Direct `ZInt` Monotonicity on `[0.43, 0.78]` (`140` Cells) -/

private def zDerivEarly (R : ZInt) : ZInt :=
  let t1 := zMul (zMul zWFirst (zPow zZFirst 2)) (zOmegaFifteenLarge (zMul zZFirst R))
  let t2 := zMul (zMul zWSecond (zPow zZSecond 2)) (zOmegaFifteenLarge (zMul zZSecond R))
  let t5 := zMul (zMul zWFifth (zPow zZFifth 2)) (zOmegaFifteenLarge (zMul zZFifth R))
  zAdd (zAdd t1 t2) t5

private lemma mem_zDerivEarly {r : ℝ} {R : ZInt} (hr : zIn r R)
    (hp1 : 0 < (zPow (zMul zZFirst R) 13).1)
    (hp2 : 0 < (zPow (zMul zZSecond R) 13).1)
    (hp5 : 0 < (zPow (zMul zZFifth R) 13).1) :
    zIn (wFirstAtom * firstBesselRoot ^ 2 * omegaFifteen (firstBesselRoot * r) +
      wSecondAtom * secondBesselRoot ^ 2 * omegaFifteen (secondBesselRoot * r) +
      wFifthAtom * fifthBesselRoot ^ 2 * omegaFifteen (fifthBesselRoot * r))
      (zDerivEarly R) := by
  unfold zDerivEarly
  exact mem_zAdd (mem_zAdd
    (mem_zMul (mem_zMul mem_zWFirst (mem_zPow mem_zZFirst 2))
      (mem_zOmegaFifteenLarge (mem_zMul mem_zZFirst hr) hp1))
    (mem_zMul (mem_zMul mem_zWSecond (mem_zPow mem_zZSecond 2))
      (mem_zOmegaFifteenLarge (mem_zMul mem_zZSecond hr) hp2)))
    (mem_zMul (mem_zMul mem_zWFifth (mem_zPow mem_zZFifth 2))
      (mem_zOmegaFifteenLarge (mem_zMul mem_zZFifth hr) hp5))

private def checkDerivEarlySlot (i : ℕ) : Bool :=
  let k : ℤ := 172 + (i : ℤ)
  let step : ℤ := zScale / 400
  let R : ZInt := (k * step, (k + 1) * step)
  decide (0 < (zPow (zMul zZFirst R) 13).1) &&
    decide (0 < (zPow (zMul zZSecond R) 13).1) &&
    decide (0 < (zPow (zMul zZFifth R) 13).1) &&
    decide (0 < (zDerivEarly R).1)

private theorem checkDerivEarlyChunkA_true :
    (List.range 20).all (fun j => checkDerivEarlySlot j) = true := by decide +kernel

private theorem checkDerivEarlyChunkB_true :
    (List.range 20).all (fun j => checkDerivEarlySlot (20 + j)) = true := by decide +kernel

private theorem checkDerivEarlyChunkC_true :
    (List.range 20).all (fun j => checkDerivEarlySlot (40 + j)) = true := by decide +kernel

private theorem checkDerivEarlyChunkD_true :
    (List.range 20).all (fun j => checkDerivEarlySlot (60 + j)) = true := by decide +kernel

private theorem checkDerivEarlyChunkE_true :
    (List.range 20).all (fun j => checkDerivEarlySlot (80 + j)) = true := by decide +kernel

private theorem checkDerivEarlyChunkF_true :
    (List.range 20).all (fun j => checkDerivEarlySlot (100 + j)) = true := by decide +kernel

private theorem checkDerivEarlyChunkG_true :
    (List.range 20).all (fun j => checkDerivEarlySlot (120 + j)) = true := by decide +kernel

private theorem checkDerivEarlySlot_true (i : ℕ) (hi : i < 140) :
    checkDerivEarlySlot i = true := by
  by_cases hA : i < 20
  · have h := checkDerivEarlyChunkA_true
    rw [List.all_eq_true] at h
    exact h i (List.mem_range.mpr hA)
  · by_cases hB : i < 40
    · have h := checkDerivEarlyChunkB_true
      rw [List.all_eq_true] at h
      have hj : i - 20 < 20 := by omega
      have heq : 20 + (i - 20) = i := by omega
      simpa [heq] using h (i - 20) (List.mem_range.mpr hj)
    · by_cases hC : i < 60
      · have h := checkDerivEarlyChunkC_true
        rw [List.all_eq_true] at h
        have hj : i - 40 < 20 := by omega
        have heq : 40 + (i - 40) = i := by omega
        simpa [heq] using h (i - 40) (List.mem_range.mpr hj)
      · by_cases hD : i < 80
        · have h := checkDerivEarlyChunkD_true
          rw [List.all_eq_true] at h
          have hj : i - 60 < 20 := by omega
          have heq : 60 + (i - 60) = i := by omega
          simpa [heq] using h (i - 60) (List.mem_range.mpr hj)
        · by_cases hE : i < 100
          · have h := checkDerivEarlyChunkE_true
            rw [List.all_eq_true] at h
            have hj : i - 80 < 20 := by omega
            have heq : 80 + (i - 80) = i := by omega
            simpa [heq] using h (i - 80) (List.mem_range.mpr hj)
          · by_cases hF : i < 120
            · have h := checkDerivEarlyChunkF_true
              rw [List.all_eq_true] at h
              have hj : i - 100 < 20 := by omega
              have heq : 100 + (i - 100) = i := by omega
              simpa [heq] using h (i - 100) (List.mem_range.mpr hj)
            · have h := checkDerivEarlyChunkG_true
              rw [List.all_eq_true] at h
              have hj : i - 120 < 20 := by omega
              have heq : 120 + (i - 120) = i := by omega
              simpa [heq] using h (i - 120) (List.mem_range.mpr hj)

theorem dualSmoothKernel_antitoneOn_middle :
    AntitoneOn dualSmoothKernel (Set.Icc ((43 : ℝ) / 100) ((78 : ℝ) / 100)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun r : ℝ => -(r / 13) *
      (wFirstAtom * firstBesselRoot ^ 2 * omegaFifteen (firstBesselRoot * r) +
        wSecondAtom * secondBesselRoot ^ 2 * omegaFifteen (secondBesselRoot * r) +
        wFifthAtom * fifthBesselRoot ^ 2 * omegaFifteen (fifthBesselRoot * r)))
    (convex_Icc _ _) continuous_dualSmoothKernel.continuousOn ?_ ?_
  · intro r hr
    have hr_mem : r ∈ Set.Ioo ((43 : ℝ) / 100) ((78 : ℝ) / 100) := by simpa [interior_Icc] using hr
    have hr_pos : 0 < r := by linarith [hr_mem.1]
    exact (hasDerivAt_dualSmoothKernel hr_pos.ne').hasDerivWithinAt
  · intro r hr
    have hr_mem : r ∈ Set.Ioo ((43 : ℝ) / 100) ((78 : ℝ) / 100) := by simpa [interior_Icc] using hr
    have hr_pos : 0 < r := by linarith [hr_mem.1]
    let i : ℕ := Nat.floor ((r - 43 / 100) * 400)
    have hi_nn : 0 ≤ (r - 43 / 100) * 400 := by linarith [hr_mem.1]
    have hi_lt : i < 140 := by
      have h1 : (i : ℝ) ≤ (r - 43 / 100) * 400 := Nat.floor_le hi_nn
      have h2 : (i : ℝ) < 140 := by linarith [hr_mem.2]
      exact_mod_cast h2
    let R : ZInt := ((172 + (i : ℤ)) * (zScale / 400), (172 + (i : ℤ) + 1) * (zScale / 400))
    have hR_in : zIn r R := by
      have hfl : (i : ℝ) ≤ (r - 43 / 100) * 400 := Nat.floor_le hi_nn
      have hlt : (r - 43 / 100) * 400 < (i : ℝ) + 1 := Nat.lt_floor_add_one ((r - 43 / 100) * 400)
      dsimp only [zIn, zScale, R]
      push_cast
      exact ⟨by linarith only [hfl], by linarith only [hlt]⟩
    have hchk := checkDerivEarlySlot_true i hi_lt
    unfold checkDerivEarlySlot at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨hp1, hp2⟩, hp5⟩, hval⟩ := hchk
    have hmem := mem_zDerivEarly hR_in hp1 hp2 hp5
    have hpos_sum : 0 < wFirstAtom * firstBesselRoot ^ 2 * omegaFifteen (firstBesselRoot * r) +
        wSecondAtom * secondBesselRoot ^ 2 * omegaFifteen (secondBesselRoot * r) +
        wFifthAtom * fifthBesselRoot ^ 2 * omegaFifteen (fifthBesselRoot * r) := by
      have h0 : (0 : ℝ) < ((zDerivEarly R).1 : ℝ) := by exact_mod_cast hval
      have hS := zScale_real_pos
      exact pos_of_mul_pos_left (lt_of_lt_of_le h0 hmem.1) hS.le
    nlinarith only [hr_pos, hpos_sum]

/-! ### Exact Radical-Free Derivative Factorization on `[0.78, 0.90]` & `[1.10, 1.35]` -/

private def derivPolyC (z d : ℝ) : ℝ :=
  (d ^ 1 * (-(21 * z ^ 11 + 630 * z ^ 9 + 18900 * z ^ 7 + 496125 * z ^ 5 + 9823275 * z ^ 3 + 108056025 * z ^ 1)) +
    d ^ 2 * (-(105 * z ^ 11 + 2520 * z ^ 9 + 56700 * z ^ 7 + 992250 * z ^ 5 + 9823275 * z ^ 3)) +
    d ^ 3 * (-(210 * z ^ 11 + 2520 * z ^ 9 + 9450 * z ^ 7) + (595350 * z ^ 5 + 13097700 * z ^ 3)) +
    d ^ 4 * ((1260 * z ^ 9 - 210 * z ^ 11) + (75600 * z ^ 7 + 1091475 * z ^ 5)) +
    d ^ 5 * ((3150 * z ^ 9 - 105 * z ^ 11 + 36855 * z ^ 7) - 218295 * z ^ 5) +
    d ^ 6 * (1260 * z ^ 9 - 21 * z ^ 11 - 10395 * z ^ 7)) / 10000000000000

private def derivPolyS (z d : ℝ) : ℝ :=
  ((z ^ 12 + 21 * z ^ 10 + 630 * z ^ 8 + 18900 * z ^ 6 + 496125 * z ^ 4 + 9823275 * z ^ 2 + 108056025) +
    d ^ 1 * (6 * z ^ 12 + 105 * z ^ 10 + 2520 * z ^ 8 + 56700 * z ^ 6 + 992250 * z ^ 4 + 9823275 * z ^ 2) +
    d ^ 2 * (15 * z ^ 12 - (3780 * z ^ 8 + 155925 * z ^ 6 + 3869775 * z ^ 4 + 49116375 * z ^ 2)) +
    d ^ 3 * (20 * z ^ 12 - (630 * z ^ 10 + 20160 * z ^ 8 + 406350 * z ^ 6 + 4365900 * z ^ 4)) +
    d ^ 4 * (15 * z ^ 12 - (1155 * z ^ 10 + 17325 * z ^ 8 + 56700 * z ^ 6) + 2182950 * z ^ 4) +
    d ^ 5 * ((6 * z ^ 12 - 819 * z ^ 10) + (1890 * z ^ 8 + 155925 * z ^ 6)) +
    d ^ 6 * (z ^ 12 - 210 * z ^ 10 + 4725 * z ^ 8 - 10395 * z ^ 6)) / 10000000000000

private def derivScaled (d : ℝ) : ℝ :=
  (-(((fifthBesselRoot ^ 2 - secondBesselRoot ^ 2) / 100) *
    ((secondBesselRoot / 20) ^ 13 * (fifthBesselRoot / 20) ^ 13 *
      (derivPolyC firstBesselRoot d * Real.cos (firstBesselRoot * d) +
       derivPolyS firstBesselRoot d * Real.sin (firstBesselRoot * d))))) +
  (((fifthBesselRoot ^ 2 - firstBesselRoot ^ 2) / 100) *
    ((firstBesselRoot / 20) ^ 13 * (fifthBesselRoot / 20) ^ 13 *
      (derivPolyC secondBesselRoot d * Real.cos (secondBesselRoot * d) +
       derivPolyS secondBesselRoot d * Real.sin (secondBesselRoot * d)))) +
  (-(((secondBesselRoot ^ 2 - firstBesselRoot ^ 2) / 100) *
    ((firstBesselRoot / 20) ^ 13 * (secondBesselRoot / 20) ^ 13 *
      (derivPolyC fifthBesselRoot d * Real.cos (fifthBesselRoot * d) +
       derivPolyS fifthBesselRoot d * Real.sin (fifthBesselRoot * d)))))

private lemma derivPoly_identities (z d : ℝ) :
    (besselSextic (z * (1 + d)) * (-besselQuintic z) +
      besselQuintic (z * (1 + d)) * besselSextic z) =
      10000000000000 * derivPolyC z d ∧
    (besselSextic (z * (1 + d)) * besselSextic z +
      besselQuintic (z * (1 + d)) * besselQuintic z) =
      10000000000000 * derivPolyS z d := by
  unfold derivPolyC derivPolyS besselSextic besselQuintic
  constructor <;> ring

private lemma omegaFifteen_shifted_at_root {z d R eps : ℝ}
    (hz : z ≠ 0) (hR : R ≠ 0) (hr : 1 + d ≠ 0)
    (hcos : Real.cos z = eps * besselSextic z / R)
    (hsin : Real.sin z = -eps * besselQuintic z / R) :
    omegaFifteen (z * (1 + d)) =
      (135135 * 10000000000000 * eps / (z ^ 13 * (1 + d) ^ 13 * R)) *
        (derivPolyC z d * Real.cos (z * d) + derivPolyS z d * Real.sin (z * d)) := by
  rw [omegaFifteen_eq_omegaFifteenNum (mul_ne_zero hz hr)]
  unfold omegaFifteenNum
  have hsa : Real.sin (z * (1 + d)) =
      Real.sin z * Real.cos (z * d) + Real.cos z * Real.sin (z * d) := by
    rw [show z * (1 + d) = z + z * d by ring, Real.sin_add]
  have hca : Real.cos (z * (1 + d)) =
      Real.cos z * Real.cos (z * d) - Real.sin z * Real.sin (z * d) := by
    rw [show z * (1 + d) = z + z * d by ring, Real.cos_add]
  rw [hsa, hca, hcos, hsin]
  have hp := derivPoly_identities z d
  have hnum :
      besselSextic (z * (1 + d)) *
        (-eps * besselQuintic z / R * Real.cos (z * d) +
         eps * besselSextic z / R * Real.sin (z * d)) +
      besselQuintic (z * (1 + d)) *
        (eps * besselSextic z / R * Real.cos (z * d) -
         -eps * besselQuintic z / R * Real.sin (z * d)) =
      (10000000000000 * eps / R) *
        (derivPolyC z d * Real.cos (z * d) + derivPolyS z d * Real.sin (z * d)) := by
    field_simp [hR]
    linear_combination
      eps * Real.cos (z * d) * hp.1 + eps * Real.sin (z * d) * hp.2
  rw [hnum, mul_pow]
  field_simp [hz, hr, hR]

private lemma dualSmoothKernel_deriv_factor {d : ℝ} (hr : 0 < 1 + d) :
    wFirstAtom * firstBesselRoot ^ 2 * omegaFifteen (firstBesselRoot * (1 + d)) +
      wSecondAtom * secondBesselRoot ^ 2 * omegaFifteen (secondBesselRoot * (1 + d)) +
      wFifthAtom * fifthBesselRoot ^ 2 * omegaFifteen (fifthBesselRoot * (1 + d)) =
    (13 * besselDualOpt * 10 ^ 15 * 20 ^ 26 /
      ((secondBesselRoot ^ 2 - firstBesselRoot ^ 2) *
        (fifthBesselRoot ^ 2 - firstBesselRoot ^ 2) *
        (fifthBesselRoot ^ 2 - secondBesselRoot ^ 2) *
        (1 + d) ^ 13 *
        firstBesselRoot ^ 11 * secondBesselRoot ^ 11 * fifthBesselRoot ^ 11)) *
      derivScaled d := by
  have hz1 : firstBesselRoot ≠ 0 := firstBesselRoot_pos.ne'
  have hz2 : secondBesselRoot ≠ 0 := secondBesselRoot_pos.ne'
  have hz5 : fifthBesselRoot ≠ 0 := fifthBesselRoot_pos.ne'
  have hR1 : Real.sqrt (besselRadicand firstBesselRoot) ≠ 0 :=
    (Real.sqrt_pos.mpr (besselRadicand_pos _)).ne'
  have hR2 : Real.sqrt (besselRadicand secondBesselRoot) ≠ 0 :=
    (Real.sqrt_pos.mpr (besselRadicand_pos _)).ne'
  have hR5 : Real.sqrt (besselRadicand fifthBesselRoot) ≠ 0 :=
    (Real.sqrt_pos.mpr (besselRadicand_pos _)).ne'
  have hd21 : secondBesselRoot ^ 2 - firstBesselRoot ^ 2 ≠ 0 :=
    secondBesselRoot_sq_sub_first_pos.ne'
  have hd51 : fifthBesselRoot ^ 2 - firstBesselRoot ^ 2 ≠ 0 :=
    fifthBesselRoot_sq_sub_first_pos.ne'
  have hd52 : fifthBesselRoot ^ 2 - secondBesselRoot ^ 2 ≠ 0 :=
    fifthBesselRoot_sq_sub_second_pos.ne'
  have hp13 : (1 + d) ^ 13 ≠ 0 := pow_ne_zero 13 hr.ne'
  have ho1 := omegaFifteen_shifted_at_root (z := firstBesselRoot) (d := d)
    (R := Real.sqrt (besselRadicand firstBesselRoot)) (eps := -1)
    hz1 hR1 hr.ne' (by simpa using cos_firstBesselRoot) (by simpa using sin_firstBesselRoot)
  have ho2 := omegaFifteen_shifted_at_root (z := secondBesselRoot) (d := d)
    (R := Real.sqrt (besselRadicand secondBesselRoot)) (eps := 1)
    hz2 hR2 hr.ne' (by simpa using cos_secondBesselRoot) (by simpa using sin_secondBesselRoot)
  have ho5 := omegaFifteen_shifted_at_root (z := fifthBesselRoot) (d := d)
    (R := Real.sqrt (besselRadicand fifthBesselRoot)) (eps := -1)
    hz5 hR5 hr.ne' (by simpa using cos_fifthBesselRoot) (by simpa using sin_fifthBesselRoot)
  rw [ho1, ho2, ho5]
  unfold wFirstAtom wSecondAtom wFifthAtom lagrangeCoeffFirst lagrangeCoeffSecond
    lagrangeCoeffFifth derivScaled
  generalize (derivPolyC firstBesselRoot d * Real.cos (firstBesselRoot * d) +
    derivPolyS firstBesselRoot d * Real.sin (firstBesselRoot * d)) = e1
  generalize (derivPolyC secondBesselRoot d * Real.cos (secondBesselRoot * d) +
    derivPolyS secondBesselRoot d * Real.sin (secondBesselRoot * d)) = e2
  generalize (derivPolyC fifthBesselRoot d * Real.cos (fifthBesselRoot * d) +
    derivPolyS fifthBesselRoot d * Real.sin (fifthBesselRoot * d)) = e5
  generalize (1 + d) ^ 13 = p13 at hp13 ⊢
  field_simp [hz1, hz2, hz5, hR1, hR2, hR5, hd21, hd51, hd52, hp13]
  ring

private structure ZDerivCoeffs where
  cOne : ZInt
  cTwo : ZInt
  cThree : ZInt
  cFour : ZInt
  cFive : ZInt
  cSix : ZInt
  sZero : ZInt
  sOne : ZInt
  sTwo : ZInt
  sThree : ZInt
  sFour : ZInt
  sFive : ZInt
  sSix : ZInt
  deriving DecidableEq

private def zMakeCoeffs (Z : ZInt) : ZDerivCoeffs :=
  let ZP1 := zPow Z 1; let ZP2 := zPow Z 2; let ZP3 := zPow Z 3; let ZP4 := zPow Z 4
  let ZP5 := zPow Z 5; let ZP6 := zPow Z 6; let ZP7 := zPow Z 7; let ZP8 := zPow Z 8
  let ZP9 := zPow Z 9; let ZP10 := zPow Z 10; let ZP11 := zPow Z 11; let ZP12 := zPow Z 12
  { cOne := zNeg (zAdd (zAdd (zAdd (zMul (zConst 21 1) ZP11) (zMul (zConst 630 1) ZP9))
      (zAdd (zMul (zConst 18900 1) ZP7) (zMul (zConst 496125 1) ZP5)))
      (zAdd (zMul (zConst 9823275 1) ZP3) (zMul (zConst 108056025 1) ZP1)))
    cTwo := zNeg (zAdd (zAdd (zMul (zConst 105 1) ZP11) (zMul (zConst 2520 1) ZP9))
      (zAdd (zMul (zConst 56700 1) ZP7)
        (zAdd (zMul (zConst 992250 1) ZP5) (zMul (zConst 9823275 1) ZP3))))
    cThree := zAdd (zNeg (zAdd (zAdd (zMul (zConst 210 1) ZP11) (zMul (zConst 2520 1) ZP9))
      (zMul (zConst 9450 1) ZP7)))
      (zAdd (zMul (zConst 595350 1) ZP5) (zMul (zConst 13097700 1) ZP3))
    cFour := zAdd (zSub (zMul (zConst 1260 1) ZP9) (zMul (zConst 210 1) ZP11))
      (zAdd (zMul (zConst 75600 1) ZP7) (zMul (zConst 1091475 1) ZP5))
    cFive := zSub (zAdd (zSub (zMul (zConst 3150 1) ZP9) (zMul (zConst 105 1) ZP11))
      (zMul (zConst 36855 1) ZP7)) (zMul (zConst 218295 1) ZP5)
    cSix := zSub (zSub (zMul (zConst 1260 1) ZP9) (zMul (zConst 21 1) ZP11))
      (zMul (zConst 10395 1) ZP7)
    sZero := zAdd (zAdd (zAdd ZP12 (zMul (zConst 21 1) ZP10))
      (zAdd (zMul (zConst 630 1) ZP8) (zMul (zConst 18900 1) ZP6)))
      (zAdd (zAdd (zMul (zConst 496125 1) ZP4) (zMul (zConst 9823275 1) ZP2))
        (zConst 108056025 1))
    sOne := zAdd (zAdd (zAdd (zMul (zConst 6 1) ZP12) (zMul (zConst 105 1) ZP10))
      (zAdd (zMul (zConst 2520 1) ZP8) (zMul (zConst 56700 1) ZP6)))
      (zAdd (zMul (zConst 992250 1) ZP4) (zMul (zConst 9823275 1) ZP2))
    sTwo := zSub (zMul (zConst 15 1) ZP12)
      (zAdd (zAdd (zMul (zConst 3780 1) ZP8) (zMul (zConst 155925 1) ZP6))
        (zAdd (zMul (zConst 3869775 1) ZP4) (zMul (zConst 49116375 1) ZP2)))
    sThree := zSub (zMul (zConst 20 1) ZP12)
      (zAdd (zAdd (zMul (zConst 630 1) ZP10) (zMul (zConst 20160 1) ZP8))
        (zAdd (zMul (zConst 406350 1) ZP6) (zMul (zConst 4365900 1) ZP4)))
    sFour := zAdd (zSub (zMul (zConst 15 1) ZP12)
      (zAdd (zAdd (zMul (zConst 1155 1) ZP10) (zMul (zConst 17325 1) ZP8))
        (zMul (zConst 56700 1) ZP6)))
      (zMul (zConst 2182950 1) ZP4)
    sFive := zAdd (zSub (zMul (zConst 6 1) ZP12) (zMul (zConst 819 1) ZP10))
      (zAdd (zMul (zConst 1890 1) ZP8) (zMul (zConst 155925 1) ZP6))
    sSix := zSub (zAdd (zSub ZP12 (zMul (zConst 210 1) ZP10))
      (zMul (zConst 4725 1) ZP8)) (zMul (zConst 10395 1) ZP6) }

private def zEvalWithCoeffs (K : ZDerivCoeffs) (D : ZInt) : ZInt × ZInt :=
  let DP1 := zPow D 1; let DP2 := zPow D 2; let DP3 := zPow D 3
  let DP4 := zPow D 4; let DP5 := zPow D 5; let DP6 := zPow D 6
  let Cval := zDivInt (zAdd (zAdd (zAdd (zMul DP1 K.cOne) (zMul DP2 K.cTwo))
    (zAdd (zMul DP3 K.cThree) (zMul DP4 K.cFour)))
    (zAdd (zMul DP5 K.cFive) (zMul DP6 K.cSix))) 10000000000000
  let Sval := zDivInt (zAdd K.sZero (zAdd (zAdd (zAdd (zMul DP1 K.sOne) (zMul DP2 K.sTwo))
    (zAdd (zMul DP3 K.sThree) (zMul DP4 K.sFour)))
    (zAdd (zMul DP5 K.sFive) (zMul DP6 K.sSix)))) 10000000000000
  (Cval, Sval)

private def zEvalCS (Z D : ZInt) : ZInt × ZInt :=
  zEvalWithCoeffs (zMakeCoeffs Z) D

private lemma mem_zEvalCS {z d : ℝ} {Z D : ZInt} (hz : zIn z Z) (hd : zIn d D) :
    zIn (derivPolyC z d) (zEvalCS Z D).1 ∧ zIn (derivPolyS z d) (zEvalCS Z D).2 := by
  have hc : ∀ n : ℤ, zIn (n : ℝ) (zConst n 1) := fun n => by
    simpa using mem_zConst n (by decide : (0 : ℤ) < 1)
  have hcongr : ∀ {x y : ℝ} {I : ZInt}, x = y → zIn y I → zIn x I := fun h hy => h ▸ hy
  constructor
  · dsimp only [zEvalCS, zEvalWithCoeffs, zMakeCoeffs]
    refine hcongr ?_ (mem_zDivInt
      (mem_zAdd
        (mem_zAdd
          (mem_zAdd
            (mem_zMul (mem_zPow hd 1)
              (mem_zNeg (mem_zAdd
                (mem_zAdd
                  (mem_zAdd (mem_zMul (hc 21) (mem_zPow hz 11)) (mem_zMul (hc 630) (mem_zPow hz 9)))
                  (mem_zAdd (mem_zMul (hc 18900) (mem_zPow hz 7)) (mem_zMul (hc 496125) (mem_zPow hz 5))))
                (mem_zAdd (mem_zMul (hc 9823275) (mem_zPow hz 3)) (mem_zMul (hc 108056025) (mem_zPow hz 1))))))
            (mem_zMul (mem_zPow hd 2)
              (mem_zNeg (mem_zAdd
                (mem_zAdd (mem_zMul (hc 105) (mem_zPow hz 11)) (mem_zMul (hc 2520) (mem_zPow hz 9)))
                (mem_zAdd (mem_zMul (hc 56700) (mem_zPow hz 7))
                  (mem_zAdd (mem_zMul (hc 992250) (mem_zPow hz 5)) (mem_zMul (hc 9823275) (mem_zPow hz 3))))))))
          (mem_zAdd
            (mem_zMul (mem_zPow hd 3)
              (mem_zAdd
                (mem_zNeg (mem_zAdd
                  (mem_zAdd (mem_zMul (hc 210) (mem_zPow hz 11)) (mem_zMul (hc 2520) (mem_zPow hz 9)))
                  (mem_zMul (hc 9450) (mem_zPow hz 7))))
                (mem_zAdd (mem_zMul (hc 595350) (mem_zPow hz 5)) (mem_zMul (hc 13097700) (mem_zPow hz 3)))))
            (mem_zMul (mem_zPow hd 4)
              (mem_zAdd
                (mem_zSub (mem_zMul (hc 1260) (mem_zPow hz 9)) (mem_zMul (hc 210) (mem_zPow hz 11)))
                (mem_zAdd (mem_zMul (hc 75600) (mem_zPow hz 7)) (mem_zMul (hc 1091475) (mem_zPow hz 5)))))))
        (mem_zAdd
          (mem_zMul (mem_zPow hd 5)
            (mem_zSub
              (mem_zAdd
                (mem_zSub (mem_zMul (hc 3150) (mem_zPow hz 9)) (mem_zMul (hc 105) (mem_zPow hz 11)))
                (mem_zMul (hc 36855) (mem_zPow hz 7)))
              (mem_zMul (hc 218295) (mem_zPow hz 5))))
          (mem_zMul (mem_zPow hd 6)
            (mem_zSub
              (mem_zSub (mem_zMul (hc 1260) (mem_zPow hz 9)) (mem_zMul (hc 21) (mem_zPow hz 11)))
              (mem_zMul (hc 10395) (mem_zPow hz 7))))))
      (by decide : (0 : ℤ) < 10000000000000))
    unfold derivPolyC; norm_num; ring
  · dsimp only [zEvalCS, zEvalWithCoeffs, zMakeCoeffs]
    refine hcongr ?_ (mem_zDivInt
      (mem_zAdd
        (mem_zAdd
          (mem_zAdd
            (mem_zAdd (mem_zPow hz 12) (mem_zMul (hc 21) (mem_zPow hz 10)))
            (mem_zAdd (mem_zMul (hc 630) (mem_zPow hz 8)) (mem_zMul (hc 18900) (mem_zPow hz 6))))
          (mem_zAdd
            (mem_zAdd (mem_zMul (hc 496125) (mem_zPow hz 4)) (mem_zMul (hc 9823275) (mem_zPow hz 2)))
            (hc 108056025)))
        (mem_zAdd
          (mem_zAdd
            (mem_zAdd
              (mem_zMul (mem_zPow hd 1)
                (mem_zAdd
                  (mem_zAdd
                    (mem_zAdd (mem_zMul (hc 6) (mem_zPow hz 12)) (mem_zMul (hc 105) (mem_zPow hz 10)))
                    (mem_zAdd (mem_zMul (hc 2520) (mem_zPow hz 8)) (mem_zMul (hc 56700) (mem_zPow hz 6))))
                  (mem_zAdd (mem_zMul (hc 992250) (mem_zPow hz 4)) (mem_zMul (hc 9823275) (mem_zPow hz 2)))))
              (mem_zMul (mem_zPow hd 2)
                (mem_zSub (mem_zMul (hc 15) (mem_zPow hz 12))
                  (mem_zAdd
                    (mem_zAdd (mem_zMul (hc 3780) (mem_zPow hz 8)) (mem_zMul (hc 155925) (mem_zPow hz 6)))
                    (mem_zAdd (mem_zMul (hc 3869775) (mem_zPow hz 4)) (mem_zMul (hc 49116375) (mem_zPow hz 2)))))))
            (mem_zAdd
              (mem_zMul (mem_zPow hd 3)
                (mem_zSub (mem_zMul (hc 20) (mem_zPow hz 12))
                  (mem_zAdd
                    (mem_zAdd (mem_zMul (hc 630) (mem_zPow hz 10)) (mem_zMul (hc 20160) (mem_zPow hz 8)))
                    (mem_zAdd (mem_zMul (hc 406350) (mem_zPow hz 6)) (mem_zMul (hc 4365900) (mem_zPow hz 4))))))
              (mem_zMul (mem_zPow hd 4)
                (mem_zAdd
                  (mem_zSub (mem_zMul (hc 15) (mem_zPow hz 12))
                    (mem_zAdd
                      (mem_zAdd (mem_zMul (hc 1155) (mem_zPow hz 10)) (mem_zMul (hc 17325) (mem_zPow hz 8)))
                      (mem_zMul (hc 56700) (mem_zPow hz 6))))
                  (mem_zMul (hc 2182950) (mem_zPow hz 4))))))
          (mem_zAdd
            (mem_zMul (mem_zPow hd 5)
              (mem_zAdd
                (mem_zSub (mem_zMul (hc 6) (mem_zPow hz 12)) (mem_zMul (hc 819) (mem_zPow hz 10)))
                (mem_zAdd (mem_zMul (hc 1890) (mem_zPow hz 8)) (mem_zMul (hc 155925) (mem_zPow hz 6)))))
            (mem_zMul (mem_zPow hd 6)
              (mem_zSub
                (mem_zAdd (mem_zSub (mem_zPow hz 12) (mem_zMul (hc 210) (mem_zPow hz 10)))
                  (mem_zMul (hc 4725) (mem_zPow hz 8)))
                (mem_zMul (hc 10395) (mem_zPow hz 6)))))))
      (by decide : (0 : ℤ) < 10000000000000))
    unfold derivPolyS; norm_num; ring

private def zDerivStep
    (d52 d51 d21 u25 u15 u12 : ZInt) (k1 k2 k5 : ZDerivCoeffs) (D : ZInt) : ZInt :=
  let cs1 := zEvalWithCoeffs k1 D
  let cs2 := zEvalWithCoeffs k2 D
  let cs5 := zEvalWithCoeffs k5 D
  let sc1 := zSinCosEight (zMul zZFirst D)
  let sc2 := zSinCosEight (zMul zZSecond D)
  let sc5 := zSinCosEight (zMul zZFifth D)
  let e1 := zAdd (zMul cs1.1 sc1.2) (zMul cs1.2 sc1.1)
  let e2 := zAdd (zMul cs2.1 sc2.2) (zMul cs2.2 sc2.1)
  let e5 := zAdd (zMul cs5.1 sc5.2) (zMul cs5.2 sc5.1)
  let t1 := zNeg (zMul d52 (zMul u25 e1))
  let t2 := zMul d51 (zMul u15 e2)
  let t5 := zNeg (zMul d21 (zMul u12 e5))
  zAdd (zAdd t1 t2) t5

private def zDerivScaled (D : ZInt) : ZInt :=
  let u1 := zPow (zDivInt zZFirst 20) 13
  let u2 := zPow (zDivInt zZSecond 20) 13
  let u5 := zPow (zDivInt zZFifth 20) 13
  let d52 := zDivInt (zSub (zPow zZFifth 2) (zPow zZSecond 2)) 100
  let d51 := zDivInt (zSub (zPow zZFifth 2) (zPow zZFirst 2)) 100
  let d21 := zDivInt (zSub (zPow zZSecond 2) (zPow zZFirst 2)) 100
  zDerivStep d52 d51 d21 (zMul u2 u5) (zMul u1 u5) (zMul u1 u2)
    (zMakeCoeffs zZFirst) (zMakeCoeffs zZSecond) (zMakeCoeffs zZFifth) D

private lemma mem_zDerivScaled {d : ℝ} {D : ZInt} (hd : zIn d D) :
    zIn (derivScaled d) (zDerivScaled D) := by
  unfold derivScaled zDerivScaled zDerivStep
  have hu1 : zIn ((firstBesselRoot / 20) ^ 13) (zPow (zDivInt zZFirst 20) 13) :=
    mem_zPow (by simpa using mem_zDivInt mem_zZFirst (by decide : (0 : ℤ) < 20)) 13
  have hu2 : zIn ((secondBesselRoot / 20) ^ 13) (zPow (zDivInt zZSecond 20) 13) :=
    mem_zPow (by simpa using mem_zDivInt mem_zZSecond (by decide : (0 : ℤ) < 20)) 13
  have hu5 : zIn ((fifthBesselRoot / 20) ^ 13) (zPow (zDivInt zZFifth 20) 13) :=
    mem_zPow (by simpa using mem_zDivInt mem_zZFifth (by decide : (0 : ℤ) < 20)) 13
  have hd52 : zIn ((fifthBesselRoot ^ 2 - secondBesselRoot ^ 2) / 100)
      (zDivInt (zSub (zPow zZFifth 2) (zPow zZSecond 2)) 100) := by
    simpa using mem_zDivInt (mem_zSub (mem_zPow mem_zZFifth 2) (mem_zPow mem_zZSecond 2))
      (by decide : (0 : ℤ) < 100)
  have hd51 : zIn ((fifthBesselRoot ^ 2 - firstBesselRoot ^ 2) / 100)
      (zDivInt (zSub (zPow zZFifth 2) (zPow zZFirst 2)) 100) := by
    simpa using mem_zDivInt (mem_zSub (mem_zPow mem_zZFifth 2) (mem_zPow mem_zZFirst 2))
      (by decide : (0 : ℤ) < 100)
  have hd21 : zIn ((secondBesselRoot ^ 2 - firstBesselRoot ^ 2) / 100)
      (zDivInt (zSub (zPow zZSecond 2) (zPow zZFirst 2)) 100) := by
    simpa using mem_zDivInt (mem_zSub (mem_zPow mem_zZSecond 2) (mem_zPow mem_zZFirst 2))
      (by decide : (0 : ℤ) < 100)
  have hcs1 := mem_zEvalCS mem_zZFirst hd
  have hcs2 := mem_zEvalCS mem_zZSecond hd
  have hcs5 := mem_zEvalCS mem_zZFifth hd
  have hsc1 := mem_zSinCosEight (mem_zMul mem_zZFirst hd)
  have hsc2 := mem_zSinCosEight (mem_zMul mem_zZSecond hd)
  have hsc5 := mem_zSinCosEight (mem_zMul mem_zZFifth hd)
  exact mem_zAdd (mem_zAdd
    (mem_zNeg (mem_zMul hd52 (mem_zMul (mem_zMul hu2 hu5)
      (mem_zAdd (mem_zMul hcs1.1 hsc1.2) (mem_zMul hcs1.2 hsc1.1)))))
    (mem_zMul hd51 (mem_zMul (mem_zMul hu1 hu5)
      (mem_zAdd (mem_zMul hcs2.1 hsc2.2) (mem_zMul hcs2.2 hsc2.1)))))
    (mem_zNeg (mem_zMul hd21 (mem_zMul (mem_zMul hu1 hu2)
      (mem_zAdd (mem_zMul hcs5.1 hsc5.2) (mem_zMul hcs5.2 hsc5.1)))))

private def zLitDiffFifthSecond : ZInt := (3868319125932455863, 3868319126009396186)
private def zLitDiffFifthFirst : ZInt := (4781622047566530810, 4781622047636082018)
private def zLitDiffSecondFirst : ZInt := (913302921605660161, 913302921655100618)
private def zLitProdSecondFifth : ZInt := (144587756960688087, 144587756981665176)
private def zLitProdFirstFifth : ZInt := (2882722645262019, 2882722645772979)
private def zLitProdFirstSecond : ZInt := (2743249218339, 2743249218930)

private def zLitCoeffsFirst : ZDerivCoeffs :=
  { cOne := (-4972930133347421997394180647732, -4972930132860701435313210051759)
    cTwo := (-23097600727794929356263611653215, -23097600725492087601486592752105)
    cThree := (-40398067076604140269093334400150, -40398067072443765189291047993550)
    cFour := (-33213708860762801748850182315690, -33213708856706510239974611224725)
    cFive := (-12765807472245390247249610728095, -12765807469881759394245918537015)
    cSix := (-1811545723284036022575373665507, -1811545722724124435603974052214)
    sZero := (2295411796561251371967598786081, 2295411796811066975916795705269)
    sOne := (13131351632144565139534868940867, 13131351633590821231916652093363)
    sTwo := (26508513810562433137697388777780, 26508513813739526157076191246195)
    sThree := (22449694110234010946946538068710, 22449694115644724735174311314040)
    sFour := (5655970140903830055750398839575, 5655970146037767422093339001675)
    sFive := (-2077886564793214937638214043342, -2077886562227054238830210010483)
    sSix := (-949425746655606993032520674498, -949425746063762805652167787117) }

private def zLitCoeffsSecond : ZDerivCoeffs :=
  { cOne := (-117355327122689505608717564852883, -117355327113888490057608507433698)
    cTwo := (-566519746264738432412386126417410, -566519746221924952470645795222570)
    cThree := (-1059873138564052782741106301392650, -1059873138482817882590092504797060)
    cFour := (-960536094787343095768412022722190, -960536094707600536783081796725395)
    cFive := (-421387417031096533080037054302390, -421387416987472424281044791555205)
    cSix := (-71469705796677591964023894447723, -71469705786995015901283546910883)
    sZero := (75895320528381637548587710460084, 75895320534655638436827971807895)
    sOne := (445685964479385249667232517692061, 445685964516394091470226235019365)
    sTwo := (1006802597438032930414640567742360, 1006802597524135096950062832689985)
    sThree := (1104619259497409344663884529081660, 1104619259628551715714947469784980)
    sFour := (598376911430481242302351282242990, 598376911545053245058982793898760)
    sFive := (135803223742346594371194098433951, 135803223796169282337083464438653)
    sSix := (5027263991920405083074873262656, 5027264003031129343441190537970) }

private def zLitCoeffsFifth : ZDerivCoeffs :=
  { cOne := (-37955181473339264539698204661625316, -37955181471635274290715366650891931)
    cTwo := (-187740010050952207368275488643573880, -187740010042506012527181398990503425)
    cThree := (-367600501961367560867744220347622810, -367600501944762631619354647126582830)
    cFour := (-356161292448950957830014307084197750, -356161292432472685504354889966069460)
    cFive := (-170748914742216818889581774077131555, -170748914733705500305777600764177315)
    cSix := (-32401644667842823603742669079833631, -32401644666072042085952519555211921)
    sZero := (43182621119400365335437884746062323, 43182621121522526149561357320610889)
    sOne := (257447477896746301631708419178908185, 257447477909412789279885861921404241)
    sTwo := (623787103330772615819036531304648915, 623787103361664057381456411509824020)
    sThree := (785320775013524892402689788832046040, 785320775056610057797683813808540090)
    sFour := (540527292689355036191414910230459160, 540527292723665067858440839199377050)
    sFive := (192067310544909420530463848174769978, 192067310559654377753597813101093509)
    sSix := (27337153365325084110818383268367125, 27337153368014126968465931503048436) }

private def zDerivFast (D : ZInt) : ZInt :=
  zDerivStep zLitDiffFifthSecond zLitDiffFifthFirst zLitDiffSecondFirst
    zLitProdSecondFifth zLitProdFirstFifth zLitProdFirstSecond
    zLitCoeffsFirst zLitCoeffsSecond zLitCoeffsFifth D

private def checkDerivNegSlice (start count : ℕ) : Bool :=
  (List.range count).all fun j =>
    let idx : ℕ := start + j
    0 < (zDerivFast (((-440 + (idx : ℤ)) * (zScale / 2000),
      (-440 + (idx : ℤ) + 1) * (zScale / 2000)))).1

private def checkDerivPosSlice (start count : ℕ) : Bool :=
  (List.range count).all fun j =>
    let idx : ℕ := start + j
    (zDerivFast (((100 + (idx : ℤ)) * (zScale / 1000),
      (100 + (idx : ℤ) + 1) * (zScale / 1000)))).2 < 0

set_option maxHeartbeats 1600000 in
private theorem checkDerivGrids_verified :
    (∀ i : ℕ, i < 240 →
      0 < (zDerivScaled (((-440 + (i : ℤ)) * (zScale / 2000),
        (-440 + (i : ℤ) + 1) * (zScale / 2000)))).1) ∧
    (∀ i : ℕ, i < 250 →
      (zDerivScaled (((100 + (i : ℤ)) * (zScale / 1000),
        (100 + (i : ℤ) + 1) * (zScale / 1000)))).2 < 0) := by
  have hd52 : zDivInt (zSub (zPow zZFifth 2) (zPow zZSecond 2)) 100 = zLitDiffFifthSecond := by
    decide +kernel
  have hd51 : zDivInt (zSub (zPow zZFifth 2) (zPow zZFirst 2)) 100 = zLitDiffFifthFirst := by
    decide +kernel
  have hd21 : zDivInt (zSub (zPow zZSecond 2) (zPow zZFirst 2)) 100 = zLitDiffSecondFirst := by
    decide +kernel
  have hu25 : zMul (zPow (zDivInt zZSecond 20) 13) (zPow (zDivInt zZFifth 20) 13) =
      zLitProdSecondFifth := by decide +kernel
  have hu15 : zMul (zPow (zDivInt zZFirst 20) 13) (zPow (zDivInt zZFifth 20) 13) =
      zLitProdFirstFifth := by decide +kernel
  have hu12 : zMul (zPow (zDivInt zZFirst 20) 13) (zPow (zDivInt zZSecond 20) 13) =
      zLitProdFirstSecond := by decide +kernel
  have hk1 : zMakeCoeffs zZFirst = zLitCoeffsFirst := by decide +kernel
  have hk2 : zMakeCoeffs zZSecond = zLitCoeffsSecond := by decide +kernel
  have hk5 : zMakeCoeffs zZFifth = zLitCoeffsFifth := by decide +kernel
  have heq : ∀ D : ZInt, zDerivScaled D = zDerivFast D := by
    intro D
    dsimp only [zDerivScaled, zDerivFast]
    rw [hd52, hd51, hd21, hu25, hu15, hu12, hk1, hk2, hk5]
  have hna : checkDerivNegSlice 0 60 = true := by decide +kernel
  have hnb : checkDerivNegSlice 60 60 = true := by decide +kernel
  have hnc : checkDerivNegSlice 120 60 = true := by decide +kernel
  have hnd : checkDerivNegSlice 180 60 = true := by decide +kernel
  have hpa : checkDerivPosSlice 0 50 = true := by decide +kernel
  have hpb : checkDerivPosSlice 50 50 = true := by decide +kernel
  have hpc : checkDerivPosSlice 100 50 = true := by decide +kernel
  have hpd : checkDerivPosSlice 150 50 = true := by decide +kernel
  have hpe : checkDerivPosSlice 200 50 = true := by decide +kernel
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [heq]
    rcases lt_or_ge i 60 with h1 | h1
    · have hs := of_decide_eq_true (List.all_eq_true.mp hna i (List.mem_range.mpr h1))
      rwa [Nat.zero_add] at hs
    · rcases lt_or_ge i 120 with h2 | h2
      · have hs := of_decide_eq_true (List.all_eq_true.mp hnb (i - 60) (List.mem_range.mpr (by omega)))
        rwa [Nat.add_sub_of_le h1] at hs
      · rcases lt_or_ge i 180 with h3 | h3
        · have hs := of_decide_eq_true (List.all_eq_true.mp hnc (i - 120) (List.mem_range.mpr (by omega)))
          rwa [Nat.add_sub_of_le h2] at hs
        · have hs := of_decide_eq_true (List.all_eq_true.mp hnd (i - 180) (List.mem_range.mpr (by omega)))
          rwa [Nat.add_sub_of_le h3] at hs
  · intro i hi
    rw [heq]
    rcases lt_or_ge i 50 with h1 | h1
    · have hs := of_decide_eq_true (List.all_eq_true.mp hpa i (List.mem_range.mpr h1))
      rwa [Nat.zero_add] at hs
    · rcases lt_or_ge i 100 with h2 | h2
      · have hs := of_decide_eq_true (List.all_eq_true.mp hpb (i - 50) (List.mem_range.mpr (by omega)))
        rwa [Nat.add_sub_of_le h1] at hs
      · rcases lt_or_ge i 150 with h3 | h3
        · have hs := of_decide_eq_true (List.all_eq_true.mp hpc (i - 100) (List.mem_range.mpr (by omega)))
          rwa [Nat.add_sub_of_le h2] at hs
        · rcases lt_or_ge i 200 with h4 | h4
          · have hs := of_decide_eq_true (List.all_eq_true.mp hpd (i - 150) (List.mem_range.mpr (by omega)))
            rwa [Nat.add_sub_of_le h3] at hs
          · have hs := of_decide_eq_true (List.all_eq_true.mp hpe (i - 200) (List.mem_range.mpr (by omega)))
            rwa [Nat.add_sub_of_le h4] at hs

theorem dualSmoothKernel_antitoneOn_preOne :
    AntitoneOn dualSmoothKernel (Set.Icc ((78 : ℝ) / 100) ((90 : ℝ) / 100)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun r : ℝ => -(r / 13) *
      (wFirstAtom * firstBesselRoot ^ 2 * omegaFifteen (firstBesselRoot * r) +
        wSecondAtom * secondBesselRoot ^ 2 * omegaFifteen (secondBesselRoot * r) +
        wFifthAtom * fifthBesselRoot ^ 2 * omegaFifteen (fifthBesselRoot * r)))
    (convex_Icc _ _) continuous_dualSmoothKernel.continuousOn ?_ ?_
  · intro r hr
    have hr_mem : r ∈ Set.Ioo ((78 : ℝ) / 100) ((90 : ℝ) / 100) := by simpa [interior_Icc] using hr
    have hr_pos : 0 < r := by linarith [hr_mem.1]
    exact (hasDerivAt_dualSmoothKernel hr_pos.ne').hasDerivWithinAt
  · intro r hr
    have hr_mem : r ∈ Set.Ioo ((78 : ℝ) / 100) ((90 : ℝ) / 100) := by simpa [interior_Icc] using hr
    let d : ℝ := r - 1
    have hr_eq : r = 1 + d := by dsimp [d]; ring
    have hr_pos : 0 < 1 + d := by linarith [hr_mem.1]
    have hd_lo : -(22 : ℝ) / 100 < d := by dsimp [d]; linarith [hr_mem.1]
    have hd_hi : d < -(10 : ℝ) / 100 := by dsimp [d]; linarith [hr_mem.2]
    let i : ℕ := Nat.floor ((d + 22 / 100) * 2000)
    have hi_nn : 0 ≤ (d + 22 / 100) * 2000 := by linarith
    have hi_lt : i < 240 := by
      have h1 : (i : ℝ) ≤ (d + 22 / 100) * 2000 := Nat.floor_le hi_nn
      have h2 : (i : ℝ) < 240 := by linarith
      exact_mod_cast h2
    let D : ZInt := ((-440 + (i : ℤ)) * (zScale / 2000), (-440 + (i : ℤ) + 1) * (zScale / 2000))
    have hD_in : zIn d D := by
      have hfl : (i : ℝ) ≤ (d + 22 / 100) * 2000 := Nat.floor_le hi_nn
      have hlt : (d + 22 / 100) * 2000 < (i : ℝ) + 1 := Nat.lt_floor_add_one ((d + 22 / 100) * 2000)
      dsimp only [zIn, zScale, D]
      push_cast
      exact ⟨by linarith only [hfl], by linarith only [hlt]⟩
    have hcell := checkDerivGrids_verified.1 i hi_lt
    have hmem := mem_zDerivScaled hD_in
    have hpos_ds : 0 < derivScaled d := by
      have h0 : (0 : ℝ) < ((zDerivScaled D).1 : ℝ) := by exact_mod_cast hcell
      have hS := zScale_real_pos
      exact pos_of_mul_pos_left (lt_of_lt_of_le h0 hmem.1) hS.le
    rw [hr_eq, dualSmoothKernel_deriv_factor hr_pos]
    have hB := besselDualOpt_pos
    have hd21 := secondBesselRoot_sq_sub_first_pos
    have hd51 := fifthBesselRoot_sq_sub_first_pos
    have hd52 := fifthBesselRoot_sq_sub_second_pos
    have hz1 := firstBesselRoot_pos
    have hz2 := secondBesselRoot_pos
    have hz5 := fifthBesselRoot_pos
    have hcomb_pos : 0 < (13 * besselDualOpt * 10 ^ 15 * 20 ^ 26 /
        ((secondBesselRoot ^ 2 - firstBesselRoot ^ 2) *
          (fifthBesselRoot ^ 2 - firstBesselRoot ^ 2) *
          (fifthBesselRoot ^ 2 - secondBesselRoot ^ 2) *
          (1 + d) ^ 13 *
          firstBesselRoot ^ 11 * secondBesselRoot ^ 11 * fifthBesselRoot ^ 11)) *
        derivScaled d := by positivity
    nlinarith only [hr_pos, hcomb_pos]

theorem dualSmoothKernel_monotoneOn_post :
    MonotoneOn dualSmoothKernel (Set.Icc ((110 : ℝ) / 100) ((135 : ℝ) / 100)) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun r : ℝ => -(r / 13) *
      (wFirstAtom * firstBesselRoot ^ 2 * omegaFifteen (firstBesselRoot * r) +
        wSecondAtom * secondBesselRoot ^ 2 * omegaFifteen (secondBesselRoot * r) +
        wFifthAtom * fifthBesselRoot ^ 2 * omegaFifteen (fifthBesselRoot * r)))
    (convex_Icc _ _) continuous_dualSmoothKernel.continuousOn ?_ ?_
  · intro r hr
    have hr_mem : r ∈ Set.Ioo ((110 : ℝ) / 100) ((135 : ℝ) / 100) := by simpa [interior_Icc] using hr
    have hr_pos : 0 < r := by linarith [hr_mem.1]
    exact (hasDerivAt_dualSmoothKernel hr_pos.ne').hasDerivWithinAt
  · intro r hr
    have hr_mem : r ∈ Set.Ioo ((110 : ℝ) / 100) ((135 : ℝ) / 100) := by simpa [interior_Icc] using hr
    let d : ℝ := r - 1
    have hr_eq : r = 1 + d := by dsimp [d]; ring
    have hr_pos : 0 < 1 + d := by linarith [hr_mem.1]
    have hd_lo : (10 : ℝ) / 100 < d := by dsimp [d]; linarith [hr_mem.1]
    have hd_hi : d < (35 : ℝ) / 100 := by dsimp [d]; linarith [hr_mem.2]
    let i : ℕ := Nat.floor ((d - 10 / 100) * 1000)
    have hi_nn : 0 ≤ (d - 10 / 100) * 1000 := by linarith
    have hi_lt : i < 250 := by
      have h1 : (i : ℝ) ≤ (d - 10 / 100) * 1000 := Nat.floor_le hi_nn
      have h2 : (i : ℝ) < 250 := by linarith
      exact_mod_cast h2
    let D : ZInt := ((100 + (i : ℤ)) * (zScale / 1000), (100 + (i : ℤ) + 1) * (zScale / 1000))
    have hD_in : zIn d D := by
      have hfl : (i : ℝ) ≤ (d - 10 / 100) * 1000 := Nat.floor_le hi_nn
      have hlt : (d - 10 / 100) * 1000 < (i : ℝ) + 1 := Nat.lt_floor_add_one ((d - 10 / 100) * 1000)
      dsimp only [zIn, zScale, D]
      push_cast
      exact ⟨by linarith only [hfl], by linarith only [hlt]⟩
    have hcell := checkDerivGrids_verified.2 i hi_lt
    have hmem := mem_zDerivScaled hD_in
    have hneg_ds : derivScaled d < 0 := by
      have h0 : ((zDerivScaled D).2 : ℝ) < 0 := by exact_mod_cast hcell
      have hS := zScale_real_pos
      have hmul : derivScaled d * (zScale : ℝ) < 0 := lt_of_le_of_lt hmem.2 h0
      exact neg_of_mul_neg_left hmul hS.le
    rw [hr_eq, dualSmoothKernel_deriv_factor hr_pos]
    have hB := besselDualOpt_pos
    have hd21 := secondBesselRoot_sq_sub_first_pos
    have hd51 := fifthBesselRoot_sq_sub_first_pos
    have hd52 := fifthBesselRoot_sq_sub_second_pos
    have hz1 := firstBesselRoot_pos
    have hz2 := secondBesselRoot_pos
    have hz5 := fifthBesselRoot_pos
    have hpref_pos : 0 < 13 * besselDualOpt * 10 ^ 15 * 20 ^ 26 /
        ((secondBesselRoot ^ 2 - firstBesselRoot ^ 2) *
          (fifthBesselRoot ^ 2 - firstBesselRoot ^ 2) *
          (fifthBesselRoot ^ 2 - secondBesselRoot ^ 2) *
          (1 + d) ^ 13 *
          firstBesselRoot ^ 11 * secondBesselRoot ^ 11 * fifthBesselRoot ^ 11) := by positivity
    have hcomb_neg := mul_neg_of_pos_of_neg hpref_pos hneg_ds
    nlinarith only [hr_pos, hcomb_neg]

theorem dualSmoothKernel_antitoneOn_zero_to_ninety :
    AntitoneOn dualSmoothKernel (Set.Icc 0 ((90 : ℝ) / 100)) := by
  have h0_78 : AntitoneOn dualSmoothKernel (Set.Icc 0 ((78 : ℝ) / 100)) := by
    intro a ha b hb hab
    rcases le_or_gt b ((43 : ℝ) / 100) with hb43 | hb43
    · exact dualSmoothKernel_antitoneOn_early ⟨ha.1, hab.trans hb43⟩ ⟨hb.1, hb43⟩ hab
    · rcases le_or_gt ((43 : ℝ) / 100) a with ha43 | ha43
      · exact dualSmoothKernel_antitoneOn_middle ⟨ha43, ha.2⟩ ⟨hb43.le, hb.2⟩ hab
      · exact (dualSmoothKernel_antitoneOn_middle ⟨le_rfl, by norm_num⟩ ⟨hb43.le, hb.2⟩ hb43.le).trans
          (dualSmoothKernel_antitoneOn_early ⟨ha.1, ha43.le⟩ ⟨by norm_num, le_rfl⟩ ha43.le)
  intro a ha b hb hab
  rcases le_or_gt b ((78 : ℝ) / 100) with hb78 | hb78
  · exact h0_78 ⟨ha.1, hab.trans hb78⟩ ⟨hb.1, hb78⟩ hab
  · rcases le_or_gt ((78 : ℝ) / 100) a with ha78 | ha78
    · exact dualSmoothKernel_antitoneOn_preOne ⟨ha78, ha.2⟩ ⟨hb78.le, hb.2⟩ hab
    · exact (dualSmoothKernel_antitoneOn_preOne ⟨le_rfl, by norm_num⟩ ⟨hb78.le, hb.2⟩ hb78.le).trans
        (h0_78 ⟨ha.1, ha78.le⟩ ⟨by norm_num, le_rfl⟩ ha78.le)

/-- **Global Nonnegativity of the Smooth Five-Atom Kernel `G₁₃*(r)`**. -/
theorem dualSmoothKernel_nonneg (r : ℝ) : 0 ≤ dualSmoothKernel r := by
  wlog hr : 0 ≤ r generalizing r
  · rw [← dualSmoothKernel_neg]
    exact this (-r) (by linarith)
  have h90 : 0 ≤ dualSmoothKernel ((90 : ℝ) / 100) := by
    have := dualSmoothKernel_near_one_small (d := -(10 : ℝ) / 100) (by norm_num)
    convert this using 2; norm_num
  have h110 : 0 ≤ dualSmoothKernel ((110 : ℝ) / 100) := by
    have := dualSmoothKernel_near_one_small (d := (10 : ℝ) / 100) (by norm_num)
    convert this using 2; norm_num
  rcases le_or_gt r ((90 : ℝ) / 100) with h1 | h1
  · exact h90.trans (dualSmoothKernel_antitoneOn_zero_to_ninety ⟨hr, h1⟩ ⟨by norm_num, le_rfl⟩ h1)
  · rcases le_or_gt r ((110 : ℝ) / 100) with h2 | h2
    · have := dualSmoothKernel_near_one_small (d := r - 1) (abs_le.mpr ⟨by linarith, by linarith⟩)
      convert this using 2; ring
    · rcases le_or_gt r ((135 : ℝ) / 100) with h3 | h3
      · exact h110.trans (dualSmoothKernel_monotoneOn_post ⟨le_rfl, by norm_num⟩ ⟨h2.le, h3⟩ h2.le)
      · exact dualSmoothKernel_nonneg_tail h3.le

/-- **Global Nonnegativity of the Five-Atom Primal Correlation Kernel `F₁₃*(r)`**. -/
theorem dualNormCorr_nonneg (r : ℝ) : 0 ≤ dualNormCorr r := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [dualNormCorr_eq_dualSmoothKernel hr]
    exact dualSmoothKernel_nonneg r


end

end TruthMines.UnitDistanceDensityThirteenDim
