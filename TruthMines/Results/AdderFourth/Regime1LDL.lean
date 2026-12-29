module

public import TruthMines.Results.AdderFourth.Regime1Check

/-!
# Certified `LDLᵀ` checker for Regime 1 (`SeDivB` `3 × 3` and `MoDivB` `4 × 4`)

Certifies `LDL3Pos (SeDivB v)` and `LDL4Pos (MoDivB v)` across `880` micro-steps on `(0, 11/50]`,
plus shared `D = 400` step interval bounds (`step400_invG_bounds`, `step400_me_mo_bounds`,
`oddGram_iv_bounds`) used by the tail and compact second-derivative checkers.
-/

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime1

open Finset Function Real

/-- Generic interval `3 × 3` `LDLᵀ` positivity checker. -/
def checkLDL3Iv (S00 S10 S20 S11 S21 S22 : ℤ × ℤ) : Bool :=
  bindIv S00 fun S00 =>
  if S00.1 ≤ 0 then false
  else
    bindIv S10 fun S10 => bindIv S20 fun S20 =>
    bindIv S11 fun S11 => bindIv S21 fun S21 => bindIv S22 fun S22 =>
    bindIv (ivDivPos S10 S00) fun l10 =>
    bindIv (ivDivPos S20 S00) fun l20 =>
    bindIv (ivSub S11 (ivMul (ivSq l10) S00)) fun d1 =>
    if d1.1 ≤ 0 then false
    else
      bindIv (ivDivPos (ivSub S21 (ivMul (ivMul l20 l10) S00)) d1) fun l21 =>
      bindIv (ivSub (ivSub S22 (ivMul (ivSq l20) S00)) (ivMul (ivSq l21) d1)) fun d2 =>
      decide (0 < d2.1)

theorem checkLDL3Iv_sound {S00 S10 S20 S11 S21 S22 : ℤ × ℤ} {M : Fin 3 → Fin 3 → ℝ}
    (h00 : IvMem S00 (M 0 0)) (h10 : IvMem S10 (M 1 0)) (h20 : IvMem S20 (M 2 0))
    (h11 : IvMem S11 (M 1 1)) (h21 : IvMem S21 (M 2 1)) (h22 : IvMem S22 (M 2 2))
    (hok : checkLDL3Iv S00 S10 S20 S11 S21 S22 = true) :
    LDL3Pos M := by
  unfold checkLDL3Iv at hok
  rw [bindIv_eq] at hok
  obtain ⟨hS00_le, hok⟩ := ite_false_true hok
  have hS00_pos : 0 < S00.1 := not_le.mp hS00_le
  rw [bindIv_eq, bindIv_eq, bindIv_eq, bindIv_eq, bindIv_eq] at hok
  rcases h10_eq : ivDivPos S10 S00 with ⟨l10a, l10b⟩
  rcases h20_eq : ivDivPos S20 S00 with ⟨l20a, l20b⟩
  rw [h10_eq, h20_eq, bindIv_eq, bindIv_eq] at hok
  have hl10 : IvMem (l10a, l10b) (M 1 0 / M 0 0) := h10_eq ▸ ivDivPos_mem h10 h00 hS00_pos
  have hl20 : IvMem (l20a, l20b) (M 2 0 / M 0 0) := h20_eq ▸ ivDivPos_mem h20 h00 hS00_pos
  rcases hd1_eq : ivSub S11 (ivMul (ivSq (l10a, l10b)) S00) with ⟨d1a, d1b⟩
  rw [hd1_eq, bindIv_eq] at hok
  obtain ⟨hd1_le, hok⟩ := ite_false_true hok
  have hd1_pos : 0 < d1a := not_le.mp hd1_le
  have hd1 : IvMem (d1a, d1b) (M 1 1 - (M 1 0 / M 0 0) ^ 2 * M 0 0) :=
    hd1_eq ▸ ivSub_mem h11 (ivMul_mem (ivSq_mem hl10) h00)
  rcases hl21_eq : ivDivPos (ivSub S21 (ivMul (ivMul (l20a, l20b) (l10a, l10b)) S00)) (d1a, d1b) with ⟨l21a, l21b⟩
  rw [hl21_eq, bindIv_eq] at hok
  have hl21 := hl21_eq ▸ ivDivPos_mem (ivSub_mem h21 (ivMul_mem (ivMul_mem hl20 hl10) h00)) hd1 hd1_pos
  rcases hd2_eq : ivSub (ivSub S22 (ivMul (ivSq (l20a, l20b)) S00)) (ivMul (ivSq (l21a, l21b)) (d1a, d1b)) with ⟨d2a, d2b⟩
  rw [hd2_eq, bindIv_eq, decide_eq_true_eq] at hok
  have hd2 := hd2_eq ▸ ivSub_mem (ivSub_mem h22 (ivMul_mem (ivSq_mem hl20) h00)) (ivMul_mem (ivSq_mem hl21) hd1)
  exact ⟨ivMem_pos_of_lo h00 hS00_pos, ivMem_pos_of_lo hd1 hd1_pos, ivMem_pos_of_lo hd2 hok⟩

/-- Generic interval `4 × 4` `LDLᵀ` positivity checker. -/
def checkLDL4Iv (M00 M10 M20 M30 M11 M21 M31 M22 M32 M33 : ℤ × ℤ) : Bool :=
  bindIv M00 fun M00 =>
  if M00.1 ≤ 0 then false
  else
    bindIv M10 fun M10 => bindIv M20 fun M20 => bindIv M30 fun M30 =>
    bindIv M11 fun M11 => bindIv M21 fun M21 => bindIv M31 fun M31 =>
    bindIv M22 fun M22 => bindIv M32 fun M32 => bindIv M33 fun M33 =>
    bindIv (ivDivPos M10 M00) fun l10 =>
    bindIv (ivDivPos M20 M00) fun l20 =>
    bindIv (ivDivPos M30 M00) fun l30 =>
    bindIv (ivSub M11 (ivMul (ivSq l10) M00)) fun d1 =>
    if d1.1 ≤ 0 then false
    else
      bindIv (ivDivPos (ivSub M21 (ivMul (ivMul l20 l10) M00)) d1) fun l21 =>
      bindIv (ivDivPos (ivSub M31 (ivMul (ivMul l30 l10) M00)) d1) fun l31 =>
      bindIv (ivSub (ivSub M22 (ivMul (ivSq l20) M00)) (ivMul (ivSq l21) d1)) fun d2 =>
      if d2.1 ≤ 0 then false
      else
        bindIv (ivDivPos (ivSub (ivSub M32 (ivMul (ivMul l30 l20) M00))
          (ivMul (ivMul l31 l21) d1)) d2) fun l32 =>
        bindIv (ivSub (ivSub (ivSub M33 (ivMul (ivSq l30) M00))
          (ivMul (ivSq l31) d1)) (ivMul (ivSq l32) d2)) fun d3 =>
        decide (0 < d3.1)

theorem checkLDL4Iv_sound {M00 M10 M20 M30 M11 M21 M31 M22 M32 M33 : ℤ × ℤ} {M : Fin 4 → Fin 4 → ℝ}
    (h00 : IvMem M00 (M 0 0)) (h10 : IvMem M10 (M 1 0)) (h20 : IvMem M20 (M 2 0)) (h30 : IvMem M30 (M 3 0))
    (h11 : IvMem M11 (M 1 1)) (h21 : IvMem M21 (M 2 1)) (h31 : IvMem M31 (M 3 1))
    (h22 : IvMem M22 (M 2 2)) (h32 : IvMem M32 (M 3 2)) (h33 : IvMem M33 (M 3 3))
    (hok : checkLDL4Iv M00 M10 M20 M30 M11 M21 M31 M22 M32 M33 = true) :
    LDL4Pos M := by
  unfold checkLDL4Iv at hok
  rw [bindIv_eq] at hok
  obtain ⟨hM00_le, hok⟩ := ite_false_true hok
  have hM00_pos : 0 < M00.1 := not_le.mp hM00_le
  rw [bindIv_eq, bindIv_eq, bindIv_eq, bindIv_eq, bindIv_eq, bindIv_eq, bindIv_eq, bindIv_eq, bindIv_eq] at hok
  rcases hl10_eq : ivDivPos M10 M00 with ⟨l10a, l10b⟩
  rcases hl20_eq : ivDivPos M20 M00 with ⟨l20a, l20b⟩
  rcases hl30_eq : ivDivPos M30 M00 with ⟨l30a, l30b⟩
  rw [hl10_eq, hl20_eq, hl30_eq, bindIv_eq, bindIv_eq, bindIv_eq] at hok
  have hl10 := hl10_eq ▸ ivDivPos_mem h10 h00 hM00_pos
  have hl20 := hl20_eq ▸ ivDivPos_mem h20 h00 hM00_pos
  have hl30 := hl30_eq ▸ ivDivPos_mem h30 h00 hM00_pos
  rcases hd1_eq : ivSub M11 (ivMul (ivSq (l10a, l10b)) M00) with ⟨d1a, d1b⟩
  rw [hd1_eq, bindIv_eq] at hok
  obtain ⟨hd1_le, hok⟩ := ite_false_true hok
  have hd1_pos : 0 < d1a := not_le.mp hd1_le
  have hd1 := hd1_eq ▸ ivSub_mem h11 (ivMul_mem (ivSq_mem hl10) h00)
  rcases hl21_eq : ivDivPos (ivSub M21 (ivMul (ivMul (l20a, l20b) (l10a, l10b)) M00)) (d1a, d1b) with ⟨l21a, l21b⟩
  rcases hl31_eq : ivDivPos (ivSub M31 (ivMul (ivMul (l30a, l30b) (l10a, l10b)) M00)) (d1a, d1b) with ⟨l31a, l31b⟩
  rw [hl21_eq, hl31_eq, bindIv_eq, bindIv_eq] at hok
  have hl21 := hl21_eq ▸ ivDivPos_mem (ivSub_mem h21 (ivMul_mem (ivMul_mem hl20 hl10) h00)) hd1 hd1_pos
  have hl31 := hl31_eq ▸ ivDivPos_mem (ivSub_mem h31 (ivMul_mem (ivMul_mem hl30 hl10) h00)) hd1 hd1_pos
  rcases hd2_eq : ivSub (ivSub M22 (ivMul (ivSq (l20a, l20b)) M00)) (ivMul (ivSq (l21a, l21b)) (d1a, d1b)) with ⟨d2a, d2b⟩
  rw [hd2_eq, bindIv_eq] at hok
  obtain ⟨hd2_le, hok⟩ := ite_false_true hok
  have hd2_pos : 0 < d2a := not_le.mp hd2_le
  have hd2 := hd2_eq ▸ ivSub_mem (ivSub_mem h22 (ivMul_mem (ivSq_mem hl20) h00)) (ivMul_mem (ivSq_mem hl21) hd1)
  rcases hl32_eq : ivDivPos (ivSub (ivSub M32 (ivMul (ivMul (l30a, l30b) (l20a, l20b)) M00))
    (ivMul (ivMul (l31a, l31b) (l21a, l21b)) (d1a, d1b))) (d2a, d2b) with ⟨l32a, l32b⟩
  rw [hl32_eq, bindIv_eq] at hok
  have hl32 := hl32_eq ▸ ivDivPos_mem (ivSub_mem (ivSub_mem h32 (ivMul_mem (ivMul_mem hl30 hl20) h00))
    (ivMul_mem (ivMul_mem hl31 hl21) hd1)) hd2 hd2_pos
  rcases hd3_eq : ivSub (ivSub (ivSub M33 (ivMul (ivSq (l30a, l30b)) M00))
    (ivMul (ivSq (l31a, l31b)) (d1a, d1b))) (ivMul (ivSq (l32a, l32b)) (d2a, d2b)) with ⟨d3a, d3b⟩
  rw [hd3_eq, bindIv_eq, decide_eq_true_eq] at hok
  have hd3 := hd3_eq ▸ ivSub_mem (ivSub_mem (ivSub_mem h33 (ivMul_mem (ivSq_mem hl30) h00))
    (ivMul_mem (ivSq_mem hl31) hd1)) (ivMul_mem (ivSq_mem hl32) hd2)
  exact ⟨ivMem_pos_of_lo h00 hM00_pos, ivMem_pos_of_lo hd1 hd1_pos,
    ivMem_pos_of_lo hd2 hd2_pos, ivMem_pos_of_lo hd3 hok⟩

def checkLDLStep (jc : Nat) : Bool :=
  bindZ (fdiv ((jc : ℤ) * S) 4000) fun bL =>
  bindZ (cdiv (((jc : ℤ) + 1) * S) 4000) fun bR =>
  bindZ (fdiv (bL * LN4_L) S) fun u4L =>
  bindZ (cdiv (bR * LN4_R) S) fun u4R =>
  bindZ (fdiv (bL * LN6_L) S) fun u6L =>
  bindZ (cdiv (bR * LN6_R) S) fun u6R =>
  if u6R > S || u4R > S then false
  else
    bindIv ((expIvScalar u4L).1, (expIvScalar u4R).2) fun t1_iv =>
    bindIv ((expIvScalar u6L).1, (expIvScalar u6R).2) fun t2_iv =>
    bindIv (2 * S + 8 * t1_iv.1 + 6 * t2_iv.1, 2 * S + 8 * t1_iv.2 + 6 * t2_iv.2) fun Z_iv =>
    if Z_iv.1 ≤ 0 then false
    else
      bindIv (fdiv (LN4_L * expm1DivLo u4L) S, cdiv (LN4_R * expm1DivHi u4R) S) fun d4_iv =>
      bindIv (fdiv (LN6_L * expm1DivLo u6L) S, cdiv (LN6_R * expm1DivHi u6R) S) fun d6_iv =>
      bindIv (ivDivPos (-2 * d6_iv.2, -2 * d6_iv.1) Z_iv) fun m2b_iv =>
      bindIv (ivDivPos (6 * d6_iv.1 - 8 * d4_iv.2, 6 * d6_iv.2 - 8 * d4_iv.1) Z_iv) fun m4b_iv =>
      bindIv (fdiv (236 * S - 150 * bR) 1000, cdiv (236 * S - 150 * bL) 1000) fun o11_iv =>
      bindIv (fdiv (-50 * bR) 1000, cdiv (-50 * bL) 1000) fun o13_iv =>
      bindIv (fdiv (16 * S + 10 * bL) 100, cdiv (16 * S + 10 * bR) 100) fun e44_iv =>
      bindIv (ivMul (bL, bR) (ivSq m2b_iv)) fun bm2_sq =>
      bindIv (ivMul (bL, bR) (ivSq m4b_iv)) fun bm4_sq =>
      bindIv (ivMul (bL, bR) (ivMul m2b_iv m4b_iv)) fun bm2m4 =>
      let c3_500 := (fdiv (3 * S) 500, cdiv (3 * S) 500)
      let c1_100 := (fdiv S 100, cdiv S 100)
      let c13_500 := (fdiv (13 * S) 500, cdiv (13 * S) 500)
      checkLDL3Iv
        (ivSub (ivAdd bm2_sq c3_500) (ivMul (bL, bR) (ivSq o11_iv)))
        (ivSub o13_iv (ivMul (bL, bR) (ivMul m2b_iv o11_iv)))
        (ivSub (ivSub bm2m4 c1_100) (ivMul (bL, bR) (ivMul o11_iv o13_iv)))
        c3_500
        (ivSub c13_500 (ivMul (bL, bR) (ivMul m2b_iv o13_iv)))
        (ivSub (ivAdd bm4_sq e44_iv) (ivMul (bL, bR) (ivSq o13_iv))) &&
      checkLDL4Iv
        o11_iv m2b_iv o13_iv m4b_iv
        o11_iv (ivAdd bm2_sq c3_500) o13_iv
        c13_500 (ivSub bm2m4 c1_100) c13_500

def checkLDLRange : Nat → Nat → Bool
  | _, 0 => true
  | j0, k + 1 => checkLDLStep j0 && checkLDLRange (j0 + 1) k

theorem checkLDLStep_sound {jc : Nat} {v : Param}
    (hjcL : (jc : ℝ) / 4000 ≤ v.b) (hjcR : v.b ≤ ((jc : ℝ) + 1) / 4000)
    (hok : checkLDLStep jc = true) :
    LDL3Pos (SeDivB v) ∧ LDL4Pos (MoDivB v) := by
  have hS := S_real_pos
  have hSi := S_int_pos
  unfold checkLDLStep at hok
  generalize hbL_eq : fdiv ((jc : ℤ) * S) 4000 = bL at hok
  generalize hbR_eq : cdiv (((jc : ℤ) + 1) * S) 4000 = bR at hok
  rw [bindZ_eq, bindZ_eq] at hok
  generalize hu4L_eq : fdiv (bL * LN4_L) S = u4L at hok
  generalize hu4R_eq : cdiv (bR * LN4_R) S = u4R at hok
  generalize hu6L_eq : fdiv (bL * LN6_L) S = u6L at hok
  generalize hu6R_eq : cdiv (bR * LN6_R) S = u6R at hok
  rw [bindZ_eq, bindZ_eq, bindZ_eq, bindZ_eq] at hok
  obtain ⟨hguard1, hok⟩ := ite_false_true hok
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, gt_iff_lt, not_lt] at hguard1
  rcases hguard1 with ⟨hu6R_S, hu4R_S⟩
  rcases ht1_eq_iv : ((expIvScalar u4L).1, (expIvScalar u4R).2) with ⟨t1a, t1b⟩
  rcases ht2_eq_iv : ((expIvScalar u6L).1, (expIvScalar u6R).2) with ⟨t2a, t2b⟩
  rw [ht1_eq_iv, ht2_eq_iv, bindIv_eq, bindIv_eq] at hok
  rcases hZ_eq_iv : (2 * S + 8 * t1a + 6 * t2a, 2 * S + 8 * t1b + 6 * t2b) with ⟨Za, Zb⟩
  rw [hZ_eq_iv, bindIv_eq] at hok
  obtain ⟨hZ0, hok⟩ := ite_false_true hok
  have hZ_pos_iv : 0 < Za := not_le.mp hZ0
  rcases hd4_eq : (fdiv (LN4_L * expm1DivLo u4L) S, cdiv (LN4_R * expm1DivHi u4R) S) with ⟨d4a, d4b⟩
  rcases hd6_eq : (fdiv (LN6_L * expm1DivLo u6L) S, cdiv (LN6_R * expm1DivHi u6R) S) with ⟨d6a, d6b⟩
  rw [hd4_eq, hd6_eq, bindIv_eq, bindIv_eq] at hok
  rcases hm2b_eq : ivDivPos (-2 * d6b, -2 * d6a) (Za, Zb) with ⟨m2ba, m2bb⟩
  rcases hm4b_eq : ivDivPos (6 * d6a - 8 * d4b, 6 * d6b - 8 * d4a) (Za, Zb) with ⟨m4ba, m4bb⟩
  rw [hm2b_eq, hm4b_eq, bindIv_eq, bindIv_eq] at hok
  rcases ho11_eq : (fdiv (236 * S - 150 * bR) 1000, cdiv (236 * S - 150 * bL) 1000) with ⟨o11a, o11b⟩
  rcases ho13_eq : (fdiv (-50 * bR) 1000, cdiv (-50 * bL) 1000) with ⟨o13a, o13b⟩
  rcases he44_eq : (fdiv (16 * S + 10 * bL) 100, cdiv (16 * S + 10 * bR) 100) with ⟨e44a, e44b⟩
  rw [ho11_eq, ho13_eq, he44_eq, bindIv_eq, bindIv_eq, bindIv_eq] at hok
  rcases hbm2_eq : ivMul (bL, bR) (ivSq (m2ba, m2bb)) with ⟨bm2a, bm2b⟩
  rcases hbm4_eq : ivMul (bL, bR) (ivSq (m4ba, m4bb)) with ⟨bm4a, bm4b⟩
  rcases hbm24_eq : ivMul (bL, bR) (ivMul (m2ba, m2bb) (m4ba, m4bb)) with ⟨bm24a, bm24b⟩
  rw [hbm2_eq, hbm4_eq, hbm24_eq, bindIv_eq, bindIv_eq, bindIv_eq, Bool.and_eq_true] at hok
  rcases hok with ⟨hok3, hok4⟩
  -- Now hok3 and hok4 contain ONLY atomic variables! Prove the IvMem facts cleanly:
  have hbL0 : 0 ≤ bL := hbL_eq ▸ Int.ediv_nonneg (mul_nonneg (Int.natCast_nonneg jc) hSi.le) (by norm_num)
  have hb_mem : IvMem (bL, bR) v.b := by
    rw [← hbL_eq, ← hbR_eq]
    constructor
    · have h1 := div_le_div_of_nonneg_right (fdiv_le ((jc : ℤ) * S) 4000 (by norm_num)) hS.le
      refine (h1.trans_eq ?_).trans hjcL; push_cast; field_simp [hS.ne']
    · have h2 := div_le_div_of_nonneg_right (le_cdiv (((jc : ℤ) + 1) * S) 4000 (by norm_num)) hS.le
      refine hjcR.trans (le_trans (le_of_eq ?_) h2); push_cast; field_simp [hS.ne']
  have hLN4L_pos : (0 : ℤ) < LN4_L := by decide
  have hLN6L_pos : (0 : ℤ) < LN6_L := by decide
  have hu4L0 : 0 ≤ u4L := hu4L_eq ▸ Int.ediv_nonneg (mul_nonneg hbL0 hLN4L_pos.le) hSi.le
  have hu6L0 : 0 ≤ u6L := hu6L_eq ▸ Int.ediv_nonneg (mul_nonneg hbL0 hLN6L_pos.le) hSi.le
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hz4_pos : 0 < v.b * Real.log 4 := mul_pos v.hb0 hlog4_pos
  have hz6_pos : 0 < v.b * Real.log 6 := mul_pos v.hb0 hlog6_pos
  have hz4_mem : IvMem (u4L, u4R) (v.b * Real.log 4) := by
    rw [← hu4L_eq, ← hu4R_eq]
    constructor
    · have h1 := div_le_div_of_nonneg_right (fdiv_le (bL * LN4_L) S hSi) hS.le
      have h2 := mul_le_mul hb_mem.1 ln4_iv.1 (div_nonneg (by exact_mod_cast hLN4L_pos.le) hS.le) v.hb0.le
      refine (h1.trans_eq ?_).trans h2; push_cast; ring
    · have h1 := mul_le_mul hb_mem.2 ln4_iv.2 hlog4_pos.le (v.hb0.le.trans hb_mem.2)
      have h2 := div_le_div_of_nonneg_right (le_cdiv (bR * LN4_R) S hSi) hS.le
      refine h1.trans (le_trans (le_of_eq ?_) h2); push_cast; ring
  have hz6_mem : IvMem (u6L, u6R) (v.b * Real.log 6) := by
    rw [← hu6L_eq, ← hu6R_eq]
    constructor
    · have h1 := div_le_div_of_nonneg_right (fdiv_le (bL * LN6_L) S hSi) hS.le
      have h2 := mul_le_mul hb_mem.1 ln6_iv.1 (div_nonneg (by exact_mod_cast hLN6L_pos.le) hS.le) v.hb0.le
      refine (h1.trans_eq ?_).trans h2; push_cast; ring
    · have h1 := mul_le_mul hb_mem.2 ln6_iv.2 hlog6_pos.le (v.hb0.le.trans hb_mem.2)
      have h2 := div_le_div_of_nonneg_right (le_cdiv (bR * LN6_R) S hSi) hS.le
      refine h1.trans (le_trans (le_of_eq ?_) h2); push_cast; ring
  have hu4L_le_R : u4L ≤ u4R := by exact_mod_cast (div_le_div_iff_of_pos_right hS).mp (hz4_mem.1.trans hz4_mem.2)
  have hu6L_le_R : u6L ≤ u6R := by exact_mod_cast (div_le_div_iff_of_pos_right hS).mp (hz6_mem.1.trans hz6_mem.2)
  have ht1_exp : v.t1 = Real.exp (v.b * Real.log 4) := by
    unfold Param.t1; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), mul_comm]
  have ht2_exp : v.t2 = Real.exp (v.b * Real.log 6) := by
    unfold Param.t2; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 6), mul_comm]
  have ht1_mem : IvMem (t1a, t1b) v.t1 := by
    rw [← ht1_eq_iv, ht1_exp]
    exact expIvScalar_mono_mem (by rw [abs_of_nonneg hu4L0]; linarith)
      (by rw [abs_of_nonneg (hu4L0.trans hu4L_le_R)]; linarith) hz4_mem.1 hz4_mem.2
  have ht2_mem : IvMem (t2a, t2b) v.t2 := by
    rw [← ht2_eq_iv, ht2_exp]
    exact expIvScalar_mono_mem (by rw [abs_of_nonneg hu6L0]; linarith)
      (by rw [abs_of_nonneg (hu6L0.trans hu6L_le_R)]; linarith) hz6_mem.1 hz6_mem.2
  have hZ_mem : IvMem (Za, Zb) v.Z := by
    rw [← hZ_eq_iv]; unfold IvMem Param.Z at *
    constructor
    · have : ((2 * S + 8 * t1a + 6 * t2a : ℤ) : ℝ) / S =
          2 + 8 * ((t1a : ℝ) / S) + 6 * ((t2a : ℝ) / S) := by push_cast; field_simp [hS.ne']
      rw [this]; linarith
    · have : ((2 * S + 8 * t1b + 6 * t2b : ℤ) : ℝ) / S =
          2 + 8 * ((t1b : ℝ) / S) + 6 * ((t2b : ℝ) / S) := by push_cast; field_simp [hS.ne']
      rw [this]; linarith
  have hexpm4 := expm1Div_sound hu4L0 hz4_pos hz4_mem.1 hz4_mem.2 hu4R_S
  have hexpm6 := expm1Div_sound hu6L0 hz6_pos hz6_mem.1 hz6_mem.2 hu6R_S
  have hpos_mul_iv : ∀ {aL aR bL' bR' : ℤ} {x y : ℝ},
      0 ≤ aL → 0 ≤ bL' → 0 ≤ x → 0 ≤ y →
      IvMem (aL, aR) x → IvMem (bL', bR') y →
      IvMem (fdiv (aL * bL') S, cdiv (aR * bR') S) (x * y) := by
    intro aL aR bL' bR' x y haL hbL' hx0 hy0 hmx hmy
    constructor
    · have h1 := div_le_div_of_nonneg_right (fdiv_le (aL * bL') S hSi) hS.le
      have h2 := mul_le_mul hmx.1 hmy.1 (div_nonneg (by exact_mod_cast hbL') hS.le) hx0
      refine (h1.trans_eq ?_).trans h2; push_cast; ring
    · have h1 := mul_le_mul hmx.2 hmy.2 hy0 (hx0.trans hmx.2)
      have h2 := div_le_div_of_nonneg_right (le_cdiv (aR * bR') S hSi) hS.le
      refine h1.trans (le_trans (le_of_eq ?_) h2); push_cast; ring
  have hexpm_nn : ∀ {u : ℤ}, 0 ≤ u → 0 ≤ expm1DivLo u := by
    intro u hu; unfold expm1DivLo; simp only [bindZ_eq]
    have h1 : 0 ≤ fdiv (u * u) S := Int.ediv_nonneg (mul_nonneg hu hu) hSi.le
    have h2 : 0 ≤ fdiv (fdiv (u * u) S * u) S := Int.ediv_nonneg (mul_nonneg h1 hu) hSi.le
    have h3 : 0 ≤ fdiv (fdiv (fdiv (u * u) S * u) S * u) S := Int.ediv_nonneg (mul_nonneg h2 hu) hSi.le
    have h4 : 0 ≤ fdiv (fdiv (fdiv (fdiv (u * u) S * u) S * u) S * u) S := Int.ediv_nonneg (mul_nonneg h3 hu) hSi.le
    have d1 : 0 ≤ fdiv u 2 := Int.ediv_nonneg hu (by norm_num)
    have d2 : 0 ≤ fdiv (fdiv (u * u) S) 6 := Int.ediv_nonneg h1 (by norm_num)
    have d3 : 0 ≤ fdiv (fdiv (fdiv (u * u) S * u) S) 24 := Int.ediv_nonneg h2 (by norm_num)
    have d4 : 0 ≤ fdiv (fdiv (fdiv (fdiv (u * u) S * u) S * u) S) 120 := Int.ediv_nonneg h3 (by norm_num)
    have d5 : 0 ≤ fdiv (fdiv (fdiv (fdiv (fdiv (u * u) S * u) S * u) S * u) S) 720 := Int.ediv_nonneg h4 (by norm_num)
    linarith [hSi]
  have hd4_mem : IvMem (d4a, d4b) ((v.t1 - 1) / v.b) := by
    rw [← hd4_eq]
    have hid : (v.t1 - 1) / v.b = Real.log 4 * ((Real.exp (v.b * Real.log 4) - 1) / (v.b * Real.log 4)) := by
      rw [ht1_exp]; field_simp [v.hb0.ne', hlog4_pos.ne']
    rw [hid]; exact hpos_mul_iv hLN4L_pos.le (hexpm_nn hu4L0) hlog4_pos.le
      (div_nonneg (sub_nonneg.mpr (Real.one_le_exp hz4_pos.le)) hz4_pos.le) ln4_iv hexpm4
  have hd6_mem : IvMem (d6a, d6b) ((v.t2 - 1) / v.b) := by
    rw [← hd6_eq]
    have hid : (v.t2 - 1) / v.b = Real.log 6 * ((Real.exp (v.b * Real.log 6) - 1) / (v.b * Real.log 6)) := by
      rw [ht2_exp]; field_simp [v.hb0.ne', hlog6_pos.ne']
    rw [hid]; exact hpos_mul_iv hLN6L_pos.le (hexpm_nn hu6L0) hlog6_pos.le
      (div_nonneg (sub_nonneg.mpr (Real.one_le_exp hz6_pos.le)) hz6_pos.le) ln6_iv hexpm6
  have hm2b_mem : IvMem (m2ba, m2bb) (v.m2 / v.b) := by
    rw [← hm2b_eq]
    have hid : v.m2 / v.b = (-2 * ((v.t2 - 1) / v.b)) / v.Z := by
      unfold Param.m2; field_simp [v.hb0.ne', v.Z_pos.ne']; ring
    rw [hid]; refine ivDivPos_mem ?_ hZ_mem hZ_pos_iv
    unfold IvMem at hd6_mem ⊢
    constructor <;> (push_cast; linarith [hd6_mem.1, hd6_mem.2,
      show ((-2 : ℝ) * d6b) / S = -2 * ((d6b : ℝ) / S) by ring,
      show ((-2 : ℝ) * d6a) / S = -2 * ((d6a : ℝ) / S) by ring])
  have hm4b_mem : IvMem (m4ba, m4bb) (v.m4 / v.b) := by
    rw [← hm4b_eq]
    have hid : v.m4 / v.b = (6 * ((v.t2 - 1) / v.b) - 8 * ((v.t1 - 1) / v.b)) / v.Z := by
      unfold Param.m4; field_simp [v.hb0.ne', v.Z_pos.ne']; ring
    rw [hid]; refine ivDivPos_mem ?_ hZ_mem hZ_pos_iv
    unfold IvMem at hd4_mem hd6_mem ⊢
    constructor
    · have : ((6 * d6a - 8 * d4b : ℤ) : ℝ) / S = 6 * ((d6a : ℝ) / S) - 8 * ((d4b : ℝ) / S) := by push_cast; ring
      rw [this]; linarith
    · have : ((6 * d6b - 8 * d4a : ℤ) : ℝ) / S = 6 * ((d6b : ℝ) / S) - 8 * ((d4a : ℝ) / S) := by push_cast; ring
      rw [this]; linarith
  have ho11_mem : IvMem (o11a, o11b) (o11Val v.b) := by
    rw [← ho11_eq]; unfold IvMem o11Val at *
    constructor
    · have h1 := div_le_div_of_nonneg_right (fdiv_le (236 * S - 150 * bR) 1000 (by norm_num)) hS.le
      refine h1.trans ?_
      have : ((236 * S - 150 * bR : ℤ) : ℝ) / (1000 : ℤ) / S = (236 - 150 * ((bR : ℝ) / S)) / 1000 := by
        push_cast; field_simp [hS.ne']
      rw [this]; linarith [hb_mem.2]
    · have h2 := div_le_div_of_nonneg_right (le_cdiv (236 * S - 150 * bL) 1000 (by norm_num)) hS.le
      refine le_trans ?_ h2
      have : ((236 * S - 150 * bL : ℤ) : ℝ) / (1000 : ℤ) / S = (236 - 150 * ((bL : ℝ) / S)) / 1000 := by
        push_cast; field_simp [hS.ne']
      rw [this]; linarith [hb_mem.1]
  have ho13_mem : IvMem (o13a, o13b) (o13Val v.b) := by
    rw [← ho13_eq]; unfold IvMem o13Val at *
    constructor
    · have h1 := div_le_div_of_nonneg_right (fdiv_le (-50 * bR) 1000 (by norm_num)) hS.le
      refine h1.trans ?_
      have : ((-50 * bR : ℤ) : ℝ) / (1000 : ℤ) / S = -50 * ((bR : ℝ) / S) / 1000 := by push_cast; ring
      rw [this]; linarith [hb_mem.2]
    · have h2 := div_le_div_of_nonneg_right (le_cdiv (-50 * bL) 1000 (by norm_num)) hS.le
      refine le_trans ?_ h2
      have : ((-50 * bL : ℤ) : ℝ) / (1000 : ℤ) / S = -50 * ((bL : ℝ) / S) / 1000 := by push_cast; ring
      rw [this]; linarith [hb_mem.1]
  have he44_mem : IvMem (e44a, e44b) (e44Val v.b) := by
    rw [← he44_eq]; unfold IvMem e44Val at *
    constructor
    · have h1 := div_le_div_of_nonneg_right (fdiv_le (16 * S + 10 * bL) 100 (by norm_num)) hS.le
      refine h1.trans ?_
      have : ((16 * S + 10 * bL : ℤ) : ℝ) / (100 : ℤ) / S = (16 + 10 * ((bL : ℝ) / S)) / 100 := by
        push_cast; field_simp [hS.ne']
      rw [this]; linarith [hb_mem.1]
    · have h2 := div_le_div_of_nonneg_right (le_cdiv (16 * S + 10 * bR) 100 (by norm_num)) hS.le
      refine le_trans ?_ h2
      have : ((16 * S + 10 * bR : ℤ) : ℝ) / (100 : ℤ) / S = (16 + 10 * ((bR : ℝ) / S)) / 100 := by
        push_cast; field_simp [hS.ne']
      rw [this]; linarith [hb_mem.2]
  have hc3_500 : IvMem (fdiv (3 * S) 500, cdiv (3 * S) 500) (3 / 500 : ℝ) := by
    simpa using ivMem_const_rat 3 500 (by norm_num)
  have hc1_100 : IvMem (fdiv S 100, cdiv S 100) (1 / 100 : ℝ) := by
    simpa using ivMem_const_rat 1 100 (by norm_num)
  have hc13_500 : IvMem (fdiv (13 * S) 500, cdiv (13 * S) 500) (13 / 500 : ℝ) := by
    simpa using ivMem_const_rat 13 500 (by norm_num)
  have hbm2_sq : IvMem (bm2a, bm2b) (v.b * (v.m2 / v.b) ^ 2) :=
    hbm2_eq ▸ ivMul_mem hb_mem (ivSq_mem hm2b_mem)
  have hbm4_sq : IvMem (bm4a, bm4b) (v.b * (v.m4 / v.b) ^ 2) :=
    hbm4_eq ▸ ivMul_mem hb_mem (ivSq_mem hm4b_mem)
  have hbm2m4 : IvMem (bm24a, bm24b) (v.b * (v.m2 / v.b) * (v.m4 / v.b)) := by
    rw [mul_assoc]; exact hbm24_eq ▸ ivMul_mem hb_mem (ivMul_mem hm2b_mem hm4b_mem)
  refine ⟨checkLDL3Iv_sound ?_ ?_ ?_ ?_ ?_ ?_ hok3,
          checkLDL4Iv_sound ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hok4⟩
  · simpa [SeDivB] using ivSub_mem (ivAdd_mem hbm2_sq hc3_500) (ivMul_mem hb_mem (ivSq_mem ho11_mem))
  · have : v.b * (v.m2 / v.b) * o11Val v.b = v.b * ((v.m2 / v.b) * o11Val v.b) := by ring
    simpa [SeDivB, this] using ivSub_mem ho13_mem (ivMul_mem hb_mem (ivMul_mem hm2b_mem ho11_mem))
  · have : v.b * o11Val v.b * o13Val v.b = v.b * (o11Val v.b * o13Val v.b) := by ring
    simpa [SeDivB, this] using ivSub_mem (ivSub_mem hbm2m4 hc1_100) (ivMul_mem hb_mem (ivMul_mem ho11_mem ho13_mem))
  · simpa [SeDivB] using hc3_500
  · have : v.b * (v.m2 / v.b) * o13Val v.b = v.b * ((v.m2 / v.b) * o13Val v.b) := by ring
    simpa [SeDivB, this] using ivSub_mem hc13_500 (ivMul_mem hb_mem (ivMul_mem hm2b_mem ho13_mem))
  · simpa [SeDivB] using ivSub_mem (ivAdd_mem hbm4_sq he44_mem) (ivMul_mem hb_mem (ivSq_mem ho13_mem))
  · simpa [MoDivB] using ho11_mem
  · simpa [MoDivB] using hm2b_mem
  · simpa [MoDivB] using ho13_mem
  · simpa [MoDivB] using hm4b_mem
  · simpa [MoDivB] using ho11_mem
  · simpa [MoDivB] using ivAdd_mem hbm2_sq hc3_500
  · simpa [MoDivB] using ho13_mem
  · simpa [MoDivB] using hc13_500
  · simpa [MoDivB] using ivSub_mem hbm2m4 hc1_100
  · simpa [MoDivB] using hc13_500

private theorem checkLDLRange_get {j0 len j : Nat} (h : checkLDLRange j0 len = true)
    (hj : j0 ≤ j ∧ j < j0 + len) : checkLDLStep j = true := by
  induction len generalizing j0 with
  | zero => omega
  | succ k ih =>
    simp only [checkLDLRange, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hj.1 with rfl | hgt
    · exact h.1
    · exact ih h.2 ⟨by omega, by omega⟩

theorem checkLDLRange_sound {v : Param} (hb : v.b ≤ 11 / 50)
    (hok : checkLDLRange 0 880 = true) :
    LDL3Pos (SeDivB v) ∧ LDL4Pos (MoDivB v) := by
  by_cases htop : v.b = 11 / 50
  · refine checkLDLStep_sound (jc := 879) ?_ ?_
      (checkLDLRange_get hok ⟨by omega, by omega⟩) <;> (rw [htop]; norm_num)
  · have hlt : v.b < 11 / 50 := lt_of_le_of_ne hb htop
    set jc := ⌊4000 * v.b⌋₊
    have hjc_lt : jc < 880 := by
      rw [Nat.floor_lt (by positivity [v.hb0])]; push_cast; linarith
    refine checkLDLStep_sound (jc := jc) ?_ ?_
      (checkLDLRange_get hok ⟨Nat.zero_le jc, by omega⟩)
    · have := Nat.floor_le (by positivity [v.hb0] : 0 ≤ 4000 * v.b)
      exact (div_le_iff₀ (by norm_num)).mpr (by linarith)
    · have := (Nat.lt_floor_add_one (4000 * v.b)).le
      rw [le_div_iff₀ (by norm_num)]; linarith

/-! ### Shared `D = 400` step interval bounds (`1 / v.g k`, `meVal`, `moVal`, odd-Gram) -/

theorem step400_invG_bounds {kb : Nat} {v : Param}
    (hkbL : (kb : ℝ) / 400 ≤ v.b) (hkbR : v.b ≤ ((kb : ℝ) + 1) / 400)
    {bL bR u4L u4R u6L u6R u32L u32R t1L t1R t2L t2R r32L r32R : ℤ}
    (hbL : fdiv ((kb : ℤ) * S) 400 = bL) (hbR : cdiv (((kb : ℤ) + 1) * S) 400 = bR)
    (hu4L : fdiv (bL * LN4_L) S = u4L) (hu4R : cdiv (bR * LN4_R) S = u4R)
    (hu6L : fdiv (bL * LN6_L) S = u6L) (hu6R : cdiv (bR * LN6_R) S = u6R)
    (hu32L : fdiv (bL * LN32_L) S = u32L) (hu32R : cdiv (bR * LN32_R) S = u32R)
    (hu6 : u6R ≤ 16 * S) (hu4 : u4R ≤ 16 * S) (hu32 : u32R ≤ 16 * S)
    (ht1L : (expIvScalar u4L).1 = t1L) (ht1R : (expIvScalar u4R).2 = t1R)
    (ht2L : (expIvScalar u6L).1 = t2L) (ht2R : (expIvScalar u6R).2 = t2R)
    (hr32L : (expIvScalar u32L).1 = r32L) (hr32R : (expIvScalar u32R).2 = r32R)
    (ht1_pos : 0 < t1L) (ht2_pos : 0 < t2L) (hr32_pos : 0 < r32L) :
    0 ≤ bL ∧ IvMem (bL, bR) v.b ∧
    IvMem (fdiv (2 * S + 8 * t1L + 6 * t2L) 16,
           cdiv (2 * S + 8 * t1R + 6 * t2R) 16) (1 / v.g 0) ∧
    IvMem (fdiv (2 * fdiv (S * S) t1R + 8 * S + 6 * r32L) 16,
           cdiv (2 * cdiv (S * S) t1L + 8 * S + 6 * r32R) 16) (1 / v.g 1) ∧
    IvMem (fdiv (2 * fdiv (S * S) t2R + 8 * fdiv (S * S) r32R + 6 * S) 16,
           cdiv (2 * cdiv (S * S) t2L + 8 * cdiv (S * S) r32L + 6 * S) 16) (1 / v.g 2) := by
  have hS := S_real_pos
  have hSi := S_int_pos
  have hbL0 : 0 ≤ bL := hbL ▸ Int.ediv_nonneg (mul_nonneg (Int.natCast_nonneg kb) hSi.le) (by norm_num)
  have hb_mem : IvMem (bL, bR) v.b := by
    rw [← hbL, ← hbR]
    constructor
    · have h1 := div_le_div_of_nonneg_right (fdiv_le ((kb : ℤ) * S) 400 (by norm_num)) hS.le
      refine (h1.trans_eq ?_).trans hkbL; push_cast; field_simp [hS.ne']
    · have h2 := div_le_div_of_nonneg_right (le_cdiv (((kb : ℤ) + 1) * S) 400 (by norm_num)) hS.le
      refine hkbR.trans (le_trans (le_of_eq ?_) h2); push_cast; field_simp [hS.ne']
  clear hbL hbR
  have hLN4L_pos : (0 : ℤ) < LN4_L := by decide
  have hLN6L_pos : (0 : ℤ) < LN6_L := by decide
  have hLN32L_pos : (0 : ℤ) < LN32_L := by decide
  have hu4L0 : 0 ≤ u4L := hu4L ▸ Int.ediv_nonneg (mul_nonneg hbL0 hLN4L_pos.le) hSi.le
  have hu6L0 : 0 ≤ u6L := hu6L ▸ Int.ediv_nonneg (mul_nonneg hbL0 hLN6L_pos.le) hSi.le
  have hu32L0 : 0 ≤ u32L := hu32L ▸ Int.ediv_nonneg (mul_nonneg hbL0 hLN32L_pos.le) hSi.le
  have hmul_iv : ∀ {lL lR : ℤ} {c_log : ℝ}, 0 < lL → 0 < c_log → IvMem (lL, lR) c_log →
      IvMem (fdiv (bL * lL) S, cdiv (bR * lR) S) (v.b * c_log) := by
    intro lL lR c_log hlL hclog hln
    constructor
    · have h1 := div_le_div_of_nonneg_right (fdiv_le (bL * lL) S hSi) hS.le
      have h2 := mul_le_mul hb_mem.1 hln.1 (div_nonneg (by exact_mod_cast hlL.le) hS.le) v.hb0.le
      refine (h1.trans_eq ?_).trans h2; push_cast; ring
    · have h1 := mul_le_mul hb_mem.2 hln.2 hclog.le (v.hb0.le.trans hb_mem.2)
      have h2 := div_le_div_of_nonneg_right (le_cdiv (bR * lR) S hSi) hS.le
      refine h1.trans (le_trans (le_of_eq ?_) h2); push_cast; ring
  have hz4 : IvMem (u4L, u4R) (v.b * Real.log 4) := by
    rw [← hu4L, ← hu4R]; exact hmul_iv hLN4L_pos (Real.log_pos (by norm_num)) ln4_iv
  have hz6 : IvMem (u6L, u6R) (v.b * Real.log 6) := by
    rw [← hu6L, ← hu6R]; exact hmul_iv hLN6L_pos (Real.log_pos (by norm_num)) ln6_iv
  have hz32 : IvMem (u32L, u32R) (v.b * Real.log (3 / 2)) := by
    rw [← hu32L, ← hu32R]; exact hmul_iv hLN32L_pos (Real.log_pos (by norm_num)) ln32_iv
  clear hu4L hu4R hu6L hu6R hu32L hu32R
  have hle4 : u4L ≤ u4R := by exact_mod_cast (div_le_div_iff_of_pos_right hS).mp (hz4.1.trans hz4.2)
  have hle6 : u6L ≤ u6R := by exact_mod_cast (div_le_div_iff_of_pos_right hS).mp (hz6.1.trans hz6.2)
  have hle32 : u32L ≤ u32R := by exact_mod_cast (div_le_div_iff_of_pos_right hS).mp (hz32.1.trans hz32.2)
  have ht1_mem : IvMem (t1L, t1R) v.t1 := by
    rw [← ht1L, ← ht1R]
    have : v.t1 = Real.exp (v.b * Real.log 4) := by
      unfold Param.t1; rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    rw [this]
    exact expIvScalar_mono_mem (by rw [abs_of_nonneg hu4L0]; linarith)
      (by rw [abs_of_nonneg (hu4L0.trans hle4)]; linarith) hz4.1 hz4.2
  have ht2_mem : IvMem (t2L, t2R) v.t2 := by
    rw [← ht2L, ← ht2R]
    have : v.t2 = Real.exp (v.b * Real.log 6) := by
      unfold Param.t2; rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    rw [this]
    exact expIvScalar_mono_mem (by rw [abs_of_nonneg hu6L0]; linarith)
      (by rw [abs_of_nonneg (hu6L0.trans hle6)]; linarith) hz6.1 hz6.2
  have hr32_mem : IvMem (r32L, r32R) (v.t2 / v.t1) := by
    rw [← hr32L, ← hr32R]
    have : v.t2 / v.t1 = Real.exp (v.b * Real.log (3 / 2)) := by
      unfold Param.t2 Param.t1
      rw [← Real.div_rpow (by norm_num) (by norm_num), show (6 : ℝ) / 4 = 3 / 2 by norm_num,
        Real.rpow_def_of_pos (by norm_num), mul_comm]
    rw [this]
    exact expIvScalar_mono_mem (by rw [abs_of_nonneg hu32L0]; linarith)
      (by rw [abs_of_nonneg (hu32L0.trans hle32)]; linarith) hz32.1 hz32.2
  clear ht1L ht1R ht2L ht2R hr32L hr32R
  let t1_iv : ℤ × ℤ := (t1L, t1R)
  let t2_iv : ℤ × ℤ := (t2L, t2R)
  let r32_iv : ℤ × ℤ := (r32L, r32R)
  have hinv_iv : ∀ {iv : ℤ × ℤ} {x : ℝ}, 0 < iv.1 → IvMem iv x →
      IvMem (fdiv (S * S) iv.2, cdiv (S * S) iv.1) (1 / x) := by
    intro iv x hpos hm
    have h := ivDivPos_mem (a := (S, S)) (x := 1) ⟨by rw [div_self hS.ne'], by rw [div_self hS.ne']⟩ hm hpos
    have heq : ivDivPos (S, S) iv = (fdiv (S * S) iv.2, cdiv (S * S) iv.1) := by
      unfold ivDivPos; simp [hSi.le]
    rwa [heq] at h
  have hinv_t1 := hinv_iv ht1_pos ht1_mem
  have hinv_t2 := hinv_iv ht2_pos ht2_mem
  have hr23_mem : IvMem (fdiv (S * S) r32_iv.2, cdiv (S * S) r32_iv.1) (v.t1 / v.t2) := by
    have : v.t1 / v.t2 = 1 / (v.t2 / v.t1) := by field_simp [v.t1_pos.ne', v.t2_pos.ne']
    rw [this]; exact hinv_iv hr32_pos hr32_mem
  have hdiv16 : ∀ {nL nR : ℤ} {y : ℝ}, IvMem (nL, nR) y → IvMem (fdiv nL 16, cdiv nR 16) (y / 16) := by
    intro nL nR y hy
    constructor
    · have h1 := div_le_div_of_nonneg_right (fdiv_le nL 16 (by norm_num)) hS.le
      have heq : (nL : ℝ) / (16 : ℤ) / S = ((nL : ℝ) / S) / 16 := by push_cast; ring
      rw [heq] at h1; linarith [hy.1]
    · have h2 := div_le_div_of_nonneg_right (le_cdiv nR 16 (by norm_num)) hS.le
      have heq : (nR : ℝ) / (16 : ℤ) / S = ((nR : ℝ) / S) / 16 := by push_cast; ring
      rw [heq] at h2; linarith [hy.2]
  refine ⟨hbL0, hb_mem, ?_, ?_, ?_⟩
  · have hg0 : 1 / v.g 0 = (2 + 8 * v.t1 + 6 * v.t2) / 16 := by
      simp [Param.g, Param.c, Param.Z]
    rw [hg0]; apply hdiv16
    unfold IvMem at ht1_mem ht2_mem ⊢
    constructor
    · have : ((2 * S + 8 * t1_iv.1 + 6 * t2_iv.1 : ℤ) : ℝ) / S =
          2 + 8 * ((t1_iv.1 : ℝ) / S) + 6 * ((t2_iv.1 : ℝ) / S) := by push_cast; field_simp [hS.ne']
      rw [this]; linarith
    · have : ((2 * S + 8 * t1_iv.2 + 6 * t2_iv.2 : ℤ) : ℝ) / S =
          2 + 8 * ((t1_iv.2 : ℝ) / S) + 6 * ((t2_iv.2 : ℝ) / S) := by push_cast; field_simp [hS.ne']
      rw [this]; linarith
  · have hg1 : 1 / v.g 1 = (2 * (1 / v.t1) + 8 + 6 * (v.t2 / v.t1)) / 16 := by
      simp [Param.g, Param.c, Param.Z]; field_simp [v.Z_pos.ne', v.t1_pos.ne']
    rw [hg1]; apply hdiv16
    unfold IvMem at hinv_t1 hr32_mem ⊢
    constructor
    · have : ((2 * fdiv (S * S) t1_iv.2 + 8 * S + 6 * r32_iv.1 : ℤ) : ℝ) / S =
          2 * (((fdiv (S * S) t1_iv.2 : ℤ) : ℝ) / S) + 8 + 6 * ((r32_iv.1 : ℝ) / S) := by
        push_cast; field_simp [hS.ne']
      rw [this]; linarith
    · have : ((2 * cdiv (S * S) t1_iv.1 + 8 * S + 6 * r32_iv.2 : ℤ) : ℝ) / S =
          2 * (((cdiv (S * S) t1_iv.1 : ℤ) : ℝ) / S) + 8 + 6 * ((r32_iv.2 : ℝ) / S) := by
        push_cast; field_simp [hS.ne']
      rw [this]; linarith
  · have hg2 : 1 / v.g 2 = (2 * (1 / v.t2) + 8 * (v.t1 / v.t2) + 6) / 16 := by
      simp [Param.g, Param.c, Param.Z]; field_simp [v.Z_pos.ne', v.t2_pos.ne']
    rw [hg2]; apply hdiv16
    unfold IvMem at hinv_t2 hr23_mem ⊢
    constructor
    · have : ((2 * fdiv (S * S) t2_iv.2 + 8 * fdiv (S * S) r32_iv.2 + 6 * S : ℤ) : ℝ) / S =
          2 * (((fdiv (S * S) t2_iv.2 : ℤ) : ℝ) / S) + 8 * (((fdiv (S * S) r32_iv.2 : ℤ) : ℝ) / S) + 6 := by
        push_cast; field_simp [hS.ne']
      rw [this]; linarith
    · have : ((2 * cdiv (S * S) t2_iv.1 + 8 * cdiv (S * S) r32_iv.1 + 6 * S : ℤ) : ℝ) / S =
          2 * (((cdiv (S * S) t2_iv.1 : ℤ) : ℝ) / S) + 8 * (((cdiv (S * S) r32_iv.1 : ℤ) : ℝ) / S) + 6 := by
        push_cast; field_simp [hS.ne']
      rw [this]; linarith

theorem step400_me_mo_bounds {bL bR : ℤ} {b : ℝ} (hb_mem : IvMem (bL, bR) b) :
    meVal b 0 ≤ ((cdiv (256 * S + 100 * bR) 1000 : ℤ) : ℝ) / S ∧
    meVal b 1 ≤ ((cdiv (160 * S + 100 * bR) 1000 : ℤ) : ℝ) / S ∧
    meVal b 2 ≤ ((cdiv (224 * S + 100 * bR) 1000 : ℤ) : ℝ) / S ∧
    moVal b 0 ≤ ((cdiv (4192 * S - 4000 * bL) 1000 : ℤ) : ℝ) / S ∧
    moVal b 1 ≤ ((cdiv (1048 * S - 200 * bL) 1000 : ℤ) : ℝ) / S := by
  have hS := S_real_pos
  have hc : ∀ (n : ℤ), ((n : ℝ) / (1000 : ℤ)) / S ≤ ((cdiv n 1000 : ℤ) : ℝ) / S := fun n ↦
    div_le_div_of_nonneg_right (le_cdiv n 1000 (by norm_num)) hS.le
  have hb1 : (bL : ℝ) ≤ b * S := (div_le_iff₀ hS).mp hb_mem.1
  have hb2 : b * S ≤ (bR : ℝ) := (le_div_iff₀ hS).mp hb_mem.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (?_ : meVal b 0 ≤ (((256 * S + 100 * bR : ℤ) : ℝ) / (1000 : ℤ)) / S).trans (hc _)
    simp [meVal]; field_simp [hS.ne']; linarith
  · refine (?_ : meVal b 1 ≤ (((160 * S + 100 * bR : ℤ) : ℝ) / (1000 : ℤ)) / S).trans (hc _)
    simp [meVal]; field_simp [hS.ne']; linarith
  · refine (?_ : meVal b 2 ≤ (((224 * S + 100 * bR : ℤ) : ℝ) / (1000 : ℤ)) / S).trans (hc _)
    simp [meVal]; field_simp [hS.ne']; linarith
  · refine (?_ : moVal b 0 ≤ (((4192 * S - 4000 * bL : ℤ) : ℝ) / (1000 : ℤ)) / S).trans (hc _)
    simp [moVal]; field_simp [hS.ne']; linarith
  · refine (?_ : moVal b 1 ≤ (((1048 * S - 200 * bL : ℤ) : ℝ) / (1000 : ℤ)) / S).trans (hc _)
    simp [moVal]; field_simp [hS.ne']; linarith

theorem oddGram_iv_bounds {bL bR : ℤ} {b : ℝ} (hb0 : 0 < b) (hb : b ≤ 11 / 50)
    (hbL0 : 0 ≤ bL) (hb_mem : IvMem (bL, bR) b)
    {Lo00_L Lo00_R Lo10_L Lo10_R Lo11_L Lo11_R : ℤ}
    (hLo00_L : isqrtLo (fdiv (236 * S - 150 * bR) 1000) = Lo00_L)
    (hLo00_R : isqrtHi (cdiv (236 * S - 150 * bL) 1000) = Lo00_R)
    (hLo00_pos : 0 < Lo00_L)
    (hLo10_L : fdiv (-50 * bR * S) (1000 * Lo00_L) = Lo10_L)
    (hLo10_R : cdiv (-50 * bL * S) (1000 * Lo00_R) = Lo10_R)
    (hLo11_L : isqrtLo (fdiv (26 * S) 1000 - cdiv (Lo10_L * Lo10_L) S) = Lo11_L)
    (hLo11_R : isqrtHi (cdiv (26 * S) 1000 - fdiv (Lo10_R * Lo10_R) S) = Lo11_R) :
    IvMem (-4 * Lo00_R - 4 * Lo10_R, -4 * Lo00_L - 4 * Lo10_L) (-4 * Lo00 b - 4 * Lo10 b) ∧
    IvMem (-4 * Lo11_R, -4 * Lo11_L) (-4 * Lo11 b) ∧
    IvMem (-2 * Lo00_R + 2 * Lo10_L, -2 * Lo00_L + 2 * Lo10_R) (-2 * Lo00 b + 2 * Lo10 b) ∧
    IvMem (2 * Lo11_L, 2 * Lo11_R) (2 * Lo11 b) := by
  have hS := S_real_pos
  have hSi := S_int_pos
  have ho11_pos : 0 < (236 - 150 * b) / 1000 := by linarith
  have ho11_iv : IvMem (fdiv (236 * S - 150 * bR) 1000, cdiv (236 * S - 150 * bL) 1000)
      ((236 - 150 * b) / 1000) := by
    constructor
    · have h1 := div_le_div_of_nonneg_right (fdiv_le (236 * S - 150 * bR) 1000 (by norm_num)) hS.le
      refine h1.trans ?_
      have : ((236 * S - 150 * bR : ℤ) : ℝ) / (1000 : ℤ) / S = (236 - 150 * ((bR : ℝ) / S)) / 1000 := by
        push_cast; field_simp [hS.ne']
      rw [this]; linarith [hb_mem.2]
    · have h2 := div_le_div_of_nonneg_right (le_cdiv (236 * S - 150 * bL) 1000 (by norm_num)) hS.le
      refine le_trans ?_ h2
      have : ((236 * S - 150 * bL : ℤ) : ℝ) / (1000 : ℤ) / S = (236 - 150 * ((bL : ℝ) / S)) / 1000 := by
        push_cast; field_simp [hS.ne']
      rw [this]; linarith [hb_mem.1]
  have hhi_nn : 0 ≤ cdiv (236 * S - 150 * bL) 1000 := by
    have : (0 : ℝ) < ((cdiv (236 * S - 150 * bL) 1000 : ℤ) : ℝ) / S := lt_of_lt_of_le ho11_pos ho11_iv.2
    have : (0 : ℝ) < ((cdiv (236 * S - 150 * bL) 1000 : ℤ) : ℝ) := (div_pos_iff_of_pos_right hS).mp this
    exact (by exact_mod_cast this : 0 < cdiv (236 * S - 150 * bL) 1000).le
  have hLo00_mem : IvMem (Lo00_L, Lo00_R) (Lo00 b) := by
    rw [← hLo00_L, ← hLo00_R]
    exact ⟨isqrtLo_sound ho11_pos.le ho11_iv.1, isqrtHi_sound hhi_nn ho11_iv.2⟩
  clear hLo00_L hLo00_R
  have hLo00_R_pos : 0 < Lo00_R := by
    have : (Lo00_L : ℝ) ≤ (Lo00_R : ℝ) := (div_le_div_iff_of_pos_right hS).mp (hLo00_mem.1.trans hLo00_mem.2)
    have : Lo00_L ≤ Lo00_R := by exact_mod_cast this
    omega
  have hLo00_real_pos : 0 < Lo00 b := Real.sqrt_pos.mpr ho11_pos
  have hLo10_mem : IvMem (Lo10_L, Lo10_R) (Lo10 b) := by
    rw [← hLo10_L, ← hLo10_R]
    unfold Lo10
    constructor
    · have h1 := div_le_div_of_nonneg_right (fdiv_le (-50 * bR * S) (1000 * Lo00_L) (by omega)) hS.le
      have h1' : ((fdiv (-50 * bR * S) (1000 * Lo00_L) : ℤ) : ℝ) / S ≤ (-50 * ((bR : ℝ) / S) / 1000) / ((Lo00_L : ℝ) / S) := by
        refine h1.trans_eq ?_
        have hLR : (Lo00_L : ℝ) ≠ 0 := (Int.cast_pos.mpr hLo00_pos).ne'
        push_cast; field_simp [hS.ne', hLR]
      have hnum_neg : -50 * ((bR : ℝ) / S) / 1000 ≤ 0 := by linarith [hb0, hb_mem.2]
      have h2 : (-50 * ((bR : ℝ) / S) / 1000) / ((Lo00_L : ℝ) / S) ≤ (-50 * ((bR : ℝ) / S) / 1000) / Lo00 b := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_left (inv_anti₀ (div_pos (Int.cast_pos.mpr hLo00_pos) hS) hLo00_mem.1) hnum_neg
      have h3 : (-50 * ((bR : ℝ) / S) / 1000) / Lo00 b ≤ (-50 * b / 1000) / Lo00 b :=
        div_le_div_of_nonneg_right (by linarith [hb_mem.2]) hLo00_real_pos.le
      exact h1'.trans (h2.trans h3)
    · have hc := div_le_div_of_nonneg_right (le_cdiv (-50 * bL * S) (1000 * Lo00_R) (by omega)) hS.le
      have hc' : (-50 * ((bL : ℝ) / S) / 1000) / ((Lo00_R : ℝ) / S) ≤ ((cdiv (-50 * bL * S) (1000 * Lo00_R) : ℤ) : ℝ) / S := by
        refine le_trans (le_of_eq ?_) hc
        have hRR : (Lo00_R : ℝ) ≠ 0 := (Int.cast_pos.mpr hLo00_R_pos).ne'
        push_cast; field_simp [hS.ne', hRR]
      have hnum_neg : -50 * ((bL : ℝ) / S) / 1000 ≤ 0 := by
        have : 0 ≤ (bL : ℝ) / S := div_nonneg (by exact_mod_cast hbL0) hS.le
        linarith
      have h1 : (-50 * b / 1000) / Lo00 b ≤ (-50 * ((bL : ℝ) / S) / 1000) / Lo00 b :=
        div_le_div_of_nonneg_right (by linarith [hb_mem.1]) hLo00_real_pos.le
      have h2 : (-50 * ((bL : ℝ) / S) / 1000) / Lo00 b ≤ (-50 * ((bL : ℝ) / S) / 1000) / ((Lo00_R : ℝ) / S) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_left (inv_anti₀ hLo00_real_pos hLo00_mem.2) hnum_neg
      exact (h1.trans h2).trans hc'
  have hLo10_R_nonpos : Lo10_R ≤ 0 := by
    rw [← hLo10_R]; unfold cdiv
    have h1 : -50 * bL * S ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) hSi.le
    have hd : 0 < 1000 * Lo00_R := by omega
    have hlt := Int.ediv_lt_of_lt_mul hd (by omega : -50 * bL * S + (1000 * Lo00_R) - 1 < 1 * (1000 * Lo00_R))
    omega
  clear hLo10_L hLo10_R
  have hLo10_neg : Lo10 b < 0 := div_neg_of_neg_of_pos (by linarith) hLo00_real_pos
  have hlo10_sq_le : Lo10 b ^ 2 ≤ 26 / 1000 := by
    unfold Lo10 Lo00; rw [div_pow, Real.sq_sqrt ho11_pos.le, div_le_iff₀ ho11_pos]; nlinarith
  have hLo10_sq_hi : Lo10 b ^ 2 ≤ ((cdiv (Lo10_L * Lo10_L) S : ℤ) : ℝ) / S := by
    have h1 : Lo10 b ^ 2 ≤ ((Lo10_L : ℝ) / S) ^ 2 := by
      have : -Lo10 b ≤ -((Lo10_L : ℝ) / S) := by linarith [hLo10_mem.1]
      have hp := pow_le_pow_left₀ (by linarith) this 2
      linarith [show (-Lo10 b) ^ 2 = Lo10 b ^ 2 by ring, show (-((Lo10_L : ℝ) / S)) ^ 2 = ((Lo10_L : ℝ) / S) ^ 2 by ring]
    have h2 := div_le_div_of_nonneg_right (le_cdiv (Lo10_L * Lo10_L) S hSi) hS.le
    refine h1.trans (le_trans (le_of_eq ?_) h2); push_cast; field_simp [hS.ne']
  have hLo10_sq_lo : ((fdiv (Lo10_R * Lo10_R) S : ℤ) : ℝ) / S ≤ Lo10 b ^ 2 := by
    have h1 := div_le_div_of_nonneg_right (fdiv_le (Lo10_R * Lo10_R) S hSi) hS.le
    have h2 : ((Lo10_R : ℝ) / S) ^ 2 ≤ Lo10 b ^ 2 := by
      have hRn : (Lo10_R : ℝ) / S ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hLo10_R_nonpos) hS.le
      have : -((Lo10_R : ℝ) / S) ≤ -Lo10 b := by linarith [hLo10_mem.2]
      have hp := pow_le_pow_left₀ (by linarith) this 2
      linarith [show (-Lo10 b) ^ 2 = Lo10 b ^ 2 by ring, show (-((Lo10_R : ℝ) / S)) ^ 2 = ((Lo10_R : ℝ) / S) ^ 2 by ring]
    refine (h1.trans_eq ?_).trans h2; push_cast; field_simp [hS.ne']
  have hc26 := ivMem_const_rat 26 1000 (by norm_num)
  have harg_lo : ((fdiv (26 * S) 1000 - cdiv (Lo10_L * Lo10_L) S : ℤ) : ℝ) / S ≤ 26 / 1000 - Lo10 b ^ 2 := by
    push_cast; rw [sub_div]; linarith [hc26.1, hLo10_sq_hi]
  have harg_hi : 26 / 1000 - Lo10 b ^ 2 ≤ ((cdiv (26 * S) 1000 - fdiv (Lo10_R * Lo10_R) S : ℤ) : ℝ) / S := by
    push_cast; rw [sub_div]; linarith [hc26.2, hLo10_sq_lo]
  have harg_hi_nn : 0 ≤ cdiv (26 * S) 1000 - fdiv (Lo10_R * Lo10_R) S := by
    have hnn : (0 : ℝ) ≤ ((cdiv (26 * S) 1000 - fdiv (Lo10_R * Lo10_R) S : ℤ) : ℝ) / S :=
      (sub_nonneg.mpr hlo10_sq_le).trans harg_hi
    have hmul := mul_nonneg hnn hS.le
    rw [div_mul_cancel₀ _ hS.ne'] at hmul
    exact_mod_cast hmul
  have hLo11_mem : IvMem (Lo11_L, Lo11_R) (Lo11 b) := by
    rw [← hLo11_L, ← hLo11_R]
    exact ⟨isqrtLo_sound (sub_nonneg.mpr hlo10_sq_le) harg_lo, isqrtHi_sound harg_hi_nn harg_hi⟩
  clear hLo11_L hLo11_R
  unfold IvMem at hLo00_mem hLo10_mem hLo11_mem ⊢
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (push_cast; field_simp [hS.ne'] at *; linarith)

end TruthMines.Results.AdderFourth.Regime1
