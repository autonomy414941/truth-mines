import TruthMines.UnitDistanceDensityThirteenDim.BesselDualBarrierMonotonicity

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensityThirteenDim

noncomputable section

/-! ## Section 4: Hypermetric Triangle Bound and All-Arity Pure Integer Hypermetrics in `ℝ¹³` -/

private lemma zDualSmooth_point_lt {n d num den : ℤ} (hd : 0 < d) (hden : 0 < den)
    (h : (zDualSmooth (zConst n d)).2 * den < num * zScale) :
    dualSmoothKernel ((n : ℝ) / (d : ℝ)) < (num : ℝ) / (den : ℝ) := by
  have hm := mem_zDualSmooth (mem_zConst n hd)
  have h_r : ((zDualSmooth (zConst n d)).2 : ℝ) * (den : ℝ) < (num : ℝ) * (zScale : ℝ) := by
    exact_mod_cast h
  have hden_r : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hS := zScale_real_pos
  rw [lt_div_iff₀ hden_r]
  have h1 : dualSmoothKernel ((n : ℝ) / (d : ℝ)) * (zScale : ℝ) * (den : ℝ) ≤
      ((zDualSmooth (zConst n d)).2 : ℝ) * (den : ℝ) :=
    mul_le_mul_of_nonneg_right hm.2 hden_r.le
  nlinarith

private lemma dualSmoothKernel_cs_lt_of_ge {r c1 c2 c5 target : ℝ}
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hc5 : 0 < c5)
    (hx1 : c1 < firstBesselRoot * r)
    (hx2 : c2 < secondBesselRoot * r)
    (hx5 : c5 < fifthBesselRoot * r)
    (hub : (890424 : ℝ) / 5000000000 +
      ((7062392 : ℝ) / 10 ^ 8) *
        (10395 * (1 / c1 ^ 6 + 15 / c1 ^ 8 + 315 / c1 ^ 10 + 945 / c1 ^ 11)) +
      ((27484822 : ℝ) / 10 ^ 8) *
        (10395 * (1 / c2 ^ 6 + 15 / c2 ^ 8 + 315 / c2 ^ 10 + 945 / c2 ^ 11)) +
      ((42936594 : ℝ) / 10 ^ 8) *
        (10395 * (1 / c5 ^ 6 + 15 / c5 ^ 8 + 315 / c5 ^ 10 + 945 / c5 ^ 11)) < target) :
    dualSmoothKernel r < target := by
  unfold dualSmoothKernel
  have ht1 : omegaThirteen (firstBesselRoot * r) ≤
      10395 * (1 / c1 ^ 6 + 15 / c1 ^ 8 + 315 / c1 ^ 10 + 945 / c1 ^ 11) :=
    (le_abs_self _).trans (omegaThirteen_cs_mono hc1 hx1)
  have ht2 : omegaThirteen (secondBesselRoot * r) ≤
      10395 * (1 / c2 ^ 6 + 15 / c2 ^ 8 + 315 / c2 ^ 10 + 945 / c2 ^ 11) :=
    (le_abs_self _).trans (omegaThirteen_cs_mono hc2 hx2)
  have ht5 : omegaThirteen (fifthBesselRoot * r) ≤
      10395 * (1 / c5 ^ 6 + 15 / c5 ^ 8 + 315 / c5 ^ 10 + 945 / c5 ^ 11) :=
    (le_abs_self _).trans (omegaThirteen_cs_mono hc5 hx5)
  have hw0 : wZeroAtom < (890424 : ℝ) / 5000000000 := besselDualOpt_lt
  have m1 : wFirstAtom * omegaThirteen (firstBesselRoot * r) ≤
      ((7062392 : ℝ) / 10 ^ 8) *
        (10395 * (1 / c1 ^ 6 + 15 / c1 ^ 8 + 315 / c1 ^ 10 + 945 / c1 ^ 11)) := by
    refine (mul_le_mul_of_nonneg_left ht1 wFirstAtom_pos.le).trans ?_
    exact mul_le_mul_of_nonneg_right wFirstAtom_bounds.2.le (by positivity)
  have m2 : wSecondAtom * omegaThirteen (secondBesselRoot * r) ≤
      ((27484822 : ℝ) / 10 ^ 8) *
        (10395 * (1 / c2 ^ 6 + 15 / c2 ^ 8 + 315 / c2 ^ 10 + 945 / c2 ^ 11)) := by
    refine (mul_le_mul_of_nonneg_left ht2 wSecondAtom_pos.le).trans ?_
    exact mul_le_mul_of_nonneg_right wSecondAtom_bounds.2.le (by positivity)
  have m5 : wFifthAtom * omegaThirteen (fifthBesselRoot * r) ≤
      ((42936594 : ℝ) / 10 ^ 8) *
        (10395 * (1 / c5 ^ 6 + 15 / c5 ^ 8 + 315 / c5 ^ 10 + 945 / c5 ^ 11)) := by
    refine (mul_le_mul_of_nonneg_left ht5 wFifthAtom_pos.le).trans ?_
    exact mul_le_mul_of_nonneg_right wFifthAtom_bounds.2.le (by positivity)
  linarith

theorem dualSmoothKernel_lt_fortyThree_thousandths_of_ge_fiftySeven {r : ℝ}
    (hr : (57 : ℝ) / 100 ≤ r) :
    dualSmoothKernel r < (43 : ℝ) / 1000 :=
  dualSmoothKernel_cs_lt_of_ge (c1 := 599 / 100) (c2 := 809 / 100) (c5 := 1382 / 100)
    (by norm_num) (by norm_num) (by norm_num)
    (by nlinarith [firstBesselRoot_gt])
    (by nlinarith [secondBesselRoot_gt])
    (by nlinarith [fifthBesselRoot_gt])
    (by norm_num)

theorem dualSmoothKernel_lt_wInf {r : ℝ} (hr : (30 : ℝ) / 100 ≤ r) :
    dualSmoothKernel r < wInfAtom := by
  have hwInf := wInfAtom_bounds.1
  rcases le_or_gt r ((57 : ℝ) / 100) with h57 | h57
  · have hmono := dualSmoothKernel_antitoneOn_zero_to_ninety
      ⟨by norm_num, by norm_num⟩ ⟨by linarith, h57.trans (by norm_num)⟩ hr
    have h30 : dualSmoothKernel ((30 : ℝ) / 100) < (216 : ℝ) / 1000 := by
      simpa using zDualSmooth_point_lt (n := 30) (d := 100) (num := 216) (den := 1000)
        (by decide) (by decide) (by decide +kernel)
    linarith
  · have hlt := dualSmoothKernel_lt_fortyThree_thousandths_of_ge_fiftySeven h57.le
    linarith

private def zTriNode (k : ℕ) : ZInt :=
  let v : ℤ := 2 * (k : ℤ) * (zScale / 100)
  zDualSmooth (v, v)

private def checkTriGridFast : Bool :=
  let tbl : Array ZInt := (List.range 22).toArray.map zTriNode
  (List.range 15).all fun i =>
    (List.range 10).all fun j =>
      if i + j ≤ 19 then
        (tbl.getD i (0, 0)).2 + (tbl.getD j (0, 0)).2 - (tbl.getD (i + j + 2) (0, 0)).1 < zScale
      else true

private theorem checkTriGridFast_true : checkTriGridFast = true := by decide +kernel

theorem dualSmoothKernel_tri_lt_one {a c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hd0 : |a - c| ≤ d) (hd1 : d ≤ a + c) :
    dualSmoothKernel a + dualSmoothKernel c - dualSmoothKernel d < 1 := by
  have hd_nn : 0 ≤ d := le_trans (abs_nonneg _) hd0
  have hG_le : ∀ r : ℝ, 0 ≤ r → dualSmoothKernel r ≤ 1 - wInfAtom := by
    intro r hr0
    rcases le_or_gt r ((43 : ℝ) / 100) with h43 | h43
    · have := dualSmoothKernel_antitoneOn_early ⟨le_rfl, by norm_num⟩ ⟨hr0, h43⟩ hr0
      linarith [dualSmoothKernel_zero]
    · have := dualSmoothKernel_lt_wInf (by linarith : (30 : ℝ) / 100 ≤ r)
      have hw := wInfAtom_bounds.2
      linarith
  rcases le_or_gt ((30 : ℝ) / 100) a with ha30 | ha30
  · have ha_lt := dualSmoothKernel_lt_wInf ha30
    have hc_le := hG_le c hc
    have hd_ge := dualSmoothKernel_nonneg d
    linarith
  · rcases le_or_gt ((30 : ℝ) / 100) c with hc30 | hc30
    · have hc_lt := dualSmoothKernel_lt_wInf hc30
      have ha_le := hG_le a ha
      have hd_ge := dualSmoothKernel_nonneg d
      linarith
    · wlog hca : c ≤ a generalizing a c
      · have h := this hc ha (by rw [abs_sub_comm]; exact hd0) (by linarith) hc30 ha30 (le_of_not_ge hca)
        linarith
      rcases le_or_gt ((20 : ℝ) / 100) c with hc20 | hc20
      · have ha20 : (20 : ℝ) / 100 ≤ a := le_trans hc20 hca
        have ha_le := dualSmoothKernel_antitoneOn_early ⟨by norm_num, by norm_num⟩
          ⟨by linarith, ha30.le.trans (by norm_num)⟩ ha20
        have hc_le := dualSmoothKernel_antitoneOn_early ⟨by norm_num, by norm_num⟩
          ⟨by linarith, hc30.le.trans (by norm_num)⟩ hc20
        have h20_r : dualSmoothKernel ((20 : ℝ) / 100) < (43 : ℝ) / 100 := by
          simpa using zDualSmooth_point_lt (n := 20) (d := 100) (num := 43) (den := 100)
            (by decide) (by decide) (by decide +kernel)
        have hd_ge := dualSmoothKernel_nonneg d
        linarith
      · have hidx_a : ∃ i : ℕ, i < 15 ∧ (2 * (i : ℝ)) / 100 ≤ a ∧ a ≤ (2 * (i : ℝ) + 2) / 100 := by
          let k : ℕ := Nat.floor (a * 50)
          have hk_nn : 0 ≤ a * 50 := by linarith
          have hk_lt : k < 15 := by
            have h1 : (k : ℝ) ≤ a * 50 := Nat.floor_le hk_nn
            have h2 : (k : ℝ) < 15 := by linarith
            exact_mod_cast h2
          refine ⟨k, hk_lt, ?_, ?_⟩
          · have := Nat.floor_le hk_nn; linarith
          · have := Nat.lt_floor_add_one (a * 50); linarith
        have hidx_c : ∃ j : ℕ, j < 10 ∧ (2 * (j : ℝ)) / 100 ≤ c ∧ c ≤ (2 * (j : ℝ) + 2) / 100 := by
          let k : ℕ := Nat.floor (c * 50)
          have hk_nn : 0 ≤ c * 50 := by linarith
          have hk_lt : k < 10 := by
            have h1 : (k : ℝ) ≤ c * 50 := Nat.floor_le hk_nn
            have h2 : (k : ℝ) < 10 := by linarith
            exact_mod_cast h2
          refine ⟨k, hk_lt, ?_, ?_⟩
          · have := Nat.floor_le hk_nn; linarith
          · have := Nat.lt_floor_add_one (c * 50); linarith
        rcases hidx_a with ⟨i, hi, ha0, ha1⟩
        rcases hidx_c with ⟨j, hj, hc0, hc1⟩
        have ha_mono : dualSmoothKernel a ≤ dualSmoothKernel ((2 * (i : ℝ)) / 100) :=
          dualSmoothKernel_antitoneOn_early
            ⟨by positivity, ha0.trans (ha30.le.trans (by norm_num))⟩
            ⟨ha, ha30.le.trans (by norm_num)⟩ ha0
        have hc_mono : dualSmoothKernel c ≤ dualSmoothKernel ((2 * (j : ℝ)) / 100) :=
          dualSmoothKernel_antitoneOn_early
            ⟨by positivity, hc0.trans (hc30.le.trans (by norm_num))⟩
            ⟨hc, hc30.le.trans (by norm_num)⟩ hc0
        by_cases hij19 : i + j ≤ 19
        · have hij_r : (i : ℝ) + (j : ℝ) ≤ 19 := by exact_mod_cast hij19
          have hac_hi42 : (2 * (i : ℝ) + 2 + 2 * (j : ℝ) + 2) / 100 ≤ 42 / 100 := by linarith
          have hac43 : a + c ≤ (43 : ℝ) / 100 := by linarith
          have hd_le : dualSmoothKernel (a + c) ≤ dualSmoothKernel d :=
            dualSmoothKernel_antitoneOn_early ⟨hd_nn, le_trans hd1 hac43⟩ ⟨by linarith, hac43⟩ hd1
          have hs_mono : dualSmoothKernel ((2 * (i : ℝ) + 2 + 2 * (j : ℝ) + 2) / 100) ≤
              dualSmoothKernel (a + c) :=
            dualSmoothKernel_antitoneOn_early ⟨by linarith, hac43⟩
              ⟨by positivity, hac_hi42.trans (by norm_num)⟩ (by linarith)
          have hchk := checkTriGridFast_true
          unfold checkTriGridFast at hchk
          simp only [List.all_eq_true, List.mem_range] at hchk
          have hcell_if := hchk i hi j hj
          simp only [hij19, ↓reduceIte, decide_eq_true_eq] at hcell_if
          have hget : ∀ k < 22, ((List.range 22).toArray.map zTriNode).getD k (0, 0) = zTriNode k := by
            intro k hk; simp [Array.getD, hk]
          rw [hget i (by omega), hget j (by omega), hget (i + j + 2) (by omega)] at hcell_if
          have hcell : (zDualSmooth (2 * (i : ℤ) * (zScale / 100), 2 * (i : ℤ) * (zScale / 100))).2 +
              (zDualSmooth (2 * (j : ℤ) * (zScale / 100), 2 * (j : ℤ) * (zScale / 100))).2 -
              (zDualSmooth ((2 * (i : ℤ) + 2 + 2 * (j : ℤ) + 2) * (zScale / 100),
                (2 * (i : ℤ) + 2 + 2 * (j : ℤ) + 2) * (zScale / 100))).1 < zScale := by
            dsimp only [zTriNode] at hcell_if
            have h12 : (2 * (i : ℤ) + 2 + 2 * (j : ℤ) + 2) = 2 * ((i + j + 2 : ℕ) : ℤ) := by
              push_cast; ring
            rw [h12]; exact hcell_if
          have hstep : ((zScale / 100 : ℤ) : ℝ) = (zScale : ℝ) / 100 := by
            dsimp [zScale]; norm_num
          have hma := mem_zDualSmooth (r := (2 * (i : ℝ)) / 100)
            (R := (2 * (i : ℤ) * (zScale / 100), 2 * (i : ℤ) * (zScale / 100)))
            ⟨by push_cast; rw [hstep]; linarith, by push_cast; rw [hstep]; linarith⟩
          have hmc := mem_zDualSmooth (r := (2 * (j : ℝ)) / 100)
            (R := (2 * (j : ℤ) * (zScale / 100), 2 * (j : ℤ) * (zScale / 100)))
            ⟨by push_cast; rw [hstep]; linarith, by push_cast; rw [hstep]; linarith⟩
          have hms := mem_zDualSmooth (r := (2 * (i : ℝ) + 2 + 2 * (j : ℝ) + 2) / 100)
            (R := ((2 * (i : ℤ) + 2 + 2 * (j : ℤ) + 2) * (zScale / 100),
                   (2 * (i : ℤ) + 2 + 2 * (j : ℤ) + 2) * (zScale / 100)))
            ⟨by push_cast; rw [hstep]; linarith, by push_cast; rw [hstep]; linarith⟩
          have hcell_r :
              ((zDualSmooth (2 * (i : ℤ) * (zScale / 100), 2 * (i : ℤ) * (zScale / 100))).2 : ℝ) +
              ((zDualSmooth (2 * (j : ℤ) * (zScale / 100), 2 * (j : ℤ) * (zScale / 100))).2 : ℝ) -
              ((zDualSmooth ((2 * (i : ℤ) + 2 + 2 * (j : ℤ) + 2) * (zScale / 100),
                (2 * (i : ℤ) + 2 + 2 * (j : ℤ) + 2) * (zScale / 100))).1 : ℝ) < (zScale : ℝ) := by
            exact_mod_cast hcell
          have hS := zScale_real_pos
          have hmul_lt : (dualSmoothKernel a + dualSmoothKernel c - dualSmoothKernel d) * (zScale : ℝ) <
              1 * (zScale : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_right ha_mono hS.le
            have h2 := mul_le_mul_of_nonneg_right hc_mono hS.le
            have h3 := mul_le_mul_of_nonneg_right (hs_mono.trans hd_le) hS.le
            linarith only [hma.2, hmc.2, hms.1, hcell_r, h1, h2, h3]
          exact lt_of_mul_lt_mul_right hmul_lt hS.le
        · have hi11 : (11 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 11 ≤ i)
          have hj6 : (6 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 6 ≤ j)
          have ha22 : (22 : ℝ) / 100 ≤ a := by linarith only [ha0, hi11]
          have hc12 : (12 : ℝ) / 100 ≤ c := by linarith only [hc0, hj6]
          have ha_le22 := dualSmoothKernel_antitoneOn_early ⟨by norm_num, by norm_num⟩
            ⟨ha, ha30.le.trans (by norm_num)⟩ ha22
          have hc_le12 := dualSmoothKernel_antitoneOn_early ⟨by norm_num, by norm_num⟩
            ⟨hc, hc30.le.trans (by norm_num)⟩ hc12
          have hr22 : dualSmoothKernel ((22 : ℝ) / 100) < (375 : ℝ) / 1000 := by
            simpa using zDualSmooth_point_lt (n := 22) (d := 100) (num := 375) (den := 1000)
              (by decide) (by decide) (by decide +kernel)
          have hr12 : dualSmoothKernel ((12 : ℝ) / 100) < (620 : ℝ) / 1000 := by
            simpa using zDualSmooth_point_lt (n := 12) (d := 100) (num := 620) (den := 1000)
              (by decide) (by decide) (by decide +kernel)
          have hd_ge := dualSmoothKernel_nonneg d
          linarith only [ha_le22, hc_le12, hr22, hr12, hd_ge]

/-- **All-Arity Pure Integer Hypermetric Theorem for `F₁₃*` (Resolution of Crocker 2026 at `d = 13`)**:
For **every** arity `m : ℕ`, **every** pure integer hypermetric vector `b : Fin m → ℤ` with
`∑ i, b i = 1`, and **every** point configuration `pts : Fin m → SpaceThirteen`, the five-atom
primal kernel `dualNormCorr` satisfies
`0 ≤ ∑ i, ∑ j, (if i = j then ((b i : ℝ)^2 - (b i : ℝ))/2 else ((b i : ℝ) * (b j : ℝ))/2) * dualNormCorr (dist (pts i) (pts j))`. -/
theorem allArityHypermetric_dualNormCorr {m : ℕ} (b : Fin m → ℤ) (hb : (∑ i, b i) = 1)
    (pts : Fin m → SpaceThirteen) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m,
      (if i = j then ((b i : ℝ) ^ 2 - (b i : ℝ)) / 2 else ((b i : ℝ) * (b j : ℝ)) / 2) *
        dualNormCorr (dist (pts i) (pts j)) := by
  have hS_eq :
      (∑ i : Fin m, ∑ j : Fin m,
        (if i = j then ((b i : ℝ) ^ 2 - (b i : ℝ)) / 2 else ((b i : ℝ) * (b j : ℝ)) / 2) *
          dualNormCorr (dist (pts i) (pts j))) =
      ((∑ i : Fin m, ∑ j : Fin m, (b i : ℝ) * (b j : ℝ) * dualNormCorr (dist (pts i) (pts j))) - 1) / 2 := by
    have hsum_b : (∑ i : Fin m, (b i : ℝ)) = 1 := by exact_mod_cast hb
    have hdiff :
        (∑ i : Fin m, ∑ j : Fin m,
          (if i = j then ((b i : ℝ) ^ 2 - (b i : ℝ)) / 2 else ((b i : ℝ) * (b j : ℝ)) / 2) *
            dualNormCorr (dist (pts i) (pts j))) -
        (∑ i : Fin m, ∑ j : Fin m,
          ((b i : ℝ) * (b j : ℝ) * dualNormCorr (dist (pts i) (pts j))) / 2) =
        -(∑ i : Fin m, (b i : ℝ)) / 2 := by
      rw [← Finset.sum_sub_distrib]
      have hrow : ∀ i : Fin m,
          (∑ j : Fin m,
            ((if i = j then ((b i : ℝ) ^ 2 - (b i : ℝ)) / 2 else ((b i : ℝ) * (b j : ℝ)) / 2) *
              dualNormCorr (dist (pts i) (pts j)) -
             ((b i : ℝ) * (b j : ℝ) * dualNormCorr (dist (pts i) (pts j))) / 2)) =
          -(b i : ℝ) / 2 := by
        intro i
        rw [Finset.sum_eq_single i]
        · simp [dualNormCorr_zero]; ring
        · intro j _ hji; simp [Ne.symm hji]; ring
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [← Finset.sum_sub_distrib, hrow]
      rw [← Finset.sum_div, Finset.sum_neg_distrib]
    have hhalf :
        (∑ i : Fin m, ∑ j : Fin m,
          ((b i : ℝ) * (b j : ℝ) * dualNormCorr (dist (pts i) (pts j))) / 2) =
        (∑ i : Fin m, ∑ j : Fin m, (b i : ℝ) * (b j : ℝ) * dualNormCorr (dist (pts i) (pts j))) / 2 := by
      simp_rw [← Finset.sum_div]
    linarith
  rw [hS_eq]
  suffices h : 1 ≤ ∑ i : Fin m, ∑ j : Fin m,
      (b i : ℝ) * (b j : ℝ) * dualNormCorr (dist (pts i) (pts j)) by linarith
  let U : Finset SpaceThirteen := Finset.univ.image pts
  let c : SpaceThirteen → ℤ := fun x => ∑ i ∈ Finset.univ.filter (fun i => pts i = x), b i
  have hc_sum : (∑ x ∈ U, c x) = 1 := by
    dsimp only [U, c]
    rw [← hb]
    exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image pts)
      (g := pts) (fun i _ => Finset.mem_image_of_mem pts (Finset.mem_univ i)) b
  have hsmooth_nonneg :
      wZeroAtom ≤ ∑ i : Fin m, ∑ j : Fin m,
        (b i : ℝ) * (b j : ℝ) * dualSmoothKernel (dist (pts i) (pts j)) := by
    have hdecomp :
        (∑ i : Fin m, ∑ j : Fin m, (b i : ℝ) * (b j : ℝ) * dualSmoothKernel (dist (pts i) (pts j))) =
        wZeroAtom * (∑ i : Fin m, (b i : ℝ)) ^ 2 +
        wFirstAtom * (∑ i : Fin m, ∑ j : Fin m,
          (b i : ℝ) * (b j : ℝ) * omegaThirteen (firstBesselRoot * dist (pts i) (pts j))) +
        wSecondAtom * (∑ i : Fin m, ∑ j : Fin m,
          (b i : ℝ) * (b j : ℝ) * omegaThirteen (secondBesselRoot * dist (pts i) (pts j))) +
        wFifthAtom * (∑ i : Fin m, ∑ j : Fin m,
          (b i : ℝ) * (b j : ℝ) * omegaThirteen (fifthBesselRoot * dist (pts i) (pts j))) := by
      simp only [dualSmoothKernel, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · congr 1
        · congr 1
          · rw [sq, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hdecomp]
    have hsum_b : (∑ i : Fin m, (b i : ℝ)) = 1 := by exact_mod_cast hb
    have hpsd1 := omegaThirteen_matrix_posSemidef firstBesselRoot_pos.le pts (fun i => (b i : ℝ))
    have hpsd2 := omegaThirteen_matrix_posSemidef secondBesselRoot_pos.le pts (fun i => (b i : ℝ))
    have hpsd5 := omegaThirteen_matrix_posSemidef fifthBesselRoot_pos.le pts (fun i => (b i : ℝ))
    have hw1 := wFirstAtom_pos.le
    have hw2 := wSecondAtom_pos.le
    have hw5 := wFifthAtom_pos.le
    rw [hsum_b, one_pow, mul_one]
    nlinarith [mul_nonneg hw1 hpsd1, mul_nonneg hw2 hpsd2, mul_nonneg hw5 hpsd5]
  have hdiag_eq :
      (∑ i : Fin m, ∑ j : Fin m,
        (b i : ℝ) * (b j : ℝ) * (if dist (pts i) (pts j) = 0 then wInfAtom else 0)) =
      wInfAtom * ∑ x ∈ U, (c x : ℝ) ^ 2 := by
    have h_if : ∀ i j : Fin m, (if dist (pts i) (pts j) = 0 then wInfAtom else 0) =
        if pts i = pts j then wInfAtom else 0 := fun i j => by simp [dist_eq_zero]
    simp_rw [h_if]
    have hfib : ∀ x : SpaceThirteen, (c x : ℝ) ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i => pts i = x),
          ∑ j ∈ Finset.univ.filter (fun j => pts j = x), (b i : ℝ) * (b j : ℝ) := by
      intro x
      have hcR : (c x : ℝ) = ∑ i ∈ Finset.univ.filter (fun i => pts i = x), (b i : ℝ) := by
        dsimp [c]; push_cast; rfl
      rw [hcR, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    rw [Finset.mul_sum]
    simp_rw [hfib, Finset.mul_sum]
    have h_lhs :
        (∑ i : Fin m, ∑ j : Fin m, (b i : ℝ) * (b j : ℝ) * (if pts i = pts j then wInfAtom else 0)) =
        ∑ i : Fin m, ∑ j : Fin m, (if pts i = pts j then wInfAtom * ((b i : ℝ) * (b j : ℝ)) else 0) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [h_lhs]
    symm
    calc ∑ x ∈ U, ∑ i ∈ Finset.univ.filter (fun i => pts i = x),
          ∑ j ∈ Finset.univ.filter (fun j => pts j = x), wInfAtom * ((b i : ℝ) * (b j : ℝ))
        = ∑ x ∈ U, ∑ i ∈ Finset.univ.filter (fun i => pts i = x),
            ∑ j : Fin m, (if pts j = x then wInfAtom * ((b i : ℝ) * (b j : ℝ)) else 0) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_filter]
      _ = ∑ x ∈ U, ∑ i ∈ Finset.univ.filter (fun i => pts i = x),
            ∑ j : Fin m, (if pts i = pts j then wInfAtom * ((b i : ℝ) * (b j : ℝ)) else 0) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i hi => ?_
          have hpx : pts i = x := (Finset.mem_filter.mp hi).2
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hpx]
          by_cases hxj : x = pts j
          · simp [hxj]
          · simp [hxj, Ne.symm hxj]
      _ = ∑ i : Fin m, ∑ j : Fin m, (if pts i = pts j then wInfAtom * ((b i : ℝ) * (b j : ℝ)) else 0) := by
          dsimp only [U]
          exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image pts)
            (g := pts) (fun i _ => Finset.mem_image_of_mem pts (Finset.mem_univ i))
            (fun i => ∑ j : Fin m, if pts i = pts j then wInfAtom * ((b i : ℝ) * (b j : ℝ)) else 0)
  have hsplit :
      (∑ i : Fin m, ∑ j : Fin m, (b i : ℝ) * (b j : ℝ) * dualNormCorr (dist (pts i) (pts j))) =
      (∑ i : Fin m, ∑ j : Fin m, (b i : ℝ) * (b j : ℝ) * dualSmoothKernel (dist (pts i) (pts j))) +
      (∑ i : Fin m, ∑ j : Fin m, (b i : ℝ) * (b j : ℝ) * (if dist (pts i) (pts j) = 0 then wInfAtom else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hd : dist (pts i) (pts j) = 0
    · simp only [hd, dualNormCorr_zero, ↓reduceIte]
      rw [dualSmoothKernel_zero]; ring
    · simp [dualNormCorr_eq_dualSmoothKernel hd, hd]
  have h_rew :
      (∑ i : Fin m, ∑ j : Fin m, (b i : ℝ) * (b j : ℝ) * dualNormCorr (dist (pts i) (pts j))) =
      ∑ x ∈ U, ∑ y ∈ U, (c x : ℝ) * (c y : ℝ) * dualNormCorr (dist x y) := by
    have h1 : ∀ y : SpaceThirteen, (c y : ℝ) = ∑ j ∈ Finset.univ.filter (fun j => pts j = y), (b j : ℝ) := by
      intro y; dsimp [c]; push_cast; rfl
    calc ∑ i : Fin m, ∑ j : Fin m, (b i : ℝ) * (b j : ℝ) * dualNormCorr (dist (pts i) (pts j))
        = ∑ x ∈ U, ∑ i ∈ Finset.univ.filter (fun i => pts i = x),
            ∑ j : Fin m, (b i : ℝ) * (b j : ℝ) * dualNormCorr (dist x (pts j)) := by
          rw [← Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem pts (Finset.mem_univ i))]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i hi => ?_
          have hpx : pts i = x := (Finset.mem_filter.mp hi).2
          simp_rw [hpx]
      _ = ∑ x ∈ U, ∑ i ∈ Finset.univ.filter (fun i => pts i = x),
            ∑ y ∈ U, ∑ j ∈ Finset.univ.filter (fun j => pts j = y),
              (b i : ℝ) * (b j : ℝ) * dualNormCorr (dist x y) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_image_of_mem pts (Finset.mem_univ j))]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j hj => ?_
          have hpy : pts j = y := (Finset.mem_filter.mp hj).2
          simp_rw [hpy]
      _ = ∑ x ∈ U, ∑ y ∈ U, (c x : ℝ) * (c y : ℝ) * dualNormCorr (dist x y) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [mul_assoc, h1 x, h1 y, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  let S2 : ℤ := ∑ x ∈ U, c x ^ 2
  have hS2_odd : S2 % 2 = 1 := by
    have hmod : (∑ x ∈ U, (c x ^ 2 - c x)) % 2 = 0 := by
      have : ∀ x : SpaceThirteen, (c x ^ 2 - c x) % 2 = 0 := fun x => by
        have h : c x ^ 2 - c x = c x * (c x - 1) := by ring
        rw [h, Int.mul_emod]
        rcases Int.emod_two_eq_zero_or_one (c x) with h0 | h0 <;> simp [h0, Int.sub_emod]
      rw [Finset.sum_int_mod]
      simp [this]
    have hsub : S2 - 1 = ∑ x ∈ U, (c x ^ 2 - c x) := by
      dsimp [S2]; rw [Finset.sum_sub_distrib, hc_sum]
    omega
  have hS2_pos : 1 ≤ S2 := by
    have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun x _ => sq_nonneg (c x)
    omega
  rcases eq_or_lt_of_le hS2_pos with h1 | hgt1
  · have h_exists : ∃ x0 ∈ U, c x0 = 1 ∧ ∀ x ∈ U, x ≠ x0 → c x = 0 := by
      have hsum1 : ∑ x ∈ U, c x ^ 2 = 1 := h1.symm
      have h_ne0 : ∃ x0 ∈ U, c x0 ≠ 0 := by
        by_contra h
        simp only [not_exists, not_and, ne_eq, not_not] at h
        have : ∑ x ∈ U, c x ^ 2 = 0 := Finset.sum_eq_zero fun x hx => by simp [h x hx]
        omega
      rcases h_ne0 with ⟨x0, hx0, hcx0⟩
      have hcx0_sq : c x0 ^ 2 = 1 := by
        have hle : c x0 ^ 2 ≤ ∑ x ∈ U, c x ^ 2 :=
          Finset.single_le_sum (fun x _ => sq_nonneg (c x)) hx0
        have hnz : c x0 ^ 2 ≠ 0 := pow_ne_zero 2 hcx0
        have hnn : 0 ≤ c x0 ^ 2 := sq_nonneg (c x0)
        omega
      have hrest : ∀ x ∈ U, x ≠ x0 → c x = 0 := by
        intro x hx hne
        have hsum_split := Finset.add_sum_erase U (fun y => c y ^ 2) hx0
        rw [hsum1, hcx0_sq] at hsum_split
        have h0 : ∑ y ∈ U.erase x0, c y ^ 2 = 0 := by omega
        have hmem : x ∈ U.erase x0 := Finset.mem_erase.mpr ⟨hne, hx⟩
        have hsq0 : c x ^ 2 = 0 := by
          have := Finset.single_le_sum (fun y _ => sq_nonneg (c y)) hmem
          have := sq_nonneg (c x)
          omega
        exact sq_eq_zero_iff.mp hsq0
      have hcx0_1 : c x0 = 1 := by
        have hsum_c := Finset.add_sum_erase U c hx0
        have h0 : ∑ y ∈ U.erase x0, c y = 0 :=
          Finset.sum_eq_zero fun y hy => hrest y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)
        rw [hc_sum, h0, add_zero] at hsum_c
        exact hsum_c
      exact ⟨x0, hx0, hcx0_1, hrest⟩
    rcases h_exists with ⟨x0, hx0, hcx0, hrest⟩
    rw [h_rew]
    have houter : (∑ x ∈ U, ∑ y ∈ U, (c x : ℝ) * (c y : ℝ) * dualNormCorr (dist x y)) =
        ∑ y ∈ U, (c x0 : ℝ) * (c y : ℝ) * dualNormCorr (dist x0 y) :=
      Finset.sum_eq_single x0
        (fun x hx hne => Finset.sum_eq_zero fun y _ => by simp [hrest x hx hne])
        (fun hx => absurd hx0 hx)
    rw [houter, Finset.sum_eq_single x0
      (fun y hy hne => by simp [hrest y hy hne])
      (fun hx => absurd hx0 hx)]
    simp [hcx0, dist_self, dualNormCorr_zero]
  · rcases (by omega : S2 = 3 ∨ 5 ≤ S2) with h3 | h5
    · have hc_bound : ∀ x ∈ U, c x = 0 ∨ c x = 1 ∨ c x = -1 := by
        intro x hx
        have hle : c x ^ 2 ≤ 3 := by
          calc c x ^ 2 ≤ ∑ y ∈ U, c y ^ 2 := Finset.single_le_sum (fun y _ => sq_nonneg (c y)) hx
            _ = 3 := h3
        have hhi : c x ≤ 1 := by
          by_contra h
          have h2 : 2 ≤ c x := by omega
          nlinarith only [hle, h2]
        have hlo : -1 ≤ c x := by
          by_contra h
          have h2 : c x ≤ -2 := by omega
          nlinarith only [hle, h2]
        omega
      let U1 : Finset SpaceThirteen := U.filter (fun x => c x = 1)
      let Um1 : Finset SpaceThirteen := U.filter (fun x => c x = -1)
      have h_sum_c : (∑ x ∈ U, c x) = (U1.card : ℤ) - (Um1.card : ℤ) := by
        have h1 : (∑ x ∈ U, c x) = (∑ x ∈ U, (if c x = 1 then (1 : ℤ) else 0)) -
            (∑ x ∈ U, (if c x = -1 then (1 : ℤ) else 0)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          rcases hc_bound x hx with h0 | h0 | h0 <;> simp [h0]
        rw [h1]; simp [U1, Um1, Finset.sum_boole]
      have h_sum_sq : (∑ x ∈ U, c x ^ 2) = (U1.card : ℤ) + (Um1.card : ℤ) := by
        have h1 : (∑ x ∈ U, c x ^ 2) = (∑ x ∈ U, (if c x = 1 then (1 : ℤ) else 0)) +
            (∑ x ∈ U, (if c x = -1 then (1 : ℤ) else 0)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          rcases hc_bound x hx with h0 | h0 | h0 <;> simp [h0]
        rw [h1]; simp [U1, Um1, Finset.sum_boole]
      have hU1_card : U1.card = 2 := by omega
      have hUm1_card : Um1.card = 1 := by omega
      rcases Finset.card_eq_two.mp hU1_card with ⟨x1, x2, hx12, hU1_eq⟩
      rcases Finset.card_eq_one.mp hUm1_card with ⟨x3, hUm1_eq⟩
      have hx1_mem : x1 ∈ U.filter (fun x => c x = 1) := by
        change x1 ∈ U1; rw [hU1_eq]; exact Finset.mem_insert_self x1 {x2}
      have hx2_mem : x2 ∈ U.filter (fun x => c x = 1) := by
        change x2 ∈ U1; rw [hU1_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x2)
      have hx3_mem : x3 ∈ U.filter (fun x => c x = -1) := by
        change x3 ∈ Um1; rw [hUm1_eq]; exact Finset.mem_singleton_self x3
      have hx1U : x1 ∈ U := (Finset.mem_filter.mp hx1_mem).1
      have hx2U : x2 ∈ U := (Finset.mem_filter.mp hx2_mem).1
      have hx3U : x3 ∈ U := (Finset.mem_filter.mp hx3_mem).1
      have hcx1 : c x1 = 1 := (Finset.mem_filter.mp hx1_mem).2
      have hcx2 : c x2 = 1 := (Finset.mem_filter.mp hx2_mem).2
      have hcx3 : c x3 = -1 := (Finset.mem_filter.mp hx3_mem).2
      have hx13 : x1 ≠ x3 := fun h => by rw [h] at hcx1; omega
      have hx23 : x2 ≠ x3 := fun h => by rw [h] at hcx2; omega
      have hrest : ∀ x ∈ U, x ≠ x1 → x ≠ x2 → x ≠ x3 → c x = 0 := by
        intro x hx hne1 hne2 hne3
        rcases hc_bound x hx with h0 | h0 | h0
        · exact h0
        · have hxU1 : x ∈ U1 := Finset.mem_filter.mpr ⟨hx, h0⟩
          rw [hU1_eq] at hxU1
          rcases Finset.mem_insert.mp hxU1 with rfl | hx2
          · exact absurd rfl hne1
          · exact absurd (Finset.mem_singleton.mp hx2) hne2
        · have hxUm1 : x ∈ Um1 := Finset.mem_filter.mpr ⟨hx, h0⟩
          rw [hUm1_eq] at hxUm1
          exact absurd (Finset.mem_singleton.mp hxUm1) hne3
      have hsub3 : ({x1, x2, x3} : Finset SpaceThirteen) ⊆ U := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hx1U
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hx2U
          · rw [Finset.mem_singleton.mp hx]; exact hx3U
      have hrow_reduce : ∀ f : SpaceThirteen → ℝ, (∀ x ∈ U, x ≠ x1 → x ≠ x2 → x ≠ x3 → f x = 0) →
          ∑ x ∈ U, f x = f x1 + f x2 + f x3 := by
        intro f hf
        rw [← Finset.sum_subset hsub3]
        · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
          · ring
          · simp [hx23]
          · simp [hx12, hx13]
        · intro x hx hxnot
          apply hf x hx
          · intro h; subst h; exact hxnot (Finset.mem_insert_self _ _)
          · intro h; subst h; exact hxnot (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · intro h; subst h; exact hxnot (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      rw [h_rew]
      have houter : (∑ x ∈ U, ∑ y ∈ U, (c x : ℝ) * (c y : ℝ) * dualNormCorr (dist x y)) =
          (∑ y ∈ U, (c x1 : ℝ) * (c y : ℝ) * dualNormCorr (dist x1 y)) +
          (∑ y ∈ U, (c x2 : ℝ) * (c y : ℝ) * dualNormCorr (dist x2 y)) +
          (∑ y ∈ U, (c x3 : ℝ) * (c y : ℝ) * dualNormCorr (dist x3 y)) :=
        hrow_reduce _ fun x hx h1 h2 h3 => Finset.sum_eq_zero fun y _ => by simp [hrest x hx h1 h2 h3]
      have hinner : ∀ x : SpaceThirteen,
          (∑ y ∈ U, (c x : ℝ) * (c y : ℝ) * dualNormCorr (dist x y)) =
          (c x : ℝ) * (c x1 : ℝ) * dualNormCorr (dist x x1) +
          (c x : ℝ) * (c x2 : ℝ) * dualNormCorr (dist x x2) +
          (c x : ℝ) * (c x3 : ℝ) * dualNormCorr (dist x x3) := fun x =>
        hrow_reduce _ fun y hy h1 h2 h3 => by simp [hrest y hy h1 h2 h3]
      rw [houter, hinner x1, hinner x2, hinner x3]
      simp only [hcx1, hcx2, hcx3, Int.cast_one, Int.cast_neg, dist_self, dualNormCorr_zero]
      have hd12_pos : dist x1 x2 ≠ 0 := dist_ne_zero.mpr hx12
      have hd13_pos : dist x1 x3 ≠ 0 := dist_ne_zero.mpr hx13
      have hd23_pos : dist x2 x3 ≠ 0 := dist_ne_zero.mpr hx23
      rw [dist_comm x2 x1, dist_comm x3 x1, dist_comm x3 x2]
      rw [dualNormCorr_eq_dualSmoothKernel hd12_pos,
          dualNormCorr_eq_dualSmoothKernel hd13_pos,
          dualNormCorr_eq_dualSmoothKernel hd23_pos]
      have htri := dualSmoothKernel_tri_lt_one (a := dist x1 x3) (c := dist x2 x3) (d := dist x1 x2)
        dist_nonneg dist_nonneg
        (abs_le.mpr
          ⟨by have h := dist_triangle x2 x1 x3; rw [dist_comm x2 x1] at h; linarith only [h],
           by have h := dist_triangle x1 x2 x3; linarith only [h]⟩)
        (by have h := dist_triangle x1 x3 x2; rw [dist_comm x3 x2] at h; linarith only [h])
      linarith
    · rw [hsplit, hdiag_eq]
      have hw0 := besselDualOpt_gt; change (1780847 : ℝ) / 10 ^ 10 < wZeroAtom at hw0
      have hwInf := wInfAtom_bounds.1
      have hS2_r : (5 : ℝ) ≤ ∑ x ∈ U, (c x : ℝ) ^ 2 := by exact_mod_cast h5
      have hwInf_nn := wInfAtom_pos.le
      nlinarith [hsmooth_nonneg, hS2_r, hwInf, hw0]

/-! ### Planar Embedding and Nonnegativity of All Pure Planar Integer Hypermetric Cuts -/

/-- Canonical isometric embedding `(x, y) ↦ x e₀ + y e₁` of `ℝ × ℝ` into `SpaceThirteen`. -/
def embedPlanarThirteenDim (p : ℝ × ℝ) : SpaceThirteen :=
  p.1 • eZero + p.2 • eOne

theorem dist_embedPlanarThirteenDim (p q : ℝ × ℝ) :
    dist (embedPlanarThirteenDim p) (embedPlanarThirteenDim q) =
      Real.sqrt ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) := by
  rw [dist_eq_norm]
  have hsub : embedPlanarThirteenDim p - embedPlanarThirteenDim q =
      (p.1 - q.1) • eZero + (p.2 - q.2) • eOne := by
    unfold embedPlanarThirteenDim
    rw [sub_smul, sub_smul]; abel
  rw [hsub]
  have he10 : inner ℝ eZero eOne = 0 := by
    rw [real_inner_comm, inner_eOne, eZero_one]
  have hsq : ‖(p.1 - q.1) • eZero + (p.2 - q.2) • eOne‖ ^ 2 =
      (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, norm_eZero, norm_eOne,
      real_inner_smul_left, real_inner_smul_right, he10]
    simp only [mul_one, mul_zero, add_zero, Real.norm_eq_abs, sq_abs]; ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- **Planar Pure Integer Hypermetric Cut Nonnegativity under `dualNormCorr`**:
Every `PlanarHypermetricCut` `C` of arbitrary arity with `(∑ i, C.b i) = 1` has nonnegative
primal expectation under `dualNormCorr`. -/
theorem planarHypermetricCut_dualNormCorr_nonneg (C : PlanarHypermetricCut)
    (hb : (∑ i : Fin C.arity, C.b i) = 1) :
    0 ≤ ∑ i : Fin C.arity, ∑ j : Fin C.arity,
      C.coeff i j * dualNormCorr (C.pairDist i j) := by
  have h := allArityHypermetric_dualNormCorr C.b hb (fun i => embedPlanarThirteenDim (C.pts i))
  refine le_trans h (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold PlanarHypermetricCut.pairDist
  rw [dist_embedPlanarThirteenDim]
  rfl

/-! ## Section 5: Exact Minimax Dual Optimality of `besselDualOpt` -/

theorem wSum_omegaThirteen :
    wZeroAtom + wFirstAtom * omegaThirteen firstBesselRoot +
      wSecondAtom * omegaThirteen secondBesselRoot +
      wFifthAtom * omegaThirteen fifthBesselRoot = 0 := by
  simpa [dualSmoothKernel, mul_one] using dualSmoothKernel_one

theorem wSum_omegaEleven :
    wZeroAtom + wFirstAtom * omegaEleven firstBesselRoot +
      wSecondAtom * omegaEleven secondBesselRoot +
      wFifthAtom * omegaEleven fifthBesselRoot = 0 := by
  have h1 := omegaEleven_sub_omegaThirteen_eq_omegaFifteen firstBesselRoot
  have h2 := omegaEleven_sub_omegaThirteen_eq_omegaFifteen secondBesselRoot
  have h5 := omegaEleven_sub_omegaThirteen_eq_omegaFifteen fifthBesselRoot
  rw [omegaFifteen_firstBesselRoot, mul_zero] at h1
  rw [omegaFifteen_secondBesselRoot, mul_zero] at h2
  rw [omegaFifteen_fifthBesselRoot, mul_zero] at h5
  linear_combination wSum_omegaThirteen + wFirstAtom * h1 + wSecondAtom * h2 + wFifthAtom * h5

theorem wSum_omegaNine :
    wZeroAtom + wFirstAtom * omegaNine firstBesselRoot +
      wSecondAtom * omegaNine secondBesselRoot +
      wFifthAtom * omegaNine fifthBesselRoot = 0 := by
  have h1 := omegaNine_sub_omegaEleven_eq_omegaThirteen firstBesselRoot
  have h2 := omegaNine_sub_omegaEleven_eq_omegaThirteen secondBesselRoot
  have h5 := omegaNine_sub_omegaEleven_eq_omegaThirteen fifthBesselRoot
  linear_combination wSum_omegaEleven - (1 / 99) * wSum_sq_omegaThirteen +
    wFirstAtom * h1 + wSecondAtom * h2 + wFifthAtom * h5

private lemma wSum_sq_omegaEleven :
    wFirstAtom * firstBesselRoot ^ 2 * omegaEleven firstBesselRoot +
      wSecondAtom * secondBesselRoot ^ 2 * omegaEleven secondBesselRoot +
      wFifthAtom * fifthBesselRoot ^ 2 * omegaEleven fifthBesselRoot = 0 := by
  have h1 := omegaEleven_sub_omegaThirteen_eq_omegaFifteen firstBesselRoot
  have h2 := omegaEleven_sub_omegaThirteen_eq_omegaFifteen secondBesselRoot
  have h5 := omegaEleven_sub_omegaThirteen_eq_omegaFifteen fifthBesselRoot
  rw [omegaFifteen_firstBesselRoot, mul_zero] at h1
  rw [omegaFifteen_secondBesselRoot, mul_zero] at h2
  rw [omegaFifteen_fifthBesselRoot, mul_zero] at h5
  linear_combination wSum_sq_omegaThirteen +
    wFirstAtom * firstBesselRoot ^ 2 * h1 +
    wSecondAtom * secondBesselRoot ^ 2 * h2 +
    wFifthAtom * fifthBesselRoot ^ 2 * h5

private lemma wSum_powFour_omegaEleven :
    wFirstAtom * firstBesselRoot ^ 4 * omegaEleven firstBesselRoot +
      wSecondAtom * secondBesselRoot ^ 4 * omegaEleven secondBesselRoot +
      wFifthAtom * fifthBesselRoot ^ 4 * omegaEleven fifthBesselRoot = 0 := by
  have h1 := omegaEleven_sub_omegaThirteen_eq_omegaFifteen firstBesselRoot
  have h2 := omegaEleven_sub_omegaThirteen_eq_omegaFifteen secondBesselRoot
  have h5 := omegaEleven_sub_omegaThirteen_eq_omegaFifteen fifthBesselRoot
  rw [omegaFifteen_firstBesselRoot, mul_zero] at h1
  rw [omegaFifteen_secondBesselRoot, mul_zero] at h2
  rw [omegaFifteen_fifthBesselRoot, mul_zero] at h5
  linear_combination wSum_powFour_omegaThirteen +
    wFirstAtom * firstBesselRoot ^ 4 * h1 +
    wSecondAtom * secondBesselRoot ^ 4 * h2 +
    wFifthAtom * fifthBesselRoot ^ 4 * h5

theorem wSum_omegaSeven :
    wZeroAtom + wFirstAtom * omegaSeven firstBesselRoot +
      wSecondAtom * omegaSeven secondBesselRoot +
      wFifthAtom * omegaSeven fifthBesselRoot = 0 := by
  have h1 := omegaSeven_sub_omegaNine_eq_omegaEleven firstBesselRoot
  have h2 := omegaSeven_sub_omegaNine_eq_omegaEleven secondBesselRoot
  have h5 := omegaSeven_sub_omegaNine_eq_omegaEleven fifthBesselRoot
  linear_combination wSum_omegaNine - (1 / 63) * wSum_sq_omegaEleven +
    wFirstAtom * h1 + wSecondAtom * h2 + wFifthAtom * h5

private lemma wSum_sq_omegaNine :
    wFirstAtom * firstBesselRoot ^ 2 * omegaNine firstBesselRoot +
      wSecondAtom * secondBesselRoot ^ 2 * omegaNine secondBesselRoot +
      wFifthAtom * fifthBesselRoot ^ 2 * omegaNine fifthBesselRoot = 0 := by
  have h1 := omegaNine_sub_omegaEleven_eq_omegaThirteen firstBesselRoot
  have h2 := omegaNine_sub_omegaEleven_eq_omegaThirteen secondBesselRoot
  have h5 := omegaNine_sub_omegaEleven_eq_omegaThirteen fifthBesselRoot
  linear_combination wSum_sq_omegaEleven - (1 / 99) * wSum_powFour_omegaThirteen +
    wFirstAtom * firstBesselRoot ^ 2 * h1 +
    wSecondAtom * secondBesselRoot ^ 2 * h2 +
    wFifthAtom * fifthBesselRoot ^ 2 * h5

private lemma wSum_powFour_omegaNine :
    wFirstAtom * firstBesselRoot ^ 4 * omegaNine firstBesselRoot +
      wSecondAtom * secondBesselRoot ^ 4 * omegaNine secondBesselRoot +
      wFifthAtom * fifthBesselRoot ^ 4 * omegaNine fifthBesselRoot =
      (besselDualOpt * firstBesselRoot ^ 2 * secondBesselRoot ^ 2 * fifthBesselRoot ^ 2) / 99 := by
  have h1 := omegaNine_sub_omegaEleven_eq_omegaThirteen firstBesselRoot
  have h2 := omegaNine_sub_omegaEleven_eq_omegaThirteen secondBesselRoot
  have h5 := omegaNine_sub_omegaEleven_eq_omegaThirteen fifthBesselRoot
  linear_combination wSum_powFour_omegaEleven - (1 / 99) * wSum_powSix_omegaThirteen +
    wFirstAtom * firstBesselRoot ^ 4 * h1 +
    wSecondAtom * secondBesselRoot ^ 4 * h2 +
    wFifthAtom * fifthBesselRoot ^ 4 * h5

theorem wSum_omegaFive :
    wZeroAtom + wFirstAtom * omegaFive firstBesselRoot +
      wSecondAtom * omegaFive secondBesselRoot +
      wFifthAtom * omegaFive fifthBesselRoot = 0 := by
  have h1 := omegaFive_sub_omegaSeven_eq_omegaNine firstBesselRoot
  have h2 := omegaFive_sub_omegaSeven_eq_omegaNine secondBesselRoot
  have h5 := omegaFive_sub_omegaSeven_eq_omegaNine fifthBesselRoot
  linear_combination wSum_omegaSeven - (1 / 35) * wSum_sq_omegaNine +
    wFirstAtom * h1 + wSecondAtom * h2 + wFifthAtom * h5

private lemma wSum_sq_omegaSeven :
    wFirstAtom * firstBesselRoot ^ 2 * omegaSeven firstBesselRoot +
      wSecondAtom * secondBesselRoot ^ 2 * omegaSeven secondBesselRoot +
      wFifthAtom * fifthBesselRoot ^ 2 * omegaSeven fifthBesselRoot = 0 := by
  have h1 := omegaSeven_sub_omegaNine_eq_omegaEleven firstBesselRoot
  have h2 := omegaSeven_sub_omegaNine_eq_omegaEleven secondBesselRoot
  have h5 := omegaSeven_sub_omegaNine_eq_omegaEleven fifthBesselRoot
  linear_combination wSum_sq_omegaNine - (1 / 63) * wSum_powFour_omegaEleven +
    wFirstAtom * firstBesselRoot ^ 2 * h1 +
    wSecondAtom * secondBesselRoot ^ 2 * h2 +
    wFifthAtom * fifthBesselRoot ^ 2 * h5

theorem wSum_sinc :
    wZeroAtom + wFirstAtom * Real.sinc firstBesselRoot +
      wSecondAtom * Real.sinc secondBesselRoot +
      wFifthAtom * Real.sinc fifthBesselRoot = 0 := by
  have h1 := sinc_sub_omegaFive_eq_omegaSeven firstBesselRoot
  have h2 := sinc_sub_omegaFive_eq_omegaSeven secondBesselRoot
  have h5 := sinc_sub_omegaFive_eq_omegaSeven fifthBesselRoot
  linear_combination wSum_omegaFive - (1 / 15) * wSum_sq_omegaSeven +
    wFirstAtom * h1 + wSecondAtom * h2 + wFifthAtom * h5

private lemma wSum_sq_omegaFive :
    wFirstAtom * firstBesselRoot ^ 2 * omegaFive firstBesselRoot +
      wSecondAtom * secondBesselRoot ^ 2 * omegaFive secondBesselRoot +
      wFifthAtom * fifthBesselRoot ^ 2 * omegaFive fifthBesselRoot =
      -(besselDualOpt * firstBesselRoot ^ 2 * secondBesselRoot ^ 2 * fifthBesselRoot ^ 2) / 3465 := by
  have h1 := omegaFive_sub_omegaSeven_eq_omegaNine firstBesselRoot
  have h2 := omegaFive_sub_omegaSeven_eq_omegaNine secondBesselRoot
  have h5 := omegaFive_sub_omegaSeven_eq_omegaNine fifthBesselRoot
  linear_combination wSum_sq_omegaSeven - (1 / 35) * wSum_powFour_omegaNine +
    wFirstAtom * firstBesselRoot ^ 2 * h1 +
    wSecondAtom * secondBesselRoot ^ 2 * h2 +
    wFifthAtom * fifthBesselRoot ^ 2 * h5

theorem wSum_cos :
    wZeroAtom + wFirstAtom * Real.cos firstBesselRoot +
      wSecondAtom * Real.cos secondBesselRoot +
      wFifthAtom * Real.cos fifthBesselRoot = wInfAtom := by
  have h1 := cos_sub_sinc_eq_omegaFive firstBesselRoot
  have h2 := cos_sub_sinc_eq_omegaFive secondBesselRoot
  have h5 := cos_sub_sinc_eq_omegaFive fifthBesselRoot
  unfold wInfAtom
  linear_combination wSum_sinc - (1 / 3) * wSum_sq_omegaFive +
    wFirstAtom * h1 + wSecondAtom * h2 + wFifthAtom * h5

private lemma abs_omegaThirteen_le_inv {x : ℝ} (hx : 0 < x) :
    |omegaThirteen x| ≤ 13264020 / x := by
  rcases le_or_gt x 1 with hx1 | hx1
  · have h1 : |omegaThirteen x| ≤ 1 := abs_omegaThirteen_le_one x
    have h2 : (1 : ℝ) ≤ 13264020 / x := by rw [le_div_iff₀ hx]; linarith
    exact h1.trans h2
  · have ht := abs_omegaThirteen_le_cs_tail hx
    have h6 : 1 / x ^ 6 ≤ 1 / x :=
      one_div_le_one_div_of_le hx (by have : 1 ≤ x ^ 5 := one_le_pow₀ hx1.le; nlinarith)
    have h8 : 15 / x ^ 8 ≤ 15 / x :=
      div_le_div_of_nonneg_left (by norm_num) hx (by have : 1 ≤ x ^ 7 := one_le_pow₀ hx1.le; nlinarith)
    have h10 : 315 / x ^ 10 ≤ 315 / x :=
      div_le_div_of_nonneg_left (by norm_num) hx (by have : 1 ≤ x ^ 9 := one_le_pow₀ hx1.le; nlinarith)
    have h11 : 945 / x ^ 11 ≤ 945 / x :=
      div_le_div_of_nonneg_left (by norm_num) hx (by have : 1 ≤ x ^ 10 := one_le_pow₀ hx1.le; nlinarith)
    have heq : 10395 * (1 / x + 15 / x + 315 / x + 945 / x) = 13264020 / x := by ring
    linarith

private lemma sin_cos_odd_pi (k : ℕ) :
    Real.sin ((2 * (k : ℝ) + 1) * Real.pi) = 0 ∧
      Real.cos ((2 * (k : ℝ) + 1) * Real.pi) = -1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrew : (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi =
        ((2 * (k : ℝ) + 1) * Real.pi + Real.pi) + Real.pi := by push_cast; ring
    rw [hrew, Real.sin_add_pi, Real.sin_add_pi, ih.1, neg_neg,
        Real.cos_add_pi, Real.cos_add_pi, ih.2, neg_neg]
    exact ⟨rfl, rfl⟩

private lemma sub_cCos_nonneg_of_decaying_tail
    {L cThirteen cEleven cNine cSeven cFive cThree cCos M : ℝ} {R : ℝ → ℝ}
    (hM : 0 ≤ M)
    (hR : ∀ {t : ℝ}, 1 ≤ t → |R t| ≤ M / t)
    (hpos : ∀ t : ℝ, 0 < t →
      0 ≤ L + cThirteen * omegaThirteen t + cEleven * omegaEleven t + cNine * omegaNine t +
        cSeven * omegaSeven t + cFive * omegaFive t + cThree * Real.sinc t +
        cCos * Real.cos t + R t) :
    0 ≤ L - cCos := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let K : ℝ := 13264020 * |cThirteen| + 9450 * |cEleven| + 105 * |cNine| +
    45 * |cSeven| + 3 * |cFive| + M
  have hK_nn : 0 ≤ K := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (K / ε)
  let t : ℝ := (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have ht4 : 4 ≤ t := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    dsimp [t]; push_cast; nlinarith
  have ht1 : 1 ≤ t := by linarith
  have ht_pos : 0 < t := by linarith
  have ht_gt_k : (k : ℝ) < t := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    dsimp [t]; push_cast; nlinarith
  have hsc : Real.sin t = 0 ∧ Real.cos t = -1 := sin_cos_odd_pi (k + 1)
  have hsinc : Real.sinc t = 0 := by
    rw [Real.sinc_of_ne_zero ht_pos.ne', hsc.1, zero_div]
  have hom5 : |omegaFive t| ≤ 3 / t := by
    rw [omegaFive_of_ne_zero ht_pos.ne', hsc.1, hsc.2]
    have heq : (3 * 0 - 3 * t * (-1)) / t ^ 3 = 3 / t ^ 2 := by
      rw [div_eq_div_iff (pow_ne_zero 3 ht_pos.ne') (pow_ne_zero 2 ht_pos.ne')]; ring
    rw [heq, abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left (by norm_num) ht_pos (by nlinarith)
  have hom7 : |omegaSeven t| ≤ 45 / t := by
    rw [omegaSeven_of_ne_zero ht_pos.ne', hsc.1, hsc.2]
    have heq : ((45 - 15 * t ^ 2) * 0 - 45 * t * (-1)) / t ^ 5 = 45 / t ^ 4 := by
      rw [div_eq_div_iff (pow_ne_zero 5 ht_pos.ne') (pow_ne_zero 4 ht_pos.ne')]; ring
    rw [heq, abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left (by norm_num) ht_pos
      (by have : 1 ≤ t ^ 3 := one_le_pow₀ ht1; nlinarith)
  have hom9 : |omegaNine t| ≤ 105 / t := by
    rw [omegaNine_of_ne_zero ht_pos.ne', hsc.1, hsc.2]
    have heq : ((1575 - 630 * t ^ 2) * 0 + (105 * t ^ 3 - 1575 * t) * (-1)) / t ^ 7 =
        -((105 * t ^ 2 - 1575) / t ^ 6) := by
      field_simp [ht_pos.ne']; ring
    have hnum_nn : 0 ≤ 105 * t ^ 2 - 1575 := by nlinarith
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg hnum_nn (pow_nonneg ht_pos.le 6))]
    have hle1 : (105 * t ^ 2 - 1575) / t ^ 6 ≤ (105 * t ^ 2) / t ^ 6 :=
      div_le_div_of_nonneg_right (by linarith) (pow_nonneg ht_pos.le 6)
    have hle2 : (105 * t ^ 2) / t ^ 6 = 105 / t ^ 4 := by
      field_simp [ht_pos.ne']
    rw [hle2] at hle1
    exact hle1.trans (div_le_div_of_nonneg_left (by norm_num) ht_pos
      (by have : 1 ≤ t ^ 3 := one_le_pow₀ ht1; nlinarith))
  have hom11 : |omegaEleven t| ≤ 9450 / t := by
    rw [omegaEleven_of_ne_zero ht_pos.ne', hsc.1, hsc.2]
    have heq : ((945 * t ^ 4 - 42525 * t ^ 2 + 99225) * 0 +
        (9450 * t ^ 3 - 99225 * t) * (-1)) / t ^ 9 =
        -((9450 * t ^ 2 - 99225) / t ^ 8) := by
      field_simp [ht_pos.ne']; ring
    have hnum_nn : 0 ≤ 9450 * t ^ 2 - 99225 := by nlinarith
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg hnum_nn (pow_nonneg ht_pos.le 8))]
    have hle1 : (9450 * t ^ 2 - 99225) / t ^ 8 ≤ (9450 * t ^ 2) / t ^ 8 :=
      div_le_div_of_nonneg_right (by linarith) (pow_nonneg ht_pos.le 8)
    have hle2 : (9450 * t ^ 2) / t ^ 8 = 9450 / t ^ 6 := by
      field_simp [ht_pos.ne']
    rw [hle2] at hle1
    exact hle1.trans (div_le_div_of_nonneg_left (by norm_num) ht_pos
      (by have : 1 ≤ t ^ 5 := one_le_pow₀ ht1; nlinarith))
  have hom13 : |omegaThirteen t| ≤ 13264020 / t := abs_omegaThirteen_le_inv ht_pos
  have hRt : |R t| ≤ M / t := hR ht1
  have hp := hpos t ht_pos
  rw [hsinc, mul_zero, add_zero, hsc.2] at hp
  have hb13 : cThirteen * omegaThirteen t ≤ |cThirteen| * (13264020 / t) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hom13 (abs_nonneg _)
  have hb11 : cEleven * omegaEleven t ≤ |cEleven| * (9450 / t) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hom11 (abs_nonneg _)
  have hb9 : cNine * omegaNine t ≤ |cNine| * (105 / t) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hom9 (abs_nonneg _)
  have hb7 : cSeven * omegaSeven t ≤ |cSeven| * (45 / t) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hom7 (abs_nonneg _)
  have hb5 : cFive * omegaFive t ≤ |cFive| * (3 / t) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hom5 (abs_nonneg _)
  have hbR : R t ≤ M / t := (le_abs_self _).trans hRt
  have hKt_le : K / t ≤ ε := by
    rw [div_le_iff₀ ht_pos]
    have h1 : K < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
    nlinarith
  have hsum_err : |cThirteen| * (13264020 / t) + |cEleven| * (9450 / t) +
      |cNine| * (105 / t) + |cSeven| * (45 / t) + |cFive| * (3 / t) + M / t = K / t := by
    dsimp [K]; ring
  linarith

/-- Primal five-atom expectation `∑ i, ∑ j, C.coeff i j * F₁₃*(C.pairDist i j)` of a planar cut `C`. -/
def PlanarHypermetricCut.dualExpectation (C : PlanarHypermetricCut) : ℝ :=
  ∑ i : Fin C.arity, ∑ j : Fin C.arity, C.coeff i j * dualNormCorr (C.pairDist i j)

/-- Zero-distance diagonal weight `∑_{pairDist i j = 0} C.coeff i j` of a planar cut `C`. -/
def PlanarHypermetricCut.diagSum (C : PlanarHypermetricCut) : ℝ :=
  ∑ i : Fin C.arity, ∑ j : Fin C.arity, if C.pairDist i j = 0 then C.coeff i j else 0

theorem PlanarHypermetricCut.weighted_response_eq_dualExpectation (C : PlanarHypermetricCut) :
    wZeroAtom * C.response 0 +
      wFirstAtom * C.response firstBesselRoot +
      wSecondAtom * C.response secondBesselRoot +
      wFifthAtom * C.response fifthBesselRoot +
      wInfAtom * C.diagSum = C.dualExpectation := by
  unfold PlanarHypermetricCut.response PlanarHypermetricCut.diagSum
    PlanarHypermetricCut.dualExpectation
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hd0 : C.pairDist i j = 0
  · simp only [hd0, zero_mul, omegaThirteen_zero, mul_one, ↓reduceIte, dualNormCorr_zero]
    linear_combination C.coeff i j * wZero_add_wFirst_add_wSecond_add_wFifth_add_wInf
  · simp only [mul_zero, omegaThirteen_zero, mul_one, hd0, ↓reduceIte,
      dualNormCorr_eq_dualSmoothKernel hd0, dualSmoothKernel,
      mul_comm (C.pairDist i j) firstBesselRoot,
      mul_comm (C.pairDist i j) secondBesselRoot,
      mul_comm (C.pairDist i j) fifthBesselRoot]
    ring

/-- **Master Planar-Cut Thirteen-Dimensional Spectral Dual Lower Bound**:
Any thirteen-dimensional dual profile
`dualProfile B cThirteen cEleven cNine cSeven cFive cThree cCos cuts` whose cuts have nonnegative
expectation under `dualNormCorr` satisfies `besselDualOpt ≤ B`. -/
theorem generalCutDual_ge_besselDualOpt
    {B cThirteen cEleven cNine cSeven cFive cThree cCos : ℝ}
    (cuts : List PlanarHypermetricCut)
    (h_cuts : ∀ C ∈ cuts, 0 ≤ C.dualExpectation)
    (h_zero : 1 ≤ dualProfile B cThirteen cEleven cNine cSeven cFive cThree cCos cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t →
      0 ≤ dualProfile B cThirteen cEleven cNine cSeven cFive cThree cCos cuts t) :
    besselDualOpt ≤ B := by
  let M_cut (C : PlanarHypermetricCut) : ℝ :=
    C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity,
      if C.pairDist i j = 0 then 0 else |C.coeff i j| * (13264020 / C.pairDist i j)
  have hpair_nn : ∀ (C : PlanarHypermetricCut) (i j : Fin C.arity), 0 ≤ C.pairDist i j := by
    intro C i j; unfold PlanarHypermetricCut.pairDist; exact Real.sqrt_nonneg _
  have hC_decay : ∀ (C : PlanarHypermetricCut) {t : ℝ}, 1 ≤ t →
      |C.weight * (C.response t - C.diagSum)| ≤ M_cut C / t := by
    intro C t ht1
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hdiff : C.response t - C.diagSum =
        ∑ i : Fin C.arity, ∑ j : Fin C.arity,
          if C.pairDist i j = 0 then 0 else C.coeff i j * omegaThirteen (C.pairDist i j * t) := by
      unfold PlanarHypermetricCut.response PlanarHypermetricCut.diagSum
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h0 : C.pairDist i j = 0 <;> simp [h0]
    rw [hdiff, abs_mul, abs_of_nonneg C.weight_nonneg]
    dsimp [M_cut]; rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C.weight_nonneg
    rw [Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    by_cases h0 : C.pairDist i j = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, abs_mul]
      have hd_pos : 0 < C.pairDist i j := lt_of_le_of_ne (hpair_nn C i j) (Ne.symm h0)
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have heq : 13264020 / C.pairDist i j / t = 13264020 / (C.pairDist i j * t) := by rw [div_div]
      rw [heq]
      exact abs_omegaThirteen_le_inv (mul_pos hd_pos ht_pos)
  have hM_nn : ∀ C : PlanarHypermetricCut, 0 ≤ M_cut C := by
    intro C; dsimp [M_cut]
    refine mul_nonneg C.weight_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    by_cases h0 : C.pairDist i j = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hd_pos : 0 < C.pairDist i j := lt_of_le_of_ne (hpair_nn C i j) (Ne.symm h0)
      positivity
  have hlist_decay : ∀ (cs : List PlanarHypermetricCut) {t : ℝ}, 1 ≤ t →
      |(cs.map fun C => C.weight * (C.response t - C.diagSum)).sum| ≤ (cs.map M_cut).sum / t := by
    intro cs t ht1
    induction cs with
    | nil => simp
    | cons C rest ih =>
      simp only [List.map_cons, List.sum_cons, add_div]
      exact (abs_add_le _ _).trans (add_le_add (hC_decay C ht1) ih)
  have hlist_M_nn : ∀ cs : List PlanarHypermetricCut, 0 ≤ (cs.map M_cut).sum := by
    intro cs
    induction cs with
    | nil => simp
    | cons C rest ih => simp only [List.map_cons, List.sum_cons]; exact add_nonneg (hM_nn C) ih
  let D_tot : ℝ := (cuts.map fun C => C.weight * C.diagSum).sum
  let R (t : ℝ) : ℝ := -((cuts.map fun C => C.weight * (C.response t - C.diagSum)).sum)
  have hinf : 0 ≤ (B - D_tot) - cCos := by
    refine sub_cCos_nonneg_of_decaying_tail (L := B - D_tot) (cThirteen := cThirteen)
      (cEleven := cEleven) (cNine := cNine) (cSeven := cSeven) (cFive := cFive)
      (cThree := cThree) (cCos := cCos) (R := R) (M := (cuts.map M_cut).sum) (hlist_M_nn cuts)
      (fun ht1 => by dsimp [R]; rw [abs_neg]; exact hlist_decay cuts ht1) (fun t ht => ?_)
    have hp := h_pos t ht
    unfold dualProfile at hp
    have hsplit : (cuts.map fun C => C.weight * C.response t).sum =
        D_tot + (cuts.map fun C => C.weight * (C.response t - C.diagSum)).sum := by
      dsimp [D_tot]
      clear hp h_zero h_pos h_cuts R
      induction cuts with
      | nil => simp
      | cons C rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    dsimp [R]; linarith
  have hz1 := h_pos firstBesselRoot firstBesselRoot_pos
  have hz2 := h_pos secondBesselRoot secondBesselRoot_pos
  have hz5 := h_pos fifthBesselRoot fifthBesselRoot_pos
  unfold dualProfile at h_zero hz1 hz2 hz5
  simp only [omegaThirteen_zero, omegaEleven_zero, omegaNine_zero, omegaSeven_zero,
    omegaFive_zero, Real.sinc_zero, Real.cos_zero, mul_one] at h_zero
  have hcuts_exp :
      wZeroAtom * (cuts.map fun C => C.weight * C.response 0).sum +
        wFirstAtom * (cuts.map fun C => C.weight * C.response firstBesselRoot).sum +
        wSecondAtom * (cuts.map fun C => C.weight * C.response secondBesselRoot).sum +
        wFifthAtom * (cuts.map fun C => C.weight * C.response fifthBesselRoot).sum +
        wInfAtom * D_tot =
      (cuts.map fun C => C.weight * C.dualExpectation).sum := by
    dsimp [D_tot]
    clear hinf hz1 hz2 hz5 h_zero h_pos h_cuts R
    induction cuts with
    | nil => simp
    | cons C rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hC := C.weighted_response_eq_dualExpectation
      linear_combination C.weight * hC + ih
  have hcuts_nn : 0 ≤ (cuts.map fun C => C.weight * C.dualExpectation).sum := by
    have haux : ∀ cs : List PlanarHypermetricCut,
        (∀ C ∈ cs, 0 ≤ C.dualExpectation) →
        0 ≤ (cs.map fun C => C.weight * C.dualExpectation).sum := by
      intro cs hcs
      induction cs with
      | nil => simp
      | cons C rest ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_nonneg (mul_nonneg C.weight_nonneg (hcs C List.mem_cons_self))
          (ih fun D hD => hcs D (List.mem_cons_of_mem C hD))
    exact haux cuts h_cuts
  have hcomb :
      wZeroAtom * (B + cThirteen + cEleven + cNine + cSeven + cFive + cThree + cCos -
          (cuts.map fun C => C.weight * C.response 0).sum) +
        wFirstAtom * (B + cThirteen * omegaThirteen firstBesselRoot +
          cEleven * omegaEleven firstBesselRoot + cNine * omegaNine firstBesselRoot +
          cSeven * omegaSeven firstBesselRoot + cFive * omegaFive firstBesselRoot +
          cThree * Real.sinc firstBesselRoot + cCos * Real.cos firstBesselRoot -
          (cuts.map fun C => C.weight * C.response firstBesselRoot).sum) +
        wSecondAtom * (B + cThirteen * omegaThirteen secondBesselRoot +
          cEleven * omegaEleven secondBesselRoot + cNine * omegaNine secondBesselRoot +
          cSeven * omegaSeven secondBesselRoot + cFive * omegaFive secondBesselRoot +
          cThree * Real.sinc secondBesselRoot + cCos * Real.cos secondBesselRoot -
          (cuts.map fun C => C.weight * C.response secondBesselRoot).sum) +
        wFifthAtom * (B + cThirteen * omegaThirteen fifthBesselRoot +
          cEleven * omegaEleven fifthBesselRoot + cNine * omegaNine fifthBesselRoot +
          cSeven * omegaSeven fifthBesselRoot + cFive * omegaFive fifthBesselRoot +
          cThree * Real.sinc fifthBesselRoot + cCos * Real.cos fifthBesselRoot -
          (cuts.map fun C => C.weight * C.response fifthBesselRoot).sum) +
        wInfAtom * ((B - D_tot) - cCos) =
      B - (cuts.map fun C => C.weight * C.dualExpectation).sum := by
    linear_combination
      B * wZero_add_wFirst_add_wSecond_add_wFifth_add_wInf +
      cThirteen * wSum_omegaThirteen +
      cEleven * wSum_omegaEleven +
      cNine * wSum_omegaNine +
      cSeven * wSum_omegaSeven +
      cFive * wSum_omegaFive +
      cThree * wSum_sinc +
      cCos * wSum_cos -
      hcuts_exp
  have hw0 := wZeroAtom_pos
  have hw1 := wFirstAtom_pos
  have hw2 := wSecondAtom_pos
  have hw5 := wFifthAtom_pos
  have hwInf := wInfAtom_pos
  have hge : wZeroAtom ≤ B - (cuts.map fun C => C.weight * C.dualExpectation).sum := by
    nlinarith
  unfold wZeroAtom at hge
  linarith

/-- **Exact Minimax Optimality of `besselDualOpt` over All Radial-Derivative Dual Profiles in `ℝ¹³`**. -/
theorem isLeast_radialDual_besselDualOpt :
    IsLeast
      {B : ℝ | ∃ cThirteen cEleven cNine cSeven cFive cThree cCos : ℝ,
        1 ≤ dualProfile B cThirteen cEleven cNine cSeven cFive cThree cCos [] 0 ∧
        ∀ t : ℝ, 0 < t →
          0 ≤ dualProfile B cThirteen cEleven cNine cSeven cFive cThree cCos [] t}
      besselDualOpt := by
  refine ⟨⟨cThirteenOpt, cElevenOpt, cNineOpt, cSevenOpt, cFiveOpt, cThreeOpt, besselDualOpt,
    by simpa [extremalProfile] using extremalProfile_zero.ge,
    fun t ht => extremalProfile_nonneg ht.le⟩, ?_⟩
  rintro B ⟨cThirteen, cEleven, cNine, cSeven, cFive, cThree, cCos, h0, hpos⟩
  exact generalCutDual_ge_besselDualOpt [] (by simp) h0 hpos

/-- **Exact Minimax Optimality of `besselDualOpt` over All Radial + Pure Planar Hypermetric Duals
of Arbitrary Arity in `ℝ¹³` (Resolution of Crocker 2026 at `d = 13`)**:
No finite combination of pure planar integer hypermetric cuts (`∑ i, C.b i = 1`, of any arity)
can lower the thirteen-dimensional spectral dual objective strictly below `besselDualOpt`. -/
theorem isLeast_pureHypermetricDual_besselDualOpt :
    IsLeast
      {B : ℝ | ∃ (cThirteen cEleven cNine cSeven cFive cThree cCos : ℝ)
          (cuts : List PlanarHypermetricCut),
        (∀ C ∈ cuts, (∑ i : Fin C.arity, C.b i) = 1) ∧
        1 ≤ dualProfile B cThirteen cEleven cNine cSeven cFive cThree cCos cuts 0 ∧
        ∀ t : ℝ, 0 < t →
          0 ≤ dualProfile B cThirteen cEleven cNine cSeven cFive cThree cCos cuts t}
      besselDualOpt := by
  refine ⟨⟨cThirteenOpt, cElevenOpt, cNineOpt, cSevenOpt, cFiveOpt, cThreeOpt, besselDualOpt,
    [], by simp,
    by simpa [extremalProfile] using extremalProfile_zero.ge,
    fun t ht => extremalProfile_nonneg ht.le⟩, ?_⟩
  rintro B ⟨cThirteen, cEleven, cNine, cSeven, cFive, cThree, cCos, cuts, hpure, h0, hpos⟩
  exact generalCutDual_ge_besselDualOpt cuts
    (fun C hC => planarHypermetricCut_dualNormCorr_nonneg C (hpure C hC)) h0 hpos

/-- **Exact Minimax Optimality of `besselDualOpt` over All Cut-Augmented 13D Dual Profiles**:
`besselDualOpt` is the exact minimum objective value over all thirteen-dimensional `dualProfile`s
whose cuts have nonnegative expectation under `dualNormCorr`. -/
theorem isLeast_generalCutDual_besselDualOpt :
    IsLeast
      {B : ℝ | ∃ (cThirteen cEleven cNine cSeven cFive cThree cCos : ℝ)
          (cuts : List PlanarHypermetricCut),
        (∀ C ∈ cuts, 0 ≤ C.dualExpectation) ∧
        1 ≤ dualProfile B cThirteen cEleven cNine cSeven cFive cThree cCos cuts 0 ∧
        ∀ t : ℝ, 0 < t →
          0 ≤ dualProfile B cThirteen cEleven cNine cSeven cFive cThree cCos cuts t}
      besselDualOpt := by
  refine ⟨⟨cThirteenOpt, cElevenOpt, cNineOpt, cSevenOpt, cFiveOpt, cThreeOpt, besselDualOpt,
    [], by simp,
    by simpa [extremalProfile] using extremalProfile_zero.ge,
    fun t ht => extremalProfile_nonneg ht.le⟩, ?_⟩
  rintro B ⟨cThirteen, cEleven, cNine, cSeven, cFive, cThree, cCos, cuts, hcuts, h0, hpos⟩
  exact generalCutDual_ge_besselDualOpt cuts hcuts h0 hpos

/-! ## Section 6: Four Barrier Families — DNN SDP, Hypermetrics, `BQP₃`, and 13D Kissing Shells -/

theorem dualNormCorr_le_one (r : ℝ) : dualNormCorr r ≤ 1 := by
  by_cases hr : r = 0
  · simp [hr]
  · rw [dualNormCorr_eq_dualSmoothKernel hr]
    unfold dualSmoothKernel
    have ho1 : omegaThirteen (firstBesselRoot * r) ≤ 1 := (abs_le.mp (abs_omegaThirteen_le_one _)).2
    have ho2 : omegaThirteen (secondBesselRoot * r) ≤ 1 := (abs_le.mp (abs_omegaThirteen_le_one _)).2
    have ho5 : omegaThirteen (fifthBesselRoot * r) ≤ 1 := (abs_le.mp (abs_omegaThirteen_le_one _)).2
    have hw1 := wFirstAtom_pos
    have hw2 := wSecondAtom_pos
    have hw5 := wFifthAtom_pos
    have hwInf := wInfAtom_pos
    have hsum := wZero_add_wFirst_add_wSecond_add_wFifth_add_wInf
    nlinarith

/-- Extremal 13D spatial correlation kernel `M₁₃*(u, v) = B₁₃* · F₁₃*(dist u v)`. -/
def dualCorrKernel (u v : SpaceThirteen) : ℝ :=
  besselDualOpt * dualNormCorr (dist u v)

@[simp] theorem dualCorrKernel_self (u : SpaceThirteen) : dualCorrKernel u u = besselDualOpt := by
  simp [dualCorrKernel]

theorem dualCorrKernel_symm (u v : SpaceThirteen) : dualCorrKernel u v = dualCorrKernel v u := by
  simp [dualCorrKernel, dist_comm]

theorem dualCorrKernel_nonneg (u v : SpaceThirteen) : 0 ≤ dualCorrKernel u v :=
  mul_nonneg besselDualOpt_pos.le (dualNormCorr_nonneg _)

theorem dualCorrKernel_le_diag (u v : SpaceThirteen) : dualCorrKernel u v ≤ besselDualOpt :=
  mul_le_of_le_one_right besselDualOpt_pos.le (dualNormCorr_le_one _)

theorem dualCorrKernel_unit_eq_zero {u v : SpaceThirteen} (h : dist u v = 1) :
    dualCorrKernel u v = 0 := by
  unfold dualCorrKernel
  rw [h, dualNormCorr_one, mul_zero]

private theorem eqKernel_posSemidefThirteenDim {m : ℕ} (pts : Fin m → SpaceThirteen) (z : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, z i * z j * (if pts i = pts j then (1 : ℝ) else 0) := by
  classical
  let S : Finset SpaceThirteen := Finset.univ.image pts
  have hfiber :
      (∑ p ∈ S, (∑ i ∈ Finset.univ.filter (fun i : Fin m => pts i = p), z i) ^ 2) =
        ∑ i : Fin m, ∑ j : Fin m, z i * z j * (if pts i = pts j then (1 : ℝ) else 0) := by
    have hsq : ∀ p : SpaceThirteen,
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => pts i = p), z i) ^ 2 =
          ∑ i : Fin m, ∑ j : Fin m,
            if pts i = p ∧ pts j = p then z i * z j else 0 := by
      intro p
      rw [sq, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : pts i = p <;> by_cases hj : pts j = p <;> simp [hi, hj]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : pts i = pts j
    · have hmem : pts i ∈ S := Finset.mem_image_of_mem pts (Finset.mem_univ i)
      rw [Finset.sum_eq_single (pts i)]
      · simp [hij]
      · intro p _ hpne; simp [Ne.symm hpne]
      · intro hnot; exact (hnot hmem).elim
    · have hzero : (∑ p ∈ S, if pts i = p ∧ pts j = p then z i * z j else 0) = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hi : pts i = p
        · have hj : pts j ≠ p := fun h => hij (hi.trans h.symm)
          simp [hi, hj]
        · simp [hi]
      rw [hzero]; simp [hij]
  rw [← hfiber]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Positive Semidefiniteness of `dualNormCorr` on Arbitrary Finite Configurations in `ℝ¹³`**. -/
theorem dualNormCorr_posSemidef {m : ℕ} (pts : Fin m → SpaceThirteen) (z : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, z i * z j * dualNormCorr (dist (pts i) (pts j)) := by
  classical
  have hdecomp : ∀ i j : Fin m,
      dualNormCorr (dist (pts i) (pts j)) =
        wZeroAtom + wFirstAtom * omegaThirteen (firstBesselRoot * dist (pts i) (pts j)) +
          wSecondAtom * omegaThirteen (secondBesselRoot * dist (pts i) (pts j)) +
          wFifthAtom * omegaThirteen (fifthBesselRoot * dist (pts i) (pts j)) +
          wInfAtom * (if pts i = pts j then (1 : ℝ) else 0) := by
    intro i j
    by_cases hij : pts i = pts j
    · simp only [hij, dist_self, dualNormCorr_zero, mul_zero, omegaThirteen_zero, mul_one, ↓reduceIte]
      exact wZero_add_wFirst_add_wSecond_add_wFifth_add_wInf.symm
    · have hd_ne : dist (pts i) (pts j) ≠ 0 := dist_ne_zero.mpr hij
      rw [dualNormCorr_eq_dualSmoothKernel hd_ne]
      simp only [dualSmoothKernel, hij, ↓reduceIte, mul_zero, add_zero]
  have hexp :
      (∑ i : Fin m, ∑ j : Fin m, z i * z j * dualNormCorr (dist (pts i) (pts j))) =
        wZeroAtom * (∑ i : Fin m, z i) ^ 2 +
        wFirstAtom * (∑ i : Fin m, ∑ j : Fin m,
          z i * z j * omegaThirteen (firstBesselRoot * dist (pts i) (pts j))) +
        wSecondAtom * (∑ i : Fin m, ∑ j : Fin m,
          z i * z j * omegaThirteen (secondBesselRoot * dist (pts i) (pts j))) +
        wFifthAtom * (∑ i : Fin m, ∑ j : Fin m,
          z i * z j * omegaThirteen (fifthBesselRoot * dist (pts i) (pts j))) +
        wInfAtom * (∑ i : Fin m, ∑ j : Fin m,
          z i * z j * (if pts i = pts j then (1 : ℝ) else 0)) := by
    simp_rw [hdecomp]
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hexp]
  have h1 : 0 ≤ (∑ i : Fin m, z i) ^ 2 := sq_nonneg _
  have h2 := omegaThirteen_matrix_posSemidef firstBesselRoot_pos.le pts z
  have h3 := omegaThirteen_matrix_posSemidef secondBesselRoot_pos.le pts z
  have h4 := omegaThirteen_matrix_posSemidef fifthBesselRoot_pos.le pts z
  have h5 := eqKernel_posSemidefThirteenDim pts z
  have hw0 := wZeroAtom_pos.le
  have hw1 := wFirstAtom_pos.le
  have hw2 := wSecondAtom_pos.le
  have hw5 := wFifthAtom_pos.le
  have hwInf := wInfAtom_pos.le
  positivity

/-- **Positive Semidefiniteness of `dualCorrKernel` on Arbitrary Finite Configurations in `ℝ¹³`**. -/
theorem dualCorrKernel_posSemidef {m : ℕ} (pts : Fin m → SpaceThirteen) (z : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, z i * z j * dualCorrKernel (pts i) (pts j) := by
  unfold dualCorrKernel
  have hrew : (∑ i : Fin m, ∑ j : Fin m,
      z i * z j * (besselDualOpt * dualNormCorr (dist (pts i) (pts j)))) =
      besselDualOpt * ∑ i : Fin m, ∑ j : Fin m, z i * z j * dualNormCorr (dist (pts i) (pts j)) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hrew]
  exact mul_nonneg besselDualOpt_pos.le (dualNormCorr_posSemidef pts z)

/-- **Barrier Family (A) — Arbitrary-Arity Doubly-Nonnegative (`DNN` / Schrijver `ϑ'`) SDP Barrier**:
Any finite-dimensional linear matrix functional `A : Fin m → Fin m → ℝ` on
`pts : Fin m → SpaceThirteen` that is nonnegative on every symmetric, entrywise-nonnegative,
positive-semidefinite matrix vanishing on unit-distance pairs is automatically nonnegative on
`dualNormCorr` (and `dualCorrKernel`). -/
theorem dnn_sdp_barrier_dualNormCorr {m : ℕ} (pts : Fin m → SpaceThirteen) (A : Fin m → Fin m → ℝ)
    (h_dnn : ∀ M : Fin m → Fin m → ℝ,
      (∀ i j, M i j = M j i) →
      (∀ i j, 0 ≤ M i j) →
      (∀ i j, dist (pts i) (pts j) = 1 → M i j = 0) →
      (∀ z : Fin m → ℝ, 0 ≤ ∑ i, ∑ j, z i * z j * M i j) →
      0 ≤ ∑ i, ∑ j, A i j * M i j) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, A i j * dualNormCorr (dist (pts i) (pts j)) :=
  h_dnn (fun i j => dualNormCorr (dist (pts i) (pts j)))
    (fun i j => by rw [dist_comm])
    (fun _ _ => dualNormCorr_nonneg _)
    (fun _ _ h => by rw [h, dualNormCorr_one])
    (dualNormCorr_posSemidef pts)

/-! ### Barrier Family (C): Universal Three-Point Avoiding Boolean Quadric Polytope (`BQP₃`) Realization -/

/-- Binary `{0, 1}` real indicator value `(if x i then 1 else 0)` of a Boolean assignment `x`. -/
def boolIndThirteenDim {m : ℕ} (x : Fin m → Bool) (i : Fin m) : ℝ :=
  if x i then 1 else 0

private theorem forall_finThree_thirteenDim {P : Fin 3 → Prop} :
    (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2⟩

/-- **Universal Three-Point Avoiding Probability Realization of `dualCorrKernel` on `ℝ¹³`**:
For every three-point configuration `pts : Fin 3 → SpaceThirteen`, there exists a probability
distribution `p : (Fin 3 → Bool) → ℝ` supported strictly on unit-distance-avoiding `{0, 1}`
assignments whose second-moment matrix equals `dualCorrKernel`. -/
theorem exists_threePoint_avoiding_probDist (pts : Fin 3 → SpaceThirteen) :
    ∃ p : (Fin 3 → Bool) → ℝ,
      (∀ x, 0 ≤ p x) ∧
      (∑ x : Fin 3 → Bool, p x) = 1 ∧
      (∀ (x : Fin 3 → Bool) (i j : Fin 3),
        dist (pts i) (pts j) = 1 → x i = true → x j = true → p x = 0) ∧
      (∀ i j : Fin 3,
        (∑ x : Fin 3 → Bool, p x * (boolIndThirteenDim x i * boolIndThirteenDim x j)) =
          dualCorrKernel (pts i) (pts j)) := by
  let w0 : ℝ := besselDualOpt
  let m01 : ℝ := dualCorrKernel (pts 0) (pts 1)
  let m02 : ℝ := dualCorrKernel (pts 0) (pts 2)
  let m12 : ℝ := dualCorrKernel (pts 1) (pts 2)
  have htri0 : 0 ≤ w0 - m01 - m02 + m12 := by
    have h := mul_nonneg besselDualOpt_pos.le
      (allArityHypermetric_dualNormCorr ![-1, 1, 1] (by decide) pts)
    simp only [Fin.sum_univ_three, Fin.isValue] at h
    have hs01 : dualNormCorr (dist (pts 1) (pts 0)) = dualNormCorr (dist (pts 0) (pts 1)) := by rw [dist_comm]
    have hs02 : dualNormCorr (dist (pts 2) (pts 0)) = dualNormCorr (dist (pts 0) (pts 2)) := by rw [dist_comm]
    have hs12 : dualNormCorr (dist (pts 2) (pts 1)) = dualNormCorr (dist (pts 1) (pts 2)) := by rw [dist_comm]
    dsimp [w0, m01, m02, m12, dualCorrKernel] at h ⊢
    norm_num [dist_self, dualNormCorr_zero, hs01, hs02, hs12] at h
    linarith
  have htri1 : 0 ≤ w0 - m01 - m12 + m02 := by
    have h := mul_nonneg besselDualOpt_pos.le
      (allArityHypermetric_dualNormCorr ![1, -1, 1] (by decide) pts)
    simp only [Fin.sum_univ_three, Fin.isValue] at h
    have hs01 : dualNormCorr (dist (pts 1) (pts 0)) = dualNormCorr (dist (pts 0) (pts 1)) := by rw [dist_comm]
    have hs02 : dualNormCorr (dist (pts 2) (pts 0)) = dualNormCorr (dist (pts 0) (pts 2)) := by rw [dist_comm]
    have hs12 : dualNormCorr (dist (pts 2) (pts 1)) = dualNormCorr (dist (pts 1) (pts 2)) := by rw [dist_comm]
    dsimp [w0, m01, m02, m12, dualCorrKernel] at h ⊢
    norm_num [dist_self, dualNormCorr_zero, hs01, hs02, hs12] at h
    linarith
  have htri2 : 0 ≤ w0 - m02 - m12 + m01 := by
    have h := mul_nonneg besselDualOpt_pos.le
      (allArityHypermetric_dualNormCorr ![1, 1, -1] (by decide) pts)
    simp only [Fin.sum_univ_three, Fin.isValue] at h
    have hs01 : dualNormCorr (dist (pts 1) (pts 0)) = dualNormCorr (dist (pts 0) (pts 1)) := by rw [dist_comm]
    have hs02 : dualNormCorr (dist (pts 2) (pts 0)) = dualNormCorr (dist (pts 0) (pts 2)) := by rw [dist_comm]
    have hs12 : dualNormCorr (dist (pts 2) (pts 1)) = dualNormCorr (dist (pts 1) (pts 2)) := by rw [dist_comm]
    dsimp [w0, m01, m02, m12, dualCorrKernel] at h ⊢
    norm_num [dist_self, dualNormCorr_zero, hs01, hs02, hs12] at h
    linarith
  have hm01_nn : 0 ≤ m01 := dualCorrKernel_nonneg _ _
  have hm02_nn : 0 ≤ m02 := dualCorrKernel_nonneg _ _
  have hm12_nn : 0 ≤ m12 := dualCorrKernel_nonneg _ _
  have hm01_le : m01 ≤ w0 := dualCorrKernel_le_diag _ _
  have hm02_le : m02 ≤ w0 := dualCorrKernel_le_diag _ _
  have hm12_le : m12 ≤ w0 := dualCorrKernel_le_diag _ _
  have hw0_hi : w0 < (1 / 1000 : ℝ) := lt_trans besselDualOpt_lt (by norm_num)
  let t : ℝ := max 0 (max (m01 + m02 - w0) (max (m01 + m12 - w0) (m02 + m12 - w0)))
  have ht_nn : 0 ≤ t := le_max_left _ _
  have ht_ge0 : m01 + m02 - w0 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have ht_ge1 : m01 + m12 - w0 ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have ht_ge2 : m02 + m12 - w0 ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have ht_le01 : t ≤ m01 := max_le hm01_nn (max_le (by linarith) (max_le (by linarith) (by linarith)))
  have ht_le02 : t ≤ m02 := max_le hm02_nn (max_le (by linarith) (max_le (by linarith) (by linarith)))
  have ht_le12 : t ≤ m12 := max_le hm12_nn (max_le (by linarith) (max_le (by linarith) (by linarith)))
  let p : (Fin 3 → Bool) → ℝ := fun x =>
    match x 0, x 1, x 2 with
    | true, true, true => t
    | true, true, false => m01 - t
    | true, false, true => m02 - t
    | false, true, true => m12 - t
    | true, false, false => w0 - m01 - m02 + t
    | false, true, false => w0 - m01 - m12 + t
    | false, false, true => w0 - m02 - m12 + t
    | false, false, false => 1 - 3 * w0 + m01 + m02 + m12 - t
  have hsum_univ : ∀ f : (Fin 3 → Bool) → ℝ,
      (∑ x : Fin 3 → Bool, f x) =
        f ![false, false, false] + f ![false, false, true] +
        f ![false, true, false] + f ![false, true, true] +
        f ![true, false, false] + f ![true, false, true] +
        f ![true, true, false] + f ![true, true, true] := by
    intro f
    let e3 : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
      { toFun := fun x => (x 0, x 1, x 2)
        invFun := fun b => ![b.1, b.2.1, b.2.2]
        left_inv := fun x => by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← Equiv.sum_comp e3.symm f]
    simp only [e3, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, Fintype.sum_bool]
    ring
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro x; dsimp [p]; cases x 0 <;> cases x 1 <;> cases x 2 <;> dsimp <;> linarith
  · rw [hsum_univ p]; dsimp [p]; ring
  · intro x
    rw [forall_finThree_thirteenDim]; simp only [forall_finThree_thirteenDim]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · intro hdist; rw [dist_self] at hdist; norm_num at hdist
    · intro hdist hx0 hx1
      have hm : m01 = 0 := dualCorrKernel_unit_eq_zero hdist
      have ht0 : t = 0 := le_antisymm (ht_le01.trans hm.le) ht_nn
      dsimp [p]; rw [hx0, hx1]; cases x 2 <;> dsimp <;> linarith
    · intro hdist hx0 hx2
      have hm : m02 = 0 := dualCorrKernel_unit_eq_zero hdist
      have ht0 : t = 0 := le_antisymm (ht_le02.trans hm.le) ht_nn
      dsimp [p]; rw [hx0, hx2]; cases x 1 <;> dsimp <;> linarith
    · intro hdist hx1 hx0
      have hm : m01 = 0 := (dualCorrKernel_symm _ _).trans (dualCorrKernel_unit_eq_zero hdist)
      have ht0 : t = 0 := le_antisymm (ht_le01.trans hm.le) ht_nn
      dsimp [p]; rw [hx0, hx1]; cases x 2 <;> dsimp <;> linarith
    · intro hdist; rw [dist_self] at hdist; norm_num at hdist
    · intro hdist hx1 hx2
      have hm : m12 = 0 := dualCorrKernel_unit_eq_zero hdist
      have ht0 : t = 0 := le_antisymm (ht_le12.trans hm.le) ht_nn
      dsimp [p]; rw [hx1, hx2]; cases x 0 <;> dsimp <;> linarith
    · intro hdist hx2 hx0
      have hm : m02 = 0 := (dualCorrKernel_symm _ _).trans (dualCorrKernel_unit_eq_zero hdist)
      have ht0 : t = 0 := le_antisymm (ht_le02.trans hm.le) ht_nn
      dsimp [p]; rw [hx0, hx2]; cases x 1 <;> dsimp <;> linarith
    · intro hdist hx2 hx1
      have hm : m12 = 0 := (dualCorrKernel_symm _ _).trans (dualCorrKernel_unit_eq_zero hdist)
      have ht0 : t = 0 := le_antisymm (ht_le12.trans hm.le) ht_nn
      dsimp [p]; rw [hx1, hx2]; cases x 0 <;> dsimp <;> linarith
    · intro hdist; rw [dist_self] at hdist; norm_num at hdist
  · rw [forall_finThree_thirteenDim]; simp only [forall_finThree_thirteenDim]
    have hs10 : dualCorrKernel (pts 1) (pts 0) = m01 := dualCorrKernel_symm _ _
    have hs20 : dualCorrKernel (pts 2) (pts 0) = m02 := dualCorrKernel_symm _ _
    have hs21 : dualCorrKernel (pts 2) (pts 1) = m12 := dualCorrKernel_symm _ _
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
      · rw [hsum_univ]
        dsimp [p, boolIndThirteenDim, w0, m01, m02, m12] at hs10 hs20 hs21 ⊢
        try simp only [dualCorrKernel_self, hs10, hs20, hs21]
        ring

/-- **Barrier Family (C) — Universal Three-Point Avoiding `BQP₃` Cut Barrier**:
Every valid homogeneous quadratic inequality on three-point unit-distance-avoiding `{0, 1}`
assignments in `ℝ¹³` has nonnegative expectation under `dualCorrKernel` (and `dualNormCorr`). -/
theorem bqpThree_avoiding_barrier_dualNormCorr
    (pts : Fin 3 → SpaceThirteen) (coeff : Fin 3 → Fin 3 → ℝ)
    (h_valid : ∀ x : Fin 3 → Bool,
      (∀ i j : Fin 3, dist (pts i) (pts j) = 1 → ¬ (x i = true ∧ x j = true)) →
      0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, coeff i j * (boolIndThirteenDim x i * boolIndThirteenDim x j)) :
    0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, coeff i j * dualNormCorr (dist (pts i) (pts j)) := by
  suffices h : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, coeff i j * dualCorrKernel (pts i) (pts j) by
    have heq : (∑ i : Fin 3, ∑ j : Fin 3, coeff i j * dualCorrKernel (pts i) (pts j)) =
        besselDualOpt * ∑ i : Fin 3, ∑ j : Fin 3, coeff i j * dualNormCorr (dist (pts i) (pts j)) := by
      unfold dualCorrKernel
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [heq] at h
    exact nonneg_of_mul_nonneg_right h besselDualOpt_pos
  obtain ⟨p, hp_nn, _, hp_avoid, hp_mom⟩ := exists_threePoint_avoiding_probDist pts
  simp_rw [← hp_mom]
  have hrew :
      (∑ i : Fin 3, ∑ j : Fin 3,
        coeff i j * (∑ x : Fin 3 → Bool, p x * (boolIndThirteenDim x i * boolIndThirteenDim x j))) =
      ∑ x : Fin 3 → Bool, p x *
        (∑ i : Fin 3, ∑ j : Fin 3, coeff i j * (boolIndThirteenDim x i * boolIndThirteenDim x j)) := by
    calc ∑ i : Fin 3, ∑ j : Fin 3,
          coeff i j * (∑ x : Fin 3 → Bool, p x * (boolIndThirteenDim x i * boolIndThirteenDim x j))
      _ = ∑ i : Fin 3, ∑ x : Fin 3 → Bool, ∑ j : Fin 3,
            coeff i j * (p x * (boolIndThirteenDim x i * boolIndThirteenDim x j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ x : Fin 3 → Bool, ∑ i : Fin 3, ∑ j : Fin 3,
            coeff i j * (p x * (boolIndThirteenDim x i * boolIndThirteenDim x j)) := Finset.sum_comm
      _ = ∑ x : Fin 3 → Bool, p x *
            (∑ i : Fin 3, ∑ j : Fin 3, coeff i j * (boolIndThirteenDim x i * boolIndThirteenDim x j)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hrew]
  refine Finset.sum_nonneg fun x _ => ?_
  by_cases hpx : p x = 0
  · rw [hpx, zero_mul]
  · refine mul_nonneg (hp_nn x) (h_valid x fun i j hd ⟨hxi, hxj⟩ => hpx (hp_avoid x i j hd hxi hxj))

/-! ### Barrier Family (D): Centered 13D Regular-Polytope, `D₁₃`, `E₈`, and Johnson Kissing Shells -/

private lemma dualSmoothKernel_lt_thirteen_thousandths_of_ge_sixtyEight {r : ℝ}
    (hr : (68 : ℝ) / 100 ≤ r) :
    dualSmoothKernel r < (13 : ℝ) / 1000 :=
  dualSmoothKernel_cs_lt_of_ge (c1 := 714 / 100) (c2 := 966 / 100) (c5 := 1649 / 100)
    (by norm_num) (by norm_num) (by norm_num)
    (by nlinarith [firstBesselRoot_gt])
    (by nlinarith [secondBesselRoot_gt])
    (by nlinarith [fifthBesselRoot_gt])
    (by norm_num)

private lemma dualSmoothKernel_lt_eleven_thousandths_of_ge_seventy {r : ℝ}
    (hr : (70 : ℝ) / 100 ≤ r) :
    dualSmoothKernel r < (11 : ℝ) / 1000 :=
  dualSmoothKernel_cs_lt_of_ge (c1 := 735 / 100) (c2 := 994 / 100) (c5 := 1698 / 100)
    (by norm_num) (by norm_num) (by norm_num)
    (by nlinarith [firstBesselRoot_gt])
    (by nlinarith [secondBesselRoot_gt])
    (by nlinarith [fifthBesselRoot_gt])
    (by norm_num)

private lemma dualSmoothKernel_lt_four_thousandths_of_ge_eightyFive {r : ℝ}
    (hr : (85 : ℝ) / 100 ≤ r) :
    dualSmoothKernel r < (4 : ℝ) / 1000 :=
  dualSmoothKernel_cs_lt_of_ge (c1 := 893 / 100) (c2 := 1207 / 100) (c5 := 2062 / 100)
    (by norm_num) (by norm_num) (by norm_num)
    (by nlinarith [firstBesselRoot_gt])
    (by nlinarith [secondBesselRoot_gt])
    (by nlinarith [fifthBesselRoot_gt])
    (by norm_num)

private lemma dualSmoothKernel_lt_one_thousandth_of_ge_oneHundredFifteen {r : ℝ}
    (hr : (115 : ℝ) / 100 ≤ r) :
    dualSmoothKernel r < (1 : ℝ) / 1000 :=
  dualSmoothKernel_cs_lt_of_ge (c1 := 1208 / 100) (c2 := 1633 / 100) (c5 := 2790 / 100)
    (by norm_num) (by norm_num) (by norm_num)
    (by nlinarith [firstBesselRoot_gt])
    (by nlinarith [secondBesselRoot_gt])
    (by nlinarith [fifthBesselRoot_gt])
    (by norm_num)

/-- **Barrier Family (D) — Centered 13D Regular-Polytope, `D₁₃`, `E₈`, `600`-Cell, and Johnson Shells**:
None of the canonical centered unit-distance spherical-shell inequalities
`α x₀² - ∑_{v ∈ U} x₀ x_v ≥ 0` in `ℝ¹³` can violate `dualNormCorr`:
1. Regular `13`-simplex (`|U| = 14, α = 1, r = √(13 / 28)`): `14 * F₁₃*(√(13 / 28)) < 1`.
2. Regular `13`-orthoplex (`|U| = 26, α = 2`) & orthogonal-distance `D₁₃` root shell
   (`|U| = 312, α ≥ 24`) at `r = √(1 / 2)`:
   `13 * F₁₃*(√(1 / 2)) < 1` and `312 * F₁₃*(√(1 / 2)) < 24`.
3. Kissing-radius `D₁₃` (`|U| = 312, r = 1`) and equatorial `E₈` (`|U| = 240, r = 1`) shells:
   `312 * F₁₃*(1) = 0`, and equatorial `600`-cell (`|U| = 120, α = 26, r = √(1 / 3)`):
   `120 * F₁₃*(√(1 / 3)) < 26`.
4. `13`-demihypercube `hγ₁₃` (`|U| = 4096, α = 144, r = √(13 / 8)`):
   `64 * F₁₃*(√(13 / 8)) < 1`, and `13`-cube `γ₁₃` (`|U| = 8192, α = 4096, r = √(13 / 4)`):
   `2 * F₁₃*(√(13 / 4)) < 1`.
5. Johnson shells `J(14, 2)` (`|U| = 91, α = 7, r = √(6 / 7)`) and `J(14, 7)`
   (`|U| = 3432, α ≥ 246, r = √(7 / 4)`):
   `13 * F₁₃*(√(6 / 7)) < 1` and `14 * F₁₃*(√(7 / 4)) < 1`. -/
theorem centered_shell_barrier_dualNormCorr :
    14 * dualNormCorr (Real.sqrt (13 / 28)) < 1 ∧
    13 * dualNormCorr (Real.sqrt (1 / 2)) < 1 ∧
    312 * dualNormCorr (Real.sqrt (1 / 2)) < 24 ∧
    312 * dualNormCorr 1 = 0 ∧
    120 * dualNormCorr (Real.sqrt (1 / 3)) < 26 ∧
    64 * dualNormCorr (Real.sqrt (13 / 8)) < 1 ∧
    2 * dualNormCorr (Real.sqrt (13 / 4)) < 1 ∧
    13 * dualNormCorr (Real.sqrt (6 / 7)) < 1 ∧
    14 * dualNormCorr (Real.sqrt (7 / 4)) < 1 := by
  have h1 : 14 * dualNormCorr (Real.sqrt (13 / 28)) < 1 := by
    have hr : (68 / 100 : ℝ) ≤ Real.sqrt (13 / 28) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [dualNormCorr_eq_dualSmoothKernel (by linarith)]
    linarith [dualSmoothKernel_lt_thirteen_thousandths_of_ge_sixtyEight hr]
  have h2 : 13 * dualNormCorr (Real.sqrt (1 / 2)) < 1 := by
    have hr : (70 / 100 : ℝ) ≤ Real.sqrt (1 / 2) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [dualNormCorr_eq_dualSmoothKernel (by linarith)]
    linarith [dualSmoothKernel_lt_eleven_thousandths_of_ge_seventy hr]
  have h3 : 312 * dualNormCorr (Real.sqrt (1 / 2)) < 24 := by
    have hr : (70 / 100 : ℝ) ≤ Real.sqrt (1 / 2) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [dualNormCorr_eq_dualSmoothKernel (by linarith)]
    linarith [dualSmoothKernel_lt_eleven_thousandths_of_ge_seventy hr]
  have h4 : 312 * dualNormCorr 1 = 0 := by simp [dualNormCorr_one]
  have h5 : 120 * dualNormCorr (Real.sqrt (1 / 3)) < 26 := by
    have hr : (57 / 100 : ℝ) ≤ Real.sqrt (1 / 3) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [dualNormCorr_eq_dualSmoothKernel (by linarith)]
    linarith [dualSmoothKernel_lt_fortyThree_thousandths_of_ge_fiftySeven hr]
  have h6 : 64 * dualNormCorr (Real.sqrt (13 / 8)) < 1 := by
    have hr : (115 / 100 : ℝ) ≤ Real.sqrt (13 / 8) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [dualNormCorr_eq_dualSmoothKernel (by linarith)]
    linarith [dualSmoothKernel_lt_one_thousandth_of_ge_oneHundredFifteen hr]
  have h7 : 2 * dualNormCorr (Real.sqrt (13 / 4)) < 1 := by
    have hr : (115 / 100 : ℝ) ≤ Real.sqrt (13 / 4) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [dualNormCorr_eq_dualSmoothKernel (by linarith)]
    linarith [dualSmoothKernel_lt_one_thousandth_of_ge_oneHundredFifteen hr]
  have h8 : 13 * dualNormCorr (Real.sqrt (6 / 7)) < 1 := by
    have hr : (85 / 100 : ℝ) ≤ Real.sqrt (6 / 7) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [dualNormCorr_eq_dualSmoothKernel (by linarith)]
    linarith [dualSmoothKernel_lt_four_thousandths_of_ge_eightyFive hr]
  have h9 : 14 * dualNormCorr (Real.sqrt (7 / 4)) < 1 := by
    have hr : (115 / 100 : ℝ) ≤ Real.sqrt (7 / 4) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [dualNormCorr_eq_dualSmoothKernel (by linarith)]
    linarith [dualSmoothKernel_lt_one_thousandth_of_ge_oneHundredFifteen hr]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end

end TruthMines.UnitDistanceDensityThirteenDim
