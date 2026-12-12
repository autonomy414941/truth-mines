import TruthMines.UnitDistanceDensity16D.BesselSeriesSoundness
import TruthMines.UnitDistanceDensity16D.BesselHankelEvalSoundness

/-!
# Top-Level Soundness of `evalUnitBessel16D` and `evalOm14Om16Nat`

Combines `BesselSeriesSoundness` (`0 ≤ y < 16`) and `BesselHankelEvalSoundness` (`y ≥ 16`) to
establish pure-kernel uniform ULP bounds at scale `B_LO = 2^31` across `[0, T_TAIL_MAX]`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity16D

open TruthMines.UnitDistanceDensity4D
open TruthMines.KernelFixedPoint

noncomputable section

private theorem evalUnitBessel16D_of_ge {t0Num : Nat} (h16 : 16 * T_GRID ≤ t0Num) :
    evalUnitBessel16D t0Num =
      (let (ok, j1, j2, om4, om6, om8, om10, om12, om14, _) := evalHankelLarge16D B_HI t0Num t0Num T_GRID
       (ok, j1, j2, om4, om6, om8, om10, om12, om14)) :=
  ite_eq_right (by
    have hble : Nat.ble (Nat.mul 16 T_GRID) t0Num = true := Nat.ble_eq.mpr h16
    rw [hble]; decide)

private theorem evalUnitBessel16D_of_lt {t0Num : Nat} (hlt : t0Num < 16 * T_GRID) :
    evalUnitBessel16D t0Num =
      (let u := Nat.div (Nat.mul B_SER (Nat.mul t0Num t0Num)) (Nat.mul 4 (Nat.mul T_GRID T_GRID))
       let w := Nat.div (Nat.mul u u) B_SER
       let j0 := evalSeriesUW 1 j0EvenDens j0OddDens u w
       let om4 := evalSeriesUW 2 om4EvenDens om4OddDens u w
       let om6 := evalSeriesUW 3 om6EvenDens om6OddDens u w
       let om8 := evalSeriesUW 4 om8EvenDens om8OddDens u w
       let om10 := evalSeriesUW 5 om10EvenDens om10OddDens u w
       let om12 := evalSeriesUW 6 om12EvenDens om12OddDens u w
       let om14 := evalSeriesUW 7 om14EvenDens om14OddDens u w
       let j1 := sTdivNat (sMulNat om4 t0Num) (Nat.mul 2 T_GRID)
       (true, j1, sAdd om4 (sNeg j0), om4, om6, om8, om10, om12, om14)) :=
  ite_eq_left (by
    have hble : Nat.ble (Nat.mul 16 T_GRID) t0Num = false :=
      Bool.eq_false_iff.mpr fun h => Nat.not_le_of_gt hlt (Nat.ble_eq.mp h)
    rw [hble]; rfl)

private theorem unit_small_tuple_eq (t0Num : Nat) :
    (let u := Nat.div (Nat.mul B_SER (Nat.mul t0Num t0Num)) (Nat.mul 4 (Nat.mul T_GRID T_GRID))
     let w := Nat.div (Nat.mul u u) B_SER
     let j0 := evalSeriesUW 1 j0EvenDens j0OddDens u w
     let om4 := evalSeriesUW 2 om4EvenDens om4OddDens u w
     let om6 := evalSeriesUW 3 om6EvenDens om6OddDens u w
     let om8 := evalSeriesUW 4 om8EvenDens om8OddDens u w
     let om10 := evalSeriesUW 5 om10EvenDens om10OddDens u w
     let om12 := evalSeriesUW 6 om12EvenDens om12OddDens u w
     let om14 := evalSeriesUW 7 om14EvenDens om14OddDens u w
     let j1 := sTdivNat (sMulNat om4 t0Num) (Nat.mul 2 T_GRID)
     (true, j1, sAdd om4 (sNeg j0), om4, om6, om8, om10, om12, om14)) =
    (let u := (B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID))
     let w := (u * u) / B_SER
     (true,
      sTdivNat (sMulNat (evalSeriesUW 2 om4EvenDens om4OddDens u w) t0Num) (2 * T_GRID),
      sAdd (evalSeriesUW 2 om4EvenDens om4OddDens u w)
           (sNeg (evalSeriesUW 1 j0EvenDens j0OddDens u w)),
      evalSeriesUW 2 om4EvenDens om4OddDens u w,
      evalSeriesUW 3 om6EvenDens om6OddDens u w,
      evalSeriesUW 4 om8EvenDens om8OddDens u w,
      evalSeriesUW 5 om10EvenDens om10OddDens u w,
      evalSeriesUW 6 om12EvenDens om12OddDens u w,
      evalSeriesUW 7 om14EvenDens om14OddDens u w)) := by
  dsimp only
  simp only [nat_mul_def, nat_div_def]

theorem evalUnitBessel16D_sound {t0Num : Nat} {ok_u : Bool}
    {j1_u j2_u om4_u om6_u om8_u om10_u om12_u om14_u : SInt}
    (ht0 : t0Num ≤ T_TAIL_MAX_NUM)
    (hu_ev : evalUnitBessel16D t0Num = (ok_u, j1_u, j2_u, om4_u, om6_u, om8_u, om10_u, om12_u, om14_u))
    (hok_u : ok_u = true) :
    let t₀ : ℝ := (t0Num : ℝ) / 16384
    |j1_u.toReal - (B_LO : ℝ) * besselJ 1 t₀| ≤ 100 ∧
    |j2_u.toReal - (B_LO : ℝ) * besselJ 2 t₀| ≤ 200 ∧
    |om4_u.toReal - (B_LO : ℝ) * omega4 t₀| ≤ 60 ∧
    |om6_u.toReal - (B_LO : ℝ) * omega6 t₀| ≤ 22 ∧
    |om8_u.toReal - (B_LO : ℝ) * omega8 t₀| ≤ 10 ∧
    |om10_u.toReal - (B_LO : ℝ) * omega10 t₀| ≤ 10 ∧
    |om12_u.toReal - (B_LO : ℝ) * omega12 t₀| ≤ 10 ∧
    |om14_u.toReal - (B_LO : ℝ) * omega14 t₀| ≤ 14 := by
  dsimp only
  have hTG : T_GRID = 16384 := rfl
  by_cases h16 : 16 * T_GRID ≤ t0Num
  · rw [evalUnitBessel16D_of_ge h16] at hu_ev
    rcases hres : evalHankelLarge16D B_HI t0Num t0Num T_GRID with
      ⟨ok, j1, j2, om4, om6, om8, om10, om12, om14, om16⟩
    rw [hres] at hu_ev
    dsimp only at hu_ev
    simp only [Prod.mk.injEq] at hu_ev
    rcases hu_ev with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases evalHankelLarge16D_sound (rHi := B_HI) (t0Num := t0Num) (n := t0Num)
      (dy := T_GRID) (r := 1) (by unfold T_GRID; omega) h16
      (by simp) (by simp) ht0 (by unfold T_GRID; norm_num) hres hok_u with
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  · have hlt : t0Num < 16 * T_GRID := Nat.lt_of_not_le h16
    rw [evalUnitBessel16D_of_lt hlt, unit_small_tuple_eq] at hu_ev
    dsimp only at hu_ev
    simp only [Prod.mk.injEq] at hu_ev
    rcases hu_ev with ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hj0 := small_j0_sound (n := t0Num) (dy := T_GRID) (by unfold T_GRID; omega) hlt
    have hom4 := small_om4_sound (n := t0Num) (dy := T_GRID) (by unfold T_GRID; omega) hlt
    have hom6 := small_om6_sound (n := t0Num) (dy := T_GRID) (by unfold T_GRID; omega) hlt
    have hom8 := small_om8_sound (n := t0Num) (dy := T_GRID) (by unfold T_GRID; omega) hlt
    have hom10 := small_om10_sound (n := t0Num) (dy := T_GRID) (by unfold T_GRID; omega) hlt
    have hom12 := small_om12_sound (n := t0Num) (dy := T_GRID) (by unfold T_GRID; omega) hlt
    have hom14 := small_om14_sound (n := t0Num) (dy := T_GRID) (by unfold T_GRID; omega) hlt
    dsimp only at hj0 hom4 hom6 hom8 hom10 hom12 hom14
    generalize evalSeriesUW 1 j0EvenDens j0OddDens
      ((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID)))
      ((((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID))) *
        ((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID)))) / B_SER) = j0_s at hj0 ⊢
    generalize evalSeriesUW 2 om4EvenDens om4OddDens
      ((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID)))
      ((((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID))) *
        ((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID)))) / B_SER) = om4_s at hom4 ⊢
    generalize evalSeriesUW 3 om6EvenDens om6OddDens
      ((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID)))
      ((((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID))) *
        ((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID)))) / B_SER) = om6_s at hom6 ⊢
    generalize evalSeriesUW 4 om8EvenDens om8OddDens
      ((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID)))
      ((((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID))) *
        ((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID)))) / B_SER) = om8_s at hom8 ⊢
    generalize evalSeriesUW 5 om10EvenDens om10OddDens
      ((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID)))
      ((((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID))) *
        ((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID)))) / B_SER) = om10_s at hom10 ⊢
    generalize evalSeriesUW 6 om12EvenDens om12OddDens
      ((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID)))
      ((((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID))) *
        ((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID)))) / B_SER) = om12_s at hom12 ⊢
    generalize evalSeriesUW 7 om14EvenDens om14OddDens
      ((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID)))
      ((((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID))) *
        ((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID)))) / B_SER) = om14_s at hom14 ⊢
    rw [hTG] at hj0 hom4 hom6 hom8 hom10 hom12 hom14 ⊢
    have hj1_id : besselJ 1 ((t0Num : ℝ) / 16384) =
        ((t0Num : ℝ) / 32768) * omega4 ((t0Num : ℝ) / 16384) := by
      have h := mul_omega4_eq_two_besselJ_one ((t0Num : ℝ) / 16384)
      linarith
    have hj1 :
        |(sTdivNat (sMulNat om4_s t0Num) (2 * 16384)).toReal -
          (B_LO : ℝ) * besselJ 1 ((t0Num : ℝ) / 16384)| ≤ 100 := by
      have ht := abs_sTdivNat_sub_div_le (sMulNat om4_s t0Num) (by omega : 1 ≤ 2 * 16384)
      rw [sMulNat_toReal] at ht
      have hltR : (t0Num : ℝ) < 262144 := by rw [hTG] at hlt; exact_mod_cast hlt
      have ht0_half : (t0Num : ℝ) / 32768 ≤ 8 := by linarith
      have hq :
          |(om4_s.toReal * (t0Num : ℝ)) / ((2 * 16384 : Nat) : ℝ) -
            (B_LO : ℝ) * besselJ 1 ((t0Num : ℝ) / 16384)| ≤ 16 := by
        rw [hj1_id]
        have hrew :
            (om4_s.toReal * (t0Num : ℝ)) / ((2 * 16384 : Nat) : ℝ) -
              (B_LO : ℝ) * (((t0Num : ℝ) / 32768) * omega4 ((t0Num : ℝ) / 16384)) =
            ((t0Num : ℝ) / 32768) * (om4_s.toReal - (B_LO : ℝ) * omega4 ((t0Num : ℝ) / 16384)) := by
          push_cast; ring
        rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
        calc ((t0Num : ℝ) / 32768) * |om4_s.toReal - (B_LO : ℝ) * omega4 ((t0Num : ℝ) / 16384)|
          _ ≤ 8 * 2 := mul_le_mul ht0_half hom4 (abs_nonneg _) (by norm_num)
          _ = 16 := by norm_num
      exact ((abs_sub_le _ _ _).trans (add_le_add ht hq)).trans (by norm_num)
    have hj2_id : besselJ 2 ((t0Num : ℝ) / 16384) =
        omega4 ((t0Num : ℝ) / 16384) - besselJ 0 ((t0Num : ℝ) / 16384) := by
      linarith [omega4_eq_besselJ_zero_add_two ((t0Num : ℝ) / 16384)]
    have hj2 : |(sAdd om4_s (sNeg j0_s)).toReal - (B_LO : ℝ) * besselJ 2 ((t0Num : ℝ) / 16384)| ≤ 200 := by
      rw [sAdd_toReal, sNeg_toReal, hj2_id]
      have hrew : (om4_s.toReal + -j0_s.toReal) - (B_LO : ℝ) * (omega4 ((t0Num : ℝ) / 16384) -
            besselJ 0 ((t0Num : ℝ) / 16384)) =
          (om4_s.toReal - (B_LO : ℝ) * omega4 ((t0Num : ℝ) / 16384)) -
          (j0_s.toReal - (B_LO : ℝ) * besselJ 0 ((t0Num : ℝ) / 16384)) := by ring
      rw [hrew]
      linarith [abs_sub (om4_s.toReal - (B_LO : ℝ) * omega4 ((t0Num : ℝ) / 16384))
                        (j0_s.toReal - (B_LO : ℝ) * besselJ 0 ((t0Num : ℝ) / 16384))]
    exact ⟨hj1, hj2, hom4.trans (by norm_num), hom6.trans (by norm_num),
           hom8.trans (by norm_num), hom10.trans (by norm_num), hom12.trans (by norm_num),
           hom14.trans (by norm_num)⟩

private theorem evalOm14Om16Nat_of_ge {rNum rDen rHi t0Num : Nat}
    (h16 : 16 * (T_GRID * rDen) ≤ rNum * t0Num) :
    evalOm14Om16Nat rNum rDen rHi t0Num =
      (let (ok, _, _, _, _, _, _, _, om14, om16) :=
         evalHankelLarge16D rHi t0Num (Nat.mul rNum t0Num) (Nat.mul T_GRID rDen)
       (ok, om14, om16)) :=
  ite_eq_right (by
    have hble : Nat.ble (Nat.mul 16 (Nat.mul T_GRID rDen)) (Nat.mul rNum t0Num) = true := by
      simp only [nat_mul_def]; exact Nat.ble_eq.mpr h16
    rw [hble]; decide)

private theorem evalOm14Om16Nat_of_lt {rNum rDen rHi t0Num : Nat}
    (hlt : rNum * t0Num < 16 * (T_GRID * rDen)) :
    evalOm14Om16Nat rNum rDen rHi t0Num =
      (let n := Nat.mul rNum t0Num
       let dy := Nat.mul T_GRID rDen
       let u := Nat.div (Nat.mul B_SER (Nat.mul n n)) (Nat.mul 4 (Nat.mul dy dy))
       let w := Nat.div (Nat.mul u u) B_SER
       let om14 := evalSeriesUW 7 om14EvenDens om14OddDens u w
       let om16 := evalSeriesUW 8 om16EvenDens om16OddDens u w
       (true, om14, om16)) :=
  ite_eq_left (by
    have hble : Nat.ble (Nat.mul 16 (Nat.mul T_GRID rDen)) (Nat.mul rNum t0Num) = false := by
      simp only [nat_mul_def]
      exact Bool.eq_false_iff.mpr fun h => Nat.not_le_of_gt hlt (Nat.ble_eq.mp h)
    rw [hble]; rfl)

private theorem rad_small_tuple_eq (rNum rDen t0Num : Nat) :
    (let n := Nat.mul rNum t0Num
     let dy := Nat.mul T_GRID rDen
     let u := Nat.div (Nat.mul B_SER (Nat.mul n n)) (Nat.mul 4 (Nat.mul dy dy))
     let w := Nat.div (Nat.mul u u) B_SER
     let om14 := evalSeriesUW 7 om14EvenDens om14OddDens u w
     let om16 := evalSeriesUW 8 om16EvenDens om16OddDens u w
     (true, om14, om16)) =
    (let n := rNum * t0Num
     let dy := T_GRID * rDen
     let u := (B_SER * (n * n)) / (4 * (dy * dy))
     let w := (u * u) / B_SER
     (true,
      evalSeriesUW 7 om14EvenDens om14OddDens u w,
      evalSeriesUW 8 om16EvenDens om16OddDens u w)) := by
  dsimp only
  simp only [nat_mul_def, nat_div_def]

theorem evalOm14Om16Nat_sound {rNum rDen rHi t0Num : Nat} {ok_o : Bool} {om14_o om16_o : SInt}
    (hrDen : 1 ≤ rDen)
    (hr_lo : (rHi : ℝ) ≤ (B_HI : ℝ) * ((rNum : ℝ) / (rDen : ℝ)))
    (hr_hi : (B_HI : ℝ) * ((rNum : ℝ) / (rDen : ℝ)) ≤ (rHi : ℝ) + 1)
    (ht0 : t0Num ≤ T_TAIL_MAX_NUM)
    (ho_ev : evalOm14Om16Nat rNum rDen rHi t0Num = (ok_o, om14_o, om16_o))
    (hok_o : ok_o = true) :
    let y : ℝ := ((rNum : ℝ) / (rDen : ℝ)) * ((t0Num : ℝ) / 16384)
    |om14_o.toReal - (B_LO : ℝ) * omega14 y| ≤ 14 ∧
    |om16_o.toReal - (B_LO : ℝ) * omega16 y| ≤ 20 := by
  dsimp only
  have hrDen_pos : (0 : ℝ) < (rDen : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hrDen)
  let n := rNum * t0Num
  let dy := T_GRID * rDen
  have hy_eq : (n : ℝ) / (dy : ℝ) = ((rNum : ℝ) / (rDen : ℝ)) * ((t0Num : ℝ) / 16384) := by
    dsimp only [n, dy]; rw [show T_GRID = 16384 from rfl]; push_cast; field_simp [hrDen_pos.ne']
  have hdy : 1 ≤ dy := by dsimp only [dy]; rw [show T_GRID = 16384 from rfl]; omega
  by_cases h16 : 16 * dy ≤ n
  · rw [evalOm14Om16Nat_of_ge h16] at ho_ev
    have hn_raw : Nat.mul rNum t0Num = n := by simp only [n, nat_mul_def]
    have hdy_raw : Nat.mul T_GRID rDen = dy := by simp only [dy, nat_mul_def]
    rw [hn_raw, hdy_raw] at ho_ev
    rcases hres : evalHankelLarge16D rHi t0Num n dy with
      ⟨ok, j1, j2, om4, om6, om8, om10, om12, om14, om16⟩
    rw [hres] at ho_ev
    dsimp only at ho_ev
    simp only [Prod.mk.injEq] at ho_ev
    rcases ho_ev with ⟨rfl, rfl, rfl⟩
    rcases evalHankelLarge16D_sound (rHi := rHi) (t0Num := t0Num) (n := n) (dy := dy)
      hdy h16 hr_lo hr_hi ht0 hy_eq hres hok_o with ⟨_, _, _, _, _, _, _, h8, h9⟩
    rw [hy_eq] at h8 h9
    exact ⟨h8, h9⟩
  · have hlt : n < 16 * dy := Nat.lt_of_not_le h16
    rw [evalOm14Om16Nat_of_lt hlt, rad_small_tuple_eq] at ho_ev
    dsimp only at ho_ev
    simp only [Prod.mk.injEq] at ho_ev
    rcases ho_ev with ⟨_, rfl, rfl⟩
    have hom14 := small_om14_sound (n := n) (dy := dy) hdy hlt
    have hom16 := small_om16_sound (n := n) (dy := dy) hdy hlt
    dsimp only [n, dy] at hom14 hom16
    generalize evalSeriesUW 7 om14EvenDens om14OddDens
      ((B_SER * ((rNum * t0Num) * (rNum * t0Num))) / (4 * ((T_GRID * rDen) * (T_GRID * rDen))))
      ((((B_SER * ((rNum * t0Num) * (rNum * t0Num))) / (4 * ((T_GRID * rDen) * (T_GRID * rDen)))) *
        ((B_SER * ((rNum * t0Num) * (rNum * t0Num))) / (4 * ((T_GRID * rDen) * (T_GRID * rDen))))) /
        B_SER) = om14_s at hom14 ⊢
    generalize evalSeriesUW 8 om16EvenDens om16OddDens
      ((B_SER * ((rNum * t0Num) * (rNum * t0Num))) / (4 * ((T_GRID * rDen) * (T_GRID * rDen))))
      ((((B_SER * ((rNum * t0Num) * (rNum * t0Num))) / (4 * ((T_GRID * rDen) * (T_GRID * rDen)))) *
        ((B_SER * ((rNum * t0Num) * (rNum * t0Num))) / (4 * ((T_GRID * rDen) * (T_GRID * rDen))))) /
        B_SER) = om16_s at hom16 ⊢
    rw [hy_eq] at hom14 hom16
    exact ⟨hom14.trans (by norm_num), hom16.trans (by norm_num)⟩

end

end TruthMines.UnitDistanceDensity16D
