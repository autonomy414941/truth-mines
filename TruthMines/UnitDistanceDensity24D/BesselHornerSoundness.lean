import TruthMines.UnitDistanceDensity24D.BesselSeriesSoundness
import TruthMines.UnitDistanceDensity24D.BesselHankelEvalSoundness
import TruthMines.Core.Verification.SphericalDualLP

/-!
# Top-Level Soundness of `evalUnitBessel24D` and `evalOm22Om24Nat`

Combines `BesselSeriesSoundness` (`0 ≤ y < 40`) and `BesselHankelEvalSoundness` (`y ≥ 40`) to
establish pure-kernel uniform ULP bounds at scale `B_EVAL = 2^40` across `[0, T_TAIL_MAX]`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity24D

open TruthMines.UnitDistanceDensity10D (omega6 omega8 omega10)
open TruthMines.UnitDistanceDensity12D (omega12)
open TruthMines.UnitDistanceDensity14D (omega14)
open TruthMines.UnitDistanceDensity16D (omega16)
open TruthMines.UnitDistanceDensity18D (omega18)
open TruthMines.UnitDistanceDensity20D (omega20)
open TruthMines.Core.BesselIntervalSoundness (small_j0_sound small_om4_sound)

open TruthMines.UnitDistanceDensity4D
open TruthMines.KernelFixedPoint

noncomputable section

private theorem evalUnitBessel24D_of_ge {t0Num : Nat} (h40 : 40 * T_GRID ≤ t0Num) :
    evalUnitBessel24D t0Num =
      (let (ok, j1, j2, om4, om6, om8, om10, om12, om14, om16, om18, om20, om22, _) :=
         evalHankelLarge24D B_HI t0Num t0Num T_GRID
       (ok, j1, j2, om4, om6, om8, om10, om12, om14, om16, om18, om20, om22)) :=
  ite_eq_right (by
    have hble : Nat.ble (Nat.mul 40 T_GRID) t0Num = true := Nat.ble_eq.mpr h40
    rw [hble]; decide)

private theorem evalUnitBessel24D_of_lt {t0Num : Nat} (hlt : t0Num < 40 * T_GRID) :
    evalUnitBessel24D t0Num =
      (let u := Nat.div (Nat.mul B_SER (Nat.mul t0Num t0Num)) (Nat.mul 4 (Nat.mul T_GRID T_GRID))
       let w := Nat.div (Nat.mul u u) B_SER
       let j0 := evalSeriesUW 1 j0EvenDens j0OddDens u w
       let om4 := evalSeriesUW 2 om4EvenDens om4OddDens u w
       let om6 := evalSeriesUW 3 om6EvenDens om6OddDens u w
       let om8 := evalSeriesUW 4 om8EvenDens om8OddDens u w
       let om10 := evalSeriesUW 5 om10EvenDens om10OddDens u w
       let om12 := evalSeriesUW 6 om12EvenDens om12OddDens u w
       let om14 := evalSeriesUW 7 om14EvenDens om14OddDens u w
       let om16 := evalSeriesUW 8 om16EvenDens om16OddDens u w
       let om18 := evalSeriesUW 9 om18EvenDens om18OddDens u w
       let om20 := evalSeriesUW 10 om20EvenDens om20OddDens u w
       let om22 := evalSeriesUW 11 om22EvenDens om22OddDens u w
       let j1 := sTdivNat (sMulNat om4 t0Num) (Nat.mul 2 T_GRID)
       (true, j1, sAdd om4 (sNeg j0), om4, om6, om8, om10, om12, om14, om16, om18, om20, om22)) :=
  ite_eq_left (by
    have hble : Nat.ble (Nat.mul 40 T_GRID) t0Num = false :=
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
     let om16 := evalSeriesUW 8 om16EvenDens om16OddDens u w
     let om18 := evalSeriesUW 9 om18EvenDens om18OddDens u w
     let om20 := evalSeriesUW 10 om20EvenDens om20OddDens u w
     let om22 := evalSeriesUW 11 om22EvenDens om22OddDens u w
     let j1 := sTdivNat (sMulNat om4 t0Num) (Nat.mul 2 T_GRID)
     (true, j1, sAdd om4 (sNeg j0), om4, om6, om8, om10, om12, om14, om16, om18, om20, om22)) =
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
      evalSeriesUW 7 om14EvenDens om14OddDens u w,
      evalSeriesUW 8 om16EvenDens om16OddDens u w,
      evalSeriesUW 9 om18EvenDens om18OddDens u w,
      evalSeriesUW 10 om20EvenDens om20OddDens u w,
      evalSeriesUW 11 om22EvenDens om22OddDens u w)) := by
  dsimp only
  simp only [nat_mul_def, nat_div_def]

theorem evalUnitBessel24D_sound {t0Num : Nat} {ok_u : Bool}
    {j1_u j2_u om4_u om6_u om8_u om10_u om12_u om14_u om16_u om18_u om20_u om22_u : SInt}
    (ht0 : t0Num ≤ T_TAIL_MAX_NUM)
    (hu_ev : evalUnitBessel24D t0Num =
      (ok_u, j1_u, j2_u, om4_u, om6_u, om8_u, om10_u, om12_u, om14_u, om16_u, om18_u, om20_u, om22_u))
    (hok_u : ok_u = true) :
    let t₀ : ℝ := (t0Num : ℝ) / 65536
    |j1_u.toReal - (B_EVAL : ℝ) * besselJ 1 t₀| ≤ 84000 ∧
    |j2_u.toReal - (B_EVAL : ℝ) * besselJ 2 t₀| ≤ 448000 ∧
    |om4_u.toReal - (B_EVAL : ℝ) * omega4 t₀| ≤ 5440 ∧
    |om6_u.toReal - (B_EVAL : ℝ) * omega6 t₀| ≤ 2000 ∧
    |om8_u.toReal - (B_EVAL : ℝ) * omega8 t₀| ≤ 120 ∧
    |om10_u.toReal - (B_EVAL : ℝ) * omega10 t₀| ≤ 70 ∧
    |om12_u.toReal - (B_EVAL : ℝ) * omega12 t₀| ≤ 16 ∧
    |om14_u.toReal - (B_EVAL : ℝ) * omega14 t₀| ≤ 12 ∧
    |om16_u.toReal - (B_EVAL : ℝ) * omega16 t₀| ≤ 8 ∧
    |om18_u.toReal - (B_EVAL : ℝ) * omega18 t₀| ≤ 8 ∧
    |om20_u.toReal - (B_EVAL : ℝ) * omega20 t₀| ≤ 8 ∧
    |om22_u.toReal - (B_EVAL : ℝ) * omega22 t₀| ≤ 8 := by
  dsimp only
  have hTG : T_GRID = 65536 := rfl
  by_cases h40 : 40 * T_GRID ≤ t0Num
  · rw [evalUnitBessel24D_of_ge h40] at hu_ev
    rcases hres : evalHankelLarge24D B_HI t0Num t0Num T_GRID with
      ⟨ok, j1, j2, om4, om6, om8, om10, om12, om14, om16, om18, om20, om22, om24⟩
    rw [hres] at hu_ev
    dsimp only at hu_ev
    simp only [Prod.mk.injEq] at hu_ev
    rcases hu_ev with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases evalHankelLarge24D_sound (rHi := B_HI) (t0Num := t0Num) (n := t0Num)
      (dy := T_GRID) (r := 1) (by unfold T_GRID; omega) h40
      (by simp) (by simp) ht0 (by unfold T_GRID; norm_num) hres hok_u with
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  · have hlt : t0Num < 40 * T_GRID := Nat.lt_of_not_le h40
    rw [evalUnitBessel24D_of_lt hlt, unit_small_tuple_eq] at hu_ev
    dsimp only at hu_ev
    simp only [Prod.mk.injEq] at hu_ev
    rcases hu_ev with ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hj0 := small_j0_sound (n := t0Num) (dy := T_GRID) (by unfold T_GRID; omega) hlt
    have hom4 := small_om4_sound (n := t0Num) (dy := T_GRID) (by unfold T_GRID; omega) hlt
    have hom6 := small_om6_sound (n := t0Num) (dy := T_GRID) (by unfold T_GRID; omega) hlt
    have hom8 := small_om8_sound (n := t0Num) (dy := T_GRID) (by unfold T_GRID; omega) hlt
    have hom10 := small_om10_sound (n := t0Num) (dy := T_GRID) (by unfold T_GRID; omega) hlt
    have hom12 := small_om12_sound (n := t0Num) (dy := T_GRID) (by unfold T_GRID; omega) hlt
    have hom14 := small_om14_sound (n := t0Num) (dy := T_GRID) (by unfold T_GRID; omega) hlt
    have hom16 := small_om16_sound (n := t0Num) (dy := T_GRID) (by unfold T_GRID; omega) hlt
    have hom18 := small_om18_sound (n := t0Num) (dy := T_GRID) (by unfold T_GRID; omega) hlt
    have hom20 := small_om20_sound (n := t0Num) (dy := T_GRID) (by unfold T_GRID; omega) hlt
    have hom22 := small_om22_sound (n := t0Num) (dy := T_GRID) (by unfold T_GRID; omega) hlt
    dsimp only at hj0 hom4 hom6 hom8 hom10 hom12 hom14 hom16 hom18 hom20 hom22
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
    generalize evalSeriesUW 8 om16EvenDens om16OddDens
      ((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID)))
      ((((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID))) *
        ((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID)))) / B_SER) = om16_s at hom16 ⊢
    generalize evalSeriesUW 9 om18EvenDens om18OddDens
      ((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID)))
      ((((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID))) *
        ((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID)))) / B_SER) = om18_s at hom18 ⊢
    generalize evalSeriesUW 10 om20EvenDens om20OddDens
      ((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID)))
      ((((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID))) *
        ((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID)))) / B_SER) = om20_s at hom20 ⊢
    generalize evalSeriesUW 11 om22EvenDens om22OddDens
      ((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID)))
      ((((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID))) *
        ((B_SER * (t0Num * t0Num)) / (4 * (T_GRID * T_GRID)))) / B_SER) = om22_s at hom22 ⊢
    rw [hTG] at hj0 hom4 hom6 hom8 hom10 hom12 hom14 hom16 hom18 hom20 hom22 ⊢
    have hj1_id : besselJ 1 ((t0Num : ℝ) / 65536) =
        ((t0Num : ℝ) / 131072) * omega4 ((t0Num : ℝ) / 65536) := by
      have h := mul_omega4_eq_two_besselJ_one ((t0Num : ℝ) / 65536)
      linarith
    have hj1 :
        |(sTdivNat (sMulNat om4_s t0Num) (2 * 65536)).toReal -
          (B_EVAL : ℝ) * besselJ 1 ((t0Num : ℝ) / 65536)| ≤ 84000 := by
      have ht := abs_sTdivNat_sub_div_le (sMulNat om4_s t0Num) (by omega : 1 ≤ 2 * 65536)
      rw [sMulNat_toReal] at ht
      have hltR : (t0Num : ℝ) < 2621440 := by rw [hTG] at hlt; exact_mod_cast hlt
      have ht0_half : (t0Num : ℝ) / 131072 ≤ 20 := by linarith
      have hq :
          |(om4_s.toReal * (t0Num : ℝ)) / ((2 * 65536 : Nat) : ℝ) -
            (B_EVAL : ℝ) * besselJ 1 ((t0Num : ℝ) / 65536)| ≤ 120 := by
        rw [hj1_id]
        have hrew :
            (om4_s.toReal * (t0Num : ℝ)) / ((2 * 65536 : Nat) : ℝ) -
              (B_EVAL : ℝ) * (((t0Num : ℝ) / 131072) * omega4 ((t0Num : ℝ) / 65536)) =
            ((t0Num : ℝ) / 131072) * (om4_s.toReal - (B_EVAL : ℝ) * omega4 ((t0Num : ℝ) / 65536)) := by
          push_cast; ring
        rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
        calc ((t0Num : ℝ) / 131072) * |om4_s.toReal - (B_EVAL : ℝ) * omega4 ((t0Num : ℝ) / 65536)|
          _ ≤ 20 * 6 := mul_le_mul ht0_half hom4 (abs_nonneg _) (by norm_num)
          _ = 120 := by norm_num
      exact ((abs_sub_le _ _ _).trans (add_le_add ht hq)).trans (by norm_num)
    have hj2_id : besselJ 2 ((t0Num : ℝ) / 65536) =
        omega4 ((t0Num : ℝ) / 65536) - besselJ 0 ((t0Num : ℝ) / 65536) := by
      linarith [omega4_eq_besselJ_zero_add_two ((t0Num : ℝ) / 65536)]
    have hj2 : |(sAdd om4_s (sNeg j0_s)).toReal - (B_EVAL : ℝ) * besselJ 2 ((t0Num : ℝ) / 65536)| ≤ 448000 := by
      rw [sAdd_toReal, sNeg_toReal, hj2_id]
      have hrew : (om4_s.toReal + -j0_s.toReal) - (B_EVAL : ℝ) * (omega4 ((t0Num : ℝ) / 65536) -
            besselJ 0 ((t0Num : ℝ) / 65536)) =
          (om4_s.toReal - (B_EVAL : ℝ) * omega4 ((t0Num : ℝ) / 65536)) -
          (j0_s.toReal - (B_EVAL : ℝ) * besselJ 0 ((t0Num : ℝ) / 65536)) := by ring
      rw [hrew]
      linarith [abs_sub (om4_s.toReal - (B_EVAL : ℝ) * omega4 ((t0Num : ℝ) / 65536))
                        (j0_s.toReal - (B_EVAL : ℝ) * besselJ 0 ((t0Num : ℝ) / 65536))]
    exact ⟨hj1, hj2, hom4.trans (by norm_num), hom6.trans (by norm_num),
           hom8.trans (by norm_num), hom10.trans (by norm_num), hom12.trans (by norm_num),
           hom14.trans (by norm_num), hom16.trans (by norm_num), hom18.trans (by norm_num),
           hom20.trans (by norm_num), hom22.trans (by norm_num)⟩

private theorem evalOm22Om24Nat_of_ge {rNum rDen rHi t0Num : Nat}
    (h40 : 40 * (T_GRID * rDen) ≤ rNum * t0Num) :
    evalOm22Om24Nat rNum rDen rHi t0Num =
      (let (ok, _, _, _, _, _, _, _, _, _, _, _, om22, om24) :=
         evalHankelLarge24D rHi t0Num (Nat.mul rNum t0Num) (Nat.mul T_GRID rDen)
       (ok, om22, om24)) :=
  ite_eq_right (by
    have hble : Nat.ble (Nat.mul 40 (Nat.mul T_GRID rDen)) (Nat.mul rNum t0Num) = true := by
      simp only [nat_mul_def]; exact Nat.ble_eq.mpr h40
    rw [hble]; decide)

private theorem evalOm22Om24Nat_of_lt {rNum rDen rHi t0Num : Nat}
    (hlt : rNum * t0Num < 40 * (T_GRID * rDen)) :
    evalOm22Om24Nat rNum rDen rHi t0Num =
      (let n := Nat.mul rNum t0Num
       let dy := Nat.mul T_GRID rDen
       let u := Nat.div (Nat.mul B_SER (Nat.mul n n)) (Nat.mul 4 (Nat.mul dy dy))
       let w := Nat.div (Nat.mul u u) B_SER
       let om22 := evalSeriesUW 11 om22EvenDens om22OddDens u w
       let om24 := evalSeriesUW 12 om24EvenDens om24OddDens u w
       (true, om22, om24)) :=
  ite_eq_left (by
    have hble : Nat.ble (Nat.mul 40 (Nat.mul T_GRID rDen)) (Nat.mul rNum t0Num) = false := by
      simp only [nat_mul_def]
      exact Bool.eq_false_iff.mpr fun h => Nat.not_le_of_gt hlt (Nat.ble_eq.mp h)
    rw [hble]; rfl)

private theorem rad_small_tuple_eq (rNum rDen t0Num : Nat) :
    (let n := Nat.mul rNum t0Num
     let dy := Nat.mul T_GRID rDen
     let u := Nat.div (Nat.mul B_SER (Nat.mul n n)) (Nat.mul 4 (Nat.mul dy dy))
     let w := Nat.div (Nat.mul u u) B_SER
     let om22 := evalSeriesUW 11 om22EvenDens om22OddDens u w
     let om24 := evalSeriesUW 12 om24EvenDens om24OddDens u w
     (true, om22, om24)) =
    (let n := rNum * t0Num
     let dy := T_GRID * rDen
     let u := (B_SER * (n * n)) / (4 * (dy * dy))
     let w := (u * u) / B_SER
     (true,
      evalSeriesUW 11 om22EvenDens om22OddDens u w,
      evalSeriesUW 12 om24EvenDens om24OddDens u w)) := by
  dsimp only
  simp only [nat_mul_def, nat_div_def]

theorem evalOm22Om24Nat_sound {rNum rDen rHi t0Num : Nat} {ok_o : Bool} {om22_o om24_o : SInt}
    (hrDen : 1 ≤ rDen)
    (hr_lo : (rHi : ℝ) ≤ (B_HI : ℝ) * ((rNum : ℝ) / (rDen : ℝ)))
    (hr_hi : (B_HI : ℝ) * ((rNum : ℝ) / (rDen : ℝ)) ≤ (rHi : ℝ) + 1)
    (ht0 : t0Num ≤ T_TAIL_MAX_NUM)
    (ho_ev : evalOm22Om24Nat rNum rDen rHi t0Num = (ok_o, om22_o, om24_o))
    (hok_o : ok_o = true) :
    let y : ℝ := ((rNum : ℝ) / (rDen : ℝ)) * ((t0Num : ℝ) / 65536)
    |om22_o.toReal - (B_EVAL : ℝ) * omega22 y| ≤ 8 ∧
    |om24_o.toReal - (B_EVAL : ℝ) * omega24 y| ≤ 8 := by
  dsimp only
  have hrDen_pos : (0 : ℝ) < (rDen : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hrDen)
  let n := rNum * t0Num
  let dy := T_GRID * rDen
  have hy_eq : (n : ℝ) / (dy : ℝ) = ((rNum : ℝ) / (rDen : ℝ)) * ((t0Num : ℝ) / 65536) := by
    dsimp only [n, dy]; rw [show T_GRID = 65536 from rfl]; push_cast; field_simp [hrDen_pos.ne']
  have hdy : 1 ≤ dy := by dsimp only [dy]; rw [show T_GRID = 65536 from rfl]; omega
  by_cases h40 : 40 * dy ≤ n
  · rw [evalOm22Om24Nat_of_ge h40] at ho_ev
    have hn_raw : Nat.mul rNum t0Num = n := by simp only [n, nat_mul_def]
    have hdy_raw : Nat.mul T_GRID rDen = dy := by simp only [dy, nat_mul_def]
    rw [hn_raw, hdy_raw] at ho_ev
    rcases hres : evalHankelLarge24D rHi t0Num n dy with
      ⟨ok, j1, j2, om4, om6, om8, om10, om12, om14, om16, om18, om20, om22, om24⟩
    rw [hres] at ho_ev
    dsimp only at ho_ev
    simp only [Prod.mk.injEq] at ho_ev
    rcases ho_ev with ⟨rfl, rfl, rfl⟩
    rcases evalHankelLarge24D_sound (rHi := rHi) (t0Num := t0Num) (n := n) (dy := dy)
      hdy h40 hr_lo hr_hi ht0 hy_eq hres hok_o with ⟨_, _, _, _, _, _, _, _, _, _, _, h12, h13⟩
    rw [hy_eq] at h12 h13
    exact ⟨h12, h13⟩
  · have hlt : n < 40 * dy := Nat.lt_of_not_le h40
    rw [evalOm22Om24Nat_of_lt hlt, rad_small_tuple_eq] at ho_ev
    dsimp only at ho_ev
    simp only [Prod.mk.injEq] at ho_ev
    rcases ho_ev with ⟨_, rfl, rfl⟩
    have hom22 := small_om22_sound (n := n) (dy := dy) hdy hlt
    have hom24 := small_om24_sound (n := n) (dy := dy) hdy hlt
    dsimp only [n, dy] at hom22 hom24
    generalize evalSeriesUW 11 om22EvenDens om22OddDens
      ((B_SER * ((rNum * t0Num) * (rNum * t0Num))) / (4 * ((T_GRID * rDen) * (T_GRID * rDen))))
      ((((B_SER * ((rNum * t0Num) * (rNum * t0Num))) / (4 * ((T_GRID * rDen) * (T_GRID * rDen)))) *
        ((B_SER * ((rNum * t0Num) * (rNum * t0Num))) / (4 * ((T_GRID * rDen) * (T_GRID * rDen))))) /
        B_SER) = om22_s at hom22 ⊢
    generalize evalSeriesUW 12 om24EvenDens om24OddDens
      ((B_SER * ((rNum * t0Num) * (rNum * t0Num))) / (4 * ((T_GRID * rDen) * (T_GRID * rDen))))
      ((((B_SER * ((rNum * t0Num) * (rNum * t0Num))) / (4 * ((T_GRID * rDen) * (T_GRID * rDen)))) *
        ((B_SER * ((rNum * t0Num) * (rNum * t0Num))) / (4 * ((T_GRID * rDen) * (T_GRID * rDen))))) /
        B_SER) = om24_s at hom24 ⊢
    rw [hy_eq] at hom22 hom24
    exact ⟨hom22.trans (by norm_num), hom24.trans (by norm_num)⟩

/-! ### Core `SphericalDualLP` Bridge for `RationalRadius` and `RawPlanarCut` -/

/-- Projects a 24D `RationalRadius` to `TruthMines.Core.SphericalBesselChecker.RationalRadius`. -/
abbrev RationalRadius.toCore (r : RationalRadius) :
    TruthMines.Core.SphericalBesselChecker.RationalRadius :=
  ⟨r.rNum, r.rDen, r.rHi, r.alpha⟩

/-- Projects a 24D `RawPlanarCut` to `TruthMines.Core.SphericalBesselChecker.RawPlanarCut`. -/
abbrev RawPlanarCut.toCore (c : RawPlanarCut) :
    TruthMines.Core.SphericalBesselChecker.RawPlanarCut :=
  ⟨c.arity, c.coordDen, c.pts, c.bs, c.weightNum, c.distIdxMat⟩

theorem checkRationalRadius_eq_core (r : RationalRadius) :
    checkRationalRadius r = TruthMines.Core.SphericalBesselChecker.checkRationalRadius r.toCore := rfl

theorem checkAllRadii_eq_core :
    ∀ rs : List RationalRadius,
      checkAllRadii rs =
        TruthMines.Core.SphericalBesselChecker.checkAllRadii (rs.map RationalRadius.toCore)
  | [] => rfl
  | r :: rs => by
    simp only [checkAllRadii, List.map_cons,
      TruthMines.Core.SphericalBesselChecker.checkAllRadii, checkRationalRadius_eq_core,
      checkAllRadii_eq_core rs]

theorem countUnitRadii_eq_core :
    ∀ rs : List RationalRadius,
      countUnitRadii rs =
        TruthMines.Core.SphericalBesselChecker.countUnitRadii (rs.map RationalRadius.toCore)
  | [] => rfl
  | r :: rs => by
    simp only [countUnitRadii, List.map_cons,
      TruthMines.Core.SphericalBesselChecker.countUnitRadii, countUnitRadii_eq_core rs]

private theorem listNthNat_map_toCore (rs : List RationalRadius) (idx : Nat) :
    listNthNat (rs.map RationalRadius.toCore) 0 idx =
      (listNthNat rs 0 idx).map RationalRadius.toCore := by
  simp only [TruthMines.Core.BesselIntervalSoundness.listNthNat_zero, List.getElem?_map]

theorem checkCutPairDist_eq_core (coordDen : Nat) (pi pj : SInt × SInt) (rIdx : Nat)
    (rads : List RationalRadius) :
    checkCutPairDist coordDen pi pj rIdx rads =
      TruthMines.Core.SphericalBesselChecker.checkCutPairDist coordDen pi pj rIdx
        (rads.map RationalRadius.toCore) := by
  unfold checkCutPairDist TruthMines.Core.SphericalBesselChecker.checkCutPairDist
  by_cases h0 : rIdx = 0
  · simp [h0]
  · simp only [listNthNat_map_toCore]
    split_ifs
    · rfl
    · cases listNthNat rads 0 (rIdx.sub 1) with
      | none => rfl
      | some _ => rfl

theorem checkCutRowGeom_eq_core (coordDen : Nat) (pi : SInt × SInt) (rads : List RationalRadius) :
    ∀ (pts : List (SInt × SInt)) (idxs : List Nat),
      checkCutRowGeom coordDen pi rads pts idxs =
        TruthMines.Core.SphericalBesselChecker.checkCutRowGeom coordDen pi
          (rads.map RationalRadius.toCore) pts idxs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | pj :: pRest, rIdx :: idxRest => by
    simp only [checkCutRowGeom, TruthMines.Core.SphericalBesselChecker.checkCutRowGeom,
      checkCutPairDist_eq_core, checkCutRowGeom_eq_core coordDen pi rads pRest idxRest]

theorem checkCutMatGeom_eq_core (coordDen : Nat) (allPts : List (SInt × SInt))
    (rads : List RationalRadius) :
    ∀ (pts : List (SInt × SInt)) (mat : List (List Nat)),
      checkCutMatGeom coordDen allPts rads pts mat =
        TruthMines.Core.SphericalBesselChecker.checkCutMatGeom coordDen allPts
          (rads.map RationalRadius.toCore) pts mat
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | pi :: pRest, row :: mRest => by
    simp only [checkCutMatGeom, TruthMines.Core.SphericalBesselChecker.checkCutMatGeom,
      checkCutRowGeom_eq_core, checkCutMatGeom_eq_core coordDen allPts rads pRest mRest]

theorem checkSinglePlanarCut_eq_core (rads : List RationalRadius) (c : RawPlanarCut) :
    checkSinglePlanarCut rads c =
      TruthMines.Core.SphericalBesselChecker.checkSinglePlanarCut
        (rads.map RationalRadius.toCore) c.toCore := by
  unfold checkSinglePlanarCut TruthMines.Core.SphericalBesselChecker.checkSinglePlanarCut
  rw [← checkCutMatGeom_eq_core]

theorem checkAllPlanarCuts_eq_core (rads : List RationalRadius) :
    ∀ cuts : List RawPlanarCut,
      checkAllPlanarCuts rads cuts =
        TruthMines.Core.SphericalBesselChecker.checkAllPlanarCuts
          (rads.map RationalRadius.toCore) (cuts.map RawPlanarCut.toCore)
  | [] => rfl
  | c :: cs => by
    simp only [checkAllPlanarCuts, List.map_cons,
      TruthMines.Core.SphericalBesselChecker.checkAllPlanarCuts, checkSinglePlanarCut_eq_core,
      checkAllPlanarCuts_eq_core rads cs]

private theorem cutRowSum_eq_core (weightNum i : Nat) (bi : SInt) (targetIdx : Nat) :
    ∀ (j : Nat) (bs : List SInt) (idxs : List Nat),
      cutRowSum weightNum i bi targetIdx j bs idxs =
        TruthMines.Core.SphericalBesselChecker.cutRowSum weightNum i bi targetIdx j bs idxs
  | _, [], _ => rfl
  | _, _ :: _, [] => rfl
  | j, bj :: bRest, rIdx :: rRest => by
    simp only [cutRowSum, TruthMines.Core.SphericalBesselChecker.cutRowSum,
      twoCoeffSInt, TruthMines.Core.SphericalBesselChecker.twoCoeffSInt,
      cutRowSum_eq_core weightNum i bi targetIdx (Nat.add j 1) bRest rRest]

private theorem cutMatSum_eq_core (weightNum : Nat) (allBs : List SInt) (targetIdx : Nat) :
    ∀ (i : Nat) (bs : List SInt) (mat : List (List Nat)),
      cutMatSum weightNum allBs targetIdx i bs mat =
        TruthMines.Core.SphericalBesselChecker.cutMatSum weightNum allBs targetIdx i bs mat
  | _, [], _ => rfl
  | _, _ :: _, [] => rfl
  | i, bi :: bRest, row :: mRest => by
    simp only [cutMatSum, TruthMines.Core.SphericalBesselChecker.cutMatSum,
      cutRowSum_eq_core, cutMatSum_eq_core weightNum allBs targetIdx (Nat.add i 1) bRest mRest]

theorem allCutsSumAt_eq_core (targetIdx : Nat) :
    ∀ cuts : List RawPlanarCut,
      allCutsSumAt targetIdx cuts =
        TruthMines.Core.SphericalBesselChecker.allCutsSumAt targetIdx (cuts.map RawPlanarCut.toCore)
  | [] => rfl
  | c :: cs => by
    simp only [allCutsSumAt, List.map_cons,
      TruthMines.Core.SphericalBesselChecker.allCutsSumAt, cutMatSum_eq_core,
      allCutsSumAt_eq_core targetIdx cs]

theorem checkRadiiAggregation_eq_core (cdScaled : SInt) (cuts : List RawPlanarCut) :
    ∀ (idx : Nat) (rs : List RationalRadius),
      checkRadiiAggregation cdScaled cuts idx rs =
        TruthMines.Core.SphericalBesselChecker.checkRadiiAggregation cdScaled
          (cuts.map RawPlanarCut.toCore) idx (rs.map RationalRadius.toCore)
  | _, [] => rfl
  | idx, r :: rs => by
    simp only [checkRadiiAggregation, List.map_cons,
      TruthMines.Core.SphericalBesselChecker.checkRadiiAggregation, allCutsSumAt_eq_core,
      checkRadiiAggregation_eq_core cdScaled cuts (Nat.add idx 1) rs]

theorem sumAlpha_eq_core :
    ∀ rs : List RationalRadius,
      sumAlpha rs =
        TruthMines.Core.SphericalBesselChecker.sumAlpha (rs.map RationalRadius.toCore)
  | [] => rfl
  | r :: rs => by
    simp only [sumAlpha, List.map_cons,
      TruthMines.Core.SphericalBesselChecker.sumAlpha, sumAlpha_eq_core rs]

end

end TruthMines.UnitDistanceDensity24D
