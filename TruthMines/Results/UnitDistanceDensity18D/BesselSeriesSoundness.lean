module

public import TruthMines.Results.UnitDistanceDensity18D.Spherical18DProfile
public import TruthMines.Results.UnitDistanceDensity18D.IntervalChecker
public import TruthMines.Core.Verification.BesselIntervalSoundness

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity18D

open TruthMines.UnitDistanceDensity10D
  (omega6 omega8 abs_omega6_sub_series_le abs_omega8_sub_series_le omega10
   abs_omega10_sub_series_le)
open TruthMines.UnitDistanceDensity12D (omega12 abs_omega12_sub_series_le)
open TruthMines.UnitDistanceDensity14D (omega14 abs_omega14_sub_series_le)
open TruthMines.UnitDistanceDensity16D (omega16 abs_omega16_sub_series_le)
open TruthMines.Core.Verification.BesselIntervalSoundness
  (realPosHorner errPosHorner rphUbNat errUbNat allGeOne allGeOne_sound realPosHorner_nonneg
   errPosHorner_nonneg realPosHorner_le_rphUbNat errPosHorner_le_errUbNat realPosHorner_mono
   evalPosHorner_sound evenDenList oddDenList besselTerm posHorner_pair_eq_series
   uw_small_bounds factNat factNat_eq)

open TruthMines.UnitDistanceDensity4D
open TruthMines.Core.Verification.KernelFixedPoint

noncomputable section

theorem evalSeriesUW_sound {nuPlus1 u w : Nat} (hnu : 1 ≤ nuPlus1)
    {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 64)
    (hu_hi : (u : ℝ) ≤ (B_SER : ℝ) * z) (hu_lo : (B_SER : ℝ) * z - (u : ℝ) ≤ 1)
    (hw_hi : (w : ℝ) ≤ (B_SER : ℝ) * z ^ 2) (hw_lo : (B_SER : ℝ) * z ^ 2 - (w : ℝ) ≤ 130)
    (evenDens oddDens : List Nat)
    (heven : ∀ d ∈ evenDens, 1 ≤ d) (hodd : ∀ d ∈ oddDens, 1 ≤ d) :
    |(evalSeriesUW nuPlus1 evenDens oddDens u w).toReal -
      (B_EVAL : ℝ) * (realPosHorner (z ^ 2) evenDens -
        (z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens)| ≤
      1 + (errPosHorner evenDens + 1 +
            (realPosHorner 4096 oddDens + 64 * errPosHorner oddDens) / (nuPlus1 : ℝ)) /
          (SER_TO_EVAL : ℝ) := by
  have hz2_0 : 0 ≤ z ^ 2 := sq_nonneg z
  have hz2_le : z ^ 2 ≤ 4096 := by nlinarith
  rcases evalPosHorner_sound hz2_0 hz2_le hw_hi hw_lo evenDens heven with ⟨hev_hi, hev_lo⟩
  rcases evalPosHorner_sound hz2_0 hz2_le hw_hi hw_lo oddDens hodd with ⟨hod0_hi, hod0_lo⟩
  unfold evalSeriesUW
  dsimp only
  generalize hev_eq : evalPosHorner w evenDens = ev at hev_hi hev_lo ⊢
  generalize hod0_eq : evalPosHorner w oddDens = od0 at hod0_hi hod0_lo ⊢
  simp only [nat_mul_def, nat_div_def, nat_sub_def]
  generalize hod_eq : (u * od0) / (nuPlus1 * B_SER) = od
  have hBS_pos : (0 : ℝ) < (B_SER : ℝ) := by unfold B_SER; positivity
  have hnu_pos : (0 : ℝ) < (nuPlus1 : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hnu)
  have hnuBS_pos : (0 : ℝ) < (nuPlus1 : ℝ) * (B_SER : ℝ) := mul_pos hnu_pos hBS_pos
  have hnuBS_nat : 1 ≤ nuPlus1 * B_SER := by unfold B_SER; omega
  have hdiv_od := nat_div_sub_le_one (u * od0) (nuPlus1 * B_SER) hnuBS_nat
  rw [hod_eq] at hdiv_od
  simp only [Nat.cast_mul] at hdiv_od
  have hRodd_nn : 0 ≤ realPosHorner (z ^ 2) oddDens := realPosHorner_nonneg hz2_0 oddDens
  have hRodd_le : realPosHorner (z ^ 2) oddDens ≤ realPosHorner 4096 oddDens :=
    realPosHorner_mono hz2_0 hz2_le oddDens
  have hod_hi : (od : ℝ) ≤ (B_SER : ℝ) * ((z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens) := by
    have hprod : (u : ℝ) * (od0 : ℝ) ≤
        ((B_SER : ℝ) * z) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens) :=
      mul_le_mul hu_hi hod0_hi (Nat.cast_nonneg _) (mul_nonneg hBS_pos.le hz0)
    have hq : ((u : ℝ) * (od0 : ℝ)) / ((nuPlus1 : ℝ) * (B_SER : ℝ)) ≤
        (B_SER : ℝ) * ((z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens) := by
      calc ((u : ℝ) * (od0 : ℝ)) / ((nuPlus1 : ℝ) * (B_SER : ℝ))
        _ ≤ (((B_SER : ℝ) * z) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens)) /
              ((nuPlus1 : ℝ) * (B_SER : ℝ)) :=
            div_le_div_of_nonneg_right hprod hnuBS_pos.le
        _ = (B_SER : ℝ) * ((z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens) := by
            field_simp [hBS_pos.ne', hnu_pos.ne']
    linarith [hdiv_od.1, hq]
  have hod_lo :
      (B_SER : ℝ) * ((z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens) - (od : ℝ) ≤
        1 + (realPosHorner 4096 oddDens + 64 * errPosHorner oddDens) / (nuPlus1 : ℝ) := by
    have hprod_lo :
        ((B_SER : ℝ) * z) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens) - (u : ℝ) * (od0 : ℝ) ≤
          1 * ((B_SER : ℝ) * realPosHorner 4096 oddDens) +
            ((B_SER : ℝ) * 64) * errPosHorner oddDens := by
      have hid :
          ((B_SER : ℝ) * z) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens) - (u : ℝ) * (od0 : ℝ) =
          ((B_SER : ℝ) * z - (u : ℝ)) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens) +
            (u : ℝ) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens - (od0 : ℝ)) := by ring
      rw [hid]
      have ht1 : ((B_SER : ℝ) * z - (u : ℝ)) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens) ≤
          1 * ((B_SER : ℝ) * realPosHorner 4096 oddDens) :=
        mul_le_mul hu_lo (mul_le_mul_of_nonneg_left hRodd_le hBS_pos.le)
          (mul_nonneg hBS_pos.le hRodd_nn) zero_le_one
      have hu_64 : (u : ℝ) ≤ (B_SER : ℝ) * 64 :=
        hu_hi.trans (mul_le_mul_of_nonneg_left hz hBS_pos.le)
      have ht2 : (u : ℝ) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens - (od0 : ℝ)) ≤
          ((B_SER : ℝ) * 64) * errPosHorner oddDens :=
        mul_le_mul hu_64 hod0_lo (by linarith) (by positivity)
      linarith
    have hq_lo :
        (B_SER : ℝ) * ((z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens) -
          ((u : ℝ) * (od0 : ℝ)) / ((nuPlus1 : ℝ) * (B_SER : ℝ)) ≤
        (realPosHorner 4096 oddDens + 64 * errPosHorner oddDens) / (nuPlus1 : ℝ) := by
      have hrew :
          (B_SER : ℝ) * ((z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens) -
            ((u : ℝ) * (od0 : ℝ)) / ((nuPlus1 : ℝ) * (B_SER : ℝ)) =
          (((B_SER : ℝ) * z) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens) - (u : ℝ) * (od0 : ℝ)) /
            ((nuPlus1 : ℝ) * (B_SER : ℝ)) := by
        field_simp [hBS_pos.ne', hnu_pos.ne']
      rw [hrew]
      calc (((B_SER : ℝ) * z) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens) - (u : ℝ) * (od0 : ℝ)) /
              ((nuPlus1 : ℝ) * (B_SER : ℝ))
        _ ≤ (1 * ((B_SER : ℝ) * realPosHorner 4096 oddDens) +
              ((B_SER : ℝ) * 64) * errPosHorner oddDens) / ((nuPlus1 : ℝ) * (B_SER : ℝ)) :=
            div_le_div_of_nonneg_right hprod_lo hnuBS_pos.le
        _ = (realPosHorner 4096 oddDens + 64 * errPosHorner oddDens) / (nuPlus1 : ℝ) := by
            field_simp [hBS_pos.ne', hnu_pos.ne']
    linarith [hdiv_od.2, hq_lo]
  have hres_div :
      |(if Nat.ble od ev then sOfNat ((ev - od) / SER_TO_EVAL)
        else (⟨true, (od - ev) / SER_TO_EVAL⟩ : SInt)).toReal -
        ((ev : ℝ) - (od : ℝ)) / (SER_TO_EVAL : ℝ)| ≤ 1 := by
    have hSTL : 1 ≤ SER_TO_EVAL := by unfold SER_TO_EVAL; omega
    by_cases hle : od ≤ ev
    · have hble : Nat.ble od ev = true := Nat.ble_eq.mpr hle
      simp only [hble, ↓reduceIte, sOfNat_toReal]
      have hdiv := nat_div_sub_le_one (ev - od) SER_TO_EVAL hSTL
      rw [Nat.cast_sub hle] at hdiv
      rw [abs_le]
      exact ⟨by linarith [hdiv.2], by linarith [hdiv.1]⟩
    · have hble : Nat.ble od ev = false := Bool.eq_false_iff.mpr fun h => hle (Nat.ble_eq.mp h)
      simp only [hble, Bool.false_eq_true, ↓reduceIte, SInt.toReal]
      have hle' : ev ≤ od := Nat.le_of_lt (Nat.lt_of_not_le hle)
      have hdiv := nat_div_sub_le_one (od - ev) SER_TO_EVAL hSTL
      rw [Nat.cast_sub hle'] at hdiv
      have hneg : ((ev : ℝ) - (od : ℝ)) / (SER_TO_EVAL : ℝ) =
          -(((od : ℝ) - (ev : ℝ)) / (SER_TO_EVAL : ℝ)) := by ring
      rw [hneg, abs_le]
      exact ⟨by linarith [hdiv.1], by linarith [hdiv.2]⟩
  have hscale : (B_SER : ℝ) / (SER_TO_EVAL : ℝ) = (B_EVAL : ℝ) := by
    unfold B_SER SER_TO_EVAL B_EVAL; norm_num
  have hSTL_pos : (0 : ℝ) < (SER_TO_EVAL : ℝ) := by unfold SER_TO_EVAL; positivity
  have hdiff_err :
      |((ev : ℝ) - (od : ℝ)) / (SER_TO_EVAL : ℝ) -
        (B_EVAL : ℝ) * (realPosHorner (z ^ 2) evenDens -
          (z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens)| ≤
      (errPosHorner evenDens + 1 +
        (realPosHorner 4096 oddDens + 64 * errPosHorner oddDens) / (nuPlus1 : ℝ)) /
        (SER_TO_EVAL : ℝ) := by
    have hrew :
        ((ev : ℝ) - (od : ℝ)) / (SER_TO_EVAL : ℝ) -
          (B_EVAL : ℝ) * (realPosHorner (z ^ 2) evenDens -
            (z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens) =
        (((ev : ℝ) - (B_SER : ℝ) * realPosHorner (z ^ 2) evenDens) -
          ((od : ℝ) - (B_SER : ℝ) * ((z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens))) /
          (SER_TO_EVAL : ℝ) := by
      rw [← hscale]; field_simp [hSTL_pos.ne', hnu_pos.ne']; ring
    rw [hrew, abs_div, abs_of_pos hSTL_pos]
    refine div_le_div_of_nonneg_right ?_ hSTL_pos.le
    have hE1 : 0 ≤ errPosHorner evenDens := errPosHorner_nonneg evenDens
    have hE2 : 0 ≤ (realPosHorner 4096 oddDens + 64 * errPosHorner oddDens) / (nuPlus1 : ℝ) := by
      have h1 := realPosHorner_nonneg (by norm_num : (0 : ℝ) ≤ 4096) oddDens
      have h2 := errPosHorner_nonneg oddDens
      positivity
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  exact (abs_sub_le _ _ _).trans (add_le_add hres_div hdiff_err)

def checkSeriesErrUb (nuPlus1 : Nat) (evenDens oddDens : List Nat) : Bool :=
  Nat.ble
    (Nat.mul 10
      (Nat.add (Nat.add (errUbNat evenDens) 1)
        (cdivNat (Nat.add (rphUbNat oddDens) (Nat.mul 64 (errUbNat oddDens))) nuPlus1)))
    (Nat.mul 9 SER_TO_EVAL)

private theorem seriesUW_err_le_19_div_10 {nuPlus1 : Nat} (hnu : 1 ≤ nuPlus1)
    (evenDens oddDens : List Nat)
    (heven : allGeOne evenDens = true) (hodd : allGeOne oddDens = true)
    (hcheck : checkSeriesErrUb nuPlus1 evenDens oddDens = true) :
    1 + (errPosHorner evenDens + 1 +
          (realPosHorner 4096 oddDens + 64 * errPosHorner oddDens) / (nuPlus1 : ℝ)) /
        (SER_TO_EVAL : ℝ) ≤ 19 / 10 := by
  have he1 := errPosHorner_le_errUbNat evenDens (allGeOne_sound heven)
  have hr2 := realPosHorner_le_rphUbNat oddDens (allGeOne_sound hodd)
  have he2 := errPosHorner_le_errUbNat oddDens (allGeOne_sound hodd)
  have hnu_pos : (0 : ℝ) < (nuPlus1 : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hnu)
  have hSTL_pos : (0 : ℝ) < (SER_TO_EVAL : ℝ) := by unfold SER_TO_EVAL; positivity
  have hdiv : (realPosHorner 4096 oddDens + 64 * errPosHorner oddDens) / (nuPlus1 : ℝ) ≤
      (cdivNat (rphUbNat oddDens + 64 * errUbNat oddDens) nuPlus1 : ℝ) := by
    calc (realPosHorner 4096 oddDens + 64 * errPosHorner oddDens) / (nuPlus1 : ℝ)
      _ ≤ ((rphUbNat oddDens + 64 * errUbNat oddDens : Nat) : ℝ) / (nuPlus1 : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hnu_pos.le
          push_cast; linarith
      _ ≤ _ := div_le_cdivNat _ _ hnu
  unfold checkSeriesErrUb at hcheck
  simp only [Nat.ble_eq, nat_mul_def, nat_add_def] at hcheck
  have hcheckR : (10 : ℝ) * ((errUbNat evenDens : ℝ) + 1 +
      (cdivNat (rphUbNat oddDens + 64 * errUbNat oddDens) nuPlus1 : ℝ)) ≤
      9 * (SER_TO_EVAL : ℝ) := by exact_mod_cast hcheck
  have hnum : (errPosHorner evenDens + 1 +
      (realPosHorner 4096 oddDens + 64 * errPosHorner oddDens) / (nuPlus1 : ℝ)) /
      (SER_TO_EVAL : ℝ) ≤ 9 / 10 := by
    rw [div_le_iff₀ hSTL_pos]
    linarith
  linarith

private theorem fact30_trunc_ble :
    Nat.ble (Nat.mul B_EVAL (Nat.pow 64 30))
            (Nat.mul 3 (Nat.mul (factNat 30) (factNat 30))) = true := by
  decide +kernel

private theorem fact30_trunc_nat :
    B_EVAL * 64 ^ 30 ≤ 3 * (Nat.factorial 30 * Nat.factorial 30) := by
  have h := Nat.ble_eq.mp fact30_trunc_ble
  simp only [nat_mul_def, factNat_eq] at h
  exact h

private theorem trunc30_bound {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 64) :
    (B_EVAL : ℝ) * (z ^ 30 / ((Nat.factorial 30 : ℝ) * (Nat.factorial 30 : ℝ))) ≤ 3 := by
  have hz30 : z ^ 30 ≤ (64 : ℝ) ^ 30 := pow_le_pow_left₀ hz0 hz 30
  have hnat : (B_EVAL : ℝ) * (64 : ℝ) ^ 30 ≤
      3 * ((Nat.factorial 30 : ℝ) * (Nat.factorial 30 : ℝ)) := by
    exact_mod_cast fact30_trunc_nat
  have hf_pos : (0 : ℝ) < (Nat.factorial 30 : ℝ) * (Nat.factorial 30 : ℝ) := by
    have h30 : (0 : ℝ) < (Nat.factorial 30 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 30)
    exact mul_pos h30 h30
  have hBLO_nn : (0 : ℝ) ≤ (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  rw [mul_div_assoc', div_le_iff₀ hf_pos]
  calc (B_EVAL : ℝ) * z ^ 30
    _ ≤ (B_EVAL : ℝ) * (64 : ℝ) ^ 30 := mul_le_mul_of_nonneg_left hz30 hBLO_nn
    _ ≤ 3 * ((Nat.factorial 30 : ℝ) * (Nat.factorial 30 : ℝ)) := hnat

theorem small_series_sound (ν : Nat) (f : ℝ → ℝ) (c : ℝ)
    (hc : (ν.factorial : ℝ) = c)
    (hden : ν.factorial * Nat.factorial 30 ≤ Nat.factorial (30 + ν))
    (hseries : ∀ x : ℝ,
      |f x - ∑ m ∈ Finset.range 30, (-1 : ℝ) ^ m * c * (x ^ 2 / 4) ^ m /
        ((m.factorial : ℝ) * ((m + ν).factorial : ℝ))| ≤
        c * (x ^ 2 / 4) ^ 30 / ((Nat.factorial 30 : ℝ) * ((30 + ν).factorial : ℝ)))
    (he : allGeOne (evenDenList ν 0 14) = true)
    (ho : allGeOne (oddDenList ν 0 14) = true)
    (hcheck : checkSeriesErrUb (ν + 1) (evenDenList ν 0 14) (oddDenList ν 0 14) = true)
    {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 16 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW (ν + 1) (evenDenList ν 0 14) (oddDenList ν 0 14) u w).toReal -
      (B_EVAL : ℝ) * f y| ≤ 6 := by
  have hbounds := uw_small_bounds hdy hlt
  dsimp only at hbounds ⊢
  generalize hy_eq : (n : ℝ) / (dy : ℝ) = y at hbounds ⊢
  generalize hu_eq : (B_SER * (n * n)) / (4 * (dy * dy)) = u at hbounds ⊢
  generalize hw_eq : (u * u) / B_SER = w at hbounds ⊢
  rcases hbounds with ⟨_, _, hz0, hz64, hu_hi, hu_lo, hw_hi, hw_lo⟩
  have hν : 1 ≤ ν + 1 := by omega
  have heval := (evalSeriesUW_sound hν hz0 hz64 hu_hi hu_lo hw_hi hw_lo
    _ _ (allGeOne_sound he) (allGeOne_sound ho)).trans
      (seriesUW_err_le_19_div_10 hν _ _ he ho hcheck)
  rw [posHorner_pair_eq_series, show 2 * (14 + 1) = 30 by rfl] at heval
  have hp : ∑ m ∈ Finset.range 30, (-1 : ℝ) ^ m * besselTerm ν m (y ^ 2 / 4) =
      ∑ m ∈ Finset.range 30, (-1 : ℝ) ^ m * c * (y ^ 2 / 4) ^ m /
        ((m.factorial : ℝ) * ((m + ν).factorial : ℝ)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold besselTerm
    rw [hc]
    ring
  rw [hp] at heval
  have hd : c * (Nat.factorial 30 : ℝ) ≤ ((30 + ν).factorial : ℝ) := by
    rw [← hc]
    exact_mod_cast hden
  have h30 : (0 : ℝ) < (Nat.factorial 30 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hν30 : (0 : ℝ) < ((30 + ν).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hb := (hseries y).trans (show c * (y ^ 2 / 4) ^ 30 /
      ((Nat.factorial 30 : ℝ) * ((30 + ν).factorial : ℝ)) ≤
      (y ^ 2 / 4) ^ 30 / ((Nat.factorial 30 : ℝ) * (Nat.factorial 30 : ℝ)) from by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    convert mul_le_mul_of_nonneg_left hd
      (show 0 ≤ (y ^ 2 / 4) ^ 30 * (Nat.factorial 30 : ℝ) by positivity) using 1 <;> ring)
  have ht := (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) B_EVAL)).trans
    (trunc30_bound hz0 hz64)
  refine (abs_sub_le _ _ _).trans ((add_le_add heval ?_).trans
    (show (19 : ℝ) / 10 + 3 ≤ 6 by norm_num))
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_sub_comm]
  exact ht

theorem small_j0_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 16 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 1 j0EvenDens j0OddDens u w).toReal - (B_EVAL : ℝ) * besselJ 0 y| ≤ 6 := by
  refine small_series_sound 0 (besselJ 0) 1 (by norm_num) (by decide +kernel)
    ?_ rfl rfl (by decide +kernel) hdy hlt
  intro x
  simpa only [besselJ0Series, Nat.add_zero, mul_one, one_mul, pow_two] using
    abs_besselJ_zero_sub_series_le 30 x

theorem small_om4_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 16 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 2 om4EvenDens om4OddDens u w).toReal - (B_EVAL : ℝ) * omega4 y| ≤ 6 := by
  refine small_series_sound 1 omega4 1 (by norm_num) (by decide +kernel)
    ?_ rfl rfl (by decide +kernel) hdy hlt
  intro x
  simpa only [omega4Series, mul_one, one_mul] using abs_omega4_sub_series_le 30 x

theorem small_om6_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 16 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 3 om6EvenDens om6OddDens u w).toReal - (B_EVAL : ℝ) * omega6 y| ≤ 6 := by
  exact small_series_sound 2 omega6 2
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega6_sub_series_le 30) rfl rfl (by decide +kernel) hdy hlt

theorem small_om8_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 16 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 4 om8EvenDens om8OddDens u w).toReal - (B_EVAL : ℝ) * omega8 y| ≤ 6 := by
  exact small_series_sound 3 omega8 6
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega8_sub_series_le 30) rfl rfl (by decide +kernel) hdy hlt

theorem small_om10_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 16 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 5 om10EvenDens om10OddDens u w).toReal - (B_EVAL : ℝ) * omega10 y| ≤ 6 := by
  exact small_series_sound 4 omega10 24
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega10_sub_series_le 30) rfl rfl (by decide +kernel) hdy hlt

theorem small_om12_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 16 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u := (B_SER * (n * n)) / (4 * (dy * dy))
    let w := (u * u) / B_SER
    |(evalSeriesUW 6 om12EvenDens om12OddDens u w).toReal - (B_EVAL : ℝ) * omega12 y| ≤ 6 := by
  exact small_series_sound 5 omega12 120
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega12_sub_series_le 30) rfl rfl (by decide +kernel) hdy hlt

theorem small_om14_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 16 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u := (B_SER * (n * n)) / (4 * (dy * dy))
    let w := (u * u) / B_SER
    |(evalSeriesUW 7 om14EvenDens om14OddDens u w).toReal - (B_EVAL : ℝ) * omega14 y| ≤ 6 := by
  exact small_series_sound 6 omega14 720
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega14_sub_series_le 30) rfl rfl (by decide +kernel) hdy hlt

theorem small_om16_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 16 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u := (B_SER * (n * n)) / (4 * (dy * dy))
    let w := (u * u) / B_SER
    |(evalSeriesUW 8 om16EvenDens om16OddDens u w).toReal - (B_EVAL : ℝ) * omega16 y| ≤ 6 := by
  exact small_series_sound 7 omega16 5040
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega16_sub_series_le 30) rfl rfl (by decide +kernel) hdy hlt

theorem small_om18_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 16 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u := (B_SER * (n * n)) / (4 * (dy * dy))
    let w := (u * u) / B_SER
    |(evalSeriesUW 9 om18EvenDens om18OddDens u w).toReal - (B_EVAL : ℝ) * omega18 y| ≤ 6 := by
  exact small_series_sound 8 omega18 40320
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega18_sub_series_le 30) rfl rfl (by decide +kernel) hdy hlt

end

end TruthMines.UnitDistanceDensity18D
