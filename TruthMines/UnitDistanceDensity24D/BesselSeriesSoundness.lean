import TruthMines.UnitDistanceDensity24D.Spherical24DProfile
import TruthMines.UnitDistanceDensity24D.IntervalChecker
import TruthMines.Core.Verification.SphericalBesselHorner
import TruthMines.Core.Verification.BesselIntervalSoundness

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity24D

open TruthMines.UnitDistanceDensity10D
  (omega6 omega8 abs_omega6_sub_series_le abs_omega8_sub_series_le omega10
   abs_omega10_sub_series_le)
open TruthMines.UnitDistanceDensity12D (omega12 abs_omega12_sub_series_le)
open TruthMines.UnitDistanceDensity14D (omega14 abs_omega14_sub_series_le)
open TruthMines.UnitDistanceDensity16D (omega16 abs_omega16_sub_series_le)
open TruthMines.UnitDistanceDensity18D (omega18 abs_omega18_sub_series_le)
open TruthMines.UnitDistanceDensity20D (omega20 abs_omega20_sub_series_le)
open TruthMines.Core.BesselIntervalSoundness
  (realPosHorner allGeOne allGeOne_sound realPosHorner_nonneg realPosHorner_mono evenDenList
   oddDenList besselTerm posHorner_pair_eq_series factNat factNat_eq)

open TruthMines.UnitDistanceDensity4D
open TruthMines.KernelFixedPoint

noncomputable section

/-- Upper bound on `B_SER * realPosHorner ζ ds - evalPosHorner w ds` for `0 ≤ ζ ≤ 160000`
and `0 ≤ B_SER * ζ - w ≤ 810`, specialized from `TruthMines.Core.SphericalBesselHorner.errPosHorner`. -/
abbrev errPosHorner : List Nat → ℝ :=
  TruthMines.Core.SphericalBesselHorner.errPosHorner 160000 810

/-- Fast pure-`Nat` ceiling envelope on `realPosHorner 160000 ds`, specialized from `Core`. -/
abbrev rphUbNat : List Nat → Nat :=
  TruthMines.Core.SphericalBesselChecker.rphUbNat 160000

/-- Fast pure-`Nat` ceiling envelope on `errPosHorner ds`, specialized from `Core`. -/
abbrev errUbNat : List Nat → Nat :=
  TruthMines.Core.SphericalBesselChecker.errUbNat 160000 810

theorem errPosHorner_nonneg (ds : List Nat) : 0 ≤ errPosHorner ds :=
  TruthMines.Core.SphericalBesselHorner.errPosHorner_nonneg (by norm_num) (by norm_num) ds

private theorem realPosHorner_le_rphUbNat (ds : List Nat) (hds : ∀ d ∈ ds, 1 ≤ d) :
    realPosHorner 160000 ds ≤ (rphUbNat ds : ℝ) := by
  simpa using TruthMines.Core.SphericalBesselHorner.realPosHorner_le_rphUbNat 160000 ds hds

private theorem errPosHorner_le_errUbNat (ds : List Nat) (hds : ∀ d ∈ ds, 1 ≤ d) :
    errPosHorner ds ≤ (errUbNat ds : ℝ) := by
  simpa [errPosHorner] using
    TruthMines.Core.SphericalBesselHorner.errPosHorner_le_errUbNat 160000 810 ds hds

private theorem evalPosHorner_eq_core (w : Nat) :
    ∀ ds : List Nat, evalPosHorner w ds = TruthMines.Core.SphericalBesselChecker.evalPosHorner w ds
  | [] => rfl
  | d :: ds => by
    simp only [evalPosHorner, TruthMines.Core.SphericalBesselChecker.evalPosHorner,
      evalPosHorner_eq_core w ds]
    rfl

private theorem evalSeriesUW_eq_core (nuPlus1 : Nat) (evenDens oddDens : List Nat) (u w : Nat) :
    evalSeriesUW nuPlus1 evenDens oddDens u w =
      TruthMines.Core.SphericalBesselChecker.evalSeriesUW nuPlus1 evenDens oddDens u w := by
  simp only [evalSeriesUW, TruthMines.Core.SphericalBesselChecker.evalSeriesUW,
    evalPosHorner_eq_core]
  rfl

theorem evalPosHorner_sound {w : Nat} {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ 160000)
    (hw_hi : (w : ℝ) ≤ (B_SER : ℝ) * ζ) (hw_lo : (B_SER : ℝ) * ζ - (w : ℝ) ≤ 810)
    (ds : List Nat) (hds : ∀ d ∈ ds, 1 ≤ d) :
    (evalPosHorner w ds : ℝ) ≤ (B_SER : ℝ) * realPosHorner ζ ds ∧
    (B_SER : ℝ) * realPosHorner ζ ds - (evalPosHorner w ds : ℝ) ≤ errPosHorner ds := by
  rw [evalPosHorner_eq_core]
  exact TruthMines.Core.SphericalBesselHorner.evalPosHorner_sound
    hζ0 hζ (by norm_num : (0 : ℝ) ≤ 810) hw_hi hw_lo ds hds

theorem evalSeriesUW_sound {nuPlus1 u w : Nat} (hnu : 1 ≤ nuPlus1)
    {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 400)
    (hu_hi : (u : ℝ) ≤ (B_SER : ℝ) * z) (hu_lo : (B_SER : ℝ) * z - (u : ℝ) ≤ 1)
    (hw_hi : (w : ℝ) ≤ (B_SER : ℝ) * z ^ 2) (hw_lo : (B_SER : ℝ) * z ^ 2 - (w : ℝ) ≤ 810)
    (evenDens oddDens : List Nat)
    (heven : ∀ d ∈ evenDens, 1 ≤ d) (hodd : ∀ d ∈ oddDens, 1 ≤ d) :
    |(evalSeriesUW nuPlus1 evenDens oddDens u w).toReal -
      (B_EVAL : ℝ) * (realPosHorner (z ^ 2) evenDens -
        (z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens)| ≤
      1 + (errPosHorner evenDens + 1 +
            (realPosHorner 160000 oddDens + 400 * errPosHorner oddDens) / (nuPlus1 : ℝ)) /
          (SER_TO_EVAL : ℝ) := by
  rw [evalSeriesUW_eq_core]
  have hz2 : z ^ 2 ≤ 160000 := by nlinarith
  exact TruthMines.Core.SphericalBesselHorner.evalSeriesUW_sound
    hnu hz0 hz hz2 (by norm_num : (0 : ℝ) ≤ 810) hu_hi hu_lo hw_hi hw_lo
    evenDens oddDens heven hodd

private def checkSeriesErrUb (nuPlus1 : Nat) (evenDens oddDens : List Nat) : Bool :=
  Nat.ble
    (Nat.mul 10
      (Nat.add (Nat.add (errUbNat evenDens) 1)
        (cdivNat (Nat.add (rphUbNat oddDens) (Nat.mul 400 (errUbNat oddDens))) nuPlus1)))
    (Nat.mul 9 SER_TO_EVAL)

private theorem seriesUW_err_le_19_div_10 {nuPlus1 : Nat} (hnu : 1 ≤ nuPlus1)
    (evenDens oddDens : List Nat)
    (heven : allGeOne evenDens = true) (hodd : allGeOne oddDens = true)
    (hcheck : checkSeriesErrUb nuPlus1 evenDens oddDens = true) :
    1 + (errPosHorner evenDens + 1 +
          (realPosHorner 160000 oddDens + 400 * errPosHorner oddDens) / (nuPlus1 : ℝ)) /
        (SER_TO_EVAL : ℝ) ≤ 19 / 10 := by
  have he1 := errPosHorner_le_errUbNat evenDens (allGeOne_sound heven)
  have hr2 := realPosHorner_le_rphUbNat oddDens (allGeOne_sound hodd)
  have he2 := errPosHorner_le_errUbNat oddDens (allGeOne_sound hodd)
  have hnu_pos : (0 : ℝ) < (nuPlus1 : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hnu)
  have hSTL_pos : (0 : ℝ) < (SER_TO_EVAL : ℝ) := by unfold SER_TO_EVAL; positivity
  have hdiv : (realPosHorner 160000 oddDens + 400 * errPosHorner oddDens) / (nuPlus1 : ℝ) ≤
      (cdivNat (rphUbNat oddDens + 400 * errUbNat oddDens) nuPlus1 : ℝ) := by
    calc (realPosHorner 160000 oddDens + 400 * errPosHorner oddDens) / (nuPlus1 : ℝ)
      _ ≤ ((rphUbNat oddDens + 400 * errUbNat oddDens : Nat) : ℝ) / (nuPlus1 : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hnu_pos.le
          push_cast; linarith
      _ ≤ _ := div_le_cdivNat _ _ hnu
  unfold checkSeriesErrUb at hcheck
  simp only [Nat.ble_eq, nat_mul_def, nat_add_def] at hcheck
  have hcheckR : (10 : ℝ) * ((errUbNat evenDens : ℝ) + 1 +
      (cdivNat (rphUbNat oddDens + 400 * errUbNat oddDens) nuPlus1 : ℝ)) ≤
      9 * (SER_TO_EVAL : ℝ) := by exact_mod_cast hcheck
  have hnum : (errPosHorner evenDens + 1 +
      (realPosHorner 160000 oddDens + 400 * errPosHorner oddDens) / (nuPlus1 : ℝ)) /
      (SER_TO_EVAL : ℝ) ≤ 9 / 10 := by
    rw [div_le_iff₀ hSTL_pos]
    linarith
  linarith

private theorem uw_small_bounds {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let z : ℝ := y ^ 2 / 4
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    0 ≤ y ∧ y < 40 ∧ 0 ≤ z ∧ z ≤ 400 ∧
    (u : ℝ) ≤ (B_SER : ℝ) * z ∧ (B_SER : ℝ) * z - (u : ℝ) ≤ 1 ∧
    (w : ℝ) ≤ (B_SER : ℝ) * z ^ 2 ∧ (B_SER : ℝ) * z ^ 2 - (w : ℝ) ≤ 810 := by
  dsimp only
  have hdy_pos : (0 : ℝ) < (dy : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hdy)
  have hy0 : 0 ≤ (n : ℝ) / (dy : ℝ) := div_nonneg (Nat.cast_nonneg n) hdy_pos.le
  have hy16 : (n : ℝ) / (dy : ℝ) < 40 := by
    rw [div_lt_iff₀ hdy_pos]
    exact_mod_cast hlt
  have hz0 : 0 ≤ ((n : ℝ) / (dy : ℝ)) ^ 2 / 4 := by positivity
  have hz400 : ((n : ℝ) / (dy : ℝ)) ^ 2 / 4 ≤ 400 := by nlinarith
  have hden_nat : 1 ≤ 4 * (dy * dy) := by nlinarith
  have hdiv_u := nat_div_sub_le_one (B_SER * (n * n)) (4 * (dy * dy)) hden_nat
  have hu_ident :
      ((B_SER * (n * n) : Nat) : ℝ) / ((4 * (dy * dy) : Nat) : ℝ) =
        (B_SER : ℝ) * (((n : ℝ) / (dy : ℝ)) ^ 2 / 4) := by
    push_cast
    field_simp [hdy_pos.ne']
  rw [hu_ident] at hdiv_u
  generalize hu_eq : (B_SER * (n * n)) / (4 * (dy * dy)) = u at hdiv_u ⊢
  generalize hz_eq : ((n : ℝ) / (dy : ℝ)) ^ 2 / 4 = z at hdiv_u hz0 hz400 ⊢
  have hu_hi : (u : ℝ) ≤ (B_SER : ℝ) * z := by linarith [hdiv_u.1]
  have hu_lo : (B_SER : ℝ) * z - (u : ℝ) ≤ 1 := hdiv_u.2
  have hBS_nat : 1 ≤ B_SER := by unfold B_SER; omega
  have hBS_pos : (0 : ℝ) < (B_SER : ℝ) := by unfold B_SER; positivity
  have hdiv_w := nat_div_sub_le_one (u * u) B_SER hBS_nat
  simp only [Nat.cast_mul] at hdiv_w
  have hu_nn : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
  have hsq_hi : ((u : ℝ) * (u : ℝ)) / (B_SER : ℝ) ≤ (B_SER : ℝ) * z ^ 2 := by
    have h1 : (u : ℝ) * (u : ℝ) ≤ ((B_SER : ℝ) * z) * ((B_SER : ℝ) * z) :=
      mul_le_mul hu_hi hu_hi hu_nn (mul_nonneg hBS_pos.le hz0)
    calc ((u : ℝ) * (u : ℝ)) / (B_SER : ℝ)
      _ ≤ (((B_SER : ℝ) * z) * ((B_SER : ℝ) * z)) / (B_SER : ℝ) :=
          div_le_div_of_nonneg_right h1 hBS_pos.le
      _ = (B_SER : ℝ) * z ^ 2 := by field_simp [hBS_pos.ne']
  have hsq_lo : (B_SER : ℝ) * z ^ 2 - ((u : ℝ) * (u : ℝ)) / (B_SER : ℝ) ≤ 800 := by
    have hrew : (B_SER : ℝ) * z ^ 2 - ((u : ℝ) * (u : ℝ)) / (B_SER : ℝ) =
        (((B_SER : ℝ) * z - (u : ℝ)) * ((B_SER : ℝ) * z + (u : ℝ))) / (B_SER : ℝ) := by
      field_simp [hBS_pos.ne']; ring
    rw [hrew, div_le_iff₀ hBS_pos]
    have hsum : (B_SER : ℝ) * z + (u : ℝ) ≤ 800 * (B_SER : ℝ) := by nlinarith
    nlinarith [hdiv_u.1, hdiv_u.2]
  exact ⟨hy0, hy16, hz0, hz400, hu_hi, hu_lo,
    by linarith [hdiv_w.1, hsq_hi], by linarith [hdiv_w.2, hsq_lo]⟩

private theorem fact90_trunc_ble :
    Nat.ble (Nat.mul B_EVAL (Nat.pow 400 90))
            (Nat.mul 3 (Nat.mul (factNat 90) (factNat 90))) = true := by
  decide +kernel

private theorem fact90_trunc_nat :
    B_EVAL * 400 ^ 90 ≤ 3 * (Nat.factorial 90 * Nat.factorial 90) := by
  have h := Nat.ble_eq.mp fact90_trunc_ble
  simp only [nat_mul_def, factNat_eq] at h
  exact h

private theorem trunc90_bound {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 400) :
    (B_EVAL : ℝ) * (z ^ 90 / ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ))) ≤ 3 := by
  have hz90 : z ^ 90 ≤ (400 : ℝ) ^ 90 := pow_le_pow_left₀ hz0 hz 90
  have hnat : (B_EVAL : ℝ) * (400 : ℝ) ^ 90 ≤
      3 * ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) := by
    exact_mod_cast fact90_trunc_nat
  have hf_pos : (0 : ℝ) < (Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ) := by
    have h90 : (0 : ℝ) < (Nat.factorial 90 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 90)
    exact mul_pos h90 h90
  have hBLO_nn : (0 : ℝ) ≤ (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  rw [mul_div_assoc', div_le_iff₀ hf_pos]
  calc (B_EVAL : ℝ) * z ^ 90
    _ ≤ (B_EVAL : ℝ) * (400 : ℝ) ^ 90 := mul_le_mul_of_nonneg_left hz90 hBLO_nn
    _ ≤ 3 * ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) := hnat

private theorem small_series_sound (ν : Nat) (f : ℝ → ℝ) (c : ℝ)
    (hc : (ν.factorial : ℝ) = c)
    (hden : ν.factorial * Nat.factorial 90 ≤ Nat.factorial (90 + ν))
    (hseries : ∀ x : ℝ,
      |f x - ∑ m ∈ Finset.range 90, (-1 : ℝ) ^ m * c * (x ^ 2 / 4) ^ m /
        ((m.factorial : ℝ) * ((m + ν).factorial : ℝ))| ≤
        c * (x ^ 2 / 4) ^ 90 / ((Nat.factorial 90 : ℝ) * ((90 + ν).factorial : ℝ)))
    (he : allGeOne (evenDenList ν 0 44) = true)
    (ho : allGeOne (oddDenList ν 0 44) = true)
    (hcheck : checkSeriesErrUb (ν + 1) (evenDenList ν 0 44) (oddDenList ν 0 44) = true)
    {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW (ν + 1) (evenDenList ν 0 44) (oddDenList ν 0 44) u w).toReal -
      (B_EVAL : ℝ) * f y| ≤ 6 := by
  have hbounds := uw_small_bounds hdy hlt
  dsimp only at hbounds ⊢
  generalize hy_eq : (n : ℝ) / (dy : ℝ) = y at hbounds ⊢
  generalize hu_eq : (B_SER * (n * n)) / (4 * (dy * dy)) = u at hbounds ⊢
  generalize hw_eq : (u * u) / B_SER = w at hbounds ⊢
  rcases hbounds with ⟨_, _, hz0, hz400, hu_hi, hu_lo, hw_hi, hw_lo⟩
  have hν : 1 ≤ ν + 1 := by omega
  have heval := (evalSeriesUW_sound hν hz0 hz400 hu_hi hu_lo hw_hi hw_lo
    _ _ (allGeOne_sound he) (allGeOne_sound ho)).trans
      (seriesUW_err_le_19_div_10 hν _ _ he ho hcheck)
  rw [posHorner_pair_eq_series, show 2 * (44 + 1) = 90 by rfl] at heval
  have hp : ∑ m ∈ Finset.range 90, (-1 : ℝ) ^ m * besselTerm ν m (y ^ 2 / 4) =
      ∑ m ∈ Finset.range 90, (-1 : ℝ) ^ m * c * (y ^ 2 / 4) ^ m /
        ((m.factorial : ℝ) * ((m + ν).factorial : ℝ)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold besselTerm
    rw [hc]
    ring
  rw [hp] at heval
  have hd : c * (Nat.factorial 90 : ℝ) ≤ ((90 + ν).factorial : ℝ) := by
    rw [← hc]
    exact_mod_cast hden
  have h90 : (0 : ℝ) < (Nat.factorial 90 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hν90 : (0 : ℝ) < ((90 + ν).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hb := (hseries y).trans (show c * (y ^ 2 / 4) ^ 90 /
      ((Nat.factorial 90 : ℝ) * ((90 + ν).factorial : ℝ)) ≤
      (y ^ 2 / 4) ^ 90 / ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) from by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    convert mul_le_mul_of_nonneg_left hd
      (show 0 ≤ (y ^ 2 / 4) ^ 90 * (Nat.factorial 90 : ℝ) by positivity) using 1 <;> ring)
  have ht := (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) B_EVAL)).trans
    (trunc90_bound hz0 hz400)
  refine (abs_sub_le _ _ _).trans ((add_le_add heval ?_).trans
    (show (19 : ℝ) / 10 + 3 ≤ 6 by norm_num))
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_sub_comm]
  exact ht

theorem small_j0_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 1 j0EvenDens j0OddDens u w).toReal - (B_EVAL : ℝ) * besselJ 0 y| ≤ 6 := by
  refine small_series_sound 0 (besselJ 0) 1 (by norm_num) (by decide +kernel)
    ?_ rfl rfl (by decide +kernel) hdy hlt
  intro x
  simpa only [besselJ0Series, Nat.add_zero, mul_one, one_mul, pow_two] using
    abs_besselJ_zero_sub_series_le 90 x

theorem small_om4_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 2 om4EvenDens om4OddDens u w).toReal - (B_EVAL : ℝ) * omega4 y| ≤ 6 := by
  refine small_series_sound 1 omega4 1 (by norm_num) (by decide +kernel)
    ?_ rfl rfl (by decide +kernel) hdy hlt
  intro x
  simpa only [omega4Series, mul_one, one_mul] using abs_omega4_sub_series_le 90 x

theorem small_om6_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 3 om6EvenDens om6OddDens u w).toReal - (B_EVAL : ℝ) * omega6 y| ≤ 6 := by
  exact small_series_sound 2 omega6 2
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega6_sub_series_le 90) rfl rfl (by decide +kernel) hdy hlt

theorem small_om8_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 4 om8EvenDens om8OddDens u w).toReal - (B_EVAL : ℝ) * omega8 y| ≤ 6 := by
  exact small_series_sound 3 omega8 6
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega8_sub_series_le 90) rfl rfl (by decide +kernel) hdy hlt

theorem small_om10_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 5 om10EvenDens om10OddDens u w).toReal - (B_EVAL : ℝ) * omega10 y| ≤ 6 := by
  exact small_series_sound 4 omega10 24
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega10_sub_series_le 90) rfl rfl (by decide +kernel) hdy hlt

theorem small_om12_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 6 om12EvenDens om12OddDens u w).toReal - (B_EVAL : ℝ) * omega12 y| ≤ 6 := by
  exact small_series_sound 5 omega12 120
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega12_sub_series_le 90) rfl rfl (by decide +kernel) hdy hlt

theorem small_om14_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 7 om14EvenDens om14OddDens u w).toReal - (B_EVAL : ℝ) * omega14 y| ≤ 6 := by
  exact small_series_sound 6 omega14 720
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega14_sub_series_le 90) rfl rfl (by decide +kernel) hdy hlt

theorem small_om16_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 8 om16EvenDens om16OddDens u w).toReal - (B_EVAL : ℝ) * omega16 y| ≤ 6 := by
  exact small_series_sound 7 omega16 5040
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega16_sub_series_le 90) rfl rfl (by decide +kernel) hdy hlt

theorem small_om18_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 9 om18EvenDens om18OddDens u w).toReal - (B_EVAL : ℝ) * omega18 y| ≤ 6 := by
  exact small_series_sound 8 omega18 40320
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega18_sub_series_le 90) rfl rfl (by decide +kernel) hdy hlt

theorem small_om20_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 10 om20EvenDens om20OddDens u w).toReal - (B_EVAL : ℝ) * omega20 y| ≤ 6 := by
  exact small_series_sound 9 omega20 362880
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega20_sub_series_le 90) rfl rfl (by decide +kernel) hdy hlt

theorem small_om22_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 11 om22EvenDens om22OddDens u w).toReal - (B_EVAL : ℝ) * omega22 y| ≤ 6 := by
  exact small_series_sound 10 omega22 3628800
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega22_sub_series_le 90) rfl rfl (by decide +kernel) hdy hlt

theorem small_om24_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 12 om24EvenDens om24OddDens u w).toReal - (B_EVAL : ℝ) * omega24 y| ≤ 6 := by
  exact small_series_sound 11 omega24 39916800
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega24_sub_series_le 90) rfl rfl (by decide +kernel) hdy hlt

end

end TruthMines.UnitDistanceDensity24D
