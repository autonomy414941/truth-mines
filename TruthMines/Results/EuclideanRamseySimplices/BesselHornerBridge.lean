module

public import TruthMines.Core.Verification.SphericalBesselChecker
public import TruthMines.Core.Verification.TrigHornerSoundness
public import TruthMines.Core.Geometry.SphericalRotationalAverage

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lightweight `module`-System Soundness Bridge for `evalSeriesUW` on `sphericalOmega d`

Self-contained `module`-compatible soundness bridge connecting the zero-Mathlib `evalSeriesUW`
evaluator (`TruthMines.Core.Verification.SphericalBesselChecker`) directly to `sphericalOmega d`
(`TruthMines.Core.Geometry.SphericalRotationalAverage`) for exact dyadic arguments `(u : ℝ) = B_SER * z`,
`(w : ℝ) = B_SER * z²`, avoiding legacy non-`module` import chains.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.EuclideanRamseySimplices

noncomputable section

open TruthMines.Core.Verification.KernelFixedPoint
open TruthMines.Core.Verification.SphericalBesselChecker
open TruthMines.Core.Geometry.SphericalRotationalAverage

/-- Real-valued positive nested Horner polynomial `1 + (ζ / d₀) * (1 + (ζ / d₁) * ...)`. -/
def posHornerReal (ζ : ℝ) : List Nat → ℝ
  | [] => 1
  | d :: ds => 1 + (ζ / (d : ℝ)) * posHornerReal ζ ds

theorem posHornerReal_nonneg {ζ : ℝ} (hζ : 0 ≤ ζ) : ∀ ds : List Nat, 0 ≤ posHornerReal ζ ds
  | [] => by simp [posHornerReal]
  | d :: ds => by
    simp only [posHornerReal]
    have ih := posHornerReal_nonneg hζ ds
    positivity

theorem posHornerReal_mono {ζ₁ ζ₂ : ℝ} (h0 : 0 ≤ ζ₁) (h12 : ζ₁ ≤ ζ₂) :
    ∀ ds : List Nat, posHornerReal ζ₁ ds ≤ posHornerReal ζ₂ ds
  | [] => by simp [posHornerReal]
  | d :: ds => by
    simp only [posHornerReal]
    have ih := posHornerReal_mono h0 h12 ds
    have hnn1 : 0 ≤ posHornerReal ζ₁ ds := posHornerReal_nonneg h0 ds
    have hnn2 : 0 ≤ posHornerReal ζ₂ ds := posHornerReal_nonneg (h0.trans h12) ds
    have hdiv : ζ₁ / (d : ℝ) ≤ ζ₂ / (d : ℝ) := div_le_div_of_nonneg_right h12 (Nat.cast_nonneg d)
    have hdiv0 : 0 ≤ ζ₁ / (d : ℝ) := div_nonneg h0 (Nat.cast_nonneg d)
    exact add_le_add le_rfl (mul_le_mul hdiv ih hnn1 (hdiv0.trans hdiv))

theorem posHornerReal_le_rphUbNat (ζMax : Nat) :
    ∀ ds : List Nat, (∀ d ∈ ds, 1 ≤ d) → posHornerReal (ζMax : ℝ) ds ≤ (rphUbNat ζMax ds : ℝ)
  | [], _ => by simp [posHornerReal, rphUbNat]
  | d :: ds, hds => by
    have hd1 : 1 ≤ d := hds d (by simp)
    have ih := posHornerReal_le_rphUbNat ζMax ds (fun d' hd' => hds d' (List.mem_cons_of_mem d hd'))
    simp only [posHornerReal, rphUbNat, nat_add_def, nat_mul_def, Nat.cast_add, Nat.cast_one]
    refine add_le_add le_rfl ?_
    calc ((ζMax : ℝ) / (d : ℝ)) * posHornerReal (ζMax : ℝ) ds
      _ ≤ ((ζMax : ℝ) / (d : ℝ)) * (rphUbNat ζMax ds : ℝ) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((ζMax * rphUbNat ζMax ds : Nat) : ℝ) / (d : ℝ) := by push_cast; ring
      _ ≤ (cdivNat (ζMax * rphUbNat ζMax ds) d : ℝ) := div_le_cdivNat _ d hd1

private theorem sphericalOmegaCoeff_step_even (d m : Nat) (hd : 1 ≤ d) (y : ℝ) :
    sphericalOmegaCoeff d (2 * m) * y ^ (4 * m) *
      (((y ^ 2 / 2) ^ 2) /
        (((2 * m + 1) * (2 * m + 2) * (4 * m + d) * (4 * m + 2 + d) : Nat) : ℝ)) =
    sphericalOmegaCoeff d (2 * (m + 1)) * y ^ (4 * (m + 1)) := by
  have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  conv_rhs => rw [h1, sphericalOmegaCoeff, sphericalOmegaCoeff]
  have hden1 : ((2 * (2 * m + 1) + 2 : Nat) : ℝ) ≠ 0 := by positivity
  have hden2 : ((2 * (2 * m + 1) + d : Nat) : ℝ) ≠ 0 := by
    have : 1 ≤ 2 * (2 * m + 1) + d := by omega
    positivity
  have hden3 : ((2 * (2 * m) + 2 : Nat) : ℝ) ≠ 0 := by positivity
  have hden4 : ((2 * (2 * m) + d : Nat) : ℝ) ≠ 0 := by
    have : 1 ≤ 2 * (2 * m) + d := by omega
    positivity
  have hden_big : (((2 * m + 1) * (2 * m + 2) * (4 * m + d) * (4 * m + 2 + d) : Nat) : ℝ) ≠ 0 := by
    have hp : 0 < (2 * m + 1) * (2 * m + 2) * (4 * m + d) * (4 * m + 2 + d) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    exact Nat.cast_ne_zero.mpr hp.ne'
  have hpow : y ^ (4 * (m + 1)) = y ^ (4 * m) * y ^ 4 := by ring
  rw [hpow]
  field_simp [hden1, hden2, hden3, hden4, hden_big]
  push_cast
  ring

private theorem sphericalOmegaCoeff_step_odd (d m : Nat) (hd : 1 ≤ d) (y : ℝ) :
    sphericalOmegaCoeff d (2 * m + 1) * y ^ (4 * m + 2) *
      (((y ^ 2 / 2) ^ 2) /
        (((2 * m + 2) * (2 * m + 3) * (4 * m + 2 + d) * (4 * m + 4 + d) : Nat) : ℝ)) =
    sphericalOmegaCoeff d (2 * (m + 1) + 1) * y ^ (4 * (m + 1) + 2) := by
  have h1 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
  have h2 : 2 * m + 2 = (2 * m + 1) + 1 := by omega
  conv_rhs => rw [h1, sphericalOmegaCoeff, h2, sphericalOmegaCoeff]
  have hden1 : ((2 * (2 * m + 1 + 1) + 2 : Nat) : ℝ) ≠ 0 := by positivity
  have hden2 : ((2 * (2 * m + 1 + 1) + d : Nat) : ℝ) ≠ 0 := by
    have : 1 ≤ 2 * (2 * m + 1 + 1) + d := by omega
    positivity
  have hden3 : ((2 * (2 * m + 1) + 2 : Nat) : ℝ) ≠ 0 := by positivity
  have hden4 : ((2 * (2 * m + 1) + d : Nat) : ℝ) ≠ 0 := by
    have : 1 ≤ 2 * (2 * m + 1) + d := by omega
    positivity
  have hden_big : (((2 * m + 2) * (2 * m + 3) * (4 * m + 2 + d) * (4 * m + 4 + d) : Nat) : ℝ) ≠ 0 := by
    have hp : 0 < (2 * m + 2) * (2 * m + 3) * (4 * m + 2 + d) * (4 * m + 4 + d) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    exact Nat.cast_ne_zero.mpr hp.ne'
  have hpow : y ^ (4 * (m + 1) + 2) = y ^ (4 * m + 2) * y ^ 4 := by ring
  rw [hpow]
  field_simp [hden1, hden2, hden3, hden4, hden_big]
  push_cast
  ring

private theorem evenOddHornerFrom_eq_sum (d : Nat) (hd : 1 ≤ d) (y : ℝ) :
    ∀ (N m : Nat),
      sphericalOmegaCoeff d (2 * m) * y ^ (4 * m) *
          posHornerReal ((y ^ 2 / 2) ^ 2) (omEvenDensFrom d m N) -
        sphericalOmegaCoeff d (2 * m + 1) * y ^ (4 * m + 2) *
          posHornerReal ((y ^ 2 / 2) ^ 2) (omOddDensFrom d m N) =
      ∑ j ∈ Finset.range (2 * N + 2),
        (-1 : ℝ) ^ (2 * m + j) * sphericalOmegaCoeff d (2 * m + j) * y ^ (2 * (2 * m + j))
  | 0, m => by
    simp only [omEvenDensFrom, omOddDensFrom, posHornerReal, mul_one,
      Nat.mul_zero, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      add_zero, zero_add]
    have hneg_ev : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by omega⟩
    have hneg_od : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
    have hp0 : 2 * (2 * m) = 4 * m := by omega
    have hp1 : 2 * (2 * m + 1) = 4 * m + 2 := by omega
    rw [hneg_ev, hneg_od, hp0, hp1]
    ring
  | N + 1, m => by
    simp only [omEvenDensFrom, omOddDensFrom, posHornerReal]
    have hstepE := sphericalOmegaCoeff_step_even d m hd y
    have hstepO := sphericalOmegaCoeff_step_odd d m hd y
    have ih := evenOddHornerFrom_eq_sum d hd y N (m + 1)
    have hexp :
        sphericalOmegaCoeff d (2 * m) * y ^ (4 * m) *
          (1 + ((y ^ 2 / 2) ^ 2 /
            (((2 * m + 1) * (2 * m + 2) * (4 * m + d) * (4 * m + 2 + d) : Nat) : ℝ)) *
            posHornerReal ((y ^ 2 / 2) ^ 2) (omEvenDensFrom d (m + 1) N)) -
        sphericalOmegaCoeff d (2 * m + 1) * y ^ (4 * m + 2) *
          (1 + ((y ^ 2 / 2) ^ 2 /
            (((2 * m + 2) * (2 * m + 3) * (4 * m + 2 + d) * (4 * m + 4 + d) : Nat) : ℝ)) *
            posHornerReal ((y ^ 2 / 2) ^ 2) (omOddDensFrom d (m + 1) N)) =
        (sphericalOmegaCoeff d (2 * m) * y ^ (4 * m) -
          sphericalOmegaCoeff d (2 * m + 1) * y ^ (4 * m + 2)) +
        (sphericalOmegaCoeff d (2 * (m + 1)) * y ^ (4 * (m + 1)) *
          posHornerReal ((y ^ 2 / 2) ^ 2) (omEvenDensFrom d (m + 1) N) -
        sphericalOmegaCoeff d (2 * (m + 1) + 1) * y ^ (4 * (m + 1) + 2) *
          posHornerReal ((y ^ 2 / 2) ^ 2) (omOddDensFrom d (m + 1) N)) := by
      rw [← hstepE, ← hstepO]; ring
    rw [hexp, ih]
    have hneg0 : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by omega⟩
    have hneg1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
    have hp0 : 2 * (2 * m) = 4 * m := by omega
    have hp1 : 2 * (2 * m + 1) = 4 * m + 2 := by omega
    have hr : 2 * (N + 1) + 2 = (2 * N + 2) + 2 := by omega
    conv_rhs => rw [hr, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [hneg0, hneg1, hp0, hp1]
    have hsum_shift :
        ∑ j ∈ Finset.range (2 * N + 2),
          (-1 : ℝ) ^ (2 * (m + 1) + j) * sphericalOmegaCoeff d (2 * (m + 1) + j) *
            y ^ (2 * (2 * (m + 1) + j)) =
        ∑ k ∈ Finset.range (2 * N + 2),
          (-1 : ℝ) ^ (2 * m + (k + 2)) * sphericalOmegaCoeff d (2 * m + (k + 2)) *
            y ^ (2 * (2 * m + (k + 2))) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hidx : 2 * (m + 1) + k = 2 * m + (k + 2) := by omega
      rw [hidx]
    rw [hsum_shift]; ring

theorem posHorner_eq_sphericalOmegaSeries (d N : Nat) (hd : 1 ≤ d) (y : ℝ) :
    posHornerReal ((y ^ 2 / 2) ^ 2) (omEvenDensFrom d 0 N) -
        ((y ^ 2 / 2) / (d : ℝ)) * posHornerReal ((y ^ 2 / 2) ^ 2) (omOddDensFrom d 0 N) =
      sphericalOmegaSeries d (2 * N + 2) y := by
  have h := evenOddHornerFrom_eq_sum d hd y N 0
  simp only [Nat.mul_zero, zero_add, pow_zero] at h
  have hc0 : sphericalOmegaCoeff d 0 = 1 := by simp [sphericalOmegaCoeff]
  have hc1 : sphericalOmegaCoeff d 1 = 1 / (2 * (d : ℝ)) := by simp [sphericalOmegaCoeff]
  rw [hc0, hc1, one_mul] at h
  have hl :
      posHornerReal ((y ^ 2 / 2) ^ 2) (omEvenDensFrom d 0 N) -
          ((y ^ 2 / 2) / (d : ℝ)) * posHornerReal ((y ^ 2 / 2) ^ 2) (omOddDensFrom d 0 N) =
        posHornerReal ((y ^ 2 / 2) ^ 2) (omEvenDensFrom d 0 N) -
          (1 / (2 * (d : ℝ))) * y ^ 2 * posHornerReal ((y ^ 2 / 2) ^ 2) (omOddDensFrom d 0 N) := by
    ring
  rw [hl]
  simpa [one_mul, sphericalOmegaSeries] using h

theorem sphericalOmegaCoeff_nonneg' (d : Nat) : ∀ k : Nat, 0 ≤ sphericalOmegaCoeff d k
  | 0 => by simp [sphericalOmegaCoeff]
  | k + 1 => by
    simp only [sphericalOmegaCoeff]
    exact div_nonneg (sphericalOmegaCoeff_nonneg' d k) (by positivity)

theorem sphericalOmegaCoeff_le_inv_fact {d : Nat} (hd : 1 ≤ d) :
    ∀ k : Nat, sphericalOmegaCoeff d k ≤ 1 / (((2 * k).factorial : Nat) : ℝ)
  | 0 => by simp [sphericalOmegaCoeff]
  | k + 1 => by
    rw [sphericalOmegaCoeff]
    have ih := sphericalOmegaCoeff_le_inv_fact hd k
    have hden_pos : (0 : ℝ) < ((2 * k + 2 : Nat) : ℝ) * ((2 * k + 1 : Nat) : ℝ) := by positivity
    have hden_le :
        ((2 * k + 2 : Nat) : ℝ) * ((2 * k + 1 : Nat) : ℝ) ≤
          ((2 * k + 2 : Nat) : ℝ) * ((2 * k + d : Nat) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + d))
        (by positivity)
    have hfac : (2 * (k + 1)).factorial = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
      have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]
    calc sphericalOmegaCoeff d k / (((2 * k + 2 : Nat) : ℝ) * ((2 * k + d : Nat) : ℝ))
      _ ≤ (1 / (((2 * k).factorial : Nat) : ℝ)) /
            (((2 * k + 2 : Nat) : ℝ) * ((2 * k + 1 : Nat) : ℝ)) :=
          div_le_div₀ (by positivity) ih hden_pos hden_le
      _ = 1 / (((2 * (k + 1)).factorial : Nat) : ℝ) := by
          rw [hfac, Nat.cast_mul, Nat.cast_mul]
          field_simp

theorem evalPosHorner_exact_sound {w ζMax : Nat} {ζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ (ζMax : ℝ)) (hw : (w : ℝ) = (B_SER : ℝ) * ζ) :
    ∀ ds : List Nat, (∀ d ∈ ds, 1 ≤ d) →
      (evalPosHorner w ds : ℝ) ≤ (B_SER : ℝ) * posHornerReal ζ ds ∧
      (B_SER : ℝ) * posHornerReal ζ ds - (evalPosHorner w ds : ℝ) ≤ (errUbNat ζMax 0 ds : ℝ)
  | [], _ => by simp [evalPosHorner, posHornerReal, errUbNat]
  | d :: ds, hds => by
    have hd1 : 1 ≤ d := hds d (by simp)
    have hrest : ∀ d' ∈ ds, 1 ≤ d' := fun d' hd' => hds d' (List.mem_cons_of_mem d hd')
    rcases evalPosHorner_exact_sound hζ0 hζ hw ds hrest with ⟨hacc_hi, hacc_lo⟩
    generalize hacc_eq : evalPosHorner w ds = acc at hacc_hi hacc_lo
    simp only [evalPosHorner, errUbNat, nat_add_def, nat_div_def, nat_mul_def, Nat.zero_mul,
      Nat.zero_add, hacc_eq, posHornerReal, Nat.cast_add, Nat.cast_one]
    have hBS_pos : (0 : ℝ) < (B_SER : ℝ) := by unfold B_SER; positivity
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hd1)
    have hdBS_pos : (0 : ℝ) < (d : ℝ) * (B_SER : ℝ) := mul_pos hd_pos hBS_pos
    have hdBS_nat : 1 ≤ d * B_SER := by unfold B_SER; omega
    have hdiv := nat_div_sub_le_one (w * acc) (d * B_SER) hdBS_nat
    simp only [Nat.cast_mul] at hdiv
    have hquot_hi : ((w : ℝ) * (acc : ℝ)) / ((d : ℝ) * (B_SER : ℝ)) ≤
        (B_SER : ℝ) * ((ζ / (d : ℝ)) * posHornerReal ζ ds) := by
      rw [hw]
      have hprod : ((B_SER : ℝ) * ζ) * (acc : ℝ) ≤
          ((B_SER : ℝ) * ζ) * ((B_SER : ℝ) * posHornerReal ζ ds) :=
        mul_le_mul_of_nonneg_left hacc_hi (mul_nonneg hBS_pos.le hζ0)
      calc (((B_SER : ℝ) * ζ) * (acc : ℝ)) / ((d : ℝ) * (B_SER : ℝ))
        _ ≤ (((B_SER : ℝ) * ζ) * ((B_SER : ℝ) * posHornerReal ζ ds)) / ((d : ℝ) * (B_SER : ℝ)) :=
            div_le_div_of_nonneg_right hprod hdBS_pos.le
        _ = (B_SER : ℝ) * ((ζ / (d : ℝ)) * posHornerReal ζ ds) := by
            field_simp [hBS_pos.ne', hd_pos.ne']
    have hquot_lo :
        (B_SER : ℝ) * ((ζ / (d : ℝ)) * posHornerReal ζ ds) -
          ((w : ℝ) * (acc : ℝ)) / ((d : ℝ) * (B_SER : ℝ)) ≤
          (cdivNat (ζMax * errUbNat ζMax 0 ds) d : ℝ) := by
      have hrew :
          (B_SER : ℝ) * ((ζ / (d : ℝ)) * posHornerReal ζ ds) -
            ((w : ℝ) * (acc : ℝ)) / ((d : ℝ) * (B_SER : ℝ)) =
          (ζ * ((B_SER : ℝ) * posHornerReal ζ ds - (acc : ℝ))) / (d : ℝ) := by
        rw [hw]; field_simp [hBS_pos.ne', hd_pos.ne']
      rw [hrew]
      have hprod : ζ * ((B_SER : ℝ) * posHornerReal ζ ds - (acc : ℝ)) ≤
          ((ζMax * errUbNat ζMax 0 ds : Nat) : ℝ) := by
        push_cast
        exact mul_le_mul hζ hacc_lo (sub_nonneg.mpr hacc_hi) (Nat.cast_nonneg ζMax)
      exact (div_le_div_of_nonneg_right hprod hd_pos.le).trans (div_le_cdivNat _ d hd1)
    exact ⟨by linarith [hdiv.1, hquot_hi], by linarith [hdiv.2, hquot_lo]⟩

theorem evalSeriesUW_exact_sound {nuPlus1 u w zMax ζMax : Nat} (hnu : 1 ≤ nuPlus1)
    {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ (zMax : ℝ)) (hz2 : z ^ 2 ≤ (ζMax : ℝ))
    (hu : (u : ℝ) = (B_SER : ℝ) * z) (hw : (w : ℝ) = (B_SER : ℝ) * z ^ 2)
    (evenDens oddDens : List Nat)
    (heven : ∀ d ∈ evenDens, 1 ≤ d) (hodd : ∀ d ∈ oddDens, 1 ≤ d) :
    |(evalSeriesUW nuPlus1 evenDens oddDens u w).toReal -
      (B_EVAL : ℝ) * (posHornerReal (z ^ 2) evenDens -
        (z / (nuPlus1 : ℝ)) * posHornerReal (z ^ 2) oddDens)| ≤
      1 + ((errUbNat ζMax 0 evenDens : ℝ) + 1 +
            ((rphUbNat ζMax oddDens : ℝ) + (zMax : ℝ) * (errUbNat ζMax 0 oddDens : ℝ)) /
              (nuPlus1 : ℝ)) /
          (SER_TO_EVAL : ℝ) := by
  have hz2_0 : 0 ≤ z ^ 2 := sq_nonneg z
  rcases evalPosHorner_exact_sound hz2_0 hz2 hw evenDens heven with ⟨hev_hi, hev_lo⟩
  rcases evalPosHorner_exact_sound hz2_0 hz2 hw oddDens hodd with ⟨hod0_hi, hod0_lo⟩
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
  have hod_hi : (od : ℝ) ≤ (B_SER : ℝ) * ((z / (nuPlus1 : ℝ)) * posHornerReal (z ^ 2) oddDens) := by
    have hq : ((u : ℝ) * (od0 : ℝ)) / ((nuPlus1 : ℝ) * (B_SER : ℝ)) ≤
        (B_SER : ℝ) * ((z / (nuPlus1 : ℝ)) * posHornerReal (z ^ 2) oddDens) := by
      rw [hu]
      have hprod : ((B_SER : ℝ) * z) * (od0 : ℝ) ≤
          ((B_SER : ℝ) * z) * ((B_SER : ℝ) * posHornerReal (z ^ 2) oddDens) :=
        mul_le_mul_of_nonneg_left hod0_hi (mul_nonneg hBS_pos.le hz0)
      calc (((B_SER : ℝ) * z) * (od0 : ℝ)) / ((nuPlus1 : ℝ) * (B_SER : ℝ))
        _ ≤ (((B_SER : ℝ) * z) * ((B_SER : ℝ) * posHornerReal (z ^ 2) oddDens)) /
              ((nuPlus1 : ℝ) * (B_SER : ℝ)) :=
            div_le_div_of_nonneg_right hprod hnuBS_pos.le
        _ = (B_SER : ℝ) * ((z / (nuPlus1 : ℝ)) * posHornerReal (z ^ 2) oddDens) := by
            field_simp [hBS_pos.ne', hnu_pos.ne']
    linarith [hdiv_od.1, hq]
  have hod_lo :
      (B_SER : ℝ) * ((z / (nuPlus1 : ℝ)) * posHornerReal (z ^ 2) oddDens) - (od : ℝ) ≤
        1 + ((rphUbNat ζMax oddDens : ℝ) + (zMax : ℝ) * (errUbNat ζMax 0 oddDens : ℝ)) /
              (nuPlus1 : ℝ) := by
    have hq :
        (B_SER : ℝ) * ((z / (nuPlus1 : ℝ)) * posHornerReal (z ^ 2) oddDens) -
          ((u : ℝ) * (od0 : ℝ)) / ((nuPlus1 : ℝ) * (B_SER : ℝ)) ≤
        ((zMax : ℝ) * (errUbNat ζMax 0 oddDens : ℝ)) / (nuPlus1 : ℝ) := by
      have hrew :
          (B_SER : ℝ) * ((z / (nuPlus1 : ℝ)) * posHornerReal (z ^ 2) oddDens) -
            ((u : ℝ) * (od0 : ℝ)) / ((nuPlus1 : ℝ) * (B_SER : ℝ)) =
          (z * ((B_SER : ℝ) * posHornerReal (z ^ 2) oddDens - (od0 : ℝ))) / (nuPlus1 : ℝ) := by
        rw [hu]; field_simp [hBS_pos.ne', hnu_pos.ne']
      rw [hrew]
      have hprod : z * ((B_SER : ℝ) * posHornerReal (z ^ 2) oddDens - (od0 : ℝ)) ≤
          (zMax : ℝ) * (errUbNat ζMax 0 oddDens : ℝ) :=
        mul_le_mul hz hod0_lo (sub_nonneg.mpr hod0_hi) (Nat.cast_nonneg zMax)
      exact div_le_div_of_nonneg_right hprod hnu_pos.le
    have hrph_nn : 0 ≤ (rphUbNat ζMax oddDens : ℝ) / (nuPlus1 : ℝ) := by positivity
    have hsplit :
        ((rphUbNat ζMax oddDens : ℝ) + (zMax : ℝ) * (errUbNat ζMax 0 oddDens : ℝ)) / (nuPlus1 : ℝ) =
        (rphUbNat ζMax oddDens : ℝ) / (nuPlus1 : ℝ) +
          ((zMax : ℝ) * (errUbNat ζMax 0 oddDens : ℝ)) / (nuPlus1 : ℝ) := add_div _ _ _
    linarith [hdiv_od.2, hq, hrph_nn, hsplit]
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
      rw [abs_le]; exact ⟨by linarith [hdiv.2], by linarith [hdiv.1]⟩
    · have hble : Nat.ble od ev = false := Bool.eq_false_iff.mpr fun h => hle (Nat.ble_eq.mp h)
      simp only [hble, Bool.false_eq_true, ↓reduceIte, SInt.toReal]
      have hle' : ev ≤ od := Nat.le_of_lt (Nat.lt_of_not_le hle)
      have hdiv := nat_div_sub_le_one (od - ev) SER_TO_EVAL hSTL
      rw [Nat.cast_sub hle'] at hdiv
      have hneg : ((ev : ℝ) - (od : ℝ)) / (SER_TO_EVAL : ℝ) =
          -(((od : ℝ) - (ev : ℝ)) / (SER_TO_EVAL : ℝ)) := by ring
      rw [hneg, abs_le]; exact ⟨by linarith [hdiv.1], by linarith [hdiv.2]⟩
  have hscale : (B_SER : ℝ) / (SER_TO_EVAL : ℝ) = (B_EVAL : ℝ) := by
    unfold B_SER SER_TO_EVAL B_EVAL; norm_num
  have hSTL_pos : (0 : ℝ) < (SER_TO_EVAL : ℝ) := by unfold SER_TO_EVAL; positivity
  have hdiff_err :
      |((ev : ℝ) - (od : ℝ)) / (SER_TO_EVAL : ℝ) -
        (B_EVAL : ℝ) * (posHornerReal (z ^ 2) evenDens -
          (z / (nuPlus1 : ℝ)) * posHornerReal (z ^ 2) oddDens)| ≤
      ((errUbNat ζMax 0 evenDens : ℝ) + 1 +
        ((rphUbNat ζMax oddDens : ℝ) + (zMax : ℝ) * (errUbNat ζMax 0 oddDens : ℝ)) /
          (nuPlus1 : ℝ)) /
        (SER_TO_EVAL : ℝ) := by
    have hrew :
        ((ev : ℝ) - (od : ℝ)) / (SER_TO_EVAL : ℝ) -
          (B_EVAL : ℝ) * (posHornerReal (z ^ 2) evenDens -
            (z / (nuPlus1 : ℝ)) * posHornerReal (z ^ 2) oddDens) =
        (((ev : ℝ) - (B_SER : ℝ) * posHornerReal (z ^ 2) evenDens) -
          ((od : ℝ) - (B_SER : ℝ) * ((z / (nuPlus1 : ℝ)) * posHornerReal (z ^ 2) oddDens))) /
          (SER_TO_EVAL : ℝ) := by
      rw [← hscale]; field_simp [hSTL_pos.ne', hnu_pos.ne']; ring
    rw [hrew, abs_div, abs_of_pos hSTL_pos]
    refine div_le_div_of_nonneg_right ?_ hSTL_pos.le
    rw [abs_le]
    have hE1 : (0 : ℝ) ≤ (errUbNat ζMax 0 evenDens : ℝ) := Nat.cast_nonneg _
    have hE2 : (0 : ℝ) ≤
        ((rphUbNat ζMax oddDens : ℝ) + (zMax : ℝ) * (errUbNat ζMax 0 oddDens : ℝ)) /
          (nuPlus1 : ℝ) := by positivity
    exact ⟨by linarith, by linarith⟩
  exact (abs_sub_le _ _ _).trans (add_le_add hres_div hdiff_err)

end

end TruthMines.Results.EuclideanRamseySimplices

end
