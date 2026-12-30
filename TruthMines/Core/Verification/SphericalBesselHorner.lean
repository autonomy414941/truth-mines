module

public import TruthMines.Core.Verification.SphericalBesselChecker
public import TruthMines.Core.Verification.BesselIntervalSoundness
public import TruthMines.Core.Geometry.SphericalRotationalAverage

/-!
# Dimension-Generic Soundness of Fixed-Point Spherical Bessel Evaluation

Real-analytic soundness proofs for `TruthMines.Core.Verification.SphericalBesselChecker`, bridging pure-kernel
`Nat` / `SInt` evaluators at scale `B_EVAL = 2^40` and `B_SER = 2^136` to `sphericalOmega d`:

1. **Dimension-generic series evaluation (`d ≥ 2`)**:
   - `evenOddHorner_eq_sphericalOmegaSeries`: exact algebraic identity between
     `omEvenDensFrom` / `omOddDensFrom` positive Horner splitting and `sphericalOmegaSeries d (2 * N + 2) y`.
   - `evalPosHorner_sound` and `evalSeriesUW_sound`: fixed-point evaluation error envelopes for
     caller-supplied positive Horner denominator lists (`rphUbNat` / `errUbNat`).
2. **Dimension-generic Hankel WKB (`M = 3`) & two-step recurrence step (`y ≥ 40`, `d ≥ 4`)**:
   - `inv_powers_sound`, `hankelPQ_sInt_sound`, `hankelH1_sInt_sound`, `hankelH2_sInt_sound`
   - `hankelOut_j1_sound`, `hankelOut_j2_sound`, `hankelOut_om4_sound`, `hankelOut_om6_sound`
   - `sphericalOmegaStep_sound`: single-step fixed-point error propagation for the recurrence
     `Ω_{d + 2}(y) = d (d - 2) (Ω_d(y) - Ω_{d - 2}(y)) / y²` (`d ≥ 4`).
3. **Dimension-generic near-origin & second-derivative envelopes (`d ≥ 2`)**:
   - `abs_sphericalOmega_sub_one_le` and `abs_sphericalOmegaDeriv2_le_sum`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Verification.SphericalBesselHorner

open TruthMines.Core.Verification.SphericalBesselChecker
open TruthMines.Core.Verification.BesselIntervalSoundness
  (realPosHorner realPosHorner_nonneg realPosHorner_mono bilinear_err)
open TruthMines.Core.Geometry.SphericalRotationalAverage
open TruthMines.Core.Analysis.BesselKernels
open TruthMines.Core.Analysis.BesselEnvelopes
open TruthMines.Core.Verification.KernelFixedPoint

noncomputable section

/-! ### 1. Dimension-Generic Positive Horner Series Equivalence & Soundness -/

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
          realPosHorner ((y ^ 2 / 2) ^ 2) (omEvenDensFrom d m N) -
        sphericalOmegaCoeff d (2 * m + 1) * y ^ (4 * m + 2) *
          realPosHorner ((y ^ 2 / 2) ^ 2) (omOddDensFrom d m N) =
      ∑ j ∈ Finset.range (2 * N + 2),
        (-1 : ℝ) ^ (2 * m + j) * sphericalOmegaCoeff d (2 * m + j) * y ^ (2 * (2 * m + j))
  | 0, m => by
    simp only [omEvenDensFrom, omOddDensFrom, realPosHorner, mul_one,
      Nat.mul_zero, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      add_zero, zero_add]
    have hneg_ev : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by omega⟩
    have hneg_od : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
    have hp0 : 2 * (2 * m) = 4 * m := by omega
    have hp1 : 2 * (2 * m + 1) = 4 * m + 2 := by omega
    rw [hneg_ev, hneg_od, hp0, hp1]
    ring
  | N + 1, m => by
    simp only [omEvenDensFrom, omOddDensFrom, realPosHorner]
    have hstepE := sphericalOmegaCoeff_step_even d m hd y
    have hstepO := sphericalOmegaCoeff_step_odd d m hd y
    have ih := evenOddHornerFrom_eq_sum d hd y N (m + 1)
    have hexp :
        sphericalOmegaCoeff d (2 * m) * y ^ (4 * m) *
          (1 + ((y ^ 2 / 2) ^ 2 /
            (((2 * m + 1) * (2 * m + 2) * (4 * m + d) * (4 * m + 2 + d) : Nat) : ℝ)) *
            realPosHorner ((y ^ 2 / 2) ^ 2) (omEvenDensFrom d (m + 1) N)) -
        sphericalOmegaCoeff d (2 * m + 1) * y ^ (4 * m + 2) *
          (1 + ((y ^ 2 / 2) ^ 2 /
            (((2 * m + 2) * (2 * m + 3) * (4 * m + 2 + d) * (4 * m + 4 + d) : Nat) : ℝ)) *
            realPosHorner ((y ^ 2 / 2) ^ 2) (omOddDensFrom d (m + 1) N)) =
        (sphericalOmegaCoeff d (2 * m) * y ^ (4 * m) -
          sphericalOmegaCoeff d (2 * m + 1) * y ^ (4 * m + 2)) +
        (sphericalOmegaCoeff d (2 * (m + 1)) * y ^ (4 * (m + 1)) *
          realPosHorner ((y ^ 2 / 2) ^ 2) (omEvenDensFrom d (m + 1) N) -
        sphericalOmegaCoeff d (2 * (m + 1) + 1) * y ^ (4 * (m + 1) + 2) *
          realPosHorner ((y ^ 2 / 2) ^ 2) (omOddDensFrom d (m + 1) N)) := by
      rw [← hstepE, ← hstepO]
      ring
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
    rw [hsum_shift]
    ring

/-- Exact algebraic identity expressing `sphericalOmegaSeries d (2 * N + 2) y` as the
even/odd positive Horner splitting (`z = y² / 2`) for any dimension `d ≥ 1`. -/
theorem evenOddHorner_eq_sphericalOmegaSeries (d N : Nat) (hd : 1 ≤ d) (y : ℝ) :
    realPosHorner ((y ^ 2 / 2) ^ 2) (omEvenDensFrom d 0 N) -
        ((y ^ 2 / 2) / (d : ℝ)) * realPosHorner ((y ^ 2 / 2) ^ 2) (omOddDensFrom d 0 N) =
      sphericalOmegaSeries d (2 * N + 2) y := by
  have h := evenOddHornerFrom_eq_sum d hd y N 0
  simp only [Nat.mul_zero, zero_add, pow_zero] at h
  have hc0 : sphericalOmegaCoeff d 0 = 1 := by simp [sphericalOmegaCoeff]
  have hc1 : sphericalOmegaCoeff d 1 = 1 / (2 * (d : ℝ)) := by
    simp [sphericalOmegaCoeff]
  rw [hc0, hc1, one_mul] at h
  have hl :
      realPosHorner ((y ^ 2 / 2) ^ 2) (omEvenDensFrom d 0 N) -
          ((y ^ 2 / 2) / (d : ℝ)) * realPosHorner ((y ^ 2 / 2) ^ 2) (omOddDensFrom d 0 N) =
        realPosHorner ((y ^ 2 / 2) ^ 2) (omEvenDensFrom d 0 N) -
          (1 / (2 * (d : ℝ))) * y ^ 2 * realPosHorner ((y ^ 2 / 2) ^ 2) (omOddDensFrom d 0 N) := by
    ring
  rw [hl]
  simpa [one_mul, sphericalOmegaSeries] using h

/-- Nonnegativity of `sphericalOmegaCoeff d k` for all `d, k : ℕ`. -/
theorem sphericalOmegaCoeff_nonneg (d : Nat) : ∀ k : Nat, 0 ≤ sphericalOmegaCoeff d k
  | 0 => by simp [sphericalOmegaCoeff]
  | k + 1 => by
    simp only [sphericalOmegaCoeff]
    exact div_nonneg (sphericalOmegaCoeff_nonneg d k) (by positivity)

/-- Antitonicity of `sphericalOmegaCoeff d k` in the dimension `d ≥ 1`. -/
theorem sphericalOmegaCoeff_anti {d1 d2 : Nat} (hd1 : 1 ≤ d1) (h12 : d1 ≤ d2) :
    ∀ k : Nat, sphericalOmegaCoeff d2 k ≤ sphericalOmegaCoeff d1 k
  | 0 => by simp [sphericalOmegaCoeff]
  | k + 1 => by
    simp only [sphericalOmegaCoeff]
    have ih := sphericalOmegaCoeff_anti hd1 h12 k
    have hden1 : (0 : ℝ) < ((2 * k + 2 : Nat) : ℝ) * ((2 * k + d1 : Nat) : ℝ) := by
      have : 1 ≤ 2 * k + d1 := by omega
      positivity
    have hden_le :
        ((2 * k + 2 : Nat) : ℝ) * ((2 * k + d1 : Nat) : ℝ) ≤
          ((2 * k + 2 : Nat) : ℝ) * ((2 * k + d2 : Nat) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : 2 * k + d1 ≤ 2 * k + d2))
        (by positivity)
    exact div_le_div₀ (sphericalOmegaCoeff_nonneg d1 k) ih hden1 hden_le

/-- Closed-form factorial identity `sphericalOmegaCoeff 1 k = 1 / (2k)!` (cosine Taylor series). -/
theorem sphericalOmegaCoeff_1_eq :
    ∀ k : Nat, sphericalOmegaCoeff 1 k = 1 / (((2 * k).factorial : Nat) : ℝ)
  | 0 => by simp [sphericalOmegaCoeff]
  | k + 1 => by
    rw [sphericalOmegaCoeff, sphericalOmegaCoeff_1_eq k]
    have hfac : (2 * (k + 1)).factorial = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
      have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]
    rw [hfac, Nat.cast_mul, Nat.cast_mul]
    field_simp

/-- Closed-form factorial identity `sphericalOmegaCoeff 3 k = 1 / (2k + 1)!` (`sin y / y` series). -/
theorem sphericalOmegaCoeff_3_eq :
    ∀ k : Nat, sphericalOmegaCoeff 3 k = 1 / (((2 * k + 1).factorial : Nat) : ℝ)
  | 0 => by simp [sphericalOmegaCoeff]
  | k + 1 => by
    rw [sphericalOmegaCoeff, sphericalOmegaCoeff_3_eq k]
    have hfac : (2 * (k + 1) + 1).factorial =
        (2 * k + 3) * ((2 * k + 2) * (2 * k + 1).factorial) := by
      have : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]
    rw [hfac, Nat.cast_mul, Nat.cast_mul]
    have h23 : ((2 * k + 2 : Nat) : ℝ) * ((2 * k + 3 : Nat) : ℝ) =
        ((2 * k + 3 : Nat) : ℝ) * ((2 * k + 2 : Nat) : ℝ) := by ring
    rw [h23]
    field_simp

/-- Parameterized real-analytic error envelope for `evalPosHorner` on `[0, ζMax]`. -/
def errPosHorner (ζMax hwErr : ℝ) : List Nat → ℝ
  | [] => 0
  | d :: ds => 1 + (hwErr / (d : ℝ)) * realPosHorner ζMax ds + (ζMax / (d : ℝ)) * errPosHorner ζMax hwErr ds

theorem errPosHorner_nonneg {ζMax hwErr : ℝ} (hζMax : 0 ≤ ζMax) (hErr : 0 ≤ hwErr) :
    ∀ ds : List Nat, 0 ≤ errPosHorner ζMax hwErr ds
  | [] => by simp [errPosHorner]
  | d :: ds => by
    simp only [errPosHorner]
    have h1 : 0 ≤ realPosHorner ζMax ds := realPosHorner_nonneg hζMax ds
    have h2 : 0 ≤ errPosHorner ζMax hwErr ds := errPosHorner_nonneg hζMax hErr ds
    positivity

theorem realPosHorner_le_rphUbNat (ζMax : Nat) :
    ∀ ds : List Nat, (∀ d ∈ ds, 1 ≤ d) → realPosHorner (ζMax : ℝ) ds ≤ (rphUbNat ζMax ds : ℝ)
  | [], _ => by simp [realPosHorner, rphUbNat]
  | d :: ds, hds => by
    have hd1 : 1 ≤ d := hds d (by simp)
    have ih := realPosHorner_le_rphUbNat ζMax ds (fun d' hd' => hds d' (List.mem_cons_of_mem d hd'))
    simp only [realPosHorner, rphUbNat, nat_add_def, nat_mul_def, Nat.cast_add, Nat.cast_one]
    refine add_le_add le_rfl ?_
    calc ((ζMax : ℝ) / (d : ℝ)) * realPosHorner (ζMax : ℝ) ds
      _ ≤ ((ζMax : ℝ) / (d : ℝ)) * (rphUbNat ζMax ds : ℝ) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((ζMax * rphUbNat ζMax ds : Nat) : ℝ) / (d : ℝ) := by push_cast; ring
      _ ≤ (cdivNat (ζMax * rphUbNat ζMax ds) d : ℝ) := div_le_cdivNat _ d hd1

theorem errPosHorner_le_errUbNat (ζMax hwErr : Nat) :
    ∀ ds : List Nat, (∀ d ∈ ds, 1 ≤ d) →
      errPosHorner (ζMax : ℝ) (hwErr : ℝ) ds ≤ (errUbNat ζMax hwErr ds : ℝ)
  | [], _ => by simp [errPosHorner, errUbNat]
  | d :: ds, hds => by
    have hd1 : 1 ≤ d := hds d (by simp)
    have hrest : ∀ d' ∈ ds, 1 ≤ d' := fun d' hd' => hds d' (List.mem_cons_of_mem d hd')
    have hrph := realPosHorner_le_rphUbNat ζMax ds hrest
    have ih := errPosHorner_le_errUbNat ζMax hwErr ds hrest
    simp only [errPosHorner, errUbNat, nat_add_def, nat_mul_def, Nat.cast_add, Nat.cast_one]
    have h1 : ((hwErr : ℝ) / (d : ℝ)) * realPosHorner (ζMax : ℝ) ds ≤
        ((hwErr : ℝ) * (rphUbNat ζMax ds : ℝ)) / (d : ℝ) := by
      calc ((hwErr : ℝ) / (d : ℝ)) * realPosHorner (ζMax : ℝ) ds
        _ ≤ ((hwErr : ℝ) / (d : ℝ)) * (rphUbNat ζMax ds : ℝ) :=
            mul_le_mul_of_nonneg_left hrph (by positivity)
        _ = ((hwErr : ℝ) * (rphUbNat ζMax ds : ℝ)) / (d : ℝ) := by ring
    have h2 : ((ζMax : ℝ) / (d : ℝ)) * errPosHorner (ζMax : ℝ) (hwErr : ℝ) ds ≤
        ((ζMax : ℝ) * (errUbNat ζMax hwErr ds : ℝ)) / (d : ℝ) := by
      calc ((ζMax : ℝ) / (d : ℝ)) * errPosHorner (ζMax : ℝ) (hwErr : ℝ) ds
        _ ≤ ((ζMax : ℝ) / (d : ℝ)) * (errUbNat ζMax hwErr ds : ℝ) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ((ζMax : ℝ) * (errUbNat ζMax hwErr ds : ℝ)) / (d : ℝ) := by ring
    have h3 : ((hwErr : ℝ) * (rphUbNat ζMax ds : ℝ)) / (d : ℝ) +
          ((ζMax : ℝ) * (errUbNat ζMax hwErr ds : ℝ)) / (d : ℝ) ≤
        (cdivNat (hwErr * rphUbNat ζMax ds + ζMax * errUbNat ζMax hwErr ds) d : ℝ) := by
      rw [← add_div]
      have hcast : (hwErr : ℝ) * (rphUbNat ζMax ds : ℝ) +
            (ζMax : ℝ) * (errUbNat ζMax hwErr ds : ℝ) =
          ((hwErr * rphUbNat ζMax ds + ζMax * errUbNat ζMax hwErr ds : Nat) : ℝ) := by
        push_cast; ring
      rw [hcast]
      exact div_le_cdivNat _ d hd1
    linarith

/-- Soundness of `evalPosHorner` at scale `B_SER = 2^136` for general `0 ≤ ζ ≤ ζMax` and
`0 ≤ B_SER * ζ - w ≤ hwErr`. -/
theorem evalPosHorner_sound {w : Nat} {ζ ζMax hwErr : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ ζMax) (hErr0 : 0 ≤ hwErr)
    (hw_hi : (w : ℝ) ≤ (B_SER : ℝ) * ζ) (hw_lo : (B_SER : ℝ) * ζ - (w : ℝ) ≤ hwErr) :
    ∀ ds : List Nat, (∀ d ∈ ds, 1 ≤ d) →
      (evalPosHorner w ds : ℝ) ≤ (B_SER : ℝ) * realPosHorner ζ ds ∧
      (B_SER : ℝ) * realPosHorner ζ ds - (evalPosHorner w ds : ℝ) ≤ errPosHorner ζMax hwErr ds
  | [], _ => by
    simp [evalPosHorner, realPosHorner, errPosHorner]
  | d :: ds, hds => by
    have hd1 : 1 ≤ d := hds d (by simp)
    have hds_rest : ∀ d' ∈ ds, 1 ≤ d' := fun d' hd' => hds d' (List.mem_cons_of_mem d hd')
    rcases evalPosHorner_sound hζ0 hζ hErr0 hw_hi hw_lo ds hds_rest with ⟨hacc_hi, hacc_lo⟩
    generalize hacc_eq : evalPosHorner w ds = acc at hacc_hi hacc_lo
    simp only [evalPosHorner, nat_add_def, nat_div_def, nat_mul_def, hacc_eq,
      realPosHorner, errPosHorner, Nat.cast_add]
    have hBS_pos : (0 : ℝ) < (B_SER : ℝ) := by unfold B_SER; positivity
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hd1)
    have hdBS_pos : (0 : ℝ) < (d : ℝ) * (B_SER : ℝ) := mul_pos hd_pos hBS_pos
    have hdBS_nat : 1 ≤ d * B_SER := by unfold B_SER; omega
    have hdiv := nat_div_sub_le_one (w * acc) (d * B_SER) hdBS_nat
    simp only [Nat.cast_mul] at hdiv
    have hR_nn : 0 ≤ realPosHorner ζ ds := realPosHorner_nonneg hζ0 ds
    have hR_le : realPosHorner ζ ds ≤ realPosHorner ζMax ds := realPosHorner_mono hζ0 hζ ds
    have hacc_nn : (0 : ℝ) ≤ (acc : ℝ) := Nat.cast_nonneg acc
    have hprod_hi : (w : ℝ) * (acc : ℝ) ≤ ((B_SER : ℝ) * ζ) * ((B_SER : ℝ) * realPosHorner ζ ds) :=
      mul_le_mul hw_hi hacc_hi hacc_nn (mul_nonneg hBS_pos.le hζ0)
    have hquot_hi : ((w : ℝ) * (acc : ℝ)) / ((d : ℝ) * (B_SER : ℝ)) ≤
        (B_SER : ℝ) * ((ζ / (d : ℝ)) * realPosHorner ζ ds) := by
      calc ((w : ℝ) * (acc : ℝ)) / ((d : ℝ) * (B_SER : ℝ))
        _ ≤ (((B_SER : ℝ) * ζ) * ((B_SER : ℝ) * realPosHorner ζ ds)) / ((d : ℝ) * (B_SER : ℝ)) :=
            div_le_div_of_nonneg_right hprod_hi hdBS_pos.le
        _ = (B_SER : ℝ) * ((ζ / (d : ℝ)) * realPosHorner ζ ds) := by
            field_simp [hBS_pos.ne', hd_pos.ne']
    have hζMax_0 : 0 ≤ ζMax := hζ0.trans hζ
    have hE_nn : 0 ≤ errPosHorner ζMax hwErr ds := errPosHorner_nonneg hζMax_0 hErr0 ds
    have hprod_lo :
        ((B_SER : ℝ) * ζ) * ((B_SER : ℝ) * realPosHorner ζ ds) - (w : ℝ) * (acc : ℝ) ≤
          hwErr * ((B_SER : ℝ) * realPosHorner ζMax ds) +
            ((B_SER : ℝ) * ζMax) * errPosHorner ζMax hwErr ds := by
      have hid :
          ((B_SER : ℝ) * ζ) * ((B_SER : ℝ) * realPosHorner ζ ds) - (w : ℝ) * (acc : ℝ) =
            ((B_SER : ℝ) * ζ - (w : ℝ)) * ((B_SER : ℝ) * realPosHorner ζ ds) +
              (w : ℝ) * ((B_SER : ℝ) * realPosHorner ζ ds - (acc : ℝ)) := by ring
      rw [hid]
      have ht1 : ((B_SER : ℝ) * ζ - (w : ℝ)) * ((B_SER : ℝ) * realPosHorner ζ ds) ≤
          hwErr * ((B_SER : ℝ) * realPosHorner ζMax ds) :=
        mul_le_mul hw_lo (mul_le_mul_of_nonneg_left hR_le hBS_pos.le)
          (mul_nonneg hBS_pos.le hR_nn) hErr0
      have hw_max : (w : ℝ) ≤ (B_SER : ℝ) * ζMax :=
        hw_hi.trans (mul_le_mul_of_nonneg_left hζ hBS_pos.le)
      have ht2 : (w : ℝ) * ((B_SER : ℝ) * realPosHorner ζ ds - (acc : ℝ)) ≤
          ((B_SER : ℝ) * ζMax) * errPosHorner ζMax hwErr ds :=
        mul_le_mul hw_max hacc_lo (by linarith) (by positivity)
      linarith
    have hquot_lo :
        (B_SER : ℝ) * ((ζ / (d : ℝ)) * realPosHorner ζ ds) -
          ((w : ℝ) * (acc : ℝ)) / ((d : ℝ) * (B_SER : ℝ)) ≤
          (hwErr / (d : ℝ)) * realPosHorner ζMax ds + (ζMax / (d : ℝ)) * errPosHorner ζMax hwErr ds := by
      have hrew :
          (B_SER : ℝ) * ((ζ / (d : ℝ)) * realPosHorner ζ ds) -
            ((w : ℝ) * (acc : ℝ)) / ((d : ℝ) * (B_SER : ℝ)) =
          (((B_SER : ℝ) * ζ) * ((B_SER : ℝ) * realPosHorner ζ ds) - (w : ℝ) * (acc : ℝ)) /
            ((d : ℝ) * (B_SER : ℝ)) := by
        field_simp [hBS_pos.ne', hd_pos.ne']
      rw [hrew]
      calc (((B_SER : ℝ) * ζ) * ((B_SER : ℝ) * realPosHorner ζ ds) - (w : ℝ) * (acc : ℝ)) /
              ((d : ℝ) * (B_SER : ℝ))
        _ ≤ (hwErr * ((B_SER : ℝ) * realPosHorner ζMax ds) +
              ((B_SER : ℝ) * ζMax) * errPosHorner ζMax hwErr ds) / ((d : ℝ) * (B_SER : ℝ)) :=
            div_le_div_of_nonneg_right hprod_lo hdBS_pos.le
        _ = (hwErr / (d : ℝ)) * realPosHorner ζMax ds +
              (ζMax / (d : ℝ)) * errPosHorner ζMax hwErr ds := by
            field_simp [hBS_pos.ne', hd_pos.ne']
    refine ⟨?_, ?_⟩
    · linarith [hdiv.1, hquot_hi]
    · linarith [hdiv.2, hquot_lo]

/-- Soundness of `evalSeriesUW` at scale `B_EVAL = 2^40` for `0 ≤ z ≤ zMax`, `ζ = z² ≤ ζMax`. -/
theorem evalSeriesUW_sound {nuPlus1 u w : Nat} (hnu : 1 ≤ nuPlus1)
    {z zMax ζMax hwErr : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ zMax) (hz2 : z ^ 2 ≤ ζMax) (hErr0 : 0 ≤ hwErr)
    (hu_hi : (u : ℝ) ≤ (B_SER : ℝ) * z) (hu_lo : (B_SER : ℝ) * z - (u : ℝ) ≤ 1)
    (hw_hi : (w : ℝ) ≤ (B_SER : ℝ) * z ^ 2) (hw_lo : (B_SER : ℝ) * z ^ 2 - (w : ℝ) ≤ hwErr)
    (evenDens oddDens : List Nat)
    (heven : ∀ d ∈ evenDens, 1 ≤ d) (hodd : ∀ d ∈ oddDens, 1 ≤ d) :
    |(evalSeriesUW nuPlus1 evenDens oddDens u w).toReal -
      (B_EVAL : ℝ) * (realPosHorner (z ^ 2) evenDens -
        (z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens)| ≤
      1 + (errPosHorner ζMax hwErr evenDens + 1 +
            (realPosHorner ζMax oddDens + zMax * errPosHorner ζMax hwErr oddDens) / (nuPlus1 : ℝ)) /
          (SER_TO_EVAL : ℝ) := by
  have hz2_0 : 0 ≤ z ^ 2 := sq_nonneg z
  have hζMax_0 : 0 ≤ ζMax := hz2_0.trans hz2
  rcases evalPosHorner_sound hz2_0 hz2 hErr0 hw_hi hw_lo evenDens heven with ⟨hev_hi, hev_lo⟩
  rcases evalPosHorner_sound hz2_0 hz2 hErr0 hw_hi hw_lo oddDens hodd with ⟨hod0_hi, hod0_lo⟩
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
  have hRodd_le : realPosHorner (z ^ 2) oddDens ≤ realPosHorner ζMax oddDens :=
    realPosHorner_mono hz2_0 hz2 oddDens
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
        1 + (realPosHorner ζMax oddDens + zMax * errPosHorner ζMax hwErr oddDens) / (nuPlus1 : ℝ) := by
    have hprod_lo :
        ((B_SER : ℝ) * z) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens) - (u : ℝ) * (od0 : ℝ) ≤
          1 * ((B_SER : ℝ) * realPosHorner ζMax oddDens) +
            ((B_SER : ℝ) * zMax) * errPosHorner ζMax hwErr oddDens := by
      have hid :
          ((B_SER : ℝ) * z) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens) - (u : ℝ) * (od0 : ℝ) =
          ((B_SER : ℝ) * z - (u : ℝ)) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens) +
            (u : ℝ) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens - (od0 : ℝ)) := by ring
      rw [hid]
      have ht1 : ((B_SER : ℝ) * z - (u : ℝ)) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens) ≤
          1 * ((B_SER : ℝ) * realPosHorner ζMax oddDens) :=
        mul_le_mul hu_lo (mul_le_mul_of_nonneg_left hRodd_le hBS_pos.le)
          (mul_nonneg hBS_pos.le hRodd_nn) zero_le_one
      have hu_max : (u : ℝ) ≤ (B_SER : ℝ) * zMax :=
        hu_hi.trans (mul_le_mul_of_nonneg_left hz hBS_pos.le)
      have ht2 : (u : ℝ) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens - (od0 : ℝ)) ≤
          ((B_SER : ℝ) * zMax) * errPosHorner ζMax hwErr oddDens :=
        mul_le_mul hu_max hod0_lo (sub_nonneg.mpr hod0_hi)
          (mul_nonneg hBS_pos.le (hz0.trans hz))
      linarith
    have hq_lo :
        (B_SER : ℝ) * ((z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens) -
          ((u : ℝ) * (od0 : ℝ)) / ((nuPlus1 : ℝ) * (B_SER : ℝ)) ≤
        (realPosHorner ζMax oddDens + zMax * errPosHorner ζMax hwErr oddDens) / (nuPlus1 : ℝ) := by
      have hrew :
          (B_SER : ℝ) * ((z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens) -
            ((u : ℝ) * (od0 : ℝ)) / ((nuPlus1 : ℝ) * (B_SER : ℝ)) =
          (((B_SER : ℝ) * z) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens) - (u : ℝ) * (od0 : ℝ)) /
            ((nuPlus1 : ℝ) * (B_SER : ℝ)) := by
        field_simp [hBS_pos.ne', hnu_pos.ne']
      rw [hrew]
      calc (((B_SER : ℝ) * z) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens) - (u : ℝ) * (od0 : ℝ)) /
              ((nuPlus1 : ℝ) * (B_SER : ℝ))
        _ ≤ (1 * ((B_SER : ℝ) * realPosHorner ζMax oddDens) +
              ((B_SER : ℝ) * zMax) * errPosHorner ζMax hwErr oddDens) / ((nuPlus1 : ℝ) * (B_SER : ℝ)) :=
            div_le_div_of_nonneg_right hprod_lo hnuBS_pos.le
        _ = (realPosHorner ζMax oddDens + zMax * errPosHorner ζMax hwErr oddDens) / (nuPlus1 : ℝ) := by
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
  have hzMax_0 : 0 ≤ zMax := hz0.trans hz
  have hdiff_err :
      |((ev : ℝ) - (od : ℝ)) / (SER_TO_EVAL : ℝ) -
        (B_EVAL : ℝ) * (realPosHorner (z ^ 2) evenDens -
          (z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens)| ≤
      (errPosHorner ζMax hwErr evenDens + 1 +
        (realPosHorner ζMax oddDens + zMax * errPosHorner ζMax hwErr oddDens) / (nuPlus1 : ℝ)) /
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
    have hE1 : 0 ≤ errPosHorner ζMax hwErr evenDens := errPosHorner_nonneg hζMax_0 hErr0 evenDens
    have hE2 : 0 ≤ (realPosHorner ζMax oddDens + zMax * errPosHorner ζMax hwErr oddDens) / (nuPlus1 : ℝ) := by
      have h1 := realPosHorner_nonneg hζMax_0 oddDens
      have h2 := errPosHorner_nonneg hζMax_0 hErr0 oddDens
      positivity
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  exact (abs_sub_le _ _ _).trans (add_le_add hres_div hdiff_err)

/-! ### 2. Identities Connecting `sphericalOmega` to `besselJ 0`, `omega4`, `besselJ 2` -/

private theorem sphericalOmega_even_eq_of_series {n : ℕ} {f : ℝ → ℝ}
    (h1 : ∀ M x, |sphericalOmega (2 * n + 2) x -
      ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * n.factorial * (x ^ 2 / 4) ^ m /
        ((m.factorial : ℝ) * ((m + n).factorial : ℝ))| ≤
      n.factorial * (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + n).factorial : ℝ)))
    (h2 : ∀ M x, |f x -
      ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * n.factorial * (x ^ 2 / 4) ^ m /
        ((m.factorial : ℝ) * ((m + n).factorial : ℝ))| ≤
      n.factorial * (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + n).factorial : ℝ)))
    (x : ℝ) : sphericalOmega (2 * n + 2) x = f x := by
  have hdiff : ∀ M : ℕ, |sphericalOmega (2 * n + 2) x - f x| ≤
      2 * (n.factorial * (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + n).factorial : ℝ))) := fun M => by
    calc |sphericalOmega (2 * n + 2) x - f x|
      _ ≤ |sphericalOmega (2 * n + 2) x -
            ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * n.factorial * (x ^ 2 / 4) ^ m /
              ((m.factorial : ℝ) * ((m + n).factorial : ℝ))| +
          |f x -
            ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * n.factorial * (x ^ 2 / 4) ^ m /
              ((m.factorial : ℝ) * ((m + n).factorial : ℝ))| := by
          rw [abs_sub_comm (f x)]
          exact abs_sub_le _ _ _
      _ ≤ _ := by linarith [h1 M x, h2 M x]
  have htend : Filter.Tendsto (fun M : ℕ =>
      2 * (n.factorial * (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + n).factorial : ℝ))))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun M : ℕ => (x ^ 2 / 4) ^ M / (M.factorial : ℝ)) Filter.atTop (nhds 0) :=
      (Real.summable_pow_div_factorial (x ^ 2 / 4)).tendsto_atTop_zero
    have hdom : ∀ M : ℕ,
        2 * (n.factorial * (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + n).factorial : ℝ))) ≤
        (2 * (n.factorial : ℝ)) * ((x ^ 2 / 4) ^ M / (M.factorial : ℝ)) := fun M => by
      have hfac1 : (1 : ℝ) ≤ ((M + n).factorial : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (M + n))
      have hnn : 0 ≤ (x ^ 2 / 4) ^ M / (M.factorial : ℝ) := by positivity
      calc 2 * (n.factorial * (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + n).factorial : ℝ)))
        _ = (2 * (n.factorial : ℝ)) * (((x ^ 2 / 4) ^ M / (M.factorial : ℝ)) / ((M + n).factorial : ℝ)) := by
            ring
        _ ≤ (2 * (n.factorial : ℝ)) * ((x ^ 2 / 4) ^ M / (M.factorial : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (div_le_self hnn hfac1) (by positivity)
    have hlim : Filter.Tendsto (fun M : ℕ =>
        (2 * (n.factorial : ℝ)) * ((x ^ 2 / 4) ^ M / (M.factorial : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using h0.const_mul (2 * (n.factorial : ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun M => by positivity) hdom
  have hle0 : |sphericalOmega (2 * n + 2) x - f x| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend hdiff
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

private theorem sphericalOmega_two_eq_besselJ_zero (x : ℝ) :
    sphericalOmega 2 x = besselJ 0 x := by
  refine sphericalOmega_even_eq_of_series (n := 0) (abs_sphericalOmega_sub_even_series_le 0) ?_ x
  intro M y
  have h := abs_besselJ_zero_sub_series_le M y
  simpa [besselJ0Series, Nat.factorial_zero, Nat.cast_one, one_mul, add_zero, sq] using h

private theorem sphericalOmega_four_eq_omega4 (x : ℝ) :
    sphericalOmega 4 x = omega4 x := by
  refine sphericalOmega_even_eq_of_series (n := 1) (abs_sphericalOmega_sub_even_series_le 1) ?_ x
  intro M y
  simpa [omega4Series, Nat.factorial_one, Nat.cast_one, one_mul] using
    abs_omega4_sub_series_le M y

private theorem sphericalOmega_six_eq_eight_besselJ_two_div {x : ℝ} (hx : x ≠ 0) :
    sphericalOmega 6 x = 8 * besselJ 2 x / x ^ 2 := by
  have hrec := sq_mul_sphericalOmega_add_two (d := 4) (by omega) x
  rw [sphericalOmega_four_eq_omega4, sphericalOmega_two_eq_besselJ_zero] at hrec
  have hb2 : besselJ 2 x = omega4 x - besselJ 0 x := by
    linarith [omega4_eq_besselJ_zero_add_two x]
  rw [hb2, eq_div_iff (pow_ne_zero 2 hx)]
  calc sphericalOmega 6 x * x ^ 2
    _ = x ^ 2 * sphericalOmega 6 x := mul_comm _ _
    _ = (4 : ℝ) * ((4 - 2 : ℕ) : ℝ) * (omega4 x - besselJ 0 x) := hrec
    _ = 8 * (omega4 x - besselJ 0 x) := by norm_num

/-! ### 3. Inverse Powers, Hankel WKB (`M = 3`), and Arbitrary-Dimension Recurrence -/

theorem inv_powers_sound {n dy : Nat} (hdy : 1 ≤ dy) (h40 : 40 * dy ≤ n) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let invY : Nat := (B_EVAL * dy) / n
    let invY2 : Nat := (invY * invY) / B_EVAL
    let invY3 : Nat := (invY2 * invY) / B_EVAL
    let invY4 : Nat := (invY2 * invY2) / B_EVAL
    let invY5 : Nat := (invY4 * invY) / B_EVAL
    let invSqrtY : Nat := Nat.sqrt (((B_EVAL * B_EVAL) * dy) / n)
    40 ≤ y ∧ 16 ≤ y ∧ 4 ≤ Real.sqrt y ∧
    (invY : ℝ) ≤ (B_EVAL : ℝ) / y ∧ (B_EVAL : ℝ) / y - (invY : ℝ) ≤ 1 ∧ (invY : ℝ) ≤ (B_EVAL : ℝ) / 16 ∧
    (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2 ∧ (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2 ∧ (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 256 ∧
    (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 1600 ∧
    (invY3 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 3 ∧ (B_EVAL : ℝ) / y ^ 3 - (invY3 : ℝ) ≤ 2 ∧
    (invY4 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 4 ∧ (B_EVAL : ℝ) / y ^ 4 - (invY4 : ℝ) ≤ 2 ∧
    (invY5 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 5 ∧ (B_EVAL : ℝ) / y ^ 5 - (invY5 : ℝ) ≤ 2 ∧
    (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / Real.sqrt y ∧
    (B_EVAL : ℝ) / Real.sqrt y - (invSqrtY : ℝ) ≤ 1 ∧
    (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / 4 := by
  dsimp only
  have hn1 : 1 ≤ n := by omega
  have hdy_pos : (0 : ℝ) < (dy : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hdy)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn1)
  have hy40 : 40 ≤ (n : ℝ) / (dy : ℝ) := by
    rw [le_div_iff₀ hdy_pos]; exact_mod_cast h40
  have hy16 : 16 ≤ (n : ℝ) / (dy : ℝ) := by linarith
  have hd1 := nat_div_sub_le_one (B_EVAL * dy) n hn1
  have hid1 : ((B_EVAL * dy : Nat) : ℝ) / (n : ℝ) = (B_EVAL : ℝ) / ((n : ℝ) / (dy : ℝ)) := by
    push_cast; field_simp [hdy_pos.ne', hn_pos.ne']
  rw [hid1] at hd1
  have hd_sq := nat_div_sub_le_one ((B_EVAL * B_EVAL) * dy) n hn1
  have hy_pos0 : 0 < (n : ℝ) / (dy : ℝ) := lt_of_lt_of_le (by norm_num) hy16
  have hid_sq : ((((B_EVAL * B_EVAL) * dy : Nat) : ℝ) / (n : ℝ)) =
      ((B_EVAL : ℝ) / Real.sqrt ((n : ℝ) / (dy : ℝ))) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hy_pos0.le]
    push_cast; field_simp [hdy_pos.ne', hn_pos.ne']
  rw [hid_sq] at hd_sq
  generalize hy_eq : (n : ℝ) / (dy : ℝ) = y at hy40 hy16 hy_pos0 hd1 hd_sq ⊢
  generalize hiy1_eq : (B_EVAL * dy) / n = invY at hd1 ⊢
  generalize hmsq_eq : ((B_EVAL * B_EVAL) * dy) / n = M_sq at hd_sq ⊢
  have hsq4 : 4 ≤ Real.sqrt y := by
    calc (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt y := Real.sqrt_le_sqrt (by linarith)
  have hsq_pos : 0 < Real.sqrt y := lt_of_lt_of_le (by norm_num) hsq4
  have hBLO_nat : 1 ≤ B_EVAL := by unfold B_EVAL; omega
  have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  have hiy_hi : (invY : ℝ) ≤ (B_EVAL : ℝ) / y := sub_nonneg.mp hd1.1
  have hiy_lo : (B_EVAL : ℝ) / y - (invY : ℝ) ≤ 1 := hd1.2
  have hBy_16 : (B_EVAL : ℝ) / y ≤ (B_EVAL : ℝ) / 16 :=
    div_le_div_of_nonneg_left hBLO_pos.le (by norm_num) hy16
  have hiy_16 : (invY : ℝ) ≤ (B_EVAL : ℝ) / 16 := hiy_hi.trans hBy_16
  have hd2 := nat_div_sub_le_one (invY * invY) B_EVAL hBLO_nat
  generalize hiy2_eq : (invY * invY) / B_EVAL = invY2 at hd2 ⊢
  simp only [Nat.cast_mul] at hd2
  have hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2 := by
    have hmul : (invY : ℝ) * (invY : ℝ) ≤ ((B_EVAL : ℝ) / y) * ((B_EVAL : ℝ) / y) :=
      mul_le_mul hiy_hi hiy_hi (Nat.cast_nonneg _) (div_nonneg hBLO_pos.le hy_pos0.le)
    have hq : ((invY : ℝ) * (invY : ℝ)) / (B_EVAL : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2 := by
      calc ((invY : ℝ) * (invY : ℝ)) / (B_EVAL : ℝ)
        _ ≤ (((B_EVAL : ℝ) / y) * ((B_EVAL : ℝ) / y)) / (B_EVAL : ℝ) :=
            div_le_div_of_nonneg_right hmul hBLO_pos.le
        _ = (B_EVAL : ℝ) / y ^ 2 := by field_simp [hBLO_pos.ne', hy_pos0.ne']
    linarith [sub_nonneg.mp hd2.1, hq]
  have hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2 := by
    have hq : (B_EVAL : ℝ) / y ^ 2 - ((invY : ℝ) * (invY : ℝ)) / (B_EVAL : ℝ) ≤ 1 := by
      have hrew : (B_EVAL : ℝ) / y ^ 2 - ((invY : ℝ) * (invY : ℝ)) / (B_EVAL : ℝ) =
          (((B_EVAL : ℝ) / y - (invY : ℝ)) * ((B_EVAL : ℝ) / y + (invY : ℝ))) / (B_EVAL : ℝ) := by
        field_simp [hBLO_pos.ne', hy_pos0.ne']; ring
      rw [hrew, div_le_iff₀ hBLO_pos]
      nlinarith [hd1.1, hd1.2]
    linarith [hd2.2, hq]
  have hy2_ge : (256 : ℝ) ≤ y ^ 2 := by
    calc (256 : ℝ) = 16 ^ 2 := by norm_num
      _ ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy16 2
  have hBy2_256 : (B_EVAL : ℝ) / y ^ 2 ≤ (B_EVAL : ℝ) / 256 :=
    div_le_div_of_nonneg_left hBLO_pos.le (by norm_num) hy2_ge
  have hiy2_256 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 256 := hiy2_hi.trans hBy2_256
  have hd3 := nat_div_sub_le_one (invY2 * invY) B_EVAL hBLO_nat
  generalize hiy3_eq : (invY2 * invY) / B_EVAL = invY3 at hd3 ⊢
  simp only [Nat.cast_mul] at hd3
  have hiy3_hi : (invY3 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 3 := by
    have hmul : (invY2 : ℝ) * (invY : ℝ) ≤ ((B_EVAL : ℝ) / y ^ 2) * ((B_EVAL : ℝ) / y) :=
      mul_le_mul hiy2_hi hiy_hi (Nat.cast_nonneg _) (by positivity)
    have hq : ((invY2 : ℝ) * (invY : ℝ)) / (B_EVAL : ℝ) ≤ (B_EVAL : ℝ) / y ^ 3 := by
      calc ((invY2 : ℝ) * (invY : ℝ)) / (B_EVAL : ℝ)
        _ ≤ (((B_EVAL : ℝ) / y ^ 2) * ((B_EVAL : ℝ) / y)) / (B_EVAL : ℝ) :=
            div_le_div_of_nonneg_right hmul hBLO_pos.le
        _ = (B_EVAL : ℝ) / y ^ 3 := by field_simp [hBLO_pos.ne', hy_pos0.ne']
    linarith [hd3.1, hq]
  have hiy3_lo : (B_EVAL : ℝ) / y ^ 3 - (invY3 : ℝ) ≤ 2 := by
    have hq : (B_EVAL : ℝ) / y ^ 3 - ((invY2 : ℝ) * (invY : ℝ)) / (B_EVAL : ℝ) ≤ 1 := by
      have hrew : (B_EVAL : ℝ) / y ^ 3 - ((invY2 : ℝ) * (invY : ℝ)) / (B_EVAL : ℝ) =
          (((B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ)) * ((B_EVAL : ℝ) / y) +
            (invY2 : ℝ) * ((B_EVAL : ℝ) / y - (invY : ℝ))) / (B_EVAL : ℝ) := by
        field_simp [hBLO_pos.ne', hy_pos0.ne']; ring
      rw [hrew, div_le_iff₀ hBLO_pos]
      have ht1 : ((B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ)) * ((B_EVAL : ℝ) / y) ≤ 2 * ((B_EVAL : ℝ) / 16) :=
        mul_le_mul hiy2_lo hBy_16 (by positivity) (by norm_num)
      have ht2 : (invY2 : ℝ) * ((B_EVAL : ℝ) / y - (invY : ℝ)) ≤ ((B_EVAL : ℝ) / 256) * 1 :=
        mul_le_mul hiy2_256 hiy_lo (by linarith) (by positivity)
      linarith
    linarith [hd3.2, hq]
  have hy3_ge : (4096 : ℝ) ≤ y ^ 3 := by
    calc (4096 : ℝ) = 16 ^ 3 := by norm_num
      _ ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) hy16 3
  have hBy3_4096 : (B_EVAL : ℝ) / y ^ 3 ≤ (B_EVAL : ℝ) / 4096 :=
    div_le_div_of_nonneg_left hBLO_pos.le (by norm_num) hy3_ge
  have hd4 := nat_div_sub_le_one (invY2 * invY2) B_EVAL hBLO_nat
  generalize hiy4_eq : (invY2 * invY2) / B_EVAL = invY4 at hd4 ⊢
  simp only [Nat.cast_mul] at hd4
  have hiy4_hi : (invY4 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 4 := by
    have hmul : (invY2 : ℝ) * (invY2 : ℝ) ≤ ((B_EVAL : ℝ) / y ^ 2) * ((B_EVAL : ℝ) / y ^ 2) :=
      mul_le_mul hiy2_hi hiy2_hi (Nat.cast_nonneg _) (by positivity)
    have hq : ((invY2 : ℝ) * (invY2 : ℝ)) / (B_EVAL : ℝ) ≤ (B_EVAL : ℝ) / y ^ 4 := by
      calc ((invY2 : ℝ) * (invY2 : ℝ)) / (B_EVAL : ℝ)
        _ ≤ (((B_EVAL : ℝ) / y ^ 2) * ((B_EVAL : ℝ) / y ^ 2)) / (B_EVAL : ℝ) :=
            div_le_div_of_nonneg_right hmul hBLO_pos.le
        _ = (B_EVAL : ℝ) / y ^ 4 := by field_simp [hBLO_pos.ne', hy_pos0.ne']
    linarith [hd4.1, hq]
  have hiy4_lo : (B_EVAL : ℝ) / y ^ 4 - (invY4 : ℝ) ≤ 2 := by
    have hq : (B_EVAL : ℝ) / y ^ 4 - ((invY2 : ℝ) * (invY2 : ℝ)) / (B_EVAL : ℝ) ≤ 1 := by
      have hrew : (B_EVAL : ℝ) / y ^ 4 - ((invY2 : ℝ) * (invY2 : ℝ)) / (B_EVAL : ℝ) =
          (((B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ)) * ((B_EVAL : ℝ) / y ^ 2 + (invY2 : ℝ))) /
            (B_EVAL : ℝ) := by
        field_simp [hBLO_pos.ne', hy_pos0.ne']; ring
      rw [hrew, div_le_iff₀ hBLO_pos]
      have hsum : (B_EVAL : ℝ) / y ^ 2 + (invY2 : ℝ) ≤ 2 * ((B_EVAL : ℝ) / 256) := by linarith
      have ht : ((B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ)) * ((B_EVAL : ℝ) / y ^ 2 + (invY2 : ℝ)) ≤
          2 * (2 * ((B_EVAL : ℝ) / 256)) :=
        mul_le_mul hiy2_lo hsum (by positivity) (by norm_num)
      linarith
    linarith [hd4.2, hq]
  have hy4_ge : (65536 : ℝ) ≤ y ^ 4 := by
    calc (65536 : ℝ) = 16 ^ 4 := by norm_num
      _ ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy16 4
  have hBy4_65536 : (B_EVAL : ℝ) / y ^ 4 ≤ (B_EVAL : ℝ) / 65536 :=
    div_le_div_of_nonneg_left hBLO_pos.le (by norm_num) hy4_ge
  have hiy4_65536 : (invY4 : ℝ) ≤ (B_EVAL : ℝ) / 65536 := hiy4_hi.trans hBy4_65536
  have hd5 := nat_div_sub_le_one (invY4 * invY) B_EVAL hBLO_nat
  generalize hiy5_eq : (invY4 * invY) / B_EVAL = invY5 at hd5 ⊢
  simp only [Nat.cast_mul] at hd5
  have hiy5_hi : (invY5 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 5 := by
    have hmul : (invY4 : ℝ) * (invY : ℝ) ≤ ((B_EVAL : ℝ) / y ^ 4) * ((B_EVAL : ℝ) / y) :=
      mul_le_mul hiy4_hi hiy_hi (Nat.cast_nonneg _) (by positivity)
    have hq : ((invY4 : ℝ) * (invY : ℝ)) / (B_EVAL : ℝ) ≤ (B_EVAL : ℝ) / y ^ 5 := by
      calc ((invY4 : ℝ) * (invY : ℝ)) / (B_EVAL : ℝ)
        _ ≤ (((B_EVAL : ℝ) / y ^ 4) * ((B_EVAL : ℝ) / y)) / (B_EVAL : ℝ) :=
            div_le_div_of_nonneg_right hmul hBLO_pos.le
        _ = (B_EVAL : ℝ) / y ^ 5 := by field_simp [hBLO_pos.ne', hy_pos0.ne']
    linarith [hd5.1, hq]
  have hiy5_lo : (B_EVAL : ℝ) / y ^ 5 - (invY5 : ℝ) ≤ 2 := by
    have hq : (B_EVAL : ℝ) / y ^ 5 - ((invY4 : ℝ) * (invY : ℝ)) / (B_EVAL : ℝ) ≤ 1 := by
      have hrew : (B_EVAL : ℝ) / y ^ 5 - ((invY4 : ℝ) * (invY : ℝ)) / (B_EVAL : ℝ) =
          (((B_EVAL : ℝ) / y ^ 4 - (invY4 : ℝ)) * ((B_EVAL : ℝ) / y) +
            (invY4 : ℝ) * ((B_EVAL : ℝ) / y - (invY : ℝ))) / (B_EVAL : ℝ) := by
        field_simp [hBLO_pos.ne', hy_pos0.ne']; ring
      rw [hrew, div_le_iff₀ hBLO_pos]
      have ht1 : ((B_EVAL : ℝ) / y ^ 4 - (invY4 : ℝ)) * ((B_EVAL : ℝ) / y) ≤ 2 * ((B_EVAL : ℝ) / 16) :=
        mul_le_mul hiy4_lo hBy_16 (by positivity) (by norm_num)
      have ht2 : (invY4 : ℝ) * ((B_EVAL : ℝ) / y - (invY : ℝ)) ≤ ((B_EVAL : ℝ) / 65536) * 1 :=
        mul_le_mul hiy4_65536 hiy_lo (by linarith) (by positivity)
      linarith
    linarith [hd5.2, hq]
  have hisq_le_sq : (Nat.sqrt M_sq : ℝ) ^ 2 ≤ ((B_EVAL : ℝ) / Real.sqrt y) ^ 2 := by
    have hle : Nat.sqrt M_sq * Nat.sqrt M_sq ≤ M_sq := Nat.sqrt_le M_sq
    have hle' : (Nat.sqrt M_sq : ℝ) ^ 2 ≤ (M_sq : ℝ) := by
      have : (Nat.sqrt M_sq : ℝ) ^ 2 = ((Nat.sqrt M_sq * Nat.sqrt M_sq : Nat) : ℝ) := by
        push_cast; ring
      rw [this]; exact_mod_cast hle
    linarith [sub_nonneg.mp hd_sq.1]
  have hisq_hi : (Nat.sqrt M_sq : ℝ) ≤ (B_EVAL : ℝ) / Real.sqrt y := by
    nlinarith only [hisq_le_sq, (by positivity : (0 : ℝ) ≤ (Nat.sqrt M_sq : ℝ)),
      div_nonneg hBLO_pos.le hsq_pos.le]
  have hisq_lo : (B_EVAL : ℝ) / Real.sqrt y - (Nat.sqrt M_sq : ℝ) ≤ 1 := by
    have hlt_nat : M_sq + 1 ≤ (Nat.sqrt M_sq + 1) * (Nat.sqrt M_sq + 1) := Nat.lt_succ_sqrt M_sq
    have hlt_real : (M_sq : ℝ) + 1 ≤ ((Nat.sqrt M_sq : ℝ) + 1) ^ 2 := by
      have : ((Nat.sqrt M_sq : ℝ) + 1) ^ 2 =
          (((Nat.sqrt M_sq + 1) * (Nat.sqrt M_sq + 1) : Nat) : ℝ) := by
        push_cast; ring
      rw [this]
      exact_mod_cast hlt_nat
    have hsq_le : ((B_EVAL : ℝ) / Real.sqrt y) ^ 2 ≤ ((Nat.sqrt M_sq : ℝ) + 1) ^ 2 := by
      linarith only [hd_sq.2, hlt_real]
    have hle1 : (B_EVAL : ℝ) / Real.sqrt y ≤ (Nat.sqrt M_sq : ℝ) + 1 := by
      nlinarith only [hsq_le, div_nonneg hBLO_pos.le hsq_pos.le,
        (by positivity : (0 : ℝ) ≤ (Nat.sqrt M_sq : ℝ))]
    linarith only [hle1]
  have hisq_4 : (Nat.sqrt M_sq : ℝ) ≤ (B_EVAL : ℝ) / 4 :=
    hisq_hi.trans (div_le_div_of_nonneg_left hBLO_pos.le (by norm_num) hsq4)
  have hy2_1600 : (1600 : ℝ) ≤ y ^ 2 := by
    calc (1600 : ℝ) = 40 ^ 2 := by norm_num
      _ ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy40 2
  have hiy2_1600 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 1600 :=
    hiy2_hi.trans (div_le_div_of_nonneg_left hBLO_pos.le (by norm_num) hy2_1600)
  exact ⟨hy40, hy16, hsq4, hiy_hi, hiy_lo, hiy_16, hiy2_hi, hiy2_lo, hiy2_256, hiy2_1600,
    hiy3_hi, hiy3_lo, hiy4_hi, hiy4_lo, hiy5_hi, hiy5_lo, hisq_hi, hisq_lo, hisq_4⟩

theorem hankelPQ_sInt_sound {invY invY2 invY3 invY4 invY5 : Nat} {y : ℝ}
    (hy16 : 16 ≤ y)
    (hiy_hi : (invY : ℝ) ≤ (B_EVAL : ℝ) / y) (hiy_lo : (B_EVAL : ℝ) / y - (invY : ℝ) ≤ 1)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2) (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy3_hi : (invY3 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 3) (hiy3_lo : (B_EVAL : ℝ) / y ^ 3 - (invY3 : ℝ) ≤ 2)
    (hiy4_hi : (invY4 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 4) (hiy4_lo : (B_EVAL : ℝ) / y ^ 4 - (invY4 : ℝ) ≤ 2)
    (hiy5_hi : (invY5 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 5) (hiy5_lo : (B_EVAL : ℝ) / y ^ 5 - (invY5 : ℝ) ≤ 2) :
    |(sAdd (sOfNat (B_EVAL + (15 * invY2) / 128))
           (sNeg (sOfNat ((4725 * invY4) / 32768)))).toReal -
      (B_EVAL : ℝ) * hankelP1 y| ≤ 2 ∧
    |(sAdd (sOfNat ((3 * invY) / 8 + (72765 * invY5) / 262144))
           (sNeg (sOfNat ((105 * invY3) / 1024)))).toReal -
      (B_EVAL : ℝ) * hankelQ1 y| ≤ 3 ∧
    |(sAdd (sOfNat (B_EVAL + (10395 * invY4) / 32768))
           (sNeg (sOfNat ((105 * invY2) / 128)))).toReal -
      (B_EVAL : ℝ) * hankelP2 y| ≤ 3 ∧
    |(sAdd (sOfNat ((15 * invY) / 8 + (315 * invY3) / 1024))
           (sNeg (sOfNat ((135135 * invY5) / 262144)))).toReal -
      (B_EVAL : ℝ) * hankelQ2 y| ≤ 5 ∧
    |hankelP1 y| ≤ 17 / 16 ∧ |hankelQ1 y| ≤ 1 / 32 ∧
    |hankelP2 y| ≤ 17 / 16 ∧ |hankelQ2 y| ≤ 1 / 8 := by
  have hy2 : (256 : ℝ) ≤ y ^ 2 := by
    calc (256 : ℝ) = 16 ^ 2 := by norm_num
      _ ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy16 2
  have hy3 : (4096 : ℝ) ≤ y ^ 3 := by
    calc (4096 : ℝ) = 16 ^ 3 := by norm_num
      _ ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) hy16 3
  have hy4 : (65536 : ℝ) ≤ y ^ 4 := by
    calc (65536 : ℝ) = 16 ^ 4 := by norm_num
      _ ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy16 4
  have hy5 : (1048576 : ℝ) ≤ y ^ 5 := by
    calc (1048576 : ℝ) = 16 ^ 5 := by norm_num
      _ ≤ y ^ 5 := pow_le_pow_left₀ (by norm_num) hy16 5
  have hp1 :
      |(sAdd (sOfNat (B_EVAL + (15 * invY2) / 128))
             (sNeg (sOfNat ((4725 * invY4) / 32768)))).toReal -
        (B_EVAL : ℝ) * hankelP1 y| ≤ 2 := by
    simp only [sAdd_toReal, sNeg_toReal, sOfNat_toReal, Nat.cast_add]
    unfold hankelP1
    have hd_a := nat_div_sub_le_one (15 * invY2) 128 (by omega)
    have hd_b := nat_div_sub_le_one (4725 * invY4) 32768 (by omega)
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hd_a hd_b
    have hexp : (B_EVAL : ℝ) * (1 + 15 / (128 * y ^ 2) - 4725 / (32768 * y ^ 4)) =
        (B_EVAL : ℝ) + (15 / 128) * ((B_EVAL : ℝ) / y ^ 2) -
          (4725 / 32768) * ((B_EVAL : ℝ) / y ^ 4) := by ring
    rw [hexp, abs_le]; exact ⟨by linarith, by linarith⟩
  have hq1 :
      |(sAdd (sOfNat ((3 * invY) / 8 + (72765 * invY5) / 262144))
             (sNeg (sOfNat ((105 * invY3) / 1024)))).toReal -
        (B_EVAL : ℝ) * hankelQ1 y| ≤ 3 := by
    simp only [sAdd_toReal, sNeg_toReal, sOfNat_toReal, Nat.cast_add]
    unfold hankelQ1
    have hd_a := nat_div_sub_le_one (3 * invY) 8 (by omega)
    have hd_b := nat_div_sub_le_one (72765 * invY5) 262144 (by omega)
    have hd_c := nat_div_sub_le_one (105 * invY3) 1024 (by omega)
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hd_a hd_b hd_c
    have hexp : (B_EVAL : ℝ) * (3 / (8 * y) - 105 / (1024 * y ^ 3) + 72765 / (262144 * y ^ 5)) =
        (3 / 8) * ((B_EVAL : ℝ) / y) + (72765 / 262144) * ((B_EVAL : ℝ) / y ^ 5) -
          (105 / 1024) * ((B_EVAL : ℝ) / y ^ 3) := by ring
    rw [hexp, abs_le]; exact ⟨by linarith, by linarith⟩
  have hp2 :
      |(sAdd (sOfNat (B_EVAL + (10395 * invY4) / 32768))
             (sNeg (sOfNat ((105 * invY2) / 128)))).toReal -
        (B_EVAL : ℝ) * hankelP2 y| ≤ 3 := by
    simp only [sAdd_toReal, sNeg_toReal, sOfNat_toReal, Nat.cast_add]
    unfold hankelP2
    have hd_a := nat_div_sub_le_one (10395 * invY4) 32768 (by omega)
    have hd_b := nat_div_sub_le_one (105 * invY2) 128 (by omega)
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hd_a hd_b
    have hexp : (B_EVAL : ℝ) * (1 - 105 / (128 * y ^ 2) + 10395 / (32768 * y ^ 4)) =
        (B_EVAL : ℝ) + (10395 / 32768) * ((B_EVAL : ℝ) / y ^ 4) -
          (105 / 128) * ((B_EVAL : ℝ) / y ^ 2) := by ring
    rw [hexp, abs_le]; exact ⟨by linarith, by linarith⟩
  have hq2 :
      |(sAdd (sOfNat ((15 * invY) / 8 + (315 * invY3) / 1024))
             (sNeg (sOfNat ((135135 * invY5) / 262144)))).toReal -
        (B_EVAL : ℝ) * hankelQ2 y| ≤ 5 := by
    simp only [sAdd_toReal, sNeg_toReal, sOfNat_toReal, Nat.cast_add]
    unfold hankelQ2
    have hd_a := nat_div_sub_le_one (15 * invY) 8 (by omega)
    have hd_b := nat_div_sub_le_one (315 * invY3) 1024 (by omega)
    have hd_c := nat_div_sub_le_one (135135 * invY5) 262144 (by omega)
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hd_a hd_b hd_c
    have hexp : (B_EVAL : ℝ) * (15 / (8 * y) + 315 / (1024 * y ^ 3) - 135135 / (262144 * y ^ 5)) =
        (15 / 8) * ((B_EVAL : ℝ) / y) + (315 / 1024) * ((B_EVAL : ℝ) / y ^ 3) -
          (135135 / 262144) * ((B_EVAL : ℝ) / y ^ 5) := by ring
    rw [hexp, abs_le]; exact ⟨by linarith, by linarith⟩
  have hp1_abs : |hankelP1 y| ≤ 17 / 16 := by
    unfold hankelP1
    have h2 : 0 ≤ 15 / (128 * y ^ 2) := by positivity
    have h4 : 0 ≤ 4725 / (32768 * y ^ 4) := by positivity
    have h2u : 15 / (128 * y ^ 2) ≤ 15 / (128 * 256) := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h4u : 4725 / (32768 * y ^ 4) ≤ 4725 / (32768 * 65536) := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    rw [abs_le]; constructor <;> linarith
  have hq1_abs : |hankelQ1 y| ≤ 1 / 32 := by
    unfold hankelQ1
    have h1 : 0 ≤ 3 / (8 * y) := by positivity
    have h3 : 0 ≤ 105 / (1024 * y ^ 3) := by positivity
    have h5 : 0 ≤ 72765 / (262144 * y ^ 5) := by positivity
    have h1u : 3 / (8 * y) ≤ 3 / (8 * 16) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h3u : 105 / (1024 * y ^ 3) ≤ 105 / (1024 * 4096) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h5u : 72765 / (262144 * y ^ 5) ≤ 72765 / (262144 * 1048576) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    rw [abs_le]; constructor <;> linarith
  have hp2_abs : |hankelP2 y| ≤ 17 / 16 := by
    unfold hankelP2
    have h2 : 0 ≤ 105 / (128 * y ^ 2) := by positivity
    have h4 : 0 ≤ 10395 / (32768 * y ^ 4) := by positivity
    have h2u : 105 / (128 * y ^ 2) ≤ 105 / (128 * 256) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h4u : 10395 / (32768 * y ^ 4) ≤ 10395 / (32768 * 65536) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    rw [abs_le]; constructor <;> linarith
  have hq2_abs : |hankelQ2 y| ≤ 1 / 8 := by
    unfold hankelQ2
    have h1 : 0 ≤ 15 / (8 * y) := by positivity
    have h3 : 0 ≤ 315 / (1024 * y ^ 3) := by positivity
    have h5 : 0 ≤ 135135 / (262144 * y ^ 5) := by positivity
    have h1u : 15 / (8 * y) ≤ 15 / (8 * 16) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h3u : 315 / (1024 * y ^ 3) ≤ 315 / (1024 * 4096) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h5u : 135135 / (262144 * y ^ 5) ≤ 135135 / (262144 * 1048576) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    rw [abs_le]; constructor <;> linarith
  exact ⟨hp1, hq1, hp2, hq2, hp1_abs, hq1_abs, hp2_abs, hq2_abs⟩

theorem hankelH1_sInt_sound {p1 q1 sVal cVal : SInt} {y : ℝ}
    (hp1_err : |p1.toReal - (B_EVAL : ℝ) * hankelP1 y| ≤ 2)
    (hq1_err : |q1.toReal - (B_EVAL : ℝ) * hankelQ1 y| ≤ 3)
    (hp1_abs : |hankelP1 y| ≤ 17 / 16) (hq1_abs : |hankelQ1 y| ≤ 1 / 32)
    (hsVal_abs : |sVal.toReal| ≤ (B_EVAL : ℝ)) (hcVal_abs : |cVal.toReal| ≤ (B_EVAL : ℝ))
    (hsin_err : |sVal.toReal - (B_EVAL : ℝ) * Real.sin y| ≤ 2560)
    (hcos_err : |cVal.toReal - (B_EVAL : ℝ) * Real.cos y| ≤ 2560) :
    |(sTdivNat (sMulNat (sAdd (sMul (sAdd (sNeg p1) q1) cVal) (sMul (sAdd p1 q1) sVal))
                        HANKEL_AMP_HI) (B_HI * B_EVAL)).toReal -
      (B_EVAL : ℝ) * hankelH1 y| ≤ 3424 ∧
    |hankelH1 y| ≤ 2 := by
  have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  have hBHI_pos : (0 : ℝ) < (B_HI : ℝ) := by unfold B_HI; positivity
  have hamp_eq : ((HANKEL_AMP_HI : ℝ) / (B_HI : ℝ)) = hankelAmp := by
    unfold HANKEL_AMP_HI B_HI hankelAmp; norm_num
  have hamp_le : hankelAmp ≤ 3 / 5 := by unfold hankelAmp; norm_num
  have hamp_pos : 0 < hankelAmp := by unfold hankelAmp; norm_num
  have ha_err : |(-p1.toReal + q1.toReal) - (B_EVAL : ℝ) * (-hankelP1 y + hankelQ1 y)| ≤ 5 := by
    have h : (-p1.toReal + q1.toReal) - (B_EVAL : ℝ) * (-hankelP1 y + hankelQ1 y) =
        -(p1.toReal - (B_EVAL : ℝ) * hankelP1 y) + (q1.toReal - (B_EVAL : ℝ) * hankelQ1 y) := by ring
    rw [h]; linarith [abs_add_le (-(p1.toReal - (B_EVAL : ℝ) * hankelP1 y))
      (q1.toReal - (B_EVAL : ℝ) * hankelQ1 y), abs_neg (p1.toReal - (B_EVAL : ℝ) * hankelP1 y)]
  have hb_err : |(p1.toReal + q1.toReal) - (B_EVAL : ℝ) * (hankelP1 y + hankelQ1 y)| ≤ 5 := by
    have h : (p1.toReal + q1.toReal) - (B_EVAL : ℝ) * (hankelP1 y + hankelQ1 y) =
        (p1.toReal - (B_EVAL : ℝ) * hankelP1 y) + (q1.toReal - (B_EVAL : ℝ) * hankelQ1 y) := by ring
    rw [h]; linarith [abs_add_le (p1.toReal - (B_EVAL : ℝ) * hankelP1 y)
      (q1.toReal - (B_EVAL : ℝ) * hankelQ1 y)]
  have ha_raw : |-hankelP1 y + hankelQ1 y| ≤ 35 / 32 := by
    linarith [abs_add_le (-hankelP1 y) (hankelQ1 y), abs_neg (hankelP1 y)]
  have hb_raw : |hankelP1 y + hankelQ1 y| ≤ 35 / 32 := by
    linarith [abs_add_le (hankelP1 y) (hankelQ1 y)]
  have ha_abs : |(B_EVAL : ℝ) * (-hankelP1 y + hankelQ1 y)| ≤ (35 / 32) * (B_EVAL : ℝ) := by
    rw [abs_mul, abs_of_pos hBLO_pos]; nlinarith
  have hb_abs : |(B_EVAL : ℝ) * (hankelP1 y + hankelQ1 y)| ≤ (35 / 32) * (B_EVAL : ℝ) := by
    rw [abs_mul, abs_of_pos hBLO_pos]; nlinarith
  have hbi1 := bilinear_err ha_err hcos_err hcVal_abs ha_abs
  have hbi2 := bilinear_err hb_err hsin_err hsVal_abs hb_abs
  have hinner_err :
      |((-p1.toReal + q1.toReal) * cVal.toReal + (p1.toReal + q1.toReal) * sVal.toReal) -
        (B_EVAL : ℝ) ^ 2 * ((-hankelP1 y + hankelQ1 y) * Real.cos y +
          (hankelP1 y + hankelQ1 y) * Real.sin y)| ≤
        (5610 : ℝ) * (B_EVAL : ℝ) := by
    have h : ((-p1.toReal + q1.toReal) * cVal.toReal + (p1.toReal + q1.toReal) * sVal.toReal) -
        (B_EVAL : ℝ) ^ 2 * ((-hankelP1 y + hankelQ1 y) * Real.cos y +
          (hankelP1 y + hankelQ1 y) * Real.sin y) =
      ((-p1.toReal + q1.toReal) * cVal.toReal -
        ((B_EVAL : ℝ) * (-hankelP1 y + hankelQ1 y)) * ((B_EVAL : ℝ) * Real.cos y)) +
      ((p1.toReal + q1.toReal) * sVal.toReal -
        ((B_EVAL : ℝ) * (hankelP1 y + hankelQ1 y)) * ((B_EVAL : ℝ) * Real.sin y)) := by ring
    rw [h]
    linarith [abs_add_le
      ((-p1.toReal + q1.toReal) * cVal.toReal -
        ((B_EVAL : ℝ) * (-hankelP1 y + hankelQ1 y)) * ((B_EVAL : ℝ) * Real.cos y))
      ((p1.toReal + q1.toReal) * sVal.toReal -
        ((B_EVAL : ℝ) * (hankelP1 y + hankelQ1 y)) * ((B_EVAL : ℝ) * Real.sin y))]
  have hH1_abs : |hankelH1 y| ≤ 2 := by
    unfold hankelH1
    rw [abs_mul, abs_of_pos hamp_pos]
    have hcos1 : |Real.cos y| ≤ 1 := Real.abs_cos_le_one y
    have hsin1 : |Real.sin y| ≤ 1 := Real.abs_sin_le_one y
    have hsum : |(-hankelP1 y + hankelQ1 y) * Real.cos y +
        (hankelP1 y + hankelQ1 y) * Real.sin y| ≤ 35 / 16 := by
      calc |(-hankelP1 y + hankelQ1 y) * Real.cos y + (hankelP1 y + hankelQ1 y) * Real.sin y|
        _ ≤ |(-hankelP1 y + hankelQ1 y) * Real.cos y| +
            |(hankelP1 y + hankelQ1 y) * Real.sin y| := abs_add_le _ _
        _ = |-hankelP1 y + hankelQ1 y| * |Real.cos y| +
            |hankelP1 y + hankelQ1 y| * |Real.sin y| := by rw [abs_mul, abs_mul]
        _ ≤ (35 / 32) * 1 + (35 / 32) * 1 :=
            add_le_add (mul_le_mul ha_raw hcos1 (abs_nonneg _) (by norm_num))
                       (mul_le_mul hb_raw hsin1 (abs_nonneg _) (by norm_num))
        _ = 35 / 16 := by norm_num
    nlinarith
  have hden_nat : 1 ≤ B_HI * B_EVAL := by unfold B_HI B_EVAL; omega
  have ht := abs_sTdivNat_sub_div_le
    (sMulNat (sAdd (sMul (sAdd (sNeg p1) q1) cVal) (sMul (sAdd p1 q1) sVal)) HANKEL_AMP_HI) hden_nat
  rw [sMulNat_toReal, sAdd_toReal, sMul_toReal, sMul_toReal,
      sAdd_toReal, sAdd_toReal, sNeg_toReal] at ht
  have hq :
      |(((-p1.toReal + q1.toReal) * cVal.toReal + (p1.toReal + q1.toReal) * sVal.toReal) *
          (HANKEL_AMP_HI : ℝ)) / ((B_HI * B_EVAL : Nat) : ℝ) -
        (B_EVAL : ℝ) * hankelH1 y| ≤ 3423 := by
    unfold hankelH1
    have hrew :
        (((-p1.toReal + q1.toReal) * cVal.toReal + (p1.toReal + q1.toReal) * sVal.toReal) *
          (HANKEL_AMP_HI : ℝ)) / ((B_HI * B_EVAL : Nat) : ℝ) -
        (B_EVAL : ℝ) * (hankelAmp * ((-hankelP1 y + hankelQ1 y) * Real.cos y +
          (hankelP1 y + hankelQ1 y) * Real.sin y)) =
        hankelAmp * (((-p1.toReal + q1.toReal) * cVal.toReal + (p1.toReal + q1.toReal) * sVal.toReal) -
          (B_EVAL : ℝ) ^ 2 * ((-hankelP1 y + hankelQ1 y) * Real.cos y +
            (hankelP1 y + hankelQ1 y) * Real.sin y)) / (B_EVAL : ℝ) := by
      rw [← hamp_eq]; push_cast; field_simp [hBHI_pos.ne', hBLO_pos.ne']
    rw [hrew, abs_div, abs_mul, abs_of_pos hamp_pos, abs_of_pos hBLO_pos, div_le_iff₀ hBLO_pos]
    nlinarith
  exact ⟨((abs_sub_le _ _ _).trans (add_le_add ht hq)).trans (by norm_num), hH1_abs⟩

theorem hankelH2_sInt_sound {p2 q2 sVal cVal : SInt} {y : ℝ}
    (hp2_err : |p2.toReal - (B_EVAL : ℝ) * hankelP2 y| ≤ 3)
    (hq2_err : |q2.toReal - (B_EVAL : ℝ) * hankelQ2 y| ≤ 5)
    (hp2_abs : |hankelP2 y| ≤ 17 / 16) (hq2_abs : |hankelQ2 y| ≤ 1 / 8)
    (hsVal_abs : |sVal.toReal| ≤ (B_EVAL : ℝ)) (hcVal_abs : |cVal.toReal| ≤ (B_EVAL : ℝ))
    (hsin_err : |sVal.toReal - (B_EVAL : ℝ) * Real.sin y| ≤ 2560)
    (hcos_err : |cVal.toReal - (B_EVAL : ℝ) * Real.cos y| ≤ 2560) :
    |(sTdivNat (sMulNat (sAdd (sMul (sAdd (sNeg p2) (sNeg q2)) cVal) (sMul (sAdd (sNeg p2) q2) sVal))
                        HANKEL_AMP_HI) (B_HI * B_EVAL)).toReal -
      (B_EVAL : ℝ) * hankelH2 y| ≤ 3744 ∧
    |hankelH2 y| ≤ 2 := by
  have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  have hBHI_pos : (0 : ℝ) < (B_HI : ℝ) := by unfold B_HI; positivity
  have hamp_eq : ((HANKEL_AMP_HI : ℝ) / (B_HI : ℝ)) = hankelAmp := by
    unfold HANKEL_AMP_HI B_HI hankelAmp; norm_num
  have hamp_le : hankelAmp ≤ 3 / 5 := by unfold hankelAmp; norm_num
  have hamp_pos : 0 < hankelAmp := by unfold hankelAmp; norm_num
  have ha_err : |(-p2.toReal + -q2.toReal) - (B_EVAL : ℝ) * (-hankelP2 y - hankelQ2 y)| ≤ 8 := by
    have h : (-p2.toReal + -q2.toReal) - (B_EVAL : ℝ) * (-hankelP2 y - hankelQ2 y) =
        -(p2.toReal - (B_EVAL : ℝ) * hankelP2 y) - (q2.toReal - (B_EVAL : ℝ) * hankelQ2 y) := by ring
    rw [h]; linarith [abs_sub (-(p2.toReal - (B_EVAL : ℝ) * hankelP2 y))
      (q2.toReal - (B_EVAL : ℝ) * hankelQ2 y), abs_neg (p2.toReal - (B_EVAL : ℝ) * hankelP2 y)]
  have hb_err : |(-p2.toReal + q2.toReal) - (B_EVAL : ℝ) * (-hankelP2 y + hankelQ2 y)| ≤ 8 := by
    have h : (-p2.toReal + q2.toReal) - (B_EVAL : ℝ) * (-hankelP2 y + hankelQ2 y) =
        -(p2.toReal - (B_EVAL : ℝ) * hankelP2 y) + (q2.toReal - (B_EVAL : ℝ) * hankelQ2 y) := by ring
    rw [h]; linarith [abs_add_le (-(p2.toReal - (B_EVAL : ℝ) * hankelP2 y))
      (q2.toReal - (B_EVAL : ℝ) * hankelQ2 y), abs_neg (p2.toReal - (B_EVAL : ℝ) * hankelP2 y)]
  have ha_raw : |-hankelP2 y - hankelQ2 y| ≤ 19 / 16 := by
    linarith [abs_sub (-hankelP2 y) (hankelQ2 y), abs_neg (hankelP2 y)]
  have hb_raw : |-hankelP2 y + hankelQ2 y| ≤ 19 / 16 := by
    linarith [abs_add_le (-hankelP2 y) (hankelQ2 y), abs_neg (hankelP2 y)]
  have ha_abs : |(B_EVAL : ℝ) * (-hankelP2 y - hankelQ2 y)| ≤ (19 / 16) * (B_EVAL : ℝ) := by
    rw [abs_mul, abs_of_pos hBLO_pos]; nlinarith
  have hb_abs : |(B_EVAL : ℝ) * (-hankelP2 y + hankelQ2 y)| ≤ (19 / 16) * (B_EVAL : ℝ) := by
    rw [abs_mul, abs_of_pos hBLO_pos]; nlinarith
  have hbi1 := bilinear_err ha_err hcos_err hcVal_abs ha_abs
  have hbi2 := bilinear_err hb_err hsin_err hsVal_abs hb_abs
  have hinner_err :
      |((-p2.toReal + -q2.toReal) * cVal.toReal + (-p2.toReal + q2.toReal) * sVal.toReal) -
        (B_EVAL : ℝ) ^ 2 * ((-hankelP2 y - hankelQ2 y) * Real.cos y +
          (-hankelP2 y + hankelQ2 y) * Real.sin y)| ≤
        (6096 : ℝ) * (B_EVAL : ℝ) := by
    have h : ((-p2.toReal + -q2.toReal) * cVal.toReal + (-p2.toReal + q2.toReal) * sVal.toReal) -
        (B_EVAL : ℝ) ^ 2 * ((-hankelP2 y - hankelQ2 y) * Real.cos y +
          (-hankelP2 y + hankelQ2 y) * Real.sin y) =
      ((-p2.toReal + -q2.toReal) * cVal.toReal -
        ((B_EVAL : ℝ) * (-hankelP2 y - hankelQ2 y)) * ((B_EVAL : ℝ) * Real.cos y)) +
      ((-p2.toReal + q2.toReal) * sVal.toReal -
        ((B_EVAL : ℝ) * (-hankelP2 y + hankelQ2 y)) * ((B_EVAL : ℝ) * Real.sin y)) := by ring
    rw [h]
    linarith [abs_add_le
      ((-p2.toReal + -q2.toReal) * cVal.toReal -
        ((B_EVAL : ℝ) * (-hankelP2 y - hankelQ2 y)) * ((B_EVAL : ℝ) * Real.cos y))
      ((-p2.toReal + q2.toReal) * sVal.toReal -
        ((B_EVAL : ℝ) * (-hankelP2 y + hankelQ2 y)) * ((B_EVAL : ℝ) * Real.sin y))]
  have hH2_abs : |hankelH2 y| ≤ 2 := by
    unfold hankelH2
    rw [abs_mul, abs_of_pos hamp_pos]
    have hcos1 : |Real.cos y| ≤ 1 := Real.abs_cos_le_one y
    have hsin1 : |Real.sin y| ≤ 1 := Real.abs_sin_le_one y
    have hsum : |(-hankelP2 y - hankelQ2 y) * Real.cos y +
        (-hankelP2 y + hankelQ2 y) * Real.sin y| ≤ 19 / 8 := by
      calc |(-hankelP2 y - hankelQ2 y) * Real.cos y + (-hankelP2 y + hankelQ2 y) * Real.sin y|
        _ ≤ |(-hankelP2 y - hankelQ2 y) * Real.cos y| +
            |(-hankelP2 y + hankelQ2 y) * Real.sin y| := abs_add_le _ _
        _ = |-hankelP2 y - hankelQ2 y| * |Real.cos y| +
            |-hankelP2 y + hankelQ2 y| * |Real.sin y| := by rw [abs_mul, abs_mul]
        _ ≤ (19 / 16) * 1 + (19 / 16) * 1 :=
            add_le_add (mul_le_mul ha_raw hcos1 (abs_nonneg _) (by norm_num))
                       (mul_le_mul hb_raw hsin1 (abs_nonneg _) (by norm_num))
        _ = 19 / 8 := by norm_num
    nlinarith
  have hden_nat : 1 ≤ B_HI * B_EVAL := by unfold B_HI B_EVAL; omega
  have ht := abs_sTdivNat_sub_div_le
    (sMulNat (sAdd (sMul (sAdd (sNeg p2) (sNeg q2)) cVal) (sMul (sAdd (sNeg p2) q2) sVal))
             HANKEL_AMP_HI) hden_nat
  rw [sMulNat_toReal, sAdd_toReal, sMul_toReal, sMul_toReal,
      sAdd_toReal, sAdd_toReal, sNeg_toReal, sNeg_toReal] at ht
  have hq :
      |(((-p2.toReal + -q2.toReal) * cVal.toReal + (-p2.toReal + q2.toReal) * sVal.toReal) *
          (HANKEL_AMP_HI : ℝ)) / ((B_HI * B_EVAL : Nat) : ℝ) -
        (B_EVAL : ℝ) * hankelH2 y| ≤ 3743 := by
    unfold hankelH2
    have hrew :
        (((-p2.toReal + -q2.toReal) * cVal.toReal + (-p2.toReal + q2.toReal) * sVal.toReal) *
          (HANKEL_AMP_HI : ℝ)) / ((B_HI * B_EVAL : Nat) : ℝ) -
        (B_EVAL : ℝ) * (hankelAmp * ((-hankelP2 y - hankelQ2 y) * Real.cos y +
          (-hankelP2 y + hankelQ2 y) * Real.sin y)) =
        hankelAmp * (((-p2.toReal + -q2.toReal) * cVal.toReal +
          (-p2.toReal + q2.toReal) * sVal.toReal) -
          (B_EVAL : ℝ) ^ 2 * ((-hankelP2 y - hankelQ2 y) * Real.cos y +
            (-hankelP2 y + hankelQ2 y) * Real.sin y)) / (B_EVAL : ℝ) := by
      rw [← hamp_eq]; push_cast; field_simp [hBHI_pos.ne', hBLO_pos.ne']
    rw [hrew, abs_div, abs_mul, abs_of_pos hamp_pos, abs_of_pos hBLO_pos, div_le_iff₀ hBLO_pos]
    nlinarith
  exact ⟨((abs_sub_le _ _ _).trans (add_le_add ht hq)).trans (by norm_num), hH2_abs⟩

theorem hankelOut_j1_sound {h1 : SInt} {invSqrtY : Nat} {y : ℝ}
    (hy16 : 16 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hh1_err : |h1.toReal - (B_EVAL : ℝ) * hankelH1 y| ≤ 3424)
    (hH1_abs : |hankelH1 y| ≤ 2)
    (hisq_hi : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / Real.sqrt y)
    (hisq_lo : (B_EVAL : ℝ) / Real.sqrt y - (invSqrtY : ℝ) ≤ 1)
    (hisq_4 : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / 4) :
    |(sTdivNat (sMulNat h1 invSqrtY) B_EVAL).toReal - (B_EVAL : ℝ) * besselJ 1 y| ≤ 84000 := by
  have hBLO_nat : 1 ≤ B_EVAL := by unfold B_EVAL; omega
  have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  have hsq_pos : 0 < Real.sqrt y := lt_of_lt_of_le (by norm_num) hsq4
  have hisq_err : |(invSqrtY : ℝ) - (B_EVAL : ℝ) / Real.sqrt y| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hisq_abs : |(invSqrtY : ℝ)| ≤ (B_EVAL : ℝ) / 4 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hisq_4
  have hBH1_abs : |(B_EVAL : ℝ) * hankelH1 y| ≤ 2 * (B_EVAL : ℝ) := by
    rw [abs_mul, abs_of_pos hBLO_pos]; nlinarith
  have ht := abs_sTdivNat_sub_div_le (sMulNat h1 invSqrtY) hBLO_nat
  rw [sMulNat_toReal] at ht
  have hbi := bilinear_err hh1_err hisq_err hisq_abs hBH1_abs
  have hq :
      |(h1.toReal * (invSqrtY : ℝ)) / (B_EVAL : ℝ) -
        (B_EVAL : ℝ) * (hankelH1 y / Real.sqrt y)| ≤ 858 := by
    have hrew :
        (h1.toReal * (invSqrtY : ℝ)) / (B_EVAL : ℝ) -
          (B_EVAL : ℝ) * (hankelH1 y / Real.sqrt y) =
        (h1.toReal * (invSqrtY : ℝ) -
          ((B_EVAL : ℝ) * hankelH1 y) * ((B_EVAL : ℝ) / Real.sqrt y)) / (B_EVAL : ℝ) := by
      field_simp [hBLO_pos.ne', hsq_pos.ne']
    rw [hrew, abs_div, abs_of_pos hBLO_pos, div_le_iff₀ hBLO_pos]
    linarith
  have hwkb :
      |(B_EVAL : ℝ) * (hankelH1 y / Real.sqrt y) - (B_EVAL : ℝ) * besselJ 1 y| ≤ 82464 := by
    rw [← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm]
    have hsq_eq : besselJ 1 y - hankelH1 y / Real.sqrt y =
        (Real.sqrt y * besselJ 1 y - hankelH1 y) / Real.sqrt y := by
      field_simp [hsq_pos.ne']
    have hb : |besselJ 1 y - hankelH1 y / Real.sqrt y| ≤ 3 / (20000000 * 4) := by
      rw [hsq_eq, abs_div, abs_of_pos hsq_pos]
      exact (div_le_div_of_nonneg_right (abs_sqrt_mul_besselJ_one_sub_hankelH1_le hy16) hsq_pos.le).trans
        (by rw [div_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
    calc (B_EVAL : ℝ) * |besselJ 1 y - hankelH1 y / Real.sqrt y|
      _ ≤ (B_EVAL : ℝ) * (3 / (20000000 * 4)) := mul_le_mul_of_nonneg_left hb hBLO_pos.le
      _ ≤ 82464 := by unfold B_EVAL; norm_num
  exact (((abs_sub_le _ _ _).trans (add_le_add_right (abs_sub_le _ _ _) _)).trans
    (add_le_add ht (add_le_add hq hwkb))).trans (by norm_num)

theorem hankelOut_j2_sound {h2 : SInt} {invSqrtY : Nat} {y : ℝ}
    (hy16 : 16 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hh2_err : |h2.toReal - (B_EVAL : ℝ) * hankelH2 y| ≤ 3744)
    (hH2_abs : |hankelH2 y| ≤ 2)
    (hisq_hi : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / Real.sqrt y)
    (hisq_lo : (B_EVAL : ℝ) / Real.sqrt y - (invSqrtY : ℝ) ≤ 1)
    (hisq_4 : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / 4) :
    |(sTdivNat (sMulNat h2 invSqrtY) B_EVAL).toReal - (B_EVAL : ℝ) * besselJ 2 y| ≤ 448000 := by
  have hBLO_nat : 1 ≤ B_EVAL := by unfold B_EVAL; omega
  have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  have hsq_pos : 0 < Real.sqrt y := lt_of_lt_of_le (by norm_num) hsq4
  have hisq_err : |(invSqrtY : ℝ) - (B_EVAL : ℝ) / Real.sqrt y| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hisq_abs : |(invSqrtY : ℝ)| ≤ (B_EVAL : ℝ) / 4 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hisq_4
  have hBH2_abs : |(B_EVAL : ℝ) * hankelH2 y| ≤ 2 * (B_EVAL : ℝ) := by
    rw [abs_mul, abs_of_pos hBLO_pos]; nlinarith
  have ht := abs_sTdivNat_sub_div_le (sMulNat h2 invSqrtY) hBLO_nat
  rw [sMulNat_toReal] at ht
  have hbi := bilinear_err hh2_err hisq_err hisq_abs hBH2_abs
  have hq :
      |(h2.toReal * (invSqrtY : ℝ)) / (B_EVAL : ℝ) -
        (B_EVAL : ℝ) * (hankelH2 y / Real.sqrt y)| ≤ 938 := by
    have hrew :
        (h2.toReal * (invSqrtY : ℝ)) / (B_EVAL : ℝ) -
          (B_EVAL : ℝ) * (hankelH2 y / Real.sqrt y) =
        (h2.toReal * (invSqrtY : ℝ) -
          ((B_EVAL : ℝ) * hankelH2 y) * ((B_EVAL : ℝ) / Real.sqrt y)) / (B_EVAL : ℝ) := by
      field_simp [hBLO_pos.ne', hsq_pos.ne']
    rw [hrew, abs_div, abs_of_pos hBLO_pos, div_le_iff₀ hBLO_pos]
    linarith
  have hwkb :
      |(B_EVAL : ℝ) * (hankelH2 y / Real.sqrt y) - (B_EVAL : ℝ) * besselJ 2 y| ≤ 439808 := by
    rw [← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm]
    have hsq_eq : besselJ 2 y - hankelH2 y / Real.sqrt y =
        (Real.sqrt y * besselJ 2 y - hankelH2 y) / Real.sqrt y := by
      field_simp [hsq_pos.ne']
    have hb : |besselJ 2 y - hankelH2 y / Real.sqrt y| ≤ 1 / (5000000 * 4) := by
      rw [hsq_eq, abs_div, abs_of_pos hsq_pos]
      exact (div_le_div_of_nonneg_right (abs_sqrt_mul_besselJ_two_sub_hankelH2_le hy16) hsq_pos.le).trans
        (by rw [div_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
    calc (B_EVAL : ℝ) * |besselJ 2 y - hankelH2 y / Real.sqrt y|
      _ ≤ (B_EVAL : ℝ) * (1 / (5000000 * 4)) := mul_le_mul_of_nonneg_left hb hBLO_pos.le
      _ ≤ 439808 := by unfold B_EVAL; norm_num
  exact (((abs_sub_le _ _ _).trans (add_le_add_right (abs_sub_le _ _ _) _)).trans
    (add_le_add ht (add_le_add hq hwkb))).trans (by norm_num)

theorem hankelOut_om4_sound {h1 : SInt} {invY invSqrtY : Nat} {y : ℝ}
    (hy16 : 16 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hh1_err : |h1.toReal - (B_EVAL : ℝ) * hankelH1 y| ≤ 3424)
    (hH1_abs : |hankelH1 y| ≤ 2)
    (hiy_hi : (invY : ℝ) ≤ (B_EVAL : ℝ) / y) (hiy_lo : (B_EVAL : ℝ) / y - (invY : ℝ) ≤ 1)
    (hiy_16 : (invY : ℝ) ≤ (B_EVAL : ℝ) / 16)
    (hisq_hi : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / Real.sqrt y)
    (hisq_lo : (B_EVAL : ℝ) / Real.sqrt y - (invSqrtY : ℝ) ≤ 1)
    (hisq_4 : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / 4) :
    |(sTdivNat (sMulNat h1 (2 * (invY * invSqrtY))) (B_EVAL * B_EVAL)).toReal -
      (B_EVAL : ℝ) * omega4 y| ≤ 5440 := by
  have hBLO2_nat : 1 ≤ B_EVAL * B_EVAL := by unfold B_EVAL; omega
  have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy16
  have hsq_pos : 0 < Real.sqrt y := lt_of_lt_of_le (by norm_num) hsq4
  have ht := abs_sTdivNat_sub_div_le (sMulNat h1 (2 * (invY * invSqrtY))) hBLO2_nat
  rw [sMulNat_toReal] at ht
  simp only [Nat.cast_mul, Nat.cast_ofNat] at ht
  have hiy_err : |(invY : ℝ) - (B_EVAL : ℝ) / y| ≤ 1 := by rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hisq_err : |(invSqrtY : ℝ) - (B_EVAL : ℝ) / Real.sqrt y| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hisq_abs : |(invSqrtY : ℝ)| ≤ (B_EVAL : ℝ) / 4 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hisq_4
  have hBy_abs : |(B_EVAL : ℝ) / y| ≤ (B_EVAL : ℝ) / 16 := by
    rw [abs_of_pos (div_pos hBLO_pos hy_pos)]
    exact div_le_div_of_nonneg_left hBLO_pos.le (by norm_num) hy16
  have hprod1_err :
      |(invY : ℝ) * (invSqrtY : ℝ) - ((B_EVAL : ℝ) / y) * ((B_EVAL : ℝ) / Real.sqrt y)| ≤ (B_EVAL : ℝ) := by
    have hb := bilinear_err hiy_err hisq_err hisq_abs hBy_abs
    linarith
  have hprod1_abs : |(invY : ℝ) * (invSqrtY : ℝ)| ≤ (B_EVAL : ℝ) ^ 2 / 64 := by
    rw [abs_of_nonneg (by positivity)]
    have h := mul_le_mul hiy_16 hisq_4 (Nat.cast_nonneg _) (by positivity)
    linarith
  have hBH1_abs : |(B_EVAL : ℝ) * hankelH1 y| ≤ 2 * (B_EVAL : ℝ) := by
    rw [abs_mul, abs_of_pos hBLO_pos]; nlinarith
  have hbi := bilinear_err hh1_err hprod1_err hprod1_abs hBH1_abs
  have hq :
      |(h1.toReal * (2 * ((invY : ℝ) * (invSqrtY : ℝ)))) / ((B_EVAL : ℝ) * (B_EVAL : ℝ)) -
        (B_EVAL : ℝ) * (2 * hankelH1 y / (y * Real.sqrt y))| ≤ 112 := by
    have hrew :
        (h1.toReal * (2 * ((invY : ℝ) * (invSqrtY : ℝ)))) / ((B_EVAL : ℝ) * (B_EVAL : ℝ)) -
          (B_EVAL : ℝ) * (2 * hankelH1 y / (y * Real.sqrt y)) =
        2 * (h1.toReal * ((invY : ℝ) * (invSqrtY : ℝ)) -
          ((B_EVAL : ℝ) * hankelH1 y) * (((B_EVAL : ℝ) / y) * ((B_EVAL : ℝ) / Real.sqrt y))) /
          ((B_EVAL : ℝ) ^ 2) := by
      field_simp [hBLO_pos.ne', hy_pos.ne', hsq_pos.ne']
    rw [hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (sq_pos_of_pos hBLO_pos), div_le_iff₀ (sq_pos_of_pos hBLO_pos)]
    nlinarith [sq_pos_of_pos hBLO_pos]
  have hy_sq_64 : (64 : ℝ) ≤ y * Real.sqrt y := by
    calc (64 : ℝ) = 16 * 4 := by norm_num
      _ ≤ y * Real.sqrt y := mul_le_mul hy16 hsq4 (by norm_num) hy_pos.le
  have hden64 : (10000000 : ℝ) * 64 ≤ 10000000 * y * Real.sqrt y := by
    calc (10000000 : ℝ) * 64 ≤ 10000000 * (y * Real.sqrt y) :=
          mul_le_mul_of_nonneg_left hy_sq_64 (by norm_num)
      _ = 10000000 * y * Real.sqrt y := by ring
  have hwkb :
      |(B_EVAL : ℝ) * (2 * hankelH1 y / (y * Real.sqrt y)) - (B_EVAL : ℝ) * omega4 y| ≤ 5154 := by
    rw [← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm]
    have hb := (abs_omega4_sub_two_hankelH1_div_le hy16).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden64)
    calc (B_EVAL : ℝ) * |omega4 y - 2 * hankelH1 y / (y * Real.sqrt y)|
      _ ≤ (B_EVAL : ℝ) * (3 / (10000000 * 64)) := mul_le_mul_of_nonneg_left hb hBLO_pos.le
      _ ≤ 5154 := by unfold B_EVAL; norm_num
  exact (((abs_sub_le _ _ _).trans (add_le_add_right (abs_sub_le _ _ _) _)).trans
    (add_le_add ht (add_le_add hq hwkb))).trans (by norm_num)

theorem hankelOut_om6_sound {h2 : SInt} {invY2 invSqrtY : Nat} {y : ℝ}
    (hy16 : 16 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hh2_err : |h2.toReal - (B_EVAL : ℝ) * hankelH2 y| ≤ 3744)
    (hH2_abs : |hankelH2 y| ≤ 2)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2) (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_256 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 256)
    (hisq_hi : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / Real.sqrt y)
    (hisq_lo : (B_EVAL : ℝ) / Real.sqrt y - (invSqrtY : ℝ) ≤ 1)
    (hisq_4 : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / 4) :
    |(sTdivNat (sMulNat h2 (8 * (invY2 * invSqrtY))) (B_EVAL * B_EVAL)).toReal -
      (B_EVAL : ℝ) * sphericalOmega 6 y| ≤ 2000 := by
  have hBLO2_nat : 1 ≤ B_EVAL * B_EVAL := by unfold B_EVAL; omega
  have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy16
  have hsq_pos : 0 < Real.sqrt y := lt_of_lt_of_le (by norm_num) hsq4
  have hy2 : (256 : ℝ) ≤ y ^ 2 := by
    calc (256 : ℝ) = 16 ^ 2 := by norm_num
      _ ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy16 2
  have ht := abs_sTdivNat_sub_div_le (sMulNat h2 (8 * (invY2 * invSqrtY))) hBLO2_nat
  rw [sMulNat_toReal] at ht
  simp only [Nat.cast_mul, Nat.cast_ofNat] at ht
  have hiy2_err : |(invY2 : ℝ) - (B_EVAL : ℝ) / y ^ 2| ≤ 2 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hisq_err : |(invSqrtY : ℝ) - (B_EVAL : ℝ) / Real.sqrt y| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hisq_abs : |(invSqrtY : ℝ)| ≤ (B_EVAL : ℝ) / 4 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hisq_4
  have hBy2_abs : |(B_EVAL : ℝ) / y ^ 2| ≤ (B_EVAL : ℝ) / 256 := by
    rw [abs_of_pos (div_pos hBLO_pos (sq_pos_of_pos hy_pos))]
    exact div_le_div_of_nonneg_left hBLO_pos.le (by norm_num) hy2
  have hprod1_err :
      |(invY2 : ℝ) * (invSqrtY : ℝ) - ((B_EVAL : ℝ) / y ^ 2) * ((B_EVAL : ℝ) / Real.sqrt y)| ≤
        (B_EVAL : ℝ) := by
    have hb := bilinear_err hiy2_err hisq_err hisq_abs hBy2_abs
    linarith
  have hprod1_abs : |(invY2 : ℝ) * (invSqrtY : ℝ)| ≤ (B_EVAL : ℝ) ^ 2 / 1024 := by
    rw [abs_of_nonneg (by positivity)]
    have h := mul_le_mul hiy2_256 hisq_4 (Nat.cast_nonneg _) (by positivity)
    linarith
  have hBH2_abs : |(B_EVAL : ℝ) * hankelH2 y| ≤ 2 * (B_EVAL : ℝ) := by
    rw [abs_mul, abs_of_pos hBLO_pos]; nlinarith
  have hbi := bilinear_err hh2_err hprod1_err hprod1_abs hBH2_abs
  have hq :
      |(h2.toReal * (8 * ((invY2 : ℝ) * (invSqrtY : ℝ)))) / ((B_EVAL : ℝ) * (B_EVAL : ℝ)) -
        (B_EVAL : ℝ) * (8 * hankelH2 y / (y ^ 2 * Real.sqrt y))| ≤ 46 := by
    have hrew :
        (h2.toReal * (8 * ((invY2 : ℝ) * (invSqrtY : ℝ)))) / ((B_EVAL : ℝ) * (B_EVAL : ℝ)) -
          (B_EVAL : ℝ) * (8 * hankelH2 y / (y ^ 2 * Real.sqrt y)) =
        8 * (h2.toReal * ((invY2 : ℝ) * (invSqrtY : ℝ)) -
          ((B_EVAL : ℝ) * hankelH2 y) * (((B_EVAL : ℝ) / y ^ 2) * ((B_EVAL : ℝ) / Real.sqrt y))) /
          ((B_EVAL : ℝ) ^ 2) := by
      field_simp [hBLO_pos.ne', hy_pos.ne', hsq_pos.ne']
    rw [hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
        abs_of_pos (sq_pos_of_pos hBLO_pos), div_le_iff₀ (sq_pos_of_pos hBLO_pos)]
    nlinarith [sq_pos_of_pos hBLO_pos]
  have hy2_sq_1024 : (1024 : ℝ) ≤ y ^ 2 * Real.sqrt y := by
    calc (1024 : ℝ) = 256 * 4 := by norm_num
      _ ≤ y ^ 2 * Real.sqrt y := mul_le_mul hy2 hsq4 (by norm_num) (sq_nonneg y)
  have hden1024 : (5000000 : ℝ) * 1024 ≤ 5000000 * y ^ 2 * Real.sqrt y := by
    calc (5000000 : ℝ) * 1024 ≤ 5000000 * (y ^ 2 * Real.sqrt y) :=
          mul_le_mul_of_nonneg_left hy2_sq_1024 (by norm_num)
      _ = 5000000 * y ^ 2 * Real.sqrt y := by ring
  have hwkb :
      |(B_EVAL : ℝ) * (8 * hankelH2 y / (y ^ 2 * Real.sqrt y)) - (B_EVAL : ℝ) * sphericalOmega 6 y| ≤
        1720 := by
    rw [← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm,
      sphericalOmega_six_eq_eight_besselJ_two_div hy_pos.ne']
    have hdiff_eq :
        8 * besselJ 2 y / y ^ 2 - 8 * hankelH2 y / (y ^ 2 * Real.sqrt y) =
        (8 / y ^ 2) * (besselJ 2 y - hankelH2 y / Real.sqrt y) := by
      field_simp [hy_pos.ne', hsq_pos.ne']
    have hsq_eq : besselJ 2 y - hankelH2 y / Real.sqrt y =
        (Real.sqrt y * besselJ 2 y - hankelH2 y) / Real.sqrt y := by
      field_simp [hsq_pos.ne']
    have hb0 : |besselJ 2 y - hankelH2 y / Real.sqrt y| ≤ 1 / (5000000 * Real.sqrt y) := by
      rw [hsq_eq, abs_div, abs_of_pos hsq_pos]
      exact (div_le_div_of_nonneg_right (abs_sqrt_mul_besselJ_two_sub_hankelH2_le hy16) hsq_pos.le).trans
        (by rw [div_div])
    have hb : |8 * besselJ 2 y / y ^ 2 - 8 * hankelH2 y / (y ^ 2 * Real.sqrt y)| ≤
        8 / (5000000 * 1024) := by
      rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : 0 < 8 / y ^ 2)]
      calc (8 / y ^ 2) * |besselJ 2 y - hankelH2 y / Real.sqrt y|
        _ ≤ (8 / y ^ 2) * (1 / (5000000 * Real.sqrt y)) :=
            mul_le_mul_of_nonneg_left hb0 (by positivity)
        _ = 8 / (5000000 * y ^ 2 * Real.sqrt y) := by ring
        _ ≤ 8 / (5000000 * 1024) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden1024
    calc (B_EVAL : ℝ) * |8 * besselJ 2 y / y ^ 2 - 8 * hankelH2 y / (y ^ 2 * Real.sqrt y)|
      _ ≤ (B_EVAL : ℝ) * (8 / (5000000 * 1024)) := mul_le_mul_of_nonneg_left hb hBLO_pos.le
      _ ≤ 1720 := by unfold B_EVAL; norm_num
  exact (((abs_sub_le _ _ _).trans (add_le_add_right (abs_sub_le _ _ _) _)).trans
    (add_le_add ht (add_le_add hq hwkb))).trans (by norm_num)

/-- **Arbitrary-Dimension `sphericalOmega` Recurrence Step Soundness (`d ≥ 4`)**:
bounds the fixed-point error of `Ω_{d + 2}(y) = d * (d - 2) * (Ω_d(y) - Ω_{d - 2}(y)) / y²`
in terms of the previous two errors `(ePrev, eCurr)`, `invY2 ≤ B_EVAL / yMinSq`, and any
envelope `|(B_EVAL : ℝ) * (Ω_d(y) - Ω_{d - 2}(y))| ≤ diffUb` (default `2 * B_EVAL`). -/
theorem sphericalOmegaStep_sound {d invY2 : Nat} {y yMinSq ePrev eCurr diffUb : ℝ}
    (hd : 4 ≤ d) (hy_pos : 0 < y) (_hyMinSq_pos : 0 < yMinSq)
    {omPrev omCurr : SInt}
    (homCurr_err : |omCurr.toReal - (B_EVAL : ℝ) * sphericalOmega d y| ≤ eCurr)
    (homPrev_err : |omPrev.toReal - (B_EVAL : ℝ) * sphericalOmega (d - 2) y| ≤ ePrev)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2)
    (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_ub : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / yMinSq)
    (hdiff_ub : |(B_EVAL : ℝ) * (sphericalOmega d y - sphericalOmega (d - 2) y)| ≤ diffUb) :
    |(sTdivNat (sMulNat (sAdd omCurr (sNeg omPrev)) (d * (d - 2) * invY2)) B_EVAL).toReal -
      (B_EVAL : ℝ) * sphericalOmega (d + 2) y| ≤
      1 + ((d * (d - 2) : Nat) : ℝ) *
        ((eCurr + ePrev) * ((B_EVAL : ℝ) / yMinSq) + 2 * diffUb + 2 * (eCurr + ePrev)) /
          (B_EVAL : ℝ) := by
  have hBLO_nat : 1 ≤ B_EVAL := by unfold B_EVAL; omega
  have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  have ht := abs_sTdivNat_sub_div_le (sMulNat (sAdd omCurr (sNeg omPrev)) (d * (d - 2) * invY2)) hBLO_nat
  rw [sMulNat_toReal, sAdd_toReal, sNeg_toReal] at ht
  simp only [Nat.cast_mul] at ht
  have hdiff_err :
      |(omCurr.toReal + -omPrev.toReal) -
        (B_EVAL : ℝ) * (sphericalOmega d y - sphericalOmega (d - 2) y)| ≤ eCurr + ePrev := by
    have h : (omCurr.toReal + -omPrev.toReal) -
          (B_EVAL : ℝ) * (sphericalOmega d y - sphericalOmega (d - 2) y) =
        (omCurr.toReal - (B_EVAL : ℝ) * sphericalOmega d y) -
          (omPrev.toReal - (B_EVAL : ℝ) * sphericalOmega (d - 2) y) := by ring
    rw [h]
    linarith [abs_sub (omCurr.toReal - (B_EVAL : ℝ) * sphericalOmega d y)
      (omPrev.toReal - (B_EVAL : ℝ) * sphericalOmega (d - 2) y)]
  have hiy2_err : |(invY2 : ℝ) - (B_EVAL : ℝ) / y ^ 2| ≤ 2 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hiy2_abs : |(invY2 : ℝ)| ≤ (B_EVAL : ℝ) / yMinSq := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hiy2_ub
  have hbi := bilinear_err hdiff_err hiy2_err hiy2_abs hdiff_ub
  have hom_id : sphericalOmega (d + 2) y =
      ((d * (d - 2) : Nat) : ℝ) * (sphericalOmega d y - sphericalOmega (d - 2) y) / y ^ 2 := by
    rw [eq_div_iff (sq_pos_of_pos hy_pos).ne', mul_comm, sq_mul_sphericalOmega_add_two hd y]
    push_cast; ring
  have hq :
      |((omCurr.toReal + -omPrev.toReal) * (((d * (d - 2) : Nat) : ℝ) * (invY2 : ℝ))) /
          (B_EVAL : ℝ) - (B_EVAL : ℝ) * sphericalOmega (d + 2) y| ≤
      ((d * (d - 2) : Nat) : ℝ) *
        ((eCurr + ePrev) * ((B_EVAL : ℝ) / yMinSq) + 2 * diffUb + 2 * (eCurr + ePrev)) /
          (B_EVAL : ℝ) := by
    rw [hom_id]
    have hrew :
        ((omCurr.toReal + -omPrev.toReal) * (((d * (d - 2) : Nat) : ℝ) * (invY2 : ℝ))) /
            (B_EVAL : ℝ) -
          (B_EVAL : ℝ) * (((d * (d - 2) : Nat) : ℝ) *
            (sphericalOmega d y - sphericalOmega (d - 2) y) / y ^ 2) =
        ((d * (d - 2) : Nat) : ℝ) *
          ((omCurr.toReal + -omPrev.toReal) * (invY2 : ℝ) -
            ((B_EVAL : ℝ) * (sphericalOmega d y - sphericalOmega (d - 2) y)) *
              ((B_EVAL : ℝ) / y ^ 2)) / (B_EVAL : ℝ) := by
      field_simp [hBLO_pos.ne', hy_pos.ne']
    rw [hrew, abs_div, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (d * (d - 2))), abs_of_pos hBLO_pos]
    have hbi' :
        |(omCurr.toReal + -omPrev.toReal) * (invY2 : ℝ) -
          ((B_EVAL : ℝ) * (sphericalOmega d y - sphericalOmega (d - 2) y)) *
            ((B_EVAL : ℝ) / y ^ 2)| ≤
          (eCurr + ePrev) * ((B_EVAL : ℝ) / yMinSq) + 2 * diffUb + 2 * (eCurr + ePrev) := by
      have he_nn : 0 ≤ eCurr + ePrev := (abs_nonneg _).trans hdiff_err
      linarith [hbi]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbi' (Nat.cast_nonneg _)) hBLO_pos.le
  push_cast at ht hq ⊢
  exact (abs_sub_le _ _ _).trans (add_le_add ht hq)

/-! ### 4. Dimension-Generic Near-Origin and Second-Derivative Envelopes (`d ≥ 2`) -/

/-- Near-origin quadratic deviation bound `|Ω_d(x) - 1| ≤ x² / (2 * d)` for all `d ≥ 2`. -/
theorem abs_sphericalOmega_sub_one_le {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    |sphericalOmega d x - 1| ≤ x ^ 2 / (2 * (d : ℝ)) := by
  have h := abs_sphericalOmega_sub_series_le hd 1 x
  unfold sphericalOmegaSeries at h
  simp only [Finset.sum_range_one, pow_zero, one_mul, mul_zero] at h
  have hc0 : sphericalOmegaCoeff d 0 = 1 := by simp [sphericalOmegaCoeff]
  have hc1 : sphericalOmegaCoeff d 1 = 1 / (2 * (d : ℝ)) := by
    simp [sphericalOmegaCoeff]
  rw [hc0, hc1] at h
  simpa [mul_one, pow_one, div_eq_mul_inv, mul_comm, mul_assoc] using h

/-- Second-derivative triangle bound `|Ω_d''(x)| ≤ |Ω_d(x)| + |Ω_{d+2}(x)|` for all `d ≥ 2`. -/
theorem abs_sphericalOmegaDeriv2_le_sum {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    |sphericalOmegaDeriv2 d x| ≤
      |sphericalOmega d x| + |sphericalOmega (d + 2) x| := by
  rw [sphericalOmegaDeriv2_eq hd x]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hfrac_nn : 0 ≤ ((d - 1 : ℕ) : ℝ) / (d : ℝ) := by positivity
  have hfrac_le : ((d - 1 : ℕ) : ℝ) / (d : ℝ) ≤ 1 := by
    rw [div_le_one hd_pos]
    exact_mod_cast Nat.sub_le d 1
  calc |-sphericalOmega d x + (((d - 1 : ℕ) : ℝ) / (d : ℝ)) * sphericalOmega (d + 2) x|
    _ ≤ |-sphericalOmega d x| + |(((d - 1 : ℕ) : ℝ) / (d : ℝ)) * sphericalOmega (d + 2) x| :=
        abs_add_le _ _
    _ = |sphericalOmega d x| + (((d - 1 : ℕ) : ℝ) / (d : ℝ)) * |sphericalOmega (d + 2) x| := by
        rw [abs_neg, abs_mul, abs_of_nonneg hfrac_nn]
    _ ≤ |sphericalOmega d x| + 1 * |sphericalOmega (d + 2) x| := by gcongr
    _ = |sphericalOmega d x| + |sphericalOmega (d + 2) x| := by rw [one_mul]

end

end TruthMines.Core.Verification.SphericalBesselHorner

end
