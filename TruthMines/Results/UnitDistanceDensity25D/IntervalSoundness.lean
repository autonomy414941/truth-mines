module

public import TruthMines.Core.Verification.SphericalDualLP
public import TruthMines.Core.Verification.SphericalBesselHorner
public import TruthMines.Core.Verification.TrigHornerSoundness
public import TruthMines.Core.Verification.BesselIntervalSoundness
public import TruthMines.Results.UnitDistanceDensity25D.IntervalChecker
public import TruthMines.Results.UnitDistanceDensity25D.SphericalProfiles
public import TruthMines.Results.UnitDistanceDensity25D.SpectralDual

/-!
# Soundness of the 25D Fixed-Point Spherical Bessel and Hypermetric Interval Verifier

Bridges the pure-`Nat` / `Bool` / `SInt` checks of `IntervalChecker.lean` to the real-analytic
25D dual profile `dualProfile25D` of `SpectralDual.lean`:

1. `realG_eq_w2_mul_realDual25D`: when `checkGlobalCert25D cert = true`, the doubled-scale radial
   sum `realG cert t` equals `2 * 10¹³ * realDual25D cert t` via
   `TruthMines.Core.Verification.SphericalDualLP.aggregatedRadii_eq_unit_sub_planarCuts`.
2. Zero-frequency normalization `1 ≤ realDual25D cert 0`, near-origin positivity on `(0, 1/2]`,
   monotone polynomial tail bounds `omUb25D_sound`, and `[tTail, ∞)` asymptotic tail positivity.
3. Rung-specific fixed-point evaluation error `≤ ulpErrOf d` (`66, 13, 3, 2, …, 2, 3` ulps at
   scale `B_EVAL = 2^40`) for `evalOmPair25D` across both the `(0, 40)` 70-term `2^136`-scale
   positive Horner regime and the `[40, ∞)` range-reduced trigonometric upward Bessel recurrence.
4. Second-order Lagrange Taylor midpoint soundness `checkMidpointAt25D_sound`, band chaining
   `checkBandChain25D_sound`, and the global density theorem
   `unitDistanceSupremeDensity_le_of_covered25D`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity25D

noncomputable section

open MeasureTheory
open TruthMines.Core.Verification.KernelFixedPoint
open TruthMines.Core.Geometry.TorusSpectralDual
open TruthMines.Core.Geometry.SphericalRotationalAverage
open TruthMines.Core.Verification.SphericalBesselChecker (rphUbNat errUbNat)
open TruthMines.Core.Verification.SphericalDualLP
  (radToReal toPlanarCut checkRationalRadius_unpack checkRationalRadius_bounds
   aggregatedRadii_eq_unit_sub_planarCuts sumAlpha_toReal)
open TruthMines.Core.Verification.SphericalBesselHorner
  (realPosHorner_le_rphUbNat errPosHorner_le_errUbNat evalSeriesUW_sound
   inv_powers_sound sphericalOmegaStep_sound
   abs_sphericalOmega_sub_one_le abs_sphericalOmegaDeriv2_le_sum)
open TruthMines.Core.Verification.BesselIntervalSoundness
  (allGeOne allGeOne_sound realPosHorner realPosHorner_nonneg realPosHorner_mono
   bilinear_err le_minNat_of_le glue_band_nonneg)
open TruthMines.UnitDistanceDensity23D
  (sphericalOmega_3_eq mul_sphericalOmegaDeriv_3 sphericalOmega_5_eq
   abs_sphericalOmega_3_le abs_sphericalOmega_5_le abs_sphericalOmega_7_le
   abs_sphericalOmega_9_le abs_sphericalOmega_11_le abs_sphericalOmega_13_le
   abs_sphericalOmega_15_le abs_sphericalOmega_17_le abs_sphericalOmega_19_le
   abs_sphericalOmega_21_le abs_sphericalOmega_23_le)

private theorem abs_sum12_le (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : ℝ) :
    |x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12| ≤
      |x1| + |x2| + |x3| + |x4| + |x5| + |x6| + |x7| + |x8| + |x9| + |x10| + |x11| + |x12| := by
  linarith [abs_add_le (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11) x12,
    abs_add_le (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10) x11,
    abs_add_le (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9) x10,
    abs_add_le (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8) x9,
    abs_add_le (x1 + x2 + x3 + x4 + x5 + x6 + x7) x8,
    abs_add_le (x1 + x2 + x3 + x4 + x5 + x6) x7,
    abs_add_le (x1 + x2 + x3 + x4 + x5) x6,
    abs_add_le (x1 + x2 + x3 + x4) x5,
    abs_add_le (x1 + x2 + x3) x4,
    abs_add_le (x1 + x2) x3,
    abs_add_le x1 x2]

/-! ## Section 1: Real Semantics and `checkGlobalCert25D` Aggregation Bridge -/

/-- Real hypermetric cut list corresponding to `cuts : List RawPlanarCut`. -/
def realCuts (cuts : List RawPlanarCut) : List PlanarHypermetricCut :=
  cuts.map toPlanarCut

/-- Real 25D dual profile associated with `cert : GlobalCert25D`. -/
def realDual25D (cert : GlobalCert25D) (t : ℝ) : ℝ :=
  dualProfile25D
    ((cert.bBoundNum : ℝ) / (W_DEN : ℝ))
    (cert.c25.toReal / (W_DEN : ℝ))
    (cert.c23.toReal / (W_DEN : ℝ))
    (cert.c21.toReal / (W_DEN : ℝ))
    (cert.c19.toReal / (W_DEN : ℝ))
    (cert.c17.toReal / (W_DEN : ℝ))
    (cert.c15.toReal / (W_DEN : ℝ))
    (cert.c13.toReal / (W_DEN : ℝ))
    (cert.c11.toReal / (W_DEN : ℝ))
    (cert.c9.toReal / (W_DEN : ℝ))
    (cert.c7.toReal / (W_DEN : ℝ))
    (cert.c5.toReal / (W_DEN : ℝ))
    (cert.c3.toReal / (W_DEN : ℝ))
    (realCuts cert.cuts) t

/-- Aggregated `Ω₂₅` sum over `rads` at doubled scale `W2_DEN = 2 * W_DEN`. -/
def realRadiiSum (rads : List RationalRadius) (t : ℝ) : ℝ :=
  match rads with
  | [] => 0
  | r :: rs => r.alpha.toReal * sphericalOmega 25 (radToReal r * t) + realRadiiSum rs t

private theorem realRadiiSum_eq_map_sum (rs : List RationalRadius) (t : ℝ) :
    realRadiiSum rs t =
      (rs.map fun r => r.alpha.toReal * sphericalOmega 25 (radToReal r * t)).sum := by
  induction rs with
  | nil => rfl
  | cons r rest ih => simp [realRadiiSum, ih]

/-- Doubled-scale (`W2_DEN = 2 * 10¹³`) real radial profile `G(t) = 2 * 10¹³ * H(t)`. -/
def realG (cert : GlobalCert25D) (t : ℝ) : ℝ :=
  (cert.zZeroScaled : ℝ) +
    (sMulNat cert.c3 2).toReal * sphericalOmega 3 t +
    (sMulNat cert.c5 2).toReal * sphericalOmega 5 t +
    (sMulNat cert.c7 2).toReal * sphericalOmega 7 t +
    (sMulNat cert.c9 2).toReal * sphericalOmega 9 t +
    (sMulNat cert.c11 2).toReal * sphericalOmega 11 t +
    (sMulNat cert.c13 2).toReal * sphericalOmega 13 t +
    (sMulNat cert.c15 2).toReal * sphericalOmega 15 t +
    (sMulNat cert.c17 2).toReal * sphericalOmega 17 t +
    (sMulNat cert.c19 2).toReal * sphericalOmega 19 t +
    (sMulNat cert.c21 2).toReal * sphericalOmega 21 t +
    (sMulNat cert.c23 2).toReal * sphericalOmega 23 t +
    realRadiiSum cert.rads t

private theorem unpack_checkGlobalCert25D {cert : GlobalCert25D}
    (hg : checkGlobalCert25D cert = true) :
    1 ≤ cert.tTail ∧
    cert.tTail ≤ T_TAIL_MAX ∧
    checkAllRadii cert.rads = true ∧
    countUnitRadii cert.rads = 1 ∧
    checkAllPlanarCuts cert.rads cert.cuts = true ∧
    (cert.zZeroScaled : ℝ) - (allCutsSumAt 0 cert.cuts).toReal = 2 * (cert.bBoundNum : ℝ) ∧
    checkRadiiAggregation (sMulNat cert.c25 2) cert.cuts 0 cert.rads = true ∧
    sGeNat (sAdd (sOfNat cert.zZeroScaled)
      (sAdd (sMulNat cert.c23 2) (sAdd (sMulNat cert.c21 2)
        (sAdd (sMulNat cert.c19 2) (sAdd (sMulNat cert.c17 2)
          (sAdd (sMulNat cert.c15 2) (sAdd (sMulNat cert.c13 2)
            (sAdd (sMulNat cert.c11 2) (sAdd (sMulNat cert.c9 2)
              (sAdd (sMulNat cert.c7 2) (sAdd (sMulNat cert.c5 2)
                (sAdd (sMulNat cert.c3 2) (sumAlpha cert.rads))))))))))))) W2_DEN = true ∧
    calcMQuadUb25D (sMulNat cert.c3 2).mag (sMulNat cert.c5 2).mag (sMulNat cert.c7 2).mag
      (sMulNat cert.c9 2).mag (sMulNat cert.c11 2).mag (sMulNat cert.c13 2).mag
      (sMulNat cert.c15 2).mag (sMulNat cert.c17 2).mag (sMulNat cert.c19 2).mag
      (sMulNat cert.c21 2).mag (sMulNat cert.c23 2).mag cert.rads ≤ cert.mQuadUb ∧
    cert.mQuadUb ≤ Nat.mul 4 W2_DEN ∧
    calcSmallRQuad2 cert.rads ≤ cert.smallRQuad2 ∧
    calcUnitA2Mag cert.rads ≤ cert.unitA2Mag ∧
    Nat.add (Nat.mul 66 (sMulNat cert.c3 2).mag)
      (Nat.add (Nat.mul 13 (sMulNat cert.c5 2).mag)
        (Nat.add (Nat.mul 3 (sMulNat cert.c7 2).mag)
          (Nat.add
            (Nat.mul 2
              (Nat.add (sMulNat cert.c9 2).mag
                (Nat.add (sMulNat cert.c11 2).mag
                  (Nat.add (sMulNat cert.c13 2).mag
                    (Nat.add (sMulNat cert.c15 2).mag
                      (Nat.add (sMulNat cert.c17 2).mag
                        (Nat.add (sMulNat cert.c19 2).mag
                          (Nat.add (sMulNat cert.c21 2).mag (sMulNat cert.c23 2).mag))))))))
            (Nat.mul 3 (sumAlphaMag cert.rads))))) ≤ cert.errG ∧
    Nat.add (Nat.mul 2626 (sMulNat cert.c3 2).mag)
      (Nat.add (Nat.mul 237 (sMulNat cert.c5 2).mag)
        (Nat.add (Nat.mul 80 (sMulNat cert.c7 2).mag)
          (Nat.add (Nat.mul 35 (sMulNat cert.c9 2).mag)
            (Nat.add (Nat.mul 36 (sMulNat cert.c11 2).mag)
              (Nat.add (Nat.mul 44 (sMulNat cert.c13 2).mag)
                (Nat.add (Nat.mul 52 (sMulNat cert.c15 2).mag)
                  (Nat.add (Nat.mul 60 (sMulNat cert.c17 2).mag)
                    (Nat.add (Nat.mul 68 (sMulNat cert.c19 2).mag)
                      (Nat.add (Nat.mul 76 (sMulNat cert.c21 2).mag)
                        (Nat.add (Nat.mul 84 (sMulNat cert.c23 2).mag)
                                 (Nat.mul 115 (sumAlphaMag cert.rads)))))))))))) ≤ cert.errL ∧
    calcTailUb25D (sMulNat cert.c3 2).mag (sMulNat cert.c5 2).mag (sMulNat cert.c7 2).mag
      (sMulNat cert.c9 2).mag (sMulNat cert.c11 2).mag (sMulNat cert.c13 2).mag
      (sMulNat cert.c15 2).mag (sMulNat cert.c17 2).mag (sMulNat cert.c19 2).mag
      (sMulNat cert.c21 2).mag (sMulNat cert.c23 2).mag cert.tTail cert.rads ≤ cert.zZeroScaled := by
  unfold checkGlobalCert25D at hg
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hg
  rcases hg with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  have h6_eq := sEq_sound h6
  simp only [sSub_toReal, sOfNat_toReal, nat_mul_def, Nat.cast_mul, Nat.cast_ofNat] at h6_eq
  exact ⟨h1, h2, h3, h4, h5, h6_eq, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem realG_eq_w2_mul_realDual25D {cert : GlobalCert25D}
    (hg : checkGlobalCert25D cert = true) (t : ℝ) :
    realG cert t = (W2_DEN : ℝ) * realDual25D cert t := by
  rcases unpack_checkGlobalCert25D hg with
    ⟨_, _, hall, hunit, hcuts, hz0, hagg, _, _, _, _, _, _, _, _⟩
  have hcore := aggregatedRadii_eq_unit_sub_planarCuts
    (sphericalOmega 25) (sphericalOmega_zero 25) (sMulNat cert.c25 2)
    hall hunit hcuts hagg t
  unfold realG realDual25D
  rw [realRadiiSum_eq_map_sum, dualProfile25D_eq, hcore]
  have hmap :
      ((realCuts cert.cuts).map fun C => C.weight * C.responseOf (sphericalOmega 25) t) =
        cert.cuts.map (fun c => (toPlanarCut c).weight *
          (toPlanarCut c).responseOf (sphericalOmega 25) t) := by
    unfold realCuts; rw [List.map_map]; rfl
  rw [hmap]
  simp only [sMulNat_toReal, Nat.cast_ofNat]
  have hw2_eq : (W2_DEN : ℝ) = 2 * (W_DEN : ℝ) := by unfold W2_DEN W_DEN; norm_num
  have hW_ne : (W_DEN : ℝ) ≠ 0 := by unfold W_DEN; norm_num
  have hlin :
      (W2_DEN : ℝ) *
        ((cert.bBoundNum : ℝ) / (W_DEN : ℝ) +
          cert.c25.toReal / (W_DEN : ℝ) * sphericalOmega 25 t +
          cert.c23.toReal / (W_DEN : ℝ) * sphericalOmega 23 t +
          cert.c21.toReal / (W_DEN : ℝ) * sphericalOmega 21 t +
          cert.c19.toReal / (W_DEN : ℝ) * sphericalOmega 19 t +
          cert.c17.toReal / (W_DEN : ℝ) * sphericalOmega 17 t +
          cert.c15.toReal / (W_DEN : ℝ) * sphericalOmega 15 t +
          cert.c13.toReal / (W_DEN : ℝ) * sphericalOmega 13 t +
          cert.c11.toReal / (W_DEN : ℝ) * sphericalOmega 11 t +
          cert.c9.toReal / (W_DEN : ℝ) * sphericalOmega 9 t +
          cert.c7.toReal / (W_DEN : ℝ) * sphericalOmega 7 t +
          cert.c5.toReal / (W_DEN : ℝ) * sphericalOmega 5 t +
          cert.c3.toReal / (W_DEN : ℝ) * sphericalOmega 3 t -
          (cert.cuts.map fun c =>
            (toPlanarCut c).weight * (toPlanarCut c).responseOf (sphericalOmega 25) t).sum) =
      2 * (cert.bBoundNum : ℝ) +
        cert.c25.toReal * 2 * sphericalOmega 25 t +
        cert.c23.toReal * 2 * sphericalOmega 23 t +
        cert.c21.toReal * 2 * sphericalOmega 21 t +
        cert.c19.toReal * 2 * sphericalOmega 19 t +
        cert.c17.toReal * 2 * sphericalOmega 17 t +
        cert.c15.toReal * 2 * sphericalOmega 15 t +
        cert.c13.toReal * 2 * sphericalOmega 13 t +
        cert.c11.toReal * 2 * sphericalOmega 11 t +
        cert.c9.toReal * 2 * sphericalOmega 9 t +
        cert.c7.toReal * 2 * sphericalOmega 7 t +
        cert.c5.toReal * 2 * sphericalOmega 5 t +
        cert.c3.toReal * 2 * sphericalOmega 3 t -
        (W2_DEN : ℝ) *
          (cert.cuts.map fun c =>
            (toPlanarCut c).weight * (toPlanarCut c).responseOf (sphericalOmega 25) t).sum := by
    rw [hw2_eq]; field_simp [hW_ne]
  linarith [hz0, hlin]

/-! ## Section 2: Zero-Frequency `H(0) ≥ 1`, Near-Origin `(0, 1/2]`, and `[tTail, ∞)` Tail Bounds -/

private theorem realRadiiSum_zero (rs : List RationalRadius) :
    realRadiiSum rs 0 = (sumAlpha rs).toReal := by
  rw [realRadiiSum_eq_map_sum]
  simp only [mul_zero, sphericalOmega_zero, mul_one, sumAlpha_toReal]

theorem realG_zero_ge {cert : GlobalCert25D} (hg : checkGlobalCert25D cert = true) :
    (W2_DEN : ℝ) ≤ realG cert 0 := by
  rcases unpack_checkGlobalCert25D hg with
    ⟨_, _, _, _, _, _, _, hg0, _, _, _, _, _, _, _⟩
  have hge := sGeNat_sound hg0
  simp only [sAdd_toReal, sOfNat_toReal] at hge
  unfold realG
  simp only [sphericalOmega_zero, mul_one, realRadiiSum_zero]
  linarith

theorem realDual25D_zero_ge_one {cert : GlobalCert25D} (hg : checkGlobalCert25D cert = true) :
    1 ≤ realDual25D cert 0 := by
  have h1 := realG_zero_ge hg
  rw [realG_eq_w2_mul_realDual25D hg 0] at h1
  have hw2 : (0 : ℝ) < (W2_DEN : ℝ) := by unfold W2_DEN; positivity
  nlinarith

private theorem sumRadiiQuadUb25D_sound {t : ℝ} (ht0 : 0 < t) (ht_half : t ≤ 1 / 2) :
    ∀ (rs : List RationalRadius),
      checkAllRadii rs = true →
      4 * |realRadiiSum rs t - realRadiiSum rs 0| ≤ (sumRadiiQuadUb25D rs : ℝ)
  | [], _ => by simp [realRadiiSum, sumRadiiQuadUb25D]
  | r :: rs, hall => by
    unfold checkAllRadii at hall
    rw [Bool.and_eq_true] at hall
    have hr := checkRationalRadius_unpack hall.1
    have ih := sumRadiiQuadUb25D_sound ht0 ht_half rs hall.2
    simp only [realRadiiSum, mul_zero, sphericalOmega_zero,
      mul_one, sumRadiiQuadUb25D, nat_add_def, nat_mul_def, Nat.cast_add]
    change 4 * |(r.alpha.toReal * sphericalOmega 25 (radToReal r * t) + realRadiiSum rs t) -
        (r.alpha.toReal + realRadiiSum rs 0)| ≤ _
    have hsplit :
        (r.alpha.toReal * sphericalOmega 25 (radToReal r * t) + realRadiiSum rs t) -
          (r.alpha.toReal + realRadiiSum rs 0) =
        r.alpha.toReal * (sphericalOmega 25 (radToReal r * t) - 1) +
          (realRadiiSum rs t - realRadiiSum rs 0) := by ring
    rw [hsplit]
    have htri :
        4 * |r.alpha.toReal * (sphericalOmega 25 (radToReal r * t) - 1) +
            (realRadiiSum rs t - realRadiiSum rs 0)| ≤
          4 * |r.alpha.toReal * (sphericalOmega 25 (radToReal r * t) - 1)| +
            4 * |realRadiiSum rs t - realRadiiSum rs 0| := by
      linarith [abs_add_le
        (r.alpha.toReal * (sphericalOmega 25 (radToReal r * t) - 1))
        (realRadiiSum rs t - realRadiiSum rs 0)]
    refine htri.trans (add_le_add ?_ ih)
    rw [abs_mul, abs_sInt_toReal]
    have ht2 : 4 * t ^ 2 ≤ 1 := by nlinarith
    have hom := abs_sphericalOmega_sub_one_le (d := 25) (by omega) (radToReal r * t)
    have hden_pos : (0 : ℝ) < (r.rDen : ℝ) := by exact_mod_cast hr.2.1
    have hden_nat : 1 ≤ 50 * (r.rDen * r.rDen) :=
      Nat.mul_pos (by omega) (Nat.mul_pos hr.2.1 hr.2.1)
    calc 4 * ((r.alpha.mag : ℝ) * |sphericalOmega 25 (radToReal r * t) - 1|)
      _ ≤ 4 * ((r.alpha.mag : ℝ) * ((radToReal r * t) ^ 2 / (2 * (25 : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hom (Nat.cast_nonneg _)) (by norm_num)
      _ = ((r.alpha.mag : ℝ) * ((r.rNum : ℝ) * (r.rNum : ℝ)) * (4 * t ^ 2)) /
            (50 * ((r.rDen : ℝ) * (r.rDen : ℝ))) := by
          unfold radToReal; field_simp [hden_pos.ne']; ring
      _ ≤ ((r.alpha.mag : ℝ) * ((r.rNum : ℝ) * (r.rNum : ℝ)) * 1) /
            (50 * ((r.rDen : ℝ) * (r.rDen : ℝ))) := by gcongr
      _ = ((r.alpha.mag * (r.rNum * r.rNum) : Nat) : ℝ) /
            ((50 * (r.rDen * r.rDen) : Nat) : ℝ) := by push_cast; ring
      _ ≤ (cdivNat (r.alpha.mag * (r.rNum * r.rNum)) (50 * (r.rDen * r.rDen)) : ℝ) :=
          div_le_cdivNat _ _ hden_nat

theorem realG_nonneg_near_origin {cert : GlobalCert25D} (hg : checkGlobalCert25D cert = true)
    {t : ℝ} (ht0 : 0 < t) (ht_half : t ≤ 1 / 2) :
    0 ≤ realG cert t := by
  have hg0 := realG_zero_ge hg
  rcases unpack_checkGlobalCert25D hg with
    ⟨_, _, hall, _, _, _, _, _, hm1, hm2, _, _, _, _, _⟩
  have ht2 : 4 * t ^ 2 ≤ 1 := by nlinarith
  have rung_bound : ∀ (a : SInt) (d : Nat), 2 ≤ d →
      4 * |a.toReal * sphericalOmega d t - a.toReal * sphericalOmega d 0| ≤
        (cdivNat a.mag (2 * d) : ℝ) := by
    intro a d hd
    have hsub1 : a.toReal * sphericalOmega d t - a.toReal * sphericalOmega d 0 =
        a.toReal * (sphericalOmega d t - 1) := by rw [sphericalOmega_zero]; ring
    rw [hsub1, abs_mul, abs_sInt_toReal]
    have hom := abs_sphericalOmega_sub_one_le hd t
    have hd_pos : 1 ≤ 2 * d := by omega
    calc 4 * ((a.mag : ℝ) * |sphericalOmega d t - 1|)
      _ ≤ 4 * ((a.mag : ℝ) * (t ^ 2 / (2 * (d : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hom (Nat.cast_nonneg _)) (by norm_num)
      _ = ((a.mag : ℝ) * (4 * t ^ 2)) / (2 * (d : ℝ)) := by ring
      _ ≤ ((a.mag : ℝ) * 1) / (2 * (d : ℝ)) := by gcongr
      _ = (a.mag : ℝ) / ((2 * d : Nat) : ℝ) := by push_cast; ring
      _ ≤ (cdivNat a.mag (2 * d) : ℝ) := div_le_cdivNat _ _ hd_pos
  have hb3 := rung_bound (sMulNat cert.c3 2) 3 (by omega)
  have hb5 := rung_bound (sMulNat cert.c5 2) 5 (by omega)
  have hb7 := rung_bound (sMulNat cert.c7 2) 7 (by omega)
  have hb9 := rung_bound (sMulNat cert.c9 2) 9 (by omega)
  have hb11 := rung_bound (sMulNat cert.c11 2) 11 (by omega)
  have hb13 := rung_bound (sMulNat cert.c13 2) 13 (by omega)
  have hb15 := rung_bound (sMulNat cert.c15 2) 15 (by omega)
  have hb17 := rung_bound (sMulNat cert.c17 2) 17 (by omega)
  have hb19 := rung_bound (sMulNat cert.c19 2) 19 (by omega)
  have hb21 := rung_bound (sMulNat cert.c21 2) 21 (by omega)
  have hb23 := rung_bound (sMulNat cert.c23 2) 23 (by omega)
  have hbr := sumRadiiQuadUb25D_sound ht0 ht_half cert.rads hall
  have hdiff :
      realG cert t - realG cert 0 =
        ((sMulNat cert.c3 2).toReal * sphericalOmega 3 t -
          (sMulNat cert.c3 2).toReal * sphericalOmega 3 0) +
        ((sMulNat cert.c5 2).toReal * sphericalOmega 5 t -
          (sMulNat cert.c5 2).toReal * sphericalOmega 5 0) +
        ((sMulNat cert.c7 2).toReal * sphericalOmega 7 t -
          (sMulNat cert.c7 2).toReal * sphericalOmega 7 0) +
        ((sMulNat cert.c9 2).toReal * sphericalOmega 9 t -
          (sMulNat cert.c9 2).toReal * sphericalOmega 9 0) +
        ((sMulNat cert.c11 2).toReal * sphericalOmega 11 t -
          (sMulNat cert.c11 2).toReal * sphericalOmega 11 0) +
        ((sMulNat cert.c13 2).toReal * sphericalOmega 13 t -
          (sMulNat cert.c13 2).toReal * sphericalOmega 13 0) +
        ((sMulNat cert.c15 2).toReal * sphericalOmega 15 t -
          (sMulNat cert.c15 2).toReal * sphericalOmega 15 0) +
        ((sMulNat cert.c17 2).toReal * sphericalOmega 17 t -
          (sMulNat cert.c17 2).toReal * sphericalOmega 17 0) +
        ((sMulNat cert.c19 2).toReal * sphericalOmega 19 t -
          (sMulNat cert.c19 2).toReal * sphericalOmega 19 0) +
        ((sMulNat cert.c21 2).toReal * sphericalOmega 21 t -
          (sMulNat cert.c21 2).toReal * sphericalOmega 21 0) +
        ((sMulNat cert.c23 2).toReal * sphericalOmega 23 t -
          (sMulNat cert.c23 2).toReal * sphericalOmega 23 0) +
        (realRadiiSum cert.rads t - realRadiiSum cert.rads 0) := by
    unfold realG; ring
  have habs : 4 * |realG cert t - realG cert 0| ≤
      (calcMQuadUb25D (sMulNat cert.c3 2).mag (sMulNat cert.c5 2).mag (sMulNat cert.c7 2).mag
        (sMulNat cert.c9 2).mag (sMulNat cert.c11 2).mag (sMulNat cert.c13 2).mag
        (sMulNat cert.c15 2).mag (sMulNat cert.c17 2).mag (sMulNat cert.c19 2).mag
        (sMulNat cert.c21 2).mag (sMulNat cert.c23 2).mag cert.rads : ℝ) := by
    rw [hdiff]
    unfold calcMQuadUb25D
    simp only [nat_add_def, Nat.cast_add]
    have h6 : 2 * 3 = 6 := rfl
    have h10 : 2 * 5 = 10 := rfl
    have h14 : 2 * 7 = 14 := rfl
    have h18 : 2 * 9 = 18 := rfl
    have h22 : 2 * 11 = 22 := rfl
    have h26 : 2 * 13 = 26 := rfl
    have h30 : 2 * 15 = 30 := rfl
    have h34 : 2 * 17 = 34 := rfl
    have h38 : 2 * 19 = 38 := rfl
    have h42 : 2 * 21 = 42 := rfl
    have h46 : 2 * 23 = 46 := rfl
    rw [h6] at hb3; rw [h10] at hb5; rw [h14] at hb7; rw [h18] at hb9; rw [h22] at hb11
    rw [h26] at hb13; rw [h30] at hb15; rw [h34] at hb17; rw [h38] at hb19; rw [h42] at hb21
    rw [h46] at hb23
    have htri := abs_sum12_le
      ((sMulNat cert.c3 2).toReal * sphericalOmega 3 t - (sMulNat cert.c3 2).toReal * sphericalOmega 3 0)
      ((sMulNat cert.c5 2).toReal * sphericalOmega 5 t - (sMulNat cert.c5 2).toReal * sphericalOmega 5 0)
      ((sMulNat cert.c7 2).toReal * sphericalOmega 7 t - (sMulNat cert.c7 2).toReal * sphericalOmega 7 0)
      ((sMulNat cert.c9 2).toReal * sphericalOmega 9 t - (sMulNat cert.c9 2).toReal * sphericalOmega 9 0)
      ((sMulNat cert.c11 2).toReal * sphericalOmega 11 t - (sMulNat cert.c11 2).toReal * sphericalOmega 11 0)
      ((sMulNat cert.c13 2).toReal * sphericalOmega 13 t - (sMulNat cert.c13 2).toReal * sphericalOmega 13 0)
      ((sMulNat cert.c15 2).toReal * sphericalOmega 15 t - (sMulNat cert.c15 2).toReal * sphericalOmega 15 0)
      ((sMulNat cert.c17 2).toReal * sphericalOmega 17 t - (sMulNat cert.c17 2).toReal * sphericalOmega 17 0)
      ((sMulNat cert.c19 2).toReal * sphericalOmega 19 t - (sMulNat cert.c19 2).toReal * sphericalOmega 19 0)
      ((sMulNat cert.c21 2).toReal * sphericalOmega 21 t - (sMulNat cert.c21 2).toReal * sphericalOmega 21 0)
      ((sMulNat cert.c23 2).toReal * sphericalOmega 23 t - (sMulNat cert.c23 2).toReal * sphericalOmega 23 0)
      (realRadiiSum cert.rads t - realRadiiSum cert.rads 0)
    linarith
  have hm_cast :
      (calcMQuadUb25D (sMulNat cert.c3 2).mag (sMulNat cert.c5 2).mag (sMulNat cert.c7 2).mag
        (sMulNat cert.c9 2).mag (sMulNat cert.c11 2).mag (sMulNat cert.c13 2).mag
        (sMulNat cert.c15 2).mag (sMulNat cert.c17 2).mag (sMulNat cert.c19 2).mag
        (sMulNat cert.c21 2).mag (sMulNat cert.c23 2).mag cert.rads : ℝ) ≤
      4 * (W2_DEN : ℝ) := by
    simp only [nat_mul_def] at hm2
    exact_mod_cast (hm1.trans hm2)
  have habs1 : |realG cert t - realG cert 0| ≤ (W2_DEN : ℝ) := by linarith
  linarith [(abs_le.mp habs1).1]

/-! ### Monotone Polynomial Tail Envelopes (`omUb25D_sound` and `realG_nonneg_tail`) -/

private theorem inv_pow_le_of_le {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) (m : Nat) :
    1 / x ^ m ≤ 1 / y ^ m :=
  one_div_le_one_div_of_le (pow_pos hy m) (pow_le_pow_left₀ hy.le hyx m)

private theorem abs_om3_le_of_ge {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    |sphericalOmega 3 x| ≤ 1 / y :=
  (abs_sphericalOmega_3_le (hy.trans_le hyx)).trans (one_div_le_one_div_of_le hy hyx)

private theorem abs_om5_le_of_ge {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    |sphericalOmega 5 x| ≤ 3 * (y + 1) / y ^ 3 := by
  have hx : 0 < x := hy.trans_le hyx
  refine (abs_sphericalOmega_5_le hx).trans ?_
  have h1 : 3 * (x + 1) / x ^ 3 = 3 * (1 / x ^ 2 + 1 / x ^ 3) := by field_simp [hx.ne']
  have h2 : 3 * (y + 1) / y ^ 3 = 3 * (1 / y ^ 2 + 1 / y ^ 3) := by field_simp [hy.ne']
  rw [h1, h2]
  linarith [inv_pow_le_of_le hy hyx 2, inv_pow_le_of_le hy hyx 3]

private theorem abs_om7_le_of_ge {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    |sphericalOmega 7 x| ≤ 15 * (y ^ 2 + 3 * y + 3) / y ^ 5 := by
  have hx : 0 < x := hy.trans_le hyx
  refine (abs_sphericalOmega_7_le hx).trans ?_
  have h1 : 15 * (x ^ 2 + 3 * x + 3) / x ^ 5 =
      15 * (1 / x ^ 3 + 3 * (1 / x ^ 4) + 3 * (1 / x ^ 5)) := by field_simp [hx.ne']
  have h2 : 15 * (y ^ 2 + 3 * y + 3) / y ^ 5 =
      15 * (1 / y ^ 3 + 3 * (1 / y ^ 4) + 3 * (1 / y ^ 5)) := by field_simp [hy.ne']
  rw [h1, h2]
  linarith [inv_pow_le_of_le hy hyx 3, inv_pow_le_of_le hy hyx 4, inv_pow_le_of_le hy hyx 5]

private theorem abs_om9_le_of_ge {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    |sphericalOmega 9 x| ≤ 105 * (y ^ 3 + 6 * y ^ 2 + 15 * y + 15) / y ^ 7 := by
  have hx : 0 < x := hy.trans_le hyx
  refine (abs_sphericalOmega_9_le hx).trans ?_
  have h1 : 105 * (x ^ 3 + 6 * x ^ 2 + 15 * x + 15) / x ^ 7 =
      105 * (1 / x ^ 4 + 6 * (1 / x ^ 5) + 15 * (1 / x ^ 6) + 15 * (1 / x ^ 7)) := by
    field_simp [hx.ne']
  have h2 : 105 * (y ^ 3 + 6 * y ^ 2 + 15 * y + 15) / y ^ 7 =
      105 * (1 / y ^ 4 + 6 * (1 / y ^ 5) + 15 * (1 / y ^ 6) + 15 * (1 / y ^ 7)) := by
    field_simp [hy.ne']
  rw [h1, h2]
  linarith [inv_pow_le_of_le hy hyx 4, inv_pow_le_of_le hy hyx 5,
    inv_pow_le_of_le hy hyx 6, inv_pow_le_of_le hy hyx 7]

private theorem abs_om11_le_of_ge {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    |sphericalOmega 11 x| ≤
      945 * (y ^ 4 + 10 * y ^ 3 + 45 * y ^ 2 + 105 * y + 105) / y ^ 9 := by
  have hx : 0 < x := hy.trans_le hyx
  refine (abs_sphericalOmega_11_le hx).trans ?_
  have h1 : 945 * (x ^ 4 + 10 * x ^ 3 + 45 * x ^ 2 + 105 * x + 105) / x ^ 9 =
      945 * (1 / x ^ 5 + 10 * (1 / x ^ 6) + 45 * (1 / x ^ 7) +
        105 * (1 / x ^ 8) + 105 * (1 / x ^ 9)) := by field_simp [hx.ne']
  have h2 : 945 * (y ^ 4 + 10 * y ^ 3 + 45 * y ^ 2 + 105 * y + 105) / y ^ 9 =
      945 * (1 / y ^ 5 + 10 * (1 / y ^ 6) + 45 * (1 / y ^ 7) +
        105 * (1 / y ^ 8) + 105 * (1 / y ^ 9)) := by field_simp [hy.ne']
  rw [h1, h2]
  linarith [inv_pow_le_of_le hy hyx 5, inv_pow_le_of_le hy hyx 6,
    inv_pow_le_of_le hy hyx 7, inv_pow_le_of_le hy hyx 8, inv_pow_le_of_le hy hyx 9]

private theorem abs_om13_le_of_ge {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    |sphericalOmega 13 x| ≤
      10395 * (y ^ 5 + 15 * y ^ 4 + 105 * y ^ 3 + 420 * y ^ 2 + 945 * y + 945) / y ^ 11 := by
  have hx : 0 < x := hy.trans_le hyx
  refine (abs_sphericalOmega_13_le hx).trans ?_
  have h1 : 10395 * (x ^ 5 + 15 * x ^ 4 + 105 * x ^ 3 + 420 * x ^ 2 + 945 * x + 945) / x ^ 11 =
      10395 * (1 / x ^ 6 + 15 * (1 / x ^ 7) + 105 * (1 / x ^ 8) +
        420 * (1 / x ^ 9) + 945 * (1 / x ^ 10) + 945 * (1 / x ^ 11)) := by field_simp [hx.ne']
  have h2 : 10395 * (y ^ 5 + 15 * y ^ 4 + 105 * y ^ 3 + 420 * y ^ 2 + 945 * y + 945) / y ^ 11 =
      10395 * (1 / y ^ 6 + 15 * (1 / y ^ 7) + 105 * (1 / y ^ 8) +
        420 * (1 / y ^ 9) + 945 * (1 / y ^ 10) + 945 * (1 / y ^ 11)) := by field_simp [hy.ne']
  rw [h1, h2]
  linarith [inv_pow_le_of_le hy hyx 6, inv_pow_le_of_le hy hyx 7,
    inv_pow_le_of_le hy hyx 8, inv_pow_le_of_le hy hyx 9,
    inv_pow_le_of_le hy hyx 10, inv_pow_le_of_le hy hyx 11]

private theorem abs_om15_le_of_ge {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    |sphericalOmega 15 x| ≤
      135135 * (y ^ 6 + 21 * y ^ 5 + 210 * y ^ 4 + 1260 * y ^ 3 +
        4725 * y ^ 2 + 10395 * y + 10395) / y ^ 13 := by
  have hx : 0 < x := hy.trans_le hyx
  refine (abs_sphericalOmega_15_le hx).trans ?_
  have h1 : 135135 * (x ^ 6 + 21 * x ^ 5 + 210 * x ^ 4 + 1260 * x ^ 3 +
        4725 * x ^ 2 + 10395 * x + 10395) / x ^ 13 =
      135135 * (1 / x ^ 7 + 21 * (1 / x ^ 8) + 210 * (1 / x ^ 9) +
        1260 * (1 / x ^ 10) + 4725 * (1 / x ^ 11) +
        10395 * (1 / x ^ 12) + 10395 * (1 / x ^ 13)) := by field_simp [hx.ne']
  have h2 : 135135 * (y ^ 6 + 21 * y ^ 5 + 210 * y ^ 4 + 1260 * y ^ 3 +
        4725 * y ^ 2 + 10395 * y + 10395) / y ^ 13 =
      135135 * (1 / y ^ 7 + 21 * (1 / y ^ 8) + 210 * (1 / y ^ 9) +
        1260 * (1 / y ^ 10) + 4725 * (1 / y ^ 11) +
        10395 * (1 / y ^ 12) + 10395 * (1 / y ^ 13)) := by field_simp [hy.ne']
  rw [h1, h2]
  linarith [inv_pow_le_of_le hy hyx 7, inv_pow_le_of_le hy hyx 8,
    inv_pow_le_of_le hy hyx 9, inv_pow_le_of_le hy hyx 10,
    inv_pow_le_of_le hy hyx 11, inv_pow_le_of_le hy hyx 12, inv_pow_le_of_le hy hyx 13]

private theorem abs_om17_le_of_ge {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    |sphericalOmega 17 x| ≤
      2027025 * (y ^ 7 + 28 * y ^ 6 + 378 * y ^ 5 + 3150 * y ^ 4 +
        17325 * y ^ 3 + 62370 * y ^ 2 + 135135 * y + 135135) / y ^ 15 := by
  have hx : 0 < x := hy.trans_le hyx
  refine (abs_sphericalOmega_17_le hx).trans ?_
  have h1 : 2027025 * (x ^ 7 + 28 * x ^ 6 + 378 * x ^ 5 + 3150 * x ^ 4 +
        17325 * x ^ 3 + 62370 * x ^ 2 + 135135 * x + 135135) / x ^ 15 =
      2027025 * (1 / x ^ 8 + 28 * (1 / x ^ 9) + 378 * (1 / x ^ 10) +
        3150 * (1 / x ^ 11) + 17325 * (1 / x ^ 12) + 62370 * (1 / x ^ 13) +
        135135 * (1 / x ^ 14) + 135135 * (1 / x ^ 15)) := by field_simp [hx.ne']
  have h2 : 2027025 * (y ^ 7 + 28 * y ^ 6 + 378 * y ^ 5 + 3150 * y ^ 4 +
        17325 * y ^ 3 + 62370 * y ^ 2 + 135135 * y + 135135) / y ^ 15 =
      2027025 * (1 / y ^ 8 + 28 * (1 / y ^ 9) + 378 * (1 / y ^ 10) +
        3150 * (1 / y ^ 11) + 17325 * (1 / y ^ 12) + 62370 * (1 / y ^ 13) +
        135135 * (1 / y ^ 14) + 135135 * (1 / y ^ 15)) := by field_simp [hy.ne']
  rw [h1, h2]
  linarith [inv_pow_le_of_le hy hyx 8, inv_pow_le_of_le hy hyx 9,
    inv_pow_le_of_le hy hyx 10, inv_pow_le_of_le hy hyx 11,
    inv_pow_le_of_le hy hyx 12, inv_pow_le_of_le hy hyx 13,
    inv_pow_le_of_le hy hyx 14, inv_pow_le_of_le hy hyx 15]

private theorem abs_om19_le_of_ge {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    |sphericalOmega 19 x| ≤
      34459425 * (y ^ 8 + 36 * y ^ 7 + 630 * y ^ 6 + 6930 * y ^ 5 + 51975 * y ^ 4 +
        270270 * y ^ 3 + 945945 * y ^ 2 + 2027025 * y + 2027025) / y ^ 17 := by
  have hx : 0 < x := hy.trans_le hyx
  refine (abs_sphericalOmega_19_le hx).trans ?_
  have h1 : 34459425 * (x ^ 8 + 36 * x ^ 7 + 630 * x ^ 6 + 6930 * x ^ 5 + 51975 * x ^ 4 +
        270270 * x ^ 3 + 945945 * x ^ 2 + 2027025 * x + 2027025) / x ^ 17 =
      34459425 * (1 / x ^ 9 + 36 * (1 / x ^ 10) + 630 * (1 / x ^ 11) +
        6930 * (1 / x ^ 12) + 51975 * (1 / x ^ 13) + 270270 * (1 / x ^ 14) +
        945945 * (1 / x ^ 15) + 2027025 * (1 / x ^ 16) + 2027025 * (1 / x ^ 17)) := by
    field_simp [hx.ne']
  have h2 : 34459425 * (y ^ 8 + 36 * y ^ 7 + 630 * y ^ 6 + 6930 * y ^ 5 + 51975 * y ^ 4 +
        270270 * y ^ 3 + 945945 * y ^ 2 + 2027025 * y + 2027025) / y ^ 17 =
      34459425 * (1 / y ^ 9 + 36 * (1 / y ^ 10) + 630 * (1 / y ^ 11) +
        6930 * (1 / y ^ 12) + 51975 * (1 / y ^ 13) + 270270 * (1 / y ^ 14) +
        945945 * (1 / y ^ 15) + 2027025 * (1 / y ^ 16) + 2027025 * (1 / y ^ 17)) := by
    field_simp [hy.ne']
  rw [h1, h2]
  linarith [inv_pow_le_of_le hy hyx 9, inv_pow_le_of_le hy hyx 10,
    inv_pow_le_of_le hy hyx 11, inv_pow_le_of_le hy hyx 12,
    inv_pow_le_of_le hy hyx 13, inv_pow_le_of_le hy hyx 14,
    inv_pow_le_of_le hy hyx 15, inv_pow_le_of_le hy hyx 16, inv_pow_le_of_le hy hyx 17]

private theorem abs_om21_le_of_ge {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    |sphericalOmega 21 x| ≤
      654729075 * (y ^ 9 + 45 * y ^ 8 + 990 * y ^ 7 + 13860 * y ^ 6 + 135135 * y ^ 5 +
        945945 * y ^ 4 + 4729725 * y ^ 3 + 16216200 * y ^ 2 + 34459425 * y + 34459425) /
        y ^ 19 := by
  have hx : 0 < x := hy.trans_le hyx
  refine (abs_sphericalOmega_21_le hx).trans ?_
  have h1 : 654729075 * (x ^ 9 + 45 * x ^ 8 + 990 * x ^ 7 + 13860 * x ^ 6 + 135135 * x ^ 5 +
        945945 * x ^ 4 + 4729725 * x ^ 3 + 16216200 * x ^ 2 + 34459425 * x + 34459425) / x ^ 19 =
      654729075 * (1 / x ^ 10 + 45 * (1 / x ^ 11) + 990 * (1 / x ^ 12) +
        13860 * (1 / x ^ 13) + 135135 * (1 / x ^ 14) + 945945 * (1 / x ^ 15) +
        4729725 * (1 / x ^ 16) + 16216200 * (1 / x ^ 17) +
        34459425 * (1 / x ^ 18) + 34459425 * (1 / x ^ 19)) := by
    field_simp [hx.ne']
  have h2 : 654729075 * (y ^ 9 + 45 * y ^ 8 + 990 * y ^ 7 + 13860 * y ^ 6 + 135135 * y ^ 5 +
        945945 * y ^ 4 + 4729725 * y ^ 3 + 16216200 * y ^ 2 + 34459425 * y + 34459425) / y ^ 19 =
      654729075 * (1 / y ^ 10 + 45 * (1 / y ^ 11) + 990 * (1 / y ^ 12) +
        13860 * (1 / y ^ 13) + 135135 * (1 / y ^ 14) + 945945 * (1 / y ^ 15) +
        4729725 * (1 / y ^ 16) + 16216200 * (1 / y ^ 17) +
        34459425 * (1 / y ^ 18) + 34459425 * (1 / y ^ 19)) := by
    field_simp [hy.ne']
  rw [h1, h2]
  linarith [inv_pow_le_of_le hy hyx 10, inv_pow_le_of_le hy hyx 11,
    inv_pow_le_of_le hy hyx 12, inv_pow_le_of_le hy hyx 13,
    inv_pow_le_of_le hy hyx 14, inv_pow_le_of_le hy hyx 15,
    inv_pow_le_of_le hy hyx 16, inv_pow_le_of_le hy hyx 17,
    inv_pow_le_of_le hy hyx 18, inv_pow_le_of_le hy hyx 19]

private theorem abs_om23_le_of_ge {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    |sphericalOmega 23 x| ≤
      13749310575 * (y ^ 10 + 55 * y ^ 9 + 1485 * y ^ 8 + 25740 * y ^ 7 + 315315 * y ^ 6 +
        2837835 * y ^ 5 + 18918900 * y ^ 4 + 91891800 * y ^ 3 + 310134825 * y ^ 2 +
        654729075 * y + 654729075) / y ^ 21 := by
  have hx : 0 < x := hy.trans_le hyx
  refine (abs_sphericalOmega_23_le hx).trans ?_
  have h1 : 13749310575 * (x ^ 10 + 55 * x ^ 9 + 1485 * x ^ 8 + 25740 * x ^ 7 + 315315 * x ^ 6 +
        2837835 * x ^ 5 + 18918900 * x ^ 4 + 91891800 * x ^ 3 + 310134825 * x ^ 2 +
        654729075 * x + 654729075) / x ^ 21 =
      13749310575 * (1 / x ^ 11 + 55 * (1 / x ^ 12) + 1485 * (1 / x ^ 13) +
        25740 * (1 / x ^ 14) + 315315 * (1 / x ^ 15) + 2837835 * (1 / x ^ 16) +
        18918900 * (1 / x ^ 17) + 91891800 * (1 / x ^ 18) + 310134825 * (1 / x ^ 19) +
        654729075 * (1 / x ^ 20) + 654729075 * (1 / x ^ 21)) := by
    field_simp [hx.ne']
  have h2 : 13749310575 * (y ^ 10 + 55 * y ^ 9 + 1485 * y ^ 8 + 25740 * y ^ 7 + 315315 * y ^ 6 +
        2837835 * y ^ 5 + 18918900 * y ^ 4 + 91891800 * y ^ 3 + 310134825 * y ^ 2 +
        654729075 * y + 654729075) / y ^ 21 =
      13749310575 * (1 / y ^ 11 + 55 * (1 / y ^ 12) + 1485 * (1 / y ^ 13) +
        25740 * (1 / y ^ 14) + 315315 * (1 / y ^ 15) + 2837835 * (1 / y ^ 16) +
        18918900 * (1 / y ^ 17) + 91891800 * (1 / y ^ 18) + 310134825 * (1 / y ^ 19) +
        654729075 * (1 / y ^ 20) + 654729075 * (1 / y ^ 21)) := by
    field_simp [hy.ne']
  rw [h1, h2]
  linarith [inv_pow_le_of_le hy hyx 11, inv_pow_le_of_le hy hyx 12,
    inv_pow_le_of_le hy hyx 13, inv_pow_le_of_le hy hyx 14,
    inv_pow_le_of_le hy hyx 15, inv_pow_le_of_le hy hyx 16,
    inv_pow_le_of_le hy hyx 17, inv_pow_le_of_le hy hyx 18,
    inv_pow_le_of_le hy hyx 19, inv_pow_le_of_le hy hyx 20, inv_pow_le_of_le hy hyx 21]

private theorem abs_om25_le_of_ge {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    |sphericalOmega 25 x| ≤
      316234143225 * (y ^ 11 + 66 * y ^ 10 + 2145 * y ^ 9 + 45045 * y ^ 8 + 675675 * y ^ 7 +
        7567560 * y ^ 6 + 64324260 * y ^ 5 + 413513100 * y ^ 4 + 1964187225 * y ^ 3 +
        6547290750 * y ^ 2 + 13749310575 * y + 13749310575) / y ^ 23 := by
  have hx : 0 < x := hy.trans_le hyx
  refine (abs_sphericalOmega_25_poly_le hx).trans ?_
  have h1 :
      316234143225 * (x ^ 11 + 66 * x ^ 10 + 2145 * x ^ 9 + 45045 * x ^ 8 + 675675 * x ^ 7 +
        7567560 * x ^ 6 + 64324260 * x ^ 5 + 413513100 * x ^ 4 + 1964187225 * x ^ 3 +
        6547290750 * x ^ 2 + 13749310575 * x + 13749310575) / x ^ 23 =
      316234143225 * (1 / x ^ 12 + 66 * (1 / x ^ 13) + 2145 * (1 / x ^ 14) +
        45045 * (1 / x ^ 15) + 675675 * (1 / x ^ 16) + 7567560 * (1 / x ^ 17) +
        64324260 * (1 / x ^ 18) + 413513100 * (1 / x ^ 19) + 1964187225 * (1 / x ^ 20) +
        6547290750 * (1 / x ^ 21) + 13749310575 * (1 / x ^ 22) + 13749310575 * (1 / x ^ 23)) := by
    field_simp [hx.ne']
  have h2 :
      316234143225 * (y ^ 11 + 66 * y ^ 10 + 2145 * y ^ 9 + 45045 * y ^ 8 + 675675 * y ^ 7 +
        7567560 * y ^ 6 + 64324260 * y ^ 5 + 413513100 * y ^ 4 + 1964187225 * y ^ 3 +
        6547290750 * y ^ 2 + 13749310575 * y + 13749310575) / y ^ 23 =
      316234143225 * (1 / y ^ 12 + 66 * (1 / y ^ 13) + 2145 * (1 / y ^ 14) +
        45045 * (1 / y ^ 15) + 675675 * (1 / y ^ 16) + 7567560 * (1 / y ^ 17) +
        64324260 * (1 / y ^ 18) + 413513100 * (1 / y ^ 19) + 1964187225 * (1 / y ^ 20) +
        6547290750 * (1 / y ^ 21) + 13749310575 * (1 / y ^ 22) + 13749310575 * (1 / y ^ 23)) := by
    field_simp [hy.ne']
  rw [h1, h2]
  linarith [inv_pow_le_of_le hy hyx 12, inv_pow_le_of_le hy hyx 13,
    inv_pow_le_of_le hy hyx 14, inv_pow_le_of_le hy hyx 15,
    inv_pow_le_of_le hy hyx 16, inv_pow_le_of_le hy hyx 17,
    inv_pow_le_of_le hy hyx 18, inv_pow_le_of_le hy hyx 19,
    inv_pow_le_of_le hy hyx 20, inv_pow_le_of_le hy hyx 21,
    inv_pow_le_of_le hy hyx 22, inv_pow_le_of_le hy hyx 23]

theorem omUb25D_sound (mag k : Nat) (hk : 1 ≤ k) {t : ℝ} (hkt : (k : ℝ) ≤ t) :
    ∀ d ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27] : List Nat),
      (mag : ℝ) * |sphericalOmega d t| ≤ (omUb25D mag d k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have ht_pos : (0 : ℝ) < t := hk_pos.trans_le hkt
  have hmag_le : ∀ d : Nat, (mag : ℝ) * |sphericalOmega d t| ≤ (mag : ℝ) := fun d =>
    mul_le_of_le_one_right (Nat.cast_nonneg mag) (abs_sphericalOmega_le_one d t)
  let k2 := k * k; let k3 := k2 * k; let k4 := k2 * k2; let k5 := k3 * k2
  let k6 := k3 * k3; let k7 := k5 * k2; let k8 := k4 * k4
  let k9 := k7 * k2; let k9p := k8 * k; let k10 := k8 * k2; let k11p := k10 * k
  let k11 := k9 * k2; let k13 := k11 * k2; let k15 := k13 * k2
  let k17 := k15 * k2; let k19 := k17 * k2; let k21 := k19 * k2; let k23 := k21 * k2
  have h23 : (mag : ℝ) * |sphericalOmega 23 t| ≤ (omUb25D mag 23 k : ℝ) := by
    unfold omUb25D
    simp only [nat_beq_def, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, nat_mul_def, nat_add_def]
    refine le_minNat_of_le (hmag_le 23) ?_
    have hden : 0 < k21 := by positivity
    calc (mag : ℝ) * |sphericalOmega 23 t|
      _ ≤ (mag : ℝ) *
            (13749310575 * ((k : ℝ) ^ 10 + 55 * (k : ℝ) ^ 9 + 1485 * (k : ℝ) ^ 8 +
              25740 * (k : ℝ) ^ 7 + 315315 * (k : ℝ) ^ 6 + 2837835 * (k : ℝ) ^ 5 +
              18918900 * (k : ℝ) ^ 4 + 91891800 * (k : ℝ) ^ 3 +
              310134825 * (k : ℝ) ^ 2 + 654729075 * (k : ℝ) + 654729075) / (k : ℝ) ^ 21) :=
          mul_le_mul_of_nonneg_left (abs_om23_le_of_ge hk_pos hkt) (Nat.cast_nonneg _)
      _ = ((mag * (13749310575 * (k10 + (55 * k9p + (1485 * k8 + (25740 * k7 +
            (315315 * k6 + (2837835 * k5 + (18918900 * k4 + (91891800 * k3 +
              (310134825 * k2 + (654729075 * k + 654729075))))))))))) : Nat) : ℝ) /
            ((k21 : Nat) : ℝ) := by
          dsimp only [k2, k3, k4, k5, k6, k7, k8, k9, k9p, k10, k11, k13, k15, k17, k19, k21]
          push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ hden
  have h25 : (mag : ℝ) * |sphericalOmega 25 t| ≤ (omUb25D mag 25 k : ℝ) := by
    unfold omUb25D
    simp only [nat_beq_def, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, nat_mul_def, nat_add_def]
    refine le_minNat_of_le (hmag_le 25) ?_
    have hden : 0 < k23 := by positivity
    calc (mag : ℝ) * |sphericalOmega 25 t|
      _ ≤ (mag : ℝ) *
            (316234143225 * ((k : ℝ) ^ 11 + 66 * (k : ℝ) ^ 10 + 2145 * (k : ℝ) ^ 9 +
              45045 * (k : ℝ) ^ 8 + 675675 * (k : ℝ) ^ 7 + 7567560 * (k : ℝ) ^ 6 +
              64324260 * (k : ℝ) ^ 5 + 413513100 * (k : ℝ) ^ 4 +
              1964187225 * (k : ℝ) ^ 3 + 6547290750 * (k : ℝ) ^ 2 +
              13749310575 * (k : ℝ) + 13749310575) / (k : ℝ) ^ 23) :=
          mul_le_mul_of_nonneg_left (abs_om25_le_of_ge hk_pos hkt) (Nat.cast_nonneg _)
      _ = ((mag * (316234143225 * (k11p + (66 * k10 + (2145 * k9p + (45045 * k8 +
            (675675 * k7 + (7567560 * k6 + (64324260 * k5 + (413513100 * k4 +
              (1964187225 * k3 + (6547290750 * k2 +
                (13749310575 * k + 13749310575)))))))))))) : Nat) : ℝ) /
            ((k23 : Nat) : ℝ) := by
          dsimp only [k2, k3, k4, k5, k6, k7, k8, k9, k9p, k10, k11p, k11, k13, k15, k17, k19, k21, k23]
          push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ hden
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold omUb25D
    simp only [nat_beq_def, beq_iff_eq, ↓reduceIte]
    refine le_minNat_of_le (hmag_le 3) ?_
    calc (mag : ℝ) * |sphericalOmega 3 t|
      _ ≤ (mag : ℝ) * (1 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (abs_om3_le_of_ge hk_pos hkt) (Nat.cast_nonneg _)
      _ = (mag : ℝ) / (k : ℝ) := by ring
      _ ≤ (cdivNat mag k : ℝ) := div_le_cdivNat mag k hk
  · unfold omUb25D
    simp only [nat_beq_def, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, nat_mul_def, nat_add_def]
    refine le_minNat_of_le (hmag_le 5) ?_
    have hden : 0 < k3 := by positivity
    calc (mag : ℝ) * |sphericalOmega 5 t|
      _ ≤ (mag : ℝ) * (3 * ((k : ℝ) + 1) / (k : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (abs_om5_le_of_ge hk_pos hkt) (Nat.cast_nonneg _)
      _ = ((mag * (3 * (k + 1)) : Nat) : ℝ) / ((k3 : Nat) : ℝ) := by dsimp [k2, k3]; push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ hden
  · unfold omUb25D
    simp only [nat_beq_def, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, nat_mul_def, nat_add_def]
    refine le_minNat_of_le (hmag_le 7) ?_
    have hden : 0 < k5 := by positivity
    calc (mag : ℝ) * |sphericalOmega 7 t|
      _ ≤ (mag : ℝ) * (15 * ((k : ℝ) ^ 2 + 3 * (k : ℝ) + 3) / (k : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_left (abs_om7_le_of_ge hk_pos hkt) (Nat.cast_nonneg _)
      _ = ((mag * (15 * (k2 + (3 * k + 3))) : Nat) : ℝ) / ((k5 : Nat) : ℝ) := by
          dsimp [k2, k3, k5]; push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ hden
  · unfold omUb25D
    simp only [nat_beq_def, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, nat_mul_def, nat_add_def]
    refine le_minNat_of_le (hmag_le 9) ?_
    have hden : 0 < k7 := by positivity
    calc (mag : ℝ) * |sphericalOmega 9 t|
      _ ≤ (mag : ℝ) *
            (105 * ((k : ℝ) ^ 3 + 6 * (k : ℝ) ^ 2 + 15 * (k : ℝ) + 15) / (k : ℝ) ^ 7) :=
          mul_le_mul_of_nonneg_left (abs_om9_le_of_ge hk_pos hkt) (Nat.cast_nonneg _)
      _ = ((mag * (105 * (k3 + (6 * k2 + (15 * k + 15)))) : Nat) : ℝ) / ((k7 : Nat) : ℝ) := by
          dsimp [k2, k3, k5, k7]; push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ hden
  · unfold omUb25D
    simp only [nat_beq_def, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, nat_mul_def, nat_add_def]
    refine le_minNat_of_le (hmag_le 11) ?_
    have hden : 0 < k9 := by positivity
    calc (mag : ℝ) * |sphericalOmega 11 t|
      _ ≤ (mag : ℝ) *
            (945 * ((k : ℝ) ^ 4 + 10 * (k : ℝ) ^ 3 + 45 * (k : ℝ) ^ 2 +
              105 * (k : ℝ) + 105) / (k : ℝ) ^ 9) :=
          mul_le_mul_of_nonneg_left (abs_om11_le_of_ge hk_pos hkt) (Nat.cast_nonneg _)
      _ = ((mag * (945 * (k4 + (10 * k3 + (45 * k2 + (105 * k + 105))))) : Nat) : ℝ) /
            ((k9 : Nat) : ℝ) := by
          dsimp [k2, k3, k4, k5, k7, k9]; push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ hden
  · unfold omUb25D
    simp only [nat_beq_def, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, nat_mul_def, nat_add_def]
    refine le_minNat_of_le (hmag_le 13) ?_
    have hden : 0 < k11 := by positivity
    calc (mag : ℝ) * |sphericalOmega 13 t|
      _ ≤ (mag : ℝ) *
            (10395 * ((k : ℝ) ^ 5 + 15 * (k : ℝ) ^ 4 + 105 * (k : ℝ) ^ 3 +
              420 * (k : ℝ) ^ 2 + 945 * (k : ℝ) + 945) / (k : ℝ) ^ 11) :=
          mul_le_mul_of_nonneg_left (abs_om13_le_of_ge hk_pos hkt) (Nat.cast_nonneg _)
      _ = ((mag * (10395 * (k5 + (15 * k4 + (105 * k3 + (420 * k2 + (945 * k + 945)))))) : Nat) : ℝ) /
            ((k11 : Nat) : ℝ) := by
          dsimp [k2, k3, k4, k5, k7, k9, k11]; push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ hden
  · unfold omUb25D
    simp only [nat_beq_def, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, nat_mul_def, nat_add_def]
    refine le_minNat_of_le (hmag_le 15) ?_
    have hden : 0 < k13 := by positivity
    calc (mag : ℝ) * |sphericalOmega 15 t|
      _ ≤ (mag : ℝ) *
            (135135 * ((k : ℝ) ^ 6 + 21 * (k : ℝ) ^ 5 + 210 * (k : ℝ) ^ 4 +
              1260 * (k : ℝ) ^ 3 + 4725 * (k : ℝ) ^ 2 + 10395 * (k : ℝ) + 10395) /
              (k : ℝ) ^ 13) :=
          mul_le_mul_of_nonneg_left (abs_om15_le_of_ge hk_pos hkt) (Nat.cast_nonneg _)
      _ = ((mag * (135135 * (k6 + (21 * k5 + (210 * k4 + (1260 * k3 +
            (4725 * k2 + (10395 * k + 10395))))))) : Nat) : ℝ) /
            ((k13 : Nat) : ℝ) := by
          dsimp [k2, k3, k4, k5, k6, k7, k9, k11, k13]; push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ hden
  · unfold omUb25D
    simp only [nat_beq_def, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, nat_mul_def, nat_add_def]
    refine le_minNat_of_le (hmag_le 17) ?_
    have hden : 0 < k15 := by positivity
    calc (mag : ℝ) * |sphericalOmega 17 t|
      _ ≤ (mag : ℝ) *
            (2027025 * ((k : ℝ) ^ 7 + 28 * (k : ℝ) ^ 6 + 378 * (k : ℝ) ^ 5 +
              3150 * (k : ℝ) ^ 4 + 17325 * (k : ℝ) ^ 3 + 62370 * (k : ℝ) ^ 2 +
              135135 * (k : ℝ) + 135135) / (k : ℝ) ^ 15) :=
          mul_le_mul_of_nonneg_left (abs_om17_le_of_ge hk_pos hkt) (Nat.cast_nonneg _)
      _ = ((mag * (2027025 * (k7 + (28 * k6 + (378 * k5 + (3150 * k4 +
            (17325 * k3 + (62370 * k2 + (135135 * k + 135135)))))))) : Nat) : ℝ) /
            ((k15 : Nat) : ℝ) := by
          dsimp only [k2, k3, k4, k5, k6, k7, k9, k11, k13, k15]; push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ hden
  · unfold omUb25D
    simp only [nat_beq_def, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, nat_mul_def, nat_add_def]
    refine le_minNat_of_le (hmag_le 19) ?_
    have hden : 0 < k17 := by positivity
    calc (mag : ℝ) * |sphericalOmega 19 t|
      _ ≤ (mag : ℝ) *
            (34459425 * ((k : ℝ) ^ 8 + 36 * (k : ℝ) ^ 7 + 630 * (k : ℝ) ^ 6 +
              6930 * (k : ℝ) ^ 5 + 51975 * (k : ℝ) ^ 4 + 270270 * (k : ℝ) ^ 3 +
              945945 * (k : ℝ) ^ 2 + 2027025 * (k : ℝ) + 2027025) / (k : ℝ) ^ 17) :=
          mul_le_mul_of_nonneg_left (abs_om19_le_of_ge hk_pos hkt) (Nat.cast_nonneg _)
      _ = ((mag * (34459425 * (k8 + (36 * k7 + (630 * k6 + (6930 * k5 +
            (51975 * k4 + (270270 * k3 + (945945 * k2 + (2027025 * k + 2027025))))))))) : Nat) : ℝ) /
            ((k17 : Nat) : ℝ) := by
          dsimp only [k2, k3, k4, k5, k6, k7, k8, k9, k11, k13, k15, k17]; push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ hden
  · unfold omUb25D
    simp only [nat_beq_def, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, nat_mul_def, nat_add_def]
    refine le_minNat_of_le (hmag_le 21) ?_
    have hden : 0 < k19 := by positivity
    calc (mag : ℝ) * |sphericalOmega 21 t|
      _ ≤ (mag : ℝ) *
            (654729075 * ((k : ℝ) ^ 9 + 45 * (k : ℝ) ^ 8 + 990 * (k : ℝ) ^ 7 +
              13860 * (k : ℝ) ^ 6 + 135135 * (k : ℝ) ^ 5 + 945945 * (k : ℝ) ^ 4 +
              4729725 * (k : ℝ) ^ 3 + 16216200 * (k : ℝ) ^ 2 +
              34459425 * (k : ℝ) + 34459425) / (k : ℝ) ^ 19) :=
          mul_le_mul_of_nonneg_left (abs_om21_le_of_ge hk_pos hkt) (Nat.cast_nonneg _)
      _ = ((mag * (654729075 * (k9p + (45 * k8 + (990 * k7 + (13860 * k6 +
            (135135 * k5 + (945945 * k4 + (4729725 * k3 + (16216200 * k2 +
              (34459425 * k + 34459425)))))))))) : Nat) : ℝ) /
            ((k19 : Nat) : ℝ) := by
          dsimp only [k2, k3, k4, k5, k6, k7, k8, k9, k9p, k11, k13, k15, k17, k19]; push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ hden
  · exact h23
  · exact h25
  · have h27_eq : omUb25D mag 27 k =
        minNat mag (cdivNat (575 * (omUb25D mag 25 k + omUb25D mag 23 k)) (k * k)) := rfl
    rw [h27_eq]
    refine le_minNat_of_le (hmag_le 27) ?_
    have hden : 1 ≤ k * k := Nat.mul_pos hk hk
    have hinv2 : 1 / t ^ 2 ≤ 1 / (k : ℝ) ^ 2 := inv_pow_le_of_le hk_pos hkt 2
    calc (mag : ℝ) * |sphericalOmega 27 t|
      _ ≤ (mag : ℝ) * (575 * (|sphericalOmega 25 t| + |sphericalOmega 23 t|) / t ^ 2) :=
          mul_le_mul_of_nonneg_left (abs_sphericalOmega_27_le ht_pos) (Nat.cast_nonneg _)
      _ = 575 * ((mag : ℝ) * |sphericalOmega 25 t| + (mag : ℝ) * |sphericalOmega 23 t|) *
            (1 / t ^ 2) := by ring
      _ ≤ 575 * ((omUb25D mag 25 k : ℝ) + (omUb25D mag 23 k : ℝ)) * (1 / (k : ℝ) ^ 2) := by
          have hsum : (mag : ℝ) * |sphericalOmega 25 t| + (mag : ℝ) * |sphericalOmega 23 t| ≤
              (omUb25D mag 25 k : ℝ) + (omUb25D mag 23 k : ℝ) := add_le_add h25 h23
          exact mul_le_mul (by linarith) hinv2 (by positivity) (by positivity)
      _ = ((575 * (omUb25D mag 25 k + omUb25D mag 23 k) : Nat) : ℝ) / ((k * k : Nat) : ℝ) := by
          push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ hden

private theorem sumRadiiTailUb25D_sound {tTail : Nat} (ht1 : 1 ≤ tTail) {t : ℝ}
    (ht : (tTail : ℝ) ≤ t) :
    ∀ (rs : List RationalRadius),
      checkAllRadii rs = true →
      |realRadiiSum rs t| ≤ (sumRadiiTailUb25D tTail rs : ℝ)
  | [], _ => by simp [realRadiiSum, sumRadiiTailUb25D]
  | r :: rs, hall => by
    unfold checkAllRadii at hall
    rw [Bool.and_eq_true] at hall
    have hr := checkRationalRadius_unpack hall.1
    have hrb := checkRationalRadius_bounds hall.1
    have ih := sumRadiiTailUb25D_sound ht1 ht rs hall.2
    simp only [realRadiiSum, sumRadiiTailUb25D,
      nat_add_def, nat_mul_def, Nat.cast_add]
    change |r.alpha.toReal * sphericalOmega 25 (radToReal r * t) + realRadiiSum rs t| ≤ _
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul, abs_sInt_toReal]
    refine le_minNat_of_le
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (abs_sphericalOmega_le_one 25 _)) ?_
    let pt : Nat := r.rNum * tTail
    let q : Nat := r.rDen
    have hpt1 : 1 ≤ pt := Nat.mul_pos hr.1 ht1
    have hq1 : 1 ≤ q := hr.2.1
    have hpt_pos : (0 : ℝ) < (pt : ℝ) := by exact_mod_cast hpt1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    let y : ℝ := (pt : ℝ) / (q : ℝ)
    have hy_pos : 0 < y := div_pos hpt_pos hq_pos
    have hy_le : y ≤ radToReal r * t := by
      dsimp only [y, pt, q]
      unfold radToReal
      push_cast
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left ht hrb.2.1.le
    have hom := abs_om25_le_of_ge hy_pos hy_le
    let p2 := pt * pt; let p3 := p2 * pt; let p4 := p2 * p2; let p5 := p4 * pt
    let p6 := p3 * p3; let p7 := p6 * pt; let p8 := p4 * p4
    let p9 := p8 * pt; let p10 := p8 * p2; let p11 := p10 * pt
    let q2 := q * q; let q3 := q2 * q; let q4 := q2 * q2; let q5 := q4 * q
    let q6 := q3 * q3; let q7 := q6 * q; let q8 := q4 * q4; let q9 := q8 * q
    let q10 := q8 * q2; let q11 := q10 * q; let q12 := q6 * q6
    have hden_nat : 0 < p11 * p11 * pt := by positivity
    calc (r.alpha.mag : ℝ) * |sphericalOmega 25 (radToReal r * t)|
      _ ≤ (r.alpha.mag : ℝ) *
            (316234143225 * (y ^ 11 + 66 * y ^ 10 + 2145 * y ^ 9 + 45045 * y ^ 8 +
              675675 * y ^ 7 + 7567560 * y ^ 6 + 64324260 * y ^ 5 + 413513100 * y ^ 4 +
              1964187225 * y ^ 3 + 6547290750 * y ^ 2 + 13749310575 * y + 13749310575) / y ^ 23) :=
          mul_le_mul_of_nonneg_left hom (Nat.cast_nonneg _)
      _ = ((r.alpha.mag * (316234143225 * (q12 * (p11 + (66 * (p10 * q) + (2145 * (p9 * q2) +
            (45045 * (p8 * q3) + (675675 * (p7 * q4) + (7567560 * (p6 * q5) +
              (64324260 * (p5 * q6) + (413513100 * (p4 * q7) + (1964187225 * (p3 * q8) +
                (6547290750 * (p2 * q9) + (13749310575 * (pt * q10) +
                  13749310575 * q11))))))))))))) : Nat) : ℝ) /
            ((p11 * p11 * pt : Nat) : ℝ) := by
          dsimp only [y, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11,
            q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12]
          push_cast
          field_simp [hpt_pos.ne', hq_pos.ne']
          ring
      _ ≤ _ := div_le_cdivNat _ _ hden_nat

theorem realG_nonneg_tail {cert : GlobalCert25D} (hg : checkGlobalCert25D cert = true)
    {t : ℝ} (ht : (cert.tTail : ℝ) ≤ t) :
    0 ≤ realG cert t := by
  rcases unpack_checkGlobalCert25D hg with
    ⟨ht1, _, hall, _, _, _, _, _, _, _, _, _, _, _, htail⟩
  have h3 := omUb25D_sound (sMulNat cert.c3 2).mag cert.tTail ht1 ht 3 (by simp)
  have h5 := omUb25D_sound (sMulNat cert.c5 2).mag cert.tTail ht1 ht 5 (by simp)
  have h7 := omUb25D_sound (sMulNat cert.c7 2).mag cert.tTail ht1 ht 7 (by simp)
  have h9 := omUb25D_sound (sMulNat cert.c9 2).mag cert.tTail ht1 ht 9 (by simp)
  have h11 := omUb25D_sound (sMulNat cert.c11 2).mag cert.tTail ht1 ht 11 (by simp)
  have h13 := omUb25D_sound (sMulNat cert.c13 2).mag cert.tTail ht1 ht 13 (by simp)
  have h15 := omUb25D_sound (sMulNat cert.c15 2).mag cert.tTail ht1 ht 15 (by simp)
  have h17 := omUb25D_sound (sMulNat cert.c17 2).mag cert.tTail ht1 ht 17 (by simp)
  have h19 := omUb25D_sound (sMulNat cert.c19 2).mag cert.tTail ht1 ht 19 (by simp)
  have h21 := omUb25D_sound (sMulNat cert.c21 2).mag cert.tTail ht1 ht 21 (by simp)
  have h23 := omUb25D_sound (sMulNat cert.c23 2).mag cert.tTail ht1 ht 23 (by simp)
  have hr := sumRadiiTailUb25D_sound ht1 ht cert.rads hall
  have habs_term : ∀ (a : SInt) (d : Nat),
      |a.toReal * sphericalOmega d t| = (a.mag : ℝ) * |sphericalOmega d t| := by
    intro a d; rw [abs_mul, abs_sInt_toReal]
  have htail_cast :
      (calcTailUb25D (sMulNat cert.c3 2).mag (sMulNat cert.c5 2).mag (sMulNat cert.c7 2).mag
        (sMulNat cert.c9 2).mag (sMulNat cert.c11 2).mag (sMulNat cert.c13 2).mag
        (sMulNat cert.c15 2).mag (sMulNat cert.c17 2).mag (sMulNat cert.c19 2).mag
        (sMulNat cert.c21 2).mag (sMulNat cert.c23 2).mag cert.tTail cert.rads : ℝ) ≤
        (cert.zZeroScaled : ℝ) := by
    exact_mod_cast htail
  unfold calcTailUb25D at htail_cast
  simp only [nat_add_def, Nat.cast_add] at htail_cast
  have hrew : realG cert t - (cert.zZeroScaled : ℝ) =
      (sMulNat cert.c3 2).toReal * sphericalOmega 3 t +
      (sMulNat cert.c5 2).toReal * sphericalOmega 5 t +
      (sMulNat cert.c7 2).toReal * sphericalOmega 7 t +
      (sMulNat cert.c9 2).toReal * sphericalOmega 9 t +
      (sMulNat cert.c11 2).toReal * sphericalOmega 11 t +
      (sMulNat cert.c13 2).toReal * sphericalOmega 13 t +
      (sMulNat cert.c15 2).toReal * sphericalOmega 15 t +
      (sMulNat cert.c17 2).toReal * sphericalOmega 17 t +
      (sMulNat cert.c19 2).toReal * sphericalOmega 19 t +
      (sMulNat cert.c21 2).toReal * sphericalOmega 21 t +
      (sMulNat cert.c23 2).toReal * sphericalOmega 23 t +
      realRadiiSum cert.rads t := by unfold realG; ring
  have hrem_abs :
      |realG cert t - (cert.zZeroScaled : ℝ)| ≤
        |(sMulNat cert.c3 2).toReal * sphericalOmega 3 t| +
        |(sMulNat cert.c5 2).toReal * sphericalOmega 5 t| +
        |(sMulNat cert.c7 2).toReal * sphericalOmega 7 t| +
        |(sMulNat cert.c9 2).toReal * sphericalOmega 9 t| +
        |(sMulNat cert.c11 2).toReal * sphericalOmega 11 t| +
        |(sMulNat cert.c13 2).toReal * sphericalOmega 13 t| +
        |(sMulNat cert.c15 2).toReal * sphericalOmega 15 t| +
        |(sMulNat cert.c17 2).toReal * sphericalOmega 17 t| +
        |(sMulNat cert.c19 2).toReal * sphericalOmega 19 t| +
        |(sMulNat cert.c21 2).toReal * sphericalOmega 21 t| +
        |(sMulNat cert.c23 2).toReal * sphericalOmega 23 t| +
        |realRadiiSum cert.rads t| := by
    rw [hrew]; exact abs_sum12_le ..
  rw [habs_term, habs_term, habs_term, habs_term, habs_term, habs_term, habs_term, habs_term,
    habs_term, habs_term, habs_term] at hrem_abs
  have hle_z0 : |realG cert t - (cert.zZeroScaled : ℝ)| ≤ (cert.zZeroScaled : ℝ) := by
    linarith
  linarith [(abs_le.mp hle_z0).1]

/-! ## Section 3: Fixed-Point Evaluator Soundness (`evalOmPair25D_sound`, `≤ ulpErrOf d`) -/

private theorem evenDensOf_eq_from {d : Nat}
    (hd : d ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25] : List Nat)) :
    evenDensOf d = omEvenDensFrom d 0 34 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem oddDensOf_eq_from {d : Nat}
    (hd : d ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25] : List Nat)) :
    oddDensOf d = omOddDensFrom d 0 34 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem allGeOne_evenDensOf {d : Nat}
    (hd : d ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25] : List Nat)) :
    allGeOne (evenDensOf d) = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem allGeOne_oddDensOf {d : Nat}
    (hd : d ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25] : List Nat)) :
    allGeOne (oddDensOf d) = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem two_le_ulpErrOf {d : Nat}
    (hd : d ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25] : List Nat)) :
    (2 : ℝ) ≤ (ulpErrOf d : ℝ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [ulpErrOf]

private theorem series_err_budget_le {d : Nat}
    (hd : d ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25] : List Nat)) :
    ((errUbNat 640000 1602 (evenDensOf d) : ℝ) + 1 +
      ((rphUbNat 640000 (oddDensOf d) : ℝ) +
        800 * (errUbNat 640000 1602 (oddDensOf d) : ℝ)) / (d : ℝ)) /
      (SER_TO_EVAL : ℝ) ≤ 3 / 4 := by
  have hub : ∀ x ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25] : List Nat),
      Nat.ble
        (4 * (x * (errUbNat 640000 1602 (evenDensOf x) + 1) +
          (rphUbNat 640000 (oddDensOf x) + 800 * errUbNat 640000 1602 (oddDensOf x))))
        (3 * x * SER_TO_EVAL) = true := by decide +kernel
  have h1 := Nat.ble_eq.mp (hub d hd)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      positivity
  have hSE_pos : (0 : ℝ) < (SER_TO_EVAL : ℝ) := by unfold SER_TO_EVAL; positivity
  have h1r :
      4 * ((d : ℝ) * ((errUbNat 640000 1602 (evenDensOf d) : ℝ) + 1) +
        ((rphUbNat 640000 (oddDensOf d) : ℝ) +
          800 * (errUbNat 640000 1602 (oddDensOf d) : ℝ))) ≤
      3 * (d : ℝ) * (SER_TO_EVAL : ℝ) := by exact_mod_cast h1
  rw [div_le_iff₀ hSE_pos]
  have hmul :
      (d : ℝ) * ((errUbNat 640000 1602 (evenDensOf d) : ℝ) + 1 +
        ((rphUbNat 640000 (oddDensOf d) : ℝ) +
          800 * (errUbNat 640000 1602 (oddDensOf d) : ℝ)) / (d : ℝ)) =
      (d : ℝ) * ((errUbNat 640000 1602 (evenDensOf d) : ℝ) + 1) +
        ((rphUbNat 640000 (oddDensOf d) : ℝ) +
          800 * (errUbNat 640000 1602 (oddDensOf d) : ℝ)) := by
    field_simp [hd_pos.ne']
  nlinarith [hmul, h1r]

private theorem evalSeriesEval25D_sound {d n dy : Nat}
    (hd : d ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25] : List Nat))
    (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let u := Nat.div (Nat.mul B_SER (Nat.mul n n)) (Nat.mul 2 (Nat.mul dy dy))
    let w := Nat.div (Nat.mul u u) B_SER
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    |(evalSeriesEval25D d u w).toReal - (B_EVAL : ℝ) * sphericalOmega d y| ≤ (ulpErrOf d : ℝ) := by
  dsimp only
  set u : Nat := Nat.div (Nat.mul B_SER (Nat.mul n n)) (Nat.mul 2 (Nat.mul dy dy))
  set w : Nat := Nat.div (Nat.mul u u) B_SER
  let y : ℝ := (n : ℝ) / (dy : ℝ)
  let z : ℝ := y ^ 2 / 2
  have hd3 : 3 ≤ d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hdy_pos : (0 : ℝ) < (dy : ℝ) := by exact_mod_cast hdy
  have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg n) hdy_pos.le
  have hy40 : y ≤ 40 := by
    dsimp [y]; rw [div_le_iff₀ hdy_pos]
    exact_mod_cast hlt.le
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hz800 : z ≤ 800 := by dsimp [z]; nlinarith
  have hz2_le : z ^ 2 ≤ (640000 : Nat) := by norm_num; nlinarith
  have hBS_pos : (0 : ℝ) < (B_SER : ℝ) := by unfold B_SER; positivity
  have hSE_pos : (0 : ℝ) < (SER_TO_EVAL : ℝ) := by unfold SER_TO_EVAL; positivity
  have h2dy2_nat : 1 ≤ 2 * (dy * dy) := Nat.mul_pos (by omega) (Nat.mul_pos hdy hdy)
  have hu_div := nat_div_sub_le_one (B_SER * (n * n)) (2 * (dy * dy)) h2dy2_nat
  have hBSz_eq : ((B_SER * (n * n) : Nat) : ℝ) / ((2 * (dy * dy) : Nat) : ℝ) = (B_SER : ℝ) * z := by
    dsimp [z, y]; push_cast; field_simp [hdy_pos.ne']
  have hu_eq : (u : ℝ) = ((B_SER * (n * n) / (2 * (dy * dy)) : Nat) : ℝ) := by
    simp [u, nat_div_def]
  rw [hBSz_eq, ← hu_eq] at hu_div
  have hu_hi : (u : ℝ) ≤ (B_SER : ℝ) * z := by linarith [hu_div.1]
  have hu_lo : (B_SER : ℝ) * z - (u : ℝ) ≤ 1 := hu_div.2
  have hw_div := nat_div_sub_le_one (u * u) B_SER (by unfold B_SER; omega)
  have hw_eq : (w : ℝ) = (((u * u) / B_SER : Nat) : ℝ) := by
    simp [w, nat_div_def]
  rw [← hw_eq] at hw_div
  have hu2_le : ((u * u : Nat) : ℝ) ≤ ((B_SER : ℝ) * z) * ((B_SER : ℝ) * z) := by
    push_cast; exact mul_le_mul hu_hi hu_hi (Nat.cast_nonneg u) (mul_nonneg hBS_pos.le hz0)
  have hw_hi : (w : ℝ) ≤ (B_SER : ℝ) * z ^ 2 := by
    have hq : ((u * u : Nat) : ℝ) / (B_SER : ℝ) ≤ (B_SER : ℝ) * z ^ 2 := by
      calc ((u * u : Nat) : ℝ) / (B_SER : ℝ)
        _ ≤ (((B_SER : ℝ) * z) * ((B_SER : ℝ) * z)) / (B_SER : ℝ) :=
            div_le_div_of_nonneg_right hu2_le hBS_pos.le
        _ = (B_SER : ℝ) * z ^ 2 := by field_simp [hBS_pos.ne']
    linarith [hw_div.1, hq]
  have hw_lo : (B_SER : ℝ) * z ^ 2 - (w : ℝ) ≤ (1602 : Nat) := by
    norm_num
    have hdiff_q : (B_SER : ℝ) * z ^ 2 - ((u * u : Nat) : ℝ) / (B_SER : ℝ) ≤ 1600 := by
      have hid : (B_SER : ℝ) * z ^ 2 - ((u : ℝ) * (u : ℝ)) / (B_SER : ℝ) =
          (((B_SER : ℝ) * z - (u : ℝ)) * ((B_SER : ℝ) * z + (u : ℝ))) / (B_SER : ℝ) := by
        field_simp [hBS_pos.ne']; ring
      push_cast
      rw [hid, div_le_iff₀ hBS_pos]
      have hsum_le : (B_SER : ℝ) * z + (u : ℝ) ≤ 1600 * (B_SER : ℝ) := by nlinarith
      have hsum_nn : 0 ≤ (B_SER : ℝ) * z + (u : ℝ) := by positivity
      calc ((B_SER : ℝ) * z - (u : ℝ)) * ((B_SER : ℝ) * z + (u : ℝ))
        _ ≤ 1 * (1600 * (B_SER : ℝ)) := mul_le_mul hu_lo hsum_le hsum_nn zero_le_one
        _ = 1600 * (B_SER : ℝ) := one_mul _
    linarith [hw_div.2, hdiff_q]
  have hev_ge1 := allGeOne_sound (allGeOne_evenDensOf hd)
  have hod_ge1 := allGeOne_sound (allGeOne_oddDensOf hd)
  let H70 : ℝ :=
    realPosHorner (z ^ 2) (evenDensOf d) - (z / (d : ℝ)) * realPosHorner (z ^ 2) (oddDensOf d)
  have huw := evalSeriesUW_sound (nuPlus1 := d) (by omega)
    (zMax := 800) (ζMax := (640000 : Nat)) (hwErr := (1602 : Nat))
    hz0 hz800 hz2_le (by positivity) hu_hi hu_lo hw_hi hw_lo
    (evenDensOf d) (oddDensOf d) hev_ge1 hod_ge1
  have hev_err := errPosHorner_le_errUbNat 640000 1602 (evenDensOf d) hev_ge1
  have hod_rph := realPosHorner_le_rphUbNat 640000 (oddDensOf d) hod_ge1
  have hod_err := errPosHorner_le_errUbNat 640000 1602 (oddDensOf d) hod_ge1
  have hbud := series_err_budget_le hd
  have hhorner_eval : |(evalSeriesEval25D d u w).toReal - (B_EVAL : ℝ) * H70| ≤ 7 / 4 := by
    unfold evalSeriesEval25D
    have hfrac_le :
        (TruthMines.Core.Verification.SphericalBesselHorner.errPosHorner (640000 : Nat) (1602 : Nat) (evenDensOf d) + 1 +
          (realPosHorner (640000 : Nat) (oddDensOf d) +
            800 * TruthMines.Core.Verification.SphericalBesselHorner.errPosHorner (640000 : Nat) (1602 : Nat) (oddDensOf d)) /
            (d : ℝ)) / (SER_TO_EVAL : ℝ) ≤ 3 / 4 := by
      have hnum_le :
          TruthMines.Core.Verification.SphericalBesselHorner.errPosHorner (640000 : Nat) (1602 : Nat) (evenDensOf d) + 1 +
            (realPosHorner (640000 : Nat) (oddDensOf d) +
              800 * TruthMines.Core.Verification.SphericalBesselHorner.errPosHorner (640000 : Nat) (1602 : Nat) (oddDensOf d)) /
              (d : ℝ) ≤
          (errUbNat 640000 1602 (evenDensOf d) : ℝ) + 1 +
            ((rphUbNat 640000 (oddDensOf d) : ℝ) +
              800 * (errUbNat 640000 1602 (oddDensOf d) : ℝ)) / (d : ℝ) :=
        add_le_add (by linarith [hev_err])
          (div_le_div_of_nonneg_right (add_le_add hod_rph (by linarith)) hd_pos.le)
      exact (div_le_div_of_nonneg_right hnum_le hSE_pos.le).trans hbud
    linarith [huw, hfrac_le]
  have htrunc : |(B_EVAL : ℝ) * H70 - (B_EVAL : ℝ) * sphericalOmega d y| ≤ 1 / 4 := by
    dsimp only [H70, z]
    rw [evenDensOf_eq_from hd, oddDensOf_eq_from hd, ← mul_sub, abs_mul,
      abs_of_pos (by unfold B_EVAL; positivity), abs_sub_comm]
    have ht70 := abs_sphericalOmega_sub_horner70_le hd3 hy0 hy40
    calc (B_EVAL : ℝ) * |sphericalOmega d y -
            (realPosHorner ((y ^ 2 / 2) ^ 2) (omEvenDensFrom d 0 34) -
              ((y ^ 2 / 2) / (d : ℝ)) * realPosHorner ((y ^ 2 / 2) ^ 2) (omOddDensFrom d 0 34))|
      _ ≤ (B_EVAL : ℝ) * (1 / 2 ^ 42) :=
          mul_le_mul_of_nonneg_left ht70 (by unfold B_EVAL; positivity)
      _ = 1 / 4 := by unfold B_EVAL; norm_num
  calc |(evalSeriesEval25D d u w).toReal - (B_EVAL : ℝ) * sphericalOmega d y|
    _ ≤ |(evalSeriesEval25D d u w).toReal - (B_EVAL : ℝ) * H70| +
          |(B_EVAL : ℝ) * H70 - (B_EVAL : ℝ) * sphericalOmega d y| :=
        abs_sub_le _ _ _
    _ ≤ 7 / 4 + 1 / 4 := add_le_add hhorner_eval htrunc
    _ ≤ (ulpErrOf d : ℝ) := by linarith [two_le_ulpErrOf hd]

private def checkRecStepBudget25D (d ePrev eCurr eNext : Nat) : Bool :=
  Nat.ble
    ((d * (d - 2)) *
      ((eCurr + ePrev) * B_EVAL +
        3200 * (omUb25D B_EVAL d 40 + omUb25D B_EVAL (d - 2) 40 + eCurr + ePrev)))
    ((eNext - 1) * (1600 * B_EVAL))

private theorem stepOdd25D_sound {d invY2 ePrev eCurr eNext : Nat} {y : ℝ}
    (hd : d ∈ ([5, 7, 9, 11, 13, 15, 17, 19, 21, 23] : List Nat))
    (heNext1 : 1 ≤ eNext)
    (hy40 : 40 ≤ y)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2)
    (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_1600 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 1600)
    {omPrev omCurr : SInt}
    (homPrev : |omPrev.toReal - (B_EVAL : ℝ) * sphericalOmega (d - 2) y| ≤ (ePrev : ℝ))
    (homCurr : |omCurr.toReal - (B_EVAL : ℝ) * sphericalOmega d y| ≤ (eCurr : ℝ))
    (hbud : checkRecStepBudget25D d ePrev eCurr eNext = true) :
    |(stepOdd25D d invY2 omPrev omCurr).toReal - (B_EVAL : ℝ) * sphericalOmega (d + 2) y| ≤
      (eNext : ℝ) := by
  have hd4 : 4 ≤ d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hd_mem : d ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27] : List Nat) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hdm2_mem : d - 2 ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27] : List Nat) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy40
  have hy40' : ((40 : Nat) : ℝ) ≤ y := by norm_num; exact hy40
  have hub_d := omUb25D_sound B_EVAL 40 (by omega) hy40' d hd_mem
  have hub_dm2 := omUb25D_sound B_EVAL 40 (by omega) hy40' (d - 2) hdm2_mem
  have hdiff_ub :
      |(B_EVAL : ℝ) * (sphericalOmega d y - sphericalOmega (d - 2) y)| ≤
        (omUb25D B_EVAL d 40 : ℝ) + (omUb25D B_EVAL (d - 2) 40 : ℝ) := by
    rw [abs_mul, abs_of_pos (by unfold B_EVAL; positivity)]
    calc (B_EVAL : ℝ) * |sphericalOmega d y - sphericalOmega (d - 2) y|
      _ ≤ (B_EVAL : ℝ) * (|sphericalOmega d y| + |sphericalOmega (d - 2) y|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (by unfold B_EVAL; positivity)
      _ = (B_EVAL : ℝ) * |sphericalOmega d y| + (B_EVAL : ℝ) * |sphericalOmega (d - 2) y| :=
          mul_add _ _ _
      _ ≤ _ := add_le_add hub_d hub_dm2
  have hstep := sphericalOmegaStep_sound hd4 hy_pos (by norm_num : (0 : ℝ) < 1600)
    homCurr homPrev hiy2_hi hiy2_lo hiy2_1600 hdiff_ub
  unfold stepOdd25D
  simp only [nat_mul_def, nat_sub_def]
  refine hstep.trans ?_
  unfold checkRecStepBudget25D at hbud
  have hbud_nat := Nat.ble_eq.mp hbud
  have hbud_real :
      (((d * (d - 2)) : Nat) : ℝ) *
        (((eCurr : ℝ) + (ePrev : ℝ)) * (B_EVAL : ℝ) +
          3200 * ((omUb25D B_EVAL d 40 : ℝ) + (omUb25D B_EVAL (d - 2) 40 : ℝ) +
            (eCurr : ℝ) + (ePrev : ℝ))) ≤
      ((eNext : ℝ) - 1) * (1600 * (B_EVAL : ℝ)) := by
    have hc :
        (((d * (d - 2)) *
          ((eCurr + ePrev) * B_EVAL +
            3200 * (omUb25D B_EVAL d 40 + omUb25D B_EVAL (d - 2) 40 + eCurr + ePrev)) : Nat) : ℝ) ≤
        (((eNext - 1) * (1600 * B_EVAL) : Nat) : ℝ) := by exact_mod_cast hbud_nat
    have hrhs : (((eNext - 1) * (1600 * B_EVAL) : Nat) : ℝ) =
        ((eNext : ℝ) - 1) * (1600 * (B_EVAL : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_sub heNext1]; push_cast; ring
    rw [hrhs] at hc
    push_cast at hc ⊢
    linarith
  have hBE_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  rw [← le_sub_iff_add_le', div_le_iff₀ hBE_pos]
  nlinarith [hbud_real]

private theorem evalTrigPair25D_sound {dLo dHi n dy : Nat} {sVal cVal : SInt}
    (hpair : (dLo, dHi) ∈ ([(3, 5), (7, 9), (11, 13), (15, 17), (19, 21), (23, 25)] : List (Nat × Nat)))
    (hdy : 1 ≤ dy) (h40 : 40 * dy ≤ n)
    (hs_err : |sVal.toReal - (B_EVAL : ℝ) * Real.sin ((n : ℝ) / (dy : ℝ))| ≤ 2560)
    (hc_err : |cVal.toReal - (B_EVAL : ℝ) * Real.cos ((n : ℝ) / (dy : ℝ))| ≤ 2560) :
    let (vLo, vHi) := evalTrigPair25D dLo dHi n dy sVal cVal
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    |vLo.toReal - (B_EVAL : ℝ) * sphericalOmega dLo y| ≤ (ulpErrOf dLo : ℝ) ∧
    |vHi.toReal - (B_EVAL : ℝ) * sphericalOmega dHi y| ≤ (ulpErrOf dHi : ℝ) := by
  rcases inv_powers_sound hdy h40 with
    ⟨hy40, _, _, hiy_hi, hiy_lo, _, hiy2_hi, hiy2_lo, _, hiy2_1600, _, _, _, _, _, _, _, _, _⟩
  let y : ℝ := (n : ℝ) / (dy : ℝ)
  change 40 ≤ y at hy40
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy40
  have hBE_nat : 1 ≤ B_EVAL := by unfold B_EVAL; omega
  have hBE_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  set invY : Nat := (B_EVAL * dy) / n
  set invY2 : Nat := (invY * invY) / B_EVAL
  change (invY : ℝ) ≤ (B_EVAL : ℝ) / y at hiy_hi
  change (B_EVAL : ℝ) / y - (invY : ℝ) ≤ 1 at hiy_lo
  change (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2 at hiy2_hi
  change (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2 at hiy2_lo
  change (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 1600 at hiy2_1600
  have hiy_40 : (invY : ℝ) ≤ (B_EVAL : ℝ) / 40 :=
    hiy_hi.trans (div_le_div_of_nonneg_left hBE_pos.le (by norm_num) hy40)
  set om3 : SInt := sTdivNat (sMulNat sVal invY) B_EVAL
  have hom3 : |om3.toReal - (B_EVAL : ℝ) * sphericalOmega 3 y| ≤ (66 : Nat) := by
    norm_num
    have ht := abs_sTdivNat_sub_div_le (sMulNat sVal invY) hBE_nat
    rw [sMulNat_toReal] at ht
    have hiy_err : |(invY : ℝ) - (B_EVAL : ℝ) / y| ≤ 1 := by
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hiy_abs : |(invY : ℝ)| ≤ (B_EVAL : ℝ) / 40 := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hiy_40
    have hsin_abs : |(B_EVAL : ℝ) * Real.sin y| ≤ (B_EVAL : ℝ) := by
      rw [abs_mul, abs_of_pos hBE_pos]
      exact mul_le_of_le_one_right hBE_pos.le (Real.abs_sin_le_one y)
    have hbi := bilinear_err hs_err hiy_err hiy_abs hsin_abs
    have hq : |(sVal.toReal * (invY : ℝ)) / (B_EVAL : ℝ) - (B_EVAL : ℝ) * sphericalOmega 3 y| ≤ 65 := by
      rw [sphericalOmega_3_eq hy_pos.ne']
      have hrew :
          (sVal.toReal * (invY : ℝ)) / (B_EVAL : ℝ) - (B_EVAL : ℝ) * (Real.sin y / y) =
          (sVal.toReal * (invY : ℝ) - ((B_EVAL : ℝ) * Real.sin y) * ((B_EVAL : ℝ) / y)) / (B_EVAL : ℝ) := by
        field_simp [hBE_pos.ne', hy_pos.ne']
      rw [hrew, abs_div, abs_of_pos hBE_pos, div_le_iff₀ hBE_pos]
      linarith [hbi]
    exact ((abs_sub_le _ _ _).trans (add_le_add ht hq)).trans (by norm_num)
  set om5 : SInt := sTdivNat (sMulNat (sAdd om3 (sNeg cVal)) (Nat.mul 3 invY2)) B_EVAL
  have hom5 : |om5.toReal - (B_EVAL : ℝ) * sphericalOmega 5 y| ≤ (13 : Nat) := by
    norm_num
    have ht := abs_sTdivNat_sub_div_le (sMulNat (sAdd om3 (sNeg cVal)) (Nat.mul 3 invY2)) hBE_nat
    rw [sMulNat_toReal, sAdd_toReal, sNeg_toReal] at ht
    simp only [nat_mul_def, Nat.cast_mul, Nat.cast_ofNat] at ht
    have hdiff_err :
        |(om3.toReal + -cVal.toReal) - (B_EVAL : ℝ) * (sphericalOmega 3 y - Real.cos y)| ≤ 2626 := by
      have h : (om3.toReal + -cVal.toReal) - (B_EVAL : ℝ) * (sphericalOmega 3 y - Real.cos y) =
          (om3.toReal - (B_EVAL : ℝ) * sphericalOmega 3 y) -
            (cVal.toReal - (B_EVAL : ℝ) * Real.cos y) := by ring
      rw [h]
      have hom3' : |om3.toReal - (B_EVAL : ℝ) * sphericalOmega 3 y| ≤ 66 := by simpa using hom3
      linarith [abs_sub (om3.toReal - (B_EVAL : ℝ) * sphericalOmega 3 y)
        (cVal.toReal - (B_EVAL : ℝ) * Real.cos y)]
    have h3iy2_err : |(3 : ℝ) * (invY2 : ℝ) - 3 * ((B_EVAL : ℝ) / y ^ 2)| ≤ 6 := by
      rw [abs_le]; constructor <;> linarith
    have h3iy2_abs : |(3 : ℝ) * (invY2 : ℝ)| ≤ (3 / 1600) * (B_EVAL : ℝ) := by
      rw [abs_of_nonneg (by positivity)]; linarith
    have hdiff_abs : |(B_EVAL : ℝ) * (sphericalOmega 3 y - Real.cos y)| ≤ (41 / 40) * (B_EVAL : ℝ) := by
      rw [abs_mul, abs_of_pos hBE_pos]
      have hom3_le : |sphericalOmega 3 y| ≤ 1 / 40 :=
        (abs_sphericalOmega_3_le hy_pos).trans (one_div_le_one_div_of_le (by norm_num) hy40)
      have hsub : |sphericalOmega 3 y - Real.cos y| ≤ 41 / 40 := by
        linarith [abs_sub (sphericalOmega 3 y) (Real.cos y), Real.abs_cos_le_one y, hom3_le]
      nlinarith
    have hbi := bilinear_err hdiff_err h3iy2_err h3iy2_abs hdiff_abs
    have hom5_id : sphericalOmega 5 y = 3 * (sphericalOmega 3 y - Real.cos y) / y ^ 2 := by
      rw [sphericalOmega_5_eq hy_pos.ne', sphericalOmega_3_eq hy_pos.ne']
      field_simp [hy_pos.ne']
    have hq :
        |((om3.toReal + -cVal.toReal) * (3 * (invY2 : ℝ))) / (B_EVAL : ℝ) -
          (B_EVAL : ℝ) * sphericalOmega 5 y| ≤ 12 := by
      rw [hom5_id]
      have hrew :
          ((om3.toReal + -cVal.toReal) * (3 * (invY2 : ℝ))) / (B_EVAL : ℝ) -
            (B_EVAL : ℝ) * (3 * (sphericalOmega 3 y - Real.cos y) / y ^ 2) =
          ((om3.toReal + -cVal.toReal) * ((3 : ℝ) * (invY2 : ℝ)) -
            ((B_EVAL : ℝ) * (sphericalOmega 3 y - Real.cos y)) * (3 * ((B_EVAL : ℝ) / y ^ 2))) /
            (B_EVAL : ℝ) := by
        field_simp [hBE_pos.ne', hy_pos.ne']
      rw [hrew, abs_div, abs_of_pos hBE_pos, div_le_iff₀ hBE_pos]
      linarith [hbi]
    exact ((abs_sub_le _ _ _).trans (add_le_add ht hq)).trans (by norm_num)
  set om7 := stepOdd25D 5 invY2 om3 om5
  have hom7 : |om7.toReal - (B_EVAL : ℝ) * sphericalOmega 7 y| ≤ (3 : Nat) :=
    stepOdd25D_sound (d := 5) (by simp) (by omega) hy40 hiy2_hi hiy2_lo hiy2_1600
      hom3 hom5 (by decide +kernel)
  set om9 := stepOdd25D 7 invY2 om5 om7
  have hom9 : |om9.toReal - (B_EVAL : ℝ) * sphericalOmega 9 y| ≤ (2 : Nat) :=
    stepOdd25D_sound (d := 7) (by simp) (by omega) hy40 hiy2_hi hiy2_lo hiy2_1600
      hom5 hom7 (by decide +kernel)
  set om11 := stepOdd25D 9 invY2 om7 om9
  have hom11 : |om11.toReal - (B_EVAL : ℝ) * sphericalOmega 11 y| ≤ (2 : Nat) :=
    stepOdd25D_sound (d := 9) (by simp) (by omega) hy40 hiy2_hi hiy2_lo hiy2_1600
      hom7 hom9 (by decide +kernel)
  set om13 := stepOdd25D 11 invY2 om9 om11
  have hom13 : |om13.toReal - (B_EVAL : ℝ) * sphericalOmega 13 y| ≤ (2 : Nat) :=
    stepOdd25D_sound (d := 11) (by simp) (by omega) hy40 hiy2_hi hiy2_lo hiy2_1600
      hom9 hom11 (by decide +kernel)
  set om15 := stepOdd25D 13 invY2 om11 om13
  have hom15 : |om15.toReal - (B_EVAL : ℝ) * sphericalOmega 15 y| ≤ (2 : Nat) :=
    stepOdd25D_sound (d := 13) (by simp) (by omega) hy40 hiy2_hi hiy2_lo hiy2_1600
      hom11 hom13 (by decide +kernel)
  set om17 := stepOdd25D 15 invY2 om13 om15
  have hom17 : |om17.toReal - (B_EVAL : ℝ) * sphericalOmega 17 y| ≤ (2 : Nat) :=
    stepOdd25D_sound (d := 15) (by simp) (by omega) hy40 hiy2_hi hiy2_lo hiy2_1600
      hom13 hom15 (by decide +kernel)
  set om19 := stepOdd25D 17 invY2 om15 om17
  have hom19 : |om19.toReal - (B_EVAL : ℝ) * sphericalOmega 19 y| ≤ (2 : Nat) :=
    stepOdd25D_sound (d := 17) (by simp) (by omega) hy40 hiy2_hi hiy2_lo hiy2_1600
      hom15 hom17 (by decide +kernel)
  set om21 := stepOdd25D 19 invY2 om17 om19
  have hom21 : |om21.toReal - (B_EVAL : ℝ) * sphericalOmega 21 y| ≤ (2 : Nat) :=
    stepOdd25D_sound (d := 19) (by simp) (by omega) hy40 hiy2_hi hiy2_lo hiy2_1600
      hom17 hom19 (by decide +kernel)
  set om23 := stepOdd25D 21 invY2 om19 om21
  have hom23 : |om23.toReal - (B_EVAL : ℝ) * sphericalOmega 23 y| ≤ (2 : Nat) :=
    stepOdd25D_sound (d := 21) (by simp) (by omega) hy40 hiy2_hi hiy2_lo hiy2_1600
      hom19 hom21 (by decide +kernel)
  set om25 := stepOdd25D 23 invY2 om21 om23
  have hom25 : |om25.toReal - (B_EVAL : ℝ) * sphericalOmega 25 y| ≤ (3 : Nat) :=
    stepOdd25D_sound (d := 23) (by simp) (by omega) hy40 hiy2_hi hiy2_lo hiy2_1600
      hom21 hom23 (by decide +kernel)
  unfold evalTrigPair25D
  simp only [nat_div_def, nat_mul_def]
  change (let (vLo, vHi) :=
      if Nat.beq dLo 3 && Nat.beq dHi 5 then (om3, om5)
      else if Nat.beq dLo 7 && Nat.beq dHi 9 then (om7, om9)
      else if Nat.beq dLo 11 && Nat.beq dHi 13 then (om11, om13)
      else if Nat.beq dLo 15 && Nat.beq dHi 17 then (om15, om17)
      else if Nat.beq dLo 19 && Nat.beq dHi 21 then (om19, om21)
      else (om23, om25)
    |vLo.toReal - (B_EVAL : ℝ) * sphericalOmega dLo y| ≤ (ulpErrOf dLo : ℝ) ∧
    |vHi.toReal - (B_EVAL : ℝ) * sphericalOmega dHi y| ≤ (ulpErrOf dHi : ℝ))
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpair
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa [ulpErrOf] using And.intro hom3 hom5
  · simpa [ulpErrOf] using And.intro hom7 hom9
  · simpa [ulpErrOf] using And.intro hom11 hom13
  · simpa [ulpErrOf] using And.intro hom15 hom17
  · simpa [ulpErrOf] using And.intro hom19 hom21
  · simpa [ulpErrOf] using And.intro hom23 hom25

theorem evalOmPair25D_sound {dLo dHi rNum rDen rHi t0Num : Nat} {vLo vHi : SInt}
    (hpair : (dLo, dHi) ∈ ([(3, 5), (7, 9), (11, 13), (15, 17), (19, 21), (23, 25)] : List (Nat × Nat)))
    (hrDen : 1 ≤ rDen)
    (hrHi_lo : (rHi : ℝ) ≤ (B_HI : ℝ) * ((rNum : ℝ) / (rDen : ℝ)))
    (hrHi_hi : (B_HI : ℝ) * ((rNum : ℝ) / (rDen : ℝ)) ≤ (rHi : ℝ) + 1)
    (ht0 : t0Num ≤ 26213 * T_GRID)
    (hev : evalOmPair25D dLo dHi rNum rDen rHi t0Num = (true, vLo, vHi)) :
    let y : ℝ := ((rNum : ℝ) / (rDen : ℝ)) * ((t0Num : ℝ) / (T_GRID : ℝ))
    |vLo.toReal - (B_EVAL : ℝ) * sphericalOmega dLo y| ≤ (ulpErrOf dLo : ℝ) ∧
    |vHi.toReal - (B_EVAL : ℝ) * sphericalOmega dHi y| ≤ (ulpErrOf dHi : ℝ) := by
  dsimp only
  unfold evalOmPair25D at hev
  let n : Nat := Nat.mul rNum t0Num
  let dy : Nat := Nat.mul T_GRID rDen
  have hTG1 : 1 ≤ T_GRID := by unfold T_GRID; omega
  have hdy : 1 ≤ dy := Nat.mul_pos hTG1 hrDen
  have hy_eq : ((rNum : ℝ) / (rDen : ℝ)) * ((t0Num : ℝ) / (T_GRID : ℝ)) = (n : ℝ) / (dy : ℝ) := by
    have hrDen_ne : (rDen : ℝ) ≠ 0 := by positivity
    have hTG_ne : (T_GRID : ℝ) ≠ 0 := by unfold T_GRID; positivity
    change _ = (((rNum * t0Num : Nat) : ℝ) / ((T_GRID * rDen : Nat) : ℝ))
    push_cast
    field_simp [hrDen_ne, hTG_ne]
  rw [hy_eq]
  have hdLo : dLo ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25] : List Nat) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpair ⊢
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hdHi : dHi ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25] : List Nat) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpair ⊢
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  by_cases h40 : 40 * dy ≤ n
  · have hble : Nat.ble (Nat.mul 40 dy) n = true := Nat.ble_eq.mpr h40
    change (if !(Nat.ble (Nat.mul 40 dy) n) then _ else _) = (true, vLo, vHi) at hev
    rw [hble] at hev
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hev
    generalize hsc_eq : evalSinCosNat T_GRID rHi t0Num = sc at hev
    cases hsc_ok : sc.ok
    · rw [hsc_ok] at hev; simp at hev
    · rw [hsc_ok] at hev
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hev
      have hsc_ok' : (evalSinCosNat T_GRID rHi t0Num).ok = true := by rwa [hsc_eq]
      have hsc := evalSinCosNat_sound (tGrid := T_GRID) hTG1
        (r := (rNum : ℝ) / (rDen : ℝ)) hrHi_lo hrHi_hi ht0 hsc_ok'
      try dsimp only at hsc
      rw [hy_eq, hsc_eq] at hsc
      have hBE_eq : (B_EVAL : ℝ) = (B_LO : ℝ) * 512 := by unfold B_EVAL B_LO; norm_num
      have hLO_eq : (LO_TO_EVAL : ℝ) = 512 := by unfold LO_TO_EVAL; norm_num
      have hs_err :
          |(sMulNat (sSigned (!sc.sinNeg) sc.sinMag) LO_TO_EVAL).toReal -
            (B_EVAL : ℝ) * Real.sin ((n : ℝ) / (dy : ℝ))| ≤ 2560 := by
        rw [sMulNat_toReal, hLO_eq, hBE_eq]
        have hrew :
            (sSigned (!sc.sinNeg) sc.sinMag).toReal * 512 -
              ((B_LO : ℝ) * 512) * Real.sin ((n : ℝ) / (dy : ℝ)) =
            512 * ((sSigned (!sc.sinNeg) sc.sinMag).toReal -
              (B_LO : ℝ) * Real.sin ((n : ℝ) / (dy : ℝ))) := by ring
        rw [hrew, abs_mul, show |(512 : ℝ)| = 512 by norm_num]
        linarith [hsc.2.2.1]
      have hc_err :
          |(sMulNat (sSigned (!sc.cosNeg) sc.cosMag) LO_TO_EVAL).toReal -
            (B_EVAL : ℝ) * Real.cos ((n : ℝ) / (dy : ℝ))| ≤ 2560 := by
        rw [sMulNat_toReal, hLO_eq, hBE_eq]
        have hrew :
            (sSigned (!sc.cosNeg) sc.cosMag).toReal * 512 -
              ((B_LO : ℝ) * 512) * Real.cos ((n : ℝ) / (dy : ℝ)) =
            512 * ((sSigned (!sc.cosNeg) sc.cosMag).toReal -
              (B_LO : ℝ) * Real.cos ((n : ℝ) / (dy : ℝ))) := by ring
        rw [hrew, abs_mul, show |(512 : ℝ)| = 512 by norm_num]
        linarith [hsc.2.2.2]
      have htrig := evalTrigPair25D_sound hpair hdy h40 hs_err hc_err
      rcases htp : evalTrigPair25D dLo dHi n dy
        (sMulNat (sSigned (!sc.sinNeg) sc.sinMag) LO_TO_EVAL)
        (sMulNat (sSigned (!sc.cosNeg) sc.cosMag) LO_TO_EVAL) with ⟨pLo, pHi⟩
      rw [htp] at hev htrig
      simp only [Prod.mk.injEq, true_and] at hev
      rcases hev with ⟨rfl, rfl⟩
      exact htrig
  · have hlt : n < 40 * dy := Nat.lt_of_not_le h40
    have hble : Nat.ble (Nat.mul 40 dy) n = false :=
      Bool.eq_false_iff.mpr fun h => h40 (Nat.ble_eq.mp h)
    change (if !(Nat.ble (Nat.mul 40 dy) n) then _ else _) = (true, vLo, vHi) at hev
    rw [hble] at hev
    simp only [Bool.not_false, ↓reduceIte, Prod.mk.injEq, true_and] at hev
    rcases hev with ⟨rfl, rfl⟩
    exact ⟨evalSeriesEval25D_sound hdLo hdy hlt, evalSeriesEval25D_sound hdHi hdy hlt⟩

/-! ## Section 4: Derivatives, Curvature Bounds, and Midpoint Taylor Soundness -/

private theorem quadratic_taylor_abs_le {G G' G'' : ℝ → ℝ}
    (hd1 : ∀ u, HasDerivAt G (G' u) u)
    (hd2 : ∀ u, HasDerivAt G' (G'' u) u)
    {t0 h M : ℝ} (hh : 0 ≤ h)
    (hM : ∀ u ∈ Set.Icc (t0 - h) (t0 + h), |G'' u| ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc (t0 - h) (t0 + h)) :
    |G t - G t0 - G' t0 * (t - t0)| ≤ (M / 2) * (t - t0) ^ 2 := by
  let R : ℝ → ℝ := fun u => G u - G t0 - G' t0 * (u - t0)
  let R' : ℝ → ℝ := fun u => G' u - G' t0
  let E : ℝ → ℝ := fun u => (M / 2) * (u - t0) ^ 2
  let E' : ℝ → ℝ := fun u => M * (u - t0)
  have hdR : ∀ u, HasDerivAt R (R' u) u := fun u => by
    have hlin : HasDerivAt (fun s : ℝ => G' t0 * (s - t0)) (G' t0) u := by
      simpa using ((hasDerivAt_id' u).sub_const t0).const_mul (G' t0)
    have h1 := ((hd1 u).sub_const (G t0)).sub hlin
    have hfn : ((fun x => G x - G t0) - fun s => G' t0 * (s - t0)) = R := rfl
    rwa [hfn] at h1
  have hdR' : ∀ u, HasDerivAt R' (G'' u) u := fun u => by
    simpa [R'] using (hd2 u).sub_const (G' t0)
  have hdE : ∀ u, HasDerivAt E (E' u) u := fun u => by
    have hsq : HasDerivAt (fun s : ℝ => (s - t0) ^ 2) (2 * (u - t0)) u := by
      have h1 := ((hasDerivAt_id' u).sub_const t0).pow 2
      have hfn : ((fun x => x - t0) ^ 2) = (fun s : ℝ => (s - t0) ^ 2) := rfl
      rw [hfn] at h1
      simpa using h1
    refine (hsq.const_mul (M / 2)).congr_deriv ?_
    dsimp [E']; ring
  have hdE' : ∀ u, HasDerivAt E' M u := fun u => by
    simpa [E'] using ((hasDerivAt_id' u).sub_const t0).const_mul M
  have hRt0 : R t0 = 0 := by simp [R]
  have hR't0 : R' t0 = 0 := by simp [R']
  have hEt0 : E t0 = 0 := by simp [E]
  have hE't0 : E' t0 = 0 := by simp [E']
  have half_bound : ∀ s : ℝ, (s = 1 ∨ s = -1) → s * R t ≤ E t := by
    intro s hs
    let U : ℝ → ℝ := fun u => E u - s * R u
    let U' : ℝ → ℝ := fun u => E' u - s * R' u
    have hdU : ∀ u, HasDerivAt U (U' u) u := fun u => by
      have h1 := (hdE u).sub ((hdR u).const_mul s)
      have hfn : (E - fun x => s * R x) = U := rfl
      rwa [hfn] at h1
    have hdU' : ∀ u, HasDerivAt U' (M - s * G'' u) u := fun u => by
      have h1 := (hdE' u).sub ((hdR' u).const_mul s)
      have hfn : (E' - fun x => s * R' x) = U' := rfl
      rwa [hfn] at h1
    have hU_diff : Differentiable ℝ U := fun u => (hdU u).differentiableAt
    have hU'_diff : Differentiable ℝ U' := fun u => (hdU' u).differentiableAt
    have hUt0 : U t0 = 0 := by simp [U, hEt0, hRt0]
    have hU't0 : U' t0 = 0 := by simp [U', hE't0, hR't0]
    have hU''_nn : ∀ u ∈ Set.Icc (t0 - h) (t0 + h), 0 ≤ M - s * G'' u := by
      intro u hu
      have habs := abs_le.mp (hM u hu)
      rcases hs with rfl | rfl <;> linarith [habs.1, habs.2]
    rcases le_or_gt t0 t with hge | hlt
    · have hsub : Set.Icc t0 t ⊆ Set.Icc (t0 - h) (t0 + h) := fun u hu =>
        ⟨by linarith [hu.1, hh], by linarith [hu.2, ht.2]⟩
      have hmono' : MonotoneOn U' (Set.Icc t0 t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc t0 t)
          hU'_diff.continuous.continuousOn hU'_diff.differentiableOn ?_
        intro u hu; rw [(hdU' u).deriv]
        exact hU''_nn u (hsub (interior_subset hu))
      have hU'_nn : ∀ u ∈ Set.Icc t0 t, 0 ≤ U' u := fun u hu => by
        rw [← hU't0]; exact hmono' ⟨le_rfl, hge⟩ hu hu.1
      have hmono : MonotoneOn U (Set.Icc t0 t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc t0 t)
          hU_diff.continuous.continuousOn hU_diff.differentiableOn ?_
        intro u hu; rw [(hdU u).deriv]
        exact hU'_nn u (interior_subset hu)
      have h0 : U t0 ≤ U t := hmono ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge
      rw [hUt0] at h0; dsimp [U] at h0; linarith
    · have hle : t ≤ t0 := hlt.le
      have hsub : Set.Icc t t0 ⊆ Set.Icc (t0 - h) (t0 + h) := fun u hu =>
        ⟨by linarith [hu.1, ht.1], by linarith [hu.2, hh]⟩
      have hmono' : MonotoneOn U' (Set.Icc t t0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc t t0)
          hU'_diff.continuous.continuousOn hU'_diff.differentiableOn ?_
        intro u hu; rw [(hdU' u).deriv]
        exact hU''_nn u (hsub (interior_subset hu))
      have hU'_np : ∀ u ∈ Set.Icc t t0, U' u ≤ 0 := fun u hu => by
        rw [← hU't0]; exact hmono' hu ⟨hle, le_rfl⟩ hu.2
      have hanti : AntitoneOn U (Set.Icc t t0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc t t0)
          hU_diff.continuous.continuousOn hU_diff.differentiableOn ?_
        intro u hu; rw [(hdU u).deriv]
        exact hU'_np u (interior_subset hu)
      have h0 : U t0 ≤ U t := hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      rw [hUt0] at h0; dsimp [U] at h0; linarith
  have hp := half_bound 1 (Or.inl rfl)
  have hn := half_bound (-1) (Or.inr rfl)
  change |R t| ≤ E t
  rw [abs_le]; constructor <;> linarith

/-- First derivative of `realRadiiSum rads`. -/
def realRadiiDeriv1 (rads : List RationalRadius) (t : ℝ) : ℝ :=
  match rads with
  | [] => 0
  | r :: rs =>
    let ρ : ℝ := radToReal r
    r.alpha.toReal * ρ * sphericalOmegaDeriv 25 (ρ * t) + realRadiiDeriv1 rs t

/-- Second derivative of `realRadiiSum rads`. -/
def realRadiiDeriv2 (rads : List RationalRadius) (t : ℝ) : ℝ :=
  match rads with
  | [] => 0
  | r :: rs =>
    let ρ : ℝ := radToReal r
    r.alpha.toReal * ρ ^ 2 * sphericalOmegaDeriv2 25 (ρ * t) + realRadiiDeriv2 rs t

private theorem hasDerivAt_realRadiiSum :
    ∀ (rs : List RationalRadius) (t : ℝ),
      HasDerivAt (realRadiiSum rs) (realRadiiDeriv1 rs t) t
  | [], t => by
    have hfn : realRadiiSum [] = fun _ => (0 : ℝ) := rfl
    rw [hfn]; exact hasDerivAt_const t 0
  | r :: rs, t => by
    let ρ : ℝ := radToReal r
    have hlin : HasDerivAt (fun u : ℝ => ρ * u) ρ t := by
      simpa using (hasDerivAt_id' t).const_mul ρ
    have h1 := ((hasDerivAt_sphericalOmega 25 (ρ * t)).comp t hlin).const_mul r.alpha.toReal
    have h2 := hasDerivAt_realRadiiSum rs t
    have hfn : realRadiiSum (r :: rs) =
        fun u => r.alpha.toReal * sphericalOmega 25 (ρ * u) + realRadiiSum rs u := rfl
    rw [hfn]
    have hsum := h1.add h2
    have hfn2 : ((fun x => r.alpha.toReal * (sphericalOmega 25 ∘ fun u => ρ * u) x) + realRadiiSum rs) =
        (fun u => r.alpha.toReal * sphericalOmega 25 (ρ * u) + realRadiiSum rs u) := rfl
    rw [hfn2] at hsum
    refine hsum.congr_deriv ?_
    simp only [realRadiiDeriv1]; ring

private theorem hasDerivAt_realRadiiDeriv1 :
    ∀ (rs : List RationalRadius) (t : ℝ),
      HasDerivAt (realRadiiDeriv1 rs) (realRadiiDeriv2 rs t) t
  | [], t => by
    have hfn : realRadiiDeriv1 [] = fun _ => (0 : ℝ) := rfl
    rw [hfn]; exact hasDerivAt_const t 0
  | r :: rs, t => by
    let ρ : ℝ := radToReal r
    have hlin : HasDerivAt (fun u : ℝ => ρ * u) ρ t := by
      simpa using (hasDerivAt_id' t).const_mul ρ
    have h1 := ((hasDerivAt_sphericalOmegaDeriv 25 (ρ * t)).comp t hlin).const_mul
      (r.alpha.toReal * ρ)
    have h2 := hasDerivAt_realRadiiDeriv1 rs t
    have hfn : realRadiiDeriv1 (r :: rs) =
        fun u => (r.alpha.toReal * ρ) * sphericalOmegaDeriv 25 (ρ * u) + realRadiiDeriv1 rs u := rfl
    rw [hfn]
    have hsum := h1.add h2
    have hfn2 : ((fun x => (r.alpha.toReal * ρ) * (sphericalOmegaDeriv 25 ∘ fun u => ρ * u) x) +
        realRadiiDeriv1 rs) =
        (fun u => (r.alpha.toReal * ρ) * sphericalOmegaDeriv 25 (ρ * u) + realRadiiDeriv1 rs u) := rfl
    rw [hfn2] at hsum
    refine hsum.congr_deriv ?_
    simp only [realRadiiDeriv2]; ring

/-- First derivative of `realG cert`. -/
def realGDeriv1 (cert : GlobalCert25D) (t : ℝ) : ℝ :=
  (sMulNat cert.c3 2).toReal * sphericalOmegaDeriv 3 t +
    (sMulNat cert.c5 2).toReal * sphericalOmegaDeriv 5 t +
    (sMulNat cert.c7 2).toReal * sphericalOmegaDeriv 7 t +
    (sMulNat cert.c9 2).toReal * sphericalOmegaDeriv 9 t +
    (sMulNat cert.c11 2).toReal * sphericalOmegaDeriv 11 t +
    (sMulNat cert.c13 2).toReal * sphericalOmegaDeriv 13 t +
    (sMulNat cert.c15 2).toReal * sphericalOmegaDeriv 15 t +
    (sMulNat cert.c17 2).toReal * sphericalOmegaDeriv 17 t +
    (sMulNat cert.c19 2).toReal * sphericalOmegaDeriv 19 t +
    (sMulNat cert.c21 2).toReal * sphericalOmegaDeriv 21 t +
    (sMulNat cert.c23 2).toReal * sphericalOmegaDeriv 23 t +
    realRadiiDeriv1 cert.rads t

/-- Second derivative of `realG cert`. -/
def realGDeriv2 (cert : GlobalCert25D) (t : ℝ) : ℝ :=
  (sMulNat cert.c3 2).toReal * sphericalOmegaDeriv2 3 t +
    (sMulNat cert.c5 2).toReal * sphericalOmegaDeriv2 5 t +
    (sMulNat cert.c7 2).toReal * sphericalOmegaDeriv2 7 t +
    (sMulNat cert.c9 2).toReal * sphericalOmegaDeriv2 9 t +
    (sMulNat cert.c11 2).toReal * sphericalOmegaDeriv2 11 t +
    (sMulNat cert.c13 2).toReal * sphericalOmegaDeriv2 13 t +
    (sMulNat cert.c15 2).toReal * sphericalOmegaDeriv2 15 t +
    (sMulNat cert.c17 2).toReal * sphericalOmegaDeriv2 17 t +
    (sMulNat cert.c19 2).toReal * sphericalOmegaDeriv2 19 t +
    (sMulNat cert.c21 2).toReal * sphericalOmegaDeriv2 21 t +
    (sMulNat cert.c23 2).toReal * sphericalOmegaDeriv2 23 t +
    realRadiiDeriv2 cert.rads t

private theorem hasDerivAt_realG (cert : GlobalCert25D) (t : ℝ) :
    HasDerivAt (realG cert) (realGDeriv1 cert t) t := by
  have h0 : HasDerivAt (fun _ : ℝ => (cert.zZeroScaled : ℝ)) 0 t := hasDerivAt_const t _
  have h3 := (hasDerivAt_sphericalOmega 3 t).const_mul (sMulNat cert.c3 2).toReal
  have h5 := (hasDerivAt_sphericalOmega 5 t).const_mul (sMulNat cert.c5 2).toReal
  have h7 := (hasDerivAt_sphericalOmega 7 t).const_mul (sMulNat cert.c7 2).toReal
  have h9 := (hasDerivAt_sphericalOmega 9 t).const_mul (sMulNat cert.c9 2).toReal
  have h11 := (hasDerivAt_sphericalOmega 11 t).const_mul (sMulNat cert.c11 2).toReal
  have h13 := (hasDerivAt_sphericalOmega 13 t).const_mul (sMulNat cert.c13 2).toReal
  have h15 := (hasDerivAt_sphericalOmega 15 t).const_mul (sMulNat cert.c15 2).toReal
  have h17 := (hasDerivAt_sphericalOmega 17 t).const_mul (sMulNat cert.c17 2).toReal
  have h19 := (hasDerivAt_sphericalOmega 19 t).const_mul (sMulNat cert.c19 2).toReal
  have h21 := (hasDerivAt_sphericalOmega 21 t).const_mul (sMulNat cert.c21 2).toReal
  have h23 := (hasDerivAt_sphericalOmega 23 t).const_mul (sMulNat cert.c23 2).toReal
  have hr := hasDerivAt_realRadiiSum cert.rads t
  have hsum := (((((((((((h0.add h3).add h5).add h7).add h9).add h11).add h13).add h15).add h17).add h19).add h21).add h23).add hr
  have hfn :
      ((((((((((((fun _ : ℝ => (cert.zZeroScaled : ℝ)) +
        fun y => (sMulNat cert.c3 2).toReal * sphericalOmega 3 y) +
        fun y => (sMulNat cert.c5 2).toReal * sphericalOmega 5 y) +
        fun y => (sMulNat cert.c7 2).toReal * sphericalOmega 7 y) +
        fun y => (sMulNat cert.c9 2).toReal * sphericalOmega 9 y) +
        fun y => (sMulNat cert.c11 2).toReal * sphericalOmega 11 y) +
        fun y => (sMulNat cert.c13 2).toReal * sphericalOmega 13 y) +
        fun y => (sMulNat cert.c15 2).toReal * sphericalOmega 15 y) +
        fun y => (sMulNat cert.c17 2).toReal * sphericalOmega 17 y) +
        fun y => (sMulNat cert.c19 2).toReal * sphericalOmega 19 y) +
        fun y => (sMulNat cert.c21 2).toReal * sphericalOmega 21 y) +
        fun y => (sMulNat cert.c23 2).toReal * sphericalOmega 23 y) +
        realRadiiSum cert.rads = realG cert := rfl
  rw [hfn] at hsum
  refine hsum.congr_deriv ?_
  unfold realGDeriv1; ring

private theorem hasDerivAt_realGDeriv1 (cert : GlobalCert25D) (t : ℝ) :
    HasDerivAt (realGDeriv1 cert) (realGDeriv2 cert t) t := by
  have h3 := (hasDerivAt_sphericalOmegaDeriv 3 t).const_mul (sMulNat cert.c3 2).toReal
  have h5 := (hasDerivAt_sphericalOmegaDeriv 5 t).const_mul (sMulNat cert.c5 2).toReal
  have h7 := (hasDerivAt_sphericalOmegaDeriv 7 t).const_mul (sMulNat cert.c7 2).toReal
  have h9 := (hasDerivAt_sphericalOmegaDeriv 9 t).const_mul (sMulNat cert.c9 2).toReal
  have h11 := (hasDerivAt_sphericalOmegaDeriv 11 t).const_mul (sMulNat cert.c11 2).toReal
  have h13 := (hasDerivAt_sphericalOmegaDeriv 13 t).const_mul (sMulNat cert.c13 2).toReal
  have h15 := (hasDerivAt_sphericalOmegaDeriv 15 t).const_mul (sMulNat cert.c15 2).toReal
  have h17 := (hasDerivAt_sphericalOmegaDeriv 17 t).const_mul (sMulNat cert.c17 2).toReal
  have h19 := (hasDerivAt_sphericalOmegaDeriv 19 t).const_mul (sMulNat cert.c19 2).toReal
  have h21 := (hasDerivAt_sphericalOmegaDeriv 21 t).const_mul (sMulNat cert.c21 2).toReal
  have h23 := (hasDerivAt_sphericalOmegaDeriv 23 t).const_mul (sMulNat cert.c23 2).toReal
  have hr := hasDerivAt_realRadiiDeriv1 cert.rads t
  have hsum := ((((((((((h3.add h5).add h7).add h9).add h11).add h13).add h15).add h17).add h19).add h21).add h23).add hr
  have hfn :
      (((((((((((fun y => (sMulNat cert.c3 2).toReal * sphericalOmegaDeriv 3 y) +
        fun y => (sMulNat cert.c5 2).toReal * sphericalOmegaDeriv 5 y) +
        fun y => (sMulNat cert.c7 2).toReal * sphericalOmegaDeriv 7 y) +
        fun y => (sMulNat cert.c9 2).toReal * sphericalOmegaDeriv 9 y) +
        fun y => (sMulNat cert.c11 2).toReal * sphericalOmegaDeriv 11 y) +
        fun y => (sMulNat cert.c13 2).toReal * sphericalOmegaDeriv 13 y) +
        fun y => (sMulNat cert.c15 2).toReal * sphericalOmegaDeriv 15 y) +
        fun y => (sMulNat cert.c17 2).toReal * sphericalOmegaDeriv 17 y) +
        fun y => (sMulNat cert.c19 2).toReal * sphericalOmegaDeriv 19 y) +
        fun y => (sMulNat cert.c21 2).toReal * sphericalOmegaDeriv 21 y) +
        fun y => (sMulNat cert.c23 2).toReal * sphericalOmegaDeriv 23 y) +
        realRadiiDeriv1 cert.rads = realGDeriv1 cert := rfl
  rw [hfn] at hsum
  exact hsum

private theorem curvTerm25D_sound {mag d k : Nat}
    (hd : d ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25] : List Nat))
    {t : ℝ} (hkt : (k : ℝ) ≤ t) :
    (mag : ℝ) * |sphericalOmegaDeriv2 d t| ≤ (curvTerm25D mag d k : ℝ) := by
  have hd2 : 2 ≤ d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hd1 : 1 ≤ d := by omega
  have hglob : (mag : ℝ) * |sphericalOmegaDeriv2 d t| ≤ (cdivNat mag d : ℝ) := by
    calc (mag : ℝ) * |sphericalOmegaDeriv2 d t|
      _ ≤ (mag : ℝ) * (1 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left (abs_sphericalOmegaDeriv2_le hd2 t) (Nat.cast_nonneg _)
      _ = (mag : ℝ) / (d : ℝ) := by ring
      _ ≤ (cdivNat mag d : ℝ) := div_le_cdivNat mag d hd1
  unfold curvTerm25D
  by_cases hk0 : k = 0
  · subst hk0; simpa using hglob
  · have hk1 : 1 ≤ k := by omega
    have hbeq : Nat.beq k 0 = false := Bool.eq_false_iff.mpr (fun h => hk0 (Nat.beq_eq.mp h))
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte, nat_add_def]
    have hd2_mem : d + 2 ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hd_mem : d ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    refine le_minNat_of_le hglob ?_
    push_cast
    calc (mag : ℝ) * |sphericalOmegaDeriv2 d t|
      _ ≤ (mag : ℝ) * (|sphericalOmega d t| + |sphericalOmega (d + 2) t|) :=
          mul_le_mul_of_nonneg_left (abs_sphericalOmegaDeriv2_le_sum hd2 t) (Nat.cast_nonneg _)
      _ = (mag : ℝ) * |sphericalOmega d t| + (mag : ℝ) * |sphericalOmega (d + 2) t| :=
          mul_add _ _ _
      _ ≤ (omUb25D mag d k : ℝ) + (omUb25D mag (d + 2) k : ℝ) :=
          add_le_add (omUb25D_sound mag k hk1 hkt d hd_mem)
            (omUb25D_sound mag k hk1 hkt (d + 2) hd2_mem)

private theorem realRadiiDeriv2_bound (t : ℝ) :
    ∀ (rs : List RationalRadius),
      checkAllRadii rs = true →
      |realRadiiDeriv2 rs t| ≤
        (calcSmallRQuad2 rs : ℝ) + (calcUnitA2Mag rs : ℝ) * |sphericalOmegaDeriv2 25 t|
  | [], _ => by simp [realRadiiDeriv2, calcSmallRQuad2, calcUnitA2Mag]
  | r :: rs, hall => by
    unfold checkAllRadii at hall
    rw [Bool.and_eq_true] at hall
    have hr := checkRationalRadius_unpack hall.1
    have ih := realRadiiDeriv2_bound t rs hall.2
    simp only [realRadiiDeriv2, calcSmallRQuad2, calcUnitA2Mag, nat_add_def, Nat.cast_add]
    have hhead :
        |r.alpha.toReal * radToReal r ^ 2 *
          sphericalOmegaDeriv2 25 (radToReal r * t)| ≤
        ((if Nat.beq r.rNum r.rDen then 0
          else cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum))
                       (Nat.mul 25 (Nat.mul r.rDen r.rDen)) : Nat) : ℝ) +
        ((if Nat.beq r.rNum r.rDen then r.alpha.mag else 0 : Nat) : ℝ) *
          |sphericalOmegaDeriv2 25 t| := by
      unfold radToReal
      by_cases heq : r.rNum = r.rDen
      · have hbeq : Nat.beq r.rNum r.rDen = true := Nat.beq_eq.mpr heq
        have hden_ne : (r.rDen : ℝ) ≠ 0 := by
          have : (0 : ℝ) < (r.rDen : ℝ) := by exact_mod_cast hr.2.1
          exact this.ne'
        rw [hbeq]
        simp only [↓reduceIte, Nat.cast_zero, zero_add, heq, div_self hden_ne, one_pow,
          mul_one, one_mul, abs_mul, abs_sInt_toReal, le_rfl]
      · have hbeq : Nat.beq r.rNum r.rDen = false :=
          Bool.eq_false_iff.mpr (fun h => heq (Nat.beq_eq.mp h))
        rw [hbeq]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero, nat_mul_def]
        rw [abs_mul, abs_mul, abs_sInt_toReal, abs_of_nonneg (sq_nonneg _)]
        have hom2 := abs_sphericalOmegaDeriv2_le (d := 25) (by omega)
          (((r.rNum : ℝ) / (r.rDen : ℝ)) * t)
        have hden_pos : (0 : ℝ) < (r.rDen : ℝ) := by exact_mod_cast hr.2.1
        have hden_nat : 1 ≤ 25 * (r.rDen * r.rDen) :=
          Nat.mul_pos (by omega) (Nat.mul_pos hr.2.1 hr.2.1)
        calc (r.alpha.mag : ℝ) * ((r.rNum : ℝ) / (r.rDen : ℝ)) ^ 2 *
              |sphericalOmegaDeriv2 25 (((r.rNum : ℝ) / (r.rDen : ℝ)) * t)|
          _ ≤ (r.alpha.mag : ℝ) * ((r.rNum : ℝ) / (r.rDen : ℝ)) ^ 2 * (1 / (25 : ℝ)) :=
              mul_le_mul_of_nonneg_left hom2 (by positivity)
          _ = ((r.alpha.mag * (r.rNum * r.rNum) : Nat) : ℝ) /
                ((25 * (r.rDen * r.rDen) : Nat) : ℝ) := by
              push_cast; field_simp [hden_pos.ne']
          _ ≤ _ := div_le_cdivNat _ _ hden_nat
    have htri := abs_add_le
      (r.alpha.toReal * radToReal r ^ 2 *
        sphericalOmegaDeriv2 25 (radToReal r * t))
      (realRadiiDeriv2 rs t)
    linarith [htri, hhead, ih]

private theorem mSecondDerivUb25D_sound {cert : GlobalCert25D}
    (hg : checkGlobalCert25D cert = true) {tLoNum : Nat}
    {t : ℝ} (ht : (tLoNum : ℝ) / (T_GRID : ℝ) ≤ t) :
    |realGDeriv2 cert t| ≤
      (mSecondDerivUb25D cert
        (sMulNat cert.c3 2).mag (sMulNat cert.c5 2).mag (sMulNat cert.c7 2).mag
        (sMulNat cert.c9 2).mag (sMulNat cert.c11 2).mag (sMulNat cert.c13 2).mag
        (sMulNat cert.c15 2).mag (sMulNat cert.c17 2).mag (sMulNat cert.c19 2).mag
        (sMulNat cert.c21 2).mag (sMulNat cert.c23 2).mag tLoNum : ℝ) := by
  rcases unpack_checkGlobalCert25D hg with
    ⟨_, _, hall, _, _, _, _, _, _, _, hsmall, hunitA, _, _, _⟩
  let k : Nat := Nat.div tLoNum T_GRID
  have hTG1 : 1 ≤ T_GRID := by unfold T_GRID; omega
  have hkt : (k : ℝ) ≤ t := by
    have hd := (nat_div_sub_le_one tLoNum T_GRID hTG1).1
    have hkeq : (k : ℝ) = ((tLoNum / T_GRID : Nat) : ℝ) := rfl
    linarith
  have hc3 := curvTerm25D_sound (mag := (sMulNat cert.c3 2).mag) (d := 3) (by simp) hkt
  have hc5 := curvTerm25D_sound (mag := (sMulNat cert.c5 2).mag) (d := 5) (by simp) hkt
  have hc7 := curvTerm25D_sound (mag := (sMulNat cert.c7 2).mag) (d := 7) (by simp) hkt
  have hc9 := curvTerm25D_sound (mag := (sMulNat cert.c9 2).mag) (d := 9) (by simp) hkt
  have hc11 := curvTerm25D_sound (mag := (sMulNat cert.c11 2).mag) (d := 11) (by simp) hkt
  have hc13 := curvTerm25D_sound (mag := (sMulNat cert.c13 2).mag) (d := 13) (by simp) hkt
  have hc15 := curvTerm25D_sound (mag := (sMulNat cert.c15 2).mag) (d := 15) (by simp) hkt
  have hc17 := curvTerm25D_sound (mag := (sMulNat cert.c17 2).mag) (d := 17) (by simp) hkt
  have hc19 := curvTerm25D_sound (mag := (sMulNat cert.c19 2).mag) (d := 19) (by simp) hkt
  have hc21 := curvTerm25D_sound (mag := (sMulNat cert.c21 2).mag) (d := 21) (by simp) hkt
  have hc23 := curvTerm25D_sound (mag := (sMulNat cert.c23 2).mag) (d := 23) (by simp) hkt
  have hc25 := curvTerm25D_sound (mag := cert.unitA2Mag) (d := 25) (by simp) hkt
  have hr2 := realRadiiDeriv2_bound t cert.rads hall
  have hsmR : (calcSmallRQuad2 cert.rads : ℝ) ≤ (cert.smallRQuad2 : ℝ) := by exact_mod_cast hsmall
  have hunR : (calcUnitA2Mag cert.rads : ℝ) ≤ (cert.unitA2Mag : ℝ) := by exact_mod_cast hunitA
  have hr2' : |realRadiiDeriv2 cert.rads t| ≤
      (cert.smallRQuad2 : ℝ) + (curvTerm25D cert.unitA2Mag 25 k : ℝ) := by
    have hm25 : (calcUnitA2Mag cert.rads : ℝ) * |sphericalOmegaDeriv2 25 t| ≤
        (cert.unitA2Mag : ℝ) * |sphericalOmegaDeriv2 25 t| :=
      mul_le_mul_of_nonneg_right hunR (abs_nonneg _)
    linarith
  unfold realGDeriv2 mSecondDerivUb25D
  change |(sMulNat cert.c3 2).toReal * sphericalOmegaDeriv2 3 t +
      (sMulNat cert.c5 2).toReal * sphericalOmegaDeriv2 5 t +
      (sMulNat cert.c7 2).toReal * sphericalOmegaDeriv2 7 t +
      (sMulNat cert.c9 2).toReal * sphericalOmegaDeriv2 9 t +
      (sMulNat cert.c11 2).toReal * sphericalOmegaDeriv2 11 t +
      (sMulNat cert.c13 2).toReal * sphericalOmegaDeriv2 13 t +
      (sMulNat cert.c15 2).toReal * sphericalOmegaDeriv2 15 t +
      (sMulNat cert.c17 2).toReal * sphericalOmegaDeriv2 17 t +
      (sMulNat cert.c19 2).toReal * sphericalOmegaDeriv2 19 t +
      (sMulNat cert.c21 2).toReal * sphericalOmegaDeriv2 21 t +
      (sMulNat cert.c23 2).toReal * sphericalOmegaDeriv2 23 t +
      realRadiiDeriv2 cert.rads t| ≤
    (Nat.add cert.smallRQuad2
      (Nat.add (curvTerm25D (sMulNat cert.c3 2).mag 3 k)
        (Nat.add (curvTerm25D (sMulNat cert.c5 2).mag 5 k)
          (Nat.add (curvTerm25D (sMulNat cert.c7 2).mag 7 k)
            (Nat.add (curvTerm25D (sMulNat cert.c9 2).mag 9 k)
              (Nat.add (curvTerm25D (sMulNat cert.c11 2).mag 11 k)
                (Nat.add (curvTerm25D (sMulNat cert.c13 2).mag 13 k)
                  (Nat.add (curvTerm25D (sMulNat cert.c15 2).mag 15 k)
                    (Nat.add (curvTerm25D (sMulNat cert.c17 2).mag 17 k)
                      (Nat.add (curvTerm25D (sMulNat cert.c19 2).mag 19 k)
                        (Nat.add (curvTerm25D (sMulNat cert.c21 2).mag 21 k)
                          (Nat.add (curvTerm25D (sMulNat cert.c23 2).mag 23 k)
                                   (curvTerm25D cert.unitA2Mag 25 k)))))))))))) : ℝ)
  simp only [nat_add_def, Nat.cast_add]
  have habs_term : ∀ (a : SInt) (d : Nat),
      |a.toReal * sphericalOmegaDeriv2 d t| = (a.mag : ℝ) * |sphericalOmegaDeriv2 d t| := by
    intro a d; rw [abs_mul, abs_sInt_toReal]
  have htri := abs_sum12_le
    ((sMulNat cert.c3 2).toReal * sphericalOmegaDeriv2 3 t)
    ((sMulNat cert.c5 2).toReal * sphericalOmegaDeriv2 5 t)
    ((sMulNat cert.c7 2).toReal * sphericalOmegaDeriv2 7 t)
    ((sMulNat cert.c9 2).toReal * sphericalOmegaDeriv2 9 t)
    ((sMulNat cert.c11 2).toReal * sphericalOmegaDeriv2 11 t)
    ((sMulNat cert.c13 2).toReal * sphericalOmegaDeriv2 13 t)
    ((sMulNat cert.c15 2).toReal * sphericalOmegaDeriv2 15 t)
    ((sMulNat cert.c17 2).toReal * sphericalOmegaDeriv2 17 t)
    ((sMulNat cert.c19 2).toReal * sphericalOmegaDeriv2 19 t)
    ((sMulNat cert.c21 2).toReal * sphericalOmegaDeriv2 21 t)
    ((sMulNat cert.c23 2).toReal * sphericalOmegaDeriv2 23 t)
    (realRadiiDeriv2 cert.rads t)
  rw [habs_term, habs_term, habs_term, habs_term, habs_term, habs_term, habs_term, habs_term,
    habs_term, habs_term, habs_term] at htri
  linarith

private theorem accumRadiiMidpoint25D_sound {t0Num : Nat} (ht0 : t0Num ≤ 26213 * T_GRID) :
    ∀ (rs : List RationalRadius) (gAcc lAcc gOut lOut : SInt),
      checkAllRadii rs = true →
      accumRadiiMidpoint25D t0Num rs gAcc lAcc = (true, gOut, lOut) →
      let t0 : ℝ := (t0Num : ℝ) / (T_GRID : ℝ)
      |gOut.toReal - (gAcc.toReal + (B_EVAL : ℝ) * realRadiiSum rs t0)| ≤
        3 * (sumAlphaMag rs : ℝ) ∧
      |lOut.toReal - (lAcc.toReal + (B_EVAL : ℝ) * (t0 * realRadiiDeriv1 rs t0))| ≤
        115 * (sumAlphaMag rs : ℝ)
  | [], gAcc, lAcc, gOut, lOut, _, hacc => by
    unfold accumRadiiMidpoint25D at hacc
    simp only [Prod.mk.injEq, true_and] at hacc
    rcases hacc with ⟨rfl, rfl⟩
    simp [realRadiiSum, realRadiiDeriv1, sumAlphaMag]
  | r :: rs, gAcc, lAcc, gOut, lOut, hall, hacc => by
    unfold checkAllRadii at hall
    rw [Bool.and_eq_true] at hall
    have hr := checkRationalRadius_bounds hall.1
    unfold accumRadiiMidpoint25D at hacc
    rcases hev : evalOmPair25D 23 25 r.rNum r.rDen r.rHi t0Num with ⟨_ | _, om23, om25⟩
    · rw [hev] at hacc; simp at hacc
    · rw [hev] at hacc
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hacc
      rcases evalOmPair25D_sound (by simp) hr.1 hr.2.2.1 hr.2.2.2 ht0 hev
        with ⟨he23, he25⟩
      try dsimp only at he23 he25 ⊢
      have hu23 : (ulpErrOf 23 : ℝ) = 2 := by norm_num [ulpErrOf]
      have hu25 : (ulpErrOf 25 : ℝ) = 3 := by norm_num [ulpErrOf]
      rw [hu23] at he23; rw [hu25] at he25
      let t0 : ℝ := (t0Num : ℝ) / (T_GRID : ℝ)
      let ρ : ℝ := radToReal r
      have ih := accumRadiiMidpoint25D_sound ht0 rs
        (sAdd gAcc (sMul r.alpha om25))
        (sAdd lAcc (sMul (sMulNat r.alpha 23) (sSub om23 om25)))
        gOut lOut hall.2 hacc
      try dsimp only at ih
      simp only [realRadiiSum, realRadiiDeriv1, sumAlphaMag,
        nat_add_def, Nat.cast_add, sAdd_toReal, sMul_toReal, sMulNat_toReal, sSub_toReal,
        Nat.cast_ofNat] at ih ⊢
      change (|gOut.toReal - (gAcc.toReal + r.alpha.toReal * om25.toReal +
          (B_EVAL : ℝ) * realRadiiSum rs t0)| ≤ 3 * (sumAlphaMag rs : ℝ)) ∧ _ at ih
      have hg_step :
          |r.alpha.toReal * om25.toReal - (B_EVAL : ℝ) * (r.alpha.toReal * sphericalOmega 25 (ρ * t0))| ≤
            3 * (r.alpha.mag : ℝ) := by
        have hrew : r.alpha.toReal * om25.toReal -
            (B_EVAL : ℝ) * (r.alpha.toReal * sphericalOmega 25 (ρ * t0)) =
            r.alpha.toReal * (om25.toReal - (B_EVAL : ℝ) * sphericalOmega 25 (ρ * t0)) := by ring
        rw [hrew, abs_mul, abs_sInt_toReal, mul_comm (3 : ℝ)]
        exact mul_le_mul_of_nonneg_left he25 (Nat.cast_nonneg _)
      have hl_id : t0 * (r.alpha.toReal * ρ * sphericalOmegaDeriv 25 (ρ * t0)) =
          (r.alpha.toReal * 23) * (sphericalOmega 23 (ρ * t0) - sphericalOmega 25 (ρ * t0)) := by
        have hm := mul_sphericalOmegaDeriv (d := 25) (by omega) (ρ * t0)
        norm_num at hm
        calc t0 * (r.alpha.toReal * ρ * sphericalOmegaDeriv 25 (ρ * t0))
          _ = r.alpha.toReal * ((ρ * t0) * sphericalOmegaDeriv 25 (ρ * t0)) := by ring
          _ = r.alpha.toReal * (23 * (sphericalOmega 23 (ρ * t0) - sphericalOmega 25 (ρ * t0))) := by
              rw [hm]
          _ = _ := by ring
      have hl_step :
          |(r.alpha.toReal * 23) * (om23.toReal - om25.toReal) -
              (B_EVAL : ℝ) * (t0 * (r.alpha.toReal * ρ * sphericalOmegaDeriv 25 (ρ * t0)))| ≤
            115 * (r.alpha.mag : ℝ) := by
        rw [hl_id]
        have hrew :
            (r.alpha.toReal * 23) * (om23.toReal - om25.toReal) -
              (B_EVAL : ℝ) * ((r.alpha.toReal * 23) *
                (sphericalOmega 23 (ρ * t0) - sphericalOmega 25 (ρ * t0))) =
            r.alpha.toReal * (23 * ((om23.toReal - (B_EVAL : ℝ) * sphericalOmega 23 (ρ * t0)) -
              (om25.toReal - (B_EVAL : ℝ) * sphericalOmega 25 (ρ * t0)))) := by ring
        rw [hrew, abs_mul, abs_sInt_toReal, abs_mul, show |(23 : ℝ)| = 23 by norm_num]
        have hdiff5 :
            |(om23.toReal - (B_EVAL : ℝ) * sphericalOmega 23 (ρ * t0)) -
              (om25.toReal - (B_EVAL : ℝ) * sphericalOmega 25 (ρ * t0))| ≤ 5 :=
          (abs_sub _ _).trans (by linarith [he23, he25])
        calc (r.alpha.mag : ℝ) * (23 * |(om23.toReal - (B_EVAL : ℝ) * sphericalOmega 23 (ρ * t0)) -
                (om25.toReal - (B_EVAL : ℝ) * sphericalOmega 25 (ρ * t0))|)
          _ ≤ (r.alpha.mag : ℝ) * (23 * 5) :=
              mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
          _ = 115 * (r.alpha.mag : ℝ) := by ring
      refine ⟨?_, ?_⟩
      · change |gOut.toReal - (gAcc.toReal + (B_EVAL : ℝ) *
            (r.alpha.toReal * sphericalOmega 25 (ρ * t0) + realRadiiSum rs t0))| ≤ _
        have hsplit :
            gOut.toReal - (gAcc.toReal + (B_EVAL : ℝ) *
              (r.alpha.toReal * sphericalOmega 25 (ρ * t0) + realRadiiSum rs t0)) =
            (gOut.toReal - (gAcc.toReal + r.alpha.toReal * om25.toReal +
              (B_EVAL : ℝ) * realRadiiSum rs t0)) +
            (r.alpha.toReal * om25.toReal -
              (B_EVAL : ℝ) * (r.alpha.toReal * sphericalOmega 25 (ρ * t0))) := by ring
        rw [hsplit]
        exact (abs_add_le _ _).trans (by linarith [ih.1, hg_step])
      · have hsplit :
            lOut.toReal - (lAcc.toReal + (B_EVAL : ℝ) *
              (t0 * (r.alpha.toReal * ρ * sphericalOmegaDeriv 25 (ρ * t0) +
                realRadiiDeriv1 rs t0))) =
            (lOut.toReal - (lAcc.toReal +
              r.alpha.toReal * 23 * (om23.toReal - om25.toReal) +
              (B_EVAL : ℝ) * (t0 * realRadiiDeriv1 rs t0))) +
            ((r.alpha.toReal * 23) * (om23.toReal - om25.toReal) -
              (B_EVAL : ℝ) * (t0 * (r.alpha.toReal * ρ * sphericalOmegaDeriv 25 (ρ * t0)))) := by
          ring
        rw [hsplit]
        exact (abs_add_le _ _).trans (by linarith [ih.2, hl_step])

private theorem midpoint_g_err_le (cert : GlobalCert25D) (t0 : ℝ)
    (om3Val om5Val om7Val om9Val om11Val om13Val om15Val om17Val om19Val om21Val om23Val gInit gApp : SInt)
    (herrG : Nat.add (Nat.mul 66 (sMulNat cert.c3 2).mag)
      (Nat.add (Nat.mul 13 (sMulNat cert.c5 2).mag)
        (Nat.add (Nat.mul 3 (sMulNat cert.c7 2).mag)
          (Nat.add
            (Nat.mul 2
              (Nat.add (sMulNat cert.c9 2).mag
                (Nat.add (sMulNat cert.c11 2).mag
                  (Nat.add (sMulNat cert.c13 2).mag
                    (Nat.add (sMulNat cert.c15 2).mag
                      (Nat.add (sMulNat cert.c17 2).mag
                        (Nat.add (sMulNat cert.c19 2).mag
                          (Nat.add (sMulNat cert.c21 2).mag (sMulNat cert.c23 2).mag))))))))
            (Nat.mul 3 (sumAlphaMag cert.rads))))) ≤ cert.errG)
    (hgInit : gInit = sAdd (sOfNat (Nat.mul cert.zZeroScaled B_EVAL))
      (sAdd (sMul (sMulNat cert.c3 2) om3Val)
        (sAdd (sMul (sMulNat cert.c5 2) om5Val)
          (sAdd (sMul (sMulNat cert.c7 2) om7Val)
            (sAdd (sMul (sMulNat cert.c9 2) om9Val)
              (sAdd (sMul (sMulNat cert.c11 2) om11Val)
                (sAdd (sMul (sMulNat cert.c13 2) om13Val)
                  (sAdd (sMul (sMulNat cert.c15 2) om15Val)
                    (sAdd (sMul (sMulNat cert.c17 2) om17Val)
                      (sAdd (sMul (sMulNat cert.c19 2) om19Val)
                        (sAdd (sMul (sMulNat cert.c21 2) om21Val)
                              (sMul (sMulNat cert.c23 2) om23Val))))))))))))
    (ho3 : |om3Val.toReal - (B_EVAL : ℝ) * sphericalOmega 3 t0| ≤ 66)
    (ho5 : |om5Val.toReal - (B_EVAL : ℝ) * sphericalOmega 5 t0| ≤ 13)
    (ho7 : |om7Val.toReal - (B_EVAL : ℝ) * sphericalOmega 7 t0| ≤ 3)
    (ho9 : |om9Val.toReal - (B_EVAL : ℝ) * sphericalOmega 9 t0| ≤ 2)
    (ho11 : |om11Val.toReal - (B_EVAL : ℝ) * sphericalOmega 11 t0| ≤ 2)
    (ho13 : |om13Val.toReal - (B_EVAL : ℝ) * sphericalOmega 13 t0| ≤ 2)
    (ho15 : |om15Val.toReal - (B_EVAL : ℝ) * sphericalOmega 15 t0| ≤ 2)
    (ho17 : |om17Val.toReal - (B_EVAL : ℝ) * sphericalOmega 17 t0| ≤ 2)
    (ho19 : |om19Val.toReal - (B_EVAL : ℝ) * sphericalOmega 19 t0| ≤ 2)
    (ho21 : |om21Val.toReal - (B_EVAL : ℝ) * sphericalOmega 21 t0| ≤ 2)
    (ho23 : |om23Val.toReal - (B_EVAL : ℝ) * sphericalOmega 23 t0| ≤ 2)
    (hrG : |gApp.toReal - (gInit.toReal + (B_EVAL : ℝ) * realRadiiSum cert.rads t0)| ≤
      3 * (sumAlphaMag cert.rads : ℝ)) :
    |gApp.toReal - (B_EVAL : ℝ) * realG cert t0| ≤ (cert.errG : ℝ) := by
  have herrG_r :
      66 * ((sMulNat cert.c3 2).mag : ℝ) + 13 * ((sMulNat cert.c5 2).mag : ℝ) +
        3 * ((sMulNat cert.c7 2).mag : ℝ) +
        2 * (((sMulNat cert.c9 2).mag : ℝ) + ((sMulNat cert.c11 2).mag : ℝ) +
          ((sMulNat cert.c13 2).mag : ℝ) + ((sMulNat cert.c15 2).mag : ℝ) +
          ((sMulNat cert.c17 2).mag : ℝ) + ((sMulNat cert.c19 2).mag : ℝ) +
          ((sMulNat cert.c21 2).mag : ℝ) + ((sMulNat cert.c23 2).mag : ℝ)) +
        3 * (sumAlphaMag cert.rads : ℝ) ≤ (cert.errG : ℝ) := by
    simp only [nat_mul_def, nat_add_def] at herrG
    have hcast : (((66 * (sMulNat cert.c3 2).mag +
        (13 * (sMulNat cert.c5 2).mag +
          (3 * (sMulNat cert.c7 2).mag +
            (2 * ((sMulNat cert.c9 2).mag + ((sMulNat cert.c11 2).mag +
              ((sMulNat cert.c13 2).mag + ((sMulNat cert.c15 2).mag +
                ((sMulNat cert.c17 2).mag + ((sMulNat cert.c19 2).mag +
                  ((sMulNat cert.c21 2).mag + (sMulNat cert.c23 2).mag))))))) +
              3 * sumAlphaMag cert.rads)))) : Nat) : ℝ) ≤
        (cert.errG : ℝ) := by exact_mod_cast herrG
    push_cast at hcast; linarith
  have term_g : ∀ (a v : SInt) (d : Nat) (U : ℝ),
      |v.toReal - (B_EVAL : ℝ) * sphericalOmega d t0| ≤ U →
      |a.toReal * v.toReal - (B_EVAL : ℝ) * (a.toReal * sphericalOmega d t0)| ≤
        U * (a.mag : ℝ) := by
    intro a v d U hv
    have hrew : a.toReal * v.toReal - (B_EVAL : ℝ) * (a.toReal * sphericalOmega d t0) =
        a.toReal * (v.toReal - (B_EVAL : ℝ) * sphericalOmega d t0) := by ring
    rw [hrew, abs_mul, abs_sInt_toReal, mul_comm U]
    exact mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)
  have hg3 := term_g (sMulNat cert.c3 2) om3Val 3 66 ho3
  have hg5 := term_g (sMulNat cert.c5 2) om5Val 5 13 ho5
  have hg7 := term_g (sMulNat cert.c7 2) om7Val 7 3 ho7
  have hg9 := term_g (sMulNat cert.c9 2) om9Val 9 2 ho9
  have hg11 := term_g (sMulNat cert.c11 2) om11Val 11 2 ho11
  have hg13 := term_g (sMulNat cert.c13 2) om13Val 13 2 ho13
  have hg15 := term_g (sMulNat cert.c15 2) om15Val 15 2 ho15
  have hg17 := term_g (sMulNat cert.c17 2) om17Val 17 2 ho17
  have hg19 := term_g (sMulNat cert.c19 2) om19Val 19 2 ho19
  have hg21 := term_g (sMulNat cert.c21 2) om21Val 21 2 ho21
  have hg23 := term_g (sMulNat cert.c23 2) om23Val 23 2 ho23
  have hgInit_eq : gInit.toReal =
      (cert.zZeroScaled : ℝ) * (B_EVAL : ℝ) +
      (sMulNat cert.c3 2).toReal * om3Val.toReal + (sMulNat cert.c5 2).toReal * om5Val.toReal +
      (sMulNat cert.c7 2).toReal * om7Val.toReal + (sMulNat cert.c9 2).toReal * om9Val.toReal +
      (sMulNat cert.c11 2).toReal * om11Val.toReal + (sMulNat cert.c13 2).toReal * om13Val.toReal +
      (sMulNat cert.c15 2).toReal * om15Val.toReal + (sMulNat cert.c17 2).toReal * om17Val.toReal +
      (sMulNat cert.c19 2).toReal * om19Val.toReal + (sMulNat cert.c21 2).toReal * om21Val.toReal +
      (sMulNat cert.c23 2).toReal * om23Val.toReal := by
    rw [hgInit]
    simp only [sAdd_toReal, sOfNat_toReal, sMul_toReal, nat_mul_def, Nat.cast_mul]
    ring
  have hdecomp :
      gApp.toReal - (B_EVAL : ℝ) * realG cert t0 =
      (gApp.toReal - (gInit.toReal + (B_EVAL : ℝ) * realRadiiSum cert.rads t0)) +
      ((sMulNat cert.c3 2).toReal * om3Val.toReal -
        (B_EVAL : ℝ) * ((sMulNat cert.c3 2).toReal * sphericalOmega 3 t0)) +
      ((sMulNat cert.c5 2).toReal * om5Val.toReal -
        (B_EVAL : ℝ) * ((sMulNat cert.c5 2).toReal * sphericalOmega 5 t0)) +
      ((sMulNat cert.c7 2).toReal * om7Val.toReal -
        (B_EVAL : ℝ) * ((sMulNat cert.c7 2).toReal * sphericalOmega 7 t0)) +
      ((sMulNat cert.c9 2).toReal * om9Val.toReal -
        (B_EVAL : ℝ) * ((sMulNat cert.c9 2).toReal * sphericalOmega 9 t0)) +
      ((sMulNat cert.c11 2).toReal * om11Val.toReal -
        (B_EVAL : ℝ) * ((sMulNat cert.c11 2).toReal * sphericalOmega 11 t0)) +
      ((sMulNat cert.c13 2).toReal * om13Val.toReal -
        (B_EVAL : ℝ) * ((sMulNat cert.c13 2).toReal * sphericalOmega 13 t0)) +
      ((sMulNat cert.c15 2).toReal * om15Val.toReal -
        (B_EVAL : ℝ) * ((sMulNat cert.c15 2).toReal * sphericalOmega 15 t0)) +
      ((sMulNat cert.c17 2).toReal * om17Val.toReal -
        (B_EVAL : ℝ) * ((sMulNat cert.c17 2).toReal * sphericalOmega 17 t0)) +
      ((sMulNat cert.c19 2).toReal * om19Val.toReal -
        (B_EVAL : ℝ) * ((sMulNat cert.c19 2).toReal * sphericalOmega 19 t0)) +
      ((sMulNat cert.c21 2).toReal * om21Val.toReal -
        (B_EVAL : ℝ) * ((sMulNat cert.c21 2).toReal * sphericalOmega 21 t0)) +
      ((sMulNat cert.c23 2).toReal * om23Val.toReal -
        (B_EVAL : ℝ) * ((sMulNat cert.c23 2).toReal * sphericalOmega 23 t0)) := by
    rw [hgInit_eq]; unfold realG; ring
  rw [hdecomp]
  exact (abs_sum12_le ..).trans (by linarith)

private theorem midpoint_l_err_le (cert : GlobalCert25D) (t0 : ℝ)
    (c1Eval om3Val om5Val om7Val om9Val om11Val om13Val om15Val om17Val om19Val om21Val om23Val lInit lApp : SInt)
    (herrL : Nat.add (Nat.mul 2626 (sMulNat cert.c3 2).mag)
      (Nat.add (Nat.mul 237 (sMulNat cert.c5 2).mag)
        (Nat.add (Nat.mul 80 (sMulNat cert.c7 2).mag)
          (Nat.add (Nat.mul 35 (sMulNat cert.c9 2).mag)
            (Nat.add (Nat.mul 36 (sMulNat cert.c11 2).mag)
              (Nat.add (Nat.mul 44 (sMulNat cert.c13 2).mag)
                (Nat.add (Nat.mul 52 (sMulNat cert.c15 2).mag)
                  (Nat.add (Nat.mul 60 (sMulNat cert.c17 2).mag)
                    (Nat.add (Nat.mul 68 (sMulNat cert.c19 2).mag)
                      (Nat.add (Nat.mul 76 (sMulNat cert.c21 2).mag)
                        (Nat.add (Nat.mul 84 (sMulNat cert.c23 2).mag)
                                 (Nat.mul 115 (sumAlphaMag cert.rads)))))))))))) ≤ cert.errL)
    (hlInit : lInit = sAdd (sMul (sMulNat cert.c3 2) (sSub c1Eval om3Val))
      (sAdd (sMul (sMulNat (sMulNat cert.c5 2) 3) (sSub om3Val om5Val))
        (sAdd (sMul (sMulNat (sMulNat cert.c7 2) 5) (sSub om5Val om7Val))
          (sAdd (sMul (sMulNat (sMulNat cert.c9 2) 7) (sSub om7Val om9Val))
            (sAdd (sMul (sMulNat (sMulNat cert.c11 2) 9) (sSub om9Val om11Val))
              (sAdd (sMul (sMulNat (sMulNat cert.c13 2) 11) (sSub om11Val om13Val))
                (sAdd (sMul (sMulNat (sMulNat cert.c15 2) 13) (sSub om13Val om15Val))
                  (sAdd (sMul (sMulNat (sMulNat cert.c17 2) 15) (sSub om15Val om17Val))
                    (sAdd (sMul (sMulNat (sMulNat cert.c19 2) 17) (sSub om17Val om19Val))
                      (sAdd (sMul (sMulNat (sMulNat cert.c21 2) 19) (sSub om19Val om21Val))
                            (sMul (sMulNat (sMulNat cert.c23 2) 21) (sSub om21Val om23Val))))))))))))
    (hc1 : |c1Eval.toReal - (B_EVAL : ℝ) * Real.cos t0| ≤ 2560)
    (ho3 : |om3Val.toReal - (B_EVAL : ℝ) * sphericalOmega 3 t0| ≤ 66)
    (ho5 : |om5Val.toReal - (B_EVAL : ℝ) * sphericalOmega 5 t0| ≤ 13)
    (ho7 : |om7Val.toReal - (B_EVAL : ℝ) * sphericalOmega 7 t0| ≤ 3)
    (ho9 : |om9Val.toReal - (B_EVAL : ℝ) * sphericalOmega 9 t0| ≤ 2)
    (ho11 : |om11Val.toReal - (B_EVAL : ℝ) * sphericalOmega 11 t0| ≤ 2)
    (ho13 : |om13Val.toReal - (B_EVAL : ℝ) * sphericalOmega 13 t0| ≤ 2)
    (ho15 : |om15Val.toReal - (B_EVAL : ℝ) * sphericalOmega 15 t0| ≤ 2)
    (ho17 : |om17Val.toReal - (B_EVAL : ℝ) * sphericalOmega 17 t0| ≤ 2)
    (ho19 : |om19Val.toReal - (B_EVAL : ℝ) * sphericalOmega 19 t0| ≤ 2)
    (ho21 : |om21Val.toReal - (B_EVAL : ℝ) * sphericalOmega 21 t0| ≤ 2)
    (ho23 : |om23Val.toReal - (B_EVAL : ℝ) * sphericalOmega 23 t0| ≤ 2)
    (hrL : |lApp.toReal - (lInit.toReal + (B_EVAL : ℝ) * (t0 * realRadiiDeriv1 cert.rads t0))| ≤
      115 * (sumAlphaMag cert.rads : ℝ)) :
    |lApp.toReal - (B_EVAL : ℝ) * (t0 * realGDeriv1 cert t0)| ≤ (cert.errL : ℝ) := by
  have herrL_r :
      2626 * ((sMulNat cert.c3 2).mag : ℝ) + 237 * ((sMulNat cert.c5 2).mag : ℝ) +
        80 * ((sMulNat cert.c7 2).mag : ℝ) + 35 * ((sMulNat cert.c9 2).mag : ℝ) +
        36 * ((sMulNat cert.c11 2).mag : ℝ) + 44 * ((sMulNat cert.c13 2).mag : ℝ) +
        52 * ((sMulNat cert.c15 2).mag : ℝ) + 60 * ((sMulNat cert.c17 2).mag : ℝ) +
        68 * ((sMulNat cert.c19 2).mag : ℝ) + 76 * ((sMulNat cert.c21 2).mag : ℝ) +
        84 * ((sMulNat cert.c23 2).mag : ℝ) + 115 * (sumAlphaMag cert.rads : ℝ) ≤
      (cert.errL : ℝ) := by
    simp only [nat_mul_def, nat_add_def] at herrL
    have hcast : (((2626 * (sMulNat cert.c3 2).mag + (237 * (sMulNat cert.c5 2).mag +
        (80 * (sMulNat cert.c7 2).mag + (35 * (sMulNat cert.c9 2).mag +
        (36 * (sMulNat cert.c11 2).mag + (44 * (sMulNat cert.c13 2).mag +
        (52 * (sMulNat cert.c15 2).mag + (60 * (sMulNat cert.c17 2).mag +
        (68 * (sMulNat cert.c19 2).mag + (76 * (sMulNat cert.c21 2).mag +
        (84 * (sMulNat cert.c23 2).mag + 115 * sumAlphaMag cert.rads))))))))))) : Nat) : ℝ) ≤
        (cert.errL : ℝ) := by
      exact_mod_cast herrL
    push_cast at hcast; linarith
  have hl3 :
      |(sMulNat cert.c3 2).toReal * (c1Eval.toReal - om3Val.toReal) -
        (B_EVAL : ℝ) * ((sMulNat cert.c3 2).toReal * (t0 * sphericalOmegaDeriv 3 t0))| ≤
      2626 * ((sMulNat cert.c3 2).mag : ℝ) := by
    rw [mul_sphericalOmegaDeriv_3 t0]
    have hrew :
        (sMulNat cert.c3 2).toReal * (c1Eval.toReal - om3Val.toReal) -
          (B_EVAL : ℝ) * ((sMulNat cert.c3 2).toReal * (Real.cos t0 - sphericalOmega 3 t0)) =
        (sMulNat cert.c3 2).toReal * ((c1Eval.toReal - (B_EVAL : ℝ) * Real.cos t0) -
          (om3Val.toReal - (B_EVAL : ℝ) * sphericalOmega 3 t0)) := by ring
    rw [hrew, abs_mul, abs_sInt_toReal, mul_comm (2626 : ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (by linarith [hc1, ho3])) (Nat.cast_nonneg _)
  have term_l : ∀ (a vPrev vCur : SInt) (d : Nat) (Up Uc : ℝ), 4 ≤ d →
      |vPrev.toReal - (B_EVAL : ℝ) * sphericalOmega (d - 2) t0| ≤ Up →
      |vCur.toReal - (B_EVAL : ℝ) * sphericalOmega d t0| ≤ Uc →
      |(a.toReal * ((d - 2 : Nat) : ℝ)) * (vPrev.toReal - vCur.toReal) -
          (B_EVAL : ℝ) * (a.toReal * (t0 * sphericalOmegaDeriv d t0))| ≤
        ((Up + Uc) * ((d - 2 : Nat) : ℝ)) * (a.mag : ℝ) := by
    intro a vPrev vCur d Up Uc hd4 hp hc
    rw [mul_sphericalOmegaDeriv hd4 t0]
    have hrew :
        (a.toReal * ((d - 2 : Nat) : ℝ)) * (vPrev.toReal - vCur.toReal) -
          (B_EVAL : ℝ) * (a.toReal * (((d - 2 : Nat) : ℝ) *
            (sphericalOmega (d - 2) t0 - sphericalOmega d t0))) =
        a.toReal * (((d - 2 : Nat) : ℝ) *
          ((vPrev.toReal - (B_EVAL : ℝ) * sphericalOmega (d - 2) t0) -
            (vCur.toReal - (B_EVAL : ℝ) * sphericalOmega d t0))) := by ring
    rw [hrew, abs_mul, abs_sInt_toReal, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hsum :
        |(vPrev.toReal - (B_EVAL : ℝ) * sphericalOmega (d - 2) t0) -
          (vCur.toReal - (B_EVAL : ℝ) * sphericalOmega d t0)| ≤ Up + Uc :=
      (abs_sub _ _).trans (by linarith [hp, hc])
    calc (a.mag : ℝ) * (((d - 2 : Nat) : ℝ) *
            |(vPrev.toReal - (B_EVAL : ℝ) * sphericalOmega (d - 2) t0) -
              (vCur.toReal - (B_EVAL : ℝ) * sphericalOmega d t0)|)
      _ ≤ (a.mag : ℝ) * (((d - 2 : Nat) : ℝ) * (Up + Uc)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      _ = ((Up + Uc) * ((d - 2 : Nat) : ℝ)) * (a.mag : ℝ) := by ring
  have hl5 := term_l (sMulNat cert.c5 2) om3Val om5Val 5 66 13 (by omega) ho3 ho5
  have hl7 := term_l (sMulNat cert.c7 2) om5Val om7Val 7 13 3 (by omega) ho5 ho7
  have hl9 := term_l (sMulNat cert.c9 2) om7Val om9Val 9 3 2 (by omega) ho7 ho9
  have hl11 := term_l (sMulNat cert.c11 2) om9Val om11Val 11 2 2 (by omega) ho9 ho11
  have hl13 := term_l (sMulNat cert.c13 2) om11Val om13Val 13 2 2 (by omega) ho11 ho13
  have hl15 := term_l (sMulNat cert.c15 2) om13Val om15Val 15 2 2 (by omega) ho13 ho15
  have hl17 := term_l (sMulNat cert.c17 2) om15Val om17Val 17 2 2 (by omega) ho15 ho17
  have hl19 := term_l (sMulNat cert.c19 2) om17Val om19Val 19 2 2 (by omega) ho17 ho19
  have hl21 := term_l (sMulNat cert.c21 2) om19Val om21Val 21 2 2 (by omega) ho19 ho21
  have hl23 := term_l (sMulNat cert.c23 2) om21Val om23Val 23 2 2 (by omega) ho21 ho23
  norm_num at hl5 hl7 hl9 hl11 hl13 hl15 hl17 hl19 hl21 hl23
  have hlInit_eq : lInit.toReal =
      (sMulNat cert.c3 2).toReal * (c1Eval.toReal - om3Val.toReal) +
      ((sMulNat cert.c5 2).toReal * 3) * (om3Val.toReal - om5Val.toReal) +
      ((sMulNat cert.c7 2).toReal * 5) * (om5Val.toReal - om7Val.toReal) +
      ((sMulNat cert.c9 2).toReal * 7) * (om7Val.toReal - om9Val.toReal) +
      ((sMulNat cert.c11 2).toReal * 9) * (om9Val.toReal - om11Val.toReal) +
      ((sMulNat cert.c13 2).toReal * 11) * (om11Val.toReal - om13Val.toReal) +
      ((sMulNat cert.c15 2).toReal * 13) * (om13Val.toReal - om15Val.toReal) +
      ((sMulNat cert.c17 2).toReal * 15) * (om15Val.toReal - om17Val.toReal) +
      ((sMulNat cert.c19 2).toReal * 17) * (om17Val.toReal - om19Val.toReal) +
      ((sMulNat cert.c21 2).toReal * 19) * (om19Val.toReal - om21Val.toReal) +
      ((sMulNat cert.c23 2).toReal * 21) * (om21Val.toReal - om23Val.toReal) := by
    rw [hlInit]
    simp only [sAdd_toReal, sMul_toReal, sMulNat_toReal, sSub_toReal, Nat.cast_ofNat]
    ring
  have hdecomp :
      lApp.toReal - (B_EVAL : ℝ) * (t0 * realGDeriv1 cert t0) =
      (lApp.toReal - (lInit.toReal + (B_EVAL : ℝ) * (t0 * realRadiiDeriv1 cert.rads t0))) +
      ((sMulNat cert.c3 2).toReal * (c1Eval.toReal - om3Val.toReal) -
        (B_EVAL : ℝ) * ((sMulNat cert.c3 2).toReal * (t0 * sphericalOmegaDeriv 3 t0))) +
      (((sMulNat cert.c5 2).toReal * 3) * (om3Val.toReal - om5Val.toReal) -
        (B_EVAL : ℝ) * ((sMulNat cert.c5 2).toReal * (t0 * sphericalOmegaDeriv 5 t0))) +
      (((sMulNat cert.c7 2).toReal * 5) * (om5Val.toReal - om7Val.toReal) -
        (B_EVAL : ℝ) * ((sMulNat cert.c7 2).toReal * (t0 * sphericalOmegaDeriv 7 t0))) +
      (((sMulNat cert.c9 2).toReal * 7) * (om7Val.toReal - om9Val.toReal) -
        (B_EVAL : ℝ) * ((sMulNat cert.c9 2).toReal * (t0 * sphericalOmegaDeriv 9 t0))) +
      (((sMulNat cert.c11 2).toReal * 9) * (om9Val.toReal - om11Val.toReal) -
        (B_EVAL : ℝ) * ((sMulNat cert.c11 2).toReal * (t0 * sphericalOmegaDeriv 11 t0))) +
      (((sMulNat cert.c13 2).toReal * 11) * (om11Val.toReal - om13Val.toReal) -
        (B_EVAL : ℝ) * ((sMulNat cert.c13 2).toReal * (t0 * sphericalOmegaDeriv 13 t0))) +
      (((sMulNat cert.c15 2).toReal * 13) * (om13Val.toReal - om15Val.toReal) -
        (B_EVAL : ℝ) * ((sMulNat cert.c15 2).toReal * (t0 * sphericalOmegaDeriv 15 t0))) +
      (((sMulNat cert.c17 2).toReal * 15) * (om15Val.toReal - om17Val.toReal) -
        (B_EVAL : ℝ) * ((sMulNat cert.c17 2).toReal * (t0 * sphericalOmegaDeriv 17 t0))) +
      (((sMulNat cert.c19 2).toReal * 17) * (om17Val.toReal - om19Val.toReal) -
        (B_EVAL : ℝ) * ((sMulNat cert.c19 2).toReal * (t0 * sphericalOmegaDeriv 19 t0))) +
      (((sMulNat cert.c21 2).toReal * 19) * (om19Val.toReal - om21Val.toReal) -
        (B_EVAL : ℝ) * ((sMulNat cert.c21 2).toReal * (t0 * sphericalOmegaDeriv 21 t0))) +
      (((sMulNat cert.c23 2).toReal * 21) * (om21Val.toReal - om23Val.toReal) -
        (B_EVAL : ℝ) * ((sMulNat cert.c23 2).toReal * (t0 * sphericalOmegaDeriv 23 t0))) := by
    rw [hlInit_eq]; unfold realGDeriv1; ring
  rw [hdecomp]
  exact (abs_sum12_le ..).trans (by linarith)

set_option maxHeartbeats 1600000 in
theorem checkMidpointAt25D_sound {cert : GlobalCert25D}
    (hg : checkGlobalCert25D cert = true) {t0Num hNum : Nat}
    (hmid : checkMidpointAt25D cert t0Num hNum = true) :
    ∀ {t : ℝ},
      ((t0Num - hNum : Nat) : ℝ) / (T_GRID : ℝ) ≤ t →
      t ≤ ((t0Num + hNum : Nat) : ℝ) / (T_GRID : ℝ) →
      0 ≤ realG cert t := by
  have hg_save := hg
  rcases unpack_checkGlobalCert25D hg with
    ⟨_, htTailMax, hall, _, _, _, _, _, _, _, _, _, herrG, herrL, _⟩
  unfold checkMidpointAt25D checkMidpointWith25D at hmid
  try dsimp only at hmid
  cases hguard : (Nat.ble 1 hNum && Nat.ble (Nat.add T_HALF hNum) t0Num &&
      Nat.ble (Nat.add t0Num hNum) (Nat.mul cert.tTail T_GRID))
  · rw [hguard] at hmid; simp at hmid
  · rw [hguard] at hmid
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmid
    simp only [Bool.and_eq_true, Nat.ble_eq, nat_add_def, nat_mul_def] at hguard
    rcases hguard with ⟨⟨hh1, hlo_ok⟩, hhi_ok⟩
    have ht0_bound : t0Num ≤ 26213 * T_GRID := by
      have : T_TAIL_MAX ≤ 26213 := by unfold T_TAIL_MAX; omega
      have : cert.tTail * T_GRID ≤ 26213 * T_GRID := Nat.mul_le_mul_right T_GRID (htTailMax.trans this)
      omega
    generalize hsc1_eq : evalSinCosNat T_GRID B_HI t0Num = sc1 at hmid
    cases hsc1_ok : sc1.ok
    · rw [hsc1_ok] at hmid; simp at hmid
    · rw [hsc1_ok] at hmid
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmid
      rcases he35 : evalOmPair25D 3 5 1 1 B_HI t0Num with ⟨_ | _, om3Val, om5Val⟩
      · rw [he35] at hmid; simp at hmid
      rcases he79 : evalOmPair25D 7 9 1 1 B_HI t0Num with ⟨_ | _, om7Val, om9Val⟩
      · rw [he35, he79] at hmid; simp at hmid
      rcases he1113 : evalOmPair25D 11 13 1 1 B_HI t0Num with ⟨_ | _, om11Val, om13Val⟩
      · rw [he35, he79, he1113] at hmid; simp at hmid
      rcases he1517 : evalOmPair25D 15 17 1 1 B_HI t0Num with ⟨_ | _, om15Val, om17Val⟩
      · rw [he35, he79, he1113, he1517] at hmid; simp at hmid
      rcases he1921 : evalOmPair25D 19 21 1 1 B_HI t0Num with ⟨_ | _, om19Val, om21Val⟩
      · rw [he35, he79, he1113, he1517, he1921] at hmid; simp at hmid
      rcases he2325 : evalOmPair25D 23 25 1 1 B_HI t0Num with ⟨_ | _, om23Val, om25Unused⟩
      · rw [he35, he79, he1113, he1517, he1921, he2325] at hmid; simp at hmid
      rw [he35, he79, he1113, he1517, he1921, he2325] at hmid
      simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmid
      generalize hgInit_eq :
        sAdd (sOfNat (Nat.mul cert.zZeroScaled B_EVAL))
          (sAdd (sMul (sMulNat cert.c3 2) om3Val)
            (sAdd (sMul (sMulNat cert.c5 2) om5Val)
              (sAdd (sMul (sMulNat cert.c7 2) om7Val)
                (sAdd (sMul (sMulNat cert.c9 2) om9Val)
                  (sAdd (sMul (sMulNat cert.c11 2) om11Val)
                    (sAdd (sMul (sMulNat cert.c13 2) om13Val)
                      (sAdd (sMul (sMulNat cert.c15 2) om15Val)
                        (sAdd (sMul (sMulNat cert.c17 2) om17Val)
                          (sAdd (sMul (sMulNat cert.c19 2) om19Val)
                            (sAdd (sMul (sMulNat cert.c21 2) om21Val)
                                  (sMul (sMulNat cert.c23 2) om23Val))))))))))) = gInit at hmid
      generalize hlInit_eq :
        sAdd (sMul (sMulNat cert.c3 2) (sSub (sMulNat (sSigned (!sc1.cosNeg) sc1.cosMag) LO_TO_EVAL) om3Val))
          (sAdd (sMul (sMulNat (sMulNat cert.c5 2) 3) (sSub om3Val om5Val))
            (sAdd (sMul (sMulNat (sMulNat cert.c7 2) 5) (sSub om5Val om7Val))
              (sAdd (sMul (sMulNat (sMulNat cert.c9 2) 7) (sSub om7Val om9Val))
                (sAdd (sMul (sMulNat (sMulNat cert.c11 2) 9) (sSub om9Val om11Val))
                  (sAdd (sMul (sMulNat (sMulNat cert.c13 2) 11) (sSub om11Val om13Val))
                    (sAdd (sMul (sMulNat (sMulNat cert.c15 2) 13) (sSub om13Val om15Val))
                      (sAdd (sMul (sMulNat (sMulNat cert.c17 2) 15) (sSub om15Val om17Val))
                        (sAdd (sMul (sMulNat (sMulNat cert.c19 2) 17) (sSub om17Val om19Val))
                          (sAdd (sMul (sMulNat (sMulNat cert.c21 2) 19) (sSub om19Val om21Val))
                                (sMul (sMulNat (sMulNat cert.c23 2) 21) (sSub om21Val om23Val))))))))))) = lInit at hmid
      rcases hacc : accumRadiiMidpoint25D t0Num cert.rads gInit lInit with ⟨_ | _, gApp, lApp⟩
      · rw [hacc] at hmid; simp at hmid
      · rw [hacc] at hmid
        try dsimp only at hmid
        cases hgneg : gApp.neg
        · rw [hgneg] at hmid
          simp only [Bool.false_eq_true, Bool.or_false, Bool.not_true, ↓reduceIte,
            Nat.ble_eq, nat_sub_def, nat_add_def, nat_mul_def] at hmid
          intro t ht_lo ht_hi
          let t0 : ℝ := (t0Num : ℝ) / (T_GRID : ℝ)
          let h : ℝ := (hNum : ℝ) / (T_GRID : ℝ)
          have hTG_pos : (0 : ℝ) < (T_GRID : ℝ) := by unfold T_GRID; positivity
          have hBE_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
          have ht0_pos : (0 : ℝ) < (t0Num : ℝ) := by
            have : 1 ≤ t0Num := by unfold T_HALF at hlo_ok; omega
            exact_mod_cast this
          have hh_nn : 0 ≤ h := by dsimp [h]; positivity
          have hle_t0 : hNum ≤ t0Num := by unfold T_HALF at hlo_ok; omega
          have ht_mem : t ∈ Set.Icc (t0 - h) (t0 + h) := by
            dsimp [t0, h]
            constructor
            · have : (t0Num : ℝ) / (T_GRID : ℝ) - (hNum : ℝ) / (T_GRID : ℝ) =
                  ((t0Num - hNum : Nat) : ℝ) / (T_GRID : ℝ) := by
                rw [Nat.cast_sub hle_t0]; ring
              linarith
            · have : (t0Num : ℝ) / (T_GRID : ℝ) + (hNum : ℝ) / (T_GRID : ℝ) =
                  ((t0Num + hNum : Nat) : ℝ) / (T_GRID : ℝ) := by
                push_cast; ring
              linarith
          have hr1_lo : (B_HI : ℝ) ≤ (B_HI : ℝ) * (((1 : Nat) : ℝ) / ((1 : Nat) : ℝ)) := by norm_num
          have hr1_hi : (B_HI : ℝ) * (((1 : Nat) : ℝ) / ((1 : Nat) : ℝ)) ≤ (B_HI : ℝ) + 1 := by norm_num
          have hsc1_ok' : (evalSinCosNat T_GRID B_HI t0Num).ok = true := by rwa [hsc1_eq]
          have hsc1 := evalSinCosNat_sound (tGrid := T_GRID) (by unfold T_GRID; omega)
            (r := 1) (by norm_num) (by norm_num) ht0_bound hsc1_ok'
          try dsimp only at hsc1
          rw [one_mul, hsc1_eq] at hsc1
          have hc1_err :
              |(sMulNat (sSigned (!sc1.cosNeg) sc1.cosMag) LO_TO_EVAL).toReal -
                (B_EVAL : ℝ) * Real.cos t0| ≤ 2560 := by
            dsimp only [t0]
            rw [sMulNat_toReal]
            have hBE_eq : (B_EVAL : ℝ) = (B_LO : ℝ) * (LO_TO_EVAL : ℝ) := by
              unfold B_EVAL B_LO LO_TO_EVAL; norm_num
            have hLO_eq : (LO_TO_EVAL : ℝ) = 512 := by unfold LO_TO_EVAL; norm_num
            rw [hBE_eq, hLO_eq]
            have hrew : (sSigned (!sc1.cosNeg) sc1.cosMag).toReal * 512 -
                (B_LO : ℝ) * 512 * Real.cos ((t0Num : ℝ) / (T_GRID : ℝ)) =
                512 * ((sSigned (!sc1.cosNeg) sc1.cosMag).toReal -
                  (B_LO : ℝ) * Real.cos ((t0Num : ℝ) / (T_GRID : ℝ))) := by ring
            rw [hrew, abs_mul, show |(512 : ℝ)| = 512 by norm_num]
            linarith [hsc1.2.2.2]
          rcases evalOmPair25D_sound (by simp) (by omega) hr1_lo hr1_hi ht0_bound he35
            with ⟨ho3, ho5⟩
          rcases evalOmPair25D_sound (by simp) (by omega) hr1_lo hr1_hi ht0_bound he79
            with ⟨ho7, ho9⟩
          rcases evalOmPair25D_sound (by simp) (by omega) hr1_lo hr1_hi ht0_bound he1113
            with ⟨ho11, ho13⟩
          rcases evalOmPair25D_sound (by simp) (by omega) hr1_lo hr1_hi ht0_bound he1517
            with ⟨ho15, ho17⟩
          rcases evalOmPair25D_sound (by simp) (by omega) hr1_lo hr1_hi ht0_bound he1921
            with ⟨ho19, ho21⟩
          rcases evalOmPair25D_sound (by simp) (by omega) hr1_lo hr1_hi ht0_bound he2325
            with ⟨ho23, _⟩
          have h11_one : ((1 : Nat) : ℝ) / ((1 : Nat) : ℝ) * ((t0Num : ℝ) / (T_GRID : ℝ)) = t0 := by
            dsimp [t0]; norm_num
          rw [h11_one] at ho3 ho5 ho7 ho9 ho11 ho13 ho15 ho17 ho19 ho21 ho23
          norm_num [ulpErrOf] at ho3 ho5 ho7 ho9 ho11 ho13 ho15 ho17 ho19 ho21 ho23
          rcases accumRadiiMidpoint25D_sound ht0_bound cert.rads gInit lInit gApp lApp hall hacc
            with ⟨hrG, hrL⟩
          change |gApp.toReal - (gInit.toReal + (B_EVAL : ℝ) * realRadiiSum cert.rads t0)| ≤
            3 * (sumAlphaMag cert.rads : ℝ) at hrG
          change |lApp.toReal - (lInit.toReal + (B_EVAL : ℝ) * (t0 * realRadiiDeriv1 cert.rads t0))| ≤
            115 * (sumAlphaMag cert.rads : ℝ) at hrL
          have hgApp_eq : gApp.toReal = (gApp.mag : ℝ) := by
            unfold SInt.toReal; simp [hgneg]
          have hg_err := midpoint_g_err_le cert t0
            om3Val om5Val om7Val om9Val om11Val om13Val om15Val om17Val om19Val om21Val om23Val
            gInit gApp herrG hgInit_eq.symm ho3 ho5 ho7 ho9 ho11 ho13 ho15 ho17 ho19 ho21 ho23 hrG
          have hl_err := midpoint_l_err_le cert t0
            (sMulNat (sSigned (!sc1.cosNeg) sc1.cosMag) LO_TO_EVAL)
            om3Val om5Val om7Val om9Val om11Val om13Val om15Val om17Val om19Val om21Val om23Val
            lInit lApp herrL hlInit_eq.symm hc1_err ho3 ho5 ho7 ho9 ho11 ho13 ho15 ho17 ho19 ho21 ho23 hrL
          generalize hm2_eq :
            mSecondDerivUb25D cert
              (sMulNat cert.c3 2).mag (sMulNat cert.c5 2).mag (sMulNat cert.c7 2).mag
              (sMulNat cert.c9 2).mag (sMulNat cert.c11 2).mag (sMulNat cert.c13 2).mag
              (sMulNat cert.c15 2).mag (sMulNat cert.c17 2).mag (sMulNat cert.c19 2).mag
              (sMulNat cert.c21 2).mag (sMulNat cert.c23 2).mag (t0Num - hNum) = m2Ub at hmid
          have hm2_bound : ∀ u ∈ Set.Icc (t0 - h) (t0 + h), |realGDeriv2 cert u| ≤ (m2Ub : ℝ) := by
            intro u hu
            rw [← hm2_eq]
            exact mSecondDerivUb25D_sound hg_save (by
              have : (t0 - h) = ((t0Num - hNum : Nat) : ℝ) / (T_GRID : ℝ) := by
                dsimp [t0, h]; rw [Nat.cast_sub hle_t0]; ring
              linarith [hu.1])
          have htay := quadratic_taylor_abs_le (hasDerivAt_realG cert) (hasDerivAt_realGDeriv1 cert)
            hh_nn hm2_bound ht_mem
          have hdt_le : |t - t0| ≤ h := by
            rw [abs_le]; constructor <;> linarith [ht_mem.1, ht_mem.2]
          have hdt2_le : (t - t0) ^ 2 ≤ h ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hdt_le 2
          have hl_abs : |(B_EVAL : ℝ) * (t0 * realGDeriv1 cert t0)| ≤
              (lApp.mag : ℝ) + (cert.errL : ℝ) := by
            have h1 := abs_sub_abs_le_abs_sub ((B_EVAL : ℝ) * (t0 * realGDeriv1 cert t0)) lApp.toReal
            rw [abs_sub_comm, abs_sInt_toReal] at h1
            linarith [h1, hl_err]
          have hlin_term :
              (B_EVAL : ℝ) * (t0Num : ℝ) * |realGDeriv1 cert t0 * (t - t0)| ≤
                (hNum : ℝ) * ((lApp.mag : ℝ) + (cert.errL : ℝ)) := by
            have ht0_pos' : 0 < t0 := div_pos ht0_pos hTG_pos
            have hrew : (B_EVAL : ℝ) * (t0Num : ℝ) * |realGDeriv1 cert t0 * (t - t0)| =
                |(B_EVAL : ℝ) * (t0 * realGDeriv1 cert t0)| * ((T_GRID : ℝ) * |t - t0|) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos hBE_pos, abs_of_pos ht0_pos']
              dsimp [t0]
              field_simp [hTG_pos.ne']
            rw [hrew]
            have htg_dt : (T_GRID : ℝ) * |t - t0| ≤ (hNum : ℝ) := by
              have hm := mul_le_mul_of_nonneg_left hdt_le hTG_pos.le
              dsimp [h] at hm
              rwa [mul_div_cancel₀ _ hTG_pos.ne'] at hm
            calc |(B_EVAL : ℝ) * (t0 * realGDeriv1 cert t0)| * ((T_GRID : ℝ) * |t - t0|)
              _ ≤ ((lApp.mag : ℝ) + (cert.errL : ℝ)) * (hNum : ℝ) :=
                  mul_le_mul hl_abs htg_dt (by positivity) (by positivity)
              _ = (hNum : ℝ) * ((lApp.mag : ℝ) + (cert.errL : ℝ)) := mul_comm _ _
          have hquad_term :
              (B_EVAL : ℝ) * (t0Num : ℝ) * (((m2Ub : ℝ) / 2) * (t - t0) ^ 2) ≤
                (cdivNat (B_EVAL * t0Num * m2Ub * hNum * hNum) (2 * (T_GRID * T_GRID)) : ℝ) := by
            have hden1 : 1 ≤ 2 * (T_GRID * T_GRID) := by unfold T_GRID; omega
            calc (B_EVAL : ℝ) * (t0Num : ℝ) * (((m2Ub : ℝ) / 2) * (t - t0) ^ 2)
              _ ≤ (B_EVAL : ℝ) * (t0Num : ℝ) * (((m2Ub : ℝ) / 2) * h ^ 2) := by gcongr
              _ = ((B_EVAL * t0Num * m2Ub * hNum * hNum : Nat) : ℝ) /
                    ((2 * (T_GRID * T_GRID) : Nat) : ℝ) := by
                  dsimp [h]; push_cast; field_simp [hTG_pos.ne']
              _ ≤ _ := div_le_cdivNat _ _ hden1
          have hg0_lo :
              (t0Num : ℝ) * (gApp.mag : ℝ) - (t0Num : ℝ) * (cert.errG : ℝ) ≤
                (B_EVAL : ℝ) * (t0Num : ℝ) * realG cert t0 := by
            have hlo := (abs_le.mp hg_err).2
            rw [hgApp_eq] at hlo
            have h1 : (gApp.mag : ℝ) - (cert.errG : ℝ) ≤ (B_EVAL : ℝ) * realG cert t0 := by
              linarith only [hlo]
            calc (t0Num : ℝ) * (gApp.mag : ℝ) - (t0Num : ℝ) * (cert.errG : ℝ)
              _ = (t0Num : ℝ) * ((gApp.mag : ℝ) - (cert.errG : ℝ)) := by ring
              _ ≤ (t0Num : ℝ) * ((B_EVAL : ℝ) * realG cert t0) :=
                  mul_le_mul_of_nonneg_left h1 ht0_pos.le
              _ = (B_EVAL : ℝ) * (t0Num : ℝ) * realG cert t0 := by ring
          have htay_lo :
              (B_EVAL : ℝ) * (t0Num : ℝ) * realG cert t0 -
                (B_EVAL : ℝ) * (t0Num : ℝ) * |realGDeriv1 cert t0 * (t - t0)| -
                (B_EVAL : ℝ) * (t0Num : ℝ) * (((m2Ub : ℝ) / 2) * (t - t0) ^ 2) ≤
              (B_EVAL : ℝ) * (t0Num : ℝ) * realG cert t := by
            have hht := (abs_le.mp htay).1
            have hab1 := le_abs_self (realGDeriv1 cert t0 * (t - t0))
            have hab2 := neg_le_abs (realGDeriv1 cert t0 * (t - t0))
            have h1 : realG cert t0 - |realGDeriv1 cert t0 * (t - t0)| -
                ((m2Ub : ℝ) / 2) * (t - t0) ^ 2 ≤ realG cert t := by
              linarith only [hht, hab1, hab2]
            calc (B_EVAL : ℝ) * (t0Num : ℝ) * realG cert t0 -
                  (B_EVAL : ℝ) * (t0Num : ℝ) * |realGDeriv1 cert t0 * (t - t0)| -
                  (B_EVAL : ℝ) * (t0Num : ℝ) * (((m2Ub : ℝ) / 2) * (t - t0) ^ 2)
              _ = ((B_EVAL : ℝ) * (t0Num : ℝ)) * (realG cert t0 - |realGDeriv1 cert t0 * (t - t0)| -
                    ((m2Ub : ℝ) / 2) * (t - t0) ^ 2) := by ring
              _ ≤ ((B_EVAL : ℝ) * (t0Num : ℝ)) * realG cert t :=
                  mul_le_mul_of_nonneg_left h1 (mul_pos hBE_pos ht0_pos).le
          have hmid_r :
              (t0Num : ℝ) * (cert.errG : ℝ) +
                ((hNum : ℝ) * ((lApp.mag : ℝ) + (cert.errL : ℝ)) +
                  (cdivNat (B_EVAL * t0Num * m2Ub * hNum * hNum) (2 * (T_GRID * T_GRID)) : ℝ)) ≤
              (t0Num : ℝ) * (gApp.mag : ℝ) := by exact_mod_cast hmid
          have hprod_nn : 0 ≤ (B_EVAL : ℝ) * (t0Num : ℝ) * realG cert t := by
            linarith only [hg0_lo, htay_lo, hlin_term, hquad_term, hmid_r]
          exact nonneg_of_mul_nonneg_right hprod_nn (mul_pos hBE_pos ht0_pos)
        · rw [hgneg] at hmid; simp at hmid

theorem checkBandChain25D_sound {cert : GlobalCert25D}
    (hg : checkGlobalCert25D cert = true) :
    ∀ (cur targetEnd : Nat) (hs : List Nat),
      checkBandChain25D cert cur targetEnd hs = true →
      ∀ {t : ℝ}, (cur : ℝ) / (T_GRID : ℝ) ≤ t → t < (targetEnd : ℝ) / (T_GRID : ℝ) →
        0 ≤ realG cert t
  | cur, targetEnd, [], hchain => by
    unfold checkBandChain25D at hchain
    rw [Nat.beq_eq] at hchain
    subst hchain
    intro h1 h2; linarith
  | cur, targetEnd, h :: hs, hchain => by
    unfold checkBandChain25D at hchain
    simp only [Bool.and_eq_true, Nat.ble_eq] at hchain
    rcases hchain with ⟨⟨_, hmid⟩, hrest⟩
    refine glue_band_nonneg (T_GRID : ℝ) (b := Nat.add cur (Nat.mul 2 h))
      (fun {t} hlo hhi => ?_)
      (checkBandChain25D_sound hg _ targetEnd hs hrest)
    have hsub : Nat.add cur h - h = cur := by change cur + h - h = cur; omega
    have hadd : Nat.add cur h + h = Nat.add cur (Nat.mul 2 h) := by
      change cur + h + h = cur + 2 * h; omega
    refine checkMidpointAt25D_sound hg hmid ?_ ?_
    · rwa [hsub]
    · rw [hadd]; exact hhi.le

theorem realDual25D_nonneg_of_covered {cert : GlobalCert25D}
    (hg : checkGlobalCert25D cert = true)
    (hcover : ∀ {t : ℝ}, (T_HALF : ℝ) / (T_GRID : ℝ) ≤ t →
      t < ((cert.tTail * T_GRID : Nat) : ℝ) / (T_GRID : ℝ) → 0 ≤ realG cert t)
    {t : ℝ} (ht : 0 < t) :
    0 ≤ realDual25D cert t := by
  have hw2 : (0 : ℝ) < (W2_DEN : ℝ) := by unfold W2_DEN; positivity
  suffices hG : 0 ≤ realG cert t by
    rw [realG_eq_w2_mul_realDual25D hg t] at hG
    exact nonneg_of_mul_nonneg_right hG hw2
  rcases le_or_gt t (1 / 2) with ht_half | ht_half
  · exact realG_nonneg_near_origin hg ht ht_half
  · rcases lt_or_ge t (cert.tTail : ℝ) with htt | htt
    · have hTG_ne : (T_GRID : ℝ) ≠ 0 := by unfold T_GRID; norm_num
      have h1 : (T_HALF : ℝ) / (T_GRID : ℝ) ≤ t := by
        have hth : (T_HALF : ℝ) / (T_GRID : ℝ) = 1 / 2 := by unfold T_HALF T_GRID; norm_num
        rw [hth]; exact ht_half.le
      have h2 : t < ((cert.tTail * T_GRID : Nat) : ℝ) / (T_GRID : ℝ) := by
        push_cast; rw [mul_div_cancel_right₀ _ hTG_ne]; exact htt
      exact hcover h1 h2
    · exact realG_nonneg_tail hg htt

theorem compact_volume_le_of_covered25D {cert : GlobalCert25D}
    (hg : checkGlobalCert25D cert = true)
    (hcover : ∀ {t : ℝ}, (T_HALF : ℝ) / (T_GRID : ℝ) ≤ t →
      t < ((cert.tTail * T_GRID : Nat) : ℝ) / (T_GRID : ℝ) → 0 ≤ realG cert t)
    {L : ℝ} (hL : 0 < L) {K : Set Space25}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L)
    (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ ((cert.bBoundNum : ℝ) / (W_DEN : ℝ)) * (L + 2) ^ 25 :=
  compact_volume_le_of_dualProfile25D (by unfold W_DEN; positivity)
    (cert.c25.toReal / (W_DEN : ℝ)) (cert.c23.toReal / (W_DEN : ℝ))
    (cert.c21.toReal / (W_DEN : ℝ)) (cert.c19.toReal / (W_DEN : ℝ))
    (cert.c17.toReal / (W_DEN : ℝ)) (cert.c15.toReal / (W_DEN : ℝ))
    (cert.c13.toReal / (W_DEN : ℝ)) (cert.c11.toReal / (W_DEN : ℝ))
    (cert.c9.toReal / (W_DEN : ℝ)) (cert.c7.toReal / (W_DEN : ℝ))
    (cert.c5.toReal / (W_DEN : ℝ)) (cert.c3.toReal / (W_DEN : ℝ))
    (realCuts cert.cuts)
    (realDual25D_zero_ge_one hg)
    (fun _ ht => realDual25D_nonneg_of_covered hg hcover ht)
    hL hK_comp hK_cube hK_avoid

theorem upperCubeDensity_le_of_covered25D {cert : GlobalCert25D}
    (hg : checkGlobalCert25D cert = true)
    (hcover : ∀ {t : ℝ}, (T_HALF : ℝ) / (T_GRID : ℝ) ≤ t →
      t < ((cert.tTail * T_GRID : Nat) : ℝ) / (T_GRID : ℝ) → 0 ≤ realG cert t)
    {A : Set Space25} (hA_meas : NullMeasurableSet A volume)
    (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ (cert.bBoundNum : ℝ) / (W_DEN : ℝ) :=
  upperCubeDensity_le_of_dualProfile25D (by unfold W_DEN; positivity)
    (cert.c25.toReal / (W_DEN : ℝ)) (cert.c23.toReal / (W_DEN : ℝ))
    (cert.c21.toReal / (W_DEN : ℝ)) (cert.c19.toReal / (W_DEN : ℝ))
    (cert.c17.toReal / (W_DEN : ℝ)) (cert.c15.toReal / (W_DEN : ℝ))
    (cert.c13.toReal / (W_DEN : ℝ)) (cert.c11.toReal / (W_DEN : ℝ))
    (cert.c9.toReal / (W_DEN : ℝ)) (cert.c7.toReal / (W_DEN : ℝ))
    (cert.c5.toReal / (W_DEN : ℝ)) (cert.c3.toReal / (W_DEN : ℝ))
    (realCuts cert.cuts)
    (realDual25D_zero_ge_one hg)
    (fun _ ht => realDual25D_nonneg_of_covered hg hcover ht)
    hA_meas hA_avoid

theorem unitDistanceSupremeDensity_le_of_covered25D {cert : GlobalCert25D}
    (hg : checkGlobalCert25D cert = true)
    (hcover : ∀ {t : ℝ}, (T_HALF : ℝ) / (T_GRID : ℝ) ≤ t →
      t < ((cert.tTail * T_GRID : Nat) : ℝ) / (T_GRID : ℝ) → 0 ≤ realG cert t) :
    unitDistanceSupremeDensity ≤ (cert.bBoundNum : ℝ) / (W_DEN : ℝ) :=
  unitDistanceSupremeDensity_le_of_dualProfile25D (by unfold W_DEN; positivity)
    (cert.c25.toReal / (W_DEN : ℝ)) (cert.c23.toReal / (W_DEN : ℝ))
    (cert.c21.toReal / (W_DEN : ℝ)) (cert.c19.toReal / (W_DEN : ℝ))
    (cert.c17.toReal / (W_DEN : ℝ)) (cert.c15.toReal / (W_DEN : ℝ))
    (cert.c13.toReal / (W_DEN : ℝ)) (cert.c11.toReal / (W_DEN : ℝ))
    (cert.c9.toReal / (W_DEN : ℝ)) (cert.c7.toReal / (W_DEN : ℝ))
    (cert.c5.toReal / (W_DEN : ℝ)) (cert.c3.toReal / (W_DEN : ℝ))
    (realCuts cert.cuts)
    (realDual25D_zero_ge_one hg)
    (fun _ ht => realDual25D_nonneg_of_covered hg hcover ht)

end

end TruthMines.UnitDistanceDensity25D
