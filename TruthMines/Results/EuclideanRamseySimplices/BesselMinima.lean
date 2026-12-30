module

public import TruthMines.Core.Geometry.SphericalRotationalAverage

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.Results.EuclideanRamseySimplices.BesselHornerBridge
import TruthMines.Results.EuclideanRamseySimplices.BesselMinimaChecker
import TruthMines.Results.EuclideanRamseySimplices.BesselMinimaCertLowDim
import TruthMines.Results.EuclideanRamseySimplices.BesselMinimaCert24DBand1
import TruthMines.Results.EuclideanRamseySimplices.BesselMinimaCert24DBand2
import TruthMines.Results.EuclideanRamseySimplices.BesselMinimaCert24DBand3
import TruthMines.Results.EuclideanRamseySimplices.BesselMinimaCert24DBand4
import TruthMines.Results.EuclideanRamseySimplices.BesselMinimaTails

/-!
# Soundness and Assembly of Global Lower Bounds on `sphericalOmega d` (`d ∈ {8, 24}`)

Pure `module`-system assembly connecting the zero-Mathlib modular pure-kernel certificates
(`BesselMinimaCertLowDim` and `BesselMinimaCert24DBand1`–`BesselMinimaCert24DBand4`) with
`BesselHornerBridge` and `BesselMinimaTails` to establish:

* `sphericalOmega_eight_ge : ∀ t : ℝ, -29485 / 1000000 ≤ sphericalOmega 8 t`
* `sphericalOmega_twentyFour_ge : ∀ t : ℝ, -4755 / 10000000 ≤ sphericalOmega 24 t`
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.EuclideanRamseySimplices

noncomputable section

open TruthMines.Core.Verification.KernelFixedPoint
open TruthMines.Core.Verification.SphericalBesselChecker
open TruthMines.Core.Geometry.SphericalRotationalAverage

/-! ## Section 1: Dimension-Generic Second-Order Taylor Subinterval Bound -/

theorem sphericalOmega_taylor2_lower {d : Nat} (hd : 2 ≤ d) (x₀ x : ℝ) :
    sphericalOmega d x₀ + (x - x₀) * sphericalOmegaDeriv d x₀ -
      (1 / (2 * (d : ℝ))) * (x - x₀) ^ 2 ≤ sphericalOmega d x := by
  let g1 : ℝ → ℝ := fun t =>
    sphericalOmegaDeriv d (x₀ + t) - sphericalOmegaDeriv d x₀ + (1 / (d : ℝ)) * t
  have hd_g1 : ∀ t : ℝ,
      HasDerivAt g1 (sphericalOmegaDeriv2 d (x₀ + t) + 1 / (d : ℝ)) t := by
    intro t
    have hsh : HasDerivAt (fun u : ℝ => x₀ + u) 1 t := by
      simpa using (hasDerivAt_id' t).const_add x₀
    have h1 := ((hasDerivAt_sphericalOmegaDeriv d (x₀ + t)).comp t hsh).sub_const
      (sphericalOmegaDeriv d x₀)
    have h2 : HasDerivAt (fun u : ℝ => (1 / (d : ℝ)) * u) (1 / (d : ℝ)) t := by
      simpa using (hasDerivAt_id' t).const_mul (1 / (d : ℝ))
    refine (h1.add h2).congr_deriv (by ring)
  have hg1_mono : Monotone g1 := by
    refine monotone_of_deriv_nonneg (fun t => (hd_g1 t).differentiableAt) fun t => ?_
    rw [(hd_g1 t).deriv]
    have hb := abs_le.mp (abs_sphericalOmegaDeriv2_le hd (x₀ + t))
    linarith [hb.1]
  have hg1_0 : g1 0 = 0 := by simp [g1]
  let g0 : ℝ → ℝ := fun t =>
    sphericalOmega d (x₀ + t) - sphericalOmega d x₀ - t * sphericalOmegaDeriv d x₀ +
      (1 / (2 * (d : ℝ))) * t ^ 2
  have hd_g0 : ∀ t : ℝ, HasDerivAt g0 (g1 t) t := by
    intro t
    have hsh : HasDerivAt (fun u : ℝ => x₀ + u) 1 t := by
      simpa using (hasDerivAt_id' t).const_add x₀
    have h1 := ((hasDerivAt_sphericalOmega d (x₀ + t)).comp t hsh).sub_const
      (sphericalOmega d x₀)
    have h2 : HasDerivAt (fun u : ℝ => u * sphericalOmegaDeriv d x₀)
        (sphericalOmegaDeriv d x₀) t := by
      simpa using (hasDerivAt_id' t).mul_const (sphericalOmegaDeriv d x₀)
    have h3 : HasDerivAt (fun u : ℝ => (1 / (2 * (d : ℝ))) * u ^ 2) ((1 / (d : ℝ)) * t) t := by
      have hp := ((hasDerivAt_pow 2 t).const_mul (1 / (2 * (d : ℝ))))
      refine hp.congr_deriv ?_
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      field_simp [hd_ne]
      ring
    refine ((h1.sub h2).add h3).congr_deriv ?_
    dsimp only [g1]; ring
  have hg0_0 : g0 0 = 0 := by simp [g0]
  have hv_nonneg : ∀ v : ℝ, 0 ≤ g0 v := by
    intro v
    by_cases hv : 0 ≤ v
    · have hm : MonotoneOn g0 (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hd_g0 t).continuousAt.continuousWithinAt)
          (fun t _ => (hd_g0 t).differentiableAt.differentiableWithinAt) fun t ht => ?_
        rw [(hd_g0 t).deriv, ← hg1_0]
        exact hg1_mono (interior_subset ht)
      have hle := hm (Set.mem_Ici.mpr le_rfl) hv hv
      rwa [hg0_0] at hle
    · have _hv_lt : v < 0 := lt_of_not_ge hv
      let h0 : ℝ → ℝ := fun u => g0 (-u)
      have hd_h0 : ∀ u : ℝ, HasDerivAt h0 (-g1 (-u)) u := by
        intro u
        have hn : HasDerivAt (fun w : ℝ => -w) (-1) u := (hasDerivAt_id' u).neg
        refine ((hd_g0 (-u)).comp u hn).congr_deriv (by ring)
      have hm : MonotoneOn h0 (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u _ => (hd_h0 u).continuousAt.continuousWithinAt)
          (fun u _ => (hd_h0 u).differentiableAt.differentiableWithinAt) fun u hu => ?_
        rw [(hd_h0 u).deriv]
        have hu0 : 0 ≤ u := interior_subset hu
        have hle0 : g1 (-u) ≤ g1 0 := hg1_mono (by linarith)
        rw [hg1_0] at hle0; linarith
      have hnv : -v ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
      have hle := hm (Set.mem_Ici.mpr le_rfl) hnv (by linarith)
      have hh0 : h0 0 = 0 := by simp [h0, hg0_0]
      have hhv : h0 (-v) = g0 v := by simp [h0]
      rw [hh0, hhv] at hle; exact hle
  have hmain := hv_nonneg (x - x₀)
  dsimp only [g0] at hmain
  rw [show x₀ + (x - x₀) = x by ring] at hmain
  linarith

theorem sphericalOmega_midpoint_lower {d : Nat} (hd : 2 ≤ d)
    {x₀ h x : ℝ} (hx₀ : 0 ≤ x₀) (_hh : 0 ≤ h) (hx : |x - x₀| ≤ h) :
    sphericalOmega d x₀ - (x₀ * h / (d : ℝ)) * |sphericalOmega (d + 2) x₀| -
      h ^ 2 / (2 * (d : ℝ)) ≤ sphericalOmega d x := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hshift := mul_sphericalOmega_add_two hd x₀
  have hderiv_eq : sphericalOmegaDeriv d x₀ = -(x₀ / (d : ℝ)) * sphericalOmega (d + 2) x₀ := by
    field_simp [hd_pos.ne']; linarith
  have hlin_abs :
      |(x - x₀) * sphericalOmegaDeriv d x₀| ≤
        (x₀ * h / (d : ℝ)) * |sphericalOmega (d + 2) x₀| := by
    rw [hderiv_eq, abs_mul, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hx₀ hd_pos.le)]
    calc |x - x₀| * ((x₀ / (d : ℝ)) * |sphericalOmega (d + 2) x₀|)
      _ ≤ h * ((x₀ / (d : ℝ)) * |sphericalOmega (d + 2) x₀|) :=
          mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (x₀ * h / (d : ℝ)) * |sphericalOmega (d + 2) x₀| := by ring
  have hlin_lb :
      -((x₀ * h / (d : ℝ)) * |sphericalOmega (d + 2) x₀|) ≤
        (x - x₀) * sphericalOmegaDeriv d x₀ := (abs_le.mp hlin_abs).1
  have hsq_le : (x - x₀) ^ 2 ≤ h ^ 2 := by
    rw [← sq_abs (x - x₀)]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hsq_div : (1 / (2 * (d : ℝ))) * (x - x₀) ^ 2 ≤ h ^ 2 / (2 * (d : ℝ)) := by
    calc (1 / (2 * (d : ℝ))) * (x - x₀) ^ 2
      _ ≤ (1 / (2 * (d : ℝ))) * h ^ 2 := mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = h ^ 2 / (2 * (d : ℝ)) := by ring
  have htay := sphericalOmega_taylor2_lower hd x₀ x
  linarith

/-! ## Section 2: Soundness of `checkSeriesEnvWith` and `checkOmegaStepsBand` -/

private theorem factNat_eq : ∀ k : Nat, factNat k = k.factorial
  | 0 => rfl
  | k + 1 => by simp [factNat, factNat_eq k, Nat.factorial_succ]

private theorem powNat_eq (base : Nat) : ∀ k : Nat, powNat base k = base ^ k
  | 0 => rfl
  | k + 1 => by simp [powNat, powNat_eq base k, Nat.pow_succ, Nat.mul_comm]

private theorem allGeOne_sound : ∀ {ds : List Nat}, allGeOne ds = true → ∀ x ∈ ds, 1 ≤ x
  | [], _, _, hx => nomatch hx
  | d :: ds, h, x, hx => by
    simp only [allGeOne, Bool.and_eq_true, Nat.ble_eq] at h
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact allGeOne_sound h.2 x hmem

private theorem checkSeriesEnvWith_sound {dEval T N : Nat} {ev od : List Nat}
    (hev_eq : ev = omEvenDensFrom dEval 0 N) (hod_eq : od = omOddDensFrom dEval 0 N)
    (henv : checkSeriesEnvWith dEval T N ev od = true) {mid : Nat}
    (hmid : mid ≤ T * DYADIC_DEN) :
    let mid2 := Nat.mul mid mid
    let u := Nat.mul U_SCALE_DYADIC mid2
    let w := Nat.mul W_SCALE_DYADIC (Nat.mul mid2 mid2)
    |(evalSeriesUW dEval ev od u w).toReal -
      (B_EVAL : ℝ) * sphericalOmega dEval ((mid : ℝ) / (DYADIC_DEN : ℝ))| ≤ 3 := by
  unfold checkSeriesEnvWith at henv
  dsimp only at henv ⊢
  simp only [Bool.and_eq_true, Nat.ble_eq] at henv
  rcases henv with ⟨⟨⟨⟨hd2, hev1⟩, hod1⟩, hhorner⟩, htail⟩
  set zMax : Nat := cdivNat (T * T) 2
  set zetaMax : Nat := zMax * zMax
  set x₀ : ℝ := (mid : ℝ) / (DYADIC_DEN : ℝ)
  set z : ℝ := x₀ ^ 2 / 2
  have hD_pos : (0 : ℝ) < (DYADIC_DEN : ℝ) := by unfold DYADIC_DEN; positivity
  have hx₀_nn : 0 ≤ x₀ := by dsimp only [x₀]; positivity
  have hx₀_le : x₀ ≤ (T : ℝ) := by
    dsimp only [x₀]; rw [div_le_iff₀ hD_pos]; exact_mod_cast hmid
  have hz_nn : 0 ≤ z := by dsimp only [z]; positivity
  have hz_le : z ≤ (zMax : ℝ) := by
    have h1 : x₀ ^ 2 ≤ ((T * T : Nat) : ℝ) := by
      calc x₀ ^ 2 ≤ (T : ℝ) ^ 2 := pow_le_pow_left₀ hx₀_nn hx₀_le 2
        _ = ((T * T : Nat) : ℝ) := by push_cast; ring
    calc z = x₀ ^ 2 / 2 := rfl
      _ ≤ ((T * T : Nat) : ℝ) / ((2 : Nat) : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
      _ ≤ (zMax : ℝ) := div_le_cdivNat (T * T) 2 (by omega)
  have hz2_le : z ^ 2 ≤ (zetaMax : ℝ) := by
    calc z ^ 2 ≤ (zMax : ℝ) ^ 2 := pow_le_pow_left₀ hz_nn hz_le 2
      _ = (zetaMax : ℝ) := by dsimp only [zetaMax]; push_cast; ring
  set u : Nat := Nat.mul U_SCALE_DYADIC (Nat.mul mid mid)
  set w : Nat := Nat.mul W_SCALE_DYADIC (Nat.mul (Nat.mul mid mid) (Nat.mul mid mid))
  have hD_ne : (DYADIC_DEN : ℝ) ≠ 0 := hD_pos.ne'
  have hu_eq : (u : ℝ) = (B_SER : ℝ) * z := by
    have hU : (U_SCALE_DYADIC : ℝ) * (2 * (DYADIC_DEN : ℝ) ^ 2) = (B_SER : ℝ) := by
      unfold U_SCALE_DYADIC B_SER DYADIC_DEN; norm_num
    dsimp only [u, z, x₀]; simp only [nat_mul_def, Nat.cast_mul]
    rw [← hU]; field_simp [hD_ne]
  have hw_eq : (w : ℝ) = (B_SER : ℝ) * z ^ 2 := by
    have hW : (W_SCALE_DYADIC : ℝ) * (4 * (DYADIC_DEN : ℝ) ^ 4) = (B_SER : ℝ) := by
      unfold W_SCALE_DYADIC B_SER DYADIC_DEN; norm_num
    dsimp only [w, z, x₀]; simp only [nat_mul_def, Nat.cast_mul]
    rw [← hW]; field_simp [hD_ne]; ring
  have hhd1 : 1 ≤ dEval := by omega
  have hev_ge : ∀ x ∈ ev, 1 ≤ x := allGeOne_sound hev1
  have hod_ge : ∀ x ∈ od, 1 ≤ x := allGeOne_sound hod1
  have huw := evalSeriesUW_exact_sound hhd1 hz_nn hz_le hz2_le hu_eq hw_eq ev od hev_ge hod_ge
  have hser_id :
      posHornerReal (z ^ 2) ev - (z / (dEval : ℝ)) * posHornerReal (z ^ 2) od =
        sphericalOmegaSeries dEval (2 * N + 2) x₀ := by
    rw [hev_eq, hod_eq]
    exact posHorner_eq_sphericalOmegaSeries dEval N hhd1 x₀
  rw [hser_id] at huw
  have hhorner_le2 :
      1 + ((errUbNat zetaMax 0 ev : ℝ) + 1 +
            ((rphUbNat zetaMax od : ℝ) + (zMax : ℝ) * (errUbNat zetaMax 0 od : ℝ)) /
              (dEval : ℝ)) /
          (SER_TO_EVAL : ℝ) ≤ 2 := by
    have hq :
        ((rphUbNat zetaMax od : ℝ) + (zMax : ℝ) * (errUbNat zetaMax 0 od : ℝ)) / (dEval : ℝ) ≤
        (cdivNat (rphUbNat zetaMax od + zMax * errUbNat zetaMax 0 od) dEval : ℝ) := by
      have hcast :
          (rphUbNat zetaMax od : ℝ) + (zMax : ℝ) * (errUbNat zetaMax 0 od : ℝ) =
          ((rphUbNat zetaMax od + zMax * errUbNat zetaMax 0 od : Nat) : ℝ) := by push_cast; ring
      rw [hcast]
      exact div_le_cdivNat _ dEval hhd1
    have hSTL_pos : (0 : ℝ) < (SER_TO_EVAL : ℝ) := by unfold SER_TO_EVAL; positivity
    have hhorner_r :
        ((Nat.add (errUbNat zetaMax 0 ev)
          (Nat.add 1
            (cdivNat (Nat.add (rphUbNat zetaMax od)
              (Nat.mul zMax (errUbNat zetaMax 0 od))) dEval)) : Nat) : ℝ) ≤
        (SER_TO_EVAL : ℝ) := by exact_mod_cast hhorner
    simp only [nat_add_def, nat_mul_def, Nat.cast_add, Nat.cast_one] at hhorner_r
    have hdiv1 :
        ((errUbNat zetaMax 0 ev : ℝ) + 1 +
          ((rphUbNat zetaMax od : ℝ) + (zMax : ℝ) * (errUbNat zetaMax 0 od : ℝ)) /
            (dEval : ℝ)) /
        (SER_TO_EVAL : ℝ) ≤ 1 :=
      (div_le_iff₀ hSTL_pos).mpr (by linarith)
    linarith
  have huw2 :
      |(evalSeriesUW dEval ev od u w).toReal -
        (B_EVAL : ℝ) * sphericalOmegaSeries dEval (2 * N + 2) x₀| ≤ 2 :=
    huw.trans hhorner_le2
  have hrem_le1 :
      |(B_EVAL : ℝ) * sphericalOmegaSeries dEval (2 * N + 2) x₀ -
        (B_EVAL : ℝ) * sphericalOmega dEval x₀| ≤ 1 := by
    have hBE_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
    rw [show (B_EVAL : ℝ) * sphericalOmegaSeries dEval (2 * N + 2) x₀ -
          (B_EVAL : ℝ) * sphericalOmega dEval x₀ =
        -(B_EVAL : ℝ) * (sphericalOmega dEval x₀ - sphericalOmegaSeries dEval (2 * N + 2) x₀) by ring,
      abs_mul, abs_neg, abs_of_pos hBE_pos]
    have hser := abs_sphericalOmega_sub_series_le hd2 (2 * N + 2) x₀
    have hanti := sphericalOmegaCoeff_le_inv_fact hhd1 (2 * N + 2)
    have hdeg_eq : 2 * (2 * N + 2) = 4 * (N + 1) := by omega
    rw [hdeg_eq] at hser hanti
    set deg : Nat := 4 * (N + 1)
    have hpow_le : x₀ ^ deg ≤ (T : ℝ) ^ deg := pow_le_pow_left₀ hx₀_nn hx₀_le deg
    have hfac_pos : (0 : ℝ) < (deg.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos deg)
    rw [powNat_eq, factNat_eq] at htail
    have htail_r : (B_EVAL : ℝ) * (T : ℝ) ^ deg ≤ (deg.factorial : ℝ) := by
      simpa [nat_mul_def] using (show ((Nat.mul B_EVAL (T ^ deg) : Nat) : ℝ) ≤ (deg.factorial : ℝ)
        from by exact_mod_cast htail)
    calc (B_EVAL : ℝ) * |sphericalOmega dEval x₀ - sphericalOmegaSeries dEval (2 * N + 2) x₀|
      _ ≤ (B_EVAL : ℝ) * (sphericalOmegaCoeff dEval (2 * N + 2) * x₀ ^ deg) :=
          mul_le_mul_of_nonneg_left hser hBE_pos.le
      _ ≤ (B_EVAL : ℝ) * ((1 / (deg.factorial : ℝ)) * (T : ℝ) ^ deg) := by
          refine mul_le_mul_of_nonneg_left ?_ hBE_pos.le
          exact mul_le_mul hanti hpow_le (pow_nonneg hx₀_nn deg) (by positivity)
      _ = ((B_EVAL : ℝ) * (T : ℝ) ^ deg) / (deg.factorial : ℝ) := by ring
      _ ≤ 1 := (div_le_iff₀ hfac_pos).mpr (by linarith)
  exact (abs_sub_le _ _ _).trans (by linarith)

private theorem checkSingleOmegaStep_sound {d T N mMinNum mMinDen cur hk : Nat}
    {evD odD evD2 odD2 : List Nat}
    (hd : 2 ≤ d) (hDen : 1 ≤ mMinDen)
    (hevD : evD = omEvenDensFrom d 0 N) (hodD : odD = omOddDensFrom d 0 N)
    (hevD2 : evD2 = omEvenDensFrom (d + 2) 0 N) (hodD2 : odD2 = omOddDensFrom (d + 2) 0 N)
    (henv0 : checkSeriesEnvWith d T N evD odD = true)
    (henv2 : checkSeriesEnvWith (d + 2) T N evD2 odD2 = true)
    (hnext_max : cur + 2 * hk ≤ T * DYADIC_DEN)
    (hstep : checkSingleOmegaStep d evD odD evD2 odD2 mMinNum mMinDen cur hk = true)
    {x : ℝ} (hlo : (cur : ℝ) / (DYADIC_DEN : ℝ) ≤ x)
    (hhi : x ≤ ((cur + 2 * hk : Nat) : ℝ) / (DYADIC_DEN : ℝ)) :
    -(mMinNum : ℝ) / (mMinDen : ℝ) ≤ sphericalOmega d x := by
  have hmid_le : cur + hk ≤ T * DYADIC_DEN := by omega
  have hs0 := checkSeriesEnvWith_sound hevD hodD henv0 hmid_le
  have hs2 := checkSeriesEnvWith_sound hevD2 hodD2 henv2 hmid_le
  dsimp only at hs0 hs2
  unfold checkSingleOmegaStep at hstep
  dsimp only at hstep
  generalize hv0_eq :
    evalSeriesUW d evD odD
      (Nat.mul U_SCALE_DYADIC (Nat.mul (Nat.add cur hk) (Nat.add cur hk)))
      (Nat.mul W_SCALE_DYADIC
        (Nat.mul (Nat.mul (Nat.add cur hk) (Nat.add cur hk))
          (Nat.mul (Nat.add cur hk) (Nat.add cur hk)))) = v0 at hstep hs0
  generalize hv2_eq :
    evalSeriesUW (Nat.add d 2) evD2 odD2
      (Nat.mul U_SCALE_DYADIC (Nat.mul (Nat.add cur hk) (Nat.add cur hk)))
      (Nat.mul W_SCALE_DYADIC
        (Nat.mul (Nat.mul (Nat.add cur hk) (Nat.add cur hk))
          (Nat.mul (Nat.add cur hk) (Nat.add cur hk)))) = v2 at hstep hs2
  have hs2' :
      |v2.toReal - (B_EVAL : ℝ) * sphericalOmega (d + 2) (((cur + hk : Nat) : ℝ) / (DYADIC_DEN : ℝ))| ≤ 3 := by
    simpa [nat_add_def, hv2_eq] using hs2
  have hs0' :
      |v0.toReal - (B_EVAL : ℝ) * sphericalOmega d (((cur + hk : Nat) : ℝ) / (DYADIC_DEN : ℝ))| ≤ 3 := by
    simpa [nat_add_def] using hs0
  set mid : Nat := cur + hk
  have hv0_lb : v0.toReal - 3 ≤ (B_EVAL : ℝ) * sphericalOmega d ((mid : ℝ) / (DYADIC_DEN : ℝ)) := by
    linarith [(abs_le.mp hs0').2]
  have hv2_ub :
      (B_EVAL : ℝ) * |sphericalOmega (d + 2) ((mid : ℝ) / (DYADIC_DEN : ℝ))| ≤ (v2.mag : ℝ) + 3 := by
    have hBE_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
    have habs :
        |(B_EVAL : ℝ) * sphericalOmega (d + 2) ((mid : ℝ) / (DYADIC_DEN : ℝ))| ≤
          |v2.toReal| + 3 := by
      calc |(B_EVAL : ℝ) * sphericalOmega (d + 2) ((mid : ℝ) / (DYADIC_DEN : ℝ))|
        _ ≤ |v2.toReal| +
              |v2.toReal - (B_EVAL : ℝ) * sphericalOmega (d + 2) ((mid : ℝ) / (DYADIC_DEN : ℝ))| := by
            have := abs_add_le v2.toReal
              ((B_EVAL : ℝ) * sphericalOmega (d + 2) ((mid : ℝ) / (DYADIC_DEN : ℝ)) - v2.toReal)
            rw [add_sub_cancel, abs_sub_comm] at this
            exact this
        _ ≤ |v2.toReal| + 3 := by linarith [hs2']
    rw [abs_mul, abs_of_pos hBE_pos, abs_sInt_toReal] at habs
    exact habs
  set x₀ : ℝ := (mid : ℝ) / (DYADIC_DEN : ℝ)
  set h : ℝ := (hk : ℝ) / (DYADIC_DEN : ℝ)
  have hD_pos : (0 : ℝ) < (DYADIC_DEN : ℝ) := by unfold DYADIC_DEN; positivity
  have hx₀_nn : 0 ≤ x₀ := by dsimp only [x₀]; positivity
  have hh_nn : 0 ≤ h := by dsimp only [h]; positivity
  have hx_abs : |x - x₀| ≤ h := by
    rw [abs_le]
    have hcur_eq : (cur : ℝ) / (DYADIC_DEN : ℝ) = x₀ - h := by
      dsimp only [x₀, h, mid]; push_cast; ring
    have hnext_eq : ((cur + 2 * hk : Nat) : ℝ) / (DYADIC_DEN : ℝ) = x₀ + h := by
      dsimp only [x₀, h, mid]; push_cast; ring
    constructor <;> linarith
  have htay := sphericalOmega_midpoint_lower hd hx₀_nn hh_nn hx_abs
  have hsle_r := sLe_sound hstep
  simp only [sNegNat_toReal, sMulNat_toReal, sSub_toReal, sOfNat_toReal,
    nat_add_def, nat_mul_def, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hsle_r
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hBE_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  have hDen_pos : (0 : ℝ) < (mMinDen : ℝ) := by exact_mod_cast hDen
  have hD2_pos : (0 : ℝ) < (DYADIC_DEN2 : ℝ) := by unfold DYADIC_DEN2; positivity
  have hD2_eq : (DYADIC_DEN2 : ℝ) = (DYADIC_DEN : ℝ) ^ 2 := by
    unfold DYADIC_DEN2 DYADIC_DEN; norm_num
  have hscale_pos : (0 : ℝ) < 2 * ((d : ℝ) * (DYADIC_DEN2 : ℝ)) * (B_EVAL : ℝ) := by
    positivity
  have hstep_scaled :
      (v0.toReal - 3) * (2 * ((d : ℝ) * (DYADIC_DEN2 : ℝ))) -
        (2 * (((cur : ℝ) + (hk : ℝ)) * (hk : ℝ)) * ((v2.mag : ℝ) + 3) +
          (hk : ℝ) * (hk : ℝ) * (B_EVAL : ℝ)) ≤
      (2 * ((d : ℝ) * (DYADIC_DEN2 : ℝ)) * (B_EVAL : ℝ)) * sphericalOmega d x := by
    have ht1 :
        (v0.toReal - 3) * (2 * ((d : ℝ) * (DYADIC_DEN2 : ℝ))) ≤
        2 * ((d : ℝ) * (DYADIC_DEN2 : ℝ)) * ((B_EVAL : ℝ) * sphericalOmega d x₀) := by
      have := mul_le_mul_of_nonneg_left hv0_lb (show 0 ≤ 2 * ((d : ℝ) * (DYADIC_DEN2 : ℝ)) by positivity)
      linarith
    have ht2 :
        2 * (((cur : ℝ) + (hk : ℝ)) * (hk : ℝ)) *
          ((B_EVAL : ℝ) * |sphericalOmega (d + 2) x₀|) ≤
        2 * (((cur : ℝ) + (hk : ℝ)) * (hk : ℝ)) * ((v2.mag : ℝ) + 3) :=
      mul_le_mul_of_nonneg_left hv2_ub (by positivity)
    have hident :
        (2 * ((d : ℝ) * (DYADIC_DEN2 : ℝ)) * (B_EVAL : ℝ)) *
          (sphericalOmega d x₀ - (x₀ * h / (d : ℝ)) * |sphericalOmega (d + 2) x₀| -
            h ^ 2 / (2 * (d : ℝ))) =
        2 * ((d : ℝ) * (DYADIC_DEN2 : ℝ)) * ((B_EVAL : ℝ) * sphericalOmega d x₀) -
          2 * (((cur : ℝ) + (hk : ℝ)) * (hk : ℝ)) * ((B_EVAL : ℝ) * |sphericalOmega (d + 2) x₀|) -
          (hk : ℝ) * (hk : ℝ) * (B_EVAL : ℝ) := by
      dsimp only [x₀, h, mid]
      push_cast
      rw [hD2_eq]; field_simp [hd_pos.ne', hD_pos.ne']
    have htay_scaled :
        (2 * ((d : ℝ) * (DYADIC_DEN2 : ℝ)) * (B_EVAL : ℝ)) *
          (sphericalOmega d x₀ - (x₀ * h / (d : ℝ)) * |sphericalOmega (d + 2) x₀| -
            h ^ 2 / (2 * (d : ℝ))) ≤
        (2 * ((d : ℝ) * (DYADIC_DEN2 : ℝ)) * (B_EVAL : ℝ)) * sphericalOmega d x :=
      mul_le_mul_of_nonneg_left htay hscale_pos.le
    linarith
  have hmul_den :
      (2 * ((d : ℝ) * (DYADIC_DEN2 : ℝ)) * (B_EVAL : ℝ)) * (-(mMinNum : ℝ)) ≤
      (2 * ((d : ℝ) * (DYADIC_DEN2 : ℝ)) * (B_EVAL : ℝ)) *
        (sphericalOmega d x * (mMinDen : ℝ)) := by
    have hraw := hsle_r.trans (mul_le_mul_of_nonneg_right hstep_scaled hDen_pos.le)
    linarith
  rw [div_le_iff₀ hDen_pos]
  exact le_of_mul_le_mul_left hmul_den hscale_pos

private theorem checkOmegaStepsBand_sound {d T N mMinNum mMinDen bandEnd : Nat}
    {evD odD evD2 odD2 : List Nat}
    (hd : 2 ≤ d) (hDen : 1 ≤ mMinDen)
    (hevD : evD = omEvenDensFrom d 0 N) (hodD : odD = omOddDensFrom d 0 N)
    (hevD2 : evD2 = omEvenDensFrom (d + 2) 0 N) (hodD2 : odD2 = omOddDensFrom (d + 2) 0 N)
    (henv0 : checkSeriesEnvWith d T N evD odD = true)
    (henv2 : checkSeriesEnvWith (d + 2) T N evD2 odD2 = true)
    (steps : List Nat) :
    ∀ (cur : Nat),
      checkOmegaStepsBand d evD odD evD2 odD2 mMinNum mMinDen (T * DYADIC_DEN) bandEnd cur steps = true →
      ∀ {x : ℝ},
        (cur : ℝ) / (DYADIC_DEN : ℝ) < x →
        x ≤ (bandEnd : ℝ) / (DYADIC_DEN : ℝ) →
        -(mMinNum : ℝ) / (mMinDen : ℝ) ≤ sphericalOmega d x := by
  induction steps with
  | nil =>
    intro cur hchk x hlo hhi
    simp only [checkOmegaStepsBand, nat_beq_def, beq_iff_eq] at hchk
    subst hchk; linarith
  | cons hk rest ih =>
    intro cur hchk x hlo hhi
    unfold checkOmegaStepsBand at hchk
    dsimp only at hchk
    simp only [Bool.and_eq_true, Nat.ble_eq, nat_add_def, nat_mul_def] at hchk
    rcases hchk with ⟨⟨⟨⟨_hhk1, hnext_max⟩, _hnext_band⟩, hstep⟩, hrest⟩
    by_cases hx_next : x ≤ ((cur + 2 * hk : Nat) : ℝ) / (DYADIC_DEN : ℝ)
    · exact checkSingleOmegaStep_sound hd hDen hevD hodD hevD2 hodD2 henv0 henv2
        hnext_max hstep hlo.le hx_next
    · exact ih (cur + 2 * hk) hrest (lt_of_not_ge hx_next) hhi

private theorem checkOmegaMinPrefixFast_sound {d T N mMinNum mMinDen : Nat} {steps : List Nat}
    (hchk : checkOmegaMinPrefixFast d T N mMinNum mMinDen steps = true)
    {x : ℝ} (hx0 : 0 ≤ x) (hxT : x ≤ (T : ℝ)) :
    -(mMinNum : ℝ) / (mMinDen : ℝ) ≤ sphericalOmega d x := by
  unfold checkOmegaMinPrefixFast at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, Nat.ble_eq, nat_add_def, nat_mul_def] at hchk
  rcases hchk with ⟨⟨⟨⟨hd, hDen⟩, henv0⟩, henv2⟩, hsteps⟩
  by_cases hx_pos : x = 0
  · subst hx_pos; rw [sphericalOmega_zero]
    have hnn : -(mMinNum : ℝ) / (mMinDen : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    linarith
  · have hlt : ((0 : Nat) : ℝ) / (DYADIC_DEN : ℝ) < x := by
      simpa using lt_of_le_of_ne hx0 (Ne.symm hx_pos)
    have hhi : x ≤ ((T * DYADIC_DEN : Nat) : ℝ) / (DYADIC_DEN : ℝ) := by
      have hD : (DYADIC_DEN : ℝ) ≠ 0 := by unfold DYADIC_DEN; positivity
      rw [Nat.cast_mul, mul_div_cancel_right₀ _ hD]; exact hxT
    exact checkOmegaStepsBand_sound hd hDen
      (omEvenDensFast_eq d 0 N) (omOddDensFast_eq d 0 N)
      (omEvenDensFast_eq (d + 2) 0 N) (omOddDensFast_eq (d + 2) 0 N)
      henv0 henv2 steps 0 hsteps hlt hhi

private theorem check24DBand_sound {bandStart bandEnd : Nat} {steps : List Nat}
    (hchk : check24DBand bandStart bandEnd steps = true)
    {x : ℝ} (hlo : (bandStart : ℝ) / (DYADIC_DEN : ℝ) < x)
    (hhi : x ≤ (bandEnd : ℝ) / (DYADIC_DEN : ℝ)) :
    -(4755 : ℝ) / 10000000 ≤ sphericalOmega 24 x := by
  have hev24 : ev24D = omEvenDensFrom 24 0 52 := ev24D_eq.trans (omEvenDensFast_eq 24 0 52)
  have hod24 : od24D = omOddDensFrom 24 0 52 := od24D_eq.trans (omOddDensFast_eq 24 0 52)
  have hev26 : ev26D = omEvenDensFrom 26 0 52 := ev26D_eq.trans (omEvenDensFast_eq 26 0 52)
  have hod26 : od26D = omOddDensFrom 26 0 52 := od26D_eq.trans (omOddDensFast_eq 26 0 52)
  exact checkOmegaStepsBand_sound (d := 24) (T := 60) (N := 52)
    (by norm_num) (by norm_num) hev24 hod24 hev26 hod26 env24D_valid env26D_valid
    steps bandStart hchk hlo hhi

/-! ## Section 3: Unconditional Global Spherical Bessel Lower Bounds (`d ∈ {8, 24}`) -/

private theorem global_omega_ge_of_nonneg {d : ℕ} {m : ℝ}
    (hpos : ∀ {x : ℝ}, 0 ≤ x → m ≤ sphericalOmega d x) (t : ℝ) :
    m ≤ sphericalOmega d t := by
  by_cases ht : 0 ≤ t
  · exact hpos ht
  · rw [← sphericalOmega_neg]; exact hpos (by linarith)

/-- **Global 8D Spherical Bessel Lower Bound**: `∀ t : ℝ, -29485 / 1000000 ≤ sphericalOmega 8 t`. -/
theorem sphericalOmega_eight_ge (t : ℝ) :
    -(29485 : ℝ) / 1000000 ≤ sphericalOmega 8 t := by
  refine global_omega_ge_of_nonneg (fun {x} hx => ?_) t
  by_cases hx14 : x ≤ 14
  · simpa using checkOmegaMinPrefixFast_sound steps8D_fast_valid hx (by exact_mod_cast hx14)
  · exact sphericalOmega_eight_tail (by linarith)

/-- **Global 24D Spherical Bessel Lower Bound**: `∀ t : ℝ, -4755 / 10000000 ≤ sphericalOmega 24 t`. -/
theorem sphericalOmega_twentyFour_ge (t : ℝ) :
    -(4755 : ℝ) / 10000000 ≤ sphericalOmega 24 t := by
  refine global_omega_ge_of_nonneg (fun {x} hx => ?_) t
  by_cases hx0 : x = 0
  · subst hx0; rw [sphericalOmega_zero]; norm_num
  · have hx_pos : ((0 : Nat) : ℝ) / (DYADIC_DEN : ℝ) < x := by
      simpa using lt_of_le_of_ne hx (Ne.symm hx0)
    by_cases hb1 : x ≤ ((1125044 : Nat) : ℝ) / (DYADIC_DEN : ℝ)
    · exact check24DBand_sound steps24DBand1_valid hx_pos hb1
    · by_cases hb2 : x ≤ ((2009984 : Nat) : ℝ) / (DYADIC_DEN : ℝ)
      · exact check24DBand_sound steps24DBand2_valid (lt_of_not_ge hb1) hb2
      · by_cases hb3 : x ≤ ((2980176 : Nat) : ℝ) / (DYADIC_DEN : ℝ)
        · exact check24DBand_sound steps24DBand3_valid (lt_of_not_ge hb2) hb3
        · by_cases hb4 : x ≤ ((3932160 : Nat) : ℝ) / (DYADIC_DEN : ℝ)
          · exact check24DBand_sound steps24DBand4_valid (lt_of_not_ge hb3) hb4
          · have hx60 : 60 ≤ x := by
              have h60 : ((3932160 : Nat) : ℝ) / (DYADIC_DEN : ℝ) = 60 := by
                unfold DYADIC_DEN; norm_num
              linarith [lt_of_not_ge hb4]
            exact sphericalOmega_twentyFour_tail hx60

end

end TruthMines.Results.EuclideanRamseySimplices

end
