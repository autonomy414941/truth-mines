module

public import TruthMines.Results.UnitDistanceDensity17D.SphericalProfiles

/-!
# Analytic Soundness of the 17D Origin Checker and `2¹³⁶`-Scale `[1, 40]` Taylor Verifier

Bridges the zero-Mathlib `Bool` decision procedures in `IntervalChecker.lean` to real-analytic
inequalities on `certDualProfile17D`:

1. `checkOrigin17D_sound`: `1 ≤ certDualProfile17D p 0` and `0 ≤ certDualProfile17D p t` for all
   `t ∈ [0, 1]`.
2. `evalSinCos136_sound`: certified `ERR_TRIG136 = 5 * 10¹⁷` error bound at scale `B_SER136 = 2¹³⁶`
   for `evalSinCos136` across `m ≤ 40 * 2²⁴`.
3. `hasDerivAt_evalTrigPoly`, `evalHomog_sound`, and `evalHomogAbs_sound`: exact symbolic
   differentiation and homogeneous grid evaluation for `P(t) + A(t) sin t + B(t) cos t`.
4. `checkSteps17D_sound`: `0 ≤ certDualProfile17D p t` across `t ∈ [1, 40]`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity17D

noncomputable section

open TruthMines.Core.Verification.KernelFixedPoint
open TruthMines.Core.Geometry.SphericalRotationalAverage
open TruthMines.Core.Verification.BesselIntervalSoundness

/-! ## Section 1: Soundness of `checkOrigin17D` on `t = 0` and `t ∈ [0, 1]` -/

theorem checkOrigin17D_sound {p : CertParams17D} (h : checkOrigin17D p = true) :
    1 ≤ certDualProfile17D p 0 ∧ ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → 0 ≤ certDualProfile17D p t := by
  unfold checkOrigin17D at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨hge0, hqle⟩
  have hsum := sGeNat_sound hge0
  simp only [sAdd_toReal, sOfNat_toReal] at hsum
  have hw_pos : (0 : ℝ) < (W_DEN : ℝ) := by unfold W_DEN; positivity
  have hw_ne : (W_DEN : ℝ) ≠ 0 := hw_pos.ne'
  have h0_eq : (W_DEN : ℝ) * certDualProfile17D p 0 =
      (p.bBoundNum : ℝ) + p.c17.toReal + p.c15.toReal + p.c13.toReal +
        p.c11.toReal + p.c9.toReal + p.c7.toReal + p.c5.toReal +
        p.c3.toReal + p.cCos.toReal := by
    unfold certDualProfile17D dualProfile17D
    simp only [sphericalOmega_zero, Real.cos_zero, mul_one]
    field_simp [hw_ne]
  refine ⟨by
    have : (W_DEN : ℝ) * 1 ≤ (W_DEN : ℝ) * certDualProfile17D p 0 := by linarith
    exact le_of_mul_le_mul_left this hw_pos, ?_⟩
  intro t ht0 ht1
  have ht2_le : t ^ 2 ≤ 1 := by nlinarith
  have hdiff_eq :
      (W_DEN : ℝ) * (certDualProfile17D p t - certDualProfile17D p 0) =
        p.c17.toReal * (sphericalOmega 17 t - 1) +
        p.c15.toReal * (sphericalOmega 15 t - 1) +
        p.c13.toReal * (sphericalOmega 13 t - 1) +
        p.c11.toReal * (sphericalOmega 11 t - 1) +
        p.c9.toReal * (sphericalOmega 9 t - 1) +
        p.c7.toReal * (sphericalOmega 7 t - 1) +
        p.c5.toReal * (sphericalOmega 5 t - 1) +
        p.c3.toReal * (sphericalOmega 3 t - 1) +
        p.cCos.toReal * (Real.cos t - 1) := by
    unfold certDualProfile17D dualProfile17D
    simp only [sphericalOmega_zero, Real.cos_zero]
    field_simp [hw_ne]
    ring
  have hterm : ∀ (c : SInt) (d : Nat), 2 ≤ d →
      |c.toReal * (sphericalOmega d t - 1)| ≤ (cdivNat c.mag (2 * d) : ℝ) := by
    intro c d hd
    rw [abs_mul, abs_sInt_toReal]
    have hob := abs_sphericalOmega_sub_one_le hd t
    have h2d_pos : (0 : ℝ) < (2 * (d : ℝ)) := by positivity
    calc (c.mag : ℝ) * |sphericalOmega d t - 1|
      _ ≤ (c.mag : ℝ) * (t ^ 2 / (2 * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hob (Nat.cast_nonneg _)
      _ ≤ (c.mag : ℝ) * (1 / (2 * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht2_le h2d_pos.le)
            (Nat.cast_nonneg _)
      _ = (c.mag : ℝ) / ((2 * d : Nat) : ℝ) := by push_cast; ring
      _ ≤ (cdivNat c.mag (2 * d) : ℝ) := div_le_cdivNat c.mag (2 * d) (by omega)
  have hcos_term :
      |p.cCos.toReal * (Real.cos t - 1)| ≤ (cdivNat p.cCos.mag 2 : ℝ) := by
    rw [abs_mul, abs_sInt_toReal]
    calc (p.cCos.mag : ℝ) * |Real.cos t - 1|
      _ ≤ (p.cCos.mag : ℝ) * (t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (abs_cos_sub_one_le t) (Nat.cast_nonneg _)
      _ ≤ (p.cCos.mag : ℝ) / (2 : ℝ) := by
          have : t ^ 2 / 2 ≤ 1 / 2 := by linarith
          nlinarith [Nat.cast_nonneg (α := ℝ) p.cCos.mag]
      _ ≤ (cdivNat p.cCos.mag 2 : ℝ) := by
          simpa using div_le_cdivNat p.cCos.mag 2 (by omega)
  have hb17 : |p.c17.toReal * (sphericalOmega 17 t - 1)| ≤ (cdivNat p.c17.mag 34 : ℝ) :=
    hterm p.c17 17 (by omega)
  have hb15 : |p.c15.toReal * (sphericalOmega 15 t - 1)| ≤ (cdivNat p.c15.mag 30 : ℝ) :=
    hterm p.c15 15 (by omega)
  have hb13 : |p.c13.toReal * (sphericalOmega 13 t - 1)| ≤ (cdivNat p.c13.mag 26 : ℝ) :=
    hterm p.c13 13 (by omega)
  have hb11 : |p.c11.toReal * (sphericalOmega 11 t - 1)| ≤ (cdivNat p.c11.mag 22 : ℝ) :=
    hterm p.c11 11 (by omega)
  have hb9 : |p.c9.toReal * (sphericalOmega 9 t - 1)| ≤ (cdivNat p.c9.mag 18 : ℝ) :=
    hterm p.c9 9 (by omega)
  have hb7 : |p.c7.toReal * (sphericalOmega 7 t - 1)| ≤ (cdivNat p.c7.mag 14 : ℝ) :=
    hterm p.c7 7 (by omega)
  have hb5 : |p.c5.toReal * (sphericalOmega 5 t - 1)| ≤ (cdivNat p.c5.mag 10 : ℝ) :=
    hterm p.c5 5 (by omega)
  have hb3 : |p.c3.toReal * (sphericalOmega 3 t - 1)| ≤ (cdivNat p.c3.mag 6 : ℝ) :=
    hterm p.c3 3 (by omega)
  have habs_diff :
      |(W_DEN : ℝ) * (certDualProfile17D p t - certDualProfile17D p 0)| ≤ (W_DEN : ℝ) := by
    rw [hdiff_eq]
    have hqle_r :
        (cdivNat p.c17.mag 34 : ℝ) + (cdivNat p.c15.mag 30 : ℝ) +
          (cdivNat p.c13.mag 26 : ℝ) + (cdivNat p.c11.mag 22 : ℝ) +
          (cdivNat p.c9.mag 18 : ℝ) + (cdivNat p.c7.mag 14 : ℝ) +
          (cdivNat p.c5.mag 10 : ℝ) + (cdivNat p.c3.mag 6 : ℝ) +
          (cdivNat p.cCos.mag 2 : ℝ) ≤ (W_DEN : ℝ) := by
      simp only [nat_add_def] at hqle
      exact_mod_cast hqle
    have htri :
        |p.c17.toReal * (sphericalOmega 17 t - 1) +
          p.c15.toReal * (sphericalOmega 15 t - 1) +
          p.c13.toReal * (sphericalOmega 13 t - 1) +
          p.c11.toReal * (sphericalOmega 11 t - 1) +
          p.c9.toReal * (sphericalOmega 9 t - 1) +
          p.c7.toReal * (sphericalOmega 7 t - 1) +
          p.c5.toReal * (sphericalOmega 5 t - 1) +
          p.c3.toReal * (sphericalOmega 3 t - 1) +
          p.cCos.toReal * (Real.cos t - 1)| ≤
        |p.c17.toReal * (sphericalOmega 17 t - 1)| +
          |p.c15.toReal * (sphericalOmega 15 t - 1)| +
          |p.c13.toReal * (sphericalOmega 13 t - 1)| +
          |p.c11.toReal * (sphericalOmega 11 t - 1)| +
          |p.c9.toReal * (sphericalOmega 9 t - 1)| +
          |p.c7.toReal * (sphericalOmega 7 t - 1)| +
          |p.c5.toReal * (sphericalOmega 5 t - 1)| +
          |p.c3.toReal * (sphericalOmega 3 t - 1)| +
          |p.cCos.toReal * (Real.cos t - 1)| := by
      calc _ ≤ |p.c17.toReal * (sphericalOmega 17 t - 1) +
                p.c15.toReal * (sphericalOmega 15 t - 1) +
                p.c13.toReal * (sphericalOmega 13 t - 1) +
                p.c11.toReal * (sphericalOmega 11 t - 1) +
                p.c9.toReal * (sphericalOmega 9 t - 1) +
                p.c7.toReal * (sphericalOmega 7 t - 1) +
                p.c5.toReal * (sphericalOmega 5 t - 1) +
                p.c3.toReal * (sphericalOmega 3 t - 1)| +
              |p.cCos.toReal * (Real.cos t - 1)| := abs_add_le _ _
        _ ≤ |p.c17.toReal * (sphericalOmega 17 t - 1) +
              p.c15.toReal * (sphericalOmega 15 t - 1) +
              p.c13.toReal * (sphericalOmega 13 t - 1) +
              p.c11.toReal * (sphericalOmega 11 t - 1) +
              p.c9.toReal * (sphericalOmega 9 t - 1) +
              p.c7.toReal * (sphericalOmega 7 t - 1) +
              p.c5.toReal * (sphericalOmega 5 t - 1)| +
            |p.c3.toReal * (sphericalOmega 3 t - 1)| +
            |p.cCos.toReal * (Real.cos t - 1)| := by gcongr; exact abs_add_le _ _
        _ ≤ |p.c17.toReal * (sphericalOmega 17 t - 1) +
              p.c15.toReal * (sphericalOmega 15 t - 1) +
              p.c13.toReal * (sphericalOmega 13 t - 1) +
              p.c11.toReal * (sphericalOmega 11 t - 1) +
              p.c9.toReal * (sphericalOmega 9 t - 1) +
              p.c7.toReal * (sphericalOmega 7 t - 1)| +
            |p.c5.toReal * (sphericalOmega 5 t - 1)| +
            |p.c3.toReal * (sphericalOmega 3 t - 1)| +
            |p.cCos.toReal * (Real.cos t - 1)| := by gcongr; exact abs_add_le _ _
        _ ≤ |p.c17.toReal * (sphericalOmega 17 t - 1) +
              p.c15.toReal * (sphericalOmega 15 t - 1) +
              p.c13.toReal * (sphericalOmega 13 t - 1) +
              p.c11.toReal * (sphericalOmega 11 t - 1) +
              p.c9.toReal * (sphericalOmega 9 t - 1)| +
            |p.c7.toReal * (sphericalOmega 7 t - 1)| +
            |p.c5.toReal * (sphericalOmega 5 t - 1)| +
            |p.c3.toReal * (sphericalOmega 3 t - 1)| +
            |p.cCos.toReal * (Real.cos t - 1)| := by gcongr; exact abs_add_le _ _
        _ ≤ |p.c17.toReal * (sphericalOmega 17 t - 1) +
              p.c15.toReal * (sphericalOmega 15 t - 1) +
              p.c13.toReal * (sphericalOmega 13 t - 1) +
              p.c11.toReal * (sphericalOmega 11 t - 1)| +
            |p.c9.toReal * (sphericalOmega 9 t - 1)| +
            |p.c7.toReal * (sphericalOmega 7 t - 1)| +
            |p.c5.toReal * (sphericalOmega 5 t - 1)| +
            |p.c3.toReal * (sphericalOmega 3 t - 1)| +
            |p.cCos.toReal * (Real.cos t - 1)| := by gcongr; exact abs_add_le _ _
        _ ≤ |p.c17.toReal * (sphericalOmega 17 t - 1) +
              p.c15.toReal * (sphericalOmega 15 t - 1) +
              p.c13.toReal * (sphericalOmega 13 t - 1)| +
            |p.c11.toReal * (sphericalOmega 11 t - 1)| +
            |p.c9.toReal * (sphericalOmega 9 t - 1)| +
            |p.c7.toReal * (sphericalOmega 7 t - 1)| +
            |p.c5.toReal * (sphericalOmega 5 t - 1)| +
            |p.c3.toReal * (sphericalOmega 3 t - 1)| +
            |p.cCos.toReal * (Real.cos t - 1)| := by gcongr; exact abs_add_le _ _
        _ ≤ |p.c17.toReal * (sphericalOmega 17 t - 1) +
              p.c15.toReal * (sphericalOmega 15 t - 1)| +
            |p.c13.toReal * (sphericalOmega 13 t - 1)| +
            |p.c11.toReal * (sphericalOmega 11 t - 1)| +
            |p.c9.toReal * (sphericalOmega 9 t - 1)| +
            |p.c7.toReal * (sphericalOmega 7 t - 1)| +
            |p.c5.toReal * (sphericalOmega 5 t - 1)| +
            |p.c3.toReal * (sphericalOmega 3 t - 1)| +
            |p.cCos.toReal * (Real.cos t - 1)| := by gcongr; exact abs_add_le _ _
        _ ≤ _ := by gcongr; exact abs_add_le _ _
    linarith
  have hlo := (abs_le.mp habs_diff).1
  have hmul_nn : 0 ≤ (W_DEN : ℝ) * certDualProfile17D p t := by linarith
  exact nonneg_of_mul_nonneg_right hmul_nn hw_pos

/-! ## Section 2: Soundness of `evalPosHornerAt B_SER136` and `evalSinCos136` -/

private theorem powNat_eq_pow (base : Nat) : ∀ k : Nat, powNat base k = base ^ k
  | 0 => rfl
  | k + 1 => by simp [powNat, powNat_eq_pow base k, pow_succ, Nat.mul_comm]

theorem allPos17D_sound : ∀ {ds : List Nat}, allPos17D ds = true → ∀ d ∈ ds, 1 ≤ d
  | [], _, _, hm => by simp at hm
  | d :: ds, h, x, hm => by
    unfold allPos17D at h
    rw [Bool.and_eq_true, Nat.ble_eq] at h
    rcases List.mem_cons.mp hm with rfl | hrest
    · exact h.1
    · exact allPos17D_sound h.2 x hrest

/-- Exact zero-input-error Horner accumulation envelope on `0 ≤ ζ ≤ 640000`. -/
def errPosHorner0 : List Nat → ℝ
  | [] => 0
  | d :: ds => 1 + (640000 / (d : ℝ)) * errPosHorner0 ds

/-- Pure-`Nat` ceiling envelope on `errPosHorner0`. -/
def errUbNat0 : List Nat → Nat
  | [] => 0
  | d :: ds => Nat.add 1 (cdivNat (Nat.mul 640000 (errUbNat0 ds)) d)

theorem errPosHorner0_nonneg : ∀ ds : List Nat, 0 ≤ errPosHorner0 ds
  | [] => by simp [errPosHorner0]
  | d :: ds => by
    simp only [errPosHorner0]
    have := errPosHorner0_nonneg ds
    positivity

theorem errPosHorner0_le_errUbNat0 :
    ∀ ds : List Nat, (∀ d ∈ ds, 1 ≤ d) → errPosHorner0 ds ≤ (errUbNat0 ds : ℝ)
  | [], _ => by simp [errPosHorner0, errUbNat0]
  | d :: ds, hds => by
    have hd1 : 1 ≤ d := hds d (by simp)
    have ih := errPosHorner0_le_errUbNat0 ds (fun d' hd' => hds d' (List.mem_cons_of_mem d hd'))
    simp only [errPosHorner0, errUbNat0, nat_add_def, nat_mul_def, Nat.cast_add, Nat.cast_one]
    have h1 : (640000 / (d : ℝ)) * errPosHorner0 ds ≤
        (cdivNat (640000 * errUbNat0 ds) d : ℝ) := by
      calc (640000 / (d : ℝ)) * errPosHorner0 ds
        _ ≤ (640000 / (d : ℝ)) * (errUbNat0 ds : ℝ) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ((640000 * errUbNat0 ds : Nat) : ℝ) / (d : ℝ) := by push_cast; ring
        _ ≤ (cdivNat (640000 * errUbNat0 ds) d : ℝ) := div_le_cdivNat _ d hd1
    linarith

theorem evalPosHornerAt_exact_sound {bSer w : Nat} (hbSer : 1 ≤ bSer)
    {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ 640000) (hw : (w : ℝ) = (bSer : ℝ) * ζ) :
    ∀ ds : List Nat, (∀ d ∈ ds, 1 ≤ d) →
      (evalPosHornerAt bSer w ds : ℝ) ≤ (bSer : ℝ) * realPosHorner ζ ds ∧
      (bSer : ℝ) * realPosHorner ζ ds - (evalPosHornerAt bSer w ds : ℝ) ≤ errPosHorner0 ds
  | [], _ => by simp [evalPosHornerAt, realPosHorner, errPosHorner0]
  | d :: ds, hds => by
    have hd1 : 1 ≤ d := hds d (by simp)
    have hrest : ∀ d' ∈ ds, 1 ≤ d' := fun d' hd' => hds d' (List.mem_cons_of_mem d hd')
    rcases evalPosHornerAt_exact_sound hbSer hζ0 hζ hw ds hrest with ⟨hhi, hlo⟩
    generalize hacc : evalPosHornerAt bSer w ds = acc at hhi hlo
    simp only [evalPosHornerAt, nat_add_def, nat_div_def, nat_mul_def, hacc,
      realPosHorner, errPosHorner0, Nat.cast_add]
    have hb_pos : (0 : ℝ) < (bSer : ℝ) := by exact_mod_cast hbSer
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hdb_pos : (0 : ℝ) < (d : ℝ) * (bSer : ℝ) := mul_pos hd_pos hb_pos
    have hdb_nat : 1 ≤ d * bSer := Nat.mul_pos hd1 hbSer
    have hdiv := nat_div_sub_le_one (w * acc) (d * bSer) hdb_nat
    simp only [Nat.cast_mul] at hdiv
    have hw_nn : 0 ≤ (w : ℝ) := Nat.cast_nonneg w
    have hquot_hi : ((w : ℝ) * (acc : ℝ)) / ((d : ℝ) * (bSer : ℝ)) ≤
        (bSer : ℝ) * ((ζ / (d : ℝ)) * realPosHorner ζ ds) := by
      have hp : (w : ℝ) * (acc : ℝ) ≤ ((bSer : ℝ) * ζ) * ((bSer : ℝ) * realPosHorner ζ ds) := by
        rw [← hw]
        exact mul_le_mul_of_nonneg_left hhi hw_nn
      calc ((w : ℝ) * (acc : ℝ)) / ((d : ℝ) * (bSer : ℝ))
        _ ≤ (((bSer : ℝ) * ζ) * ((bSer : ℝ) * realPosHorner ζ ds)) / ((d : ℝ) * (bSer : ℝ)) :=
            div_le_div_of_nonneg_right hp hdb_pos.le
        _ = (bSer : ℝ) * ((ζ / (d : ℝ)) * realPosHorner ζ ds) := by
            field_simp [hb_pos.ne', hd_pos.ne']
    have hquot_lo :
        (bSer : ℝ) * ((ζ / (d : ℝ)) * realPosHorner ζ ds) -
          ((w : ℝ) * (acc : ℝ)) / ((d : ℝ) * (bSer : ℝ)) ≤
          (640000 / (d : ℝ)) * errPosHorner0 ds := by
      have hw_le : (w : ℝ) ≤ (bSer : ℝ) * 640000 := by
        rw [hw]; exact mul_le_mul_of_nonneg_left hζ hb_pos.le
      have hp :
          ((bSer : ℝ) * ζ) * ((bSer : ℝ) * realPosHorner ζ ds) - (w : ℝ) * (acc : ℝ) ≤
            ((bSer : ℝ) * 640000) * errPosHorner0 ds := by
        rw [← hw, ← mul_sub]
        exact mul_le_mul hw_le hlo (by linarith) (by positivity)
      have hrew :
          (bSer : ℝ) * ((ζ / (d : ℝ)) * realPosHorner ζ ds) -
            ((w : ℝ) * (acc : ℝ)) / ((d : ℝ) * (bSer : ℝ)) =
          (((bSer : ℝ) * ζ) * ((bSer : ℝ) * realPosHorner ζ ds) - (w : ℝ) * (acc : ℝ)) /
            ((d : ℝ) * (bSer : ℝ)) := by
        field_simp [hb_pos.ne', hd_pos.ne']
      rw [hrew]
      calc (((bSer : ℝ) * ζ) * ((bSer : ℝ) * realPosHorner ζ ds) - (w : ℝ) * (acc : ℝ)) /
              ((d : ℝ) * (bSer : ℝ))
        _ ≤ (((bSer : ℝ) * 640000) * errPosHorner0 ds) / ((d : ℝ) * (bSer : ℝ)) :=
            div_le_div_of_nonneg_right hp hdb_pos.le
        _ = (640000 / (d : ℝ)) * errPosHorner0 ds := by
            field_simp [hb_pos.ne', hd_pos.ne']
    exact ⟨by linarith [hdiv.1, hquot_hi], by linarith [hdiv.2, hquot_lo]⟩

private theorem err136_cos_budget :
    errUbNat0 (omEvenDensFrom 1 0 37) + 1 +
      800 * errUbNat0 (omOddDensFrom 1 0 37) + powNat 2 58 ≤ ERR_TRIG136 := by
  decide +kernel

private theorem err136_sin_budget :
    1 + 40 * (errUbNat0 (omEvenDensFrom 3 0 37) + 1 +
      267 * errUbNat0 (omOddDensFrom 3 0 37)) + powNat 2 56 ≤ ERR_TRIG136 := by
  decide +kernel

private theorem allPos_om136 :
    allPos17D (omEvenDensFrom 1 0 37) = true ∧
    allPos17D (omOddDensFrom 1 0 37) = true ∧
    allPos17D (omEvenDensFrom 3 0 37) = true ∧
    allPos17D (omOddDensFrom 3 0 37) = true := by
  decide +kernel

theorem evalSinCos136_sound {m : Nat} (hm : m ≤ 40 * T_GRID) :
    let sc := evalSinCos136
      (omEvenDensFrom 1 0 37) (omOddDensFrom 1 0 37)
      (omEvenDensFrom 3 0 37) (omOddDensFrom 3 0 37) m
    let t0 : ℝ := (m : ℝ) / (T_GRID : ℝ)
    |(B_SER136 : ℝ) * Real.sin t0 - sc.1.toReal| ≤ (ERR_TRIG136 : ℝ) ∧
    |(B_SER136 : ℝ) * Real.cos t0 - sc.2.toReal| ≤ (ERR_TRIG136 : ℝ) := by
  dsimp only
  set t0 : ℝ := (m : ℝ) / (T_GRID : ℝ)
  have hg_eq : (T_GRID : ℝ) = (2 : ℝ) ^ 24 := by unfold T_GRID; norm_num
  have hg_pos : (0 : ℝ) < (T_GRID : ℝ) := by rw [hg_eq]; positivity
  have ht0_nn : 0 ≤ t0 := div_nonneg (Nat.cast_nonneg m) hg_pos.le
  have ht0_40 : t0 ≤ 40 := by
    rw [div_le_iff₀ hg_pos]
    have hm_r : (m : ℝ) ≤ (40 : ℝ) * (T_GRID : ℝ) := by exact_mod_cast hm
    linarith
  set z : ℝ := t0 ^ 2 / 2
  set ζ : ℝ := z ^ 2
  have hz_nn : 0 ≤ z := by positivity
  have hz_800 : z ≤ 800 := by
    dsimp [z]; nlinarith
  have hζ_nn : 0 ≤ ζ := sq_nonneg z
  have hζ_max : ζ ≤ 640000 := by
    dsimp [ζ]; nlinarith
  have hbSer_eq : (B_SER136 : ℝ) = (2 : ℝ) ^ 136 := by
    unfold B_SER136; rw [powNat_eq_pow]; push_cast; norm_num
  have hbSer_ge1 : 1 ≤ B_SER136 := by
    unfold B_SER136; rw [powNat_eq_pow]; exact Nat.one_le_pow 136 2 (by omega)
  have hshift_eq : (SHIFT_W136 : ℝ) = (2 : ℝ) ^ 38 := by
    unfold SHIFT_W136; rw [powNat_eq_pow]; push_cast; norm_num
  have hdiv1_eq : (DIV_OD1 : ℝ) = (2 : ℝ) ^ 49 := by
    unfold DIV_OD1; rw [powNat_eq_pow]; push_cast; norm_num
  have hdiv3_eq : (DIV_OD3 : ℝ) = 3 * (2 : ℝ) ^ 49 := by
    unfold DIV_OD3; simp only [nat_mul_def, powNat_eq_pow]; push_cast; norm_num
  have hdiv1_ge1 : 1 ≤ DIV_OD1 := by
    unfold DIV_OD1; rw [powNat_eq_pow]; exact Nat.one_le_pow 49 2 (by omega)
  have hdiv3_ge1 : 1 ≤ DIV_OD3 := by
    unfold DIV_OD3; simp only [nat_mul_def, powNat_eq_pow]
    exact Nat.mul_pos (by omega) (Nat.one_le_pow 49 2 (by omega))
  let w : Nat := Nat.mul (Nat.mul (Nat.mul m m) (Nat.mul m m)) SHIFT_W136
  have hw_exact : (w : ℝ) = (B_SER136 : ℝ) * ζ := by
    dsimp [w, ζ, z, t0]
    simp only [Nat.cast_mul, hshift_eq, hbSer_eq, hg_eq]
    ring
  rcases allPos_om136 with ⟨hp_ev1, hp_od1, hp_ev3, hp_od3⟩
  have h_cEv := evalPosHornerAt_exact_sound hbSer_ge1 hζ_nn hζ_max hw_exact
    (omEvenDensFrom 1 0 37) (allPos17D_sound hp_ev1)
  have h_cOd := evalPosHornerAt_exact_sound hbSer_ge1 hζ_nn hζ_max hw_exact
    (omOddDensFrom 1 0 37) (allPos17D_sound hp_od1)
  have h_sEv := evalPosHornerAt_exact_sound hbSer_ge1 hζ_nn hζ_max hw_exact
    (omEvenDensFrom 3 0 37) (allPos17D_sound hp_ev3)
  have h_sOd := evalPosHornerAt_exact_sound hbSer_ge1 hζ_nn hζ_max hw_exact
    (omOddDensFrom 3 0 37) (allPos17D_sound hp_od3)
  have he1_ev := errPosHorner0_le_errUbNat0 _ (allPos17D_sound hp_ev1)
  have he1_od := errPosHorner0_le_errUbNat0 _ (allPos17D_sound hp_od1)
  have he3_ev := errPosHorner0_le_errUbNat0 _ (allPos17D_sound hp_ev3)
  have he3_od := errPosHorner0_le_errUbNat0 _ (allPos17D_sound hp_od3)
  unfold evalSinCos136
  dsimp only
  -- Cosine error bound
  set cEv := evalPosHornerAt B_SER136 w (omEvenDensFrom 1 0 37)
  set cOd := evalPosHornerAt B_SER136 w (omOddDensFrom 1 0 37)
  have hdiv_cOd := nat_div_sub_le_one (Nat.mul (Nat.mul m m) cOd) DIV_OD1 hdiv1_ge1
  have hz_m2 : (Nat.mul m m : ℝ) / (DIV_OD1 : ℝ) = z := by
    dsimp [z, t0]
    simp only [Nat.cast_mul, hdiv1_eq, hg_eq]
    ring
  have hcOd_quot :
      |(B_SER136 : ℝ) * (z * realPosHorner ζ (omOddDensFrom 1 0 37)) -
        ((Nat.div (Nat.mul (Nat.mul m m) cOd) DIV_OD1 : Nat) : ℝ)| ≤
      1 + 800 * (errUbNat0 (omOddDensFrom 1 0 37) : ℝ) := by
    simp only [nat_div_def]
    have hq_eq : ((Nat.mul (Nat.mul m m) cOd : Nat) : ℝ) / (DIV_OD1 : ℝ) = z * (cOd : ℝ) := by
      rw [← hz_m2]; simp only [nat_mul_def, Nat.cast_mul]; ring
    rw [hq_eq] at hdiv_cOd
    have hdiff_cOd : 0 ≤ (B_SER136 : ℝ) * realPosHorner ζ (omOddDensFrom 1 0 37) - (cOd : ℝ) ∧
        (B_SER136 : ℝ) * realPosHorner ζ (omOddDensFrom 1 0 37) - (cOd : ℝ) ≤
          (errUbNat0 (omOddDensFrom 1 0 37) : ℝ) :=
      ⟨by linarith [h_cOd.1], h_cOd.2.trans he1_od⟩
    have hmul_z :
        0 ≤ z * ((B_SER136 : ℝ) * realPosHorner ζ (omOddDensFrom 1 0 37) - (cOd : ℝ)) ∧
        z * ((B_SER136 : ℝ) * realPosHorner ζ (omOddDensFrom 1 0 37) - (cOd : ℝ)) ≤
          800 * (errUbNat0 (omOddDensFrom 1 0 37) : ℝ) :=
      ⟨mul_nonneg hz_nn hdiff_cOd.1,
        mul_le_mul hz_800 hdiff_cOd.2 hdiff_cOd.1 (by norm_num)⟩
    rw [abs_le]
    constructor <;> linarith [hdiv_cOd.1, hdiv_cOd.2, hmul_z.1, hmul_z.2]
  have hcos_ser :
      |(B_SER136 : ℝ) *
          (realPosHorner ζ (omEvenDensFrom 1 0 37) -
            z * realPosHorner ζ (omOddDensFrom 1 0 37)) -
        (sDiffNat cEv (Nat.div (Nat.mul (Nat.mul m m) cOd) DIV_OD1)).toReal| ≤
      (errUbNat0 (omEvenDensFrom 1 0 37) : ℝ) + 1 +
        800 * (errUbNat0 (omOddDensFrom 1 0 37) : ℝ) := by
    rw [sDiffNat_toReal]
    have hcEv_abs :
        |(B_SER136 : ℝ) * realPosHorner ζ (omEvenDensFrom 1 0 37) - (cEv : ℝ)| ≤
          (errUbNat0 (omEvenDensFrom 1 0 37) : ℝ) := by
      rw [abs_le]; constructor <;> linarith [h_cEv.1, h_cEv.2, he1_ev]
    rw [abs_le] at hcEv_abs hcOd_quot ⊢
    constructor <;> linarith
  have hcos_trunc :
      |(B_SER136 : ℝ) * Real.cos t0 -
        (B_SER136 : ℝ) *
          (realPosHorner ζ (omEvenDensFrom 1 0 37) -
            z * realPosHorner ζ (omOddDensFrom 1 0 37))| ≤
      (powNat 2 58 : ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_pos (by rw [hbSer_eq]; positivity)]
    have htr := abs_cos_sub_horner76_le ht0_nn ht0_40
    have hp58 : (B_SER136 : ℝ) * (1 / 2 ^ 78) = (powNat 2 58 : ℝ) := by
      rw [hbSer_eq, powNat_eq_pow]; push_cast; norm_num
    calc (B_SER136 : ℝ) * |Real.cos t0 -
            (realPosHorner ζ (omEvenDensFrom 1 0 37) -
              z * realPosHorner ζ (omOddDensFrom 1 0 37))|
      _ ≤ (B_SER136 : ℝ) * (1 / 2 ^ 78) :=
          mul_le_mul_of_nonneg_left htr (by rw [hbSer_eq]; positivity)
      _ = (powNat 2 58 : ℝ) := hp58
  have hcos_final :
      |(B_SER136 : ℝ) * Real.cos t0 -
        (sDiffNat cEv (Nat.div (Nat.mul (Nat.mul m m) cOd) DIV_OD1)).toReal| ≤
      (ERR_TRIG136 : ℝ) := by
    have hbud : (errUbNat0 (omEvenDensFrom 1 0 37) : ℝ) + 1 +
        800 * (errUbNat0 (omOddDensFrom 1 0 37) : ℝ) + (powNat 2 58 : ℝ) ≤
        (ERR_TRIG136 : ℝ) := by exact_mod_cast err136_cos_budget
    rw [abs_le] at hcos_ser hcos_trunc ⊢
    constructor <;> linarith
  -- Sine error bound
  set sEv := evalPosHornerAt B_SER136 w (omEvenDensFrom 3 0 37)
  set sOd := evalPosHornerAt B_SER136 w (omOddDensFrom 3 0 37)
  have hdiv_sOd := nat_div_sub_le_one (Nat.mul (Nat.mul m m) sOd) DIV_OD3 hdiv3_ge1
  have hz3_m2 : (Nat.mul m m : ℝ) / (DIV_OD3 : ℝ) = z / 3 := by
    dsimp [z, t0]
    simp only [Nat.cast_mul, hdiv3_eq, hg_eq]
    ring
  have hz3_267 : z / 3 ≤ 267 := by linarith
  have hsOd_quot :
      |(B_SER136 : ℝ) * ((z / 3) * realPosHorner ζ (omOddDensFrom 3 0 37)) -
        ((Nat.div (Nat.mul (Nat.mul m m) sOd) DIV_OD3 : Nat) : ℝ)| ≤
      1 + 267 * (errUbNat0 (omOddDensFrom 3 0 37) : ℝ) := by
    simp only [nat_div_def]
    have hq_eq : ((Nat.mul (Nat.mul m m) sOd : Nat) : ℝ) / (DIV_OD3 : ℝ) = (z / 3) * (sOd : ℝ) := by
      rw [← hz3_m2]; simp only [nat_mul_def, Nat.cast_mul]; ring
    rw [hq_eq] at hdiv_sOd
    have hdiff_sOd : 0 ≤ (B_SER136 : ℝ) * realPosHorner ζ (omOddDensFrom 3 0 37) - (sOd : ℝ) ∧
        (B_SER136 : ℝ) * realPosHorner ζ (omOddDensFrom 3 0 37) - (sOd : ℝ) ≤
          (errUbNat0 (omOddDensFrom 3 0 37) : ℝ) :=
      ⟨by linarith [h_sOd.1], h_sOd.2.trans he3_od⟩
    have hmul_z3 :
        0 ≤ (z / 3) * ((B_SER136 : ℝ) * realPosHorner ζ (omOddDensFrom 3 0 37) - (sOd : ℝ)) ∧
        (z / 3) * ((B_SER136 : ℝ) * realPosHorner ζ (omOddDensFrom 3 0 37) - (sOd : ℝ)) ≤
          267 * (errUbNat0 (omOddDensFrom 3 0 37) : ℝ) :=
      ⟨mul_nonneg (by positivity) hdiff_sOd.1,
        mul_le_mul hz3_267 hdiff_sOd.2 hdiff_sOd.1 (by norm_num)⟩
    rw [abs_le]
    constructor <;> linarith [hdiv_sOd.1, hdiv_sOd.2, hmul_z3.1, hmul_z3.2]
  set om3Hat := sDiffNat sEv (Nat.div (Nat.mul (Nat.mul m m) sOd) DIV_OD3)
  have hom3_ser :
      |(B_SER136 : ℝ) *
          (realPosHorner ζ (omEvenDensFrom 3 0 37) -
            (z / 3) * realPosHorner ζ (omOddDensFrom 3 0 37)) -
        om3Hat.toReal| ≤
      (errUbNat0 (omEvenDensFrom 3 0 37) : ℝ) + 1 +
        267 * (errUbNat0 (omOddDensFrom 3 0 37) : ℝ) := by
    dsimp [om3Hat]; rw [sDiffNat_toReal]
    have hsEv_abs :
        |(B_SER136 : ℝ) * realPosHorner ζ (omEvenDensFrom 3 0 37) - (sEv : ℝ)| ≤
          (errUbNat0 (omEvenDensFrom 3 0 37) : ℝ) := by
      rw [abs_le]; constructor <;> linarith [h_sEv.1, h_sEv.2, he3_ev]
    simp only [nat_div_def, nat_mul_def] at hsOd_quot ⊢
    rw [abs_le] at hsEv_abs hsOd_quot ⊢
    constructor <;> linarith
  have htdiv_sin := abs_sTdivNat_sub_div_le (sMulNat om3Hat m) (b := T_GRID)
    (by unfold T_GRID; omega)
  rw [sMulNat_toReal] at htdiv_sin
  have hmul_t0 : om3Hat.toReal * (m : ℝ) / (T_GRID : ℝ) = t0 * om3Hat.toReal := by
    dsimp [t0]; ring
  rw [hmul_t0] at htdiv_sin
  have hsin_ser :
      |(B_SER136 : ℝ) *
          (t0 * (realPosHorner ζ (omEvenDensFrom 3 0 37) -
            (z / 3) * realPosHorner ζ (omOddDensFrom 3 0 37))) -
        (sTdivNat (sMulNat om3Hat m) T_GRID).toReal| ≤
      1 + 40 * ((errUbNat0 (omEvenDensFrom 3 0 37) : ℝ) + 1 +
        267 * (errUbNat0 (omOddDensFrom 3 0 37) : ℝ)) := by
    have hscaled :
        |t0 * ((B_SER136 : ℝ) *
            (realPosHorner ζ (omEvenDensFrom 3 0 37) -
              (z / 3) * realPosHorner ζ (omOddDensFrom 3 0 37)) - om3Hat.toReal)| ≤
        40 * ((errUbNat0 (omEvenDensFrom 3 0 37) : ℝ) + 1 +
          267 * (errUbNat0 (omOddDensFrom 3 0 37) : ℝ)) := by
      rw [abs_mul, abs_of_nonneg ht0_nn]
      exact mul_le_mul ht0_40 hom3_ser (abs_nonneg _) (by norm_num)
    rw [abs_le] at htdiv_sin hscaled ⊢
    constructor <;> linarith
  have hsin_trunc :
      |(B_SER136 : ℝ) * Real.sin t0 -
        (B_SER136 : ℝ) *
          (t0 * (realPosHorner ζ (omEvenDensFrom 3 0 37) -
            (z / 3) * realPosHorner ζ (omOddDensFrom 3 0 37)))| ≤
      (powNat 2 56 : ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_pos (by rw [hbSer_eq]; positivity)]
    have htr := abs_sin_sub_horner76_le ht0_nn ht0_40
    have hp56 : (B_SER136 : ℝ) * (1 / 2 ^ 80) = (powNat 2 56 : ℝ) := by
      rw [hbSer_eq, powNat_eq_pow]; push_cast; norm_num
    calc (B_SER136 : ℝ) * |Real.sin t0 -
            t0 * (realPosHorner ζ (omEvenDensFrom 3 0 37) -
              (z / 3) * realPosHorner ζ (omOddDensFrom 3 0 37))|
      _ ≤ (B_SER136 : ℝ) * (1 / 2 ^ 80) :=
          mul_le_mul_of_nonneg_left htr (by rw [hbSer_eq]; positivity)
      _ = (powNat 2 56 : ℝ) := hp56
  have hsin_final :
      |(B_SER136 : ℝ) * Real.sin t0 -
        (sTdivNat (sMulNat om3Hat m) T_GRID).toReal| ≤
      (ERR_TRIG136 : ℝ) := by
    have hbud : 1 + 40 * ((errUbNat0 (omEvenDensFrom 3 0 37) : ℝ) + 1 +
        267 * (errUbNat0 (omOddDensFrom 3 0 37) : ℝ)) + (powNat 2 56 : ℝ) ≤
        (ERR_TRIG136 : ℝ) := by exact_mod_cast err136_sin_budget
    rw [abs_le] at hsin_ser hsin_trunc ⊢
    constructor <;> linarith
  exact ⟨hsin_final, hcos_final⟩

/-! ## Section 3: Symbolic Differentiation and Exact Homogeneous Grid Evaluation -/

private theorem hasDerivAt_mul_pow_evalPolyReal :
    ∀ (P : List SInt) (k : Nat) (_hk : 1 ≤ k) (t : ℝ),
      HasDerivAt (fun x : ℝ => x ^ k * evalPolyReal P x)
        (t ^ (k - 1) * evalPolyReal (polyDerivFrom k P) t) t
  | [], k, _, t => by
    have hfn : (fun x : ℝ => x ^ k * evalPolyReal [] x) = fun _ => (0 : ℝ) := by
      ext x; simp
    rw [hfn]; simpa [polyDerivFrom] using hasDerivAt_const t (0 : ℝ)
  | c :: cs, k, hk, t => by
    have ih := hasDerivAt_mul_pow_evalPolyReal cs (k + 1) (by omega) t
    have hpow : HasDerivAt (fun x : ℝ => c.toReal * x ^ k)
        (c.toReal * ((k : ℝ) * t ^ (k - 1))) t :=
      (hasDerivAt_pow k t).const_mul c.toReal
    have hfn : (fun x : ℝ => x ^ k * evalPolyReal (c :: cs) x) =
        fun x : ℝ => c.toReal * x ^ k + x ^ (k + 1) * evalPolyReal cs x := by
      ext x; simp [pow_succ]; ring
    rw [hfn]
    refine (hpow.add ih).congr_deriv ?_
    simp only [polyDerivFrom, evalPolyReal_cons, sMulNat_toReal, nat_add_def, Nat.add_sub_cancel]
    have htk : t ^ k = t ^ (k - 1) * t := by
      cases k with
      | zero => omega
      | succ m => simp [pow_succ]
    rw [htk]; ring

private theorem evalPolyReal_append_sZero :
    ∀ (P : List SInt) (t : ℝ), evalPolyReal (List.append P [sZero]) t = evalPolyReal P t
  | [], _ => by simp
  | c :: cs, t => by
    change evalPolyReal (c :: List.append cs [sZero]) t = _
    rw [evalPolyReal_cons, evalPolyReal_append_sZero cs t, evalPolyReal_cons]

theorem hasDerivAt_evalPolyReal (P : List SInt) (t : ℝ) :
    HasDerivAt (fun x : ℝ => evalPolyReal P x) (evalPolyReal (polyDerivKeepLen P) t) t := by
  cases P with
  | nil =>
    have hfn : (fun x : ℝ => evalPolyReal [] x) = fun _ => (0 : ℝ) := rfl
    simpa [polyDerivKeepLen] using hasDerivAt_const t (0 : ℝ)
  | cons c cs =>
    have h1 := hasDerivAt_mul_pow_evalPolyReal cs 1 (by omega) t
    have hfn : (fun x : ℝ => evalPolyReal (c :: cs) x) =
        fun x : ℝ => c.toReal + x ^ 1 * evalPolyReal cs x := by
      ext x; simp
    rw [hfn]
    refine ((hasDerivAt_const t c.toReal).add h1).congr_deriv ?_
    simp only [polyDerivKeepLen, Nat.sub_self, pow_zero, one_mul, zero_add]
    exact (evalPolyReal_append_sZero (polyDerivFrom 1 cs) t).symm

theorem evalPolyReal_polyAdd :
    ∀ (P Q : List SInt) (t : ℝ),
      evalPolyReal (polyAdd P Q) t = evalPolyReal P t + evalPolyReal Q t
  | [], Q, t => by cases Q <;> simp [polyAdd]
  | c :: cs, [], t => by simp [polyAdd]
  | a :: as, b :: bs, t => by
    simp only [polyAdd, evalPolyReal_cons, sAdd_toReal, evalPolyReal_polyAdd as bs t]
    ring

private theorem evalPolyReal_map_sNeg :
    ∀ (Q : List SInt) (t : ℝ), evalPolyReal (Q.map sNeg) t = -evalPolyReal Q t
  | [], _ => by simp
  | b :: bs, t => by
    simp only [List.map_cons, evalPolyReal_cons, sNeg_toReal, evalPolyReal_map_sNeg bs t]
    ring

theorem evalPolyReal_polySub :
    ∀ (P Q : List SInt) (t : ℝ),
      evalPolyReal (polySub P Q) t = evalPolyReal P t - evalPolyReal Q t
  | [], Q, t => by cases Q <;> simp [polySub, evalPolyReal_map_sNeg, add_comm]
  | a :: as, [], t => by simp [polySub]
  | a :: as, b :: bs, t => by
    simp only [polySub, evalPolyReal_cons, sSub_toReal, evalPolyReal_polySub as bs t]
    ring

theorem hasDerivAt_evalTrigPoly (P A B : List SInt) (t : ℝ) :
    let d := trigDerivKeepLen P A B
    HasDerivAt (evalTrigPoly P A B) (evalTrigPoly d.1 d.2.1 d.2.2 t) t := by
  dsimp only [trigDerivKeepLen]
  unfold evalTrigPoly
  have hP := hasDerivAt_evalPolyReal P t
  have hA := (hasDerivAt_evalPolyReal A t).mul (Real.hasDerivAt_sin t)
  have hB := (hasDerivAt_evalPolyReal B t).mul (Real.hasDerivAt_cos t)
  refine ((hP.add hA).add hB).congr_deriv ?_
  rw [evalPolyReal_polySub, evalPolyReal_polyAdd]
  ring

theorem evalHomog_sound (m g : Nat) (hg : 1 ≤ g) :
    ∀ P : List SInt,
      (g : ℝ) * ((evalHomog m g P).2).toReal =
        ((evalHomog m g P).1 : ℝ) * evalPolyReal P ((m : ℝ) / (g : ℝ))
  | [] => by simp [evalHomog]
  | c :: cs => by
    have hg_ne : (g : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
      exact this.ne'
    have ih := evalHomog_sound m g hg cs
    simp only [evalHomog, nat_mul_def, Nat.cast_mul, sAdd_toReal, sMulNat_toReal,
      evalPolyReal_cons]
    calc (g : ℝ) * (c.toReal * ((evalHomog m g cs).1 : ℝ) +
            ((evalHomog m g cs).2).toReal * (m : ℝ))
      _ = (g : ℝ) * c.toReal * ((evalHomog m g cs).1 : ℝ) +
          ((g : ℝ) * ((evalHomog m g cs).2).toReal) * (m : ℝ) := by ring
      _ = (g : ℝ) * c.toReal * ((evalHomog m g cs).1 : ℝ) +
          (((evalHomog m g cs).1 : ℝ) * evalPolyReal cs ((m : ℝ) / (g : ℝ))) * (m : ℝ) := by
          rw [ih]
      _ = ((g : ℝ) * ((evalHomog m g cs).1 : ℝ)) *
          (c.toReal + ((m : ℝ) / (g : ℝ)) * evalPolyReal cs ((m : ℝ) / (g : ℝ))) := by
          field_simp [hg_ne]

theorem evalHomogAbs_sound (m g : Nat) (hg : 1 ≤ g) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ (m : ℝ) / (g : ℝ)) :
    ∀ P : List SInt,
      ((evalHomogAbs m g P).1 : ℝ) * |evalPolyReal P t| ≤
        (g : ℝ) * ((evalHomogAbs m g P).2 : ℝ)
  | [] => by simp [evalHomogAbs]
  | c :: cs => by
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
    have ih := evalHomogAbs_sound m g hg ht0 ht cs
    simp only [evalHomogAbs, nat_mul_def, nat_add_def, Nat.cast_mul, Nat.cast_add,
      evalPolyReal_cons]
    set gAcc : ℝ := ((evalHomogAbs m g cs).1 : ℝ)
    set vAcc : ℝ := ((evalHomogAbs m g cs).2 : ℝ)
    have hgAcc_nn : 0 ≤ gAcc := Nat.cast_nonneg _
    have htri : |c.toReal + t * evalPolyReal cs t| ≤ |c.toReal| + t * |evalPolyReal cs t| := by
      calc |c.toReal + t * evalPolyReal cs t|
        _ ≤ |c.toReal| + |t * evalPolyReal cs t| := abs_add_le _ _
        _ = |c.toReal| + t * |evalPolyReal cs t| := by rw [abs_mul, abs_of_nonneg ht0]
    rw [abs_sInt_toReal] at htri
    have hgt : (g : ℝ) * t ≤ (m : ℝ) := by linarith [(le_div_iff₀ hg_pos).mp ht]
    calc ((g : ℝ) * gAcc) * |c.toReal + t * evalPolyReal cs t|
      _ ≤ ((g : ℝ) * gAcc) * ((c.mag : ℝ) + t * |evalPolyReal cs t|) :=
          mul_le_mul_of_nonneg_left htri (mul_nonneg hg_pos.le hgAcc_nn)
      _ = (g : ℝ) * ((c.mag : ℝ) * gAcc) + ((g : ℝ) * t) * (gAcc * |evalPolyReal cs t|) := by ring
      _ ≤ (g : ℝ) * ((c.mag : ℝ) * gAcc) + (m : ℝ) * ((g : ℝ) * vAcc) := by
          gcongr
      _ = (g : ℝ) * ((c.mag : ℝ) * gAcc + vAcc * (m : ℝ)) := by ring

/-! ## Section 4: Quadratic Step Soundness and `[1, 40]` Interval Chain -/

private def trigTripleIter (P A B : List SInt) : Nat → List SInt × List SInt × List SInt
  | 0 => (P, A, B)
  | k + 1 =>
    let q := trigTripleIter P A B k
    trigDerivKeepLen q.1 q.2.1 q.2.2

private def trigChain (P A B : List SInt) (k : Nat) (x : ℝ) : ℝ :=
  let q := trigTripleIter P A B k
  evalTrigPoly q.1 q.2.1 q.2.2 x

private theorem hasDerivAt_trigChain (P A B : List SInt) (k : Nat) (x : ℝ) :
    HasDerivAt (trigChain P A B k) (trigChain P A B (k + 1) x) x := by
  let q := trigTripleIter P A B k
  have hfn : trigChain P A B k = evalTrigPoly q.1 q.2.1 q.2.2 := rfl
  rw [hfn]
  exact hasDerivAt_evalTrigPoly q.1 q.2.1 q.2.2 x

private theorem quadratic_nonneg_on_interval {A B C H u : ℝ}
    (hu0 : 0 ≤ u) (huH : u ≤ H) (hH : 1 ≤ H)
    (h_cond : (0 < C ∧ 0 ≤ 4 * A * C - B ^ 2) ∨
      (0 ≤ A ∧ 0 ≤ A - B * H + C * H ^ 2 ∧ 2 * C * H ≤ B)) :
    0 ≤ A - B * u + C * u ^ 2 := by
  rcases h_cond with ⟨hC, hdisc⟩ | ⟨hA, hend, hslope⟩
  · have h4 : 0 ≤ 4 * C * (A - B * u + C * u ^ 2) := by
      have hid : 4 * C * (A - B * u + C * u ^ 2) =
          (2 * C * u - B) ^ 2 + (4 * A * C - B ^ 2) := by ring
      rw [hid]; positivity
    exact nonneg_of_mul_nonneg_right h4 (by linarith)
  · rcases le_or_gt 0 C with hC_nn | hC_neg
    · have hdiff : (A - B * H + C * H ^ 2) ≤ A - B * u + C * u ^ 2 := by
        have hid : (A - B * u + C * u ^ 2) - (A - B * H + C * H ^ 2) =
            (H - u) * (B - C * (H + u)) := by ring
        have h1 : 0 ≤ H - u := by linarith
        have h2 : C * (H + u) ≤ 2 * C * H := by nlinarith
        nlinarith
      linarith
    · have hmul : 0 ≤ H * (A - B * u + C * u ^ 2) := by
        have hid : H * (A - B * u + C * u ^ 2) =
            (H - u) * A + u * (A - B * H + C * H ^ 2) + (-C) * u * H * (H - u) := by ring
        rw [hid]
        have t1 : 0 ≤ (H - u) * A := mul_nonneg (by linarith) hA
        have t2 : 0 ≤ u * (A - B * H + C * H ^ 2) := mul_nonneg hu0 hend
        have t3 : 0 ≤ (-C) * u * H * (H - u) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hu0) (by linarith)) (by linarith)
        linarith
      exact nonneg_of_mul_nonneg_right hmul (by linarith)

private theorem trig_mid_rad_bounds {pVal aVal bVal sinHat cosHat : SInt}
    {g16 : Nat} {P A B : List SInt} {m : Nat}
    (hp1 : (evalHomog m T_GRID P).1 = g16)
    (ha1 : (evalHomog m T_GRID A).1 = g16)
    (hb1 : (evalHomog m T_GRID B).1 = g16)
    (hp2 : (evalHomog m T_GRID P).2 = pVal)
    (ha2 : (evalHomog m T_GRID A).2 = aVal)
    (hb2 : (evalHomog m T_GRID B).2 = bVal)
    (hsin : |(B_SER136 : ℝ) * Real.sin ((m : ℝ) / (T_GRID : ℝ)) - sinHat.toReal| ≤
      (ERR_TRIG136 : ℝ))
    (hcos : |(B_SER136 : ℝ) * Real.cos ((m : ℝ) / (T_GRID : ℝ)) - cosHat.toReal| ≤
      (ERR_TRIG136 : ℝ)) :
    let mid := sAdd (sAdd (sMulNat pVal B_SER136) (sMul aVal sinHat)) (sMul bVal cosHat)
    let rad := Nat.mul ERR_TRIG136 (Nat.add aVal.mag bVal.mag)
    let K : ℝ := ((g16 : ℝ) / (T_GRID : ℝ)) * (B_SER136 : ℝ)
    (sSub mid (sOfNat rad)).toReal ≤ K * evalTrigPoly P A B ((m : ℝ) / (T_GRID : ℝ)) ∧
    K * |evalTrigPoly P A B ((m : ℝ) / (T_GRID : ℝ))| ≤ (Nat.add mid.mag rad : ℝ) := by
  dsimp only
  have hg_ge1 : 1 ≤ T_GRID := by unfold T_GRID; omega
  have hg_pos : (0 : ℝ) < (T_GRID : ℝ) := by exact_mod_cast hg_ge1
  have hp_s := evalHomog_sound m T_GRID hg_ge1 P
  have ha_s := evalHomog_sound m T_GRID hg_ge1 A
  have hb_s := evalHomog_sound m T_GRID hg_ge1 B
  rw [hp1, hp2] at hp_s
  rw [ha1, ha2] at ha_s
  rw [hb1, hb2] at hb_s
  set t0 : ℝ := (m : ℝ) / (T_GRID : ℝ)
  set g15 : ℝ := (g16 : ℝ) / (T_GRID : ℝ)
  have hp_eq : pVal.toReal = g15 * evalPolyReal P t0 := by
    apply mul_left_cancel₀ hg_pos.ne'
    rw [hp_s]; dsimp [g15]; field_simp [hg_pos.ne']
  have ha_eq : aVal.toReal = g15 * evalPolyReal A t0 := by
    apply mul_left_cancel₀ hg_pos.ne'
    rw [ha_s]; dsimp [g15]; field_simp [hg_pos.ne']
  have hb_eq : bVal.toReal = g15 * evalPolyReal B t0 := by
    apply mul_left_cancel₀ hg_pos.ne'
    rw [hb_s]; dsimp [g15]; field_simp [hg_pos.ne']
  set mid := sAdd (sAdd (sMulNat pVal B_SER136) (sMul aVal sinHat)) (sMul bVal cosHat)
  have hmid_eq : mid.toReal =
      pVal.toReal * (B_SER136 : ℝ) + aVal.toReal * sinHat.toReal + bVal.toReal * cosHat.toReal := by
    dsimp [mid]; simp [sAdd_toReal, sMulNat_toReal, sMul_toReal]
  have hexact : (g15 * (B_SER136 : ℝ)) * evalTrigPoly P A B t0 =
      pVal.toReal * (B_SER136 : ℝ) +
        aVal.toReal * ((B_SER136 : ℝ) * Real.sin t0) +
        bVal.toReal * ((B_SER136 : ℝ) * Real.cos t0) := by
    unfold evalTrigPoly
    rw [hp_eq, ha_eq, hb_eq]
    ring
  have herr :
      |(g15 * (B_SER136 : ℝ)) * evalTrigPoly P A B t0 - mid.toReal| ≤
        (Nat.mul ERR_TRIG136 (Nat.add aVal.mag bVal.mag) : ℝ) := by
    have hdiff :
        (g15 * (B_SER136 : ℝ)) * evalTrigPoly P A B t0 - mid.toReal =
          aVal.toReal * ((B_SER136 : ℝ) * Real.sin t0 - sinHat.toReal) +
          bVal.toReal * ((B_SER136 : ℝ) * Real.cos t0 - cosHat.toReal) := by
      rw [hexact, hmid_eq]; ring
    rw [hdiff]
    calc |aVal.toReal * ((B_SER136 : ℝ) * Real.sin t0 - sinHat.toReal) +
            bVal.toReal * ((B_SER136 : ℝ) * Real.cos t0 - cosHat.toReal)|
      _ ≤ |aVal.toReal * ((B_SER136 : ℝ) * Real.sin t0 - sinHat.toReal)| +
          |bVal.toReal * ((B_SER136 : ℝ) * Real.cos t0 - cosHat.toReal)| := abs_add_le _ _
      _ = (aVal.mag : ℝ) * |(B_SER136 : ℝ) * Real.sin t0 - sinHat.toReal| +
          (bVal.mag : ℝ) * |(B_SER136 : ℝ) * Real.cos t0 - cosHat.toReal| := by
          rw [abs_mul, abs_mul, abs_sInt_toReal, abs_sInt_toReal]
      _ ≤ (aVal.mag : ℝ) * (ERR_TRIG136 : ℝ) + (bVal.mag : ℝ) * (ERR_TRIG136 : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hsin (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_left hcos (Nat.cast_nonneg _))
      _ = (Nat.mul ERR_TRIG136 (Nat.add aVal.mag bVal.mag) : ℝ) := by
          simp only [nat_mul_def, nat_add_def, Nat.cast_mul, Nat.cast_add]; ring
  have hg15_nn : 0 ≤ g15 * (B_SER136 : ℝ) := by dsimp [g15]; positivity
  refine ⟨?_, ?_⟩
  · rw [sSub_toReal, sOfNat_toReal]
    linarith [(abs_le.mp herr).1]
  · have habs_k : (g15 * (B_SER136 : ℝ)) * |evalTrigPoly P A B t0| =
        |(g15 * (B_SER136 : ℝ)) * evalTrigPoly P A B t0| := by
      rw [abs_mul, abs_of_nonneg hg15_nn]
    rw [habs_k]
    have htri :
        |(g15 * (B_SER136 : ℝ)) * evalTrigPoly P A B t0| ≤
          |mid.toReal| + |(g15 * (B_SER136 : ℝ)) * evalTrigPoly P A B t0 - mid.toReal| := by
      have hid : (g15 * (B_SER136 : ℝ)) * evalTrigPoly P A B t0 =
          mid.toReal + ((g15 * (B_SER136 : ℝ)) * evalTrigPoly P A B t0 - mid.toReal) := by ring
      conv_lhs => rw [hid]
      exact abs_add_le _ _
    rw [abs_sInt_toReal] at htri
    simp only [nat_mul_def, nat_add_def, Nat.cast_add] at herr ⊢
    linarith

theorem checkStepPrecomp17D_sound {p : CertParams17D} {nLo hn : Nat}
    (hstep : checkStepPrecomp17D (mkPrecomp17D p) nLo hn = true) :
    ∀ {t : ℝ}, (nLo : ℝ) / (T_GRID : ℝ) ≤ t →
      t ≤ ((Nat.add nLo (Nat.mul 2 hn) : Nat) : ℝ) / (T_GRID : ℝ) →
      0 ≤ evalTrigPoly (mkP0 p) (mkA0 p) (mkB0 p) t := by
  intro t ht_lo ht_hi
  set pc := mkPrecomp17D p
  unfold checkStepPrecomp17D at hstep
  dsimp only at hstep
  set m := Nat.add nLo hn
  set mHi := Nat.add nLo (Nat.mul 2 hn)
  by_cases hdom' : (Nat.ble 1 hn && Nat.ble T_GRID nLo && Nat.ble mHi (Nat.mul 40 T_GRID)) = true
  · simp only [hdom', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
    simp only [Bool.and_eq_true, Nat.ble_eq, nat_mul_def] at hdom'
    rcases hdom' with ⟨⟨hhn1, hnLo⟩, hmHi40⟩
    set p0 := evalHomog m T_GRID pc.P0
    set a0 := evalHomog m T_GRID pc.A0
    set b0 := evalHomog m T_GRID pc.B0
    set p1 := evalHomog m T_GRID pc.P1
    set a1 := evalHomog m T_GRID pc.A1
    set b1 := evalHomog m T_GRID pc.B1
    set p2 := evalHomog m T_GRID pc.P2
    set a2 := evalHomog m T_GRID pc.A2
    set b2 := evalHomog m T_GRID pc.B2
    set p3 := evalHomogAbs mHi T_GRID pc.P3
    set a3 := evalHomogAbs mHi T_GRID pc.A3
    set b3 := evalHomogAbs mHi T_GRID pc.B3
    set scalesOk :=
      (Nat.beq p0.1 pc.g16 && Nat.beq a0.1 pc.g16 && Nat.beq b0.1 pc.g16 &&
       Nat.beq p1.1 pc.g16 && Nat.beq a1.1 pc.g16 && Nat.beq b1.1 pc.g16 &&
       Nat.beq p2.1 pc.g16 && Nat.beq a2.1 pc.g16 && Nat.beq b2.1 pc.g16 &&
       Nat.beq p3.1 pc.g16 && Nat.beq a3.1 pc.g16 && Nat.beq b3.1 pc.g16)
    by_cases hsc : scalesOk = true
    · simp only [hsc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      dsimp only [scalesOk] at hsc
      simp only [Bool.and_eq_true, nat_beq_def, beq_iff_eq] at hsc
      rcases hsc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0_1, ha0_1⟩, hb0_1⟩, hp1_1⟩, ha1_1⟩, hb1_1⟩,
        hp2_1⟩, ha2_1⟩, hb2_1⟩, hp3_1⟩, ha3_1⟩, hb3_1⟩
      have hm40 : m ≤ 40 * T_GRID := by dsimp [m, mHi] at *; omega
      have hsc_bnd := evalSinCos136_sound hm40
      have hev_eq : pc.ev1 = omEvenDensFrom 1 0 37 ∧ pc.od1 = omOddDensFrom 1 0 37 ∧
          pc.ev3 = omEvenDensFrom 3 0 37 ∧ pc.od3 = omOddDensFrom 3 0 37 :=
        ⟨rfl, rfl, rfl, rfl⟩
      rcases hev_eq with ⟨hev1, hod1, hev3, hod3⟩
      rw [← hev1, ← hod1, ← hev3, ← hod3] at hsc_bnd
      set sc := evalSinCos136 pc.ev1 pc.od1 pc.ev3 pc.od3 m
      have hb0_mr := trig_mid_rad_bounds hp0_1 ha0_1 hb0_1 rfl rfl rfl hsc_bnd.1 hsc_bnd.2
      have hb1_mr := trig_mid_rad_bounds hp1_1 ha1_1 hb1_1 rfl rfl rfl hsc_bnd.1 hsc_bnd.2
      have hb2_mr := trig_mid_rad_bounds hp2_1 ha2_1 hb2_1 rfl rfl rfl hsc_bnd.1 hsc_bnd.2
      set mid0 := sAdd (sAdd (sMulNat p0.2 B_SER136) (sMul a0.2 sc.1)) (sMul b0.2 sc.2)
      set rad0 := Nat.mul ERR_TRIG136 (Nat.add a0.2.mag b0.2.mag)
      set aLo := sSub mid0 (sOfNat rad0)
      set mid1 := sAdd (sAdd (sMulNat p1.2 B_SER136) (sMul a1.2 sc.1)) (sMul b1.2 sc.2)
      set rad1 := Nat.mul ERR_TRIG136 (Nat.add a1.2.mag b1.2.mag)
      set bHi := Nat.add mid1.mag rad1
      set mid2 := sAdd (sAdd (sMulNat p2.2 B_SER136) (sMul a2.2 sc.1)) (sMul b2.2 sc.2)
      set rad2 := Nat.mul ERR_TRIG136 (Nat.add a2.2.mag b2.2.mag)
      set f2Lo := sSub mid2 (sOfNat rad2)
      set m3Grid := Nat.add (Nat.add p3.2 a3.2) b3.2
      set g2 := Nat.mul T_GRID T_GRID
      set g3 := Nat.mul g2 T_GRID
      set A := sMulNat aLo (Nat.mul 6 g3)
      set B := Nat.mul (Nat.mul 6 g2) bHi
      set C := sSub (sMulNat f2Lo (Nat.mul 3 T_GRID))
        (sOfNat (Nat.mul (Nat.mul B_SER136 m3Grid) hn))
      have hcond_real :
          (0 < C.toReal ∧ 0 ≤ 4 * A.toReal * C.toReal - (B : ℝ) ^ 2) ∨
          (0 ≤ A.toReal ∧ 0 ≤ A.toReal - (B : ℝ) * (hn : ℝ) + C.toReal * (hn : ℝ) ^ 2 ∧
            2 * C.toReal * (hn : ℝ) ≤ (B : ℝ)) := by
        rw [Bool.or_eq_true] at hstep
        rcases hstep with hdisc | hend
        · left
          rw [Bool.and_eq_true] at hdisc
          have hC := sLt_sound hdisc.1
          rw [sZero_toReal] at hC
          have hd := sGeNat_sound hdisc.2
          simp only [sSub_toReal, sMul_toReal, sMulNat_toReal, sOfNat_toReal,
            nat_mul_def, Nat.cast_mul, Nat.cast_zero, Nat.cast_ofNat] at hd
          exact ⟨hC, by linarith⟩
        · right
          simp only [Bool.and_eq_true] at hend
          rcases hend with ⟨⟨hA, hendV⟩, hsl⟩
          have hAr := sGeNat_sound hA
          have hendVr := sGeNat_sound hendV
          have hslr := sLe_sound hsl
          simp only [sAdd_toReal, sSub_toReal, sMulNat_toReal, sOfNat_toReal,
            nat_mul_def, Nat.cast_mul, Nat.cast_zero, Nat.cast_ofNat] at hAr hendVr hslr
          exact ⟨hAr, by linarith, by linarith⟩
      have hg_ge1 : 1 ≤ T_GRID := by unfold T_GRID; omega
      have hg_pos : (0 : ℝ) < (T_GRID : ℝ) := by exact_mod_cast hg_ge1
      have hg16_pos : (0 : ℝ) < (pc.g16 : ℝ) := by
        dsimp [pc, mkPrecomp17D]; rw [powNat_eq_pow]; push_cast; positivity
      set g15 : ℝ := (pc.g16 : ℝ) / (T_GRID : ℝ)
      have hg15_pos : 0 < g15 := div_pos hg16_pos hg_pos
      have hbSer_pos : (0 : ℝ) < (B_SER136 : ℝ) := by
        unfold B_SER136; rw [powNat_eq_pow]; push_cast; positivity
      set K : ℝ := g15 * (B_SER136 : ℝ)
      have hK_pos : 0 < K := mul_pos hg15_pos hbSer_pos
      set t0 : ℝ := (m : ℝ) / (T_GRID : ℝ)
      set v : ℝ := t - t0
      set u : ℝ := (T_GRID : ℝ) * |v|
      have hu_nn : 0 ≤ u := mul_nonneg hg_pos.le (abs_nonneg v)
      have hv_le : |v| ≤ (hn : ℝ) / (T_GRID : ℝ) := by
        have hlo' : (nLo : ℝ) / (T_GRID : ℝ) ≤ t := ht_lo
        have hhi' : t ≤ ((nLo : ℝ) + 2 * (hn : ℝ)) / (T_GRID : ℝ) := by
          dsimp [mHi] at ht_hi
          simpa [nat_add_def, nat_mul_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using ht_hi
        have hm' : ((m : Nat) : ℝ) / (T_GRID : ℝ) = ((nLo : ℝ) + (hn : ℝ)) / (T_GRID : ℝ) := by
          change ((nLo + hn : Nat) : ℝ) / (T_GRID : ℝ) = _; simp
        dsimp [v, t0]
        rw [hm', abs_le]
        constructor
        · rw [le_sub_iff_add_le]; ring_nf at hlo' ⊢; linarith
        · rw [sub_le_iff_le_add]; ring_nf at hhi' ⊢; linarith
      have hu_le : u ≤ (hn : ℝ) := by
        dsimp [u]
        have := (le_div_iff₀ hg_pos).mp hv_le
        linarith
      -- Bound |F'''(x)| on [min t0 t, max t0 t]
      have hm3_ub : ∀ x ∈ Set.Icc (min t0 (t0 + v)) (max t0 (t0 + v)),
          |trigChain pc.P0 pc.A0 pc.B0 3 x| ≤ (m3Grid : ℝ) / g15 := by
        intro x hx
        have ht0_plus : t0 + v = t := by dsimp [v]; ring
        rw [ht0_plus] at hx
        have hx0 : 0 ≤ x := by
          have ht0_nn : 0 ≤ t0 := div_nonneg (Nat.cast_nonneg m) hg_pos.le
          have ht_nn : 0 ≤ t := le_trans (div_nonneg (Nat.cast_nonneg nLo) hg_pos.le) ht_lo
          exact le_trans (le_min ht0_nn ht_nn) hx.1
        have hx_hi : x ≤ (mHi : ℝ) / (T_GRID : ℝ) := by
          have ht0_hi : t0 ≤ (mHi : ℝ) / (T_GRID : ℝ) := by
            dsimp [t0]
            apply div_le_div_of_nonneg_right _ hg_pos.le
            have hm_le : m ≤ mHi := by
              change nLo + hn ≤ nLo + 2 * hn; omega
            exact_mod_cast hm_le
          exact le_trans hx.2 (max_le ht0_hi ht_hi)
        have hp3_s := evalHomogAbs_sound mHi T_GRID hg_ge1 hx0 hx_hi pc.P3
        have ha3_s := evalHomogAbs_sound mHi T_GRID hg_ge1 hx0 hx_hi pc.A3
        have hb3_s := evalHomogAbs_sound mHi T_GRID hg_ge1 hx0 hx_hi pc.B3
        rw [hp3_1] at hp3_s
        rw [ha3_1] at ha3_s
        rw [hb3_1] at hb3_s
        have hch3 : trigChain pc.P0 pc.A0 pc.B0 3 x = evalTrigPoly pc.P3 pc.A3 pc.B3 x := rfl
        rw [hch3]
        unfold evalTrigPoly
        have htri3 :
            |evalPolyReal pc.P3 x + evalPolyReal pc.A3 x * Real.sin x +
                evalPolyReal pc.B3 x * Real.cos x| ≤
              |evalPolyReal pc.P3 x| + |evalPolyReal pc.A3 x| + |evalPolyReal pc.B3 x| := by
          have hs1 : |evalPolyReal pc.A3 x * Real.sin x| ≤ |evalPolyReal pc.A3 x| := by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one x)
          have hc1 : |evalPolyReal pc.B3 x * Real.cos x| ≤ |evalPolyReal pc.B3 x| := by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one x)
          calc |evalPolyReal pc.P3 x + evalPolyReal pc.A3 x * Real.sin x +
                  evalPolyReal pc.B3 x * Real.cos x|
            _ ≤ |evalPolyReal pc.P3 x + evalPolyReal pc.A3 x * Real.sin x| +
                |evalPolyReal pc.B3 x * Real.cos x| := abs_add_le _ _
            _ ≤ |evalPolyReal pc.P3 x| + |evalPolyReal pc.A3 x * Real.sin x| +
                |evalPolyReal pc.B3 x * Real.cos x| := by
                gcongr; exact abs_add_le _ _
            _ ≤ |evalPolyReal pc.P3 x| + |evalPolyReal pc.A3 x| + |evalPolyReal pc.B3 x| := by
                linarith
        rw [le_div_iff₀ hg15_pos]
        have hsum3 :
            g15 * (|evalPolyReal pc.P3 x| + |evalPolyReal pc.A3 x| + |evalPolyReal pc.B3 x|) ≤
              (m3Grid : ℝ) := by
          dsimp [g15, m3Grid]
          simp only [Nat.cast_add]
          have h1 : ((pc.g16 : ℝ) / (T_GRID : ℝ)) * |evalPolyReal pc.P3 x| ≤ (p3.2 : ℝ) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hg_pos]; linarith
          have h2 : ((pc.g16 : ℝ) / (T_GRID : ℝ)) * |evalPolyReal pc.A3 x| ≤ (a3.2 : ℝ) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hg_pos]; linarith
          have h3 : ((pc.g16 : ℝ) / (T_GRID : ℝ)) * |evalPolyReal pc.B3 x| ≤ (b3.2 : ℝ) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hg_pos]; linarith
          linarith
        linarith [mul_le_mul_of_nonneg_left htri3 hg15_pos.le, hsum3]
      have hrem3 := abs_taylorRem_le 3 (hasDerivAt_trigChain pc.P0 pc.A0 pc.B0)
        (x₀ := t0) (v := v) (M := (m3Grid : ℝ) / g15) (by positivity) hm3_ub
      unfold taylorRem at hrem3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, pow_one, Nat.factorial, Nat.cast_one, Nat.cast_mul] at hrem3
      have ht0v : t0 + v = t := by dsimp [v]; ring
      rw [ht0v] at hrem3
      have hch0 : trigChain pc.P0 pc.A0 pc.B0 0 t = evalTrigPoly pc.P0 pc.A0 pc.B0 t := rfl
      have hch0_t0 : trigChain pc.P0 pc.A0 pc.B0 0 t0 = evalTrigPoly pc.P0 pc.A0 pc.B0 t0 := rfl
      have hch1_t0 : trigChain pc.P0 pc.A0 pc.B0 1 t0 = evalTrigPoly pc.P1 pc.A1 pc.B1 t0 := rfl
      have hch2_t0 : trigChain pc.P0 pc.A0 pc.B0 2 t0 = evalTrigPoly pc.P2 pc.A2 pc.B2 t0 := rfl
      rw [hch0, hch0_t0, hch1_t0, hch2_t0] at hrem3
      have htay_lo := (abs_le.mp hrem3).1
      -- Connect quadratic lower bound A - B * u + C * u^2 to 6 * G^3 * K * F(t)
      have hq_nn := quadratic_nonneg_on_interval hu_nn hu_le
        (by exact_mod_cast hhn1 : (1 : ℝ) ≤ (hn : ℝ)) hcond_real
      have hA_eq : A.toReal = 6 * (T_GRID : ℝ) ^ 3 * aLo.toReal := by
        dsimp [A, g3, g2]; simp only [sMulNat_toReal, Nat.cast_mul, Nat.cast_ofNat]; ring
      have hB_eq : (B : ℝ) = 6 * (T_GRID : ℝ) ^ 2 * (bHi : ℝ) := by
        dsimp [B, g2]; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
      have hC_eq : C.toReal = 3 * (T_GRID : ℝ) * f2Lo.toReal -
          (B_SER136 : ℝ) * (m3Grid : ℝ) * (hn : ℝ) := by
        dsimp [C]; simp only [sSub_toReal, sMulNat_toReal, sOfNat_toReal,
          Nat.cast_mul, Nat.cast_ofNat]; ring
      have hlin_abs : -(|evalTrigPoly pc.P1 pc.A1 pc.B1 t0| * |v|) ≤
          evalTrigPoly pc.P1 pc.A1 pc.B1 t0 * v := by
        rw [← abs_mul]; exact neg_abs_le _
      have hv3_le : |v| ^ 3 ≤ ((hn : ℝ) / (T_GRID : ℝ)) * v ^ 2 := by
        have hv3 : |v| ^ 3 = |v| * v ^ 2 := by
          calc |v| ^ 3 = |v| * |v| ^ 2 := by ring
            _ = |v| * v ^ 2 := by rw [sq_abs]
        rw [hv3]
        exact mul_le_mul_of_nonneg_right hv_le (sq_nonneg v)
      have hu_v : u = (T_GRID : ℝ) * |v| := rfl
      have hu2_v : u ^ 2 = (T_GRID : ℝ) ^ 2 * v ^ 2 := by
        dsimp [u]; rw [mul_pow, sq_abs]
      have hscale_pos : 0 < 6 * (T_GRID : ℝ) ^ 3 * K := by positivity
      have hmain_ineq :
          A.toReal - (B : ℝ) * u + C.toReal * u ^ 2 ≤
            6 * (T_GRID : ℝ) ^ 3 * K * evalTrigPoly pc.P0 pc.A0 pc.B0 t := by
        have h0_le : 6 * (T_GRID : ℝ) ^ 3 * aLo.toReal ≤
            6 * (T_GRID : ℝ) ^ 3 * (K * evalTrigPoly pc.P0 pc.A0 pc.B0 t0) :=
          mul_le_mul_of_nonneg_left hb0_mr.1 (by positivity)
        have h1_le : 6 * (T_GRID : ℝ) ^ 3 * (K * |evalTrigPoly pc.P1 pc.A1 pc.B1 t0| * |v|) ≤
            6 * (T_GRID : ℝ) ^ 2 * (bHi : ℝ) * u := by
          rw [hu_v]
          have : 6 * (T_GRID : ℝ) ^ 2 * (bHi : ℝ) * ((T_GRID : ℝ) * |v|) =
              6 * (T_GRID : ℝ) ^ 3 * ((bHi : ℝ) * |v|) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hb1_mr.2 (abs_nonneg v)) (by positivity)
        have h2_le : 3 * (T_GRID : ℝ) * f2Lo.toReal * u ^ 2 ≤
            6 * (T_GRID : ℝ) ^ 3 * (K * (evalTrigPoly pc.P2 pc.A2 pc.B2 t0 * v ^ 2 / 2)) := by
          rw [hu2_v]
          have : 6 * (T_GRID : ℝ) ^ 3 * (K * (evalTrigPoly pc.P2 pc.A2 pc.B2 t0 * v ^ 2 / 2)) =
              3 * (T_GRID : ℝ) * (T_GRID : ℝ) ^ 2 * v ^ 2 * (K * evalTrigPoly pc.P2 pc.A2 pc.B2 t0) := by
            ring
          rw [this]
          have hlhs : 3 * (T_GRID : ℝ) * f2Lo.toReal * ((T_GRID : ℝ) ^ 2 * v ^ 2) =
              3 * (T_GRID : ℝ) * (T_GRID : ℝ) ^ 2 * v ^ 2 * f2Lo.toReal := by ring
          rw [hlhs]
          exact mul_le_mul_of_nonneg_left hb2_mr.1 (by positivity)
        have h3_le :
            6 * (T_GRID : ℝ) ^ 3 * (K * (((m3Grid : ℝ) / g15) * |v| ^ 3 / 6)) ≤
              (B_SER136 : ℝ) * (m3Grid : ℝ) * (hn : ℝ) * u ^ 2 := by
          have hk_div : K * (((m3Grid : ℝ) / g15) * |v| ^ 3 / 6) =
              (B_SER136 : ℝ) * (m3Grid : ℝ) * |v| ^ 3 / 6 := by
            dsimp [K]; field_simp [hg15_pos.ne']
          rw [hk_div, hu2_v]
          have hmul3 := mul_le_mul_of_nonneg_left hv3_le
            (show 0 ≤ (T_GRID : ℝ) ^ 3 * (B_SER136 : ℝ) * (m3Grid : ℝ) by positivity)
          have hl : 6 * (T_GRID : ℝ) ^ 3 * ((B_SER136 : ℝ) * (m3Grid : ℝ) * |v| ^ 3 / 6) =
              (T_GRID : ℝ) ^ 3 * (B_SER136 : ℝ) * (m3Grid : ℝ) * |v| ^ 3 := by ring
          have hr : (T_GRID : ℝ) ^ 3 * (B_SER136 : ℝ) * (m3Grid : ℝ) *
              (((hn : ℝ) / (T_GRID : ℝ)) * v ^ 2) =
              (B_SER136 : ℝ) * (m3Grid : ℝ) * (hn : ℝ) * ((T_GRID : ℝ) ^ 2 * v ^ 2) := by
            field_simp [hg_pos.ne']
          linarith
        have hlin_scaled :
            6 * (T_GRID : ℝ) ^ 3 * (K * (-(|evalTrigPoly pc.P1 pc.A1 pc.B1 t0| * |v|))) ≤
              6 * (T_GRID : ℝ) ^ 3 * (K * (evalTrigPoly pc.P1 pc.A1 pc.B1 t0 * v)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlin_abs hK_pos.le) (by positivity)
        have htay_scaled :
            6 * (T_GRID : ℝ) ^ 3 * (K *
              (evalTrigPoly pc.P0 pc.A0 pc.B0 t0 +
                evalTrigPoly pc.P1 pc.A1 pc.B1 t0 * v +
                evalTrigPoly pc.P2 pc.A2 pc.B2 t0 * v ^ 2 / 2 -
                ((m3Grid : ℝ) / g15) * |v| ^ 3 / 6)) ≤
            6 * (T_GRID : ℝ) ^ 3 * (K * evalTrigPoly pc.P0 pc.A0 pc.B0 t) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ hK_pos.le
          linarith
        rw [hA_eq, hB_eq, hC_eq]
        linarith
      have hprod_nn : 0 ≤ (6 * (T_GRID : ℝ) ^ 3 * K) * evalTrigPoly pc.P0 pc.A0 pc.B0 t := by
        linarith
      exact nonneg_of_mul_nonneg_right hprod_nn hscale_pos
    · have hsc_f : scalesOk = false := Bool.eq_false_iff.mpr hsc
      rw [hsc_f] at hstep
      exact Bool.noConfusion hstep
  · have hdom_f : (Nat.ble 1 hn && Nat.ble T_GRID nLo && Nat.ble mHi (Nat.mul 40 T_GRID)) = false :=
      Bool.eq_false_iff.mpr hdom'
    dsimp only [mHi] at hdom_f
    rw [hdom_f] at hstep
    exact Bool.noConfusion hstep

private theorem checkStepsLoop17D_sound {p : CertParams17D} {endN : Nat} :
    ∀ (steps : List (Nat × Nat)) (curN : Nat),
      checkStepsLoop17D (mkPrecomp17D p) endN curN steps = true →
      ∀ {t : ℝ}, (curN : ℝ) / (T_GRID : ℝ) ≤ t → t < (endN : ℝ) / (T_GRID : ℝ) →
        0 ≤ evalTrigPoly (mkP0 p) (mkA0 p) (mkB0 p) t
  | [], curN, hloop, t, hlo, hhi => by
    unfold checkStepsLoop17D at hloop
    rw [Nat.ble_eq] at hloop
    have hge : (endN : ℝ) / (T_GRID : ℝ) ≤ (curN : ℝ) / (T_GRID : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by unfold T_GRID; positivity)
      exact_mod_cast hloop
    linarith
  | step :: rest, curN, hloop, t, hlo, hhi => by
    unfold checkStepsLoop17D at hloop
    simp only [Bool.and_eq_true, Nat.ble_eq] at hloop
    rcases hloop with ⟨⟨hle_cur, hstep⟩, hrest⟩
    set nextN := Nat.add step.1 (Nat.mul 2 step.2)
    rcases le_or_gt t ((nextN : ℝ) / (T_GRID : ℝ)) with ht_mid | ht_mid
    · have hstep_lo : (step.1 : ℝ) / (T_GRID : ℝ) ≤ t := by
        refine le_trans ?_ hlo
        apply div_le_div_of_nonneg_right _ (by unfold T_GRID; positivity)
        exact_mod_cast hle_cur
      exact checkStepPrecomp17D_sound hstep hstep_lo ht_mid
    · exact checkStepsLoop17D_sound rest nextN hrest ht_mid.le hhi

theorem checkSteps17D_sound {p : CertParams17D} {steps : List (Nat × Nat)}
    (hok : checkSteps17D p steps T_GRID (Nat.mul 40 T_GRID) = true) :
    ∀ {t : ℝ}, 1 ≤ t → t < 40 → 0 ≤ certDualProfile17D p t := by
  unfold checkSteps17D at hok
  simp only [Bool.and_eq_true] at hok
  have hloop := hok.2
  intro t ht1 ht40
  have hg_pos : (0 : ℝ) < (T_GRID : ℝ) := by unfold T_GRID; positivity
  have hlo : (T_GRID : ℝ) / (T_GRID : ℝ) ≤ t := by
    rwa [div_self hg_pos.ne']
  have hhi : t < ((Nat.mul 40 T_GRID : Nat) : ℝ) / (T_GRID : ℝ) := by
    simp only [nat_mul_def, Nat.cast_mul, Nat.cast_ofNat]
    rwa [mul_div_cancel_right₀ _ hg_pos.ne']
  have htrig := checkStepsLoop17D_sound steps T_GRID hloop hlo hhi
  have ht_pos : 0 < t := by linarith
  have hmul_eq := mul_pow15_certDualProfile17D_eq (p := p) ht_pos.ne'
  rw [← hmul_eq] at htrig
  have hw_pos : (0 : ℝ) < (W_DEN : ℝ) * t ^ 15 := by
    have : (0 : ℝ) < (W_DEN : ℝ) := by unfold W_DEN; positivity
    positivity
  exact nonneg_of_mul_nonneg_right htrig hw_pos

end

end TruthMines.Results.UnitDistanceDensity17D
