import TruthMines.UnitDistanceDensity24D.Spherical24DProfile
import TruthMines.UnitDistanceDensity24D.IntervalChecker
import TruthMines.Core.TrigHornerSoundness

/-!
# Certified Soundness of Fixed-Point Positive-Horner Bessel Series Evaluators in `ℝ⁶`

Establishes pure-kernel real error bounds at scale `B_EVAL = 2^31` for the small-argument
(`0 ≤ y < 40`, `z = y² / 4 < 400`) positive 14-step nested-ratio Horner series (`evalPosHorner` at
internal scale `B_SER = 2^60`) for `J₀`, `Ω₄`, and `Ω₆`, matching the 30-term alternating power
series (`M = 30`) within `≤ 2` ULPs.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity24D

open TruthMines.UnitDistanceDensity4D
open TruthMines.KernelFixedPoint

noncomputable section

/-- Exact real nested-ratio Horner polynomial `1 + (ζ / d₀) (1 + (ζ / d₁) (⋯))`. -/
def realPosHorner (ζ : ℝ) : List Nat → ℝ
  | [] => 1
  | d :: ds => 1 + (ζ / (d : ℝ)) * realPosHorner ζ ds

/-- Upper bound on `B_SER * realPosHorner ζ ds - evalPosHorner w ds` for `0 ≤ ζ ≤ 160000`
and `0 ≤ B_SER * ζ - w ≤ 810`. -/
def errPosHorner : List Nat → ℝ
  | [] => 0
  | d :: ds => 1 + (810 / (d : ℝ)) * realPosHorner 160000 ds + (160000 / (d : ℝ)) * errPosHorner ds

/-- Fast pure-`Nat` ceiling envelope on `realPosHorner 160000 ds`. -/
def rphUbNat : List Nat → Nat
  | [] => 1
  | d :: ds => Nat.add 1 (cdivNat (Nat.mul 160000 (rphUbNat ds)) d)

/-- Fast pure-`Nat` ceiling envelope on `errPosHorner ds`. -/
def errUbNat : List Nat → Nat
  | [] => 0
  | d :: ds =>
    Nat.add 1 (cdivNat (Nat.add (Nat.mul 810 (rphUbNat ds)) (Nat.mul 160000 (errUbNat ds))) d)

/-- Fast pure-`Bool` positivity check `∀ d ∈ ds, 1 ≤ d`. -/
def allGeOne : List Nat → Bool
  | [] => true
  | d :: ds => Nat.ble 1 d && allGeOne ds

private theorem allGeOne_sound : ∀ {ds : List Nat}, allGeOne ds = true → ∀ d ∈ ds, 1 ≤ d
  | [], _, _, hm => by simp at hm
  | d :: ds, h, x, hm => by
    unfold allGeOne at h
    rw [Bool.and_eq_true, Nat.ble_eq] at h
    rcases List.mem_cons.mp hm with rfl | hrest
    · exact h.1
    · exact allGeOne_sound h.2 x hrest

theorem realPosHorner_nonneg {ζ : ℝ} (hζ : 0 ≤ ζ) : ∀ ds : List Nat, 0 ≤ realPosHorner ζ ds
  | [] => by simp [realPosHorner]
  | d :: ds => by
    simp only [realPosHorner]
    exact add_nonneg zero_le_one (mul_nonneg (div_nonneg hζ (Nat.cast_nonneg d))
      (realPosHorner_nonneg hζ ds))

theorem errPosHorner_nonneg : ∀ ds : List Nat, 0 ≤ errPosHorner ds
  | [] => by simp [errPosHorner]
  | d :: ds => by
    simp only [errPosHorner]
    have h1 : 0 ≤ realPosHorner 160000 ds := realPosHorner_nonneg (by norm_num) ds
    have h2 : 0 ≤ errPosHorner ds := errPosHorner_nonneg ds
    positivity

private theorem realPosHorner_le_rphUbNat :
    ∀ ds : List Nat, (∀ d ∈ ds, 1 ≤ d) → realPosHorner 160000 ds ≤ (rphUbNat ds : ℝ)
  | [], _ => by simp [realPosHorner, rphUbNat]
  | d :: ds, hds => by
    have hd1 : 1 ≤ d := hds d (by simp)
    have ih := realPosHorner_le_rphUbNat ds (fun d' hd' => hds d' (List.mem_cons_of_mem d hd'))
    simp only [realPosHorner, rphUbNat, nat_add_def, nat_mul_def, Nat.cast_add, Nat.cast_one]
    refine add_le_add le_rfl ?_
    calc (160000 / (d : ℝ)) * realPosHorner 160000 ds
      _ ≤ (160000 / (d : ℝ)) * (rphUbNat ds : ℝ) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((160000 * rphUbNat ds : Nat) : ℝ) / (d : ℝ) := by push_cast; ring
      _ ≤ (cdivNat (160000 * rphUbNat ds) d : ℝ) := div_le_cdivNat _ d hd1

private theorem errPosHorner_le_errUbNat :
    ∀ ds : List Nat, (∀ d ∈ ds, 1 ≤ d) → errPosHorner ds ≤ (errUbNat ds : ℝ)
  | [], _ => by simp [errPosHorner, errUbNat]
  | d :: ds, hds => by
    have hd1 : 1 ≤ d := hds d (by simp)
    have hrest : ∀ d' ∈ ds, 1 ≤ d' := fun d' hd' => hds d' (List.mem_cons_of_mem d hd')
    have hrph := realPosHorner_le_rphUbNat ds hrest
    have ih := errPosHorner_le_errUbNat ds hrest
    simp only [errPosHorner, errUbNat, nat_add_def, nat_mul_def, Nat.cast_add, Nat.cast_one]
    have h1 : (810 / (d : ℝ)) * realPosHorner 160000 ds ≤ (810 * (rphUbNat ds : ℝ)) / (d : ℝ) := by
      calc (810 / (d : ℝ)) * realPosHorner 160000 ds
        _ ≤ (810 / (d : ℝ)) * (rphUbNat ds : ℝ) := mul_le_mul_of_nonneg_left hrph (by positivity)
        _ = (810 * (rphUbNat ds : ℝ)) / (d : ℝ) := by ring
    have h2 : (160000 / (d : ℝ)) * errPosHorner ds ≤ (160000 * (errUbNat ds : ℝ)) / (d : ℝ) := by
      calc (160000 / (d : ℝ)) * errPosHorner ds
        _ ≤ (160000 / (d : ℝ)) * (errUbNat ds : ℝ) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (160000 * (errUbNat ds : ℝ)) / (d : ℝ) := by ring
    have h3 : (810 * (rphUbNat ds : ℝ)) / (d : ℝ) + (160000 * (errUbNat ds : ℝ)) / (d : ℝ) ≤
        (cdivNat (810 * rphUbNat ds + 160000 * errUbNat ds) d : ℝ) := by
      rw [← add_div]
      have hcast : 810 * (rphUbNat ds : ℝ) + 160000 * (errUbNat ds : ℝ) =
          ((810 * rphUbNat ds + 160000 * errUbNat ds : Nat) : ℝ) := by push_cast; ring
      rw [hcast]
      exact div_le_cdivNat _ d hd1
    linarith

theorem realPosHorner_mono {ζ₁ ζ₂ : ℝ} (h0 : 0 ≤ ζ₁) (h12 : ζ₁ ≤ ζ₂) :
    ∀ ds : List Nat, realPosHorner ζ₁ ds ≤ realPosHorner ζ₂ ds
  | [] => le_rfl
  | d :: ds => by
    simp only [realPosHorner]
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    refine add_le_add le_rfl ?_
    exact mul_le_mul (div_le_div_of_nonneg_right h12 hd_nn)
      (realPosHorner_mono h0 h12 ds)
      (realPosHorner_nonneg h0 ds)
      (div_nonneg (h0.trans h12) hd_nn)

theorem evalPosHorner_sound {w : Nat} {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ 160000)
    (hw_hi : (w : ℝ) ≤ (B_SER : ℝ) * ζ) (hw_lo : (B_SER : ℝ) * ζ - (w : ℝ) ≤ 810) :
    ∀ ds : List Nat, (∀ d ∈ ds, 1 ≤ d) →
      (evalPosHorner w ds : ℝ) ≤ (B_SER : ℝ) * realPosHorner ζ ds ∧
      (B_SER : ℝ) * realPosHorner ζ ds - (evalPosHorner w ds : ℝ) ≤ errPosHorner ds
  | [], _ => by
    simp [evalPosHorner, realPosHorner, errPosHorner]
  | d :: ds, hds => by
    have hd1 : 1 ≤ d := hds d (by simp)
    have hds_rest : ∀ d' ∈ ds, 1 ≤ d' := fun d' hd' => hds d' (List.mem_cons_of_mem d hd')
    rcases evalPosHorner_sound hζ0 hζ hw_hi hw_lo ds hds_rest with ⟨hacc_hi, hacc_lo⟩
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
    have hR_le : realPosHorner ζ ds ≤ realPosHorner 160000 ds := realPosHorner_mono hζ0 hζ ds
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
    have hprod_lo :
        ((B_SER : ℝ) * ζ) * ((B_SER : ℝ) * realPosHorner ζ ds) - (w : ℝ) * (acc : ℝ) ≤
          810 * ((B_SER : ℝ) * realPosHorner 160000 ds) +
            ((B_SER : ℝ) * 160000) * errPosHorner ds := by
      have hid :
          ((B_SER : ℝ) * ζ) * ((B_SER : ℝ) * realPosHorner ζ ds) - (w : ℝ) * (acc : ℝ) =
            ((B_SER : ℝ) * ζ - (w : ℝ)) * ((B_SER : ℝ) * realPosHorner ζ ds) +
              (w : ℝ) * ((B_SER : ℝ) * realPosHorner ζ ds - (acc : ℝ)) := by ring
      rw [hid]
      have ht1 : ((B_SER : ℝ) * ζ - (w : ℝ)) * ((B_SER : ℝ) * realPosHorner ζ ds) ≤
          810 * ((B_SER : ℝ) * realPosHorner 160000 ds) :=
        mul_le_mul hw_lo (mul_le_mul_of_nonneg_left hR_le hBS_pos.le)
          (mul_nonneg hBS_pos.le hR_nn) (by norm_num)
      have hw_160000 : (w : ℝ) ≤ (B_SER : ℝ) * 160000 :=
        hw_hi.trans (mul_le_mul_of_nonneg_left hζ hBS_pos.le)
      have ht2 : (w : ℝ) * ((B_SER : ℝ) * realPosHorner ζ ds - (acc : ℝ)) ≤
          ((B_SER : ℝ) * 160000) * errPosHorner ds :=
        mul_le_mul hw_160000 hacc_lo (by linarith) (by positivity)
      linarith
    have hquot_lo :
        (B_SER : ℝ) * ((ζ / (d : ℝ)) * realPosHorner ζ ds) -
          ((w : ℝ) * (acc : ℝ)) / ((d : ℝ) * (B_SER : ℝ)) ≤
          (810 / (d : ℝ)) * realPosHorner 160000 ds + (160000 / (d : ℝ)) * errPosHorner ds := by
      have hrew :
          (B_SER : ℝ) * ((ζ / (d : ℝ)) * realPosHorner ζ ds) -
            ((w : ℝ) * (acc : ℝ)) / ((d : ℝ) * (B_SER : ℝ)) =
          (((B_SER : ℝ) * ζ) * ((B_SER : ℝ) * realPosHorner ζ ds) - (w : ℝ) * (acc : ℝ)) /
            ((d : ℝ) * (B_SER : ℝ)) := by
        field_simp [hBS_pos.ne', hd_pos.ne']
      rw [hrew]
      calc (((B_SER : ℝ) * ζ) * ((B_SER : ℝ) * realPosHorner ζ ds) - (w : ℝ) * (acc : ℝ)) /
              ((d : ℝ) * (B_SER : ℝ))
        _ ≤ (810 * ((B_SER : ℝ) * realPosHorner 160000 ds) +
              ((B_SER : ℝ) * 160000) * errPosHorner ds) / ((d : ℝ) * (B_SER : ℝ)) :=
            div_le_div_of_nonneg_right hprod_lo hdBS_pos.le
        _ = (810 / (d : ℝ)) * realPosHorner 160000 ds + (160000 / (d : ℝ)) * errPosHorner ds := by
            field_simp [hBS_pos.ne', hd_pos.ne']
    refine ⟨?_, ?_⟩
    · linarith [hdiv.1, hquot_hi]
    · linarith [hdiv.2, hquot_lo]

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
  have hz2_0 : 0 ≤ z ^ 2 := sq_nonneg z
  have hz2_le : z ^ 2 ≤ 160000 := by nlinarith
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
  have hRodd_le : realPosHorner (z ^ 2) oddDens ≤ realPosHorner 160000 oddDens :=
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
        1 + (realPosHorner 160000 oddDens + 400 * errPosHorner oddDens) / (nuPlus1 : ℝ) := by
    have hprod_lo :
        ((B_SER : ℝ) * z) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens) - (u : ℝ) * (od0 : ℝ) ≤
          1 * ((B_SER : ℝ) * realPosHorner 160000 oddDens) +
            ((B_SER : ℝ) * 400) * errPosHorner oddDens := by
      have hid :
          ((B_SER : ℝ) * z) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens) - (u : ℝ) * (od0 : ℝ) =
          ((B_SER : ℝ) * z - (u : ℝ)) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens) +
            (u : ℝ) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens - (od0 : ℝ)) := by ring
      rw [hid]
      have ht1 : ((B_SER : ℝ) * z - (u : ℝ)) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens) ≤
          1 * ((B_SER : ℝ) * realPosHorner 160000 oddDens) :=
        mul_le_mul hu_lo (mul_le_mul_of_nonneg_left hRodd_le hBS_pos.le)
          (mul_nonneg hBS_pos.le hRodd_nn) zero_le_one
      have hu_400 : (u : ℝ) ≤ (B_SER : ℝ) * 400 :=
        hu_hi.trans (mul_le_mul_of_nonneg_left hz hBS_pos.le)
      have ht2 : (u : ℝ) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens - (od0 : ℝ)) ≤
          ((B_SER : ℝ) * 400) * errPosHorner oddDens :=
        mul_le_mul hu_400 hod0_lo (by linarith) (by positivity)
      linarith
    have hq_lo :
        (B_SER : ℝ) * ((z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens) -
          ((u : ℝ) * (od0 : ℝ)) / ((nuPlus1 : ℝ) * (B_SER : ℝ)) ≤
        (realPosHorner 160000 oddDens + 400 * errPosHorner oddDens) / (nuPlus1 : ℝ) := by
      have hrew :
          (B_SER : ℝ) * ((z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens) -
            ((u : ℝ) * (od0 : ℝ)) / ((nuPlus1 : ℝ) * (B_SER : ℝ)) =
          (((B_SER : ℝ) * z) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens) - (u : ℝ) * (od0 : ℝ)) /
            ((nuPlus1 : ℝ) * (B_SER : ℝ)) := by
        field_simp [hBS_pos.ne', hnu_pos.ne']
      rw [hrew]
      calc (((B_SER : ℝ) * z) * ((B_SER : ℝ) * realPosHorner (z ^ 2) oddDens) - (u : ℝ) * (od0 : ℝ)) /
              ((nuPlus1 : ℝ) * (B_SER : ℝ))
        _ ≤ (1 * ((B_SER : ℝ) * realPosHorner 160000 oddDens) +
              ((B_SER : ℝ) * 400) * errPosHorner oddDens) / ((nuPlus1 : ℝ) * (B_SER : ℝ)) :=
            div_le_div_of_nonneg_right hprod_lo hnuBS_pos.le
        _ = (realPosHorner 160000 oddDens + 400 * errPosHorner oddDens) / (nuPlus1 : ℝ) := by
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
        (realPosHorner 160000 oddDens + 400 * errPosHorner oddDens) / (nuPlus1 : ℝ)) /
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
    have hE2 : 0 ≤ (realPosHorner 160000 oddDens + 400 * errPosHorner oddDens) / (nuPlus1 : ℝ) := by
      have h1 := realPosHorner_nonneg (by norm_num : (0 : ℝ) ≤ 160000) oddDens
      have h2 := errPosHorner_nonneg oddDens
      positivity
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  exact (abs_sub_le _ _ _).trans (add_le_add hres_div hdiff_err)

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

/-! ### Parametric Even/Odd Subseries Identity for `ν ∈ {0, 1, 2}` -/

private def evenDenList (ν : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | k, n + 1 =>
    ((2 * k + 1) * (2 * k + 2) * (2 * k + 1 + ν) * (2 * k + 2 + ν)) :: evenDenList ν (k + 1) n

private def oddDenList (ν : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | k, n + 1 =>
    ((2 * k + 2) * (2 * k + 3) * (2 * k + 2 + ν) * (2 * k + 3 + ν)) :: oddDenList ν (k + 1) n

private def besselTerm (ν m : Nat) (z : ℝ) : ℝ :=
  (ν.factorial : ℝ) * z ^ m / ((m.factorial : ℝ) * ((m + ν).factorial : ℝ))

private theorem besselTerm_zero (ν : Nat) (z : ℝ) : besselTerm ν 0 z = 1 := by
  unfold besselTerm
  have hpos : (0 : ℝ) < (ν.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos ν)
  simp [hpos.ne']

private theorem besselTerm_one (ν : Nat) (z : ℝ) : besselTerm ν 1 z = z / ((ν + 1 : Nat) : ℝ) := by
  unfold besselTerm
  have h1 : (1 + ν).factorial = (ν + 1) * ν.factorial := by
    rw [Nat.add_comm 1 ν, Nat.factorial_succ]
  rw [h1]
  simp only [Nat.factorial_one, pow_one, Nat.cast_one, one_mul, Nat.cast_mul]
  have hpos : (0 : ℝ) < (ν.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos ν)
  have hnu : (0 : ℝ) < ((ν + 1 : Nat) : ℝ) := by positivity
  field_simp [hpos.ne', hnu.ne']

private theorem besselTerm_step2 (ν m : Nat) (z : ℝ) :
    besselTerm ν (m + 2) z =
      besselTerm ν m z *
        (z ^ 2 / (((m + 1) * (m + 2) * (m + 1 + ν) * (m + 2 + ν) : Nat) : ℝ)) := by
  unfold besselTerm
  have hm2 : (m + 2).factorial = (m + 2) * ((m + 1) * m.factorial) := by
    rw [show m + 2 = (m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  have hmn2 : (m + 2 + ν).factorial = (m + 2 + ν) * ((m + 1 + ν) * (m + ν).factorial) := by
    rw [show m + 2 + ν = (m + 1 + ν) + 1 by omega, Nat.factorial_succ,
      show m + 1 + ν = (m + ν) + 1 by omega, Nat.factorial_succ]
  rw [hm2, hmn2, pow_add]
  push_cast
  have hf1 : (m.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne'
  have hf2 : ((m + ν).factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos (m + ν))).ne'
  have ha : (m : ℝ) + 1 ≠ 0 := by positivity
  have hb : (m : ℝ) + 2 ≠ 0 := by positivity
  have hc : (m : ℝ) + 1 + (ν : ℝ) ≠ 0 := by positivity
  have hd : (m : ℝ) + 2 + (ν : ℝ) ≠ 0 := by positivity
  field_simp [hf1, hf2, ha, hb, hc, hd]

private theorem evenDenList_horner_eq (ν : Nat) (z : ℝ) :
    ∀ (n k : Nat),
      besselTerm ν (2 * k) z * realPosHorner (z ^ 2) (evenDenList ν k n) =
        ∑ j ∈ Finset.range (n + 1), besselTerm ν (2 * (k + j)) z
  | 0, k => by simp [evenDenList, realPosHorner]
  | n + 1, k => by
    simp only [evenDenList, realPosHorner]
    rw [mul_add, mul_one, ← mul_assoc]
    have hstep' :
        besselTerm ν (2 * k) z *
          (z ^ 2 / (((2 * k + 1) * (2 * k + 2) * (2 * k + 1 + ν) * (2 * k + 2 + ν) : Nat) : ℝ)) =
        besselTerm ν (2 * (k + 1)) z := by
      have h := (besselTerm_step2 ν (2 * k) z).symm
      have hidx : 2 * k + 2 = 2 * (k + 1) := by omega
      exact h.trans (by rw [hidx])
    rw [hstep', evenDenList_horner_eq ν z n (k + 1),
        Finset.sum_range_succ' (fun (j : Nat) => besselTerm ν (2 * (k + j)) z) (n + 1)]
    simp only [Nat.add_zero]
    rw [add_comm (besselTerm ν (2 * k) z)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 2 * (k + 1 + j) = 2 * (k + (j + 1)) by omega]

private theorem oddDenList_horner_eq (ν : Nat) (z : ℝ) :
    ∀ (n k : Nat),
      besselTerm ν (2 * k + 1) z * realPosHorner (z ^ 2) (oddDenList ν k n) =
        ∑ j ∈ Finset.range (n + 1), besselTerm ν (2 * (k + j) + 1) z
  | 0, k => by simp [oddDenList, realPosHorner]
  | n + 1, k => by
    simp only [oddDenList, realPosHorner]
    rw [mul_add, mul_one, ← mul_assoc]
    have hstep' :
        besselTerm ν (2 * k + 1) z *
          (z ^ 2 / (((2 * k + 2) * (2 * k + 3) * (2 * k + 2 + ν) * (2 * k + 3 + ν) : Nat) : ℝ)) =
        besselTerm ν (2 * (k + 1) + 1) z := by
      have h := besselTerm_step2 ν (2 * k + 1) z
      have hd_eq : ((2 * k + 1 + 1) * (2 * k + 1 + 2) * (2 * k + 1 + 1 + ν) * (2 * k + 1 + 2 + ν)) =
          ((2 * k + 2) * (2 * k + 3) * (2 * k + 2 + ν) * (2 * k + 3 + ν)) := rfl
      rw [hd_eq] at h
      have hidx : (2 * k + 1) + 2 = 2 * (k + 1) + 1 := by omega
      exact h.symm.trans (by rw [hidx])
    rw [hstep', oddDenList_horner_eq ν z n (k + 1),
        Finset.sum_range_succ' (fun (j : Nat) => besselTerm ν (2 * (k + j) + 1) z) (n + 1)]
    simp only [Nat.add_zero]
    rw [add_comm (besselTerm ν (2 * k + 1) z)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 2 * (k + 1 + j) + 1 = 2 * (k + (j + 1)) + 1 by omega]

private theorem alternating_pair_sum_eq (ν : Nat) (z : ℝ) :
    ∀ M : Nat,
      (∑ j ∈ Finset.range M, (besselTerm ν (2 * j) z - besselTerm ν (2 * j + 1) z)) =
        ∑ m ∈ Finset.range (2 * M), (-1 : ℝ) ^ m * besselTerm ν m z
  | 0 => by simp
  | M + 1 => by
    rw [Finset.sum_range_succ, alternating_pair_sum_eq ν z M,
        show 2 * (M + 1) = (2 * M + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
    have hev : (-1 : ℝ) ^ (2 * M) = 1 := by rw [pow_mul]; norm_num
    have hod : (-1 : ℝ) ^ (2 * M + 1) = -1 := by rw [pow_add, hev]; norm_num
    rw [hev, hod]
    ring

private theorem posHorner_pair_eq_series (ν n : Nat) (z : ℝ) :
    realPosHorner (z ^ 2) (evenDenList ν 0 n) -
      (z / ((ν + 1 : Nat) : ℝ)) * realPosHorner (z ^ 2) (oddDenList ν 0 n) =
      ∑ m ∈ Finset.range (2 * (n + 1)), (-1 : ℝ) ^ m * besselTerm ν m z := by
  have hev := evenDenList_horner_eq ν z n 0
  rw [Nat.mul_zero, besselTerm_zero, one_mul] at hev
  have hod := oddDenList_horner_eq ν z n 0
  rw [Nat.mul_zero, Nat.zero_add, besselTerm_one] at hod
  simp only [Nat.zero_add] at hev hod
  rw [hev, hod, ← Finset.sum_sub_distrib, alternating_pair_sum_eq]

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

private def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.mul (Nat.add n 1) (factNat n)

private theorem factNat_eq : ∀ n : Nat, factNat n = Nat.factorial n
  | 0 => rfl
  | n + 1 => by simp [factNat, Nat.factorial_succ, factNat_eq n]

private theorem fact_30_trunc_ble :
    Nat.ble (Nat.mul B_EVAL (Nat.pow 400 90))
            (Nat.mul 3 (Nat.mul (factNat 90) (factNat 90))) = true := by
  decide +kernel

private theorem fact_30_trunc_nat :
    B_EVAL * 400 ^ 90 ≤ 3 * (Nat.factorial 90 * Nat.factorial 90) := by
  have h := Nat.ble_eq.mp fact_30_trunc_ble
  simp only [nat_mul_def, factNat_eq] at h
  exact h

private theorem trunc_30_bound {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 400) :
    (B_EVAL : ℝ) * (z ^ 90 / ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ))) ≤ 3 := by
  have hz90 : z ^ 90 ≤ (400 : ℝ) ^ 90 := pow_le_pow_left₀ hz0 hz 90
  have hnat : (B_EVAL : ℝ) * (400 : ℝ) ^ 90 ≤
      3 * ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) := by
    exact_mod_cast fact_30_trunc_nat
  have hf_pos : (0 : ℝ) < (Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ) := by
    have h90 : (0 : ℝ) < (Nat.factorial 90 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 90)
    exact mul_pos h90 h90
  have hBLO_nn : (0 : ℝ) ≤ (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  rw [mul_div_assoc', div_le_iff₀ hf_pos]
  calc (B_EVAL : ℝ) * z ^ 90
    _ ≤ (B_EVAL : ℝ) * (400 : ℝ) ^ 90 := mul_le_mul_of_nonneg_left hz90 hBLO_nn
    _ ≤ 3 * ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) := hnat


private theorem fact_mul_90_le (ν : Nat)
    (hble : Nat.ble (Nat.mul (factNat ν) (factNat 90)) (factNat (Nat.add 90 ν)) = true) :
    ((Nat.factorial ν : ℝ) * (Nat.factorial 90 : ℝ)) ≤ (Nat.factorial (90 + ν) : ℝ) := by
  have h := Nat.ble_eq.mp hble
  simp only [nat_mul_def, nat_add_def, factNat_eq] at h
  exact_mod_cast h

theorem small_j0_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 1 j0EvenDens j0OddDens u w).toReal - (B_EVAL : ℝ) * besselJ 0 y| ≤ 6 := by
  have hbounds := uw_small_bounds hdy hlt
  dsimp only at hbounds ⊢
  generalize hy_eq : (n : ℝ) / (dy : ℝ) = y at hbounds ⊢
  generalize hu_eq : (B_SER * (n * n)) / (4 * (dy * dy)) = u at hbounds ⊢
  generalize hw_eq : (u * u) / B_SER = w at hbounds ⊢
  rcases hbounds with ⟨_, _, hz0, hz400, hu_hi, hu_lo, hw_hi, hw_lo⟩
  have heval := evalSeriesUW_sound (by omega : 1 ≤ 1) hz0 hz400 hu_hi hu_lo hw_hi hw_lo
    j0EvenDens j0OddDens (allGeOne_sound rfl) (allGeOne_sound rfl)
  have herr_num := seriesUW_err_le_19_div_10 (nuPlus1 := 1) (by omega)
    j0EvenDens j0OddDens rfl rfl (by decide +kernel)
  have heval' :
      |(evalSeriesUW 1 j0EvenDens j0OddDens u w).toReal -
        (B_EVAL : ℝ) * (realPosHorner ((y ^ 2 / 4) ^ 2) j0EvenDens -
          ((y ^ 2 / 4) / (1 : ℝ)) * realPosHorner ((y ^ 2 / 4) ^ 2) j0OddDens)| ≤ 19 / 10 := by
    have h := heval.trans herr_num
    simpa using h
  have hpoly :
      realPosHorner ((y ^ 2 / 4) ^ 2) j0EvenDens -
        ((y ^ 2 / 4) / (1 : ℝ)) * realPosHorner ((y ^ 2 / 4) ^ 2) j0OddDens =
        besselJ0Series 90 y := by
    have h1 : j0EvenDens = evenDenList 0 0 44 := rfl
    have h2 : j0OddDens = oddDenList 0 0 44 := rfl
    rw [h1, h2]
    have hp := posHorner_pair_eq_series 0 44 (y ^ 2 / 4)
    have h90_c : 2 * (44 + 1) = 90 := rfl
    rw [h90_c] at hp
    simp only [Nat.zero_add, Nat.cast_one] at hp
    rw [hp]
    unfold besselJ0Series besselTerm
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Nat.factorial_zero, Nat.add_zero, Nat.cast_one]
    ring
  rw [hpoly] at heval'
  have htrunc : (B_EVAL : ℝ) * |besselJ 0 y - besselJ0Series 90 y| ≤ 3 := by
    have hb := abs_besselJ_zero_sub_series_le 90 y
    rw [sq (Nat.factorial 90 : ℝ)] at hb
    have hBLO_nn : (0 : ℝ) ≤ (B_EVAL : ℝ) := by unfold B_EVAL; positivity
    exact (mul_le_mul_of_nonneg_left hb hBLO_nn).trans (trunc_30_bound hz0 hz400)
  have hsub : |(B_EVAL : ℝ) * besselJ0Series 90 y - (B_EVAL : ℝ) * besselJ 0 y| ≤ 3 := by
    have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
    rw [← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm]
    exact htrunc
  exact ((abs_sub_le _ _ _).trans (add_le_add heval' hsub)).trans (by norm_num)

theorem small_om4_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 2 om4EvenDens om4OddDens u w).toReal - (B_EVAL : ℝ) * omega4 y| ≤ 6 := by
  have hbounds := uw_small_bounds hdy hlt
  dsimp only at hbounds ⊢
  generalize hy_eq : (n : ℝ) / (dy : ℝ) = y at hbounds ⊢
  generalize hu_eq : (B_SER * (n * n)) / (4 * (dy * dy)) = u at hbounds ⊢
  generalize hw_eq : (u * u) / B_SER = w at hbounds ⊢
  rcases hbounds with ⟨_, _, hz0, hz400, hu_hi, hu_lo, hw_hi, hw_lo⟩
  have heval := evalSeriesUW_sound (by omega : 1 ≤ 2) hz0 hz400 hu_hi hu_lo hw_hi hw_lo
    om4EvenDens om4OddDens (allGeOne_sound rfl) (allGeOne_sound rfl)
  have herr_num := seriesUW_err_le_19_div_10 (nuPlus1 := 2) (by omega)
    om4EvenDens om4OddDens rfl rfl (by decide +kernel)
  have heval' :
      |(evalSeriesUW 2 om4EvenDens om4OddDens u w).toReal -
        (B_EVAL : ℝ) * (realPosHorner ((y ^ 2 / 4) ^ 2) om4EvenDens -
          ((y ^ 2 / 4) / (2 : ℝ)) * realPosHorner ((y ^ 2 / 4) ^ 2) om4OddDens)| ≤ 19 / 10 := by
    have h := heval.trans herr_num
    simp only [Nat.cast_ofNat] at h
    exact h
  have hpoly :
      realPosHorner ((y ^ 2 / 4) ^ 2) om4EvenDens -
        ((y ^ 2 / 4) / (2 : ℝ)) * realPosHorner ((y ^ 2 / 4) ^ 2) om4OddDens =
        omega4Series 90 y := by
    have h1 : om4EvenDens = evenDenList 1 0 44 := rfl
    have h2 : om4OddDens = oddDenList 1 0 44 := rfl
    rw [h1, h2]
    have hp := posHorner_pair_eq_series 1 44 (y ^ 2 / 4)
    have hnu_c : ((1 + 1 : Nat) : ℝ) = (2 : ℝ) := by norm_num
    have h90_c : 2 * (44 + 1) = 90 := rfl
    rw [hnu_c, h90_c] at hp
    rw [hp]
    unfold omega4Series besselTerm
    refine Finset.sum_congr rfl fun m _ => ?_
    have hf : (Nat.factorial 1 : ℝ) = 1 := by norm_num [Nat.factorial]
    rw [hf]
    ring
  rw [hpoly] at heval'
  have htrunc : (B_EVAL : ℝ) * |omega4 y - omega4Series 90 y| ≤ 3 := by
    have hb := abs_omega4_sub_series_le 90 y
    have hfm := fact_mul_90_le 1 (by decide +kernel)
    have hf_val : (Nat.factorial 1 : ℝ) = 1 := by norm_num [Nat.factorial]
    rw [hf_val, one_mul] at hfm
    have h90_pos : (0 : ℝ) < (Nat.factorial 90 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 90)
    have hb' : |omega4 y - omega4Series 90 y| ≤
        (y ^ 2 / 4) ^ 90 / ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) :=
      hb.trans (div_le_div_of_nonneg_left (pow_nonneg hz0 90) (mul_pos h90_pos h90_pos)
        (mul_le_mul_of_nonneg_left hfm h90_pos.le))
    have hBLO_nn : (0 : ℝ) ≤ (B_EVAL : ℝ) := by unfold B_EVAL; positivity
    exact (mul_le_mul_of_nonneg_left hb' hBLO_nn).trans (trunc_30_bound hz0 hz400)
  have hsub : |(B_EVAL : ℝ) * omega4Series 90 y - (B_EVAL : ℝ) * omega4 y| ≤ 3 := by
    have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
    rw [← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm]
    exact htrunc
  exact ((abs_sub_le _ _ _).trans (add_le_add heval' hsub)).trans (by norm_num)

theorem small_om6_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 3 om6EvenDens om6OddDens u w).toReal - (B_EVAL : ℝ) * omega6 y| ≤ 6 := by
  have hbounds := uw_small_bounds hdy hlt
  dsimp only at hbounds ⊢
  generalize hy_eq : (n : ℝ) / (dy : ℝ) = y at hbounds ⊢
  generalize hu_eq : (B_SER * (n * n)) / (4 * (dy * dy)) = u at hbounds ⊢
  generalize hw_eq : (u * u) / B_SER = w at hbounds ⊢
  rcases hbounds with ⟨_, _, hz0, hz400, hu_hi, hu_lo, hw_hi, hw_lo⟩
  have heval := evalSeriesUW_sound (by omega : 1 ≤ 3) hz0 hz400 hu_hi hu_lo hw_hi hw_lo
    om6EvenDens om6OddDens (allGeOne_sound rfl) (allGeOne_sound rfl)
  have herr_num := seriesUW_err_le_19_div_10 (nuPlus1 := 3) (by omega)
    om6EvenDens om6OddDens rfl rfl (by decide +kernel)
  have heval' :
      |(evalSeriesUW 3 om6EvenDens om6OddDens u w).toReal -
        (B_EVAL : ℝ) * (realPosHorner ((y ^ 2 / 4) ^ 2) om6EvenDens -
          ((y ^ 2 / 4) / (3 : ℝ)) * realPosHorner ((y ^ 2 / 4) ^ 2) om6OddDens)| ≤ 19 / 10 := by
    have h := heval.trans herr_num
    simp only [Nat.cast_ofNat] at h
    exact h
  have hpoly :
      realPosHorner ((y ^ 2 / 4) ^ 2) om6EvenDens -
        ((y ^ 2 / 4) / (3 : ℝ)) * realPosHorner ((y ^ 2 / 4) ^ 2) om6OddDens =
        omega6Series 90 y := by
    have h1 : om6EvenDens = evenDenList 2 0 44 := rfl
    have h2 : om6OddDens = oddDenList 2 0 44 := rfl
    rw [h1, h2]
    have hp := posHorner_pair_eq_series 2 44 (y ^ 2 / 4)
    have hnu_c : ((2 + 1 : Nat) : ℝ) = (3 : ℝ) := by norm_num
    have h90_c : 2 * (44 + 1) = 90 := rfl
    rw [hnu_c, h90_c] at hp
    rw [hp]
    unfold omega6Series besselTerm
    refine Finset.sum_congr rfl fun m _ => ?_
    have hf : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hf]
    ring
  rw [hpoly] at heval'
  have htrunc : (B_EVAL : ℝ) * |omega6 y - omega6Series 90 y| ≤ 3 := by
    have hb := abs_omega6_sub_series_le 90 y
    have hfm := fact_mul_90_le 2 (by decide +kernel)
    have hf_val : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hf_val] at hfm
    have h90_pos : (0 : ℝ) < (Nat.factorial 90 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 90)
    have hb' : |omega6 y - omega6Series 90 y| ≤
        (y ^ 2 / 4) ^ 90 / ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) := by
      refine hb.trans ?_
      have hrew : (y ^ 2 / 4) ^ 90 / ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) =
          (2 * (y ^ 2 / 4) ^ 90) /
            ((Nat.factorial 90 : ℝ) * (2 * (Nat.factorial 90 : ℝ))) := by
        field_simp [h90_pos.ne']
      rw [hrew]
      refine div_le_div_of_nonneg_left (by positivity)
        (mul_pos h90_pos (by positivity))
        (mul_le_mul_of_nonneg_left hfm h90_pos.le)
    have hBLO_nn : (0 : ℝ) ≤ (B_EVAL : ℝ) := by unfold B_EVAL; positivity
    exact (mul_le_mul_of_nonneg_left hb' hBLO_nn).trans (trunc_30_bound hz0 hz400)
  have hsub : |(B_EVAL : ℝ) * omega6Series 90 y - (B_EVAL : ℝ) * omega6 y| ≤ 3 := by
    have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
    rw [← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm]
    exact htrunc
  exact ((abs_sub_le _ _ _).trans (add_le_add heval' hsub)).trans (by norm_num)

theorem small_om8_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 4 om8EvenDens om8OddDens u w).toReal - (B_EVAL : ℝ) * omega8 y| ≤ 6 := by
  have hbounds := uw_small_bounds hdy hlt
  dsimp only at hbounds ⊢
  generalize hy_eq : (n : ℝ) / (dy : ℝ) = y at hbounds ⊢
  generalize hu_eq : (B_SER * (n * n)) / (4 * (dy * dy)) = u at hbounds ⊢
  generalize hw_eq : (u * u) / B_SER = w at hbounds ⊢
  rcases hbounds with ⟨_, _, hz0, hz400, hu_hi, hu_lo, hw_hi, hw_lo⟩
  have heval := evalSeriesUW_sound (by omega : 1 ≤ 4) hz0 hz400 hu_hi hu_lo hw_hi hw_lo
    om8EvenDens om8OddDens (allGeOne_sound rfl) (allGeOne_sound rfl)
  have herr_num := seriesUW_err_le_19_div_10 (nuPlus1 := 4) (by omega)
    om8EvenDens om8OddDens rfl rfl (by decide +kernel)
  have heval' :
      |(evalSeriesUW 4 om8EvenDens om8OddDens u w).toReal -
        (B_EVAL : ℝ) * (realPosHorner ((y ^ 2 / 4) ^ 2) om8EvenDens -
          ((y ^ 2 / 4) / (4 : ℝ)) * realPosHorner ((y ^ 2 / 4) ^ 2) om8OddDens)| ≤ 19 / 10 := by
    have h := heval.trans herr_num
    simp only [Nat.cast_ofNat] at h
    exact h
  have hpoly :
      realPosHorner ((y ^ 2 / 4) ^ 2) om8EvenDens -
        ((y ^ 2 / 4) / (4 : ℝ)) * realPosHorner ((y ^ 2 / 4) ^ 2) om8OddDens =
        omega8Series 90 y := by
    have h1 : om8EvenDens = evenDenList 3 0 44 := rfl
    have h2 : om8OddDens = oddDenList 3 0 44 := rfl
    rw [h1, h2]
    have hp := posHorner_pair_eq_series 3 44 (y ^ 2 / 4)
    have hnu_c : ((3 + 1 : Nat) : ℝ) = (4 : ℝ) := by norm_num
    have h90_c : 2 * (44 + 1) = 90 := rfl
    rw [hnu_c, h90_c] at hp
    rw [hp]
    unfold omega8Series besselTerm
    refine Finset.sum_congr rfl fun m _ => ?_
    have hf : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hf]
    ring
  rw [hpoly] at heval'
  have htrunc : (B_EVAL : ℝ) * |omega8 y - omega8Series 90 y| ≤ 3 := by
    have hb := abs_omega8_sub_series_le 90 y
    have hfm := fact_mul_90_le 3 (by decide +kernel)
    have hf_val : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hf_val] at hfm
    have h90_pos : (0 : ℝ) < (Nat.factorial 90 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 90)
    have hb' : |omega8 y - omega8Series 90 y| ≤
        (y ^ 2 / 4) ^ 90 / ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) := by
      refine hb.trans ?_
      have hrew : (y ^ 2 / 4) ^ 90 / ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) =
          (6 * (y ^ 2 / 4) ^ 90) /
            ((Nat.factorial 90 : ℝ) * (6 * (Nat.factorial 90 : ℝ))) := by
        field_simp [h90_pos.ne']
      rw [hrew]
      refine div_le_div_of_nonneg_left (by positivity)
        (mul_pos h90_pos (by positivity))
        (mul_le_mul_of_nonneg_left hfm h90_pos.le)
    have hBLO_nn : (0 : ℝ) ≤ (B_EVAL : ℝ) := by unfold B_EVAL; positivity
    exact (mul_le_mul_of_nonneg_left hb' hBLO_nn).trans (trunc_30_bound hz0 hz400)
  have hsub : |(B_EVAL : ℝ) * omega8Series 90 y - (B_EVAL : ℝ) * omega8 y| ≤ 3 := by
    have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
    rw [← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm]
    exact htrunc
  exact ((abs_sub_le _ _ _).trans (add_le_add heval' hsub)).trans (by norm_num)

theorem small_om10_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 5 om10EvenDens om10OddDens u w).toReal - (B_EVAL : ℝ) * omega10 y| ≤ 6 := by
  have hbounds := uw_small_bounds hdy hlt
  dsimp only at hbounds ⊢
  generalize hy_eq : (n : ℝ) / (dy : ℝ) = y at hbounds ⊢
  generalize hu_eq : (B_SER * (n * n)) / (4 * (dy * dy)) = u at hbounds ⊢
  generalize hw_eq : (u * u) / B_SER = w at hbounds ⊢
  rcases hbounds with ⟨_, _, hz0, hz400, hu_hi, hu_lo, hw_hi, hw_lo⟩
  have heval := evalSeriesUW_sound (by omega : 1 ≤ 5) hz0 hz400 hu_hi hu_lo hw_hi hw_lo
    om10EvenDens om10OddDens (allGeOne_sound rfl) (allGeOne_sound rfl)
  have herr_num := seriesUW_err_le_19_div_10 (nuPlus1 := 5) (by omega)
    om10EvenDens om10OddDens rfl rfl (by decide +kernel)
  have heval' :
      |(evalSeriesUW 5 om10EvenDens om10OddDens u w).toReal -
        (B_EVAL : ℝ) * (realPosHorner ((y ^ 2 / 4) ^ 2) om10EvenDens -
          ((y ^ 2 / 4) / (5 : ℝ)) * realPosHorner ((y ^ 2 / 4) ^ 2) om10OddDens)| ≤ 19 / 10 := by
    have h := heval.trans herr_num
    simp only [Nat.cast_ofNat] at h
    exact h
  have hpoly :
      realPosHorner ((y ^ 2 / 4) ^ 2) om10EvenDens -
        ((y ^ 2 / 4) / (5 : ℝ)) * realPosHorner ((y ^ 2 / 4) ^ 2) om10OddDens =
        omega10Series 90 y := by
    have h1 : om10EvenDens = evenDenList 4 0 44 := rfl
    have h2 : om10OddDens = oddDenList 4 0 44 := rfl
    rw [h1, h2]
    have hp := posHorner_pair_eq_series 4 44 (y ^ 2 / 4)
    have hnu_c : ((4 + 1 : Nat) : ℝ) = (5 : ℝ) := by norm_num
    have h90_c : 2 * (44 + 1) = 90 := rfl
    rw [hnu_c, h90_c] at hp
    rw [hp]
    unfold omega10Series besselTerm
    refine Finset.sum_congr rfl fun m _ => ?_
    have hf : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hf]
    ring
  rw [hpoly] at heval'
  have htrunc : (B_EVAL : ℝ) * |omega10 y - omega10Series 90 y| ≤ 3 := by
    have hb := abs_omega10_sub_series_le 90 y
    have hfm := fact_mul_90_le 4 (by decide +kernel)
    have hf_val : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hf_val] at hfm
    have h90_pos : (0 : ℝ) < (Nat.factorial 90 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 90)
    have hb' : |omega10 y - omega10Series 90 y| ≤
        (y ^ 2 / 4) ^ 90 / ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) := by
      refine hb.trans ?_
      have hrew : (y ^ 2 / 4) ^ 90 / ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) =
          (24 * (y ^ 2 / 4) ^ 90) /
            ((Nat.factorial 90 : ℝ) * (24 * (Nat.factorial 90 : ℝ))) := by
        field_simp [h90_pos.ne']
      rw [hrew]
      refine div_le_div_of_nonneg_left (by positivity)
        (mul_pos h90_pos (by positivity))
        (mul_le_mul_of_nonneg_left hfm h90_pos.le)
    have hBLO_nn : (0 : ℝ) ≤ (B_EVAL : ℝ) := by unfold B_EVAL; positivity
    exact (mul_le_mul_of_nonneg_left hb' hBLO_nn).trans (trunc_30_bound hz0 hz400)
  have hsub : |(B_EVAL : ℝ) * omega10Series 90 y - (B_EVAL : ℝ) * omega10 y| ≤ 3 := by
    have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
    rw [← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm]
    exact htrunc
  exact ((abs_sub_le _ _ _).trans (add_le_add heval' hsub)).trans (by norm_num)

theorem small_om12_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 6 om12EvenDens om12OddDens u w).toReal - (B_EVAL : ℝ) * omega12 y| ≤ 6 := by
  have hbounds := uw_small_bounds hdy hlt
  dsimp only at hbounds ⊢
  generalize hy_eq : (n : ℝ) / (dy : ℝ) = y at hbounds ⊢
  generalize hu_eq : (B_SER * (n * n)) / (4 * (dy * dy)) = u at hbounds ⊢
  generalize hw_eq : (u * u) / B_SER = w at hbounds ⊢
  rcases hbounds with ⟨_, _, hz0, hz400, hu_hi, hu_lo, hw_hi, hw_lo⟩
  have heval := evalSeriesUW_sound (by omega : 1 ≤ 6) hz0 hz400 hu_hi hu_lo hw_hi hw_lo
    om12EvenDens om12OddDens (allGeOne_sound rfl) (allGeOne_sound rfl)
  have herr_num := seriesUW_err_le_19_div_10 (nuPlus1 := 6) (by omega)
    om12EvenDens om12OddDens rfl rfl (by decide +kernel)
  have heval' :
      |(evalSeriesUW 6 om12EvenDens om12OddDens u w).toReal -
        (B_EVAL : ℝ) * (realPosHorner ((y ^ 2 / 4) ^ 2) om12EvenDens -
          ((y ^ 2 / 4) / (6 : ℝ)) * realPosHorner ((y ^ 2 / 4) ^ 2) om12OddDens)| ≤ 19 / 10 := by
    have h := heval.trans herr_num
    simp only [Nat.cast_ofNat] at h
    exact h
  have hpoly :
      realPosHorner ((y ^ 2 / 4) ^ 2) om12EvenDens -
        ((y ^ 2 / 4) / (6 : ℝ)) * realPosHorner ((y ^ 2 / 4) ^ 2) om12OddDens =
        omega12Series 90 y := by
    have h1 : om12EvenDens = evenDenList 5 0 44 := rfl
    have h2 : om12OddDens = oddDenList 5 0 44 := rfl
    rw [h1, h2]
    have hp := posHorner_pair_eq_series 5 44 (y ^ 2 / 4)
    have hnu_c : ((5 + 1 : Nat) : ℝ) = (6 : ℝ) := by norm_num
    have h90_c : 2 * (44 + 1) = 90 := rfl
    rw [hnu_c, h90_c] at hp
    rw [hp]
    unfold omega12Series besselTerm
    refine Finset.sum_congr rfl fun m _ => ?_
    have hf : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [hf]
    ring
  rw [hpoly] at heval'
  have htrunc : (B_EVAL : ℝ) * |omega12 y - omega12Series 90 y| ≤ 3 := by
    have hb := abs_omega12_sub_series_le 90 y
    have hfm := fact_mul_90_le 5 (by decide +kernel)
    have hf_val : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [hf_val] at hfm
    have h90_pos : (0 : ℝ) < (Nat.factorial 90 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 90)
    have hb' : |omega12 y - omega12Series 90 y| ≤
        (y ^ 2 / 4) ^ 90 / ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) := by
      refine hb.trans ?_
      have hrew : (y ^ 2 / 4) ^ 90 / ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) =
          (120 * (y ^ 2 / 4) ^ 90) /
            ((Nat.factorial 90 : ℝ) * (120 * (Nat.factorial 90 : ℝ))) := by
        field_simp [h90_pos.ne']
      rw [hrew]
      refine div_le_div_of_nonneg_left (by positivity)
        (mul_pos h90_pos (by positivity))
        (mul_le_mul_of_nonneg_left hfm h90_pos.le)
    have hBLO_nn : (0 : ℝ) ≤ (B_EVAL : ℝ) := by unfold B_EVAL; positivity
    exact (mul_le_mul_of_nonneg_left hb' hBLO_nn).trans (trunc_30_bound hz0 hz400)
  have hsub : |(B_EVAL : ℝ) * omega12Series 90 y - (B_EVAL : ℝ) * omega12 y| ≤ 3 := by
    have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
    rw [← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm]
    exact htrunc
  exact ((abs_sub_le _ _ _).trans (add_le_add heval' hsub)).trans (by norm_num)

theorem small_om14_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 7 om14EvenDens om14OddDens u w).toReal - (B_EVAL : ℝ) * omega14 y| ≤ 6 := by
  have hbounds := uw_small_bounds hdy hlt
  dsimp only at hbounds ⊢
  generalize hy_eq : (n : ℝ) / (dy : ℝ) = y at hbounds ⊢
  generalize hu_eq : (B_SER * (n * n)) / (4 * (dy * dy)) = u at hbounds ⊢
  generalize hw_eq : (u * u) / B_SER = w at hbounds ⊢
  rcases hbounds with ⟨_, _, hz0, hz400, hu_hi, hu_lo, hw_hi, hw_lo⟩
  have heval := evalSeriesUW_sound (by omega : 1 ≤ 7) hz0 hz400 hu_hi hu_lo hw_hi hw_lo
    om14EvenDens om14OddDens (allGeOne_sound rfl) (allGeOne_sound rfl)
  have herr_num := seriesUW_err_le_19_div_10 (nuPlus1 := 7) (by omega)
    om14EvenDens om14OddDens rfl rfl (by decide +kernel)
  have heval' :
      |(evalSeriesUW 7 om14EvenDens om14OddDens u w).toReal -
        (B_EVAL : ℝ) * (realPosHorner ((y ^ 2 / 4) ^ 2) om14EvenDens -
          ((y ^ 2 / 4) / (7 : ℝ)) * realPosHorner ((y ^ 2 / 4) ^ 2) om14OddDens)| ≤ 19 / 10 := by
    have h := heval.trans herr_num
    simp only [Nat.cast_ofNat] at h
    exact h
  have hpoly :
      realPosHorner ((y ^ 2 / 4) ^ 2) om14EvenDens -
        ((y ^ 2 / 4) / (7 : ℝ)) * realPosHorner ((y ^ 2 / 4) ^ 2) om14OddDens =
        omega14Series 90 y := by
    have h1 : om14EvenDens = evenDenList 6 0 44 := rfl
    have h2 : om14OddDens = oddDenList 6 0 44 := rfl
    rw [h1, h2]
    have hp := posHorner_pair_eq_series 6 44 (y ^ 2 / 4)
    have hnu_c : ((6 + 1 : Nat) : ℝ) = (7 : ℝ) := by norm_num
    have h90_c : 2 * (44 + 1) = 90 := rfl
    rw [hnu_c, h90_c] at hp
    rw [hp]
    unfold omega14Series besselTerm
    refine Finset.sum_congr rfl fun m _ => ?_
    have hf : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [hf]
    ring
  rw [hpoly] at heval'
  have htrunc : (B_EVAL : ℝ) * |omega14 y - omega14Series 90 y| ≤ 3 := by
    have hb := abs_omega14_sub_series_le 90 y
    have hfm := fact_mul_90_le 6 (by decide +kernel)
    have hf_val : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [hf_val] at hfm
    have h90_pos : (0 : ℝ) < (Nat.factorial 90 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 90)
    have hb' : |omega14 y - omega14Series 90 y| ≤
        (y ^ 2 / 4) ^ 90 / ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) := by
      refine hb.trans ?_
      have hrew : (y ^ 2 / 4) ^ 90 / ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) =
          (720 * (y ^ 2 / 4) ^ 90) /
            ((Nat.factorial 90 : ℝ) * (720 * (Nat.factorial 90 : ℝ))) := by
        field_simp [h90_pos.ne']
      rw [hrew]
      refine div_le_div_of_nonneg_left (by positivity)
        (mul_pos h90_pos (by positivity))
        (mul_le_mul_of_nonneg_left hfm h90_pos.le)
    have hBLO_nn : (0 : ℝ) ≤ (B_EVAL : ℝ) := by unfold B_EVAL; positivity
    exact (mul_le_mul_of_nonneg_left hb' hBLO_nn).trans (trunc_30_bound hz0 hz400)
  have hsub : |(B_EVAL : ℝ) * omega14Series 90 y - (B_EVAL : ℝ) * omega14 y| ≤ 3 := by
    have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
    rw [← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm]
    exact htrunc
  exact ((abs_sub_le _ _ _).trans (add_le_add heval' hsub)).trans (by norm_num)

theorem small_om16_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 8 om16EvenDens om16OddDens u w).toReal - (B_EVAL : ℝ) * omega16 y| ≤ 6 := by
  have hbounds := uw_small_bounds hdy hlt
  dsimp only at hbounds ⊢
  generalize hy_eq : (n : ℝ) / (dy : ℝ) = y at hbounds ⊢
  generalize hu_eq : (B_SER * (n * n)) / (4 * (dy * dy)) = u at hbounds ⊢
  generalize hw_eq : (u * u) / B_SER = w at hbounds ⊢
  rcases hbounds with ⟨_, _, hz0, hz400, hu_hi, hu_lo, hw_hi, hw_lo⟩
  have heval := evalSeriesUW_sound (by omega : 1 ≤ 8) hz0 hz400 hu_hi hu_lo hw_hi hw_lo
    om16EvenDens om16OddDens (allGeOne_sound rfl) (allGeOne_sound rfl)
  have herr_num := seriesUW_err_le_19_div_10 (nuPlus1 := 8) (by omega)
    om16EvenDens om16OddDens rfl rfl (by decide +kernel)
  have heval' :
      |(evalSeriesUW 8 om16EvenDens om16OddDens u w).toReal -
        (B_EVAL : ℝ) * (realPosHorner ((y ^ 2 / 4) ^ 2) om16EvenDens -
          ((y ^ 2 / 4) / (8 : ℝ)) * realPosHorner ((y ^ 2 / 4) ^ 2) om16OddDens)| ≤ 19 / 10 := by
    have h := heval.trans herr_num
    simp only [Nat.cast_ofNat] at h
    exact h
  have hpoly :
      realPosHorner ((y ^ 2 / 4) ^ 2) om16EvenDens -
        ((y ^ 2 / 4) / (8 : ℝ)) * realPosHorner ((y ^ 2 / 4) ^ 2) om16OddDens =
        omega16Series 90 y := by
    have h1 : om16EvenDens = evenDenList 7 0 44 := rfl
    have h2 : om16OddDens = oddDenList 7 0 44 := rfl
    rw [h1, h2]
    have hp := posHorner_pair_eq_series 7 44 (y ^ 2 / 4)
    have hnu_c : ((7 + 1 : Nat) : ℝ) = (8 : ℝ) := by norm_num
    have h90_c : 2 * (44 + 1) = 90 := rfl
    rw [hnu_c, h90_c] at hp
    rw [hp]
    unfold omega16Series besselTerm
    refine Finset.sum_congr rfl fun m _ => ?_
    have hf : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
    rw [hf]
    ring
  rw [hpoly] at heval'
  have htrunc : (B_EVAL : ℝ) * |omega16 y - omega16Series 90 y| ≤ 3 := by
    have hb := abs_omega16_sub_series_le 90 y
    have hfm := fact_mul_90_le 7 (by decide +kernel)
    have hf_val : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
    rw [hf_val] at hfm
    have h90_pos : (0 : ℝ) < (Nat.factorial 90 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 90)
    have hb' : |omega16 y - omega16Series 90 y| ≤
        (y ^ 2 / 4) ^ 90 / ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) := by
      refine hb.trans ?_
      have hrew : (y ^ 2 / 4) ^ 90 / ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) =
          (5040 * (y ^ 2 / 4) ^ 90) /
            ((Nat.factorial 90 : ℝ) * (5040 * (Nat.factorial 90 : ℝ))) := by
        field_simp [h90_pos.ne']
      rw [hrew]
      refine div_le_div_of_nonneg_left (by positivity)
        (mul_pos h90_pos (by positivity))
        (mul_le_mul_of_nonneg_left hfm h90_pos.le)
    have hBLO_nn : (0 : ℝ) ≤ (B_EVAL : ℝ) := by unfold B_EVAL; positivity
    exact (mul_le_mul_of_nonneg_left hb' hBLO_nn).trans (trunc_30_bound hz0 hz400)
  have hsub : |(B_EVAL : ℝ) * omega16Series 90 y - (B_EVAL : ℝ) * omega16 y| ≤ 3 := by
    have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
    rw [← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm]
    exact htrunc
  exact ((abs_sub_le _ _ _).trans (add_le_add heval' hsub)).trans (by norm_num)

theorem small_om18_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 9 om18EvenDens om18OddDens u w).toReal - (B_EVAL : ℝ) * omega18 y| ≤ 6 := by
  have hbounds := uw_small_bounds hdy hlt
  dsimp only at hbounds ⊢
  generalize hy_eq : (n : ℝ) / (dy : ℝ) = y at hbounds ⊢
  generalize hu_eq : (B_SER * (n * n)) / (4 * (dy * dy)) = u at hbounds ⊢
  generalize hw_eq : (u * u) / B_SER = w at hbounds ⊢
  rcases hbounds with ⟨_, _, hz0, hz400, hu_hi, hu_lo, hw_hi, hw_lo⟩
  have heval := evalSeriesUW_sound (by omega : 1 ≤ 9) hz0 hz400 hu_hi hu_lo hw_hi hw_lo
    om18EvenDens om18OddDens (allGeOne_sound rfl) (allGeOne_sound rfl)
  have herr_num := seriesUW_err_le_19_div_10 (nuPlus1 := 9) (by omega)
    om18EvenDens om18OddDens rfl rfl (by decide +kernel)
  have heval' :
      |(evalSeriesUW 9 om18EvenDens om18OddDens u w).toReal -
        (B_EVAL : ℝ) * (realPosHorner ((y ^ 2 / 4) ^ 2) om18EvenDens -
          ((y ^ 2 / 4) / (9 : ℝ)) * realPosHorner ((y ^ 2 / 4) ^ 2) om18OddDens)| ≤ 19 / 10 := by
    have h := heval.trans herr_num
    simp only [Nat.cast_ofNat] at h
    exact h
  have hpoly :
      realPosHorner ((y ^ 2 / 4) ^ 2) om18EvenDens -
        ((y ^ 2 / 4) / (9 : ℝ)) * realPosHorner ((y ^ 2 / 4) ^ 2) om18OddDens =
        omega18Series 90 y := by
    have h1 : om18EvenDens = evenDenList 8 0 44 := rfl
    have h2 : om18OddDens = oddDenList 8 0 44 := rfl
    rw [h1, h2]
    have hp := posHorner_pair_eq_series 8 44 (y ^ 2 / 4)
    have hnu_c : ((8 + 1 : Nat) : ℝ) = (9 : ℝ) := by norm_num
    have h90_c : 2 * (44 + 1) = 90 := rfl
    rw [hnu_c, h90_c] at hp
    rw [hp]
    unfold omega18Series besselTerm
    refine Finset.sum_congr rfl fun m _ => ?_
    have hf : (Nat.factorial 8 : ℝ) = 40320 := by norm_num [Nat.factorial]
    rw [hf]
    ring
  rw [hpoly] at heval'
  have htrunc : (B_EVAL : ℝ) * |omega18 y - omega18Series 90 y| ≤ 3 := by
    have hb := abs_omega18_sub_series_le 90 y
    have hfm := fact_mul_90_le 8 (by decide +kernel)
    have hf_val : (Nat.factorial 8 : ℝ) = 40320 := by norm_num [Nat.factorial]
    rw [hf_val] at hfm
    have h90_pos : (0 : ℝ) < (Nat.factorial 90 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 90)
    have hb' : |omega18 y - omega18Series 90 y| ≤
        (y ^ 2 / 4) ^ 90 / ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) := by
      refine hb.trans ?_
      have hrew : (y ^ 2 / 4) ^ 90 / ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) =
          (40320 * (y ^ 2 / 4) ^ 90) /
            ((Nat.factorial 90 : ℝ) * (40320 * (Nat.factorial 90 : ℝ))) := by
        field_simp [h90_pos.ne']
      rw [hrew]
      refine div_le_div_of_nonneg_left (by positivity)
        (mul_pos h90_pos (by positivity))
        (mul_le_mul_of_nonneg_left hfm h90_pos.le)
    have hBLO_nn : (0 : ℝ) ≤ (B_EVAL : ℝ) := by unfold B_EVAL; positivity
    exact (mul_le_mul_of_nonneg_left hb' hBLO_nn).trans (trunc_30_bound hz0 hz400)
  have hsub : |(B_EVAL : ℝ) * omega18Series 90 y - (B_EVAL : ℝ) * omega18 y| ≤ 3 := by
    have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
    rw [← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm]
    exact htrunc
  exact ((abs_sub_le _ _ _).trans (add_le_add heval' hsub)).trans (by norm_num)

theorem small_om20_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 10 om20EvenDens om20OddDens u w).toReal - (B_EVAL : ℝ) * omega20 y| ≤ 6 := by
  have hbounds := uw_small_bounds hdy hlt
  dsimp only at hbounds ⊢
  generalize hy_eq : (n : ℝ) / (dy : ℝ) = y at hbounds ⊢
  generalize hu_eq : (B_SER * (n * n)) / (4 * (dy * dy)) = u at hbounds ⊢
  generalize hw_eq : (u * u) / B_SER = w at hbounds ⊢
  rcases hbounds with ⟨_, _, hz0, hz400, hu_hi, hu_lo, hw_hi, hw_lo⟩
  have heval := evalSeriesUW_sound (by omega : 1 ≤ 10) hz0 hz400 hu_hi hu_lo hw_hi hw_lo
    om20EvenDens om20OddDens (allGeOne_sound rfl) (allGeOne_sound rfl)
  have herr_num := seriesUW_err_le_19_div_10 (nuPlus1 := 10) (by omega)
    om20EvenDens om20OddDens rfl rfl (by decide +kernel)
  have heval' :
      |(evalSeriesUW 10 om20EvenDens om20OddDens u w).toReal -
        (B_EVAL : ℝ) * (realPosHorner ((y ^ 2 / 4) ^ 2) om20EvenDens -
          ((y ^ 2 / 4) / (10 : ℝ)) * realPosHorner ((y ^ 2 / 4) ^ 2) om20OddDens)| ≤ 19 / 10 := by
    have h := heval.trans herr_num
    simp only [Nat.cast_ofNat] at h
    exact h
  have hpoly :
      realPosHorner ((y ^ 2 / 4) ^ 2) om20EvenDens -
        ((y ^ 2 / 4) / (10 : ℝ)) * realPosHorner ((y ^ 2 / 4) ^ 2) om20OddDens =
        omega20Series 90 y := by
    have h1 : om20EvenDens = evenDenList 9 0 44 := rfl
    have h2 : om20OddDens = oddDenList 9 0 44 := rfl
    rw [h1, h2]
    have hp := posHorner_pair_eq_series 9 44 (y ^ 2 / 4)
    have hnu_c : ((9 + 1 : Nat) : ℝ) = (10 : ℝ) := by norm_num
    have h90_c : 2 * (44 + 1) = 90 := rfl
    rw [hnu_c, h90_c] at hp
    rw [hp]
    unfold omega20Series besselTerm
    refine Finset.sum_congr rfl fun m _ => ?_
    have hf : (Nat.factorial 9 : ℝ) = 362880 := by norm_num [Nat.factorial]
    rw [hf]
    ring
  rw [hpoly] at heval'
  have htrunc : (B_EVAL : ℝ) * |omega20 y - omega20Series 90 y| ≤ 3 := by
    have hb := abs_omega20_sub_series_le 90 y
    have hfm := fact_mul_90_le 9 (by decide +kernel)
    have hf_val : (Nat.factorial 9 : ℝ) = 362880 := by norm_num [Nat.factorial]
    rw [hf_val] at hfm
    have h90_pos : (0 : ℝ) < (Nat.factorial 90 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 90)
    have hb' : |omega20 y - omega20Series 90 y| ≤
        (y ^ 2 / 4) ^ 90 / ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) := by
      refine hb.trans ?_
      have hrew : (y ^ 2 / 4) ^ 90 / ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) =
          (362880 * (y ^ 2 / 4) ^ 90) /
            ((Nat.factorial 90 : ℝ) * (362880 * (Nat.factorial 90 : ℝ))) := by
        field_simp [h90_pos.ne']
      rw [hrew]
      refine div_le_div_of_nonneg_left (by positivity)
        (mul_pos h90_pos (by positivity))
        (mul_le_mul_of_nonneg_left hfm h90_pos.le)
    have hBLO_nn : (0 : ℝ) ≤ (B_EVAL : ℝ) := by unfold B_EVAL; positivity
    exact (mul_le_mul_of_nonneg_left hb' hBLO_nn).trans (trunc_30_bound hz0 hz400)
  have hsub : |(B_EVAL : ℝ) * omega20Series 90 y - (B_EVAL : ℝ) * omega20 y| ≤ 3 := by
    have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
    rw [← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm]
    exact htrunc
  exact ((abs_sub_le _ _ _).trans (add_le_add heval' hsub)).trans (by norm_num)

theorem small_om22_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 11 om22EvenDens om22OddDens u w).toReal - (B_EVAL : ℝ) * omega22 y| ≤ 6 := by
  have hbounds := uw_small_bounds hdy hlt
  dsimp only at hbounds ⊢
  generalize hy_eq : (n : ℝ) / (dy : ℝ) = y at hbounds ⊢
  generalize hu_eq : (B_SER * (n * n)) / (4 * (dy * dy)) = u at hbounds ⊢
  generalize hw_eq : (u * u) / B_SER = w at hbounds ⊢
  rcases hbounds with ⟨_, _, hz0, hz400, hu_hi, hu_lo, hw_hi, hw_lo⟩
  have heval := evalSeriesUW_sound (by omega : 1 ≤ 11) hz0 hz400 hu_hi hu_lo hw_hi hw_lo
    om22EvenDens om22OddDens (allGeOne_sound rfl) (allGeOne_sound rfl)
  have herr_num := seriesUW_err_le_19_div_10 (nuPlus1 := 11) (by omega)
    om22EvenDens om22OddDens rfl rfl (by decide +kernel)
  have heval' :
      |(evalSeriesUW 11 om22EvenDens om22OddDens u w).toReal -
        (B_EVAL : ℝ) * (realPosHorner ((y ^ 2 / 4) ^ 2) om22EvenDens -
          ((y ^ 2 / 4) / (11 : ℝ)) * realPosHorner ((y ^ 2 / 4) ^ 2) om22OddDens)| ≤ 19 / 10 := by
    have h := heval.trans herr_num
    simp only [Nat.cast_ofNat] at h
    exact h
  have hpoly :
      realPosHorner ((y ^ 2 / 4) ^ 2) om22EvenDens -
        ((y ^ 2 / 4) / (11 : ℝ)) * realPosHorner ((y ^ 2 / 4) ^ 2) om22OddDens =
        omega22Series 90 y := by
    have h1 : om22EvenDens = evenDenList 10 0 44 := rfl
    have h2 : om22OddDens = oddDenList 10 0 44 := rfl
    rw [h1, h2]
    have hp := posHorner_pair_eq_series 10 44 (y ^ 2 / 4)
    have hnu_c : ((10 + 1 : Nat) : ℝ) = (11 : ℝ) := by norm_num
    have h90_c : 2 * (44 + 1) = 90 := rfl
    rw [hnu_c, h90_c] at hp
    rw [hp]
    unfold omega22Series besselTerm
    refine Finset.sum_congr rfl fun m _ => ?_
    have hf : (Nat.factorial 10 : ℝ) = 3628800 := by norm_num [Nat.factorial]
    rw [hf]
    ring
  rw [hpoly] at heval'
  have htrunc : (B_EVAL : ℝ) * |omega22 y - omega22Series 90 y| ≤ 3 := by
    have hb := abs_omega22_sub_series_le 90 y
    have hfm := fact_mul_90_le 10 (by decide +kernel)
    have hf_val : (Nat.factorial 10 : ℝ) = 3628800 := by norm_num [Nat.factorial]
    rw [hf_val] at hfm
    have h90_pos : (0 : ℝ) < (Nat.factorial 90 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 90)
    have hb' : |omega22 y - omega22Series 90 y| ≤
        (y ^ 2 / 4) ^ 90 / ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) := by
      refine hb.trans ?_
      have hrew : (y ^ 2 / 4) ^ 90 / ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) =
          (3628800 * (y ^ 2 / 4) ^ 90) /
            ((Nat.factorial 90 : ℝ) * (3628800 * (Nat.factorial 90 : ℝ))) := by
        field_simp [h90_pos.ne']
      rw [hrew]
      refine div_le_div_of_nonneg_left (by positivity)
        (mul_pos h90_pos (by positivity))
        (mul_le_mul_of_nonneg_left hfm h90_pos.le)
    have hBLO_nn : (0 : ℝ) ≤ (B_EVAL : ℝ) := by unfold B_EVAL; positivity
    exact (mul_le_mul_of_nonneg_left hb' hBLO_nn).trans (trunc_30_bound hz0 hz400)
  have hsub : |(B_EVAL : ℝ) * omega22Series 90 y - (B_EVAL : ℝ) * omega22 y| ≤ 3 := by
    have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
    rw [← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm]
    exact htrunc
  exact ((abs_sub_le _ _ _).trans (add_le_add heval' hsub)).trans (by norm_num)

theorem small_om24_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 40 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 12 om24EvenDens om24OddDens u w).toReal - (B_EVAL : ℝ) * omega24 y| ≤ 6 := by
  have hbounds := uw_small_bounds hdy hlt
  dsimp only at hbounds ⊢
  generalize hy_eq : (n : ℝ) / (dy : ℝ) = y at hbounds ⊢
  generalize hu_eq : (B_SER * (n * n)) / (4 * (dy * dy)) = u at hbounds ⊢
  generalize hw_eq : (u * u) / B_SER = w at hbounds ⊢
  rcases hbounds with ⟨_, _, hz0, hz400, hu_hi, hu_lo, hw_hi, hw_lo⟩
  have heval := evalSeriesUW_sound (by omega : 1 ≤ 12) hz0 hz400 hu_hi hu_lo hw_hi hw_lo
    om24EvenDens om24OddDens (allGeOne_sound rfl) (allGeOne_sound rfl)
  have herr_num := seriesUW_err_le_19_div_10 (nuPlus1 := 12) (by omega)
    om24EvenDens om24OddDens rfl rfl (by decide +kernel)
  have heval' :
      |(evalSeriesUW 12 om24EvenDens om24OddDens u w).toReal -
        (B_EVAL : ℝ) * (realPosHorner ((y ^ 2 / 4) ^ 2) om24EvenDens -
          ((y ^ 2 / 4) / (12 : ℝ)) * realPosHorner ((y ^ 2 / 4) ^ 2) om24OddDens)| ≤ 19 / 10 := by
    have h := heval.trans herr_num
    simp only [Nat.cast_ofNat] at h
    exact h
  have hpoly :
      realPosHorner ((y ^ 2 / 4) ^ 2) om24EvenDens -
        ((y ^ 2 / 4) / (12 : ℝ)) * realPosHorner ((y ^ 2 / 4) ^ 2) om24OddDens =
        omega24Series 90 y := by
    have h1 : om24EvenDens = evenDenList 11 0 44 := rfl
    have h2 : om24OddDens = oddDenList 11 0 44 := rfl
    rw [h1, h2]
    have hp := posHorner_pair_eq_series 11 44 (y ^ 2 / 4)
    have hnu_c : ((11 + 1 : Nat) : ℝ) = (12 : ℝ) := by norm_num
    have h90_c : 2 * (44 + 1) = 90 := rfl
    rw [hnu_c, h90_c] at hp
    rw [hp]
    unfold omega24Series besselTerm
    refine Finset.sum_congr rfl fun m _ => ?_
    have hf : (Nat.factorial 11 : ℝ) = 39916800 := by norm_num [Nat.factorial]
    rw [hf]
    ring
  rw [hpoly] at heval'
  have htrunc : (B_EVAL : ℝ) * |omega24 y - omega24Series 90 y| ≤ 3 := by
    have hb := abs_omega24_sub_series_le 90 y
    have hfm := fact_mul_90_le 11 (by decide +kernel)
    have hf_val : (Nat.factorial 11 : ℝ) = 39916800 := by norm_num [Nat.factorial]
    rw [hf_val] at hfm
    have h90_pos : (0 : ℝ) < (Nat.factorial 90 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 90)
    have hb' : |omega24 y - omega24Series 90 y| ≤
        (y ^ 2 / 4) ^ 90 / ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) := by
      refine hb.trans ?_
      have hrew : (y ^ 2 / 4) ^ 90 / ((Nat.factorial 90 : ℝ) * (Nat.factorial 90 : ℝ)) =
          (39916800 * (y ^ 2 / 4) ^ 90) /
            ((Nat.factorial 90 : ℝ) * (39916800 * (Nat.factorial 90 : ℝ))) := by
        field_simp [h90_pos.ne']
      rw [hrew]
      refine div_le_div_of_nonneg_left (by positivity)
        (mul_pos h90_pos (by positivity))
        (mul_le_mul_of_nonneg_left hfm h90_pos.le)
    have hBLO_nn : (0 : ℝ) ≤ (B_EVAL : ℝ) := by unfold B_EVAL; positivity
    exact (mul_le_mul_of_nonneg_left hb' hBLO_nn).trans (trunc_30_bound hz0 hz400)
  have hsub : |(B_EVAL : ℝ) * omega24Series 90 y - (B_EVAL : ℝ) * omega24 y| ≤ 3 := by
    have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
    rw [← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm]
    exact htrunc
  exact ((abs_sub_le _ _ _).trans (add_le_add heval' hsub)).trans (by norm_num)

end

end TruthMines.UnitDistanceDensity24D
