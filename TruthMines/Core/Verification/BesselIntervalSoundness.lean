module

public import TruthMines.Core.Verification.TrigHornerSoundness
public import TruthMines.Core.Analysis.BesselEnvelopes
public import TruthMines.Core.Verification.BesselFixedPoint

/-!
# Fixed-point Bessel interval bounds

The positive Horner evaluator splits the 30-term series at scale 2^60 into
even and odd parts. The Hankel bounds use the 2^31 output scale on [16, ∞).
The profile-specific estimates enter as hypotheses.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Verification.BesselIntervalSoundness

open TruthMines.Core.Analysis.BesselKernels
open TruthMines.Core.Analysis.BesselEnvelopes
open TruthMines.Core.Verification.KernelFixedPoint
open TruthMines.Core.Verification.BesselFixedPoint

noncomputable section

/-! ### Indexing and interval composition -/

theorem listNthNat_zero {α : Type} (xs : List α) (i : Nat) :
    listNthNat xs 0 i = xs[i]? := by
  simpa using listNthNat_eq_getElem?_sub xs 0 i (Nat.zero_le i)

theorem le_minNat_of_le {x : ℝ} {a b : Nat} (ha : x ≤ (a : ℝ)) (hb : x ≤ (b : ℝ)) :
    x ≤ (minNat a b : ℝ) := by
  unfold minNat
  split_ifs <;> assumption

theorem glue_band_nonneg (grid : ℝ) {P : ℝ → Prop} {a b c : Nat}
    (hFirst : ∀ {t : ℝ}, (a : ℝ) / grid ≤ t → t < (b : ℝ) / grid → P t)
    (hSecond : ∀ {t : ℝ}, (b : ℝ) / grid ≤ t → t < (c : ℝ) / grid → P t) :
    ∀ {t : ℝ}, (a : ℝ) / grid ≤ t → t < (c : ℝ) / grid → P t := by
  intro t ha hc
  rcases lt_or_ge t ((b : ℝ) / grid) with htb | htb
  · exact hFirst ha htb
  · exact hSecond htb hc

/-! ### Positive Horner series -/

/-- Exact real nested-ratio Horner polynomial `1 + (ζ / d₀) (1 + (ζ / d₁) (⋯))`. -/
def realPosHorner (ζ : ℝ) : List Nat → ℝ
  | [] => 1
  | d :: ds => 1 + (ζ / (d : ℝ)) * realPosHorner ζ ds

/-- Upper bound on `B_SER * realPosHorner ζ ds - evalPosHorner w ds` for `0 ≤ ζ ≤ 4096`
and `0 ≤ B_SER * ζ - w ≤ 130`. -/
def errPosHorner : List Nat → ℝ
  | [] => 0
  | d :: ds => 1 + (130 / (d : ℝ)) * realPosHorner 4096 ds + (4096 / (d : ℝ)) * errPosHorner ds

/-- Fast pure-`Nat` ceiling envelope on `realPosHorner 4096 ds`. -/
def rphUbNat : List Nat → Nat
  | [] => 1
  | d :: ds => Nat.add 1 (cdivNat (Nat.mul 4096 (rphUbNat ds)) d)

/-- Fast pure-`Nat` ceiling envelope on `errPosHorner ds`. -/
def errUbNat : List Nat → Nat
  | [] => 0
  | d :: ds =>
    Nat.add 1 (cdivNat (Nat.add (Nat.mul 130 (rphUbNat ds)) (Nat.mul 4096 (errUbNat ds))) d)

/-- Fast pure-`Bool` positivity check `∀ d ∈ ds, 1 ≤ d`. -/
def allGeOne : List Nat → Bool
  | [] => true
  | d :: ds => Nat.ble 1 d && allGeOne ds

theorem allGeOne_sound : ∀ {ds : List Nat}, allGeOne ds = true → ∀ d ∈ ds, 1 ≤ d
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
    have h1 : 0 ≤ realPosHorner 4096 ds := realPosHorner_nonneg (by norm_num) ds
    have h2 : 0 ≤ errPosHorner ds := errPosHorner_nonneg ds
    positivity

theorem realPosHorner_le_rphUbNat :
    ∀ ds : List Nat, (∀ d ∈ ds, 1 ≤ d) → realPosHorner 4096 ds ≤ (rphUbNat ds : ℝ)
  | [], _ => by simp [realPosHorner, rphUbNat]
  | d :: ds, hds => by
    have hd1 : 1 ≤ d := hds d (by simp)
    have ih := realPosHorner_le_rphUbNat ds (fun d' hd' => hds d' (List.mem_cons_of_mem d hd'))
    simp only [realPosHorner, rphUbNat, nat_add_def, nat_mul_def, Nat.cast_add, Nat.cast_one]
    refine add_le_add le_rfl ?_
    calc (4096 / (d : ℝ)) * realPosHorner 4096 ds
      _ ≤ (4096 / (d : ℝ)) * (rphUbNat ds : ℝ) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((4096 * rphUbNat ds : Nat) : ℝ) / (d : ℝ) := by push_cast; ring
      _ ≤ (cdivNat (4096 * rphUbNat ds) d : ℝ) := div_le_cdivNat _ d hd1

theorem errPosHorner_le_errUbNat :
    ∀ ds : List Nat, (∀ d ∈ ds, 1 ≤ d) → errPosHorner ds ≤ (errUbNat ds : ℝ)
  | [], _ => by simp [errPosHorner, errUbNat]
  | d :: ds, hds => by
    have hd1 : 1 ≤ d := hds d (by simp)
    have hrest : ∀ d' ∈ ds, 1 ≤ d' := fun d' hd' => hds d' (List.mem_cons_of_mem d hd')
    have hrph := realPosHorner_le_rphUbNat ds hrest
    have ih := errPosHorner_le_errUbNat ds hrest
    simp only [errPosHorner, errUbNat, nat_add_def, nat_mul_def, Nat.cast_add, Nat.cast_one]
    have h1 : (130 / (d : ℝ)) * realPosHorner 4096 ds ≤ (130 * (rphUbNat ds : ℝ)) / (d : ℝ) := by
      calc (130 / (d : ℝ)) * realPosHorner 4096 ds
        _ ≤ (130 / (d : ℝ)) * (rphUbNat ds : ℝ) := mul_le_mul_of_nonneg_left hrph (by positivity)
        _ = (130 * (rphUbNat ds : ℝ)) / (d : ℝ) := by ring
    have h2 : (4096 / (d : ℝ)) * errPosHorner ds ≤ (4096 * (errUbNat ds : ℝ)) / (d : ℝ) := by
      calc (4096 / (d : ℝ)) * errPosHorner ds
        _ ≤ (4096 / (d : ℝ)) * (errUbNat ds : ℝ) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (4096 * (errUbNat ds : ℝ)) / (d : ℝ) := by ring
    have h3 : (130 * (rphUbNat ds : ℝ)) / (d : ℝ) + (4096 * (errUbNat ds : ℝ)) / (d : ℝ) ≤
        (cdivNat (130 * rphUbNat ds + 4096 * errUbNat ds) d : ℝ) := by
      rw [← add_div]
      have hcast : 130 * (rphUbNat ds : ℝ) + 4096 * (errUbNat ds : ℝ) =
          ((130 * rphUbNat ds + 4096 * errUbNat ds : Nat) : ℝ) := by push_cast; ring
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

theorem evalPosHorner_sound {w : Nat} {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ 4096)
    (hw_hi : (w : ℝ) ≤ (B_SER : ℝ) * ζ) (hw_lo : (B_SER : ℝ) * ζ - (w : ℝ) ≤ 130) :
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
    have hR_le : realPosHorner ζ ds ≤ realPosHorner 4096 ds := realPosHorner_mono hζ0 hζ ds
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
          130 * ((B_SER : ℝ) * realPosHorner 4096 ds) +
            ((B_SER : ℝ) * 4096) * errPosHorner ds := by
      have hid :
          ((B_SER : ℝ) * ζ) * ((B_SER : ℝ) * realPosHorner ζ ds) - (w : ℝ) * (acc : ℝ) =
            ((B_SER : ℝ) * ζ - (w : ℝ)) * ((B_SER : ℝ) * realPosHorner ζ ds) +
              (w : ℝ) * ((B_SER : ℝ) * realPosHorner ζ ds - (acc : ℝ)) := by ring
      rw [hid]
      have ht1 : ((B_SER : ℝ) * ζ - (w : ℝ)) * ((B_SER : ℝ) * realPosHorner ζ ds) ≤
          130 * ((B_SER : ℝ) * realPosHorner 4096 ds) :=
        mul_le_mul hw_lo (mul_le_mul_of_nonneg_left hR_le hBS_pos.le)
          (mul_nonneg hBS_pos.le hR_nn) (by norm_num)
      have hw_4096 : (w : ℝ) ≤ (B_SER : ℝ) * 4096 :=
        hw_hi.trans (mul_le_mul_of_nonneg_left hζ hBS_pos.le)
      have ht2 : (w : ℝ) * ((B_SER : ℝ) * realPosHorner ζ ds - (acc : ℝ)) ≤
          ((B_SER : ℝ) * 4096) * errPosHorner ds :=
        mul_le_mul hw_4096 hacc_lo (by linarith) (by positivity)
      linarith
    have hquot_lo :
        (B_SER : ℝ) * ((ζ / (d : ℝ)) * realPosHorner ζ ds) -
          ((w : ℝ) * (acc : ℝ)) / ((d : ℝ) * (B_SER : ℝ)) ≤
          (130 / (d : ℝ)) * realPosHorner 4096 ds + (4096 / (d : ℝ)) * errPosHorner ds := by
      have hrew :
          (B_SER : ℝ) * ((ζ / (d : ℝ)) * realPosHorner ζ ds) -
            ((w : ℝ) * (acc : ℝ)) / ((d : ℝ) * (B_SER : ℝ)) =
          (((B_SER : ℝ) * ζ) * ((B_SER : ℝ) * realPosHorner ζ ds) - (w : ℝ) * (acc : ℝ)) /
            ((d : ℝ) * (B_SER : ℝ)) := by
        field_simp [hBS_pos.ne', hd_pos.ne']
      rw [hrew]
      calc (((B_SER : ℝ) * ζ) * ((B_SER : ℝ) * realPosHorner ζ ds) - (w : ℝ) * (acc : ℝ)) /
              ((d : ℝ) * (B_SER : ℝ))
        _ ≤ (130 * ((B_SER : ℝ) * realPosHorner 4096 ds) +
              ((B_SER : ℝ) * 4096) * errPosHorner ds) / ((d : ℝ) * (B_SER : ℝ)) :=
            div_le_div_of_nonneg_right hprod_lo hdBS_pos.le
        _ = (130 / (d : ℝ)) * realPosHorner 4096 ds + (4096 / (d : ℝ)) * errPosHorner ds := by
            field_simp [hBS_pos.ne', hd_pos.ne']
    refine ⟨?_, ?_⟩
    · linarith [hdiv.1, hquot_hi]
    · linarith [hdiv.2, hquot_lo]

/-- Combine arbitrary positive Horner enclosures at source scale `S`,
then truncate the exact signed difference by `T`. This is the arithmetic
shared by the low, middle and high precision Bessel evaluators. -/
theorem combinePositiveHorner_sound {S T out nuPlus1 u ev od0 : Nat}
    (hS : 1 ≤ S) (hT : 1 ≤ T) (hscale : (S : ℝ) / (T : ℝ) = (out : ℝ))
    (hnu : 1 ≤ nuPlus1) {z zMax evenValue oddValue oddBound evenError oddError : ℝ}
    (hz0 : 0 ≤ z) (hz : z ≤ zMax)
    (hu_hi : (u : ℝ) ≤ (S : ℝ) * z) (hu_lo : (S : ℝ) * z - (u : ℝ) ≤ 1)
    (hev_hi : (ev : ℝ) ≤ (S : ℝ) * evenValue)
    (hev_lo : (S : ℝ) * evenValue - (ev : ℝ) ≤ evenError)
    (hod0_hi : (od0 : ℝ) ≤ (S : ℝ) * oddValue)
    (hod0_lo : (S : ℝ) * oddValue - (od0 : ℝ) ≤ oddError)
    (hRodd_nn : 0 ≤ oddValue) (hRodd_le : oddValue ≤ oddBound) :
    let od := (u * od0) / (nuPlus1 * S)
    |(if Nat.ble od ev then sOfNat ((ev - od) / T)
        else (⟨true, (od - ev) / T⟩ : SInt)).toReal -
      (out : ℝ) * (evenValue - (z / (nuPlus1 : ℝ)) * oddValue)| ≤
      1 + (evenError + 1 + (oddBound + zMax * oddError) / (nuPlus1 : ℝ)) / (T : ℝ) := by
  dsimp only
  generalize hod_eq : (u * od0) / (nuPlus1 * S) = od
  have hBS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show 0 < S by omega)
  have hnu_pos : (0 : ℝ) < (nuPlus1 : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hnu)
  have hnuBS_pos : (0 : ℝ) < (nuPlus1 : ℝ) * (S : ℝ) := mul_pos hnu_pos hBS_pos
  have hnuBS_nat : 1 ≤ nuPlus1 * S := Nat.mul_pos (by omega) (by omega)
  have hdiv_od := nat_div_sub_le_one (u * od0) (nuPlus1 * S) hnuBS_nat
  rw [hod_eq] at hdiv_od
  simp only [Nat.cast_mul] at hdiv_od
  have hod_hi : (od : ℝ) ≤ (S : ℝ) * ((z / (nuPlus1 : ℝ)) * oddValue) := by
    have hprod : (u : ℝ) * (od0 : ℝ) ≤
        ((S : ℝ) * z) * ((S : ℝ) * oddValue) :=
      mul_le_mul hu_hi hod0_hi (Nat.cast_nonneg _) (mul_nonneg hBS_pos.le hz0)
    have hq : ((u : ℝ) * (od0 : ℝ)) / ((nuPlus1 : ℝ) * (S : ℝ)) ≤
        (S : ℝ) * ((z / (nuPlus1 : ℝ)) * oddValue) := by
      calc ((u : ℝ) * (od0 : ℝ)) / ((nuPlus1 : ℝ) * (S : ℝ))
        _ ≤ (((S : ℝ) * z) * ((S : ℝ) * oddValue)) /
              ((nuPlus1 : ℝ) * (S : ℝ)) :=
            div_le_div_of_nonneg_right hprod hnuBS_pos.le
        _ = (S : ℝ) * ((z / (nuPlus1 : ℝ)) * oddValue) := by
            field_simp [hBS_pos.ne', hnu_pos.ne']
    linarith [hdiv_od.1, hq]
  have hod_lo :
      (S : ℝ) * ((z / (nuPlus1 : ℝ)) * oddValue) - (od : ℝ) ≤
        1 + (oddBound + zMax * oddError) / (nuPlus1 : ℝ) := by
    have hprod_lo :
        ((S : ℝ) * z) * ((S : ℝ) * oddValue) - (u : ℝ) * (od0 : ℝ) ≤
          1 * ((S : ℝ) * oddBound) +
            ((S : ℝ) * zMax) * oddError := by
      have hid :
          ((S : ℝ) * z) * ((S : ℝ) * oddValue) - (u : ℝ) * (od0 : ℝ) =
          ((S : ℝ) * z - (u : ℝ)) * ((S : ℝ) * oddValue) +
            (u : ℝ) * ((S : ℝ) * oddValue - (od0 : ℝ)) := by ring
      rw [hid]
      have ht1 : ((S : ℝ) * z - (u : ℝ)) * ((S : ℝ) * oddValue) ≤
          1 * ((S : ℝ) * oddBound) :=
        mul_le_mul hu_lo (mul_le_mul_of_nonneg_left hRodd_le hBS_pos.le)
          (mul_nonneg hBS_pos.le hRodd_nn) zero_le_one
      have hu_max : (u : ℝ) ≤ (S : ℝ) * zMax :=
        hu_hi.trans (mul_le_mul_of_nonneg_left hz hBS_pos.le)
      have ht2 : (u : ℝ) * ((S : ℝ) * oddValue - (od0 : ℝ)) ≤
          ((S : ℝ) * zMax) * oddError :=
        mul_le_mul hu_max hod0_lo (sub_nonneg.mpr hod0_hi)
          (mul_nonneg hBS_pos.le (hz0.trans hz))
      linarith
    have hq_lo :
        (S : ℝ) * ((z / (nuPlus1 : ℝ)) * oddValue) -
          ((u : ℝ) * (od0 : ℝ)) / ((nuPlus1 : ℝ) * (S : ℝ)) ≤
        (oddBound + zMax * oddError) / (nuPlus1 : ℝ) := by
      have hrew :
          (S : ℝ) * ((z / (nuPlus1 : ℝ)) * oddValue) -
            ((u : ℝ) * (od0 : ℝ)) / ((nuPlus1 : ℝ) * (S : ℝ)) =
          (((S : ℝ) * z) * ((S : ℝ) * oddValue) - (u : ℝ) * (od0 : ℝ)) /
            ((nuPlus1 : ℝ) * (S : ℝ)) := by
        field_simp [hBS_pos.ne', hnu_pos.ne']
      rw [hrew]
      calc (((S : ℝ) * z) * ((S : ℝ) * oddValue) - (u : ℝ) * (od0 : ℝ)) /
              ((nuPlus1 : ℝ) * (S : ℝ))
        _ ≤ (1 * ((S : ℝ) * oddBound) +
              ((S : ℝ) * zMax) * oddError) / ((nuPlus1 : ℝ) * (S : ℝ)) :=
            div_le_div_of_nonneg_right hprod_lo hnuBS_pos.le
        _ = (oddBound + zMax * oddError) / (nuPlus1 : ℝ) := by
            field_simp [hBS_pos.ne', hnu_pos.ne']
    linarith [hdiv_od.2, hq_lo]
  have hres_div :
      |(if Nat.ble od ev then sOfNat ((ev - od) / T)
        else (⟨true, (od - ev) / T⟩ : SInt)).toReal -
        ((ev : ℝ) - (od : ℝ)) / (T : ℝ)| ≤ 1 := by
    have he : (if Nat.ble od ev then sOfNat ((ev - od) / T)
        else (⟨true, (od - ev) / T⟩ : SInt)) = sTdivNat (sDiffNat ev od) T := by
      unfold sDiffNat
      split_ifs <;> rfl
    rw [he, ← sDiffNat_toReal]
    exact abs_sTdivNat_sub_div_le _ hT
  have hSTL_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hzMax_0 : 0 ≤ zMax := hz0.trans hz
  have hdiff_err :
      |((ev : ℝ) - (od : ℝ)) / (T : ℝ) -
        (out : ℝ) * (evenValue -
          (z / (nuPlus1 : ℝ)) * oddValue)| ≤
      (evenError + 1 +
        (oddBound + zMax * oddError) / (nuPlus1 : ℝ)) /
        (T : ℝ) := by
    have hrew :
        ((ev : ℝ) - (od : ℝ)) / (T : ℝ) -
          (out : ℝ) * (evenValue -
            (z / (nuPlus1 : ℝ)) * oddValue) =
        (((ev : ℝ) - (S : ℝ) * evenValue) -
          ((od : ℝ) - (S : ℝ) * ((z / (nuPlus1 : ℝ)) * oddValue))) /
          (T : ℝ) := by
      rw [← hscale]; field_simp [hSTL_pos.ne', hnu_pos.ne']; ring
    rw [hrew, abs_div, abs_of_pos hSTL_pos]
    refine div_le_div_of_nonneg_right ?_ hSTL_pos.le
    have hE1 : 0 ≤ evenError := by linarith
    have hEodd : 0 ≤ oddError := by linarith
    have hB : 0 ≤ oddBound := hRodd_nn.trans hRodd_le
    have hE2 : 0 ≤ (oddBound + zMax * oddError) / (nuPlus1 : ℝ) := by positivity
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  exact (abs_sub_le _ _ _).trans (add_le_add hres_div hdiff_err)

theorem evalSeriesUW_sound {nuPlus1 u w : Nat} (hnu : 1 ≤ nuPlus1)
    {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 64)
    (hu_hi : (u : ℝ) ≤ (B_SER : ℝ) * z) (hu_lo : (B_SER : ℝ) * z - (u : ℝ) ≤ 1)
    (hw_hi : (w : ℝ) ≤ (B_SER : ℝ) * z ^ 2) (hw_lo : (B_SER : ℝ) * z ^ 2 - (w : ℝ) ≤ 130)
    (evenDens oddDens : List Nat)
    (heven : ∀ d ∈ evenDens, 1 ≤ d) (hodd : ∀ d ∈ oddDens, 1 ≤ d) :
    |(evalSeriesUW nuPlus1 evenDens oddDens u w).toReal -
      (B_LO : ℝ) * (realPosHorner (z ^ 2) evenDens -
        (z / (nuPlus1 : ℝ)) * realPosHorner (z ^ 2) oddDens)| ≤
      1 + (errPosHorner evenDens + 1 +
            (realPosHorner 4096 oddDens + 64 * errPosHorner oddDens) / (nuPlus1 : ℝ)) /
          (SER_TO_LO : ℝ) := by
  have hz2_0 : 0 ≤ z ^ 2 := sq_nonneg z
  have hz2_le : z ^ 2 ≤ 4096 := by nlinarith
  rcases evalPosHorner_sound hz2_0 hz2_le hw_hi hw_lo evenDens heven with ⟨hev_hi, hev_lo⟩
  rcases evalPosHorner_sound hz2_0 hz2_le hw_hi hw_lo oddDens hodd with ⟨hod0_hi, hod0_lo⟩
  unfold evalSeriesUW
  dsimp only
  generalize hev_eq : evalPosHorner w evenDens = ev at hev_hi hev_lo ⊢
  generalize hod0_eq : evalPosHorner w oddDens = od0 at hod0_hi hod0_lo ⊢
  simp only [nat_mul_def, nat_div_def, nat_sub_def]
  exact combinePositiveHorner_sound
    (S := B_SER) (T := SER_TO_LO) (out := B_LO) (zMax := 64)
    (oddBound := realPosHorner 4096 oddDens)
    (by unfold B_SER; omega) (by unfold SER_TO_LO; omega)
    (by unfold B_SER SER_TO_LO B_LO; norm_num) hnu hz0 hz hu_hi hu_lo
    hev_hi hev_lo hod0_hi hod0_lo
    (realPosHorner_nonneg hz2_0 oddDens) (realPosHorner_mono hz2_0 hz2_le oddDens)

def checkSeriesErrUb (nuPlus1 : Nat) (evenDens oddDens : List Nat) : Bool :=
  Nat.ble
    (Nat.mul 10
      (Nat.add (Nat.add (errUbNat evenDens) 1)
        (cdivNat (Nat.add (rphUbNat oddDens) (Nat.mul 64 (errUbNat oddDens))) nuPlus1)))
    (Nat.mul 9 SER_TO_LO)

private theorem seriesUW_err_le_19_div_10 {nuPlus1 : Nat} (hnu : 1 ≤ nuPlus1)
    (evenDens oddDens : List Nat)
    (heven : allGeOne evenDens = true) (hodd : allGeOne oddDens = true)
    (hcheck : checkSeriesErrUb nuPlus1 evenDens oddDens = true) :
    1 + (errPosHorner evenDens + 1 +
          (realPosHorner 4096 oddDens + 64 * errPosHorner oddDens) / (nuPlus1 : ℝ)) /
        (SER_TO_LO : ℝ) ≤ 19 / 10 := by
  have he1 := errPosHorner_le_errUbNat evenDens (allGeOne_sound heven)
  have hr2 := realPosHorner_le_rphUbNat oddDens (allGeOne_sound hodd)
  have he2 := errPosHorner_le_errUbNat oddDens (allGeOne_sound hodd)
  have hnu_pos : (0 : ℝ) < (nuPlus1 : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hnu)
  have hSTL_pos : (0 : ℝ) < (SER_TO_LO : ℝ) := by unfold SER_TO_LO; positivity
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
      9 * (SER_TO_LO : ℝ) := by exact_mod_cast hcheck
  have hnum : (errPosHorner evenDens + 1 +
      (realPosHorner 4096 oddDens + 64 * errPosHorner oddDens) / (nuPlus1 : ℝ)) /
      (SER_TO_LO : ℝ) ≤ 9 / 10 := by
    rw [div_le_iff₀ hSTL_pos]
    linarith
  linarith

/-! ### Parametric Even/Odd Subseries Identity for `ν ∈ {0, 1, 2}` -/

def evenDenList (ν : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | k, n + 1 =>
    ((2 * k + 1) * (2 * k + 2) * (2 * k + 1 + ν) * (2 * k + 2 + ν)) :: evenDenList ν (k + 1) n

def oddDenList (ν : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | k, n + 1 =>
    ((2 * k + 2) * (2 * k + 3) * (2 * k + 2 + ν) * (2 * k + 3 + ν)) :: oddDenList ν (k + 1) n

def besselTerm (ν m : Nat) (z : ℝ) : ℝ :=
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

theorem posHorner_pair_eq_series (ν n : Nat) (z : ℝ) :
    realPosHorner (z ^ 2) (evenDenList ν 0 n) -
      (z / ((ν + 1 : Nat) : ℝ)) * realPosHorner (z ^ 2) (oddDenList ν 0 n) =
      ∑ m ∈ Finset.range (2 * (n + 1)), (-1 : ℝ) ^ m * besselTerm ν m z := by
  have hev := evenDenList_horner_eq ν z n 0
  rw [Nat.mul_zero, besselTerm_zero, one_mul] at hev
  have hod := oddDenList_horner_eq ν z n 0
  rw [Nat.mul_zero, Nat.zero_add, besselTerm_one] at hod
  simp only [Nat.zero_add] at hev hod
  rw [hev, hod, ← Finset.sum_sub_distrib, alternating_pair_sum_eq]

theorem uw_small_bounds {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 16 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let z : ℝ := y ^ 2 / 4
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    0 ≤ y ∧ y < 16 ∧ 0 ≤ z ∧ z ≤ 64 ∧
    (u : ℝ) ≤ (B_SER : ℝ) * z ∧ (B_SER : ℝ) * z - (u : ℝ) ≤ 1 ∧
    (w : ℝ) ≤ (B_SER : ℝ) * z ^ 2 ∧ (B_SER : ℝ) * z ^ 2 - (w : ℝ) ≤ 130 := by
  dsimp only
  have hdy_pos : (0 : ℝ) < (dy : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hdy)
  have hy0 : 0 ≤ (n : ℝ) / (dy : ℝ) := div_nonneg (Nat.cast_nonneg n) hdy_pos.le
  have hy16 : (n : ℝ) / (dy : ℝ) < 16 := by
    rw [div_lt_iff₀ hdy_pos]
    exact_mod_cast hlt
  have hz0 : 0 ≤ ((n : ℝ) / (dy : ℝ)) ^ 2 / 4 := by positivity
  have hz64 : ((n : ℝ) / (dy : ℝ)) ^ 2 / 4 ≤ 64 := by nlinarith
  have hden_nat : 1 ≤ 4 * (dy * dy) := by nlinarith
  have hdiv_u := nat_div_sub_le_one (B_SER * (n * n)) (4 * (dy * dy)) hden_nat
  have hu_ident :
      ((B_SER * (n * n) : Nat) : ℝ) / ((4 * (dy * dy) : Nat) : ℝ) =
        (B_SER : ℝ) * (((n : ℝ) / (dy : ℝ)) ^ 2 / 4) := by
    push_cast
    field_simp [hdy_pos.ne']
  rw [hu_ident] at hdiv_u
  generalize hu_eq : (B_SER * (n * n)) / (4 * (dy * dy)) = u at hdiv_u ⊢
  generalize hz_eq : ((n : ℝ) / (dy : ℝ)) ^ 2 / 4 = z at hdiv_u hz0 hz64 ⊢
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
  have hsq_lo : (B_SER : ℝ) * z ^ 2 - ((u : ℝ) * (u : ℝ)) / (B_SER : ℝ) ≤ 128 := by
    have hrew : (B_SER : ℝ) * z ^ 2 - ((u : ℝ) * (u : ℝ)) / (B_SER : ℝ) =
        (((B_SER : ℝ) * z - (u : ℝ)) * ((B_SER : ℝ) * z + (u : ℝ))) / (B_SER : ℝ) := by
      field_simp [hBS_pos.ne']; ring
    rw [hrew, div_le_iff₀ hBS_pos]
    have hsum : (B_SER : ℝ) * z + (u : ℝ) ≤ 128 * (B_SER : ℝ) := by nlinarith
    nlinarith [hdiv_u.1, hdiv_u.2]
  exact ⟨hy0, hy16, hz0, hz64, hu_hi, hu_lo,
    by linarith [hdiv_w.1, hsq_hi], by linarith [hdiv_w.2, hsq_lo]⟩

def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.mul (Nat.add n 1) (factNat n)

theorem factNat_eq : ∀ n : Nat, factNat n = Nat.factorial n
  | 0 => rfl
  | n + 1 => by simp [factNat, Nat.factorial_succ, factNat_eq n]

private theorem fact30_trunc_ble :
    Nat.ble (Nat.mul (Nat.mul 20 B_LO) (Nat.pow 64 30))
            (Nat.mul (factNat 30) (factNat 30)) = true := by
  decide +kernel

private theorem fact30_trunc_nat :
    20 * B_LO * 64 ^ 30 ≤ Nat.factorial 30 * Nat.factorial 30 := by
  have h := Nat.ble_eq.mp fact30_trunc_ble
  simp only [nat_mul_def, factNat_eq] at h
  exact h

private theorem trunc30_bound {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 64) :
    (B_LO : ℝ) * (z ^ 30 / ((Nat.factorial 30 : ℝ) * (Nat.factorial 30 : ℝ))) ≤ 1 / 20 := by
  have hz30 : z ^ 30 ≤ (64 : ℝ) ^ 30 := pow_le_pow_left₀ hz0 hz 30
  have hnat : (20 : ℝ) * (B_LO : ℝ) * (64 : ℝ) ^ 30 ≤
      (Nat.factorial 30 : ℝ) * (Nat.factorial 30 : ℝ) := by
    exact_mod_cast fact30_trunc_nat
  have hf_pos : (0 : ℝ) < (Nat.factorial 30 : ℝ) * (Nat.factorial 30 : ℝ) := by
    have h30 : (0 : ℝ) < (Nat.factorial 30 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 30)
    exact mul_pos h30 h30
  have hBLO_nn : (0 : ℝ) ≤ (B_LO : ℝ) := by unfold B_LO; positivity
  have hmul : 20 * ((B_LO : ℝ) * z ^ 30) ≤ (Nat.factorial 30 : ℝ) * (Nat.factorial 30 : ℝ) := by
    calc 20 * ((B_LO : ℝ) * z ^ 30)
      _ ≤ 20 * ((B_LO : ℝ) * (64 : ℝ) ^ 30) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz30 hBLO_nn) (by norm_num)
      _ = 20 * (B_LO : ℝ) * (64 : ℝ) ^ 30 := by ring
      _ ≤ (Nat.factorial 30 : ℝ) * (Nat.factorial 30 : ℝ) := hnat
  rw [mul_div_assoc', div_le_iff₀ hf_pos]
  calc (B_LO : ℝ) * z ^ 30
    _ = (1 / 20) * (20 * ((B_LO : ℝ) * z ^ 30)) := by ring
    _ ≤ (1 / 20) * ((Nat.factorial 30 : ℝ) * (Nat.factorial 30 : ℝ)) :=
        mul_le_mul_of_nonneg_left hmul (by norm_num)

/-- The 30-term truncation and integer rounding errors together cost at most two units. -/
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
      (B_LO : ℝ) * f y| ≤ 2 := by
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
  have ht := (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) B_LO)).trans
    (trunc30_bound hz0 hz64)
  refine (abs_sub_le _ _ _).trans ((add_le_add heval ?_).trans
    (show (19 : ℝ) / 10 + 1 / 20 ≤ 2 by norm_num))
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_sub_comm]
  exact ht

theorem small_j0_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 16 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 1 j0EvenDens j0OddDens u w).toReal - (B_LO : ℝ) * besselJ 0 y| ≤ 2 := by
  refine small_series_sound 0 (besselJ 0) 1 (by norm_num) (by decide +kernel)
    ?_ rfl rfl (by decide +kernel) hdy hlt
  intro x
  simpa only [besselJ0Series, Nat.add_zero, mul_one, one_mul, pow_two] using
    abs_besselJ_zero_sub_series_le 30 x

theorem small_om4_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 16 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 2 om4EvenDens om4OddDens u w).toReal - (B_LO : ℝ) * omega4 y| ≤ 2 := by
  refine small_series_sound 1 omega4 1 (by norm_num) (by decide +kernel)
    ?_ rfl rfl (by decide +kernel) hdy hlt
  intro x
  simpa only [omega4Series, mul_one, one_mul] using abs_omega4_sub_series_le 30 x

/-- Recover the first Bessel order on any positive grid from the small-argument Ω₄ value. -/
theorem small_j1_of_om4 {n grid : Nat} (hg : 1 ≤ grid) (hlt : n < 16 * grid)
    {v : SInt} (hv : |v.toReal - (B_LO : ℝ) * omega4 ((n : ℝ) / grid)| ≤ 2) :
    |(sTdivNat (sMulNat v n) (2 * grid)).toReal -
      (B_LO : ℝ) * besselJ 1 ((n : ℝ) / grid)| ≤ 17 := by
  have ht := abs_sTdivNat_sub_div_le (sMulNat v n) (by omega : 1 ≤ 2 * grid)
  rw [sMulNat_toReal] at ht
  have hg' : (0 : ℝ) < grid := by exact_mod_cast Nat.succ_le_iff.mp hg
  have hhalf : (n : ℝ) / grid / 2 ≤ 8 := by
    rw [div_le_iff₀ (by norm_num), div_le_iff₀ hg']
    have h : (n : ℝ) < 16 * grid := by exact_mod_cast hlt
    linarith
  refine (abs_sub_le _ _ _).trans ((add_le_add ht ?_).trans
    (show (1 : ℝ) + 16 ≤ 17 by norm_num))
  have hid : besselJ 1 ((n : ℝ) / grid) =
      ((n : ℝ) / grid / 2) * omega4 ((n : ℝ) / grid) := by
    linarith [mul_omega4_eq_two_besselJ_one ((n : ℝ) / grid)]
  rw [hid]
  have hrew : v.toReal * (n : ℝ) / ((2 * grid : Nat) : ℝ) -
      (B_LO : ℝ) * ((n : ℝ) / grid / 2 * omega4 ((n : ℝ) / grid)) =
      (n : ℝ) / grid / 2 * (v.toReal - (B_LO : ℝ) * omega4 ((n : ℝ) / grid)) := by
    push_cast
    field_simp
  rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul hhalf hv (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- Recover the second Bessel order by subtracting the two series values. -/
theorem small_j2_of_om4_j0 {x : ℝ} {v j : SInt}
    (hv : |v.toReal - (B_LO : ℝ) * omega4 x| ≤ 2)
    (hj : |j.toReal - (B_LO : ℝ) * besselJ 0 x| ≤ 2) :
    |(sAdd v (sNeg j)).toReal - (B_LO : ℝ) * besselJ 2 x| ≤ 4 := by
  have hid : besselJ 2 x = omega4 x - besselJ 0 x := by
    linarith [omega4_eq_besselJ_zero_add_two x]
  rw [sAdd_toReal, sNeg_toReal, hid, mul_sub, ← sub_eq_add_neg, sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add hv hj).trans (by norm_num))

/-! ### Reciprocal powers and Hankel polynomials -/

theorem bilinear_err {x X y Y ex ey bx by_ : ℝ}
    (hx : |x - X| ≤ ex) (hy : |y - Y| ≤ ey) (hby : |y| ≤ by_) (hbX : |X| ≤ bx) :
    |x * y - X * Y| ≤ ex * by_ + bx * ey := by
  have hid : x * y - X * Y = (x - X) * y + X * (y - Y) := by ring
  rw [hid]
  calc |(x - X) * y + X * (y - Y)|
    _ ≤ |(x - X) * y| + |X * (y - Y)| := abs_add_le _ _
    _ = |x - X| * |y| + |X| * |y - Y| := by rw [abs_mul, abs_mul]
    _ ≤ ex * by_ + bx * ey :=
        add_le_add (mul_le_mul hx hby (abs_nonneg _) ((abs_nonneg _).trans hx))
                   (mul_le_mul hbX hy (abs_nonneg _) ((abs_nonneg _).trans hbX))

/-- A fixed-point recurrence step at any positive natural scale.
The recurrence identity belongs to the caller's actual special
function values; this proof is solely the shared signed arithmetic. -/
theorem scaledRecurrenceStep_sound {scale coeff invY2 : Nat}
    {y yMinSq vPrev vCurr vNext ePrev eCurr diffUb : ℝ}
    (hscale : 1 ≤ scale) (hy_pos : 0 < y)
    (hrec : y ^ 2 * vNext = (coeff : ℝ) * (vCurr - vPrev))
    {omPrev omCurr : SInt}
    (homCurr_err : |omCurr.toReal - (scale : ℝ) * vCurr| ≤ eCurr)
    (homPrev_err : |omPrev.toReal - (scale : ℝ) * vPrev| ≤ ePrev)
    (hiy2_hi : (invY2 : ℝ) ≤ (scale : ℝ) / y ^ 2)
    (hiy2_lo : (scale : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_ub : (invY2 : ℝ) ≤ (scale : ℝ) / yMinSq)
    (hdiff_ub : |(scale : ℝ) * (vCurr - vPrev)| ≤ diffUb) :
    |(sTdivNat (sMulNat (sAdd omCurr (sNeg omPrev)) (coeff * invY2)) scale).toReal -
      (scale : ℝ) * vNext| ≤
      1 + (coeff : ℝ) *
        ((eCurr + ePrev) * ((scale : ℝ) / yMinSq) + 2 * diffUb) /
          (scale : ℝ) := by
  have hBLO_pos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast (show 0 < scale by omega)
  have ht := abs_sTdivNat_sub_div_le (sMulNat (sAdd omCurr (sNeg omPrev)) (coeff * invY2)) hscale
  rw [sMulNat_toReal, sAdd_toReal, sNeg_toReal] at ht
  simp only [Nat.cast_mul] at ht
  have hdiff_err :
      |(omCurr.toReal + -omPrev.toReal) -
        (scale : ℝ) * (vCurr - vPrev)| ≤ eCurr + ePrev := by
    have h : (omCurr.toReal + -omPrev.toReal) -
          (scale : ℝ) * (vCurr - vPrev) =
        (omCurr.toReal - (scale : ℝ) * vCurr) -
          (omPrev.toReal - (scale : ℝ) * vPrev) := by ring
    rw [h]
    linarith [abs_sub (omCurr.toReal - (scale : ℝ) * vCurr)
      (omPrev.toReal - (scale : ℝ) * vPrev)]
  have hiy2_err : |(invY2 : ℝ) - (scale : ℝ) / y ^ 2| ≤ 2 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hiy2_abs : |(invY2 : ℝ)| ≤ (scale : ℝ) / yMinSq := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hiy2_ub
  have hbi := bilinear_err hdiff_err hiy2_err hiy2_abs hdiff_ub
  have hom_id : vNext =
      (coeff : ℝ) * (vCurr - vPrev) / y ^ 2 := by
    rw [eq_div_iff (sq_pos_of_pos hy_pos).ne', mul_comm, hrec]
  have hq :
      |((omCurr.toReal + -omPrev.toReal) * ((coeff : ℝ) * (invY2 : ℝ))) /
          (scale : ℝ) - (scale : ℝ) * vNext| ≤
      (coeff : ℝ) *
        ((eCurr + ePrev) * ((scale : ℝ) / yMinSq) + 2 * diffUb) /
          (scale : ℝ) := by
    rw [hom_id]
    have hrew :
        ((omCurr.toReal + -omPrev.toReal) * ((coeff : ℝ) * (invY2 : ℝ))) /
            (scale : ℝ) -
          (scale : ℝ) * ((coeff : ℝ) *
            (vCurr - vPrev) / y ^ 2) =
        (coeff : ℝ) *
          ((omCurr.toReal + -omPrev.toReal) * (invY2 : ℝ) -
            ((scale : ℝ) * (vCurr - vPrev)) *
              ((scale : ℝ) / y ^ 2)) / (scale : ℝ) := by
      field_simp [hBLO_pos.ne', hy_pos.ne']
    rw [hrew, abs_div, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg coeff), abs_of_pos hBLO_pos]
    have hbi' :
        |(omCurr.toReal + -omPrev.toReal) * (invY2 : ℝ) -
          ((scale : ℝ) * (vCurr - vPrev)) *
            ((scale : ℝ) / y ^ 2)| ≤
          (eCurr + ePrev) * ((scale : ℝ) / yMinSq) + 2 * diffUb := by
      linarith [hbi]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbi' (Nat.cast_nonneg _)) hBLO_pos.le
  exact (abs_sub_le _ _ _).trans (add_le_add ht hq)

theorem inv_powers_sound {n dy : Nat} (hdy : 1 ≤ dy) (h16 : 16 * dy ≤ n) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let invY : Nat := (B_LO * dy) / n
    let invY2 : Nat := (invY * invY) / B_LO
    let invY3 : Nat := (invY2 * invY) / B_LO
    let invY4 : Nat := (invY2 * invY2) / B_LO
    let invY5 : Nat := (invY4 * invY) / B_LO
    let invSqrtY : Nat := Nat.sqrt (((B_LO * B_LO) * dy) / n)
    16 ≤ y ∧ 4 ≤ Real.sqrt y ∧
    (invY : ℝ) ≤ (B_LO : ℝ) / y ∧ (B_LO : ℝ) / y - (invY : ℝ) ≤ 1 ∧ (invY : ℝ) ≤ (B_LO : ℝ) / 16 ∧
    (invY2 : ℝ) ≤ (B_LO : ℝ) / y ^ 2 ∧ (B_LO : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2 ∧ (invY2 : ℝ) ≤ (B_LO : ℝ) / 256 ∧
    (invY3 : ℝ) ≤ (B_LO : ℝ) / y ^ 3 ∧ (B_LO : ℝ) / y ^ 3 - (invY3 : ℝ) ≤ 2 ∧
    (invY4 : ℝ) ≤ (B_LO : ℝ) / y ^ 4 ∧ (B_LO : ℝ) / y ^ 4 - (invY4 : ℝ) ≤ 2 ∧
    (invY5 : ℝ) ≤ (B_LO : ℝ) / y ^ 5 ∧ (B_LO : ℝ) / y ^ 5 - (invY5 : ℝ) ≤ 2 ∧
    (invSqrtY : ℝ) ≤ (B_LO : ℝ) / Real.sqrt y ∧
    (B_LO : ℝ) / Real.sqrt y - (invSqrtY : ℝ) ≤ 1 ∧
    (invSqrtY : ℝ) ≤ (B_LO : ℝ) / 4 := by
  dsimp only
  have hn1 : 1 ≤ n := by omega
  have hdy_pos : (0 : ℝ) < (dy : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hdy)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn1)
  have hy16 : 16 ≤ (n : ℝ) / (dy : ℝ) := by
    rw [le_div_iff₀ hdy_pos]; exact_mod_cast h16
  have hd1 := nat_div_sub_le_one (B_LO * dy) n hn1
  have hid1 : ((B_LO * dy : Nat) : ℝ) / (n : ℝ) = (B_LO : ℝ) / ((n : ℝ) / (dy : ℝ)) := by
    push_cast; field_simp [hdy_pos.ne', hn_pos.ne']
  rw [hid1] at hd1
  have hd_sq := nat_div_sub_le_one ((B_LO * B_LO) * dy) n hn1
  have hy_pos0 : 0 < (n : ℝ) / (dy : ℝ) := lt_of_lt_of_le (by norm_num) hy16
  have hid_sq : ((((B_LO * B_LO) * dy : Nat) : ℝ) / (n : ℝ)) =
      ((B_LO : ℝ) / Real.sqrt ((n : ℝ) / (dy : ℝ))) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hy_pos0.le]
    push_cast; field_simp [hdy_pos.ne', hn_pos.ne']
  rw [hid_sq] at hd_sq
  generalize hy_eq : (n : ℝ) / (dy : ℝ) = y at hy16 hy_pos0 hd1 hd_sq ⊢
  generalize hiy1_eq : (B_LO * dy) / n = invY at hd1 ⊢
  generalize hmsq_eq : ((B_LO * B_LO) * dy) / n = M_sq at hd_sq ⊢
  have hsq4 : 4 ≤ Real.sqrt y := by
    calc (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt y := Real.sqrt_le_sqrt (by linarith)
  have hsq_pos : 0 < Real.sqrt y := lt_of_lt_of_le (by norm_num) hsq4
  have hBLO_nat : 1 ≤ B_LO := by unfold B_LO; omega
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; positivity
  have hiy_hi : (invY : ℝ) ≤ (B_LO : ℝ) / y := by linarith [hd1.1]
  have hiy_lo : (B_LO : ℝ) / y - (invY : ℝ) ≤ 1 := hd1.2
  have hBy_16 : (B_LO : ℝ) / y ≤ (B_LO : ℝ) / 16 :=
    div_le_div_of_nonneg_left hBLO_pos.le (by norm_num) hy16
  have hiy_16 : (invY : ℝ) ≤ (B_LO : ℝ) / 16 := hiy_hi.trans hBy_16
  have hd2 := nat_div_sub_le_one (invY * invY) B_LO hBLO_nat
  generalize hiy2_eq : (invY * invY) / B_LO = invY2 at hd2 ⊢
  simp only [Nat.cast_mul] at hd2
  have hiy2_hi : (invY2 : ℝ) ≤ (B_LO : ℝ) / y ^ 2 := by
    have hmul : (invY : ℝ) * (invY : ℝ) ≤ ((B_LO : ℝ) / y) * ((B_LO : ℝ) / y) :=
      mul_le_mul hiy_hi hiy_hi (Nat.cast_nonneg _) (div_nonneg hBLO_pos.le hy_pos0.le)
    have hq : ((invY : ℝ) * (invY : ℝ)) / (B_LO : ℝ) ≤ (B_LO : ℝ) / y ^ 2 := by
      calc ((invY : ℝ) * (invY : ℝ)) / (B_LO : ℝ)
        _ ≤ (((B_LO : ℝ) / y) * ((B_LO : ℝ) / y)) / (B_LO : ℝ) :=
            div_le_div_of_nonneg_right hmul hBLO_pos.le
        _ = (B_LO : ℝ) / y ^ 2 := by field_simp [hBLO_pos.ne', hy_pos0.ne']
    linarith [hd2.1, hq]
  have hiy2_lo : (B_LO : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2 := by
    have hq : (B_LO : ℝ) / y ^ 2 - ((invY : ℝ) * (invY : ℝ)) / (B_LO : ℝ) ≤ 1 := by
      have hrew : (B_LO : ℝ) / y ^ 2 - ((invY : ℝ) * (invY : ℝ)) / (B_LO : ℝ) =
          (((B_LO : ℝ) / y - (invY : ℝ)) * ((B_LO : ℝ) / y + (invY : ℝ))) / (B_LO : ℝ) := by
        field_simp [hBLO_pos.ne', hy_pos0.ne']; ring
      rw [hrew, div_le_iff₀ hBLO_pos]
      nlinarith [hd1.1, hd1.2]
    linarith [hd2.2, hq]
  have hy2_ge : (256 : ℝ) ≤ y ^ 2 := by
    calc (256 : ℝ) = 16 ^ 2 := by norm_num
      _ ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy16 2
  have hBy2_256 : (B_LO : ℝ) / y ^ 2 ≤ (B_LO : ℝ) / 256 :=
    div_le_div_of_nonneg_left hBLO_pos.le (by norm_num) hy2_ge
  have hiy2_256 : (invY2 : ℝ) ≤ (B_LO : ℝ) / 256 := hiy2_hi.trans hBy2_256
  have hd3 := nat_div_sub_le_one (invY2 * invY) B_LO hBLO_nat
  generalize hiy3_eq : (invY2 * invY) / B_LO = invY3 at hd3 ⊢
  simp only [Nat.cast_mul] at hd3
  have hiy3_hi : (invY3 : ℝ) ≤ (B_LO : ℝ) / y ^ 3 := by
    have hmul : (invY2 : ℝ) * (invY : ℝ) ≤ ((B_LO : ℝ) / y ^ 2) * ((B_LO : ℝ) / y) :=
      mul_le_mul hiy2_hi hiy_hi (Nat.cast_nonneg _) (by positivity)
    have hq : ((invY2 : ℝ) * (invY : ℝ)) / (B_LO : ℝ) ≤ (B_LO : ℝ) / y ^ 3 := by
      calc ((invY2 : ℝ) * (invY : ℝ)) / (B_LO : ℝ)
        _ ≤ (((B_LO : ℝ) / y ^ 2) * ((B_LO : ℝ) / y)) / (B_LO : ℝ) :=
            div_le_div_of_nonneg_right hmul hBLO_pos.le
        _ = (B_LO : ℝ) / y ^ 3 := by field_simp [hBLO_pos.ne', hy_pos0.ne']
    linarith [hd3.1, hq]
  have hiy3_lo : (B_LO : ℝ) / y ^ 3 - (invY3 : ℝ) ≤ 2 := by
    have hq : (B_LO : ℝ) / y ^ 3 - ((invY2 : ℝ) * (invY : ℝ)) / (B_LO : ℝ) ≤ 1 := by
      have hrew : (B_LO : ℝ) / y ^ 3 - ((invY2 : ℝ) * (invY : ℝ)) / (B_LO : ℝ) =
          (((B_LO : ℝ) / y ^ 2 - (invY2 : ℝ)) * ((B_LO : ℝ) / y) +
            (invY2 : ℝ) * ((B_LO : ℝ) / y - (invY : ℝ))) / (B_LO : ℝ) := by
        field_simp [hBLO_pos.ne', hy_pos0.ne']; ring
      rw [hrew, div_le_iff₀ hBLO_pos]
      have ht1 : ((B_LO : ℝ) / y ^ 2 - (invY2 : ℝ)) * ((B_LO : ℝ) / y) ≤ 2 * ((B_LO : ℝ) / 16) :=
        mul_le_mul hiy2_lo hBy_16 (by positivity) (by norm_num)
      have ht2 : (invY2 : ℝ) * ((B_LO : ℝ) / y - (invY : ℝ)) ≤ ((B_LO : ℝ) / 256) * 1 :=
        mul_le_mul hiy2_256 hiy_lo (by linarith) (by positivity)
      linarith
    linarith [hd3.2, hq]
  have hd4 := nat_div_sub_le_one (invY2 * invY2) B_LO hBLO_nat
  generalize hiy4_eq : (invY2 * invY2) / B_LO = invY4 at hd4 ⊢
  simp only [Nat.cast_mul] at hd4
  have hiy4_hi : (invY4 : ℝ) ≤ (B_LO : ℝ) / y ^ 4 := by
    have hmul : (invY2 : ℝ) * (invY2 : ℝ) ≤ ((B_LO : ℝ) / y ^ 2) * ((B_LO : ℝ) / y ^ 2) :=
      mul_le_mul hiy2_hi hiy2_hi (Nat.cast_nonneg _) (by positivity)
    have hq : ((invY2 : ℝ) * (invY2 : ℝ)) / (B_LO : ℝ) ≤ (B_LO : ℝ) / y ^ 4 := by
      calc ((invY2 : ℝ) * (invY2 : ℝ)) / (B_LO : ℝ)
        _ ≤ (((B_LO : ℝ) / y ^ 2) * ((B_LO : ℝ) / y ^ 2)) / (B_LO : ℝ) :=
            div_le_div_of_nonneg_right hmul hBLO_pos.le
        _ = (B_LO : ℝ) / y ^ 4 := by field_simp [hBLO_pos.ne', hy_pos0.ne']
    linarith [hd4.1, hq]
  have hiy4_lo : (B_LO : ℝ) / y ^ 4 - (invY4 : ℝ) ≤ 2 := by
    have hq : (B_LO : ℝ) / y ^ 4 - ((invY2 : ℝ) * (invY2 : ℝ)) / (B_LO : ℝ) ≤ 1 := by
      have hrew : (B_LO : ℝ) / y ^ 4 - ((invY2 : ℝ) * (invY2 : ℝ)) / (B_LO : ℝ) =
          (((B_LO : ℝ) / y ^ 2 - (invY2 : ℝ)) * ((B_LO : ℝ) / y ^ 2 + (invY2 : ℝ))) / (B_LO : ℝ) := by
        field_simp [hBLO_pos.ne', hy_pos0.ne']; ring
      rw [hrew, div_le_iff₀ hBLO_pos]
      have hsum : (B_LO : ℝ) / y ^ 2 + (invY2 : ℝ) ≤ 2 * ((B_LO : ℝ) / 256) := by linarith
      have ht : ((B_LO : ℝ) / y ^ 2 - (invY2 : ℝ)) * ((B_LO : ℝ) / y ^ 2 + (invY2 : ℝ)) ≤
          2 * (2 * ((B_LO : ℝ) / 256)) :=
        mul_le_mul hiy2_lo hsum (by positivity) (by norm_num)
      linarith
    linarith [hd4.2, hq]
  have hBy4 : (B_LO : ℝ) / y ^ 4 ≤ (B_LO : ℝ) / 256 := by
    refine div_le_div_of_nonneg_left hBLO_pos.le (by norm_num) ?_
    have : (16 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy16 4
    linarith
  have hiy4_256 : (invY4 : ℝ) ≤ (B_LO : ℝ) / 256 := hiy4_hi.trans hBy4
  have hd5 := nat_div_sub_le_one (invY4 * invY) B_LO hBLO_nat
  generalize hiy5_eq : (invY4 * invY) / B_LO = invY5 at hd5 ⊢
  simp only [Nat.cast_mul] at hd5
  have hiy5_hi : (invY5 : ℝ) ≤ (B_LO : ℝ) / y ^ 5 := by
    have hmul : (invY4 : ℝ) * (invY : ℝ) ≤ ((B_LO : ℝ) / y ^ 4) * ((B_LO : ℝ) / y) :=
      mul_le_mul hiy4_hi hiy_hi (Nat.cast_nonneg _) (by positivity)
    have hq : ((invY4 : ℝ) * (invY : ℝ)) / (B_LO : ℝ) ≤ (B_LO : ℝ) / y ^ 5 := by
      calc ((invY4 : ℝ) * (invY : ℝ)) / (B_LO : ℝ)
        _ ≤ (((B_LO : ℝ) / y ^ 4) * ((B_LO : ℝ) / y)) / (B_LO : ℝ) :=
            div_le_div_of_nonneg_right hmul hBLO_pos.le
        _ = (B_LO : ℝ) / y ^ 5 := by field_simp [hBLO_pos.ne', hy_pos0.ne']
    linarith [hd5.1, hq]
  have hiy5_lo : (B_LO : ℝ) / y ^ 5 - (invY5 : ℝ) ≤ 2 := by
    have hq : (B_LO : ℝ) / y ^ 5 - ((invY4 : ℝ) * (invY : ℝ)) / (B_LO : ℝ) ≤ 1 := by
      have hrew : (B_LO : ℝ) / y ^ 5 - ((invY4 : ℝ) * (invY : ℝ)) / (B_LO : ℝ) =
          (((B_LO : ℝ) / y ^ 4 - (invY4 : ℝ)) * ((B_LO : ℝ) / y) +
            (invY4 : ℝ) * ((B_LO : ℝ) / y - (invY : ℝ))) / (B_LO : ℝ) := by
        field_simp [hBLO_pos.ne', hy_pos0.ne']; ring
      rw [hrew, div_le_iff₀ hBLO_pos]
      have ht1 : ((B_LO : ℝ) / y ^ 4 - (invY4 : ℝ)) * ((B_LO : ℝ) / y) ≤ 2 * ((B_LO : ℝ) / 16) :=
        mul_le_mul hiy4_lo hBy_16 (by positivity) (by norm_num)
      have ht2 : (invY4 : ℝ) * ((B_LO : ℝ) / y - (invY : ℝ)) ≤ ((B_LO : ℝ) / 256) * 1 :=
        mul_le_mul hiy4_256 hiy_lo (by linarith) (by positivity)
      linarith
    linarith [hd5.2, hq]
  have hsq_le_nat : Nat.sqrt M_sq * Nat.sqrt M_sq ≤ M_sq := Nat.sqrt_le M_sq
  have hsq_lt_nat : M_sq + 1 ≤ (Nat.sqrt M_sq + 1) * (Nat.sqrt M_sq + 1) :=
    Nat.succ_le_of_lt (Nat.lt_succ_sqrt M_sq)
  generalize hisq_eq : Nat.sqrt M_sq = invSqrtY at hsq_le_nat hsq_lt_nat ⊢
  have hsq_le_real : (invSqrtY : ℝ) ^ 2 ≤ ((B_LO : ℝ) / Real.sqrt y) ^ 2 := by
    have h1 : (invSqrtY : ℝ) ^ 2 ≤ (M_sq : ℝ) := by rw [sq]; exact_mod_cast hsq_le_nat
    linarith [hd_sq.1]
  have hsq_ge_real : ((B_LO : ℝ) / Real.sqrt y) ^ 2 ≤ ((invSqrtY : ℝ) + 1) ^ 2 := by
    have h1 : (M_sq : ℝ) + 1 ≤ ((invSqrtY : ℝ) + 1) ^ 2 := by rw [sq]; exact_mod_cast hsq_lt_nat
    linarith [hd_sq.2]
  have hisq_hi : (invSqrtY : ℝ) ≤ (B_LO : ℝ) / Real.sqrt y :=
    (abs_le_of_sq_le_sq' hsq_le_real (div_nonneg hBLO_pos.le hsq_pos.le)).2
  have hisq_lo : (B_LO : ℝ) / Real.sqrt y - (invSqrtY : ℝ) ≤ 1 := by
    have h : (B_LO : ℝ) / Real.sqrt y ≤ (invSqrtY : ℝ) + 1 :=
      (abs_le_of_sq_le_sq' hsq_ge_real (by positivity)).2
    linarith
  have hisq_4 : (invSqrtY : ℝ) ≤ (B_LO : ℝ) / 4 :=
    hisq_hi.trans (div_le_div_of_nonneg_left hBLO_pos.le (by norm_num) hsq4)
  exact ⟨hy16, hsq4, hiy_hi, hiy_lo, hiy_16, hiy2_hi, hiy2_lo, hiy2_256,
    hiy3_hi, hiy3_lo, hiy4_hi, hiy4_lo, hiy5_hi, hiy5_lo, hisq_hi, hisq_lo, hisq_4⟩

theorem hankelPQ_sInt_sound {invY invY2 invY3 invY4 invY5 : Nat} {y : ℝ}
    (hy16 : 16 ≤ y)
    (hiy_hi : (invY : ℝ) ≤ (B_LO : ℝ) / y) (hiy_lo : (B_LO : ℝ) / y - (invY : ℝ) ≤ 1)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_LO : ℝ) / y ^ 2) (hiy2_lo : (B_LO : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy3_hi : (invY3 : ℝ) ≤ (B_LO : ℝ) / y ^ 3) (hiy3_lo : (B_LO : ℝ) / y ^ 3 - (invY3 : ℝ) ≤ 2)
    (hiy4_hi : (invY4 : ℝ) ≤ (B_LO : ℝ) / y ^ 4) (hiy4_lo : (B_LO : ℝ) / y ^ 4 - (invY4 : ℝ) ≤ 2)
    (hiy5_hi : (invY5 : ℝ) ≤ (B_LO : ℝ) / y ^ 5) (hiy5_lo : (B_LO : ℝ) / y ^ 5 - (invY5 : ℝ) ≤ 2) :
    |(sAdd (sOfNat (B_LO + (15 * invY2) / 128))
           (sNeg (sOfNat ((4725 * invY4) / 32768)))).toReal -
      (B_LO : ℝ) * hankelP1 y| ≤ 2 ∧
    |(sAdd (sOfNat ((3 * invY) / 8 + (72765 * invY5) / 262144))
           (sNeg (sOfNat ((105 * invY3) / 1024)))).toReal -
      (B_LO : ℝ) * hankelQ1 y| ≤ 3 ∧
    |(sAdd (sOfNat (B_LO + (10395 * invY4) / 32768))
           (sNeg (sOfNat ((105 * invY2) / 128)))).toReal -
      (B_LO : ℝ) * hankelP2 y| ≤ 3 ∧
    |(sAdd (sOfNat ((15 * invY) / 8 + (315 * invY3) / 1024))
           (sNeg (sOfNat ((135135 * invY5) / 262144)))).toReal -
      (B_LO : ℝ) * hankelQ2 y| ≤ 5 ∧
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
      |(sAdd (sOfNat (B_LO + (15 * invY2) / 128))
             (sNeg (sOfNat ((4725 * invY4) / 32768)))).toReal -
        (B_LO : ℝ) * hankelP1 y| ≤ 2 := by
    simp only [sAdd_toReal, sNeg_toReal, sOfNat_toReal, Nat.cast_add]
    unfold hankelP1
    have hd_a := nat_div_sub_le_one (15 * invY2) 128 (by omega)
    have hd_b := nat_div_sub_le_one (4725 * invY4) 32768 (by omega)
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hd_a hd_b
    have hexp : (B_LO : ℝ) * (1 + 15 / (128 * y ^ 2) - 4725 / (32768 * y ^ 4)) =
        (B_LO : ℝ) + (15 / 128) * ((B_LO : ℝ) / y ^ 2) -
          (4725 / 32768) * ((B_LO : ℝ) / y ^ 4) := by ring
    rw [hexp, abs_le]; exact ⟨by linarith, by linarith⟩
  have hq1 :
      |(sAdd (sOfNat ((3 * invY) / 8 + (72765 * invY5) / 262144))
             (sNeg (sOfNat ((105 * invY3) / 1024)))).toReal -
        (B_LO : ℝ) * hankelQ1 y| ≤ 3 := by
    simp only [sAdd_toReal, sNeg_toReal, sOfNat_toReal, Nat.cast_add]
    unfold hankelQ1
    have hd_a := nat_div_sub_le_one (3 * invY) 8 (by omega)
    have hd_b := nat_div_sub_le_one (72765 * invY5) 262144 (by omega)
    have hd_c := nat_div_sub_le_one (105 * invY3) 1024 (by omega)
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hd_a hd_b hd_c
    have hexp : (B_LO : ℝ) * (3 / (8 * y) - 105 / (1024 * y ^ 3) + 72765 / (262144 * y ^ 5)) =
        (3 / 8) * ((B_LO : ℝ) / y) + (72765 / 262144) * ((B_LO : ℝ) / y ^ 5) -
          (105 / 1024) * ((B_LO : ℝ) / y ^ 3) := by ring
    rw [hexp, abs_le]; exact ⟨by linarith, by linarith⟩
  have hp2 :
      |(sAdd (sOfNat (B_LO + (10395 * invY4) / 32768))
             (sNeg (sOfNat ((105 * invY2) / 128)))).toReal -
        (B_LO : ℝ) * hankelP2 y| ≤ 3 := by
    simp only [sAdd_toReal, sNeg_toReal, sOfNat_toReal, Nat.cast_add]
    unfold hankelP2
    have hd_a := nat_div_sub_le_one (10395 * invY4) 32768 (by omega)
    have hd_b := nat_div_sub_le_one (105 * invY2) 128 (by omega)
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hd_a hd_b
    have hexp : (B_LO : ℝ) * (1 - 105 / (128 * y ^ 2) + 10395 / (32768 * y ^ 4)) =
        (B_LO : ℝ) + (10395 / 32768) * ((B_LO : ℝ) / y ^ 4) -
          (105 / 128) * ((B_LO : ℝ) / y ^ 2) := by ring
    rw [hexp, abs_le]; exact ⟨by linarith, by linarith⟩
  have hq2 :
      |(sAdd (sOfNat ((15 * invY) / 8 + (315 * invY3) / 1024))
             (sNeg (sOfNat ((135135 * invY5) / 262144)))).toReal -
        (B_LO : ℝ) * hankelQ2 y| ≤ 5 := by
    simp only [sAdd_toReal, sNeg_toReal, sOfNat_toReal, Nat.cast_add]
    unfold hankelQ2
    have hd_a := nat_div_sub_le_one (15 * invY) 8 (by omega)
    have hd_b := nat_div_sub_le_one (315 * invY3) 1024 (by omega)
    have hd_c := nat_div_sub_le_one (135135 * invY5) 262144 (by omega)
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hd_a hd_b hd_c
    have hexp : (B_LO : ℝ) * (15 / (8 * y) + 315 / (1024 * y ^ 3) - 135135 / (262144 * y ^ 5)) =
        (15 / 8) * ((B_LO : ℝ) / y) + (315 / 1024) * ((B_LO : ℝ) / y ^ 3) -
          (135135 / 262144) * ((B_LO : ℝ) / y ^ 5) := by ring
    rw [hexp, abs_le]; exact ⟨by linarith, by linarith⟩
  have hp1_abs : |hankelP1 y| ≤ 17 / 16 := by
    unfold hankelP1
    have h1 : 0 ≤ 15 / (128 * y ^ 2) := by positivity
    have h2 : 15 / (128 * y ^ 2) ≤ 15 / (128 * 256) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h3 : 0 ≤ 4725 / (32768 * y ^ 4) := by positivity
    have h4 : 4725 / (32768 * y ^ 4) ≤ 4725 / (32768 * 65536) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    rw [abs_le]; constructor <;> linarith
  have hq1_abs : |hankelQ1 y| ≤ 1 / 32 := by
    unfold hankelQ1
    have h1 : 0 ≤ 3 / (8 * y) := by positivity
    have h2 : 3 / (8 * y) ≤ 3 / (8 * 16) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h3 : 0 ≤ 105 / (1024 * y ^ 3) := by positivity
    have h4 : 105 / (1024 * y ^ 3) ≤ 105 / (1024 * 4096) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h5 : 0 ≤ 72765 / (262144 * y ^ 5) := by positivity
    have h6 : 72765 / (262144 * y ^ 5) ≤ 72765 / (262144 * 1048576) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    rw [abs_le]; constructor <;> linarith
  have hp2_abs : |hankelP2 y| ≤ 17 / 16 := by
    unfold hankelP2
    have h1 : 0 ≤ 105 / (128 * y ^ 2) := by positivity
    have h2 : 105 / (128 * y ^ 2) ≤ 105 / (128 * 256) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h3 : 0 ≤ 10395 / (32768 * y ^ 4) := by positivity
    have h4 : 10395 / (32768 * y ^ 4) ≤ 10395 / (32768 * 65536) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    rw [abs_le]; constructor <;> linarith
  have hq2_abs : |hankelQ2 y| ≤ 1 / 8 := by
    unfold hankelQ2
    have h1 : 0 ≤ 15 / (8 * y) := by positivity
    have h2 : 15 / (8 * y) ≤ 15 / (8 * 16) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h3 : 0 ≤ 315 / (1024 * y ^ 3) := by positivity
    have h4 : 315 / (1024 * y ^ 3) ≤ 315 / (1024 * 4096) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h5 : 0 ≤ 135135 / (262144 * y ^ 5) := by positivity
    have h6 : 135135 / (262144 * y ^ 5) ≤ 135135 / (262144 * 1048576) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    rw [abs_le]; constructor <;> linarith
  exact ⟨hp1, hq1, hp2, hq2, hp1_abs, hq1_abs, hp2_abs, hq2_abs⟩

theorem hankelH1_sInt_sound {p1 q1 sVal cVal : SInt} {y : ℝ}
    (hp1_err : |p1.toReal - (B_LO : ℝ) * hankelP1 y| ≤ 2)
    (hq1_err : |q1.toReal - (B_LO : ℝ) * hankelQ1 y| ≤ 3)
    (hp1_abs : |hankelP1 y| ≤ 17 / 16) (hq1_abs : |hankelQ1 y| ≤ 1 / 32)
    (hsVal_abs : |sVal.toReal| ≤ (B_LO : ℝ)) (hcVal_abs : |cVal.toReal| ≤ (B_LO : ℝ))
    (hsin_err : |sVal.toReal - (B_LO : ℝ) * Real.sin y| ≤ 5)
    (hcos_err : |cVal.toReal - (B_LO : ℝ) * Real.cos y| ≤ 5) :
    |(sTdivNat (sMulNat (sAdd (sMul (sAdd (sNeg p1) q1) cVal) (sMul (sAdd p1 q1) sVal))
                        HANKEL_AMP_HI) (B_HI * B_LO)).toReal -
      (B_LO : ℝ) * hankelH1 y| ≤ 15 ∧
    |hankelH1 y| ≤ 2 := by
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; positivity
  have hBHI_pos : (0 : ℝ) < (B_HI : ℝ) := by unfold B_HI; positivity
  have hamp_eq : ((HANKEL_AMP_HI : ℝ) / (B_HI : ℝ)) = hankelAmp := by
    unfold HANKEL_AMP_HI B_HI hankelAmp; norm_num
  have hamp_le : hankelAmp ≤ 3 / 5 := by unfold hankelAmp; norm_num
  have hamp_pos : 0 < hankelAmp := by unfold hankelAmp; norm_num
  have ha_err : |(-p1.toReal + q1.toReal) - (B_LO : ℝ) * (-hankelP1 y + hankelQ1 y)| ≤ 5 := by
    have h : (-p1.toReal + q1.toReal) - (B_LO : ℝ) * (-hankelP1 y + hankelQ1 y) =
        -(p1.toReal - (B_LO : ℝ) * hankelP1 y) + (q1.toReal - (B_LO : ℝ) * hankelQ1 y) := by ring
    rw [h]; linarith [abs_add_le (-(p1.toReal - (B_LO : ℝ) * hankelP1 y))
      (q1.toReal - (B_LO : ℝ) * hankelQ1 y), abs_neg (p1.toReal - (B_LO : ℝ) * hankelP1 y)]
  have hb_err : |(p1.toReal + q1.toReal) - (B_LO : ℝ) * (hankelP1 y + hankelQ1 y)| ≤ 5 := by
    have h : (p1.toReal + q1.toReal) - (B_LO : ℝ) * (hankelP1 y + hankelQ1 y) =
        (p1.toReal - (B_LO : ℝ) * hankelP1 y) + (q1.toReal - (B_LO : ℝ) * hankelQ1 y) := by ring
    rw [h]; linarith [abs_add_le (p1.toReal - (B_LO : ℝ) * hankelP1 y)
      (q1.toReal - (B_LO : ℝ) * hankelQ1 y)]
  have ha_raw : |-hankelP1 y + hankelQ1 y| ≤ 35 / 32 := by
    linarith [abs_add_le (-hankelP1 y) (hankelQ1 y), abs_neg (hankelP1 y)]
  have hb_raw : |hankelP1 y + hankelQ1 y| ≤ 35 / 32 := by
    linarith [abs_add_le (hankelP1 y) (hankelQ1 y)]
  have ha_abs : |(B_LO : ℝ) * (-hankelP1 y + hankelQ1 y)| ≤ (35 / 32) * (B_LO : ℝ) := by
    rw [abs_mul, abs_of_pos hBLO_pos]; nlinarith
  have hb_abs : |(B_LO : ℝ) * (hankelP1 y + hankelQ1 y)| ≤ (35 / 32) * (B_LO : ℝ) := by
    rw [abs_mul, abs_of_pos hBLO_pos]; nlinarith
  have hm1 := bilinear_err ha_err hcos_err hcVal_abs ha_abs
  have hm2 := bilinear_err hb_err hsin_err hsVal_abs hb_abs
  generalize hh1I_eq : sAdd (sMul (sAdd (sNeg p1) q1) cVal) (sMul (sAdd p1 q1) sVal) = h1Inner
  have hh1Inner_err :
      |h1Inner.toReal - (B_LO : ℝ) ^ 2 *
        ((-hankelP1 y + hankelQ1 y) * Real.cos y + (hankelP1 y + hankelQ1 y) * Real.sin y)| ≤
      22 * (B_LO : ℝ) := by
    rw [← hh1I_eq]
    simp only [sAdd_toReal, sMul_toReal, sNeg_toReal]
    have hrew :
        (-p1.toReal + q1.toReal) * cVal.toReal + (p1.toReal + q1.toReal) * sVal.toReal -
          (B_LO : ℝ) ^ 2 *
            ((-hankelP1 y + hankelQ1 y) * Real.cos y + (hankelP1 y + hankelQ1 y) * Real.sin y) =
        ((-p1.toReal + q1.toReal) * cVal.toReal -
          ((B_LO : ℝ) * (-hankelP1 y + hankelQ1 y)) * ((B_LO : ℝ) * Real.cos y)) +
        ((p1.toReal + q1.toReal) * sVal.toReal -
          ((B_LO : ℝ) * (hankelP1 y + hankelQ1 y)) * ((B_LO : ℝ) * Real.sin y)) := by ring
    rw [hrew]
    have hsum := abs_add_le
      ((-p1.toReal + q1.toReal) * cVal.toReal -
        ((B_LO : ℝ) * (-hankelP1 y + hankelQ1 y)) * ((B_LO : ℝ) * Real.cos y))
      ((p1.toReal + q1.toReal) * sVal.toReal -
        ((B_LO : ℝ) * (hankelP1 y + hankelQ1 y)) * ((B_LO : ℝ) * Real.sin y))
    linarith
  have hBHIBLO_nat : 1 ≤ B_HI * B_LO := by unfold B_HI B_LO; omega
  have ht := abs_sTdivNat_sub_div_le (sMulNat h1Inner HANKEL_AMP_HI) hBHIBLO_nat
  rw [sMulNat_toReal, Nat.cast_mul] at ht
  have hq :
      |(h1Inner.toReal * (HANKEL_AMP_HI : ℝ)) / ((B_HI : ℝ) * (B_LO : ℝ)) -
        (B_LO : ℝ) * hankelH1 y| ≤ 66 / 5 := by
    unfold hankelH1
    have hrew :
        (h1Inner.toReal * (HANKEL_AMP_HI : ℝ)) / ((B_HI : ℝ) * (B_LO : ℝ)) -
          (B_LO : ℝ) * (hankelAmp *
            ((-hankelP1 y + hankelQ1 y) * Real.cos y + (hankelP1 y + hankelQ1 y) * Real.sin y)) =
        hankelAmp *
          ((h1Inner.toReal - (B_LO : ℝ) ^ 2 *
            ((-hankelP1 y + hankelQ1 y) * Real.cos y + (hankelP1 y + hankelQ1 y) * Real.sin y)) /
            (B_LO : ℝ)) := by
      rw [← hamp_eq]; field_simp [hBHI_pos.ne', hBLO_pos.ne']
    rw [hrew, abs_mul, abs_of_pos hamp_pos, abs_div, abs_of_pos hBLO_pos]
    have hdiv := (div_le_iff₀ hBLO_pos).mpr hh1Inner_err
    nlinarith
  have hH1_abs : |hankelH1 y| ≤ 2 := by
    unfold hankelH1
    rw [abs_mul, abs_of_pos hamp_pos]
    have h1 : |(-hankelP1 y + hankelQ1 y) * Real.cos y| ≤ 35 / 32 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one y)).trans ha_raw
    have h2 : |(hankelP1 y + hankelQ1 y) * Real.sin y| ≤ 35 / 32 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one y)).trans hb_raw
    have h12 := abs_add_le ((-hankelP1 y + hankelQ1 y) * Real.cos y)
                           ((hankelP1 y + hankelQ1 y) * Real.sin y)
    nlinarith
  exact ⟨((abs_sub_le _ _ _).trans (add_le_add ht hq)).trans (by norm_num), hH1_abs⟩

theorem hankelH2_sInt_sound {p2 q2 sVal cVal : SInt} {y : ℝ}
    (hp2_err : |p2.toReal - (B_LO : ℝ) * hankelP2 y| ≤ 3)
    (hq2_err : |q2.toReal - (B_LO : ℝ) * hankelQ2 y| ≤ 5)
    (hp2_abs : |hankelP2 y| ≤ 17 / 16) (hq2_abs : |hankelQ2 y| ≤ 1 / 8)
    (hsVal_abs : |sVal.toReal| ≤ (B_LO : ℝ)) (hcVal_abs : |cVal.toReal| ≤ (B_LO : ℝ))
    (hsin_err : |sVal.toReal - (B_LO : ℝ) * Real.sin y| ≤ 5)
    (hcos_err : |cVal.toReal - (B_LO : ℝ) * Real.cos y| ≤ 5) :
    |(sTdivNat (sMulNat (sAdd (sMul (sAdd (sNeg p2) (sNeg q2)) cVal) (sMul (sAdd (sNeg p2) q2) sVal))
                        HANKEL_AMP_HI) (B_HI * B_LO)).toReal -
      (B_LO : ℝ) * hankelH2 y| ≤ 18 ∧
    |hankelH2 y| ≤ 2 := by
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; positivity
  have hBHI_pos : (0 : ℝ) < (B_HI : ℝ) := by unfold B_HI; positivity
  have hamp_eq : ((HANKEL_AMP_HI : ℝ) / (B_HI : ℝ)) = hankelAmp := by
    unfold HANKEL_AMP_HI B_HI hankelAmp; norm_num
  have hamp_le : hankelAmp ≤ 3 / 5 := by unfold hankelAmp; norm_num
  have hamp_pos : 0 < hankelAmp := by unfold hankelAmp; norm_num
  have ha_err : |(-p2.toReal + -q2.toReal) - (B_LO : ℝ) * (-hankelP2 y - hankelQ2 y)| ≤ 8 := by
    have h : (-p2.toReal + -q2.toReal) - (B_LO : ℝ) * (-hankelP2 y - hankelQ2 y) =
        -(p2.toReal - (B_LO : ℝ) * hankelP2 y) - (q2.toReal - (B_LO : ℝ) * hankelQ2 y) := by ring
    rw [h]; linarith [abs_sub (-(p2.toReal - (B_LO : ℝ) * hankelP2 y))
      (q2.toReal - (B_LO : ℝ) * hankelQ2 y), abs_neg (p2.toReal - (B_LO : ℝ) * hankelP2 y)]
  have hb_err : |(-p2.toReal + q2.toReal) - (B_LO : ℝ) * (-hankelP2 y + hankelQ2 y)| ≤ 8 := by
    have h : (-p2.toReal + q2.toReal) - (B_LO : ℝ) * (-hankelP2 y + hankelQ2 y) =
        -(p2.toReal - (B_LO : ℝ) * hankelP2 y) + (q2.toReal - (B_LO : ℝ) * hankelQ2 y) := by ring
    rw [h]; linarith [abs_add_le (-(p2.toReal - (B_LO : ℝ) * hankelP2 y))
      (q2.toReal - (B_LO : ℝ) * hankelQ2 y), abs_neg (p2.toReal - (B_LO : ℝ) * hankelP2 y)]
  have ha_raw : |-hankelP2 y - hankelQ2 y| ≤ 19 / 16 := by
    linarith [abs_sub (-hankelP2 y) (hankelQ2 y), abs_neg (hankelP2 y)]
  have hb_raw : |-hankelP2 y + hankelQ2 y| ≤ 19 / 16 := by
    linarith [abs_add_le (-hankelP2 y) (hankelQ2 y), abs_neg (hankelP2 y)]
  have ha_abs : |(B_LO : ℝ) * (-hankelP2 y - hankelQ2 y)| ≤ (19 / 16) * (B_LO : ℝ) := by
    rw [abs_mul, abs_of_pos hBLO_pos]; nlinarith
  have hb_abs : |(B_LO : ℝ) * (-hankelP2 y + hankelQ2 y)| ≤ (19 / 16) * (B_LO : ℝ) := by
    rw [abs_mul, abs_of_pos hBLO_pos]; nlinarith
  have hm1 := bilinear_err ha_err hcos_err hcVal_abs ha_abs
  have hm2 := bilinear_err hb_err hsin_err hsVal_abs hb_abs
  generalize hh2I_eq : sAdd (sMul (sAdd (sNeg p2) (sNeg q2)) cVal) (sMul (sAdd (sNeg p2) q2) sVal) = h2Inner
  have hh2Inner_err :
      |h2Inner.toReal - (B_LO : ℝ) ^ 2 *
        ((-hankelP2 y - hankelQ2 y) * Real.cos y + (-hankelP2 y + hankelQ2 y) * Real.sin y)| ≤
      28 * (B_LO : ℝ) := by
    rw [← hh2I_eq]
    simp only [sAdd_toReal, sMul_toReal, sNeg_toReal]
    have hrew :
        (-p2.toReal + -q2.toReal) * cVal.toReal + (-p2.toReal + q2.toReal) * sVal.toReal -
          (B_LO : ℝ) ^ 2 *
            ((-hankelP2 y - hankelQ2 y) * Real.cos y + (-hankelP2 y + hankelQ2 y) * Real.sin y) =
        ((-p2.toReal + -q2.toReal) * cVal.toReal -
          ((B_LO : ℝ) * (-hankelP2 y - hankelQ2 y)) * ((B_LO : ℝ) * Real.cos y)) +
        ((-p2.toReal + q2.toReal) * sVal.toReal -
          ((B_LO : ℝ) * (-hankelP2 y + hankelQ2 y)) * ((B_LO : ℝ) * Real.sin y)) := by ring
    rw [hrew]
    have hsum := abs_add_le
      ((-p2.toReal + -q2.toReal) * cVal.toReal -
        ((B_LO : ℝ) * (-hankelP2 y - hankelQ2 y)) * ((B_LO : ℝ) * Real.cos y))
      ((-p2.toReal + q2.toReal) * sVal.toReal -
        ((B_LO : ℝ) * (-hankelP2 y + hankelQ2 y)) * ((B_LO : ℝ) * Real.sin y))
    linarith
  have hBHIBLO_nat : 1 ≤ B_HI * B_LO := by unfold B_HI B_LO; omega
  have ht := abs_sTdivNat_sub_div_le (sMulNat h2Inner HANKEL_AMP_HI) hBHIBLO_nat
  rw [sMulNat_toReal, Nat.cast_mul] at ht
  have hq :
      |(h2Inner.toReal * (HANKEL_AMP_HI : ℝ)) / ((B_HI : ℝ) * (B_LO : ℝ)) -
        (B_LO : ℝ) * hankelH2 y| ≤ 84 / 5 := by
    unfold hankelH2
    have hrew :
        (h2Inner.toReal * (HANKEL_AMP_HI : ℝ)) / ((B_HI : ℝ) * (B_LO : ℝ)) -
          (B_LO : ℝ) * (hankelAmp *
            ((-hankelP2 y - hankelQ2 y) * Real.cos y + (-hankelP2 y + hankelQ2 y) * Real.sin y)) =
        hankelAmp *
          ((h2Inner.toReal - (B_LO : ℝ) ^ 2 *
            ((-hankelP2 y - hankelQ2 y) * Real.cos y + (-hankelP2 y + hankelQ2 y) * Real.sin y)) /
            (B_LO : ℝ)) := by
      rw [← hamp_eq]; field_simp [hBHI_pos.ne', hBLO_pos.ne']
    rw [hrew, abs_mul, abs_of_pos hamp_pos, abs_div, abs_of_pos hBLO_pos]
    have hdiv := (div_le_iff₀ hBLO_pos).mpr hh2Inner_err
    nlinarith
  have hH2_abs : |hankelH2 y| ≤ 2 := by
    unfold hankelH2
    rw [abs_mul, abs_of_pos hamp_pos]
    have h1 : |(-hankelP2 y - hankelQ2 y) * Real.cos y| ≤ 19 / 16 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one y)).trans ha_raw
    have h2 : |(-hankelP2 y + hankelQ2 y) * Real.sin y| ≤ 19 / 16 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one y)).trans hb_raw
    have h12 := abs_add_le ((-hankelP2 y - hankelQ2 y) * Real.cos y)
                           ((-hankelP2 y + hankelQ2 y) * Real.sin y)
    nlinarith
  exact ⟨((abs_sub_le _ _ _).trans (add_le_add ht hq)).trans (by norm_num), hH2_abs⟩

theorem hankelOut_j1_sound {h1 : SInt} {invSqrtY : Nat} {y : ℝ}
    (hy16 : 16 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hh1_err : |h1.toReal - (B_LO : ℝ) * hankelH1 y| ≤ 15)
    (hH1_abs : |hankelH1 y| ≤ 2)
    (hisq_hi : (invSqrtY : ℝ) ≤ (B_LO : ℝ) / Real.sqrt y)
    (hisq_lo : (B_LO : ℝ) / Real.sqrt y - (invSqrtY : ℝ) ≤ 1)
    (hisq_4 : (invSqrtY : ℝ) ≤ (B_LO : ℝ) / 4) :
    |(sTdivNat (sMulNat h1 invSqrtY) B_LO).toReal - (B_LO : ℝ) * besselJ 1 y| ≤ 100 := by
  have hBLO_nat : 1 ≤ B_LO := by unfold B_LO; omega
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; positivity
  have hsq_pos : 0 < Real.sqrt y := lt_of_lt_of_le (by norm_num) hsq4
  have hisq_err : |(invSqrtY : ℝ) - (B_LO : ℝ) / Real.sqrt y| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hisq_abs : |(invSqrtY : ℝ)| ≤ (B_LO : ℝ) / 4 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hisq_4
  have hBH1_abs : |(B_LO : ℝ) * hankelH1 y| ≤ 2 * (B_LO : ℝ) := by
    rw [abs_mul, abs_of_pos hBLO_pos]; nlinarith
  have ht := abs_sTdivNat_sub_div_le (sMulNat h1 invSqrtY) hBLO_nat
  rw [sMulNat_toReal] at ht
  have hbi := bilinear_err hh1_err hisq_err hisq_abs hBH1_abs
  have hq :
      |(h1.toReal * (invSqrtY : ℝ)) / (B_LO : ℝ) - (B_LO : ℝ) * (hankelH1 y / Real.sqrt y)| ≤ 6 := by
    have hrew :
        (h1.toReal * (invSqrtY : ℝ)) / (B_LO : ℝ) - (B_LO : ℝ) * (hankelH1 y / Real.sqrt y) =
        (h1.toReal * (invSqrtY : ℝ) - ((B_LO : ℝ) * hankelH1 y) * ((B_LO : ℝ) / Real.sqrt y)) /
          (B_LO : ℝ) := by
      field_simp [hBLO_pos.ne', hsq_pos.ne']
    rw [hrew, abs_div, abs_of_pos hBLO_pos, div_le_iff₀ hBLO_pos]
    linarith
  have hwkb :
      |(B_LO : ℝ) * (hankelH1 y / Real.sqrt y) - (B_LO : ℝ) * besselJ 1 y| ≤ 81 := by
    rw [← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm]
    have hdiv_wkb : |besselJ 1 y - hankelH1 y / Real.sqrt y| ≤ 3 / 80000000 := by
      have hrew : besselJ 1 y - hankelH1 y / Real.sqrt y =
          (Real.sqrt y * besselJ 1 y - hankelH1 y) / Real.sqrt y := by
        field_simp [hsq_pos.ne']
      rw [hrew, abs_div, abs_of_pos hsq_pos]
      calc |Real.sqrt y * besselJ 1 y - hankelH1 y| / Real.sqrt y
        _ ≤ (3 / 20000000) / Real.sqrt y :=
            div_le_div_of_nonneg_right (abs_sqrt_mul_besselJ_one_sub_hankelH1_le hy16) hsq_pos.le
        _ ≤ (3 / 20000000) / 4 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq4
        _ = 3 / 80000000 := by norm_num
    calc (B_LO : ℝ) * |besselJ 1 y - hankelH1 y / Real.sqrt y|
      _ ≤ (B_LO : ℝ) * (3 / 80000000) := mul_le_mul_of_nonneg_left hdiv_wkb hBLO_pos.le
      _ ≤ 81 := by unfold B_LO; norm_num
  exact (((abs_sub_le _ _ _).trans (add_le_add_right (abs_sub_le _ _ _) _)).trans
    (add_le_add ht (add_le_add hq hwkb))).trans (by norm_num)

theorem hankelOut_j2_sound {h2 : SInt} {invSqrtY : Nat} {y : ℝ}
    (hy16 : 16 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hh2_err : |h2.toReal - (B_LO : ℝ) * hankelH2 y| ≤ 18)
    (hH2_abs : |hankelH2 y| ≤ 2)
    (hisq_hi : (invSqrtY : ℝ) ≤ (B_LO : ℝ) / Real.sqrt y)
    (hisq_lo : (B_LO : ℝ) / Real.sqrt y - (invSqrtY : ℝ) ≤ 1)
    (hisq_4 : (invSqrtY : ℝ) ≤ (B_LO : ℝ) / 4) :
    |(sTdivNat (sMulNat h2 invSqrtY) B_LO).toReal - (B_LO : ℝ) * besselJ 2 y| ≤ 200 := by
  have hBLO_nat : 1 ≤ B_LO := by unfold B_LO; omega
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; positivity
  have hsq_pos : 0 < Real.sqrt y := lt_of_lt_of_le (by norm_num) hsq4
  have hisq_err : |(invSqrtY : ℝ) - (B_LO : ℝ) / Real.sqrt y| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hisq_abs : |(invSqrtY : ℝ)| ≤ (B_LO : ℝ) / 4 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hisq_4
  have hBH2_abs : |(B_LO : ℝ) * hankelH2 y| ≤ 2 * (B_LO : ℝ) := by
    rw [abs_mul, abs_of_pos hBLO_pos]; nlinarith
  have ht := abs_sTdivNat_sub_div_le (sMulNat h2 invSqrtY) hBLO_nat
  rw [sMulNat_toReal] at ht
  have hbi := bilinear_err hh2_err hisq_err hisq_abs hBH2_abs
  have hq :
      |(h2.toReal * (invSqrtY : ℝ)) / (B_LO : ℝ) - (B_LO : ℝ) * (hankelH2 y / Real.sqrt y)| ≤
        13 / 2 := by
    have hrew :
        (h2.toReal * (invSqrtY : ℝ)) / (B_LO : ℝ) - (B_LO : ℝ) * (hankelH2 y / Real.sqrt y) =
        (h2.toReal * (invSqrtY : ℝ) - ((B_LO : ℝ) * hankelH2 y) * ((B_LO : ℝ) / Real.sqrt y)) /
          (B_LO : ℝ) := by
      field_simp [hBLO_pos.ne', hsq_pos.ne']
    rw [hrew, abs_div, abs_of_pos hBLO_pos, div_le_iff₀ hBLO_pos]
    linarith
  have hwkb :
      |(B_LO : ℝ) * (hankelH2 y / Real.sqrt y) - (B_LO : ℝ) * besselJ 2 y| ≤ 108 := by
    rw [← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm]
    have hb := (abs_besselJ_two_sub_hankelH2_div_le hy16).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (mul_le_mul_of_nonneg_left hsq4 (by norm_num : (0 : ℝ) ≤ 5000000)))
    calc (B_LO : ℝ) * |besselJ 2 y - hankelH2 y / Real.sqrt y|
      _ ≤ (B_LO : ℝ) * (1 / (5000000 * 4)) := mul_le_mul_of_nonneg_left hb hBLO_pos.le
      _ ≤ 108 := by unfold B_LO; norm_num
  exact (((abs_sub_le _ _ _).trans (add_le_add_right (abs_sub_le _ _ _) _)).trans
    (add_le_add ht (add_le_add hq hwkb))).trans (by norm_num)

theorem hankelOut_om4_sound {h1 : SInt} {invY invSqrtY : Nat} {y : ℝ}
    (hy16 : 16 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hh1_err : |h1.toReal - (B_LO : ℝ) * hankelH1 y| ≤ 15)
    (hH1_abs : |hankelH1 y| ≤ 2)
    (hiy_hi : (invY : ℝ) ≤ (B_LO : ℝ) / y) (hiy_lo : (B_LO : ℝ) / y - (invY : ℝ) ≤ 1)
    (hiy_16 : (invY : ℝ) ≤ (B_LO : ℝ) / 16)
    (hisq_hi : (invSqrtY : ℝ) ≤ (B_LO : ℝ) / Real.sqrt y)
    (hisq_lo : (B_LO : ℝ) / Real.sqrt y - (invSqrtY : ℝ) ≤ 1)
    (hisq_4 : (invSqrtY : ℝ) ≤ (B_LO : ℝ) / 4) :
    |(sTdivNat (sMulNat h1 (2 * (invY * invSqrtY))) (B_LO * B_LO)).toReal -
      (B_LO : ℝ) * omega4 y| ≤ 17 := by
  have hBLO2_nat : 1 ≤ B_LO * B_LO := by unfold B_LO; omega
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy16
  have hsq_pos : 0 < Real.sqrt y := lt_of_lt_of_le (by norm_num) hsq4
  have ht := abs_sTdivNat_sub_div_le (sMulNat h1 (2 * (invY * invSqrtY))) hBLO2_nat
  rw [sMulNat_toReal] at ht
  simp only [Nat.cast_mul, Nat.cast_ofNat] at ht
  have hiy_err : |(invY : ℝ) - (B_LO : ℝ) / y| ≤ 1 := by rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hisq_err : |(invSqrtY : ℝ) - (B_LO : ℝ) / Real.sqrt y| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hisq_abs : |(invSqrtY : ℝ)| ≤ (B_LO : ℝ) / 4 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hisq_4
  have hBy_abs : |(B_LO : ℝ) / y| ≤ (B_LO : ℝ) / 16 := by
    rw [abs_of_pos (div_pos hBLO_pos hy_pos)]
    exact div_le_div_of_nonneg_left hBLO_pos.le (by norm_num) hy16
  have hprod1_err :
      |(invY : ℝ) * (invSqrtY : ℝ) - ((B_LO : ℝ) / y) * ((B_LO : ℝ) / Real.sqrt y)| ≤ (B_LO : ℝ) := by
    have hb := bilinear_err hiy_err hisq_err hisq_abs hBy_abs
    linarith
  have hprod1_abs : |(invY : ℝ) * (invSqrtY : ℝ)| ≤ (B_LO : ℝ) ^ 2 / 64 := by
    rw [abs_of_nonneg (by positivity)]
    have h := mul_le_mul hiy_16 hisq_4 (Nat.cast_nonneg _) (by positivity)
    linarith
  have hBH1_abs : |(B_LO : ℝ) * hankelH1 y| ≤ 2 * (B_LO : ℝ) := by
    rw [abs_mul, abs_of_pos hBLO_pos]; nlinarith
  have hbi := bilinear_err hh1_err hprod1_err hprod1_abs hBH1_abs
  have hq :
      |(h1.toReal * (2 * ((invY : ℝ) * (invSqrtY : ℝ)))) / ((B_LO : ℝ) * (B_LO : ℝ)) -
        (B_LO : ℝ) * (2 * hankelH1 y / (y * Real.sqrt y))| ≤ 5 := by
    have hrew :
        (h1.toReal * (2 * ((invY : ℝ) * (invSqrtY : ℝ)))) / ((B_LO : ℝ) * (B_LO : ℝ)) -
          (B_LO : ℝ) * (2 * hankelH1 y / (y * Real.sqrt y)) =
        2 * (h1.toReal * ((invY : ℝ) * (invSqrtY : ℝ)) -
          ((B_LO : ℝ) * hankelH1 y) * (((B_LO : ℝ) / y) * ((B_LO : ℝ) / Real.sqrt y))) /
          ((B_LO : ℝ) ^ 2) := by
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
      |(B_LO : ℝ) * (2 * hankelH1 y / (y * Real.sqrt y)) - (B_LO : ℝ) * omega4 y| ≤ 11 := by
    rw [← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm]
    have hb := (abs_omega4_sub_two_hankelH1_div_le hy16).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden64)
    calc (B_LO : ℝ) * |omega4 y - 2 * hankelH1 y / (y * Real.sqrt y)|
      _ ≤ (B_LO : ℝ) * (3 / (10000000 * 64)) := mul_le_mul_of_nonneg_left hb hBLO_pos.le
      _ ≤ 11 := by unfold B_LO; norm_num
  exact (((abs_sub_le _ _ _).trans (add_le_add_right (abs_sub_le _ _ _) _)).trans
    (add_le_add ht (add_le_add hq hwkb))).trans (by norm_num)

theorem hankelOut_om6_of_bound (omega6 : ℝ → ℝ)
    (happrox : ∀ {x : ℝ}, 16 ≤ x → |omega6 x - 8 * hankelH2 x / (x ^ 2 * Real.sqrt x)| ≤
      8 / (5000000 * x ^ 2 * Real.sqrt x))
    {h2 : SInt} {invY2 invSqrtY : Nat} {y : ℝ}
    (hy16 : 16 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hh2_err : |h2.toReal - (B_LO : ℝ) * hankelH2 y| ≤ 18)
    (hH2_abs : |hankelH2 y| ≤ 2)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_LO : ℝ) / y ^ 2) (hiy2_lo : (B_LO : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_256 : (invY2 : ℝ) ≤ (B_LO : ℝ) / 256)
    (hisq_hi : (invSqrtY : ℝ) ≤ (B_LO : ℝ) / Real.sqrt y)
    (hisq_lo : (B_LO : ℝ) / Real.sqrt y - (invSqrtY : ℝ) ≤ 1)
    (hisq_4 : (invSqrtY : ℝ) ≤ (B_LO : ℝ) / 4) :
    |(sTdivNat (sMulNat h2 (8 * (invY2 * invSqrtY))) (B_LO * B_LO)).toReal -
      (B_LO : ℝ) * omega6 y| ≤ 22 := by
  have hBLO2_nat : 1 ≤ B_LO * B_LO := by unfold B_LO; omega
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy16
  have hsq_pos : 0 < Real.sqrt y := lt_of_lt_of_le (by norm_num) hsq4
  have hy2 : (256 : ℝ) ≤ y ^ 2 := by
    calc (256 : ℝ) = 16 ^ 2 := by norm_num
      _ ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy16 2
  have ht := abs_sTdivNat_sub_div_le (sMulNat h2 (8 * (invY2 * invSqrtY))) hBLO2_nat
  rw [sMulNat_toReal] at ht
  simp only [Nat.cast_mul, Nat.cast_ofNat] at ht
  have hiy2_err : |(invY2 : ℝ) - (B_LO : ℝ) / y ^ 2| ≤ 2 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hisq_err : |(invSqrtY : ℝ) - (B_LO : ℝ) / Real.sqrt y| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hisq_abs : |(invSqrtY : ℝ)| ≤ (B_LO : ℝ) / 4 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hisq_4
  have hBy2_abs : |(B_LO : ℝ) / y ^ 2| ≤ (B_LO : ℝ) / 256 := by
    rw [abs_of_pos (div_pos hBLO_pos (sq_pos_of_pos hy_pos))]
    exact div_le_div_of_nonneg_left hBLO_pos.le (by norm_num) hy2
  have hprod2_err :
      |(invY2 : ℝ) * (invSqrtY : ℝ) - ((B_LO : ℝ) / y ^ 2) * ((B_LO : ℝ) / Real.sqrt y)| ≤
        (B_LO : ℝ) := by
    have hb := bilinear_err hiy2_err hisq_err hisq_abs hBy2_abs
    linarith
  have hprod2_abs : |(invY2 : ℝ) * (invSqrtY : ℝ)| ≤ (B_LO : ℝ) ^ 2 / 1024 := by
    rw [abs_of_nonneg (by positivity)]
    have h := mul_le_mul hiy2_256 hisq_4 (Nat.cast_nonneg _) (by positivity)
    linarith
  have hBH2_abs : |(B_LO : ℝ) * hankelH2 y| ≤ 2 * (B_LO : ℝ) := by
    rw [abs_mul, abs_of_pos hBLO_pos]; nlinarith
  have hbi := bilinear_err hh2_err hprod2_err hprod2_abs hBH2_abs
  have hq :
      |(h2.toReal * (8 * ((invY2 : ℝ) * (invSqrtY : ℝ)))) / ((B_LO : ℝ) * (B_LO : ℝ)) -
        (B_LO : ℝ) * (8 * hankelH2 y / (y ^ 2 * Real.sqrt y))| ≤ 17 := by
    have hrew :
        (h2.toReal * (8 * ((invY2 : ℝ) * (invSqrtY : ℝ)))) / ((B_LO : ℝ) * (B_LO : ℝ)) -
          (B_LO : ℝ) * (8 * hankelH2 y / (y ^ 2 * Real.sqrt y)) =
        8 * (h2.toReal * ((invY2 : ℝ) * (invSqrtY : ℝ)) -
          ((B_LO : ℝ) * hankelH2 y) * (((B_LO : ℝ) / y ^ 2) * ((B_LO : ℝ) / Real.sqrt y))) /
          ((B_LO : ℝ) ^ 2) := by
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
      |(B_LO : ℝ) * (8 * hankelH2 y / (y ^ 2 * Real.sqrt y)) - (B_LO : ℝ) * omega6 y| ≤ 4 := by
    rw [← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm]
    have hb := (happrox hy16).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden1024)
    calc (B_LO : ℝ) * |omega6 y - 8 * hankelH2 y / (y ^ 2 * Real.sqrt y)|
      _ ≤ (B_LO : ℝ) * (8 / (5000000 * 1024)) := mul_le_mul_of_nonneg_left hb hBLO_pos.le
      _ ≤ 4 := by unfold B_LO; norm_num
  exact (((abs_sub_le _ _ _).trans (add_le_add_right (abs_sub_le _ _ _) _)).trans
    (add_le_add ht (add_le_add hq hwkb))).trans (by norm_num)


theorem hankelOut_om8_of_recurrence (omega6 omega8 : ℝ → ℝ)
    (hdecay : ∀ {x : ℝ}, 4 ≤ x → |omega6 x| ≤ 8 / (x ^ 2 * Real.sqrt x))
    (hrec : ∀ x : ℝ, x ^ 2 * omega8 x = 24 * (omega6 x - omega4 x))
    {om6 om4 : SInt} {invY2 : Nat} {y : ℝ}
    (hy16 : 16 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hom6_err : |om6.toReal - (B_LO : ℝ) * omega6 y| ≤ 22)
    (hom4_err : |om4.toReal - (B_LO : ℝ) * omega4 y| ≤ 17)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_LO : ℝ) / y ^ 2)
    (hiy2_lo : (B_LO : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_256 : (invY2 : ℝ) ≤ (B_LO : ℝ) / 256) :
    |(sTdivNat (sMulNat (sAdd om6 (sNeg om4)) (24 * invY2)) B_LO).toReal -
      (B_LO : ℝ) * omega8 y| ≤ 25 := by
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy16
  have hy4_le : 4 ≤ y := by linarith
  have hy2 : (256 : ℝ) ≤ y ^ 2 := by
    calc (256 : ℝ) = 16 ^ 2 := by norm_num
      _ ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy16 2
  have hy_sq_64 : (64 : ℝ) ≤ y * Real.sqrt y := by
    calc (64 : ℝ) = 16 * 4 := by norm_num
      _ ≤ y * Real.sqrt y := mul_le_mul hy16 hsq4 (by norm_num) hy_pos.le
  have hy2_sq_1024 : (1024 : ℝ) ≤ y ^ 2 * Real.sqrt y := by
    calc (1024 : ℝ) = 256 * 4 := by norm_num
      _ ≤ y ^ 2 * Real.sqrt y := mul_le_mul hy2 hsq4 (by norm_num) (sq_nonneg y)
  have hom6_decay : |omega6 y| ≤ 8 / 1024 :=
    (hdecay hy4_le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy2_sq_1024)
  have hom4_decay : |omega4 y| ≤ 2 / 64 :=
    (abs_omega4_le_two_div_x_sqrt hy4_le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy_sq_64)
  have hdiff_abs : |(B_LO : ℝ) * (omega6 y - omega4 y)| ≤ (B_LO : ℝ) / 16 := by
    rw [abs_mul, abs_of_pos hBLO_pos]
    have h : |omega6 y - omega4 y| ≤ 1 / 16 := by linarith [abs_sub (omega6 y) (omega4 y)]
    nlinarith
  have hstep := scaledRecurrenceStep_sound (scale := B_LO) (coeff := 24)
    (yMinSq := 256) (by unfold B_LO; omega) hy_pos (by simpa using hrec y)
    hom6_err hom4_err hiy2_hi hiy2_lo hiy2_256 hdiff_abs
  exact hstep.trans (by unfold B_LO; norm_num)


def evalHankelPQ (invY invY2 invY3 invY4 invY5 : Nat) : SInt × SInt × SInt × SInt :=
  let p1 := sAdd (sOfNat (Nat.add B_LO (Nat.div (Nat.mul 15 invY2) 128)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 4725 invY4) 32768)))
  let q1 := sAdd (sOfNat (Nat.add (Nat.div (Nat.mul 3 invY) 8)
                                  (Nat.div (Nat.mul 72765 invY5) 262144)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 105 invY3) 1024)))
  let p2 := sAdd (sOfNat (Nat.add B_LO (Nat.div (Nat.mul 10395 invY4) 32768)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 105 invY2) 128)))
  let q2 := sAdd (sOfNat (Nat.add (Nat.div (Nat.mul 15 invY) 8)
                                  (Nat.div (Nat.mul 315 invY3) 1024)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 135135 invY5) 262144)))
  (p1, q1, p2, q2)

def evalHankelHPair (p1 q1 p2 q2 sVal cVal : SInt) : SInt × SInt :=
  let h1Inner := sAdd (sMul (sAdd (sNeg p1) q1) cVal) (sMul (sAdd p1 q1) sVal)
  let h2Inner := sAdd (sMul (sAdd (sNeg p2) (sNeg q2)) cVal) (sMul (sAdd (sNeg p2) q2) sVal)
  (sTdivNat (sMulNat h1Inner HANKEL_AMP_HI) (Nat.mul B_HI B_LO),
   sTdivNat (sMulNat h2Inner HANKEL_AMP_HI) (Nat.mul B_HI B_LO))

theorem evalHankelPQ_sound {invY invY2 invY3 invY4 invY5 : Nat} {y : ℝ}
    (hy16 : 16 ≤ y)
    (hiy_hi : (invY : ℝ) ≤ (B_LO : ℝ) / y) (hiy_lo : (B_LO : ℝ) / y - (invY : ℝ) ≤ 1)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_LO : ℝ) / y ^ 2) (hiy2_lo : (B_LO : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy3_hi : (invY3 : ℝ) ≤ (B_LO : ℝ) / y ^ 3) (hiy3_lo : (B_LO : ℝ) / y ^ 3 - (invY3 : ℝ) ≤ 2)
    (hiy4_hi : (invY4 : ℝ) ≤ (B_LO : ℝ) / y ^ 4) (hiy4_lo : (B_LO : ℝ) / y ^ 4 - (invY4 : ℝ) ≤ 2)
    (hiy5_hi : (invY5 : ℝ) ≤ (B_LO : ℝ) / y ^ 5) (hiy5_lo : (B_LO : ℝ) / y ^ 5 - (invY5 : ℝ) ≤ 2) :
    let pq := evalHankelPQ invY invY2 invY3 invY4 invY5
    |pq.1.toReal - (B_LO : ℝ) * hankelP1 y| ≤ 2 ∧
    |pq.2.1.toReal - (B_LO : ℝ) * hankelQ1 y| ≤ 3 ∧
    |pq.2.2.1.toReal - (B_LO : ℝ) * hankelP2 y| ≤ 3 ∧
    |pq.2.2.2.toReal - (B_LO : ℝ) * hankelQ2 y| ≤ 5 ∧
    |hankelP1 y| ≤ 17 / 16 ∧ |hankelQ1 y| ≤ 1 / 32 ∧
    |hankelP2 y| ≤ 17 / 16 ∧ |hankelQ2 y| ≤ 1 / 8 := by
  dsimp only [evalHankelPQ]
  simp only [nat_add_def, nat_mul_def, nat_div_def]
  exact hankelPQ_sInt_sound hy16 hiy_hi hiy_lo hiy2_hi hiy2_lo hiy3_hi hiy3_lo
    hiy4_hi hiy4_lo hiy5_hi hiy5_lo

theorem evalHankelHPair_sound {p1 q1 p2 q2 sVal cVal : SInt} {y : ℝ}
    (hp1_err : |p1.toReal - (B_LO : ℝ) * hankelP1 y| ≤ 2)
    (hq1_err : |q1.toReal - (B_LO : ℝ) * hankelQ1 y| ≤ 3)
    (hp2_err : |p2.toReal - (B_LO : ℝ) * hankelP2 y| ≤ 3)
    (hq2_err : |q2.toReal - (B_LO : ℝ) * hankelQ2 y| ≤ 5)
    (hp1_abs : |hankelP1 y| ≤ 17 / 16)
    (hq1_abs : |hankelQ1 y| ≤ 1 / 32)
    (hp2_abs : |hankelP2 y| ≤ 17 / 16)
    (hq2_abs : |hankelQ2 y| ≤ 1 / 8)
    (hsVal_abs : |sVal.toReal| ≤ (B_LO : ℝ))
    (hcVal_abs : |cVal.toReal| ≤ (B_LO : ℝ))
    (hsin_err : |sVal.toReal - (B_LO : ℝ) * Real.sin y| ≤ 5)
    (hcos_err : |cVal.toReal - (B_LO : ℝ) * Real.cos y| ≤ 5) :
    let h12 := evalHankelHPair p1 q1 p2 q2 sVal cVal
    (|h12.1.toReal - (B_LO : ℝ) * hankelH1 y| ≤ 15 ∧ |hankelH1 y| ≤ 2) ∧
    (|h12.2.toReal - (B_LO : ℝ) * hankelH2 y| ≤ 18 ∧ |hankelH2 y| ≤ 2) := by
  dsimp only [evalHankelHPair]
  simp only [nat_mul_def]
  exact ⟨hankelH1_sInt_sound hp1_err hq1_err hp1_abs hq1_abs hsVal_abs hcVal_abs hsin_err hcos_err,
         hankelH2_sInt_sound hp2_err hq2_err hp2_abs hq2_abs hsVal_abs hcVal_abs hsin_err hcos_err⟩

end

end TruthMines.Core.Verification.BesselIntervalSoundness

end
