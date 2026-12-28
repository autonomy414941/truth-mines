module

public import TruthMines.Results.FanSubfieldObstruction.NrcOrbitImages

/-!
# Verification of all 21,585 `PGL(2, 9)` orbit forest edges
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.NrcOrbitTable

open GlynnPacked

private def checkNrcEdgeNat (i : Nat) : Bool :=
  let p := NrcOrbitData.parent i % 21585
  let oi := NrcOrbitData.origin i
  let di := NrcOrbitData.direction i
  if p == i then
    let o := NrcOrbitData.orbit i % 44
    (oi == NrcOrbitData.repOrigin o) && (di == NrcOrbitData.repDirection o)
  else
    let g := NrcOrbitData.generator i % 3
    let op := NrcOrbitData.operations i
    let s0 := op % 9
    let s1 := (op / 9) % 9
    let s2 := (op / 81) % 9
    let s3 := (op / 729) % 9
    let imgO := nrcImage5 g (NrcOrbitData.origin p)
    let imgD := nrcImage5 g (NrcOrbitData.direction p)
    let comb0 := addRowW 31 (scaleW 31 s0 imgO) (scaleW 31 s1 imgD)
    let comb2 := addRowW 31 (scaleW 31 s2 imgO) (scaleW 31 s3 imgD)
    Nat.blt p i &&
    (f9Sub (f9Mul s0 s3) (f9Mul s1 s2) != 0) &&
    eqRowW 31 (nrcImage5 3 oi) comb0 &&
    eqRowW 31 (nrcImage5 3 di) comb2

private theorem nrcEdgeCheck_of_checkNat (i : Fin 21585) (h : checkNrcEdgeNat i.val = true) :
    nrcEdgeCheck i := by
  unfold checkNrcEdgeNat at h
  unfold nrcEdgeCheck
  by_cases hp : nrcPredecessor i = i
  · have hpeq : (NrcOrbitData.parent i.val % 21585 == i.val) = true := by
      have hv : (nrcPredecessor i).val = i.val := congrArg Fin.val hp
      exact beq_iff_eq.mpr hv
    simp only [hp, ↓reduceIte]
    simp only [hpeq, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, h.2⟩
  · have hpne : (NrcOrbitData.parent i.val % 21585 == i.val) = false := by
      apply beq_false_of_ne
      intro he
      exact hp (Fin.ext he)
    simp only [hp, ↓reduceIte]
    simp only [hpne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq,
      bne_iff_ne] at h
    refine ⟨h.1.1.1, ?_, ?_, ?_⟩
    · intro hdet
      apply h.1.1.2
      have h0 : nrcScalar i 0 * nrcScalar i 3 - nrcScalar i 1 * nrcScalar i 2 =
          f9OfNat (f9Sub (f9Mul (NrcOrbitData.operations i.val % 9)
              (NrcOrbitData.operations i.val / 729 % 9))
            (f9Mul (NrcOrbitData.operations i.val / 9 % 9)
              (NrcOrbitData.operations i.val / 81 % 9))) := by
        simp only [nrcScalar, nrcFieldDigit_eq_f9OfNat, nrcDigitNat, f9OfNat_mul, f9OfNat_sub,
          Nat.pow_zero, Nat.div_one, Nat.pow_one]
        rfl
      rw [h0, ← f9OfNat_zero, f9OfNat_eq_iff] at hdet
      have hlt : f9Sub (f9Mul (NrcOrbitData.operations i.val % 9)
          (NrcOrbitData.operations i.val / 729 % 9))
        (f9Mul (NrcOrbitData.operations i.val / 9 % 9)
          (NrcOrbitData.operations i.val / 81 % 9)) < 9 := by
        simp only [f9Sub, f9Add]
        omega
      omega
    · have heq := ofNatRow_eq_of_eqRowW (w := 5) _ _ h.1.2
      rw [show (31 : Nat) = (1 <<< 5) - 1 from rfl, ofNatRow_addRowW 5, ofNatRow_scaleW 5,
        ofNatRow_scaleW 5] at heq
      rw [nrcImage_eq_ofNatRow5, nrcCombination, nrcImage_eq_ofNatRow5, nrcImage_eq_ofNatRow5]
      simp only [nrcOriginCode, nrcDirectionCode, nrcPredecessor, nrcGenerator, nrcScalar,
        nrcFieldDigit_eq_f9OfNat, nrcDigitNat, Fin.val_castSucc, Fin.val_ofNat,
        Nat.pow_zero, Nat.div_one]
      exact heq
    · have heq := ofNatRow_eq_of_eqRowW (w := 5) _ _ h.2
      rw [show (31 : Nat) = (1 <<< 5) - 1 from rfl, ofNatRow_addRowW 5, ofNatRow_scaleW 5,
        ofNatRow_scaleW 5] at heq
      rw [nrcImage_eq_ofNatRow5, nrcCombination, nrcImage_eq_ofNatRow5, nrcImage_eq_ofNatRow5]
      simp only [nrcOriginCode, nrcDirectionCode, nrcPredecessor, nrcGenerator, nrcScalar,
        nrcFieldDigit_eq_f9OfNat, nrcDigitNat, Fin.val_castSucc, Fin.val_ofNat]
      exact heq

private theorem nrc_edge_check_0 : allRange 0 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_1 : allRange 480 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_2 : allRange 960 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_3 : allRange 1440 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_4 : allRange 1920 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_5 : allRange 2400 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_6 : allRange 2880 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_7 : allRange 3360 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_8 : allRange 3840 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_9 : allRange 4320 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_10 : allRange 4800 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_11 : allRange 5280 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_12 : allRange 5760 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_13 : allRange 6240 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_14 : allRange 6720 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_15 : allRange 7200 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_16 : allRange 7680 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_17 : allRange 8160 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_18 : allRange 8640 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_19 : allRange 9120 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_20 : allRange 9600 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_21 : allRange 10080 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_22 : allRange 10560 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_23 : allRange 11040 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_24 : allRange 11520 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_25 : allRange 12000 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_26 : allRange 12480 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_27 : allRange 12960 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_28 : allRange 13440 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_29 : allRange 13920 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_30 : allRange 14400 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_31 : allRange 14880 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_32 : allRange 15360 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_33 : allRange 15840 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_34 : allRange 16320 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_35 : allRange 16800 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_36 : allRange 17280 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_37 : allRange 17760 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_38 : allRange 18240 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_39 : allRange 18720 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_40 : allRange 19200 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_41 : allRange 19680 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_42 : allRange 20160 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_43 : allRange 20640 480 checkNrcEdgeNat = true := rfl
private theorem nrc_edge_check_44 : allRange 21120 465 checkNrcEdgeNat = true := rfl

theorem nrc_edge_checks : ∀ i : Fin 21585, nrcEdgeCheck i := by
  intro i
  apply nrcEdgeCheck_of_checkNat
  by_cases hlast : i.val < 21120
  · have hr : i.val % 480 < 480 := Nat.mod_lt _ (by omega)
    have hq_lt : i.val / 480 < 44 := by omega
    have hchk : allRange (480 * (i.val / 480)) 480 checkNrcEdgeNat = true := by
      generalize i.val / 480 = q at hq_lt ⊢
      match q, hq_lt with
      | 0, _ => exact nrc_edge_check_0
      | 1, _ => exact nrc_edge_check_1
      | 2, _ => exact nrc_edge_check_2
      | 3, _ => exact nrc_edge_check_3
      | 4, _ => exact nrc_edge_check_4
      | 5, _ => exact nrc_edge_check_5
      | 6, _ => exact nrc_edge_check_6
      | 7, _ => exact nrc_edge_check_7
      | 8, _ => exact nrc_edge_check_8
      | 9, _ => exact nrc_edge_check_9
      | 10, _ => exact nrc_edge_check_10
      | 11, _ => exact nrc_edge_check_11
      | 12, _ => exact nrc_edge_check_12
      | 13, _ => exact nrc_edge_check_13
      | 14, _ => exact nrc_edge_check_14
      | 15, _ => exact nrc_edge_check_15
      | 16, _ => exact nrc_edge_check_16
      | 17, _ => exact nrc_edge_check_17
      | 18, _ => exact nrc_edge_check_18
      | 19, _ => exact nrc_edge_check_19
      | 20, _ => exact nrc_edge_check_20
      | 21, _ => exact nrc_edge_check_21
      | 22, _ => exact nrc_edge_check_22
      | 23, _ => exact nrc_edge_check_23
      | 24, _ => exact nrc_edge_check_24
      | 25, _ => exact nrc_edge_check_25
      | 26, _ => exact nrc_edge_check_26
      | 27, _ => exact nrc_edge_check_27
      | 28, _ => exact nrc_edge_check_28
      | 29, _ => exact nrc_edge_check_29
      | 30, _ => exact nrc_edge_check_30
      | 31, _ => exact nrc_edge_check_31
      | 32, _ => exact nrc_edge_check_32
      | 33, _ => exact nrc_edge_check_33
      | 34, _ => exact nrc_edge_check_34
      | 35, _ => exact nrc_edge_check_35
      | 36, _ => exact nrc_edge_check_36
      | 37, _ => exact nrc_edge_check_37
      | 38, _ => exact nrc_edge_check_38
      | 39, _ => exact nrc_edge_check_39
      | 40, _ => exact nrc_edge_check_40
      | 41, _ => exact nrc_edge_check_41
      | 42, _ => exact nrc_edge_check_42
      | 43, _ => exact nrc_edge_check_43
      | _ + 44, h => omega
    have hsound := allRange_sound hchk (i.val % 480) hr
    rwa [Nat.div_add_mod] at hsound
  · have hsound := allRange_sound nrc_edge_check_44 (i.val - 21120) (by have := i.isLt; omega)
    rwa [show 21120 + (i.val - 21120) = i.val by omega] at hsound

end TruthMines.FanSubfieldObstruction.NrcOrbitTable
